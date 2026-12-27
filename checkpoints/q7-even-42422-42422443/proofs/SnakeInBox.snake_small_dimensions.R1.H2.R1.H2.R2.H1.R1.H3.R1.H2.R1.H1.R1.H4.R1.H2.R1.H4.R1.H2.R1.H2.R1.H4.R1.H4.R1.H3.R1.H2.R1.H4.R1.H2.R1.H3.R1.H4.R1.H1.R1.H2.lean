import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s32065 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211625) (lf 57349) (lf 57349)) (node (lf 270365) (lf 131953475846196) (lf 270365) (lf 270365)) (node (lf 16040714439) (lf 122609103339594) (lf 16040714439) (lf 16040714439)) (node (lf 139104664461493) (lf 882803388063301670) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 13624369291) (lf 13422362691) (lf 13624369291) (lf 13624369291)) (node (lf 32439150206995) (lf 14965792806) (lf 32439150206995) (lf 32439150206995)) (node (lf 14564384969) (lf 118758664650760) (lf 14564384969) (lf 14564384969)) (node (lf 68727329366109) (lf 891806191687614506) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12013756563) (lf 7379481339386699038744) (lf 12013756563) (lf 12013756563)) (node (lf 94902964506261946789871642) (lf 1004400583371014164) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1941733) (lf 76969572352012) (lf 1941733) (lf 1941733)) (node (lf 3178761) (lf 1098987168514752568) (lf 3178761) (lf 3178761))) (node (node (lf 6107144219) (lf 136349911810076) (lf 6107144219) (lf 6107144219)) (node (lf 47834058006599) (lf 118760075051058) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449731119) (lf 801722100888158228) (lf 7449731119) (lf 7449731119)) (node (lf 3277113) (lf 1098997069488488516) (lf 3277113) (lf 3277113)))) (node (node (node (lf 873778601320824964) (lf 3506545) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 56628003266567) (lf 9298239977124063477814) (lf 56628003266567) (lf 56628003266567)) (node (lf 63228026183699) (lf 129757339123820) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577880247) (lf 945859281344233510) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537279629) (lf 8855121781696298680336) (lf 10537279629) (lf 10537279629)) (node (lf 1089971177462849682) (lf 122607492284424) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 12765696388745191309338) (lf 111055640920072) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 1153060609606975676) (lf 1098976173398360114) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12147925139) (lf 7379535382582227583000) (lf 12147925139) (lf 12147925139)) (node (lf 33539064504365) (lf 122605479460884) (lf 33539064504365) (lf 33539064504365)) (node (lf 66527500755017) (lf 7231925394598193938444) (lf 66527500755017) (lf 66527500755017)) (node (lf 3178773) (lf 129749620588600) (lf 3178773) (lf 3178773))) (node (node (lf 18143888187405) (lf 900815587817930796) (lf 18143888187405) (lf 18143888187405)) (node (lf 8486466157489704943750) (lf 14497079352) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1657395039200723048) (lf 8707664924895688933396) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3342661) (lf 14496366684) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4764803079) (lf 3219847) (lf 4764803079) (lf 4764803079)) (node (lf 129204361715851) (lf 136352864600136) (lf 129204361715851) (lf 129204361715851)) (node (lf 16443400341) (lf 76969572139016) (lf 16443400341) (lf 16443400341)) (node (lf 136905775554777) (lf 14496268326) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 11745222791) (lf 109960827043856) (lf 11745222791) (lf 11745222791)) (node (lf 134702859460787) (lf 129755190755336) (lf 134702859460787) (lf 134702859460787)) (node (lf 23623073824) (lf 118760409694216) (lf 23623073824) (lf 23623073824)) (node (lf 2056431) (lf 9002920932959310135346) (lf 2056431) (lf 2056431))) (node (node (lf 5838921751) (lf 8855419023669752184856) (lf 5838921751) (lf 5838921751)) (node (lf 138551150198964) (lf 122609640030246) (lf 138551150198964) (lf 138551150198964)) (node (lf 7181262891) (lf 7748479264659274694668) (lf 7181262891) (lf 7181262891)) (node (lf 3440927) (lf 891816087292264508) (lf 3440927) (lf 3440927))) (node (node (lf 103914654638221) (lf 14630469676) (lf 103914654638221) (lf 103914654638221)) (node (lf 58829979607051) (lf 1004418178241675324) (lf 58829979607051) (lf 58829979607051)) (node (lf 16577896691) (lf 846758099980615700) (lf 16577896691) (lf 16577896691)) (lf 3457359))) (node (node (node (lf 9740205143286557491204) (lf 13087473688) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1433647) (lf 138555109113976) (lf 1433647) (lf 1433647)) (node (lf 1540278906820018198) (lf 891794094777597960) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 16980599027) (lf 945849385739550762) (lf 16980599027) (lf 16980599027))) (node (node (lf 1319057) (lf 7379400274593406222360) (lf 1319057) (lf 1319057)) (node (lf 135801968418967) (lf 945860934504169484) (lf 135801968418967) (lf 135801968418967)) (node (lf 1876163) (lf 129749620588552) (lf 1876163) (lf 1876163)) (node (lf 17249050865) (lf 945859281344233528) (lf 17249050865) (lf 17249050865))) (node (node (lf 10330320810210796666888) (lf 98966515908636) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1614019) (lf 1004418177033715754) (lf 1614019) (lf 1614019)) (node (lf 13429734148749317144620) (lf 8707754992490189996044) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3522861) (lf 1062952873400959036) (lf 3522861) (lf 3522861))) (node (node (lf 1319055) (lf 117659421818926) (lf 1319055) (lf 1319055)) (node (lf 13624713357) (lf 122608700588100) (lf 13624713357) (lf 13624713357)) (node (lf 13724918087124272316468) (lf 118757188665364) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3244381)))) (node (node (node (node (lf 548869) (lf 3342697) (lf 548869) (lf 548869)) (node (lf 10805813401) (lf 102266795671606) (lf 10805813401) (lf 10805813401)) (node (lf 1695945) (lf 122609640112210) (lf 1695945) (lf 1695945)) (node (lf 8121147507) (lf 103358120001574) (lf 8121147507) (lf 8121147507))) (node (node (lf 15944059559947) (lf 13826023502) (lf 15944059559947) (lf 15944059559947)) (node (lf 92487031319406406334308386) (lf 14967046207) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 16711885001) (lf 97860293378056) (lf 16711885001) (lf 16711885001)) (node (lf 114852675792889672658419804) (lf 1062942977796309034) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1220629) (lf 98966247473176) (lf 1220629) (lf 1220629)) (node (lf 103916399648923) (lf 860290892853379092) (lf 103916399648923) (lf 103916399648923)) (node (lf 1892455) (lf 909804095509151756) (lf 1892455) (lf 1892455)) (node (lf 3293449) (lf 1062960569982206008) (lf 3293449) (lf 3293449))) (node (node (lf 10537361547) (lf 9298059818845317169180) (lf 10537361547) (lf 10537361547)) (node (lf 118211393167559) (lf 122607492726834) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040943823) (lf 118757188222996) (lf 16040943823) (lf 16040943823)) (node (lf 3440955) (lf 1098986069003403332) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630585349) (lf 3228021) (lf 4630585349) (lf 4630585349)) (node (lf 10847144912192639614982) (lf 119859250413626) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12470512453668770955282) (lf 129757338239068) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 9150697582724241866934) (lf 1062952873400696870) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1140973579) (lf 8043483056850111528976) (lf 1140973579) (lf 1140973579)) (node (lf 31339638579221) (lf 105015977410568) (lf 31339638579221) (lf 31339638579221)) (node (lf 1126021967331868826) (lf 6979780616) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1056891) (lf 846774593460338738) (lf 1056891) (lf 1056891))) (node (node (lf 99516071190661) (lf 117657945423896) (lf 99516071190661) (lf 99516071190661)) (node (lf 68723570860077) (lf 1099000914557960212) (lf 68723570860077) (lf 68723570860077)) (node (lf 66528037642313) (lf 9002812825677532119052) (lf 66528037642313) (lf 66528037642313)) (node (lf 3293461) (lf 1099008059235991608) (lf 3293461) (lf 3293461))) (node (node (lf 51129237020685) (lf 12080021548) (lf 51129237020685) (lf 51129237020685)) (node (lf 57729259986953) (lf 12818645048) (lf 57729259986953) (lf 57729259986953)) (node (lf 17248952557) (lf 891794094777892884) (lf 17248952557) (lf 17248952557)) (node (lf 3342663) (lf 134154915053672) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13355835527) (lf 3359103) (lf 13355835527) (lf 13355835527)) (node (lf 128654538793098) (lf 131955220676686) (lf 128654538793098) (lf 128654538793098)) (node (lf 16443285653) (lf 909804095508938760) (lf 16443285653) (lf 16443285653)) (node (lf 1153058410315284696) (lf 134148203970598) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 9346855575561) (lf 131951059927056) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685058197) (lf 860268902083624972) (lf 12685058197) (lf 12685058197)) (node (lf 843877) (lf 1098986069003108360) (lf 843877) (lf 843877)) (node (lf 2023647) (lf 118759201931314) (lf 2023647) (lf 2023647))) (node (node (lf 14429659287) (lf 9298239960631389061144) (lf 14429659287) (lf 14429659287)) (node (lf 138551150149788) (lf 14966128678) (lf 138551150149788) (lf 138551150149788)) (node (lf 15906726059) (lf 8707709956493916209164) (lf 15906726059) (lf 15906726059)) (node (lf 3162407) (lf 8707773033276978577468) (lf 3162407) (lf 3162407))) (node (node (lf 846764701413228692) (lf 1117002666804314156) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12175328519691862294538) (lf 103361072848956) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16577880275) (lf 7305793440084505690132) (lf 16577880275) (lf 16577880275)) (lf 3227987))) (node (node (node (lf 2885787659) (lf 981870486713819164) (lf 2885787659) (lf 2885787659)) (node (lf 11142328850567594819598) (lf 9150666034429723279432) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 135804250415315) (lf 1098959680723648520) (lf 135804250415315) (lf 135804250415315)) (node (lf 16846315739) (lf 1062942977796014122) (lf 16846315739) (lf 16846315739))) (node (node (lf 3422724115) (lf 9150287705672744402968) (lf 3422724115) (lf 3422724115)) (node (lf 135252682399894) (lf 105012756447244) (lf 135252682399894) (lf 135252682399894)) (node (lf 1990891) (lf 1099008059235991560) (lf 1990891) (lf 1990891)) (node (lf 3187075) (lf 1062952873400696888) (lf 3187075) (lf 3187075))) (node (node (lf 10330428900450345582600) (lf 100066027552796) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1613893) (lf 105014769811498) (lf 1613893) (lf 1613893)) (node (lf 139104396091627) (lf 945832894541742092) (lf 139104396091627) (lf 139104396091627)) (node (lf 3506479) (lf 9003074060844199149628) (lf 3506479) (lf 3506479))) (node (node (lf 1269903) (lf 138550143057966) (lf 1269903) (lf 1269903)) (node (lf 1941645) (lf 1062972120760156228) (lf 1941645) (lf 1941645)) (node (lf 16712114419) (lf 81370840530964) (lf 16712114419) (lf 16712114419)) (lf 3440993)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309933) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 319523) (lf 113261912113206) (lf 319523) (lf 319523)) (node (lf 13893181585) (lf 1062972121699680338) (lf 13893181585) (lf 13893181585)) (node (lf 7986896983) (lf 115454224302118) (lf 7986896983) (lf 7986896983))) (node (node (lf 24740957921293) (lf 16107044931) (lf 24740957921293) (lf 24740957921293)) (node (lf 100617462112403) (lf 105012755791880) (lf 100617462112403) (lf 100617462112403)) (node (lf 1117012018962432152) (lf 945853783786012680) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 139105067245757) (lf 846774590507515954) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10182836929063844724740) (lf 8855247886883911794712) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 102816351084699) (lf 1004411578487455764) (lf 102816351084699) (lf 102816351084699)) (node (lf 7047274535) (lf 1062926485121449996) (lf 7047274535) (lf 7047274535)) (node (lf 3260685) (lf 115455700910136) (lf 3260685) (lf 3260685))) (node (node (lf 14698111123) (lf 9298122869240100470812) (lf 14698111123) (lf 14698111123)) (node (lf 118210990497927) (lf 122608163455032) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040714415) (lf 1098959680723795988) (lf 16040714415) (lf 16040714415)) (node (lf 3309885) (lf 108858631225414) (lf 3309885) (lf 3309885)))) (node (node (node (lf 10000375941) (lf 3252619) (lf 10000375941) (lf 10000375941)) (node (lf 25841543503883) (lf 9150485882748046737466) (lf 25841543503883) (lf 25841543503883)) (node (lf 16309248211) (lf 134153237332072) (lf 16309248211) (lf 16309248211)) (node (lf 70926621122665) (lf 107758314094630) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 5301723147) (lf 1116971880478507024) (lf 5301723147) (lf 5301723147)) (node (lf 64324987412501) (lf 122608834625544) (lf 64324987412501) (lf 64324987412501)) (node (lf 6241869853) (lf 891816085010481160) (lf 6241869853) (lf 6241869853)) (node (lf 974959) (lf 972885283597484082) (lf 974959) (lf 974959))) (node (node (lf 10537312389) (lf 138548666662936) (lf 10537312389) (lf 10537312389)) (node (lf 68723570810909) (lf 122607492284454) (lf 68723570810909) (lf 68723570810909)) (node (lf 1925227) (lf 909804095509299212) (lf 1925227) (lf 1925227)) (node (lf 3473689) (lf 972885284268572732) (lf 3473689) (lf 3473689))) (node (node (lf 85837127537679366701088780) (lf 1116992771199516716) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1477237857281687560) (lf 134148203733048) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 7986913395) (lf 81370034929684) (lf 7986913395) (lf 7986913395)) (node (lf 3162443) (lf 1099008059235991644) (lf 3162443) (lf 3162443)))) (node (node (node (lf 40133315338247) (lf 3473791) (lf 40133315338247) (lf 40133315338247)) (node (lf 59927477723179) (lf 131955757547606) (lf 59927477723179) (lf 59927477723179)) (node (lf 1098997070428668052) (lf 76972793364488) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 8389615731) (lf 801734195918815274) (lf 8389615731) (lf 8389615731))) (node (node (lf 1224996691971784712) (lf 9298140877041540218896) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1499191) (lf 1004400582834143244) (lf 1499191) (lf 1499191)) (node (lf 942183) (lf 1098987168514752520) (lf 942183) (lf 942183)) (node (lf 2105473) (lf 97863514947634) (lf 2105473) (lf 2105473))) (node (node (lf 14429642887) (lf 981870486713892892) (lf 14429642887) (lf 14429642887)) (node (lf 516143) (lf 134155384815654) (lf 516143) (lf 516143)) (node (lf 15772246187) (lf 972885281047347212) (lf 15772246187) (lf 15772246187)) (node (lf 3309863) (lf 945859282820808764) (lf 3309863) (lf 3309863))) (node (node (lf 270359) (lf 1135024762163740716) (lf 270359) (lf 270359)) (node (lf 14698504331) (lf 1062972120223285308) (lf 14698504331) (lf 14698504331)) (node (lf 16309182643) (lf 8707745989688981749780) (lf 16309182643) (lf 16309182643)) (lf 3359063))) (node (node (node (lf 5033385995) (lf 1597484) (lf 5033385995) (lf 5033385995)) (node (lf 16040452239) (lf 9298276019115222040654) (lf 16040452239) (lf 16040452239)) (node (lf 135804250415255) (lf 6174326792) (lf 135804250415255) (lf 135804250415255)) (node (lf 16846119099) (lf 846770195413827626) (lf 16846119099) (lf 16846119099))) (node (node (lf 5570256915) (lf 10200907800) (lf 5570256915) (lf 5570256915)) (node (lf 66524279119897) (lf 1062954524816015372) (lf 66524279119897) (lf 66524279119897)) (node (lf 7315726437) (lf 7453151215494289850380) (lf 7315726437) (lf 7315726437)) (node (lf 3252619) (lf 118760409694264) (lf 3252619) (lf 3252619))) (node (node (lf 972865490711134356) (lf 7379535384781250838556) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 11953940559313576148996) (lf 97860763189298) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16980484325) (lf 1062968268711362572) (lf 16980484325) (lf 16980484325)) (node (lf 3277107) (lf 8707755023276515573828) (lf 3277107) (lf 3277107))) (node (node (lf 1564823) (lf 9298276001523035996206) (lf 1564823) (lf 1564823)) (node (lf 61028197556295) (lf 1004418178912763974) (lf 61028197556295) (lf 61028197556295)) (node (lf 16443662517) (lf 1098959680724336660) (lf 16443662517) (lf 16443662517)) (lf 3539297)))) (node (node (node (node (lf 1138823) (lf 3375473) (lf 1138823) (lf 1138823)) (node (lf 1876149) (lf 136351656640566) (lf 1876149) (lf 1876149)) (node (lf 131955221397648) (lf 14967046236) (lf 131955221397648) (lf 131955221397648)) (node (lf 16712130791) (lf 129749620293670) (lf 16712130791) (lf 16712130791))) (node (node (lf 86321394720907) (lf 1117012562409111587) (lf 86321394720907) (lf 86321394720907)) (node (lf 102816619585683) (lf 12818104328) (lf 102816619585683) (lf 102816619585683)) (node (lf 67626206978123) (lf 1098976173398310920) (lf 67626206978123) (lf 67626206978123)) (node (lf 141304224653501) (lf 118759201636402) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 99516071190675) (lf 100065759117336) (lf 99516071190675) (lf 99516071190675)) (node (lf 9224227824150620029082) (lf 118760074805268) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16040911047) (lf 765688909446594572) (lf 16040911047) (lf 16040911047)) (node (lf 3408145) (lf 14496366648) (lf 3408145) (lf 3408145))) (node (node (lf 8043618171440365453450) (lf 9150666010240467468316) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8486466157489772093634) (lf 122609103093816) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 70926084186217) (lf 6936777493816350752788) (lf 70926084186217) (lf 70926084186217)) (node (lf 3195205) (lf 1098997070428012626) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1105927) (lf 3449251) (lf 1105927) (lf 1105927)) (node (lf 90068884532266470469812234) (lf 113263120072776) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16443449555) (lf 666609712007053320) (lf 16443449555) (lf 16443449555)) (node (lf 13872528070710259515448) (lf 945864778902454310) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 9731956871) (lf 98965710602256) (lf 9731956871) (lf 9731956871)) (node (lf 64325524299797) (lf 14967046152) (lf 64325524299797) (lf 64325524299797)) (node (lf 1827035) (lf 103360267517960) (lf 1827035) (lf 1827035)) (node (lf 2105583) (lf 9002893911361545863218) (lf 2105583) (lf 2105583))) (node (node (lf 3691192343) (lf 8043708241229526974488) (lf 3691192343) (lf 3691192343)) (node (lf 139100906021045) (lf 107764957872166) (lf 139100906021045) (lf 139100906021045)) (node (lf 7449960523) (lf 76972793724940) (lf 7449960523) (lf 7449960523)) (node (lf 3473693) (lf 9002893916859104002108) (lf 3473693) (lf 3473693))) (node (node (lf 103914386186389) (lf 1116994970222805036) (lf 103914386186389) (lf 103914386186389)) (node (lf 14564270277) (lf 1004410481660166204) (lf 14564270277) (lf 14564270277)) (node (lf 8255332435) (lf 7231970434992514236436) (lf 8255332435) (lf 8255332435)) (lf 3293515))) (node (node (node (lf 40133852209157) (lf 9664225296) (lf 40133852209157) (lf 40133852209157)) (node (lf 1351139265865949226) (lf 136354072559706) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 65426781003847) (lf 801722100888010760) (lf 65426781003847) (lf 65426781003847)) (node (lf 8255332411) (lf 9002812842170206535722) (lf 8255332411) (lf 8255332411))) (node (node (lf 1187983) (lf 6641530511643681980440) (lf 1187983) (lf 1187983)) (node (lf 65424633258023) (lf 860290892316508172) (lf 65424633258023) (lf 65424633258023)) (node (lf 106994141370981130044981282) (lf 14496366600) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034801) (lf 9003074055346641010738) (lf 8658034801) (lf 8658034801))) (node (node (lf 13745439023113) (lf 7600842270470639566876) (lf 13745439023113) (lf 13745439023113)) (node (lf 565315) (lf 882810541734133802) (lf 565315) (lf 565315)) (node (lf 62129722662957) (lf 9002893890470824935436) (lf 62129722662957) (lf 62129722662957)) (node (lf 3309867) (lf 118759873118268) (lf 3309867) (lf 3309867))) (node (node (lf 188431) (lf 98967723868206) (lf 188431) (lf 188431)) (node (lf 1663173) (lf 1004413780731969604) (lf 1663173) (lf 1663173)) (node (lf 68727597867061) (lf 909808495569223700) (lf 68727597867061) (lf 68727597867061)) (lf 3359067))) (node (node (node (lf 11476770955) (lf 837769590745808950) (lf 11476770955) (lf 11476770955)) (node (lf 1974417) (lf 9298239996915272777818) (lf 1974417) (lf 1974417)) (node (lf 9076798002144061571270) (lf 93462246801416) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727732084829) (lf 972885283060613162) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 12013707411) (lf 1080947480969183256) (lf 12013707411) (lf 12013707411)) (node (lf 1405189058262892568) (lf 105013292875796) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 7315693637) (lf 666609717644263436) (lf 7315693637) (lf 7315693637)) (node (lf 3318163) (lf 1098986069003108408) (lf 3318163) (lf 3318163))) (node (node (lf 118757994471572) (lf 113260167282716) (lf 118757994471572) (lf 118757994471572)) (node (lf 13490495621) (lf 882810542271004722) (lf 13490495621) (lf 13490495621)) (node (lf 7584211047) (lf 1098955282677727244) (lf 7584211047) (lf 7584211047)) (node (lf 3506485) (lf 9002920942854914785348) (lf 3506485) (lf 3506485))) (node (node (lf 8191210140627507527822) (lf 109963242962996) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1504262753983447054) (lf 1004418179181199434) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 16712114405) (lf 882798990016725030) (lf 16712114405) (lf 16712114405)) (lf 3260771))))) (node (node (node (node (node (lf 90117) (lf 3228009) (lf 90117) (lf 90117)) (node (lf 2214797329) (lf 136351522422836) (lf 2214797329) (lf 2214797329)) (node (lf 13893165199) (lf 1099000918181838922) (lf 13893165199) (lf 13893165199)) (node (lf 16980549813) (lf 97862709297190) (lf 16980549813) (lf 16980549813))) (node (node (lf 13624500363) (lf 13423370312) (lf 13624500363) (lf 13624500363)) (node (lf 32439284424723) (lf 122608700391487) (lf 32439284424723) (lf 32439284424723)) (node (lf 16711885015) (lf 93465468026888) (lf 16711885015) (lf 16711885015)) (node (lf 68727329366077) (lf 945849387216158762) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14161240211) (lf 9150368770466037219352) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550665754) (lf 81368088772628) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16443547845) (lf 846753699786440716) (lf 16443547845) (lf 16443547845)) (node (lf 3211529) (lf 945866977925742648) (lf 3211529) (lf 3211529))) (node (node (lf 3959644179) (lf 138548935098396) (lf 3959644179) (lf 3959644179)) (node (lf 47834057990151) (lf 122610043469874) (lf 47834057990151) (lf 47834057990151)) (node (lf 110620845065368920025317422) (lf 81367618863124) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3326265) (lf 107759119597636) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1089541) (lf 3539313) (lf 1089541) (lf 1089541)) (node (lf 56628540137479) (lf 9298276005921082507318) (lf 56628540137479) (lf 56628540137479)) (node (lf 12470512453668972421186) (lf 134154915668084) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16577781975) (lf 118759872757798) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537246853) (lf 9150269686876188377104) (lf 10537246853) (lf 10537246853)) (node (lf 1089973376486105234) (lf 4228317192) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 138003407790235) (lf 115454224302088) (lf 138003407790235) (lf 138003407790235)) (node (lf 1153060609606910140) (lf 7305757427780161077298) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 86321931657349) (lf 9150422813661565763608) (lf 86321931657349) (lf 86321931657349)) (node (lf 33539064504349) (lf 1062954525352886292) (lf 33539064504349) (lf 33539064504349)) (node (lf 66528037642341) (lf 7748434228663000907788) (lf 66528037642341) (lf 66528037642341)) (node (lf 3195157) (lf 134148203970616) (lf 3195157) (lf 3195157))) (node (node (lf 51129505521685) (lf 927837185984806956) (lf 51129505521685) (lf 51129505521685)) (node (lf 1646665) (lf 14967046200) (lf 1646665) (lf 1646665)) (node (lf 1657395039200706664) (lf 9002812830075578630164) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3162439) (lf 129756868477020) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2617368583) (lf 3391869) (lf 2617368583) (lf 2617368583)) (node (lf 129205167022219) (lf 138551887888456) (lf 129205167022219) (lf 129205167022219)) (node (lf 16443449541) (lf 846753699786227720) (lf 16443449541) (lf 16443449541)) (node (lf 141303956283609) (lf 129756868476966) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 13892706439) (lf 113259361976336) (lf 13892706439) (lf 13892706439)) (node (lf 12148170901) (lf 129757338238984) (lf 12148170901) (lf 12148170901)) (node (lf 193522637176864) (lf 107758314094600) (lf 193522637176864) (lf 193522637176864)) (node (lf 2056415) (lf 945853785262669874) (lf 2056415) (lf 2056415))) (node (node (lf 10268893331) (lf 9150566928849641881624) (lf 10268893331) (lf 10268893331)) (node (lf 1135011022429913244) (lf 14967046182) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 16040960235) (lf 972880883000770572) (lf 16040960235) (lf 16040960235)) (node (lf 3473695) (lf 9002902924058358759484) (lf 3473695) (lf 3473695))) (node (node (lf 103914386137229) (lf 16107044908) (lf 103914386137229) (lf 103914386137229)) (node (lf 12175328519692063694914) (lf 118760075132988) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16846332147) (lf 846758100785922068) (lf 16846332147) (lf 16846332147)) (lf 3490127))) (node (node (node (lf 9740205143287027277830) (lf 10469269532) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 25841409253391) (lf 8043708267617806041160) (lf 25841409253391) (lf 25841409253391)) (node (lf 1540295949585891350) (lf 81370034634760) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 16980599019) (lf 118758664765482) (lf 16980599019) (lf 16980599019))) (node (node (lf 1204243) (lf 7600761203478323494936) (lf 1204243) (lf 1204243)) (node (lf 104465887019158) (lf 1004418175020449804) (lf 104465887019158) (lf 104465887019158)) (node (lf 1925351) (lf 134148203970568) (lf 1925351) (lf 1925351)) (node (lf 17249018097) (lf 118759872757816) (lf 17249018097) (lf 17249018097))) (node (node (lf 10330428900450345598996) (lf 8043591149838238384156) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1630403) (lf 118760074985514) (lf 1630403) (lf 1630403)) (node (lf 13429788193594314407980) (lf 9002902897670079692812) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3359023) (lf 1098981670956793916) (lf 3359023) (lf 3359023))) (node (node (lf 1564833) (lf 119858445107246) (lf 1564833) (lf 1564833)) (node (lf 15906463885) (lf 107764958167108) (lf 15906463885) (lf 15906463885)) (node (lf 13724936101522781798452) (lf 118757188763668) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 3318163)))) (node (node (node (node (lf 155655) (lf 3178861) (lf 155655) (lf 155655)) (node (lf 10805813393) (lf 8855274924974350483510) (lf 10805813393) (lf 10805813393)) (node (lf 1974479) (lf 115461539561554) (lf 1974479) (lf 1974479)) (node (lf 8121147495) (lf 107756703383590) (lf 8121147495) (lf 8121147495))) (node (node (lf 24740152582155) (lf 14362894422) (lf 24740152582155) (lf 24740152582155)) (node (lf 92487031301390908245950482) (lf 14966030399) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14564270233) (lf 846774590507466760) (lf 14564270233) (lf 14564270233)) (node (lf 114852675792889672658288700) (lf 1062942977796407338) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 29139004497941) (lf 7379508360984463310872) (lf 29139004497941) (lf 29139004497941)) (node (lf 138001394393267) (lf 1004406080929234964) (lf 138001394393267) (lf 138001394393267)) (node (lf 7449944167) (lf 945832893064986636) (lf 7449944167) (lf 7449944167)) (node (lf 3326217) (lf 1098989367538040888) (lf 3326217) (lf 3326217))) (node (node (lf 12550643867) (lf 7896134290838605381660) (lf 12550643867) (lf 12550643867)) (node (lf 127007486189767) (lf 1062954527366152242) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040943791) (lf 81370034782228) (lf 16040943791) (lf 16040943791)) (node (lf 3473723) (lf 9003074065242245660740) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1409392645) (lf 3277173) (lf 1409392645) (lf 1409392645)) (node (lf 88859811120685952352403462) (lf 131953878499386) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14698602707) (lf 134155384815708) (lf 14698602707) (lf 14698602707)) (node (lf 2039929) (lf 1098981670956531750) (lf 2039929) (lf 2039929))) (node (node (lf 1140973575) (lf 9297861653864642740240) (lf 1140973575) (lf 1140973575)) (node (lf 64325255864371) (lf 122608163454984) (lf 64325255864371) (lf 64325255864371)) (node (lf 1126021967331803290) (lf 129749620293640) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1056887) (lf 8707709977384637136946) (lf 1056887) (lf 1056887))) (node (node (lf 10268876933) (lf 119856968712216) (lf 10268876933) (lf 10268876933)) (node (lf 68723570860061) (lf 105014769303590) (lf 68723570860061) (lf 68723570860061)) (node (lf 13282196226605860044900) (lf 846753699786588172) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3326229) (lf 7305793462074738245692) (lf 3326229) (lf 3326229))) (node (node (lf 51131384569877) (lf 837769590141796396) (lf 51131384569877) (lf 51131384569877)) (node (lf 57729259970569) (lf 14966128696) (lf 57729259970569) (lf 57729259970569)) (node (lf 1974509) (lf 909808493555810324) (lf 1974509) (lf 1974509)) (node (lf 3424585) (lf 1099008065946943596) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13355901063) (lf 3383707) (lf 13355901063) (lf 13355901063)) (node (lf 128655344099466) (lf 136353267253326) (lf 128655344099466) (lf 128655344099466)) (node (lf 134154915823812) (lf 945832893064773640) (lf 134154915823812) (lf 134154915823812)) (node (lf 136905708437720) (lf 129749620686886) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 18143082815497) (lf 136349106503696) (lf 18143082815497) (lf 18143082815497)) (node (lf 16443220149) (lf 1004384090159480844) (lf 16443220149) (lf 16443220149)) (node (lf 876645) (lf 118760543928328) (lf 876645) (lf 876645)) (node (lf 2023615) (lf 118759202029618) (lf 2023615) (lf 2023615))) (node (node (lf 12282159251) (lf 9298275989428408090648) (lf 12282159251) (lf 12282159251)) (node (lf 1564735) (lf 129755190755366) (lf 1564735) (lf 1564735)) (node (lf 16040943787) (lf 9002857861673805905932) (lf 16040943787) (lf 16040943787)) (node (lf 3211559) (lf 9002920938456868274236) (lf 3211559) (lf 3211559))) (node (node (lf 846764701413228684) (lf 1135017065582231596) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 14698537163) (lf 105015977771068) (lf 14698537163) (lf 14698537163)) (node (lf 16577880243) (lf 7453367392674450538516) (lf 16577880243) (lf 16577880243)) (lf 3277139))) (node (node (node (lf 5033271307) (lf 100060054863916) (lf 5033271307) (lf 5033271307)) (node (lf 91277957943849737030778894) (lf 9298276015816687157320) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 119311441748119) (lf 3758407688) (lf 119311441748119) (lf 119311441748119)) (node (lf 16846315707) (lf 1098971775351849002) (lf 16846315707) (lf 16846315707))) (node (node (lf 5570207763) (lf 9297861658262689251352) (lf 5570207763) (lf 5570207763)) (node (lf 31339772813337) (lf 122604942491660) (lf 31339772813337) (lf 31339772813337)) (node (lf 1925315) (lf 666609713215078412) (lf 1925315) (lf 1925315)) (node (lf 3195139) (lf 1098981670956531768) (lf 3195139) (lf 3195139))) (node (node (lf 119307280507029) (lf 8855256896282189807644) (lf 119307280507029) (lf 119307280507029)) (node (lf 1459221259681833026) (lf 122606955855914) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 16980484331) (lf 9002956940865608237068) (lf 16980484331) (lf 16980484331)) (node (lf 3522863) (lf 7453376426261984362564) (lf 3522863) (lf 3522863))) (node (node (lf 1564827) (lf 9150485876150976970798) (lf 1564827) (lf 1564827)) (node (lf 15906414733) (lf 1098986074036666436) (lf 15906414733) (lf 15906414733)) (node (lf 136905641320629) (lf 1062930883168403476) (lf 136905641320629) (lf 136905641320629)) (lf 3473761)))) (node (node (node (node (lf 1106053) (lf 3342701) (lf 1106053) (lf 1106053)) (node (lf 352291) (lf 117659958689846) (lf 352291) (lf 352291)) (node (lf 1974473) (lf 1098993770618060882) (lf 1974473) (lf 1974473)) (node (lf 7986896951) (lf 14495973414) (lf 7986896951) (lf 7986896951))) (node (node (lf 9887580933094851559428) (lf 16107724912) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 133602945179827) (lf 122604941836296) (lf 133602945179827) (lf 133602945179827)) (node (lf 1794139) (lf 97862709297160) (lf 1794139) (lf 1794139)) (node (lf 139105067180221) (lf 882803388063350834) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10182836931262867980292) (lf 9150395792063801491480) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 138001260109995) (lf 1004413777510744084) (lf 138001260109995) (lf 138001260109995)) (node (lf 7449927719) (lf 1098955282677284876) (lf 7449927719) (lf 7449927719)) (node (lf 3293453) (lf 1062964968028782648) (lf 3293453) (lf 3293453))) (node (node (lf 12550627467) (lf 8855419025868775440412) (lf 12550627467) (lf 12550627467)) (node (lf 127008023109831) (lf 107764957872184) (lf 127008023109831) (lf 127008023109831)) (node (lf 8855513644349823500462) (lf 765693304271880212) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3350935) (lf 1062958370959097926) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1155205) (lf 3375481) (lf 1155205) (lf 1155205)) (node (lf 58827026571307) (lf 9298059835337991585850) (lf 58827026571307) (lf 58827026571307)) (node (lf 14698569875) (lf 134155384815720) (lf 14698569875) (lf 14698569875)) (node (lf 70926621122617) (lf 107759119400998) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 5301723143) (lf 1134986279256424464) (lf 5301723143) (lf 5301723143)) (node (lf 33538930286613) (lf 122609103093768) (lf 33538930286613) (lf 33538930286613)) (node (lf 68725718605853) (lf 909830483788398600) (lf 68725718605853) (lf 68725718605853)) (node (lf 14093889000144529899582) (lf 882803389674061874) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 12147990677) (lf 7600959361861928157208) (lf 12147990677) (lf 12147990677)) (node (lf 68723570745373) (lf 12818251814) (lf 68723570745373) (lf 68723570745373)) (node (lf 7449976939) (lf 945832893065134092) (lf 7449976939) (lf 7449976939)) (node (lf 3490073) (lf 882808887232200764) (lf 3490073) (lf 3490073))) (node (node (lf 85837127663781805736280084) (lf 1135007169977434156) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 13490512069) (lf 134153237332024) (lf 13490512069) (lf 13490512069)) (node (lf 7852679251) (lf 81370840236052) (lf 7852679251) (lf 7852679251)) (node (lf 3195211) (lf 1099008059235991656) (lf 3195211) (lf 3195211)))) (node (node (node (lf 40133852209159) (lf 3506559) (lf 40133852209159) (lf 40133852209159)) (node (lf 59926403964941) (lf 136353804124246) (lf 59926403964941) (lf 59926403964941)) (node (lf 134154513055892) (lf 1062926485121237000) (lf 134154513055892) (lf 134154513055892)) (node (lf 8389615707) (lf 6936777505910978658346) (lf 8389615707) (lf 8389615707))) (node (node (lf 1224996691971768328) (lf 9150666003643397701648) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 31339772796967) (lf 76970042261516) (lf 31339772796967) (lf 31339772796967)) (node (lf 942187) (lf 1098989367538040840) (lf 942187) (lf 942187)) (node (lf 8658067577) (lf 1098976173398655026) (lf 8658067577) (lf 8658067577))) (node (node (lf 14429905047) (lf 1134992876326191132) (lf 14429905047) (lf 14429905047)) (node (lf 1564859) (lf 93462716678186) (lf 1564859) (lf 1564859)) (node (lf 9224444023324234301610) (lf 882782498953134092) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3326247) (lf 8707809062073997606972) (lf 3326247) (lf 3326247))) (node (node (lf 270351) (lf 1135026961187029036) (lf 270351) (lf 270351)) (node (lf 15772246155) (lf 1098983325056270396) (lf 15772246155) (lf 15772246155)) (node (lf 9224480056519836713138) (lf 9002893894868871446548) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3408215))) (node (node (node (lf 5033517067) (lf 13087653934) (lf 5033517067) (lf 5033517067)) (node (lf 1071961176664260750) (lf 9298140915524447191126) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 135804116164807) (lf 6979633160) (lf 135804116164807) (lf 135804116164807)) (node (lf 9298289549712696230074) (lf 9002857878166480322602) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5570453523) (lf 900803493190008856) (lf 5570453523) (lf 5570453523)) (node (lf 1405154423445291032) (lf 1062972117002059788) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 7852597349) (lf 7748299120674179547148) (lf 7852597349) (lf 7852597349)) (node (lf 3260675) (lf 107758314094648) (lf 3260675) (lf 3260675))) (node (node (lf 972865490711134356) (lf 9150422815860589019164) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1459221259480481796) (lf 122607492333618) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1135039063399416036) (lf 1098997065730392076) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3309875) (lf 9002902928456405270596) (lf 3309875) (lf 3309875))) (node (node (lf 1826967) (lf 100067638165556) (lf 1826967) (lf 1826967)) (node (lf 43435743043599) (lf 122610043633734) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104933028069) (lf 9003074038853966594068) (lf 139104933028069) (lf 139104933028069)) (lf 3162467)))) (node (node (node (node (lf 1204359) (lf 3408241) (lf 1204359) (lf 1204359)) (node (lf 15302295684) (lf 138550679928886) (lf 15302295684) (lf 15302295684)) (node (lf 1728595) (lf 14497079400) (lf 1728595) (lf 1728595)) (node (lf 16712130775) (lf 134148203675686) (lf 16712130775) (lf 16712130775))) (node (node (lf 9731940491) (lf 1135043458626453624) (lf 9731940491) (lf 9731940491)) (node (lf 133603213631667) (lf 14965587976) (lf 133603213631667) (lf 133603213631667)) (node (lf 51133398212635) (lf 103358120001544) (lf 51133398212635) (lf 51133398212635)) (node (lf 139104664527037) (lf 97862709346354) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10268876947) (lf 7379517368183718068248) (lf 10268876947) (lf 10268876947)) (node (lf 9224227824150619963546) (lf 122610043224084) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16577781959) (lf 9002776796880513089548) (lf 16577781959) (lf 16577781959)) (node (lf 3440913) (lf 129756868476984) (lf 3440913) (lf 3440913))) (node (node (lf 1286173) (lf 9298239962830412316700) (lf 1286173) (lf 1286173)) (node (lf 7896134315035445444742) (lf 115461539381304) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13577380161132323242088) (lf 7231925398996240449556) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3227973) (lf 115455700992082) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1006706695) (lf 3506553) (lf 1006706695) (lf 1006706695)) (node (lf 90068884532267569981440010) (lf 117661166649416) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14564352149) (lf 76968364179464) (lf 14564352149) (lf 14564352149)) (node (lf 13872496543863466164280) (lf 1098989367538040870) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 11745239183) (lf 8855247882485865283600) (lf 11745239183) (lf 11745239183)) (node (lf 11363716799950966136882) (lf 14966030344) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1827031) (lf 103361072824328) (lf 1827031) (lf 1827031)) (node (lf 2105567) (lf 891810589734125618) (lf 2105567) (lf 2105567))) (node (node (lf 5838675991) (lf 8855364980474223640600) (lf 5838675991) (lf 5838675991)) (node (lf 139100906021021) (lf 122608700391462) (lf 139100906021021) (lf 139100906021021)) (node (lf 7449960491) (lf 1062926485121597452) (lf 7449960491) (lf 7449960491)) (node (lf 3522845) (lf 7453376421863937851452) (lf 3522845) (lf 3522845))) (node (node (lf 103914386186381) (lf 13422362668) (lf 103914386186381) (lf 103914386186381)) (node (lf 118760746303684) (lf 909832140706365500) (lf 118760746303684) (lf 118760746303684)) (node (lf 8255332403) (lf 7453331363877431509012) (lf 8255332403) (lf 8255332403)) (lf 3342667))) (node (node (node (lf 40133852274697) (lf 13087408144) (lf 40133852274697) (lf 40133852274697)) (node (lf 1351139264859291660) (lf 138553095848026) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 47834326425623) (lf 81367618715656) (lf 47834326425623) (lf 47834326425623)) (node (lf 8255266907) (lf 846770192461004842) (lf 8255266907) (lf 8255266907))) (node (node (lf 10805715085) (lf 6715317487938654404632) (lf 10805715085) (lf 10805715085)) (node (lf 93696104730989123407855638) (lf 1004406080392364044) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1892581) (lf 129756868476936) (lf 1892581) (lf 1892581)) (node (lf 1056889) (lf 882808885621522488) (lf 1056889) (lf 1056889))) (node (node (lf 31337759301641) (lf 9297942725255005323292) (lf 31337759301641) (lf 31337759301641)) (node (lf 581699) (lf 1004410480452206634) (lf 581699) (lf 581699)) (node (lf 68727060930605) (lf 972886380558991372) (lf 68727060930605) (lf 68727060930605)) (node (lf 3326251) (lf 1062968271932588092) (lf 3326251) (lf 3326251))) (node (node (lf 10551816850932691550222) (lf 100067235512366) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 1941707) (lf 945863686705791044) (lf 1941707) (lf 1941707)) (node (lf 13724936103172250681444) (lf 9002920916466635718676) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3391835))) (node (node (node (lf 13624254603) (lf 13087719478) (lf 13624254603) (lf 13624254603)) (node (lf 16107552912) (lf 9298276025712291807322) (lf 16107552912) (lf 16107552912)) (node (lf 9076798002144061571222) (lf 846770192460890120) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 70926889558125) (lf 882798992432857130) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14161191059) (lf 1116976278525018136) (lf 14161191059) (lf 14161191059)) (node (lf 1531963) (lf 122605478920212) (lf 1531963) (lf 1531963)) (node (lf 7852564549) (lf 8707529812508821061644) (lf 7852564549) (lf 7852564549)) (node (lf 3326211) (lf 118760543928376) (lf 3326211) (lf 3326211))) (node (node (lf 1269787) (lf 117658213859356) (lf 1269787) (lf 1269787)) (node (lf 1876165) (lf 1004410480989077554) (lf 1876165) (lf 1876165)) (node (lf 7584211023) (lf 1062926485121990668) (lf 7584211023) (lf 7584211023)) (node (lf 3424567) (lf 8707809066472044118084) (lf 3424567) (lf 3424567))) (node (node (lf 1318945) (lf 113261777895476) (lf 1318945) (lf 1318945)) (node (lf 13893198023) (lf 118760813355082) (lf 13893198023) (lf 13893198023)) (node (lf 136905641205941) (lf 93465468026918) (lf 136905641205941) (lf 136905641205941)) (lf 3309923))))) (node (node (node (node (node (lf 155653) (lf 3260777) (lf 155653) (lf 155653)) (node (lf 270361) (lf 138550545711156) (lf 270361) (lf 270361)) (node (lf 16040714383) (lf 118761350226002) (lf 16040714383) (lf 16040714383)) (node (lf 9298276040563618513076) (lf 1062947375842476070) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 7453250302387237781643) (lf 13825064995) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 63225878437907) (lf 122609103093823) (lf 63225878437907) (lf 63225878437907)) (node (lf 14564384921) (lf 1062942977795899400) (lf 14564384921) (lf 14564384921)) (node (lf 68727329235005) (lf 118758665060394) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14161436819) (lf 6715425574329711493144) (lf 14161436819) (lf 14161436819)) (node (lf 94905178124558541550600218) (lf 105013293023252) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2007269) (lf 882782497342275596) (lf 2007269) (lf 2007269)) (node (lf 3227913) (lf 118760812396600) (lf 3227913) (lf 3227913))) (node (node (lf 6107389979) (lf 8043681221830785957916) (lf 6107389979) (lf 6107389979)) (node (lf 98531217785703672605851654) (lf 122607492628530) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175194347) (lf 846758097832951828) (lf 16175194347) (lf 16175194347)) (node (lf 3359035) (lf 1098986069003305028) (lf 3359035) (lf 3359035)))) (node (node (node (lf 872488965) (lf 3424627) (lf 872488965) (lf 872488965)) (node (lf 10846928735012479320070) (lf 109963645616186) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12470404365078690807826) (lf 134155385634932) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16577781943) (lf 103360267517990) (lf 16577781943) (lf 16577781943))) (node (node (lf 702640716170477700) (lf 9297843639466133225488) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1089973376620322962) (lf 12818251784) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1126021967331868874) (lf 14495973384) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1139548161054703804) (lf 972880885550907442) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 99516339658901) (lf 109961363914776) (lf 99516339658901) (lf 99516339658901)) (node (lf 68723570860085) (lf 1062972117538930708) (lf 68723570860085) (lf 68723570860085)) (node (lf 62129454227529) (lf 972875385442549772) (lf 62129454227529) (lf 62129454227529)) (node (lf 3227925) (lf 129749620686904) (lf 3227925) (lf 3227925))) (node (node (lf 51129505521677) (lf 1116988373152940076) (lf 51129505521677) (lf 51129505521677)) (node (lf 57729259987013) (lf 12818546744) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175194349) (lf 846758097833099284) (lf 16175194349) (lf 16175194349)) (node (lf 3211591) (lf 134154915053660) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4764917767) (lf 3416479) (lf 4764917767) (lf 4764917767)) (node (lf 102266259726474) (lf 117661569302606) (lf 102266259726474) (lf 102266259726474)) (node (lf 14564237461) (lf 882782497342062600) (lf 14564237461) (lf 14564237461)) (node (lf 1153058410315284696) (lf 134154915053606) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 13892968591) (lf 117657408552976) (lf 13892968591) (lf 13892968591)) (node (lf 16443154611) (lf 134153237331976) (lf 16443154611) (lf 16443154611)) (node (lf 193522637176864) (lf 107759119400968) (lf 193522637176864) (lf 193522637176864)) (node (lf 2056383) (lf 8707809056576439468082) (lf 2056383) (lf 2056383))) (node (node (lf 10268893319) (lf 9298140881439586730008) (lf 10268893319) (lf 10268893319)) (node (lf 138551150198940) (lf 14966030374) (lf 138551150198940) (lf 138551150198940)) (node (lf 16846266603) (lf 846753701934104588) (lf 16846266603) (lf 16846266603)) (node (lf 3490079) (lf 972888582803505212) (lf 3490079) (lf 3490079))) (node (node (lf 6936696433977169445004) (lf 16643981356) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12175256455500754599946) (lf 105015977672764) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16443662547) (lf 8707709960891962720276) (lf 16443662547) (lf 16443662547)) (lf 3539279))) (node (node (node (lf 9740205143287027277828) (lf 10469531676) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 61026049777679) (lf 9150512912042392404040) (lf 61026049777679) (lf 61026049777679)) (node (lf 1540295949585793046) (lf 81370839941128) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 16980599003) (lf 93464662835242) (lf 16980599003) (lf 16980599003))) (node (node (lf 1543675923) (lf 8043483061248158040088) (lf 1543675923) (lf 1543675923)) (node (lf 135252682399922) (lf 118760074739724) (lf 135252682399922) (lf 135252682399922)) (node (lf 1990887) (lf 129749620686856) (lf 1990887) (lf 1990887)) (node (lf 141304157634800) (lf 103360267518008) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 10330428896601853558792) (lf 8855247889082935050268) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1663171) (lf 122610043404330) (lf 1663171) (lf 1663171)) (node (lf 13429788191944845590572) (lf 909804097522712588) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3440943) (lf 1062952873401057340) (lf 3440943) (lf 3440943))) (node (node (lf 1826977) (lf 131953073193006) (lf 1826977) (lf 1826977)) (node (lf 1941701) (lf 122608700686404) (lf 1941701) (lf 1941701)) (node (lf 13724936103172250566708) (lf 1062968269248233492) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 3375457)))) (node (node (node (node (lf 155659) (lf 3244397) (lf 155659) (lf 155659)) (node (lf 10805780625) (lf 9150422830154240180278) (lf 10805780625) (lf 10805780625)) (node (lf 1695889) (lf 122609640210514) (lf 1695889) (lf 1695889)) (node (lf 8121147479) (lf 108856349229094) (lf 8121147479) (lf 8121147479))) (node (node (lf 24740957888523) (lf 14631329882) (lf 24740957888523) (lf 24740957888523)) (node (lf 92487031319405306755432466) (lf 14966128703) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16711884953) (lf 882803388063301640) (lf 16711884953) (lf 16711884953)) (node (lf 114852675792889672121417788) (lf 1098971775352242218) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10182728842672787832836) (lf 7600869289869380583448) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 103916399583387) (lf 882810540257738772) (lf 103916399583387) (lf 103916399583387)) (node (lf 7986815079) (lf 118756651352076) (lf 7986815079) (lf 7986815079)) (node (lf 3178765) (lf 118761349333048) (lf 3178765) (lf 3178765))) (node (node (lf 14698127515) (lf 8043708243428550230044) (lf 14698127515) (lf 14698127515)) (node (lf 113812943986823) (lf 1099000916571226162) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040911055) (lf 81370840088596) (lf 16040911055) (lf 16040911055)) (node (lf 3506491) (lf 118760544206918) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630618117) (lf 3309941) (lf 4630618117) (lf 4630618117)) (node (lf 1400875) (lf 136351925076026) (lf 1400875) (lf 1400875)) (node (lf 16309215443) (lf 129755190755432) (lf 16309215443) (lf 16309215443)) (node (lf 66528440393833) (lf 909834881834975270) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 3154255887) (lf 9664036880) (lf 3154255887) (lf 3154255887)) (node (lf 33538661834773) (lf 107764957872136) (lf 33538661834773) (lf 33538661834773)) (node (lf 9224371956382669815962) (lf 134148203675656) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056879) (lf 9002857882564526833714) (lf 1056879) (lf 1056879))) (node (node (lf 12147957909) (lf 131951596797976) (lf 12147957909) (lf 12147957909)) (node (lf 33538661785629) (lf 122606955348006) (lf 33538661785629) (lf 33538661785629)) (node (lf 13282160193960349040712) (lf 882782497342423052) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3375385) (lf 7453367414664683094076) (lf 3375385) (lf 3375385))) (node (node (lf 51131384569869) (lf 12214255660) (lf 51131384569869) (lf 51131384569869)) (node (lf 1477237857281687620) (lf 129755190755384) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 2105585) (lf 945837291111645204) (lf 2105585) (lf 2105585)) (node (lf 3457353) (lf 129749620686940) (lf 3457353) (lf 3457353)))) (node (node (node (lf 108861718642823) (lf 3408255) (lf 108861718642823) (lf 108861718642823)) (node (lf 1053944579064422538) (lf 138552290541646) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 118761350267028) (lf 118756651139080) (lf 118761350267028) (lf 118761350267028)) (node (lf 140754200477912) (lf 134148204068902) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 1224988445433233416) (lf 138548129792016) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 16443154581) (lf 105012756004876) (lf 16443154581) (lf 16443154581)) (node (lf 942181) (lf 108857825738760) (lf 942181) (lf 942181)) (node (lf 1958079) (lf 1062968271261499442) (lf 1958079) (lf 1958079))) (node (node (lf 14429642899) (lf 10469343260) (lf 14429642899) (lf 14429642899)) (node (lf 516155) (lf 129757338239014) (lf 516155) (lf 516155)) (node (lf 16846250187) (lf 7305793435686459179020) (lf 16846250187) (lf 16846250187)) (node (lf 3227943) (lf 972892980850081852) (lf 3227943) (lf 3227943))) (node (node (lf 846763051944411276) (lf 1135020364117164076) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 13893197963) (lf 122608163815484) (lf 13893197963) (lf 13893197963)) (node (lf 16846315731) (lf 972885281584218132) (lf 16846315731) (lf 16846315731)) (lf 3293523))) (node (node (node (lf 2885804043) (lf 360483) (lf 2885804043) (lf 2885804043)) (node (lf 11745452175) (lf 8855401038958056620110) (lf 11745452175) (lf 11745452175)) (node (lf 135804250415303) (lf 103358119854088) (lf 135804250415303) (lf 135804250415303)) (node (lf 16846250203) (lf 7231970447087142141994) (lf 16846250203) (lf 16846250203))) (node (node (lf 5570224147) (lf 783709901133545496) (lf 5570224147) (lf 5570224147)) (node (lf 66524279136309) (lf 105012756545548) (lf 66524279136309) (lf 66524279136309)) (node (lf 1089999768121016514) (lf 666609714423037964) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3219847) (lf 891820483057057848) (lf 3219847) (lf 3219847))) (node (node (lf 119307817394325) (lf 9297978754052024352796) (lf 119307817394325) (lf 119307817394325)) (node (lf 1459205866317692932) (lf 1062972119015325738) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 139104396091621) (lf 118756651794444) (lf 139104396091621) (lf 139104396091621)) (node (lf 3162419) (lf 972886384317087812) (lf 3162419) (lf 3162419))) (node (node (lf 1826971) (lf 9298059828740921819182) (lf 1826971) (lf 1826971)) (node (lf 129755929673868) (lf 1099000917779185732) (lf 129755929673868) (lf 129755929673868)) (node (lf 16980549875) (lf 1098959680724238356) (lf 16980549875) (lf 16980549875)) (lf 3490145)))) (node (node (node (node (lf 1138821) (lf 3211631) (lf 1138821) (lf 1138821)) (node (lf 417827) (lf 119858981978166) (lf 417827) (lf 417827)) (node (lf 1646737) (lf 1099000918718709842) (lf 1646737) (lf 1646737)) (node (lf 7986667575) (lf 6174474278) (lf 7986667575) (lf 7986667575))) (node (node (lf 9887652990688889487364) (lf 16644595832) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 102816485367955) (lf 105013292728328) (lf 102816485367955) (lf 102816485367955)) (node (lf 51133398278219) (lf 97863514603528) (lf 51133398278219) (lf 51133398278219)) (node (lf 141304224719085) (lf 909824986230226994) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10182836931263069331460) (lf 9297969744653746339864) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 7010609527555859234970) (lf 945860935041040404) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7986798631) (lf 765688906225369100) (lf 7986798631) (lf 7986798631)) (node (lf 3326221) (lf 1098993765584617528) (lf 3326221) (lf 3326221))) (node (node (lf 14698111115) (lf 9150566931048665137180) (lf 14698111115) (lf 14698111115)) (node (lf 118211393151111) (lf 122608700391480) (lf 118211393151111) (lf 118211393151111)) (node (lf 1974385) (lf 6936741465019331723284) (lf 1974385) (lf 1974385)) (node (lf 3547567) (lf 1062958370959196230) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1220741) (lf 3408249) (lf 1220741) (lf 1220741)) (node (lf 58827831894059) (lf 9298140900131284402234) (lf 58827831894059) (lf 58827831894059)) (node (lf 8929206034056095482002) (lf 1099008064269221996) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528306077753) (lf 1062957271447273510) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5301985295) (lf 95667175669776) (lf 5301985295) (lf 5301985295)) (node (lf 64325524332597) (lf 122609640030216) (lf 64325524332597) (lf 64325524332597)) (node (lf 8389369885) (lf 945859281344233480) (lf 8389369885) (lf 8389369885)) (node (lf 2105595) (lf 882803390479368242) (lf 2105595) (lf 2105595))) (node (node (lf 6641530511650192507012) (lf 7896107267041817853976) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11658617006051033448476) (lf 14965735462) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 7315742795) (lf 118756651499532) (lf 7315742795) (lf 7315742795)) (node (lf 3522841) (lf 882808888037507132) (lf 3522841) (lf 3522841))) (node (node (lf 85837127663781805736280076) (lf 12482723884) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 119310502125765) (lf 134155384815672) (lf 119310502125765) (lf 119310502125765)) (node (lf 7852679219) (lf 1062930883168108564) (lf 7852679219) (lf 7852679219)) (lf 3244363))) (node (node (node (lf 13745036271621) (lf 3539327) (lf 13745036271621) (lf 13745036271621)) (node (lf 59927477723149) (lf 138552827412566) (lf 59927477723149) (lf 59927477723149)) (node (lf 134154915709076) (lf 1098955282677071880) (lf 134154915709076) (lf 134154915709076)) (node (lf 8389615675) (lf 7748434245155675324458) (lf 8389615675) (lf 8389615675))) (node (node (lf 9731956877) (lf 9298239956233342550032) (lf 9731956877) (lf 9731956877)) (node (lf 31339772698647) (lf 105012756152332) (lf 31339772698647) (lf 31339772698647)) (node (lf 876579) (lf 115455700910088) (lf 876579) (lf 876579)) (node (lf 8658067569) (lf 1062947375842918450) (lf 8658067569) (lf 8658067569))) (node (node (lf 7896026202252887867526) (lf 95667980976156) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564855) (lf 105014769418282) (lf 1564855) (lf 1564855)) (node (lf 1941613) (lf 882782499758440460) (lf 1941613) (lf 1941613)) (node (lf 3162411) (lf 9002956967253887303740) (lf 3162411) (lf 3162411))) (node (node (lf 221207) (lf 1117024657037197356) (lf 221207) (lf 221207)) (node (lf 120410416439435) (lf 1099000917242314812) (lf 120410416439435) (lf 120410416439435)) (node (lf 2007157) (lf 891794097059708948) (lf 2007157) (lf 2007157)) (lf 3424599))) (node (node (node (lf 9597722763) (lf 12080021539) (lf 9597722763) (lf 9597722763)) (node (lf 1433745) (lf 9150666042126304673878) (lf 1433745) (lf 1433745)) (node (lf 118211661586583) (lf 129749620146184) (lf 118211661586583) (lf 118211661586583)) (node (lf 2072701) (lf 7305793452179133595690) (lf 2072701) (lf 2072701))) (node (node (lf 10134659219) (lf 927825091356885016) (lf 10134659219) (lf 10134659219)) (node (lf 1405189058262908980) (lf 1098983321835044876) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 7047258181) (lf 972858892767887372) (lf 7047258181) (lf 7047258181)) (node (lf 3285391) (lf 107759119401016) (lf 3285391) (lf 3285391))) (node (node (lf 118757524684948) (lf 9297996768450533867548) (lf 118757524684948) (lf 118757524684948)) (node (lf 1646789) (lf 860290894866645042) (lf 1646789) (lf 1646789)) (node (lf 1957999) (lf 76972794019852) (lf 1957999) (lf 1957999)) (node (lf 3326259) (lf 909834883848290372) (lf 3326259) (lf 3326259))) (node (node (lf 1564815) (lf 102266661453876) (lf 1564815) (lf 1564815)) (node (lf 1504262753983479878) (lf 122608834904134) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 16980582645) (lf 93462246801446) (lf 16980582645) (lf 16980582645)) (lf 3195235)))) (node (node (node (node (lf 1204363) (lf 3457393) (lf 1204363) (lf 1204363)) (node (lf 30239724199943) (lf 7896107283534492270646) (lf 30239724199943) (lf 30239724199943)) (node (lf 50033618214931) (lf 14967046248) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712130743) (lf 882808885621522470) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537246859) (lf 5756068777307456864272) (lf 10537246859) (lf 10537246859)) (node (lf 837769598330101906) (lf 105014769303560) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 67626072694859) (lf 107756703383560) (lf 67626072694859) (lf 67626072694859)) (node (lf 1153060609606975724) (lf 97863514652722) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 99516339626131) (lf 8043600154838469885976) (lf 99516339626131) (lf 99516339626131)) (node (lf 9224227823600260169882) (lf 122605479362580) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 135255904018630) (lf 801717703244398604) (lf 135255904018630) (lf 135255904018630)) (node (lf 3457297) (lf 134154915053624) (lf 3457297) (lf 3457297))) (node (node (lf 15944730714125) (lf 9298275991627431346204) (lf 15944730714125) (lf 15944730714125)) (node (lf 8486430125394151096454) (lf 122609640030264) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1657386792662171752) (lf 801722103706828820) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3260741) (lf 1062964968028962898) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1543577607) (lf 3539321) (lf 1543577607) (lf 1543577607)) (node (lf 102816082649227) (lf 119860189937736) (lf 102816082649227) (lf 102816082649227)) (node (lf 16443400389) (lf 765688905285599240) (lf 16443400389) (lf 16443400389)) (node (lf 13872528070710259417144) (lf 115454895603750) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 11745222795) (lf 100065222246416) (lf 11745222795) (lf 11745222795)) (node (lf 12685058227) (lf 12818645000) (lf 12685058227) (lf 12685058227)) (node (lf 1827023) (lf 1062952873400696840) (lf 1827023) (lf 1827023)) (node (lf 2105535) (lf 7748542335944778924082) (lf 2105535) (lf 2105535))) (node (node (lf 3691175955) (lf 8855401009271242670104) (lf 3691175955) (lf 3691175955)) (node (lf 139100905971869) (lf 122608834625574) (lf 139100905971869) (lf 139100905971869)) (node (lf 8255266891) (lf 1098955282677432332) (lf 8255266891) (lf 8255266891)) (node (lf 3359007) (lf 7748524327043827548220) (lf 3359007) (lf 3359007))) (node (node (lf 88521223348365) (lf 13825065004) (lf 88521223348365) (lf 88521223348365)) (node (lf 1663051) (lf 1004413780195098684) (lf 1663051) (lf 1663051)) (node (lf 7718199347) (lf 7748479269057321205780) (lf 7718199347) (lf 7718199347)) (lf 3359055))) (node (node (node (lf 9739988966106397196292) (lf 702645107102547992) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11068532865973856059404) (lf 136355548954736) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 65426781003799) (lf 846758097832804360) (lf 65426781003799) (lf 65426781003799)) (node (lf 8255266875) (lf 882798990016839722) (lf 8255266875) (lf 8255266875))) (node (node (lf 10805715085) (lf 6862891440528599253016) (lf 10805715085) (lf 10805715085)) (node (lf 93696104730989123407757334) (lf 882810539720867852) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1925349) (lf 134154915053576) (lf 1925349) (lf 1925349)) (node (lf 1056881) (lf 891816085010481208) (lf 1056881) (lf 1056881))) (node (node (lf 18143619751945) (lf 6715425576528734748700) (lf 18143619751945) (lf 18143619751945)) (node (lf 614467) (lf 1004411579963850794) (lf 614467) (lf 614467)) (node (lf 68726792429613) (lf 891789698207891468) (lf 68726792429613) (lf 68726792429613)) (node (lf 3391789) (lf 1098997068951617596) (lf 3391789) (lf 3391789))) (node (node (lf 1319067) (lf 109962840309806) (lf 1319067) (lf 1319067)) (node (lf 1663117) (lf 1004418178778546244) (lf 1663117) (lf 1663117)) (node (lf 112434676557187077582389300) (lf 945837292588253204) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 3440987))) (node (node (node (lf 11476787339) (lf 13087752250) (lf 11476787339) (lf 11476787339)) (node (lf 1466419) (lf 9298276037806919712880) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061472918) (lf 882798990016725000) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 70926889558109) (lf 8707746001783609655338) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 12013723795) (lf 1134990677302935576) (lf 12013723795) (lf 12013723795)) (node (lf 33539064487979) (lf 860280997248581652) (lf 33539064487979) (lf 33539064487979)) (node (lf 16443613413) (lf 9002677717688710758412) (lf 16443613413) (lf 16443613413)) (node (lf 3350935) (lf 108857825738808) (lf 3350935) (lf 3350935))) (node (node (lf 1946378259) (lf 119857237147676) (lf 1946378259) (lf 1946378259)) (node (lf 1613957) (lf 1004413779524010034) (lf 1613957) (lf 1613957)) (node (lf 7584210991) (lf 1098955282677825548) (lf 7584210991) (lf 7584210991)) (node (lf 3506487) (lf 118760409989188) (lf 3506487) (lf 3506487))) (node (node (lf 2214830105) (lf 117659824472116) (lf 2214830105) (lf 2214830105)) (node (lf 16040714443) (lf 122610043666506) (lf 16040714443) (lf 16040714443)) (node (lf 16712114357) (lf 1098971775351734310) (lf 16712114357) (lf 16712114357)) (lf 3342691))))) (node (node (node (node (node (lf 286725) (lf 3309929) (lf 286725) (lf 286725)) (node (lf 270353) (lf 9298059832039456702516) (lf 270353) (lf 270353)) (node (lf 8781650092016033906830) (lf 122610043732050) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2023543) (lf 1098976173398310950) (lf 2023543) (lf 2023543))) (node (node (lf 1155085) (lf 13825065027) (lf 1155085) (lf 1155085)) (node (lf 92484965266054652776169490) (lf 122609640030271) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 136903762043081) (lf 1098971775351734280) (lf 136903762043081) (lf 136903762043081)) (node (lf 68726792364093) (lf 118758665158698) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 7748434236364146507923) (lf 6862999526919656341528) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916399648939) (lf 122605479067668) (lf 103916399648939) (lf 103916399648939)) (node (lf 1876165) (lf 891789696731234316) (lf 1876165) (lf 1876165)) (node (lf 3260681) (lf 111056849027128) (lf 3260681) (lf 3260681))) (node (node (lf 10537361555) (lf 9150485866255372320796) (lf 10537361555) (lf 10537361555)) (node (lf 98531217821732469624815622) (lf 105015306682418) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175194343) (lf 882786895388786708) (lf 16175194343) (lf 16175194343)) (node (lf 3391803) (lf 1062957271447568452) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1409359877) (lf 3178869) (lf 1409359877) (lf 1409359877)) (node (lf 10847144907794593103878) (lf 113262180548666) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12470512451469747699730) (lf 14966128732) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577650871) (lf 103361072824358) (lf 16577650871) (lf 16577650871))) (node (node (lf 1171471) (lf 85771570872336) (lf 1171471) (lf 1171471)) (node (lf 1482805) (lf 14965735432) (lf 1482805) (lf 1482805)) (node (lf 999919527894007962) (lf 6174474248) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 1153060609204256956) (lf 846774592655032370) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 10537345173) (lf 113259898847256) (lf 10537345173) (lf 10537345173)) (node (lf 33539064438813) (lf 1098983322371915796) (lf 33539064438813) (lf 33539064438813)) (node (lf 66527500738633) (lf 801717706465624076) (lf 66527500738633) (lf 66527500738633)) (node (lf 3277077) (lf 134148204068920) (lf 3277077) (lf 3277077))) (node (node (lf 33537050976269) (lf 1135002771930857516) (lf 33537050976269) (lf 33537050976269)) (node (lf 40136939708425) (lf 14966030392) (lf 40136939708425) (lf 40136939708425)) (node (lf 1974511) (lf 882786895388934164) (lf 1974511) (lf 1974511)) (node (lf 3293511) (lf 129756868477032) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4765048839) (lf 3506557) (lf 4765048839) (lf 4765048839)) (node (lf 128655344124075) (lf 119860592590926) (lf 128655344124075) (lf 128655344124075)) (node (lf 16443449493) (lf 891789696731021320) (lf 16443449493) (lf 16443449493)) (node (lf 140754200477940) (lf 6980075558) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1187857) (lf 119856431841296) (lf 1187857) (lf 1187857)) (node (lf 134702322573461) (lf 134155384815624) (lf 134702322573461) (lf 134702322573461)) (node (lf 23623368736) (lf 1062957271447273480) (lf 23623368736) (lf 23623368736)) (node (lf 2023663) (lf 9002956961756329164850) (lf 2023663) (lf 2023663))) (node (node (lf 12282175639) (lf 9150666008041444212760) (lf 12282175639) (lf 12282175639)) (node (lf 1135011022429913244) (lf 12818645030) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 15906726091) (lf 846753702739410956) (lf 15906726091) (lf 15906726091)) (node (lf 3522847) (lf 909830485801779260) (lf 3522847) (lf 3522847))) (node (node (lf 720662262378037388) (lf 16912449580) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12175328513094792527882) (lf 122608163717180) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16443662515) (lf 9002857866071852417044) (lf 16443662515) (lf 16443662515)) (lf 3162451))) (node (node (node (lf 1138699) (lf 13087506460) (lf 1138699) (lf 1138699)) (node (lf 11142328850567594852366) (lf 9298140907827865796680) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 119311441748167) (lf 1062930883167813640) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980598971) (lf 93465468141610) (lf 16980598971) (lf 16980598971))) (node (node (lf 1812111379) (lf 8855139800492854706200) (lf 1812111379) (lf 1812111379)) (node (lf 1107989974220161174) (lf 122610043158540) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1892547) (lf 134148204068872) (lf 1892547) (lf 1892547)) (node (lf 3162371) (lf 103361072824376) (lf 3162371) (lf 3162371))) (node (node (lf 10330428900450345598984) (lf 6863008536317934354460) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1728707) (lf 122606955757610) (lf 1728707) (lf 1728707)) (node (lf 13429788193594314358828) (lf 9002920912068589207564) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3457327) (lf 1098981670956892220) (lf 3457327) (lf 3457327))) (node (node (lf 1269911) (lf 136351119769646) (lf 1269911) (lf 1269911)) (node (lf 1613965) (lf 1062957277017636932) (lf 1613965) (lf 1613965)) (node (lf 139104933028083) (lf 1098997066267262996) (lf 139104933028083) (lf 139104933028083)) (lf 3408225)))) (node (node (node (node (lf 286739) (lf 3260781) (lf 286739) (lf 286739)) (node (lf 88521156264080) (lf 109963377180726) (lf 88521156264080) (lf 88521156264080)) (node (lf 16174932169) (lf 1062964973599031378) (lf 16174932169) (lf 16174932169)) (node (lf 8121147447) (lf 111055640920102) (lf 8121147447) (lf 8121147447))) (node (node (lf 24740152582149) (lf 16107044899) (lf 24740152582149) (lf 24740152582149)) (node (lf 102816619602099) (lf 129757338239039) (lf 102816619602099) (lf 102816619602099)) (node (lf 136903761928345) (lf 891810587452260360) (lf 136903761928345) (lf 136903761928345)) (node (lf 139105067245805) (lf 9003074050948594499626) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10182836931263069331474) (lf 8043591147639215128600) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 138001394393259) (lf 1004410478975811604) (lf 138001394393259) (lf 138001394393259)) (node (lf 7047274567) (lf 76972793577484) (lf 7047274567) (lf 7047274567)) (node (lf 3244301) (lf 115454895603768) (lf 3244301) (lf 3244301))) (node (node (lf 12550627475) (lf 8043744272225569259548) (lf 12550627475) (lf 12550627475)) (node (lf 127008023060679) (lf 105015977410616) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911023) (lf 1062930883167961108) (lf 16040911023) (lf 16040911023)) (node (lf 3522875) (lf 1062968272603676742) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630683653) (lf 3342709) (lf 4630683653) (lf 4630683653)) (node (lf 32438747504683) (lf 138550948364346) (lf 32438747504683) (lf 32438747504683)) (node (lf 14430134419) (lf 129757338239080) (lf 14430134419) (lf 14430134419)) (node (lf 66528440393785) (lf 118760409694246) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 5301739535) (lf 927820693310373904) (lf 5301739535) (lf 5301739535)) (node (lf 64325524299827) (lf 122608700391432) (lf 64325524299827) (lf 64325524299827)) (node (lf 8389369947) (lf 882808885621522440) (lf 8389369947) (lf 8389369947)) (node (lf 1007727) (lf 7305793456577180106802) (lf 1007727) (lf 1007727))) (node (node (lf 99516339626117) (lf 136349643374616) (lf 99516339626117) (lf 99516339626117)) (node (lf 68723570810925) (lf 105015306240038) (lf 68723570810925) (lf 68723570810925)) (node (lf 13282196222757368004680) (lf 891789696731381772) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3424537) (lf 7748515319844572790844) (lf 3424537) (lf 3424537))) (node (node (lf 85835946946058649289785356) (lf 963870381587218476) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1477220814650114056) (lf 129757338239032) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1990771) (lf 118757188370452) (lf 1990771) (lf 1990771)) (node (lf 3539273) (lf 134148204068956) (lf 3539273) (lf 3539273)))) (node (node (node (lf 13745036271623) (lf 3441023) (lf 13745036271623) (lf 13745036271623)) (node (lf 33538124898317) (lf 119861129461846) (lf 33538124898317) (lf 33538124898317)) (node (lf 134154915823764) (lf 76971988058120) (lf 134154915823764) (lf 134154915823764)) (node (lf 140754200461528) (lf 1099008059235991590) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 1224996691971784716) (lf 9150485859658302554128) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1098981675319574676) (lf 122604942049292) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 876647) (lf 1062958370958917640) (lf 876647) (lf 876647)) (node (lf 9445859000902036996286) (lf 1098997068280528946) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12282159239) (lf 900805692213264412) (lf 12282159239) (lf 12282159239)) (node (lf 516151) (lf 134153237332006) (lf 516151) (lf 516151)) (node (lf 16846250155) (lf 7453367388276404027404) (lf 16846250155) (lf 16846250155)) (node (lf 3260711) (lf 945859282015502396) (lf 3260711) (lf 3260711))) (node (node (lf 846764701413179532) (lf 1117010363385823276) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 15772377291) (lf 1062954528037240892) (lf 15772377291) (lf 15772377291)) (node (lf 16846315699) (lf 882786897804951572) (lf 16846315699) (lf 16846315699)) (lf 3342675))) (node (node (node (lf 2885902347) (lf 548908) (lf 2885902347) (lf 2885902347)) (node (lf 16040452267) (lf 9298122896727891165262) (lf 16040452267) (lf 16040452267)) (node (lf 119311441649815) (lf 111055640772616) (lf 119311441649815) (lf 119311441649815)) (node (lf 16846250171) (lf 972880885014036522) (lf 16846250171) (lf 16846250171))) (node (node (lf 3422773267) (lf 819738698689380376) (lf 3422773267) (lf 3422773267)) (node (lf 66524279136281) (lf 122604942589964) (lf 66524279136281) (lf 66524279136281)) (node (lf 1876069) (lf 7231790286609372577804) (lf 1876069) (lf 1876069)) (node (lf 3227907) (lf 909834881834975288) (lf 3227907) (lf 3227907))) (node (node (lf 87971199107220) (lf 102265050841116) (lf 87971199107220) (lf 87971199107220)) (node (lf 11953940559313576148996) (lf 1099000916034355242) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16980517101) (lf 118756651892748) (lf 16980517101) (lf 16980517101)) (node (lf 3195187) (lf 891820484533469252) (lf 3195187) (lf 3195187))) (node (node (lf 1237135) (lf 9150512897748741242926) (lf 1237135) (lf 1237135)) (node (lf 1695823) (lf 1004413780866187334) (lf 1695823) (lf 1695823)) (node (lf 139104664576181) (lf 1062930883168501780) (lf 139104664576181) (lf 139104664576181)) (lf 3514795)))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (node (lf 1482885) (lf 131953610063926) (lf 1482885) (lf 1482885)) (node (lf 1974417) (lf 14497079388) (lf 1974417) (lf 1974417)) (node (lf 16712130803) (lf 6979780646) (lf 16712130803) (lf 16712130803))) (node (node (lf 9887652997285959254020) (lf 16913031292) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 133603213615283) (lf 122605478772744) (lf 133603213615283) (lf 133603213615283)) (node (lf 51133398278171) (lf 1062947375842476040) (lf 51133398278171) (lf 51133398278171)) (node (lf 141304224719037) (lf 945853783786061874) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 86321931657363) (lf 6863008534118911098904) (lf 86321931657363) (lf 86321931657363)) (node (lf 9224227824150620029098) (lf 1004418175557320724) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6912794663) (lf 7231889365801174908940) (lf 6912794663) (lf 6912794663)) (node (lf 3375377) (lf 14496268344) (lf 3375377) (lf 3375377))) (node (node (lf 14698373275) (lf 9298140883638609985564) (lf 14698373275) (lf 14698373275)) (node (lf 127007486173319) (lf 122608834625592) (lf 127007486173319) (lf 127007486173319)) (node (lf 62129856946281) (lf 801722101290909716) (lf 62129856946281) (lf 62129856946281)) (node (lf 3178821) (lf 1098987168515031110) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1613957) (lf 3424633) (lf 1613957) (lf 1613957)) (node (lf 90068884478223274941366282) (lf 9298276008120105762874) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14564352197) (lf 1099008066416705644) (lf 14564352197) (lf 14564352197)) (node (lf 13872528070710259515496) (lf 1098986069003108390) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 9731956875) (lf 7379481334988652527632) (lf 9731956875) (lf 9731956875)) (node (lf 64325255864341) (lf 14497079304) (lf 64325255864341) (lf 64325255864341)) (node (lf 1567320846287716380) (lf 118759872757768) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 2105591) (lf 8707746006181656166450) (lf 2105591) (lf 2105591))) (node (node (lf 1237015) (lf 9298059816646293913624) (lf 1237015) (lf 1237015)) (node (lf 103916399665309) (lf 105015977410598) (lf 103916399665309) (lf 103916399665309)) (node (lf 7315742763) (lf 76971988418572) (lf 7315742763) (lf 7315742763)) (node (lf 3391773) (lf 8707746011679214305340) (lf 3391773) (lf 3391773))) (node (node (lf 86322065875085) (lf 900822184887795756) (lf 86322065875085) (lf 86322065875085)) (node (lf 14564270279) (lf 882810542942093372) (lf 14564270279) (lf 14564270279)) (node (lf 7986896947) (lf 1098959680723943444) (lf 7986896947) (lf 7986896947)) (lf 3260747))) (node (node (node (lf 40133315338245) (lf 9663963152) (lf 40133315338245) (lf 40133315338245)) (node (lf 1351112876580225036) (lf 131956025983066) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 1761367) (lf 765693303332175880) (lf 1761367) (lf 1761367)) (node (lf 8255332443) (lf 801734199140040746) (lf 8255332443) (lf 8255332443))) (node (node (lf 9731956877) (lf 9298275985030361579536) (lf 9731956877) (lf 9731956877)) (node (lf 30239992635415) (lf 122604942196748) (lf 30239992635415) (lf 30239992635415)) (node (lf 942115) (lf 1098993765584617480) (lf 942115) (lf 942115)) (node (lf 1056893) (lf 1098976173398753330) (lf 1056893) (lf 1056893))) (node (node (lf 1253401) (lf 7379481341585722294300) (lf 1253401) (lf 1253401)) (node (lf 1564847) (lf 122606955462698) (lf 1564847) (lf 1564847)) (node (lf 62129722712109) (lf 8707745985290935238668) (lf 62129722712109) (lf 62129722712109)) (node (lf 3244331) (lf 118759873019964) (lf 3244331) (lf 3244331))) (node (node (lf 221199) (lf 1135043453861691436) (lf 221199) (lf 221199)) (node (lf 8634058124478159274122) (lf 909834889686761540) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727597867123) (lf 8707754996888236507156) (lf 68727597867123) (lf 68727597867123)) (lf 3490135))) (node (node (node (lf 10403029131) (lf 13087703092) (lf 10403029131) (lf 10403029131)) (node (lf 1974447) (lf 9298276023513268551766) (lf 1974447) (lf 1974447)) (node (lf 135804116066455) (lf 134148203528200) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727732084845) (lf 7453367404769078444074) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10403094675) (lf 963853888912719896) (lf 10403094675) (lf 10403094675)) (node (lf 11511308765289750364184) (lf 1099000914021089292) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 7852630117) (lf 666609716838957068) (lf 7852630117) (lf 7852630117)) (node (lf 3293443) (lf 1062957271447273528) (lf 3293443) (lf 3293443))) (node (node (lf 118757994471574) (lf 109961632350236) (lf 118757994471574) (lf 118757994471574)) (node (lf 15369576645) (lf 1004406082942500914) (lf 15369576645) (lf 15369576645)) (node (lf 7584211051) (lf 1062926485121892364) (lf 7584211051) (lf 7584211051)) (node (lf 3391797) (lf 8707773037675025088580) (lf 3391797) (lf 3391797))) (node (node (lf 1826959) (lf 9297996781644673400884) (lf 1826959) (lf 1826959)) (node (lf 1504262753983479822) (lf 1062972120894373958) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 139104933028021) (lf 846770192460890150) (lf 139104933028021) (lf 139104933028021)) (lf 3228003)))) (node (node (node (node (lf 1597579) (lf 3482023) (lf 1597579) (lf 1597579)) (node (lf 56628540203047) (lf 9298059833138968330294) (lf 56628540203047) (lf 56628540203047)) (node (lf 63227757748243) (lf 129756869156972) (lf 63227757748243) (lf 63227757748243)) (node (lf 16577880279) (lf 891816085010481190) (lf 16577880279) (lf 16577880279))) (node (node (lf 86321394720901) (lf 83572547584016) (lf 86321394720901) (lf 86321394720901)) (node (lf 1089973376620331187) (lf 105015306240008) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 12765696388745191374874) (lf 108856349229064) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 9445872513900345131196) (lf 1062947375842525234) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10537312403) (lf 102264782405656) (lf 10537312403) (lf 10537312403)) (node (lf 1548349) (lf 105013293416468) (lf 1548349) (lf 1548349)) (node (lf 66528037642343) (lf 6936777489418304241676) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522833) (lf 6980075576) (lf 3522833) (lf 3522833))) (node (node (lf 51129237069837) (lf 11677319212) (lf 51129237069837) (lf 51129237069837)) (node (lf 8486466154191170060422) (lf 14496030776) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1657395039200723052) (lf 801722104512135188) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3293509) (lf 9003074072938827055186) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2617319431) (lf 3187075) (lf 2617319431) (lf 2617319431)) (node (lf 129205167055019) (lf 131954818023496) (lf 129205167055019) (lf 129205167055019)) (node (lf 14161584277) (lf 801717702841434120) (lf 14161584277) (lf 14161584277)) (node (lf 13872528070710125199416) (lf 1098993765584617510) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 13892706443) (lf 102264245534736) (lf 13892706443) (lf 13892706443)) (node (lf 103915996995733) (lf 14966128648) (lf 103915996995733) (lf 103915996995733)) (node (lf 23623368796) (lf 1098981670956531720) (lf 23623368796) (lf 23623368796)) (node (lf 2056439) (lf 909824988243640370) (lf 2056439) (lf 2056439))) (node (node (lf 5838659603) (lf 9298122867041077215256) (lf 5838659603) (lf 5838659603)) (node (lf 103916332548252) (lf 122609103093798) (lf 103916332548252) (lf 103916332548252)) (node (lf 8255266859) (lf 7231970430594467725324) (lf 8255266859) (lf 8255266859)) (node (lf 3408159) (lf 972886383780216892) (lf 3408159) (lf 3408159))) (node (node (lf 103914654638229) (lf 14362001452) (lf 103914654638229) (lf 103914654638229)) (node (lf 58829979639883) (lf 945860937725395004) (lf 58829979639883) (lf 58829979639883)) (node (lf 111830139851395719213236274) (lf 972880883537641492) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 3440975))) (node (node (node (lf 9740205138888510980100) (lf 702645109250031640) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1351139265865949196) (lf 138554572243056) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 1540295949585891398) (lf 882786895388639240) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 8255135803) (lf 909820588183715882) (lf 8255135803) (lf 8255135803))) (node (node (lf 1187981) (lf 85772107743256) (lf 1187981) (lf 1187981)) (node (lf 93696104730988573316399126) (lf 1004410478438940684) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1990885) (lf 6980075528) (lf 1990885) (lf 1990885)) (node (lf 17249050873) (lf 909830483788398648) (lf 17249050873) (lf 17249050873))) (node (node (lf 31337759285257) (lf 6862999529118679597084) (lf 31337759285257) (lf 31337759285257)) (node (lf 680003) (lf 945860936517435434) (lf 680003) (lf 680003)) (node (lf 13429788193594314408036) (lf 891789699013197836) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3506477) (lf 103361073086524) (lf 3506477) (lf 3506477))) (node (node (lf 1319063) (lf 113261375242286) (lf 1319063) (lf 1319063)) (node (lf 15906463941) (lf 122610043617348) (lf 15906463941) (lf 15906463941)) (node (lf 13724936103172250681396) (lf 9002956945263654748180) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 3539291))) (node (node (node (lf 11476885643) (lf 13422362659) (lf 11476885643) (lf 11476885643)) (node (lf 32439284441139) (lf 122605479125012) (lf 32439284441139) (lf 32439284441139)) (node (lf 9076798001593970114710) (lf 891806189405683720) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70926889492573) (lf 9002893906963499352106) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 14161207443) (lf 95667712540696) (lf 14161207443) (lf 14161207443)) (node (lf 67623924949035) (lf 1004396185324437524) (lf 67623924949035) (lf 67623924949035)) (node (lf 15906676933) (lf 801717702841647116) (lf 15906676933) (lf 15906676933)) (node (lf 3482023) (lf 108858631045176) (lf 3482023) (lf 3482023))) (node (node (lf 3959660571) (lf 131951865233436) (lf 3959660571) (lf 3959660571)) (node (lf 1630279) (lf 1004418177570586674) (lf 1630279) (lf 1630279)) (node (lf 7449960527) (lf 9003074034455920082956) (lf 7449960527) (lf 7449960527)) (node (lf 3178809) (lf 1062968272469459012) (lf 3178809) (lf 3178809))) (node (node (lf 2214830097) (lf 119858847760436) (lf 2214830097) (lf 2214830097)) (node (lf 13893197967) (lf 122609103241290) (lf 13893197967) (lf 13893197967)) (node (lf 16980549861) (lf 97860293378086) (lf 16980549861) (lf 16980549861)) (lf 3178857))))))
set_option maxRecDepth 524288 in
private def p32065 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fcc3a485051e3a137c10c86f51c26147c01f8229202e0b442da901505423a627e9c2111c251bd62778ca50eaa1384782835d0a0e3bc41d5836f0f3a1bd441587990dda20042828fef1e391d56014875489c313841ac8efb87b23bc23d1c6e10d39138627087558a0e3bc2270c755194a138426e83ab1fa61e5c37487a31fbe3bec1eb4fdf8a0a0da422a84931e2e141478e8755194a0eac7e9879d0dea20ac3cd86f10fc21e6437687030f2e1ba43e38fdf01c6405407d84291e193f7e65285051e3a13bc2708501006a3c6c0108681007212dc7ef80610336055c09a4fdf854e0b0c2f18fd98b6a3a627e9c4ef06e11d5665284ef00f634d401285071de20d641d583711fa61e6c378880d0f2e1ba43f987550a0e3bc41ac807b1a6a020c7318fd90426019c00e85051e3a14dc80d8fdf1d3140763408564a03713bc26f856504721a0c17d8ee3057a0a8a1b5c35906d54066405883f0fe5405e1ae853509b140562d985b51e1a041474c50138d02178a808c19b0225403e1ac8372a01b14dc1298560a0171a0c2b15009814a06dc0de81f8a00f0dbc2b290058f36400e418880ca0031a0c2f14efb87de0fec77d850f00820e127f5c6f51056178a7f2c2390eaa1ba43cb83729fbf085427785b509b214447094fdb8c4e054c1734fd984a63f4e2808f1a8f631ec441f87969f9313ec01783729f7703ac0894f758c4e054c23d4e778402076c261873d10961f92718c35f0b6603ac2144e2d8d16034442188450e311c9e40b87269c031ec441f870c9b971ccc3f7883a9b471994254456780f202922b1c5670996158a688c5350ac934266d282cb1b6d1dbe16582bd1b451d4e337831681b704d400e805701b6029202bc0f701ea07e2004c05500ae02b4004875307ce00a4013876f1a120fa46e84d098052008c684821b054e0b3416183e91a2134260148d089b0f1db441f88269a233e2c77b8eb71c6a18d47e94d0989de14142808f8b1dee18d471a85111fb62ce629787b39f921d223b7c0291fbe00a401380231b9e1dbc7ba47539cee38c41f280230a0e086c012802719f60b346888fe51afd0026056805700aa02bc06380a700123422353c4bd0b22101a352c6a50d6a1a9a3a5c04b00411be61638fba80131d4c1f38029004e002400186f907ba372c29a83c70f661bb43a58fdb1b0d242e0a3816e8df300a401186f904360a9c16182c9059a0024001890b09e200240018feb1c3a382c70086830c6a0f742da8fd91c591be628280290012000c37c890b87ba3de429a83c70f661bb43a58fdb1c6d1be601180291fd61be40db81c3037a027480084bd0812138459c8e1d1c1607e415a8fc30432242a800c4e116762ce470e8e0b03f20ad47e1821912193fae2788009000614447ed87490e961ba437687ff0f6614bc31a83dd1fd63bba3a9c75307ce00a40138dcf0052008c7bacf7504360b347c44f758a0a3e223a9c3e71ee91bf637e87529fff1d443d3c7e30f4d3dd601480270046373c7ba876f84360b0c77a802304360a9c003800500023ad43b78e329eeb009c0148dcf0012000c26f83dd1dea3dd429a83c70f661bb43a58e33000e000411282d105a63ad47fcc0f905860a82684c0ad00ae02bc6848ff89fcf3f9c3aa4ffd8d6616844248ff390962062684c507004a009c0118009000638c410d8d091ffa0b341ec8cf11fe633aa7fec00900060f646898d671fe73f6c29a83c70e9621043d94d0989e200940138009000634241ec8cf119ee33b429a83c70d0218d47fd8ff29a130a9c16182c91fca13c400480031a02340c67f83d90c6a1a0c2da8d091fb3177429a8fd89ff720fc3d84fe58a223f6c3a486e90ffe3f927fcc05700aa39de01480251cee38c27fbc2cd1feb141410d4fed8dd21e8a7edc007000214441134fc9907e1ffa73bcfdb1a0938c67e48fec9bf320fc3aa47b98f4a1eca37cc029004e008c052807900f6361c01187b904360b341648df91c5a38dc70e83e90a8213cc37c8e348f7314043dc8e348f071bf43c147b99cee38c237cc009000e000c12882370eaa1d6437486f910161ee42b283c70d063de2718c5051c6238da73bc5370a6a39da718c4ef0012000c7058e2d0c6a0f1c71887b10d021ba47f9c7ff104e3fba3e5c6f50f953fc637688009fdf14bc26885da9fdb009468747718dea1dc23d2c6ed0f493fae29a83c69fcb13cc2978635088a34d27edc001000e144411387490dd21ffc0148025004e008c6778d2d1fd6086c1538fe5059a3f6c7e94feb89de14142978fdb8c6a35627e4c0250052009c0118007000a00047ed8fc9054e33e41668d391afa1dbe16985b5044a0a2c3a588410edd3fa62b287b11fcf20fc4054fe599de0b0c6904fe38daa16827f0c8410e953f7e28385011f0d3f762cf86ff903a1bfc3f584c69fb73f2469382c319f13f6641683c71faf1be43dc4fd58db218e27e9c00700020b4c17b8fcf04493f4641f87489f9f1d2441f877e9f9b157c40686f11052178a7bac5071ee91d5e41887569f9714442974fc98436141c6aa4fc78fd61c7640f871c829b05340a880209f8b053c0a580209f8705140a180209f8319940c684a89f7f3efc17882ed12313efe50c82eb125d3ef61cf840907413eee07c8fb98b8e0a827dbc1df03ce072a7dac1e103d2072a665c3a50756332a1b6c35906d9) (ReplayFast.packedGroup 6 0x21061ac900685b3084416c470987521c2241fc201203520e636a9032906313dc809481f89ee40723f7c02920ad1d26331874886e70d641b9436f86b20dba3f1c02f20711bc601786f08edf0b243b74287842a0a1a133c35104cd08e610982388477084c11d4237842608da1c3c35b070d0b761a782dc8453084411442278422089a112c211044908ae108822a84d30d4413443c786ba0f1a16fc34f05bd09ae1a8826a851b08541464289842a0a223e1c3631f791e56017836c884f0d7c213438586b60e12211c35f084510961af84248e831e543a0478f8f2a1e3a3b5c7950ed51d863ca87608e6b1e5439a471f8f2a1c7a0edc7ef03b51e4e3f787c28e671fbc39940118f26004238ac7930e291c2e3c9870a8eeb1e4c3ba46f78fc61bda389c7e30e251f363f187cc903b207c40e47c1903e1f023d6c81f0f591d9e40f87668b7f20e42df47d590721f523d5c8390f5520ae42288428fb721143ed4787908a1e1a3bbc8450eed1d76422875c8fef212c3fb46fb90961bea3ecc84b0fb11f4642587d08f7b212c3de478590961e1240bc81710551e0640b87808fc320c43f047b590621ed2387c8310e1d160e42085828e8f20fc3a346e7907e1b9a3e3c83f0f8d1ace42886b2904b21543594815909a1aca3fdc8530d651fe642786b28fef212435945bf904a16fa2c1c8150b0513663fc84d88feb1fdc26c47f38fea13623a3c7f309b11d163fd84d883b71d140ed47438e86076a3a0c74703b51cf63a081da8df71cf40ed40118df6004237bc6f700211bce37980108ddf1bbc00846eb8dd60042373c6e700211cde10084c50fce211439b817f0366210c32a868b0fca212c3c282b1060542d61fd83d686030d341804303869a0c0a182c34d06090f161ae83c487930d741e443c386ba0f0a214c35f0851422e1a9908a9b4712e46d1504b8976412a3fec3530ff941b6050906ca167081c81850278ba2409a7e4c3591f9120061a688008ddb0d6c376475386a61d4a139c35704e5101e25e8406894b12e425243d786ca0f5a172c35505c90ba61aa82e8863b0d4c18e431786a60c5a18ac353062910d61b38434873f0d8c1cf447f897611fa23ec4bb08f911ee25d847a85c70d5417142e786aa0b9a1d0c36307410e761b1839c87330d8c1cc439b86c60e6a23cc4bb08f112b625c84ac895312e425444a78972129a255c4b909553dd625d8f749fb70d547ed50b181d20a2c8168112a15f058c856c7e90e5f20e439750ab9a0238641298df48e7f1cfc0ed50a9805e0dc2853d03706e11db63b6883f104e1782852c77d0faf1fbc3eb477b90721dea851c48b02e942862f08371213f1e7c416509d81d241fa84dce291bee094c681509984da425e03e8248a12b1ca441650938ad215b427650918cce1984152508f818202f4010437186b20dc239dc2010fe206cc3ca873aa11b08340b7508b8cce0c5a844c5870b0a13b2843c355028e0b8a842c7e9106f20e441b5083a10642140d581ad1871421663181a7189d420e62e8c43035232e2840c6b70d7e1a7283fc359005e044481b8370a0fb201c4c0507b87760fec1d0507986ca15442764807900e271283bc0310acd0c661a98318a0eb07740f3816e8eb71e4c3ad507383ca07cc0b750719fe608240f381c8a0df0a94010823d03260c6a145c21505153fce104816e900f0c9c51647fd8cce0c623b1c5370426094437a47498dc21d22384c50f008214bc03088070b6f1f8c38445159fe61d8a16cc5150b6e0b6426c82290dfa1ff2836c20b20d70cec833431b86a60c6a834c3530cce0c6a833c18b039541962a880830495418e28282c50435415682a905ca0c313d4297505f8b1e162c276505d842601a411c4f8d877610041d04f6d9f1a3df41d48f6c9fcb094c7f2505b9f7a0eea7c6c3ab074e3e32451c8e91146024447d50599a6a057c67a5057875613d41b850559bf21c32829cfbf20a627cc1778a02a0a73efc4845051806a04d2827c6bf209b1ad4326504b829211ea824c3530b86171c18e5047805a0dca822c1dd03ce05c2821c3530b86171c18b437389f20dca7f2c4f90a6e0d641098069005a3f923cfc7e30f3d41060ee81e702ed40fe28286048e531f8c394503d8066086a81dc4fd0d36181281cc35903523f2437890378f421cae3c9872aa06b15f41a880ad04cd40ce2be855b0b3d40c636e84c4a05f13dc3418564a05b05e4390502b9fbe1b7c367502986c612f425d83a082f320fc3b6417582ea077c0bc5027820a10d216dc34f05b54096374879886df00a41b7502386c6012406283a0a04312ec0a68021030e07e280fc84b0ec5406e26281b120331f9c80bc8450e6d40560a481769fdf3fcc3de4fdf8cc619842764fd383ae033a406c18109411fb63f787ec9003197c0c283028eab0d4c33787498b0a1b3a381c4b906a619c436741cf8ba2041415041cd839a07740e746f589b240642b246f1856203a408946ed8a2e011c1c346e990821c0a270cf19194a141c77883ab0eaa1384782835d09de140478d836f0f361bc440685350dd21bd42af46e989de141478e8ca50eaa138478285011e36141c77883ab06ba0dbc3cb86e90fe61e6437688011c26084428890170bae14ba327c6670d9d192e32786b70c951bd67e985011e3632942838ef107561d542708f0506ba13bc1b787970dd2)) (q (ReplayFast.packedGroup 6 0xb245a78647165e2cdc31a82fd14592a660848acd23ee2cac59981f106a6078c1ab8a9902de057c48f88ff045e23c28fbc35306ae47ca566cb3313ee07c435e81e30d962b3416482cb15f22d3c5a386470c6a2a640b78b4b82be24ba566cacd13ee078c0f58b37169647dc166920aa3ef47dc59b520b95f20714903c1a7129947de5a78acd16962ccc35e86cb168e191c31a89c4969709541278b4b165647d61a983572251435e08890950bc127de4fb8af921ae2cdc90581f103c62a640b78b3302be242286bc9f7240e0d4c0f181eb23ea47dc36286bd21ae40f2905c35306aa482a903caf906a60d549028b37240e482e15c82ad169e2cbc904c5c7053d481e8ff8acd15f2481459b81a703c607ac0e28960a40b47fc901c3532403078c0f591f6a3ff140481e49f7a3f60d541a9917d165e00d436286bd06ae086c26e8501048e2d2c59589f70d3a0d024fbc555169e1b141a986bd166e1a7c157868305fa27da8fec069012d47ee01a8ff4a3f30bf429b905ca3ef071c19f51f586a60d028f9c079048947c61d4850f23df01041c351ed874a143c83051eb8b7a03cc21351e9902e17828f3c5b50bc142968528464a3cb3f1c8a551e3825a05ca8f0c34d0caa1fda8efc9f9064a28922e5c5cf0b951a3632a868ca3bb17b42ff905ea27b02d489e5181840e02bc8c084c6a3b7028410581caa3b300fc0148061204a0db23a5c1f901fe1d2a8ebc13b0db6475610291d382c61cbc3f484c6a3a3065c33884a8a39f1b7c2fa86488d171b5c34551cd840a016c8a351cb816e02e401051c98dae12bc2625155840e45528e3c37508a50b7630a814105b94716199822f2259470e09d860d08c547062cd881d0d6546fe7e2802105220b9a8dec57b0b3d432e10081810962432a8ddc2ef237304e430782dca36f06ac0d68cf4a36b46cc4e984b112a546ce25784b512a146c60a9847ea35f12bc47551ad8ca642da8d5c20502cd46a63068638935f04e409d89ae81ff040c07f81f8a34f04cc0e251a58396419c0c4824aa3471b6c887c205221d46861a9818b03f1467e0c5831aa33b06341e784aa8f5f016c3d7519b858644d28ccc1bf00ad465e03c9194a2c7458c1b851958a9209228a6c33b2299464e0c587fca1eb45d40cb90f50635453e3fb914ea32302bc0ff884f909e463e7e380cea31b046c0958020a3171f2c21447438e86033a883c207220e034223dc42b08f5462601f8228a30f153c12551858402213a8c1c14b05c546061fb87c18f821faa8bfc187023e071a8bec0f9053941ee0a9847c8d17130c83d868aa2f702bc05689eea2f310d422950b78dae42da8bbc36706ca129a429c1e7028a050c871910d10a545d61e881950955447e88f87be8f8b1d043e2473981a21ce40d951738e5e1cf28b8c03f0a22404a8b7c03101491cde25a873686070d343c286fb060604dc13e82e6a2db3fc43f94f7588563dd28b5c09522d31c543d0516785d644428b2c7b50ddd458e29791619fe21e6289dc3532275457e83d84c2a2bb146c1cf50e78cca439a87ac249048a154487a515b8a02086a8acc7d50fd1455e3ed87e6a2ab02bc06751538fa21f94263512b82fe44aa28ac5150b3d45460c38189004144ae195912a8f5f04e40b3471f8e3e1eba3a1c71d0e85453e40c859ea29b062c834514b840e131a8a4c187023e07228a3c4c7215a05a28a2d0630d4944de2be80ad0f8a1ef438f876b103240d489b80cea2871adc35f86a2a283159489fc7151025187e30f86cea27b16041fb513b8cd60c642e5c5cb0d9d44e62c08266a26f094c2cf5135806a086a899c66f063544c685e80cea25f02b4067512d82fe44ae32a8304a253152412351278cca43b2892c7ad0fd5448e09181170041448611783048ff31fe488fc7d508c9447602d80d0a237419488cc0c504e5445e0938174a22b1994889c18d21cd4116093904521c54446103805b221f131c8568166a21b028c09881c6a20b024488250eb8cca43aa885c72f0e35442602d80d3220f3f1c2635105815a08bc06790352207407c38b510183de05ba87fcfc505d143f605a83f8a00f156c80350fb896a4352256c671095943561008091216643543f581d70e3a033a87cc61502821192868c57b21a143de26f82a0a1eb065c2554185830a197c18250f38bda1a72878c14705d143be1e584a6a1db063425550eb88561292874c57b07ed439e1e584aaa1cb1a6c22a50d584024352871c209024e071a86dd0db07ed430e32a88390afa08bc40c901f0f0a430c13350e18796168e0cb8671095516762d186ad0b39437e3f684c6a1bb12ec2158fc0a1b70ef41f650d98ae2435e2ff869ca1ab42cc80c81b4a1a71b9c3908110a1a302bc1fb50cf8e3a034237fc6dd0af61bfc2d050cd82fe06d2865c1b520321312864c6650955431e2bd838107f143163738796a187075c18250c1898a42fe3f688209047208c06850bd8f7a1c5a134c58104d11ce638e8738a177194c24f50b983de05da85bc4c30d1a41ee41587e6a0af42cc81ccfc701a140ce05081c6a03b1e7c3a2501b8fee1f92809c6f70e8940260ed87faa00f033c2cf88238e3e208a7dec4fb2141215640b84d890a702740104851815e0342427c6d7096a130a426c13b1ced212e3c787f0909304142e882a281b700c406d484580624022421c36520f5) (ReplayFast.packedGroup 6 0x12e436d862f1256155425e84b111c6237432f856f2382239a46cc8db0d861aec48a86a10d3a1b243238c331756309c5468907122618bc36d88d8920f0adc4c88b2091b3155425c84bd121e243425888d9067615bc48389110cbe47062bd91c0922b309c8fd84b91255236e61384b911b6245493e91af8c0625168d784b1096a251293ec8db122a309c0f281ed24fa04cc0e4527d89720cf449591fb895e24c248acc270d861aec0f281ed0972243c25784b1122a236486c8c1d088e49fa46dcc2711b649f4153850525020a9c8fd527d854e12e48d78505207a2bbc0d491351641236e613927d17560a9c0f986c90a0a40f457791fb164206a42fa88e905da0ba446d527d854e1b0c35d81e503da49f40e591ff0d4549f619d82a7175607cc36485f50bfe17b4829928105ce047c151498f931e49f2940c1e503da49fe81e81c6a4fb12ec4945139816a44e24c7c98f20e549ee9398452a4f315bc20c498f984e07cc0f28127025a263c4c88c33088e05da4c8c6c30d76175493c498f931e12ec25c8990a4f349c434e5277806a3fda539c20115ce13124c8ca73096226424c7c4bb097212bc25a898ea4df40dc086501381d616cc8094ae7a17e168256dcadb15cd49a607d843495c7205c4024adb95de499c27a926f15b649a4565802f06e21e843958ae315d606ac08982b315ad2b8e25d84b901c603ac0748ae315a2174421a527581f24142934d27115de49bc56d86c30d7607940f686c924d200bc56582cd05862b5c57b8647063218d48d3907ca4d30a9c577926f15b6499c27a8ad706e21e843cc872b1fe249a431a8af7059a0b145658ad101d2044c0d58aeaa4e70d9c813526fa4de499c27a83710f2e1e843cc81790e563fc4934927315962b5c315863515ee0b2c81d85af0b8a171c5718ad101d60aa414582ef022149ce933926f09ea0dc43cc8ff124d2111c57b863515ad49c62809134a4df00bc565926d8a0249ae1649134a4d313d456785110a5e499e1d58a92a4cb19c40cb831aa49f13e492745bb8b7619541465263a10a18e2930c3390ff946be8d788e4a4bf1b8c326464f8dc2193a816c0e90b6a0ac4088902d051949768b0852ca4b7011c113524380d6490a92cc06b01d606a424a81130e423fec3e383c924af134c21452558f9a1dca929c665094949460358094a433144401f8226a40b0c1c151500180d614d41e34fe98a1e0ea40208384986b0ae480081a7105a1ca47dd4c138a6e094c82e4c0f87523e3a605c51123112f9e28783a90a5d2ece7f086ea97371f3c5afc72b02212d2e31391b0964f01ac29a8fe9078d2c8e1698bac962b03cc2de8428946b00341464975946a12c44ba4b09902e203a021c21100da010c0084b05892a10a257ec6fd0f412ba6268828a95c31b9c3904ad98d8a1af4350423586a60d5411a8ac9853a0a7c00b84df0435201e41385dc846b201c8be925316560a9c15e8b23046a2e4c5828b9b171e2c9c800423596460af4153880715e245f49298b2b13ee084411a8add17b62edc8fb835f0b6640045ac88270a6e1d1c2888be2846b0a9c4fb821106b208d458a8ac9161216cc8fb868315fa178c29b88270e8e144458f423586b21af42aa86c50d3e0a9c5708c0b0b662b648fb8b69179609443419001169608d44134ad9805e2b64800882d0e523eec0d58ae896970d5c4f44ae18d7a1554362869f054e1b2c31a8647169616cc5708bbf23ee1a0c5af825113ad2d2e2f08b27905a1e7c7e44b23854e2bc48be925324322c9c5d98c1318622b1457ac15f17cd201e578880715ea2d3c61a4af186a60d549284807a2fa494c59583530d7a1b2c2ea8b4b240a2c8c5788c0f005e03ac2d98bad056e495415e8bcf0c8e201c616525586a60d5414f84df207948168be8b4f240a2b528bec35306aa0b0c8be5205a4aa0af4902525583c607ac56c81c50baa0d4c35e86cb15da191c31a907c97cf0eac83f48078c6a201c2f0909502252d2e2ea81f10d7a078c3658be70a02466c5868b9317c6191c556816f0c6a2d2a929d25309e613ec5f1525386a60d5490c84f5186249462e382c5053d486613e9219058a2faa927d00f200a1582926c79f201d304e0718c1280bb00fc0af805ca00316cc800423593ee08441a98355135a26d410f82350e8d492e31a85e0a493171c229524781be48fa922c537103d490e24a83c8a4830ea4910523f86ae09ea91ec4390c9948ee91d8029004a2b7291dcaad005a2a4291cc50f0a591ee63dc83c6a3f347e43ac871323f948de50782ef1481304e075835306aa2cac15285c7182548d6034806b16b248545eb523380520dc4812805ea4631e5c1b8522f80521e843cc870b1fe201841779060a45b0bbc4d6522b8ef61cf2914c0f30dcd372e6e58162a44f16d48f452258d7a1b2c911c5fd0c8d48860208060a43f18d4501521d89d2181290dc04102be018290cc35306aa2fac9048b78a42f01a404a521586a60d5c126c55101060932909c7d70ff545b68b6852ea42314dc3a3477da1be1df2907c2a72079483605a81da8f4b1e94375520b9742308c31a8c1a969f0d5c2d580df04f52d1e039854107912cde035809696670cac4da4b2f93b60bbc47f4b2b86a60d5457cc1050ba20a92566ca5d15330bbc50b49f7959a47dc5958b3313ee0d4c35e86cb168e2a6457c82cd0586))) (q (q (ReplayFast.packedGroup 6 0xb043268604858f171c07c82c705451f7631590608f1f1a1c12a8d1080a747f48b483728007014c60e84471642000c5d5815f157d1cce3cd9003040a116436e86d70abd182e0238517070908ae2d988d91f75014e1158be507ce08ac5f2805307b23002029caef157e00941158be51866000c0f281ed09720d740358c27183a0ee421b8445181a2c840e385b3092a03ac0d48869130a10a402983e38f961bca115cbab186608ac0178b21183a10ec60685b3005a2bbc00284fb0006055c35d84bb0d92191c24883a3184e0dac3cb879d0f8e205c214849518020f8c61786810bc60bc42ed422b8f1e08ac084841b06d2114a259d0850c790f1612991fc845730cc3c785b3078a13ec807879d102e1e8438a8b21045612cc2f1422b8fba30cc3c785b3078a13ec80787970f8e3f4400182f1184e125424b8c0125022dac00191d700061b6c1028a8d084e002c07681630e5a1ccc37d883b0c7a182c3078b4904c608aa3eecb2118661e3c2d983c509f6403c3ce88170f421c542ed84b3984e12e425e849509661a046008c2f25020f8c2a383d716d62bbc03391fb012d1e3e1e28c3309f6403c3ce88170f2e05e43d08003151a12ec25c8c0d06ce409c5c48043164210ec60e45bb854e44d2021c5b50e5613ec1ac82b10de203a42f185e103fa06042dd828d051612cc24f832b02721f743ef877b0f1e1d048dd804322590f1661984fb201e1e7440b87a10e5612ec25c83c5181a0d9c8138b890b6a309c60e843b16421f8e158862f8de212d42f143c5878a309a27fc13b040a1b5c85784c2878b000c61984fb201e1e7440b85b30f2e1f1c211842901d60f1461784fb201e1e5c3e385b3085203ac590879d102e13fc2f18685238113fe27d900f0f2e1f1c2d9842901d62c84001842302761e7427f862f0cfa4754001462f902e13ec8eb85da87c318ac24843c589f61a042f185db05e2475a001c3e118020f1429a87e317ca309c3178c0d092a000c4c68c330b6610a4006800507921ec41b9498d8c5e303461383e1180212543f18be5078a000c58a8b89131a2c845e686f8800714d43e487cb0f6a1e741e4800306e52f360f986c905d126363f18be5184e18bc60683e1180212541e28535005e03ac1b987970f423fec3e3872b248610a40888aef0b660a9c4c6462f984e0f143f18be5097612e41b39027171218bc590802f01d20dcc3d0872b021a04440d482a705622bbc4c6c911186518be25d84b9250a18ba3f1d28718661f8c60685b307c2300460e8445131a309c59087b7092a03ac8c5498d8fc630341f08c01078a14d4613924307ce2bba3f1c62f03e6079421f843702e10f1631781f303ca26341e287e317c90f164c683c515de30bc1f08c01183a10e42238c0d1642309c075802f092a2f3480784cd08522fd43e74bcd931a307421c8c0d07c230046138495088e2c8401780eb0c5e123461787970f421f1c3958429022204342d782a7035640ec5e64bf58e56044415391fe931f3fac3ce498d878a2bbc617862f07d6263409691fe931b2f9461984bb09722c84229802f1f920d9c81387a117121cac07482b102210f161e2898d181a10e460e498da50e26342238c1c931b309c1f08c01092a106c317808703da438c5f2802d00d60d744c784bb097212f4590844d035203ac2458869131a04344c2872107021b9c5fa803907354a1e31781f303ca1f8e221844902e10f161e28c2689ff0ad48e043c5985e0f14015802d16421f8c5f243c5986618bc25d84b909fe1f8c1e28c0d250b03ec09684352507137c89a43c598662f9427d900f0f421c2c3cb87c71ff60f84600806b0c5e263c20d85b3092a0f142148b1501c62e24096844b09162afc9418bf507024882941c1f309761b2425e839905d2491627282a08fc7111460e44ff96421f8c5f284ff24891f8e0d487e31f922e243d089070e56303492cc0eb0219491659083e1180218bc0f981e5006e086c153925902e610dc6064991854e116e283803704350f8625d84b9097a4a045b5845b181a0f84590843f01f611045f28435184e30cc27484fb07ae01ec577802d201e1e6c8018991241f094c92243e187c22bbc25d84b906ca116c6069027171212f49078c2f0a8e0f7c1eb8be5184e00743f184350b8a30ca907c3e115de00ac9408b6b00d212ec25c836508b630348138b8901d2094c61381a9012e1c44393810c96bf2d7c3d043e1897612e41b2845b181a409c5c480e9097a0f8c03d8c2f07c20f5c5f284dd09f200bc80787a10e56483c088445b88b60f74577445ba50218bc22d8b2107b630bc613928316d6049c9428bcd0d0e06b44c15285824e04b4129853724ee30cc40f880b1bf2304c17d8346a507116c59083db0d861aec46e5281897212f493fc0830aa20f5a93ec5c7054547ee12791c1a4da2f3222dc45b13230f6c617445b88b624ac1ec8be4925700ac075835f24de411a22dc1a9184d116622d845907e60fc480440b380320292058c0b101661b9a48ad09f201d244e93891ff038d2446282903c921b0c1c1a04907897612e493948e9897612e425e83990736138c00c83d691c70c1c19f48dda4ee1a7246dc11111b342542f1462f984e1b0c35d86c90972236c32389150d42236419e862f128612c4474462f984e2eac35d88db122a1b0c34e88d90d420cf419c8c33151a) (ReplayFast.packedGroup 6 0x1e6c3a390030a3e1582078c449088a3094222928116ca1b0c35d84490d3a111421f9281000603c4283913481e314dc129821309e2021c36181e503da0a9c16482c3234e0c6c078850d06be16cc2f0882710521d1c801881f1319143625c8bc118122dfc34182fd12e9140e0018b250a0613d4279857f17d1140e28180251585140e001803d164a140c29d837117d215fc281850d100a205c2838539182200d42d9821b054e14fc2f0450d8a1a14bc5d786350aff112461b453f8c6a2eba29dcb250a7649dc61b453b8f323fc43cb853918220d7c9408b6d0426140c2868a8f0b661d1c29d853f0a5e14b436c862d229d14e621d8c208a1b14445a64503874623a45fb83a5184211145f444d5896229e224bc0f30519117e0ff873888470eac1b7441d8d061d8a1c2c3ab245d067e60a8635173903b62a4824a808b0eac54b403d810e000c0f281ed0a0600f458e8b1314fe071c594835d00d613cc0768b0f005a403c3cb87a10f323f447fd870b0e2a3fc41c380450792135429c853d15f62a5c01f83ab034a1b9c8308061045204f431686350c6210740b14045870e13cc016900f0f3a205c3cb8fed06ba29fc25d84b9092a126458b8367204e2c0410a85b5033e18b431887470a720efc3fd87d70846117c23183a5008a0e12211c4bb097a12c44c543878a222bea0cfc5b50bc20aac58340ed9652000c58d84f3086e2c5c2d983b9033e2c4428780ec833f12ec25e83990a1203b600783e50a6a2c9201ec50315de00f40768387088a10fc00186bb0d92191425c8a89184a301c24a8899033e108a1c3c503007a000c22280f0833f14d41f28c2081e32f3461240ed888a2ff201ecaef0a06021c00185bb087614341ac84f5005a00f40768bf9180616cc807879701e21d1c10a8b7d13a60fb2078c511167d03b600184f506b210ec035819f150e305407683ab0fde03c43cb87a10f323f447fd87151fe20f240d28b410a2200fc605822723b214bc296860f0afa04e43188be4833f00b492187b1201d03b621d8ab4807b2bbc28185bb0a1a000c21d84cf01da2fe460a806b0a6a14e429e8c11156a00b427a900f0f323fc43d0870b0f2e3fb421d8a87097a0eac01e80c70b5610641db8bf100820e1c29780610c5a18c490991c2807b03c401684f5201e1e8438a81a507561e647f88a870126067c3fc92330c5a18c401e900881e30eac27a803b14c503b62698aef0a0616ec286802d000613d480787970f423fb43e387150cfa2a146018ab30756125c214800d001603b4078865b0afe069439a8a63819248ca39ac7c507ed069601681a50196024a32dc4b9097a3fa439a8a62892f0eac542802d09ea403c3cc8ff10f2e3f44267865b092e2cfc01f8c0b044e476429792330a5a183c2be81390c62032406590088e6b0edc5f7441d8e6a20921c1c41d07061b9a33ecaef0a0616ec286802d000613d480787970f8e14d455f867d186e274c5c647f989ea2c823dbc0af220d19f62818aef0b761434016800309ea403c3cb87c7157e14d43cc8ff1010e1edc1d583ed0ff218d433e47f9899e14ba3dbcaa113a62b0a33ec9d316e514360018bd917da143431a8b94801f12541ae92430f6e3f5c3e58745001e10a233cc511167514365f6843b17ba2a0c0014423892a16cc279835d24861edc7eb88170f961d142ed84230852142c286850f0cf219f409f87f8950701ac2798c0116f612542d9835d15062ee42118429001e04fc60692430f6e3f5c40b87450bb6142c286850f0cf219f43fc4c0d8a6a274c5f44c01892a16cc55f8bb98f921f1c3da88270792176c29a868517d249b45dc4bf586ba2afc07983e28b7716ec5ef4be58936126480445bb8a06000c61285bb179b18d45d145bb8b7630925d5c4bb097249a22ddc02d09ea403c3ce88170b76112a5c4c0f9054516ee27a84bb097203ec21a85af09be16ec2f04b21875614ba577c503000630ac5778b2117c213cc80787991fe22e2431a8ba69713000c5f08b6b131a13cc2974b6b87562aea590c44518312bbe0128aba93a714048cd498d8a222d124a8c5490ae51e3e36e8fdc8a07021c00181e503da49dc58e8b13038e01ac2818b2515de1e3c4a8843d161e13d4016900f0f2e1e8438a8097035a26345854951963a021c0f281ed038e2c5c24a84b912a206b48d98b0b0d36274a3c7cb210f8e0b145808abf0f1e2c5a590c06b0e1a0b2c58581ad012e00b4587844316352bbe93b8b1d1626021c0f281ed038e140c592835d00062bbc3cb8b2105962c7404381e503da071c2818b2500060d74590869b06912d262448418964313f4585824f15fe2c8410d8037152e1fbc5874aef89fa3f445778b0b049e2bfc590821b004600dc5838a9715f62c3c1d5803f0a2208a427a922f201d2c862a484fd0d8607b41628603063215cc13b824695df021c0f281ed038e2c4c58e82cb13192afe24a8b14931b1a6c3e38ffb068e1e3c58b849524862c542a08b01060e2bfa3c7c4391635140e00184bb097213c42818b17087a17145878435005a403c00b879b20061e3c58587df8a0a2a32281c53506ba000c24a92430f6e3fec3e5879710162c548238b01161e140c22187df15fe263412a8b0b006e2a36165821a931b13c468886750d0e2c2c183886985820d1a3efc5c7000613c435d86c904a6344433a86871616)) (q (ReplayFast.packedGroup 6 0x13d41b887971ff61f1c3d0872b0e2a0f741e2c7b1097212f456781a902260a9c1e284fd11322cfc2a383d71137005410d4899892a495c92143c5959e2d341f69281078a2cb2434c3e116822d0c1c3844316a22d1427985b307ce2b3c1ec83e5167e2d34317c535001d0f865a183e1086e2cea1f0c3e107462d0c27a84c906e21e7440b87a10e5612ec25c8367204e2cc421c8b4516a20ac42da862e87c32d0c16e8437167613d426483a5086e2cec25d84b906ce409c59887b108722d4415885b520fe42840ab83e08fdf0a9c48847e3803a005c05244c9805e00f21dac02724350b7616e84f316a213d43f78b3a85bb2a6c01e82dd02be2cd216ec2dd168610dc5a0836110d22d442648a9b007a009c01b85070f622cf45a283b50fc623a43908b3f0f8e2c12434c2dd0fdf110c5a147e38f6204443eec2a704350b7616e8b410fba10e45a147dd96760d6454d87ef0f3a205c3d0803d0fc62d1216ecb3b153600f43d8886916621f7416e8b508fbb141459d835915361fbc20d84bb167a1e647f887a10e560eac01e8027021211345a287dd1132055c44d486989762cf459d835915361fbc3cc8ff10f421cac01e87b1004e23741628869021a055c5a187dd113521a654d803d16760eac1ac87ef0f421cac4348505004e042c44c8b4490d314143d88027022621a45a248dd883600f4084845291370edc24842dd86b21fbc3cb87c702f20eac1588af520fe056416e47e396a21cac59d8109097612e42298367204e13243f18b3091331ec483f810d054e21a60d4903d159d1f7654d83ab070e1f723ebc33b0d410b762de828b084e0b7430a90a48f6303ac07487b11682174459847b1897612e407180eb086a2d023b1c69b0ae5132625d84b90b6616d42644387870e0a9c28785110a121d8c5988b3d2052004c01e82b11fea2d423b1c387054e143c2888509166a1d8c5a885c703e61b2459e82e920521ea600d82a08ec70e1c15b803c8e7300bc1b8879702f203a414591bb20fd1b0e2fa83488cfb1ba439146798f36196e801855e870f14441c38b4289932d048138b30870f144459a8387120e2a6c01e8027168203ac26443878a22143c59a8631070e196c59e44c982be144426484d115ea044433c8729088620b49258b508cb714442648509097612f41cc8b3115360e8c1da80e902be41fc33c4631821200f2316cfd10e0116ee01f852f0f66089a29dc0790491067e38587a881e31784571852a808b084c2789210807b1b0c35d804501e223740788045007a067c29d8aeb15e61a0493b8af68a7700d47fb853b0b7630dc615868717a916ee2dd86810d0a2bcc29d8bd08b772bac6148683178e14ee164853a833f03c401a803d00061aec3648ff70c8e067c6158ba70c6a2e9c0f986c905d22d1451182d3170a15fe07c82c321ee466a0cfc6bb0d9200d47fb8647000607cc0cf82c9226a13bc28382e90a762bdc56f8acf1526499c288803f06de2b5c31a922f144514ee0e1834889370a8418e419f8d761b2401a8ff70c8e000c24d853b0afe16ec316865b178230540cf86308cb7125432d83dd1779196e001865b07ba300a32dc6350c630ad40998a028c5b2e741ee8495173116ee5d58133250515fe25c8a5a8a7712e429cca5b0962260a24dc1e503da12e457b8ad7039618d453d84b1133903c658e8045164a03c459486810d861aec34e803d159629fc00181f309761b2425c84bd0a7212c429d80a1160e191c31a8a7114ee235c44d80af040e0f741f38b1308a6126c813874305ce0504511453b9652000c35d86c9160e191c31a899c8a732ca400186bb0d9212e458386470c6a29ea281c0df0acd135626a899a81e30114592803d159600cc58e86c30d7607940f684b91222418c1658b010632072458586a30d0e25d417e8aff00f2091413a8566808b00f41f48adb07ca2b7a01ec03d07b603c458d803d25022bfc2818003163a021c0f281ed038e14dc129838709e214e4594843908862c5c587802d008a15fc7f288410b7a0bec33a8687160221a458545398a6e094c109853f0d022c3c21b8b1706be14e2078c50301e200f2286d16120c103c6078800309e24a04286853b16ce2d6c1ac8b6508762d84823879d0f32205c7f885bb0b66176a2ddd281000616ec83091ed074623a45ae45db8d02176a29dc0f1000618b431885af175614ec6128bdf0b5e2eac60385bd17060b1c17d8fe48c6318b4078800317be18c42888b428c6313c42bf462d81e2000c21d853b0c5a111c5f6462d800603c421d853b0b7613c42bf85af088e30542de8fe5171a0bec07c82c3054516ee0018511088e2d422bfc3590a6e084c2bf453b8a6e084c278853b06b214fc4c68c090b6615fe80e90468a7714dc129821309e22f7433c857f17c11436078800309e24a0429d843b088e14345ad8bdd0cf22f845f6821304a614dc2bfc35f0d0214e62d986f48a1b4a042dd850d16de18d45ab450d805a094c286857f0a7116ee1d183a5075623a4558457f8a6e094c01684f110820dc43d08715096a47f229ccc2b16d60b3429c450d84a600b421d853f18122dac2d9850c8a774a0429d8b6517be306429fc359241e4014823453ba502000c5b28bdf184a094c01682cd0a720e8c1d288e917e514e629b862b09e2210428686750b5e40fa286c537042613c41ac83710f2e) (q (ReplayFast.packedGroup 6 0x262a948c3a51b4d436e1918a2c979b12d486d43b1979a0ec2947c4b114b14a3605c804ca517080410288dea5132bdc8df52879eb23cc41d58cb6a50b00741514c2b98562802941c519073149a600c80131f8a0132933c2ad1d41498e7758da505623a4292ec8df066224c292dcf591e7e0ea465b4a1d827604e450e4f8d9f1a14641dd51b189f248ca273c4e72361495e66f924b9f220e9c7c1522f8b8e40fa916c07700ea07e290dc049073948462a58248a41f01fc0fc520d818201328e0cfc3238200825b2c2bd06392bfe009821a90ab122c8e9483b824a41c232fc3ab1899197631a8fa48cb300641ce426b8cbe1f2210fc60f06a202d457f876910761fec1358b650c72196432e821f09e6215273bc4b1030239da417c6fd105d48162f78a78860308040bf8f6d10960c028fdc0330acd2d5e19b829716ad47e617589aca3c70e0426387c121f9474e0968174a38304640b751bb815a268a8d9c4e509d2164a6e5c1390c1e372a665c193049106ce36b810b096a06ca39ecccb0e7946c62758592a35b0dd422a518b88620f2c25251698a8615ca8b3c18b066e0a3c18c5161814207328afc60314f118ee842863aa2a71b0435c86a0836707f426187e90fce1cbc80b81b302c516262c68588a28f0a5c18c50ada15a0582896c331129944968ee8a78977304e410282eb1771447e36086c7085a17c42e9510985260b9287dc6b90d8e17ac323447986ce0d8c23c50f7a45a271231fc3670ba213b231dc63f0d5618ea87ac201114d11ee0a4848508f5262e4c584c0a0f7081409c907aa05302d40a090288e7f1e1c39f50dba2be1a32814c3810c2a40a2861d0c30921433647882f11351430e2158b4aa15f17fc53c4dcb9b9618e2852c307048d428636d84c6a0f742bc260501982160cc48c284b50fd21f9c397901702c207544c644638282118a39dc73b0989262e80c898a833f067c02f50478d721b1c323503b8f4e3dc2814d11f07f1409e09c910e85b704e416d46eb8dd21baa812c201064e43323bec6db0ef9406e30684648efb08143be4f6d8dba131a42ac8550bc5166e294859a8efb1df48dd4c0d9eda3032804c32d12fd3fde02b81549feb183c177863c9fd714a44f3459b8dba166c2634fc18d0e1a0c7914fab8cee1fda7cac15305d10fd61de83f49ac335ec62983a91ac13a2e6728f87074e3e5273ec33b0d4532167458c85075639f27b8c51724b5375e3f68793098e074c86d430982020c22668c62d243130066eb83a91bdd074660084aa82d310ac8e8416582d207440b241b383aa06ca665c77b05b51cde36b8736986f41848b0836a986b191c2484c33917a0bb445c4c2f9fa22a1a615c92d05e22972614c2c12409309e7928cab07563bda49dc93d070224ea5eac07717a9308636d84b2983b065c18e4c15807e48ca3d9c51124321ecc2964c118bb2498c2634c0d99b2332c6604c0399a2339c1d28cc89803065c0c6834697f3012c237839e86130c241514bf3840a2fca5fbc13922cd2fce30781390db62fca5fac42b08952fce26387e90e5e1dec41b82db02c60ac431c4bf18e02017a5f7c60f027240225f6c6db17d3081426340b3802602ca5e0cbc113892f560dd80a496db00c45b647a78ea21e9c3764bd18d721b1c2fd8646979b44942634bc7861a092a5e0c2ed13592ef620d88689773042c8e94bab870211925d3c0f905412e3602b813496fb0ea41d58f7096df18d47d5465f8cbe406a5b6c1c3026a00740524b6b81fe10d2259c4b3098d2d96307863c96c340941b74b5da10a131a5abc18b0631166e3f5881d0b352d463cf8422969b26d419289c695c32b840894b438c5a017a5a0c13b221d2cfe2da80e905192cf692e837096772bf490c4b358226003404b4b3181d22372596c201161d20ce4198638965308545fa4af589ea2bd2592c25523f12c861029146963b080c884484189f2210258bc4f32495176e27b85da962700bc8074b1189ee30d2587c4af23591ebe10187ae961719c487a485383be214a583c32921851cde19287368f9308043e44a85840e2a124cdc4b113351d8e27e87628c9f0d4c3274b05805a403a580c48d23c52bfe1a8920c95f70ccc87d423784a608da57bc14f05d111f6313847c95e70d648234aef89723f02571c34115b70d240c5831c884713d4211423780d214dc11b4acf8c4e41ea16dc60f05b52b2e26287c107f12b0e21584a9831a12a2559c04b07352a6e0f381df038d2a3e28c839c951301240fc4a878a22089a3f0c5cb054511f68d88153087211f23e4c4b1098512de24a8abf096e1f843e445898b1213b2542c0ad231e42ca541c55b0daa167a540c0af0af60fe253fc079049529e635c86c10d3929de36f864494c7199c14783390632079c1714a238912274e2fe864a933706044c5498d840206ca4c5c201036923a636d91a891bb16d414548698db608148a991c28f6303ac5824733897612e433fc5c50869181629a855e8b73171c3024459a06e044a212c4fd0a921d8a1f0c4fd20761a6c2748572878b1b6c86541a3807a2d1443483e10212114c16e886916760e9426484f506e21e6c80187a10e2a1cac3cb87c71ff60f845a087b115020f1446e8b3f092a109421484d30b720f241e1807107d22d34399810d034611642cc867f0abd23761f08b4110d22cec26482dd074a) (ReplayFast.packedGroup 6 0x302a10ec21d0dcd0a064fb8bdb16f22f8c5568b930a2200fc16982290e9e1dc41408285050e0a2407485b5161a49dc5f54285850a2e4c5ed8b79054e0aac4888bea85030a148fb8b5913ee2f8c2888bdb16f22e4c1698aad007e08a43a7877105020bf45db92db17d60aac46e428593ee2f8c2888bdb16f22e4c1698aad007e08a43a88be104220d5456e923b246a21e414086f706ba21ac5eb822f242a2d62140c9f717c614445ed8b7917260b4c556803f04523f443ff874f102e2f8435e83550d960a0414280e9161a49dc5f586470c6a13cc4d885dd160e14aa43ccadd246a48ec4fb8be30a222f6c5bc8b9305a62ab401f82290ea208441a986bd06aa1b2c43c86f701d22c3493b8beb0c8e18d4506495f855a069c4af4bdb97b62e4a5f0c9f706aa0d5c5c98bdb16f20b4c4ed4bdb93ee0d4c1aa8af9046a2bc48be8bdb246a2fac586835f01d600ac15b8aad170b084401f815f21a52d9e01581a7012d2d162c0902895d714dc2b24abb86d6427c58b4a8b8a220b4c29787ff1fa205e4114800b0515056660c8be102b24c0c55d4159957630645f0800309ea00f401783710f2e2e141ac8b4502b22ffc94083dd16ce2bac3a1c21300d21b9a0accb4518322f8400184f5007a00bc1b887971fa22e141c383591516043c10891d9044e1b9c919815902ba02b403580710e85306631886bb09761b2460c83b9088641cc61a4b45807e2d12981c3ab0005302606f916e970b03ac0748b85120e3022980c5b308511a2e25a82010d151f6e05687428fa71f6c3e945e98bf217a427652fb86ae163c3674195832a4bea97fc2c506314bf60cb867106314bc61b284fd25e14bee0c88020a5f30f3c25244ad832e12b2334c6690cda13b297bc4fb16094bd615e821aa5e700cc05252f18a8e13b22d2c5a50d9d402e15b8b1683070954805406f9bf201bc11c81830dcd4bbe2de828aa5db14d41e45159804a017a1c2c511007e1e5c1c28fd123111cf67b6915908c9039607380e501d21cf2975c3550c3a1b3a73ac33d0d4931f673a8e7b075231f26aecd751aba0ea462752e9835208aa8c3c367085e423a2e4c30f230d170e2e685c90d9d17062e185c10d9d06d60ff8333012206d2973c5b501e6237492a8426a5cb199c18e52e3823e04c48474ba3823a04bc8474269816a09a25d0cba3174207e2970c6190c2e13b28e7c61b239d424e37190930c2e179c32346458c36120c3224e01a4a23804800501b8276406a96fc6dd22950f561ea8406a5bb1b7c34e40658db2452c3f487eb106e207431b86b10b41018e10581c6800301940008062a5b70b2c48852d9825e028c0e652d787324a0c951c51b0d9d477e8ef8a429e034a8c78052d595de1994220869ca247048c08b8357211e07e40c491228cff115433f844ca5a716048f0404980920e6a135c6d904d53cbe7978f51075632d2968c9f9065e290a967c4db09c615ca966c5450ae54b2e2fa8646a59317d435244e78db2139a7fec6d91ff9068e30186a4822b44e489e87930ed1043e0d18002800b0454002810e94e71b7453952c78dba1b5c52f405d804e0172588c02b16212636333898ca54b080c952522f858a48ba93ac2c324e94426310910885b70bbc16d50fd8b0243f25abc66b16ad3e563138f94a33b19b48ce51938676464a3a5c3630e950e0e1ad8382a0b744ac82d4f8da2563e32949d2931ed92a3e09684548803100454752c58abe40141b550ad840a42b20ccc07f062204040cc52c387122b3a960c4b114794afe0d48113001a024a860c6dd2182167a95ec28f21154aee29a85371cbd4ae662083ab1a59311e62383a518a13e5e1d583a71f2d32462d985b519214ade2d985e2a56b08044c552b389e213e47be4dcd9b9a057c77851419f8605da7dec02f1f79025629b825300d2450404a52b192ee26ec1938a24a1ef43dc47852938dba2b9a8edc2012525462e3e0913ca2bf04b483a4dcb842e00826afc2ef1421263619c831a91230bbc6e5478b8f161d9c89c459b8c061a722c9c22f2271139e7b6852915cd09ae29485a0830f061c8af421f830212c44c641878a861b0435c827504f2038406c80df081a10541ed84e70b2614649588187043e4acc10b8247256d061e19e91db039a3edc0c48187025e4a34010421f8ae2150c2aa85750d8e09ac9598217048e4ad494586db1fba087c2cd488f874e357a135c92f14ba08143c7421f959a180c8a986db040a0ce433a82a70d8215d44f28a171122223c4e1897f14560d44307813902fe08bc135821f14ae462c524459b925a166c49252b7a55a05bc16482cd0d414ad6174928903ce0212959c6c10d720ce435082c519954ac635c86c7255f17dc323518ba3161622665d08b19961ff2895c36306c20eea425d185109644aa2dcc4fd0b71304636d8c1091d31b6c5ae88e8a55b079c0f780851f854aae0c690e2a553233419888b8a54f011c11450f382660732192c323064a260a857d0af21e64222952c1fd114d25f6257897c89671b6c30684b2a52f4a5c49252a3995a0e9c77c52a19172232c178889e986730cc4654125824a3fca94fc8cb113e0bbc45e529d8dae2b2a1cac39500994a6e07d844aa5332124163844c871b0e34026529785e227e26adcd5b075235ba24bc5b5092d43ce36086b921e54a562e2903ea4730e9491c529382fe))))) (q (q (q (ReplayFast.packedGroup 6 0xd9622e80a110cd0d8636b845d10ce0d94881888d095e0d843448b01108d0d867ee887306a20d9439b845d10ce440c44684af0ff6485444a847911160d841b385d508a60424093813310c221dc10284ff056a42da3fdc6d70ff62c063f684be90f702b4262c207231e13121b2c36506ce19548be445d8e6e117444a86d3242a3f74439835106ca0d9c10084b509861f943f687fb23c245f239bcfdd10e615f42c088930816222222ecb010dae12d439b888d0ca6060423c888b04023f744398351098639dc3f2813b02821f64430887b093e123430e845d0fee497c2be889296033f7443980ad016a216c426c40d11111cde23c888b096a1b5c7ee887306a20d8c1b28367095a21f4252917702fe1b040ee81e703d2101c44480b50e6e2c0442688608e6f21f439b88769fbb09d47ee52cb86c20d9405083eca53b0d841b283eca46b081c860522b8dba0604085904a88f3120c23c521d8af61e3a23cc61b08f148561b183670c1e183443d8b4b1115484e3f5871d22a9483e12a91549fbb09dc7ee516ba2062232895c4e711293f76449916b1112216c20c8fdd091244aa7eec36106c63f7424583ba9fbb225436e82070af60d841b2886117da1fac7ee871d0aaa455404383ec8d1b0cac346520b86ca0d9c929516b8b2245aa8bec87d0ca612b4446516b86c60d940628406a2af079c0ef81c8a28f3c7c1d58ca6a20b08bc86b5103831a45da7b7c3a91edd435e8aa910322711a9e06286a69b4749f442481011b450fd61c08bab08c2131c358841b0fca129c3de83f4a18f08248d050a7840a24b2265c4cb078d4286233845287631b7429483b0a0970804258873aa0631214825501b88a649cc1674c23896a080485b4c1f8dbe4b2a60dc08107ad2b2e36b8aca982f150c2a286ce980b04e417791aa959702d42c08aca97f71f5480d4bc38d6a174a5dbc4dd24392e063de90fc885f10bc2264b6f942e24b41758a0096c71b1c35c864c8be7179c2f984ec96572dbc7d34b25a4ee192a58ccaf3005a45aa572d25505192ade27d84f51e4d2a2e2da828c946b00b4506c4f50a222cf24b6c1530741259e17e8a3504711166017845906e108760c0821c8f8302bc86387c125bd257e10390a092b716d41558a8a8c93429c002450d8756143421145139e522edc69e449d80820d7c7f686e7083e47c2228c3fb15650e0e071845708690c960418551049109362478174844304e491582da843b0804258903122ae127a0fac961064a25ba0b9c1f502e6116c14041f583ea2e0410e917d163108760fa8b8116560424578844e83eb27dc0f181eb03e207d410e8ba105a61af41668c2304422f0c3628355182e1a843428a1a843b08845e189f704221b141a986bd03c607ac1aa8357163203a460b81c903560e0c5b1824d23ea47dc5fd8c1f0d462b941ae806b04aa1a1c015834b12da256c10e870c870727dc0f8835303ea078c0f5835505fa12744b3434b80d606b404b4221854e27dc0f881f503c607ac16582c918462c645d085b501d20b4c46e8179104e402c60d417393ee07c40fa81e303d60d641108c1f23ea2d8c0b9802d00d20d2c58c8383054e11445c080e917422e1455b445186960da4228438386960da41c18b8108a32bc459584508707088460f8173010e0d2c9018bc323ea2d8c17e834b163205cc043835303c607ac5e181c512bd0d2e0b98221183e47d45b1926d1786093c8be8b8105fa27dc0f8835303ea078c0f583550a2505ce1108c1f23ea2d8c1b489f703e20d4c0fa86bd03c607ac1aa86cb046a2e041a58bc305fa05cc93b8ba10c920b4c9058a0c82e7088460f91f516c60da411a8b8106962f0c17e89f703e20d4c0fa81e303d60d5458c8ba102e60b4c48b815f156d0d2e1b48221183e2b948ff92db05921152110c22118460d2c5788b8086970e0c1a58b630442308c2828b2517860b2c81e4b2593ee07c41a981f503c607ac1aa825105fa144e4d5849d85a62e821c1cae5005a0d2c5b18221184613e41c1819b093a2f0c17e8fe4893b0d4c165833e8707094c1a991fd164a1c545e1881305962bac33a834086970d5c1a9824d0aaa0da48fb83ec844313e41ac835306aa0d5c1108b63049a2fec29a91f715ca00b4579806b0f2e1e843ce8ffb0e56205c1e4900121ae2c641a582a705620ae45c08bc3053e13a4852434b8f8e14d44fb82110696088c5c08b2b180a16cc0758427256e12741c187470bc20444306901b0cf6144c909422382f208442da80e90e8e1b9c11188dca1af27dc108917d170216d486b422184422e042da84f9220a403c0148ab6a20b14dc27c835913ee08443cb90d78e8e144460d42218a6e13e41b4835913ee08448be8b2b046a2c64602802d00d22bcc07585b30f2e1b9c6fc8747044208da869c27f1d21187e25d861ea053172c1524ff78b6603ac86b4433832210cc25341d388ee0e82069c4fd1519033606681d301a51d061a781390e8130660f3831897ff13148ab84a097d719ac8a34be38b024a725f0c03f17b713d45ebc3ab24652ede1298e6a97673da41298e729727091403e920e96f317dc3254b598afa2b9e36e8ae725bd2c360ff910481e703cc9774add9af618d46bf4aad9fee07e24d8c4f909ea13ec7d9487989ea13ec7d4486b8c3a0b9a148c29105c50a1e8a881c4844f2ecc11342859766) (ReplayFast.packedGroup 6 0x243c16e891d247a191a16ec10911ca243c483800307460dd416e8b9516e613d40748da920fe06a40d582b115ae2e4496d8bb485bb0dd41d1810911ca243c483802700060b74383870b0e4e1e845bd80e90552044216ec02700c20ed416e491d82122394487890703ca07cc0b78027000607dc25d81ed09222e0c5d080e90552044457a872917be20b421e8c250b6a2c5a487c1e503e605bc9808b9d22422f742218c0691cb07940f9810902de07b436484b908364c044728495121e250c48e8c1f128a071c96d81c89287043c1d18375128647645ca4943821207940f9816f08364c04087803f004e0e8c0308701042203ac1af86e706ea239424a890f250244845ad8069235e2b7a48ec1e503e605bc25d849107b21132487cb9922422f642218bfc91cb1b240f982e903ca04240b781ed097224748d781c7128a23942fa86030352250c48782ed15ad46be28281e503da12e401992db039246bc10d53018d7612ec3648647089e471c24852599ff61f1c44c4963896a12bc4b151e9a56e0b4c413817901e52d7e7e4879702f203a42da8b3109f63f2498f879d05de47a258dc02f16be1e5255ac1f703e607940f68b1a88b306a422c4a97952e496455a4c3789ea30da4cbc495132d1926017864886db00bc089903706d922ae976800d260122a645584af11514c961cd8e80a64714142e393218542005c10d4b1389ea2c4a5bdcaa108462dea409c72b10254c7e7e4802f16bd2c6e5d08ab902be2c6a890c00309d6043a803c0af0af6401a39fc34d016a1cfc8904bfd97fa1254603531d8d0208aa16ec03f05b94c6e09d91d4a633081417888e8a62f174c27653158bea4202888c6d72221118e30a84628b4b16a42d252ff8ad615c497045fb85964bfa2f5c5fb0bd613b2989c1c10acd259e2da84f70d0614dc2f188271bf205e44b35311817e030c8c64ff7856e057c7fb530f89f61a044c78372a61b065c338926506320c940e784aca3b7102c13d426784ce1abc890484f8122213a8e2c09123b506d680b81b48f1708bc3c591c4a06706348194a8980962a22985c20b014245440e352a7a2ce0a3c7e292a69e7f062c79f5033841640ca984c20920ea0712983c0c300412ffe0c0820117fd415e1039056885303ac214530593b227e44fd89f3168a27f2951c95512d225e45a2897aa02b121480a48238406016c411826a8f4f1e9c20b4fff8592116a28cc519254517ce7ff8f70803f007c2f945e9803e17a2334c01f0cd1065600f8194850f007c14352e3803e4b8a8a8c01f22a1424e00f9092a5c3007c9704ba3803e2e8a891c01f224543fe00f90fea283007c8a052ad803e4ab26e5c01f1b9542be00f90aea4d3007c9345289803e4a228e0c01f2381162600f8588a24b007c89251dd803e47728e5c01f239546fe00f91bea31b007c8c6505f803e417a429c01f10a5422600f9088a0df007c837502b803e40aa810c01f20413f7e00f8fde9f8b007c7e24fc3803e3f0a0a6c01f0299008600f802089db007c276530389a6207a6c4c4431b114bbe016836ca597186c243925e979b08045e652bf8cca1a720e9c51b03a50a460a58290a57b0ce495e508f803e423a5f7c34f17dd4abe01592be8e77080439d4bcd8dae2f3280cc201203106ce19881b2871b030c1c64bf385e22fca953c6bf05cd4a7627c855ea5233edc171526f8ade068a406c4b1101948562fa864aa4270dd41f6520b87720fb28f1c1cb038e04cc1a051e1a5ca0cfa8c7c133038d45f60f78272a2ef03a45705173826646b28b5c0df014944ae2c58272a2070e9c27d802905a6105c86bc7510f3e0dc253bc4890bea1afc53b503986320c542a7853a9fbb190432186ce8cf3133c33c4f3f867607226d4c02f1b513a0630c851c9cef00bc0758da9a4de0dc2648cc91193216f466b484180522102666cccd195e0ea479a4ccd874e0e9465d4cc38c3a307a60cc4fb06e12c067768ef5075232724c5cc9f074a32a244bc3a707563bfa44ac4070831224e3b087f0911b1b8c323488b8dbe4aba3b6c2ab0ed922261d58e8091070cdc10580a120cd21f630e82e888f300a423c487b8d7e1a82375c6eb00c11ebe09c82ef22e61eba43bccc3199a0e9466f421f8216087a439d2911b5121c602d8c0290cf081c81c48618b02478a42dc5d508a521361c090fc8edb13ec2da876d01e5211e30e82e48ff7484c96f47379e7e0e947ac46fb8e9e1dc407946898dae39da28ac28f05ca0b8c35f8c1889ff343412a8e2289d70e14211447f89f2094c2b0900506dd11e65b0806088bb12545a344178a2e4a9a1b3c2cb06c749dc0e643618d7e1a7a00fc361112e11e47ee887309d6222405a8581003e219c10084ff08ba0d441b18367030212c426087e50f7a43f437d8381026e222c20b847f1126186c89544eb881a117200fc45d109a0d8444b8fdd09d6007c43e44eb9fba21cc05a858108ba105c96588930aaa1b74438822f0a2a099a00fc01f09d609248a644ff88ba10544414479a416223222ecfdd04f60d8444b856f0dc2216c905929d111a021c20582071112117443381810962262c18f86a30d4a199c301887d064621da22ec08710b60d8444b8fdd10e6007c275824910e2453486b822f10f90d9610380ce86c30d8422e8867095e45aa1b0c3610aaa1b5c7ee8873253a021c1b2887b10b5)) (q (ReplayFast.packedGroup 6 0x317c1d48dc8a64f189431084eca6470d5c11e830d1f8607e298fc19509554c7612584e9054942b68568be8a617137453f53018c5214b297dc13326154be600e8154a5d707e4539815501fe114a973c01501d94b5e18681f8a57311c40aa52818d261a642964d178756345a91ecd5718a60eac6bd522d941e0bb45204fcb9a8e3f2c69f5221866624c208cc1e103de04640b75093a12632da76ecc9b1db60e9c76e5217988234b41d38d2ea35f061c8b451a185a64b9a23bc04b08ed46664bf832714553d767718f590c6a3d72850c02d16793a2e31a8f38999f0a0455483ab1795320e850849091b323640894c7f8756320263ec14d15652df67458b7d198e0e94667488998fa320c4448c7e99070e941d38c82a31f196c401515da5c2191a89dc09112ed3f760b5816d03f13cae6668fdd1e55197e6b7865f1aa1448e95c8d3892b718d4279895aa24314747ef5101863619bc0ac407780ee0292869c35b06ba3cea863ca1b05de24c284eca2d06522982247c50112a10936126848f164930966128d469bcb057c6f2509382be36fa6cacc7b02be365283fc15f128941ce11f815984320562830c1e903c2072282ac6bf0d6a191a61acc3512ed412e2409178a057229c19988cca0534b044bb500b8a22387a7eecf41075632c27e5c3ab18853eee7e18a8c9b531a542e04c358666290a614c46f07352cf627a8b3c984b18d46a54c1781f20082603d055242d2ff6105818b038d2f7e0f481ef020d23be7ef869c8d8717f436146698cd21532476c8ef11da23cc47a8b4511ed2f765e089a897b3006c21a4bb58cd2129259ac02b0e521c4c59a4ba183522e825d7c0fd02a92e8627b931c959b2b344964b9d9e1e06a46994b99a0ca474493f4b978b960a824e8c341231e0d12251c4a30a9b15341eb49cd825a0b3a4d3c9d1139627344d38b4513652e5633484aa915703ac0d4802b24b21c84089422b835200ac11547cb9092168c93944d989ee14d41ae84950b661fd426c87b50f9622aa5c9d1cb004210d404d8b91832a0f440424b8d832600825c1ce9b01d236c25bfc3d92559261625a84af13092dee0c9818f004111de23b915c96ef462c8c24b7383c244025b5c355028e07e256dcadb062d04a605f80b70831046608c8129211d2d6e24691d296630bac8694b1788564be257ac30710912b7e82f8ad7a11e09ca55cc04107522ae2568c02b03523eea563c4f31f952ae60af802700c12ad62498434956313ec8544aaf85622cc2556c6f1206e3062555c13115352a2603f81f88d171954195868a8c9b186c243864c8007000c5444519800614622d2c0030b492a9e0018fdc9543000c5c64a978006305a546c003218d29ce0018aac92c7000c5c94943800640a248ec00325f51f8600187e0921f000c8914907800648b22e1c0030b85170600185c0908b000c96b47f980064baa327c0030c9d172e00185ca8e97000c3a54755800646623a4c003234103fe00180fe8e67000c89d46cf80062112364c0030e911aee001902a8c63000c3aa40578006015a06dc00301b514b600186ce83f3000c0fc44c98006170c5b544bd8dc217dc44586bf0c32424c34f44bb80062a241ce44b981ce067408943878b8e30a216ec5170e8d07de0c0904a83e715ec53941ed89f624720f2c5b505a62cc46c3900a82b32fac276410f8a76137481e40538b66011201ec01d0495000e00181588073094c02940038c620b7455a81ed05ba055c36486bb0072191c25d849107464c04483803d03ca057c00184f5121e043a0f6c2dd02ae00e49808437007a07940af8aae80730b740f2803905de043c16982eb03da110c36481f305d2000c01e815f097612f45578aa116260b142e382a10f32280c00d8ff1091247b41cd8ab0807307b422181e500060b7401e815f00722c4c5574039821e000c1c384bb097a1e5c7e88417045200e455883b7073507b655a82dc83cb00f425d84b903ca07b422a867f002e038c2828a8d03ed07b601e800303ca2e5458987991fe21e7440b87a10e561e5c27a835905ba055c1c384bb097207b424883a30a5a16542649301176a241c5b982150de20ac42da819b10621d1c2f18baf0a6219d44b182190ae5132601e8439173a03ac2ea82dd02ae12ec00181e5172a2c4c3cc8ff103da12441d1838720c21e8439587971fda00bc0fb92db15ae0edc0d48aa7172e044c98c91f083ef1b240f982e9000607945ca8b130f421cac0178b910356044c15382ad26462dca0f6c62b03ca2e5400183870ff22a9a0f2c2dd02ae1aec25d86c906ea1ccc0fb81f303ca07b45d042dd85ba07cc35d84bb03ca1b242648631155e05bc1ba8ab90e67110c61a44c98992250c31883690d7612ec36487330c8e115483984908e671b240f982e9007a000c27a900f0f421cac16e8733035206ac54b8aab01d204441548aa695572ddc96d8ad0952f1b240f982e915270b149914733821a001407180e901d60a9c3998fb916fd250e00184f5201e1e84395836905ba0e8c318810f12862b1c56f8439152e00f416e81a903562a4c96d8aaa95bf11344838b82958f00f400184f5201e1e8439580e920fe043415482ad03522e4496d8ad692870e8c00184f505ba471c483890e923b0ac484e490f80062a9c5638aa10c6a256a16ec2dd00792396385922085bb1aec364810911ca) (ReplayFast.packedGroup 6 0x4acc27f93d527b24f6c1d593d69efb3df46f18fa916be3b2a9eec2e503a60b8a9edcd5104aa3cc29eccc4d04aa32da9ebc38506dd4f566b793d384aa3d6288cc59122314f4630d839e88ef0b9423b82e2946b329478c8ef10756384c78c8d35146a3bc2640ccdb189a094c6404a6594ca29ac4679191130d303e7d38c0f19b54f3e2058398881f0eec20783a0a77f08fc9df53cd8a5a146431453cba64e0b929b4c4f509f23c929adc029005e316a8e4cdb31dea3c9c0f68e9c9b2736d46c9825319d946f674f8e5104a6347285dc55b129517969ad93691a75177e15e82e4899b179426685de8cfb19f40025057a37a3fbc54040db895e472482b87e503ae1f6485d40d581aa036a9e4c5110a1944c654080af226148461379210a17f42fc9e3c55b0b394e7e2be878e8f23329c3408caa8203040418d4335a73e1e4419a47318ece1cc235dc61d20be1aea9cec4e927394f1652184af14794f0e0d48b34a783417c13953bfa11e44aa890ca79224125662be857b12b11aee74086baa77b1a543478c46a35f079c8d753bb986a26ea9dcc1c1037607e29dbc35501fa460a9c9c6c70b7903f607e9392a33346644e153b58d0a3eb29d9c6cb0d7a191a9d8c18d00c521ce4398db2952f13f454b868f0ae54ebe332854d07d94dc67dc85c7020203f49b8829ea75b1b7c32353aba36617020b2c10b02c9301e29b8c06a7532f349d3c33314094e9636f915c9bc31b7c3504c4786aa311a6b6cd6d034e37829d1c2bd05c54e8619b820ea73f069c59a443188622ed29cec4df0ae54e6e35f86c10a394b5e52f809f14554a1699390fe830f4d0c0c39280a35f077c0e241e5856e07925afc2b116bd2ffe2588bfe92cf0abc4b350b983c242e2487c209121d2f3696b8bcc970b09e48d74aad805e2ab225cc02b097100e60168038962f19b458b4125828e04920e9c04b03a51dd615e830709be1374942824a80871dd40214abb804e2e12113c211044d135e27d8aba88ff14dc23f4221869e088224ec4d7093901be109806e81cb0d3c0725255a4ca49ca58acb1524aa03ca9ccc6e724614e5e492810b12ed4e567798efd074e329a9c9c10103f1126e00e81930935436e86d8a02a7234224545538f93ce28645298b4514954e360a684670099433686689c497030dfc5c0538ba28e3bca30fc61f0a594e265e689a8a25b2d344d44bcda25a271a04fc32b1799026604c809f00414e1e7ca89bea4471874911412f8d821a8a08ec11d025e0082344c0b50d114e162c385e8a3c347841a445eb8b0a161c2f59046a70326fc9c089aca7072ff41a05381933e2d144de537f8dae271a533ccaf1db6057c6dc4985930a26242588a66832b065425345a983ce02147e245a5a5ae25822b6c32712c115a62b685690b524b848ae868f0b494df61aa8fc5004207e408082e6a6f7290c5268a1b14aa2d144f44929925224929bcc2a115c54dde28e9375890a0e6a9b9c6230a390e3e311838ea6e30d4c0fc536f8bea4b720a4c04b02920e829b6c2531ce14dae61a818b26914da668a82511a553fde0138ff6a58b13e434092c4a6cf1e847e45365a69e25bc1948982a6c7010401f8e1ea6c331ec1298c42a6bf3bdc69682531cb934662a7852c9853000c61481f89a2f41543228844987b09541288d191a2e30f29aecf37197a0eac7b24d1984aa094468c535ba6b609541278e68a6b73ba41298e5aa6b3223c444825316f9307615e8c1ca6af31e41298caaa6ab223c5be82551e554d4e187865906a6146432c830d09754d4615e82e683eb07d49a7c333064e28ba9a6c46708694d2e02691508cb3091c12284e30cb14d26521832914494d1e370869ea66348dc49252d7865a0cbc4c14d87842e47025b2c34516ca0d225e3c07f178d2b962e093309517154c276466f83c607c40b7463d8db218f218ec31d0cd619ba176c98112c20bb44b4499389aa12d42578992943f0d4c2968631143d125e24b925523d52886335831c8f9f0b942dec6bf268d109e2138ea11e163c8c78a80e9157e16f45724427944203ac2d984270f9e1f1c3ba882715163a7c4188e9a94433c4c74b8f0f01d216d44188d871515282e96b896292fb12d44be4929923224a447f8b45124d25ae54b85728d1718d41778a2112d61a2c505430f8a9e0c3a9a3c553264d2be657c8452983b19c460e446988d212429a2c5110a1e38320c7c2bd063a064c0c78dca976f13f45db8572a68715c42b59326a5f3006497c430f861e091a9a0c245048e005426e821aa67f120422a533d9ade18d46b952458b8240fa4b2c09112c93536001839e8f531ea410d8013002e49141ce47a989b6137c3d4839c988f4c9c296488f9a9a311c1d5888ea677336c7bf83ab1f4d4ce630e888aa66f1b7c3fc4d4d9a9a35541d48c44922707840f489129d63041c01045458a8a287e33584ec940f281c535461f8c3e188c2764a07940e24dc5f98a1e918f233458788c69c5f3e047788eb11efa256c717446988d2114a863d0c714c10e3e1c7851c8c5b18b40304d5b9ab631328dcca0f148246e44925335840a227a999c5d301fe10b40aa53318b86114a997c01f208d19be33784eca65b1224325532b86ae14648114de59bca336a994d05918994c2e6f78dd10756319a6e4d30b207931866308dcf18ca0e9c6ea4c619b920eac1d28c609b93))) (q (q (ReplayFast.packedGroup 6 0x25da89dd13b118146f61ee940f2822154a8ddc6e322f34c5432344bd8b5645e464184bca037230c89c88b4897b016480d82790dc6191425e85950826102c68b90f304ee08648ae853123762df44478f2b04aa23c4a1988ad134e016c3418cc8a37726ec61a887326c1402e287900aa2f301646419179203601643718645097a1654209840b21e639849dd8277184e448c12a89a6a03709e437190550c8a0f7480d93f125f24bca80dc13321da406a8bccc830b2a39847e0cfc11e521a147904673862619ca428c2790826102c4dd88f1115a080c02d88510e3a1fac9bf914a90a321448dd80d0a28f1b8c92f904f181a186c422440fa596497c30c840ea07322241288b7c9efb01dc81c93649e031654730446988d23b766138255224511a6234825527f539e63568e6127f609449fe4e619dce3b6c64d83ab27e9390e73c93f69a3309e4107859527e247ec03b8413081607bc18a93651dc64fd46148edc990717f402c494f929e0cac4db4ae58a7621ca356cc83184d030e0a880c28be7120c5729178872b4a741b940c381860e522e1c5f30c1513fe95488a688ff47dc68c8a7e80b316ac02c841309fe12447ca90f704f24a7c82982770d5a11fc20583ed064a4d6423385c301222d546a8c13306ce114a640c09116ab25a446f82ef130113fe35680590826303427f8c8121ed13fe35685ad2676303413b847f00b2104c27f8b551903102c9594b55a676197c1298c0d04f2414c15e82cb05923df42058b5527ae32025aac65927424d4a59ecfcb187a48f2356c41300b211fc9988f95092226ec13b89dd08161ab23e7d29714811ab66a88e4307da094c1de8115147111fe02c841308fe12447ca9053043209e494f8277010e16b42d3840b0b8650249b9871d0fd6452c4af86d714c23f7c2cd447f84ee11fc0438059082609e4606840b0b870dfc959929f28121c5c38e87bd0fd6452c4af86ad22f60fe4525447f80b2104c13c8277266216b42d3847f26623e5424883dd101e3e541aa803308aa112c07d85c3086a1f3c04e90ed0d7e43fa3e7d27520a208643e7480f8a0a244416287ce88ff00cc03c853b23f647cc26e92a7207901662d5827700b211fc6139123167a203c1928279115a1654a188b5511e12cf6a168873864a0fb223fc4131376016413b880f064a4d7c9b485e50b2a11fc2098a3509223e5422b827908d20dac9f48797059210ec3e385ad0b4e23040488977023e2e5c8de91eb1cc2094c789480f80b20fb2234cb3d1a710166209938d08d239e42488e79184e09e42ca83dd2576203c64188f100b2327402d88ac80b34aec9b4942b228e493c2b0935b00b2202c21d8ca119463fec22e480f806609e42ca92db101e086c5b684ef08a6119c7808873272a1a042af88110f3e3f24580480f854e0b2415e845308ce3c04439939509ee1a042af8811101e1e7c40b8fc90bc616d47494c8399063b6c1288e5c990750ac128942f193511a620989bb08264fdc2488f95271a09dc13c85950b5a169c9f98c8325b611a45b689f927fa4fec2298537039e4b1477c8da727f30ac474944698b2a4fcc209849104320b249fc93fd27f611a422985370a5a119c96293731df23f7c3408a4299074fd464192d112221a92641c1a3186a4d249b58133280240e49178c82a58b4d6c9628f27141a386a9fbc59527ed4e360198277082609e42ca80790a7647ec8f984dd0a9e50440c5903d0bf60c64161829500424e346528ef11e320eac9fb538d8922114c0e481e1271950c6a18942aa86700b49275431805a14dc927542f87563b9aa16d12326be50ac1298f25075632aaa15ce67075631e2a14c11f08a516a60f785a8a84f0ccc86354259efe2aa259ecc411a5a00a459e8d00a5c7078497181c6967b144469c8b3d1a594fe64fb828127f22ea29f9cef31e3e329c9f98e14a8472a6c171542191be2584a0fc2f11301507616487a3280f199c19f4679a6be4ff49b493fb26b6094c33c4c1d983a0d220c7c345031e0d229f4d3fb04a64ff2736cd3f1cda094c79b5361a80e4fa49b08253004a39c46fb8e6d070a0dca33cc6791a71506e35f851d143d506617481e705d2077c0e55417859e03f46e55415929a26f44e38b77133d504e15782b91b2d50468f98337021d503e0198bd523f62d92a06c93105e22982a05c36522aa46eaa04c207225e45544ef54079eca3cdc65e8f7f1c5150160758abaa8071a940d18910a803467c88086bf0a394ffe08f81b7000600829fece671cba4fe46fa53fb9e4a3bdc70c93f9a6b628329c8c2191fbe4e442f79346a7ef3c646528e1327e63bc29facee719363b6c70493f3805228329f8c20f27cd19e61b8867916794fbe103820111394fb61938a3692e70ccc1948972a53b401494e53eb8bfa24429f4cd3f1a8e340c2758c42a7cf241c97953e592620ca448f4e799e3232941d58ef08bdb17b42ff84ec98ff3a1c63f8e7896ab016c64e47378e6e3cc223fc28115aa2d545d6847f154919ce2a78672a7c703f415053e1a6460cfa0a4c14907754f7e1538348a7b7078c0f881768d9f00c403c91f71f861b3a9ecc2bf11c509061208272a237164488d86a6a7af0eac73c53d59ade3d641278e86a5673e541cc8ab30a360ba26a8cc4d1ade35446868f7f89ea4f5a5a8d21916a21d42721cfa719b63dfc2758e4289ff) (ReplayFast.packedGroup 6 0xc9483a942d0ac6204453287a9867e1ea49724a65a7160a9ca1893c31b4d19e61ca8c27072a103c89185951cc20954544938a8a9b006407643958cf225543708675081e016413c85950ade104c2d3854d1376262c87886bf14ca0fb43d187df0a0a008c6238531079e40a489d8d53072a35da532c56f228515364aa840f00b2104c2d3840b04322cf416582c902ea15bc37092bf07da1e8c840854d14ca3f7a59ed26f12a919e6207895504ee19d42ca856f08260fb419287e10cf226ea3f0d2770fc125562d58954951f4ea42d24955881e0fb420583bd12aa09dca0a4a89835a2532532c01926ed2556207841308160fb4544805904f209dc192935912aa299418f8c3d167a093c6424a65a5660c945328fcb250e2a3c048848525452a3e46684b5114d2556192935912aa29964078a8f14ca05d42a68acb80324dd2544c41316b929961a28671151d25565448a65205609540488b7d06fe2552532cccd159602444aac2071306255453289789597233445a88a7118608045654a89967a3f2c1168a89040e13043f387eb0eba1c7412d920f225e277a5aec27904ee26ec46089dd12ee290c056884f840e213a547c80f20ea2d92532c0af17c5103e2d5840e8b7b111c352440f881e49dc2de87e1a83a1a92399c2c9280d16f602c840f04f200c403b916f00ea09dc20990770816021c40785bd1fba0d4c3998c8315124d9483e940b1f8e257a399c2810d8a2ea455283ab16b916f6207805904f200c403b880f0b4e16b413b841320ee102c3f193db1c8616f484390f105861afc18d87e08b7b49dc2de8a8f17b916f64079277010e1ccc2de480f85920d22399c03100ee4a1c9b28f7d0e663fe22deca65131630d41648f5c881f09e4043805902ea41d413b92f323f601ec20585ad0b4e16f4207880f199e22b4a05871d0fd6257c4e24ccf9a2e09e48fd8ccf20723cac96d87a32102199c28e833f04323f7a68bc27925e601ec20991fb131608646678d1725b6346618e90810a39345e8a1851d2721203e13c805925e601ec205841323f605d405987e3101e16549fd92bb137616549fe93f327f601640ab8e7925b61e8c96290911dea369c64e8e0b1df23a4c27880270f6608bc816440f84f201640ba85a70b5a102c0438d17081e22b44e389bd23222532207c2790816104c8fd80b3081e4dd481c440f999e3cac1a48219081d203e9ba830a8b7b421c7ca90f1101e16f422982190f95345e13c84130816021c8f58a42999f09e4205841301664dd25aecf0106364ac231bc6db16ba1b6c31b4baf975e0adc1558d98975f371c1548eac9603100c25d431d85960af418e88ef06891a7e7ef869e90a708244294a89a05622b251acfc30099287e99390f094274c445b949db9f863fca4c5d22d13f124a603e8a8891db04641394897814602747e14853824e214c0b7487182d62146483916e8cd3488446f464f829e4e8a2f5c63509e63fda2c2c2ef141115a68be887c897b4d244dd440f84f2503ca0d834486172c0444b898a83931a041ca410f9f6e072c7da934a80b312f40e4810f00b21b8c423887d0c3a052c323927d061618c42b4410f8b56043c25e827700b2103c37186450826102c8dd8469260a24a49bd82eb040a1b5c50989db10c22842207c059097a043c2d3827703924b6c3ef92770026103c2348585175e1904356864f2401103e3ef8013081d072602c81c90c3a1b8c4238647097a21f40a5927d0b8e053c7ca85052112287c2078e8108160e6a0e4c5ab00b2406c0e441f583ea44b22c2d25f181a18649e8440f8912103a0e4c059097a043c13b85850dc609e4209840b08d2072432293b31a2e223c5be8f2b04aa22b44d388ed0d0621c20e4c059097a043c20984690816169c13b85850a0a49dc10d8013002a17ac0e48c828bd714148a38aa709060e6c1f68e810cd11616371903d1222136c26e8645199e14ec20993cf08d23cac81c885088d327e449282eb141d043e25e80590dc6043c423887d0c3a052c323927d0c6211a41858569a70a1fe2234c61d108e1b8c323887d029649f42b485950b5611a22b4c5850c9d043e2d58569097a016431585eb04ee01642ca810f0b0a46ec48886ad1469043e02c86e30b2a0d241a0810f146a2ebc32390550c2e0fb41928adb26f2073ca144baf86920d040c586e30a0a19043ef86310026005400b82491f722b6c82486c109da104c20584832649043e13c8b6d25b6043c82a8ae315cb073c22946ad8d222a9a2b4c0590c5617ac2b485ab04ee12f42ca8e6100b218ac2f586e30826102c234864520aa1ab457283ed064a17948cf912c95cb2f3498246ad882640f426e8ae5175e467c89686ad23bd2ebe0198279041e4f9c9c480b3175e3462234ce61122249dc23481cd271117ae2f582808b0b16142c3932e8ad315a480dc5f5199f41549a344bd80b21b8c9118059244a12f20e4c35303c607ac1ab885103924d92641c28113ee2f2c66794248bd727dc55293c9175112f62d58059097a320c13b821924d61b8c8ae82790bd61b8c323860720aa19143258413081646ec68b91bd26f6406c45688f11376016c36b87b71379406e80d8337233a0fb493f85f326b245fc0fd86d7098e289451c89dd25a61f9280dd28b23ee1b5c263913b0fca2df4951901f04a6024480d51f7911e47ae4608a392322)) (q (ReplayFast.packedGroup 6 0x4b4095811b090a122c89a84db067e064c010928d081a0e62191c9b50646253273cc27322324a0a5bfc4fb131d2cb60148cba957709d41924a978d062df2514c6bf0d6a2a5a4b7c96f0ad927067959028897f4e044dd4335866a0284106833506f3049c54d837c86ef3c7c6d981a91a710cd606f833509160ddc1bc8175025a086a1bec177088a05ba19ac33502ea0dee096845a866b0f941ec840d06fa0dec87a820d04f212142468445086e423483a890b094e2acc25f8fc316fe019c116821b04ea0a9c15e86a513824eec29c92a326f644f442583331bd20cd46ba49c1a1a627044c28ee51b82389465c94051e9d270629c913d1ebd12fe222908d081a12145598145026e0f6483a8437094e0834485848d07ca0df41bd90f504f2086c8e08b7f04ea0a9c4e68067045a0c3c18f84bf1382290c4dd8a3d12ee28fc2ad8b2c938314e455d44bf863e0a9c19c859b0da21cfc81484bf0fca407c4ee913914711cfe55d90d925463b2c10084b11cf2139c4f18a29148e1abc39f89c095773bf489e8de91da2337c7c88e4701d20d6c55d4efd9e3e329c1d48efca28f09d4982466da3a24194125866d094944f67658529271d3b2e52489e5142e2d145284cd19d0e3ea44b38eca96ff0df45bf400199a20002897c349067e199c96e50f5888611240ba4879a2d24b3c43c50d9a51e26027d5c5971f554246352833f0cce1a7283cc26d264525ce4b993ed133925f636b84c68a7325f429c435184060d4273dcf351f123ad473d89671f0d41ce27a836aa00f07ec0e3928a9eff298452a88691261357e103933495ff140457f45a5979a16926a9c0211abe02925cbcd53172d3df60dc8134915f02b405a88ae9ee7189448e4f6b86b20d6c7b5401f803e4b8448e4f4d8f961132519c6b714653ac68a88eb0911b4b844464bdf84e62f7c56b4f459eae3d346a18f45115636fa6afd151020d2d366af8a4a945f1b54803496784a2259a4aaca2f169916362c68954848302f412044a38102128a717c1ef2665010e017804284470ac41114c85a66246e2078c4f301e12d76839910090f34e7496686e526011f6e24580fa8af3093c73241218aee15e43a340fb86ea03ec09085010fb6085c15383db04f614041d191ad190a112c161908f15ae38bc7be854914f621e433a836b0f3a205c7b985e30b5e2d742764f739e3a3ea466e8f7f1c8903ee09080fb024245cc7b95077902e133253dc5a30cca45d4076499594f626742578994a0bb509c5aa429385264c9c174905f22f940e67da84c693474e7c90e89a2a05718d4815408583ce07bc0424ff3a64e3fca3edd15322d10a962e781ad035633b210ec2970fb5048610e83db076e085c13d82a508760b0c0909039211e3df2152c27b042e140424082cf238e041493985d1211e168c82f8f7d054a09cc2b590c900fe4a1281cc56b0ae2454c43d851d1fbe4c5a816cd3d1dd6093c735502b9f0a338c7bf8e489efb3df413d421da4e208724b7c32d064225ba7fcd17d05d116969c48ff90b49408e908852c945f0c841978a2ea03704c408f802094f712d42588a7a843b0dd410e41018542040414f50098a024c827fcd3a727113df6280848f22d209ca10ec501207a073410e45cf9b4a3b940d48d2a843b471c20d848108120edc1ed87cb1efa4a2c2aa8baf179a15ac8a9887b0a3a13b4218829d0f1e48743578979043a291a14ed009138503e607c8ba70b9e0a727f9c5a905cd3a2e7458f349fcf1a9c13d4ccb8a92332c8944fb7876e1a9a7dac20527dd15b64fa856d135109c6138827a9f2f2b5c13d4f73a3fe3dca7beca0308a6115420d8481121221a44fe4f73a4e20732365c6b70d953cce10388b8871b053c1c6438ba64e13b42c4838b0a393c0610390f48a8b151418d4221815a08825d7cbaf24c505260a481769cf306040bf8a289cc3408c1394e4393d244f45264d9980d6089a6a9c3530539323e4b490f912f50e961d28c8e9a33112c64284349a2f1cac0024ccfa4d24df2666c1bd27fd321694d8454946b28d40104c8389120eea61ec201098d30d636c859e8c731b6c31c40fb88aa112c07d905098072bf46054be383d207840e24bdd86a607d25aec38f08692c9637c81cf08992b2e4ac878e94fb1b6c36b86dd14f902fe05f9306821f043c09881cc94671ae428e487b8d6e21ea4aac39326e5250e47489fc810b02140a645cf8b9e467a44bc1a71ae9225665c8f3307563d7a3f0c3db11291f6e14a8ade86a30d443ed4335834e0cd2365c6bf0d8e1b2c30f47a9824e3fca351c9d913ce0bc447f4679864e0ccc5194563856e0c766018f971ee60ea47c4403d8a9e0c4c01e894280b30c7402c848d164a05d218ec31d00b2049c02c831d1fe6082483a8897038d103e0939308872b423c7ee431d8b561a8c1ca83a312aa1b8433a840f00b2165420583ed063a43c431292b30d7e18848408b7d111e43642f6859b20f214c419f935911120bec2b18fe720b90c764aa8b5d081e0fb41ca840b0d4619e41d186e100b209dc3f085a7064a41d418e935917ba08641658d18863b1ea410c82cb063a4afc2718acb07ad2d7602c87e102e91a8e4aa86e1081e102c35286a30a0a4ebc00a81a304352cf604882ec94cb267c87e89bc8cf319e41ca8955184e0c2c2079123074619d402c859508164acc13b83ed0fc2) (q (ReplayFast.packedGroup 6 0x13ec2f147a581d61e924a9c5f5265921c6276905f04811d9697c89288eaf007400a823d15ad1c1e7e482b70e0b41dc3ce46138b524e4c174442182da10822dfc61d2759045e04081170fc503560e180d516d910860408870812b3b5c64c8ea1012a116c75c84eb1c0d02567658d290eae3b6404a8ead04aa3b4c3528687035a43cc4a94095812a01643b78ed31d9634a415383d91d8222ac76384371d9d02563ab8ed91d9634a47508ed71932381c2758eb9012a098490c87511fae0f647678ec1086e14d403583c91da61254763409584f63b5c7508c990eae3b647658d291c0e0a9c0638275012a3ab43b7805d0e0e1c14393870f255e3b4a04ac02509e2095421080950d0e3b4a210c511042200fc01284f11cb20c94760835d0a6a01ac9288e010e1a3f447fd87470dce486460583c90842195c30985bf0eca44e2765cc991d423b5c70383e709d63ae2764c3e700b1304e0d480048eaf3a8464c8ed71c0e13ac1f28eb8865701a43ab870f2006304c04b832b15d52c060e08b0127710a1601f82d305093a1666e8f8107563ea273ec61f12b5361ea0992671b6d2a2e7ef8a8a8c7718ec5f643618d6e0d826b6c6671cf92d2e73c86a688534f0413d41cb8396062480d43f7a5662d2a1dfd1fd227e2baa090c0eb004e143c7f687c702421d1c7f48429077e02c41fb49ef8af615f44f74cd1a23609ea614c1cd144e2532029c35f00a5308635285c925b92f3e36b8bcf22212f763f581d9219d2f6627988d98b6a03a446c4bcf83b2441a411c0ad0afa208a5e1c51109b12cfe17285c709d9145e2e49022847314dc11c441d9c163bb477c8e5d1db60d6c28b84f708392a3696b897e921f180c95f4679841e29ca097c6b9025d04d60188081014204d20b5cfc70199048e0b58123022e0824546801900fa243c33c4a8d849609248478a8c88df0ac459f415588de05525cdc52920f92e562c684909727016c4784b91a0ca0fb25c6d36d1ec92dd67148b511e6d2dce7648e851f4a259c7d14b6b99a23e9a06ac08101a92d0e65f8f3907563d9a599c6b717852ace22283ec944f289c8db8d6c944f36fc6a181a91ead28863588c20943b4b3c4a8854493832984199898082ab012c0aa4963a7060d223a4d1af12c646bc3a4496f937a25e41938a268adb43249678b94864725bc191856c8ce7172c339852c931f49fc18a49899666271a34ec69d2102448249acb431815246e5ec83a08283287449a8141123525c6288822892b714641cf494f807e326a31ed0850c791db6169876c921714dc19a48898a2e136243ccb9b1c611cfe7728ea71c4a3d8c4ad8f5e8e673a6c7328f2312ce3c82366c7bb078d1a2675b8f8b1f0e38d44ad8ef68cf305ac02b8fdd171a258a337cc6d197e326c4ad8c8a8cd734144ad8d208b9b1a7439986a4841b083479540fd80fe03f4188931c841b2224127888e8103037c0408127041a16f654d816e88a326c42288f8909ee3e1a228c4f109e63e2a19ac4f70aca40147e44149816e26ea05cd2b10ffa4eea05bc32d12ed020606f808103de02dc05c918d21190206040814902ea04b493841f3999625420a4c08102ea49dc0408175025a083419a81f3082205d489a84db029107ce0408175025a1144106833503e641045b582750c961a940fa93411eba4a1c4c585e5139111460408175025a09d4106904116d607cc9868451063219ac1069015066a3462228cba709be466a040c0810b7a04b4337820d1216123424281f3066a1142251c4a30cf22624194897088a309e413a85cd059e114c2288b0b24e5173627e860310f116f604085bd041a49c448545bd810249c413a908d028641d43378081041a1234245848503e60cd420683db097e16f455990c90b9a25bc77e87fc8b9b2704795898b1dc9128e4a789ca88a32be416743d19e3e1a1477340818b9a09d4251812d211a051409b866f041a02045b5848b090a07cc19a840d18520fb419283d108a24eec9ac8c61240e223a1e8c3d11b0d114679584508b9b128c0f981a2894708340408b6b091a07cc19a827909461b942e6811b1fba111c21d86cd050248ec5ee8bbf172e2e3c5e98bcf178a16cc5ba82ab261d173624684a3041a02045b5848b090a07cc846866f028610342dec2790dca09d48a38bcd0b7a2ebc9d5903e8b7b4f8c8d98b96894707cc2de908d028619bc13a820d01022dac246848b090a07cc19a840d0d4a0fb46148fb9064a0c5425f85e512de3cac4c54081866a07cc242848b091a41d4095811b088e09e435286e503d6079c20683ed09460204422928d004107ce106827904ea3e4409691d312164234242848d03e60f6c3378501042e21e49568339225107ce13a81f3064a0cd41f64451941e4dec51c89dd147a25dc1a7868883e73e4442a91d3090a04b4846821704f212349568451041a05146c38067057a0b2c0a1813716e6242c15382751d960c7c19a8157081a2e442298b930b5e1734510818f0cea1cfc4c78a41205240ac51c8a3f03e625da4c7d1c91376144c9af84f3131e41ca7c8cecb066a083413a8f9124da0d2434d890b08a6073c8f0913da32a140444d4f9184ea3b2c19a820d1f2204ac08d91352396137c5b582a110e647827c8cecb066a0834846890b02863e427e1c2b7243d3e461f6832523c23bf60e78fb908a53b2e0f390752082) (ReplayFast.packedGroup 6 0x15ca21ac1e1221a02fa212c3210309107624f87d323850f5e9598ace83e72f748d140bb8a0225441eb80bb04ea332c894906d03e602041f2927508a90f5e2a48bc707ae09d489490a524c2123a1ebc275227902ee13a80ba87ab297c25a897e872b0cfc8a9424988ce246a05dc48f017644a40f986671bc215241248015072902ee20a80ba854b0a942e78d37034e36c21cac33922b502ee070854907ca020424880bb03e644a4124807f002a425c8fa81f908d6114c55082c324c102ee105848f0176465c835912881770f5405d8081091e47d41058549072a1a4c5e381f902a61054248826f266d0f5624780bb010247d41058549072a2f1c19d81f901da1d94238826f25010e56105854901be46921c2d1f51b52171c1378cca83e70e1427e895123ea36a42a493bd084a09d40f98249058a0074150438589fa48445c2889a803f1b7c00f93a486f315c47ef861e86df1b6c5204365a3ca0d9218ac4fd0ae50abe104837883a700fc01484f908460eac2888797141a48cc23c850d1fa2166410188911815070e1d38f7115fa0dba037c53700dd003e6f8800f1ba631a421181c31b21003e634800f07ca37ca007cdf107ce33f428380370436379c6c8803f09e2009421b8ded07b2377c6ed806b001e2ca412a876f1b8d070e1c28db6801f364401f85110422379c1f283d907ce10dc6f68df31bb633f46ef835d0a6a01ac012800f24862ca42d787bb012a1bf438a801104520d2c07182d11b8e1dbc15041b79b6600ac69c41959f5e35f40d48df082a317d42f9412383d207840e340f9839a2532024d119009239e203dcead006203e416181b700ee45bc059807503a6108403d8483108e19e203dc1b722de01ec05980311d5a074c210843b032a111403380f905860b2403b91fb062a49dc7648151074603ec35283b7054e070c1578e7b13620dac3ce8817072a0f5479381231d190f562da8b6d0d064ed21cac3d501290abe1578689072a02547498eb30c6a26521cac3d70b6a1a0c20e863507290f5e77c8e7f02470bf409142af93620dac3cb87c707ae0abc23a8123086a0bf464344758e663c5455f8f0a886b048c27582fd1bf90abe1b5879d102e16d415785e287af0dac3cd9003012a0f5c7628e551d7a09443418d1087af0dac3ce88170b664adc157c4d71d41070e39f90d3132a32644d8836b0f2e070c337802926c60abc287831907ae025475580531ca50f5e10a9228863338842758ee0855f3cf47518b291e75070e7a08e271ece32ec75491031dcd054603d80b3032a01dc8fd8315054e021c24884571fb610641f486a502a2070c4c2873e83874d7444a8f2f16861a044ca85b309aa326498785291659054688c82a70946070c18c82af1cf60f5c04a82fd1e4e048e091815112e90f5e1ea82fd12ce125c7ce43d59d8632547688ed50b663ae218cc4a3054e0abc6fd8e671d1a3a0c8d08e56855f14a41578ea109aa1cca157c6350d1605444a441d3a4ee192c1f3805907d20f9c93b844b01f206dc16482c3139a45bc03a803100ee47ec18a80b31d5a042435282af0832083c42883bb03a611d41728678855f1024157831909463a145b583950db614a431a8949239a23521cac97313ad0c669438f5d14d50abe15792871eba28c4703809f130d0abe2518e850d0a2dca0e1c99512e626944ea8a85116106de09980f8829f053c171415182461a1c7c58ce91c9e13ac7d9412399c639247d784eb1f09045e9f288f081f303e489a84dd0a7647ec0de81c3036e29fc03c84df08b649dc7568031022e048c847802103f2112c666926902a210d45d392fc822f44d426e80f923f606f475681170247426402b411781f247ec03c913509ba045c018843b0cda49dc8ff81c30d4a14ec0de81b7033629fc26f84ef08b63ab4847802103f233349348151174e0c6482a90531d420c2c157836b02463be2157c0f923f606dc03c81bd1d5a00c489a84dd022e333429d908f004249a493b8a7f0386137c5d3831920aa414c8ff8ea103f2054421d866d0d4a09840cd87971fa2048c6568f272432386a091c43b140a0f7425b82af1efe296c74d84951d29045e0de80791d5a00c4091914081f3126c1ea81b708b63ab4018805904f603e408b839481f349dc22d91ff226a137c1ea849b00b209ec503911903861a940de81b7033613747568031087629cc00d800301822b5c93486c1208e2e9c07c84a920a625541eb8ea1096d29ce24d927708b647fc89a84df07aa016413d8a07203512de7728ee11d2212dc76f4a0783861a940de81b71d5a00c400c801d00ea241c56b8fdd0d8e1b04823919f17120b94539905302aa1204750830b140d126e1ea809d24ee44d422d8ead0062049c666864b077630343e784e087ab44d426f84db23fe116c93b8ead00621f8c8b780b320a201d403d842107aa2fd424d864b069216947ab8f5d1329126e2e686a521021ad419f90f109350f5622d8d1920b61f0c98f86c100b20f5420c4ecb80b21062763c0cf2216058a760c045104d3ae6014930e9d5b3b249234ea19f823bac77286811dd12ce659c8c0a9cb300bc0899037201d381e5358a690ab627224fac005212a479a4aac955140a19d4896832913e903e60c580f90629380611e827a9417079c0f58a0a81ef03dc7be494f929e3822694d19b24f532667458eda96db)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc1cd416780b6080c3f487eb0e5e1c740b381d9102906be101809102fe0c9c066815f035d2a4611682568967156c8604121840a04ec30686d91eda1cf488787e90fca010441b87bd02761834102873d10d21b648d484b32636443c2d98523004e04845f8419f9fd201040cf4a89988e2e5a542cc3b18aa30e46288c3f03ca3102539d0f714d7320494f4a5b9a6a33d46b78d731a1a07946924a3183522362514ce111a02360c70788ab1c292886505827a8a17319c2858c529417163c1394a07929a07fc456467782160d4a0b9c1730ced0de60b9837882a305cc0a8476582e61d9206ac17301a927de0b98b00925305cc49449eb82e639f228bc1730a2d1cce0b9873292b705cc4ad40fd82e603f2339c1730ce5061e0b98186806305cc01846ad82e61ab224fc173093d00f60b9803c93ab05cca0b49d182e64f324b5c17312d527260b98a28936305cc940461f82e6187a4d5c1731a9926960b992ea930f05cc922497582e63f72264c173099112ee0b984ba800705cc001451982e614624b9c173154d259e0b98aa0920f05cc48345c182e61702422c1731089172e0b985ca8e9705cc3a5475582e61d5207fc17301fd1b260b986c8926f05cc810405782e6015a296c1730a5907e60b981f8926b0f2c35347a382e61e8c36485ec922f09f42ea8109059d233e4e48987146229a44678b0d13d52416154809491f323ec29488f890e747cc439485194fe2e4240ac20322391ebe9b2898912991e2618e8a971e551b16273852914411af62f7860109d918ee294863a8cb7080c3d7437d81d20aa472c433585721a0c19a43558d02196a1a9c3531b720f646dd8dc11b860d4c6dc83551b8a0df46c2435386a63172238cffb0f2e2bca1a9c3531b850df610885111b7e110c21b800f09b236f21aacc5d1b860f946dc83539b4a13ac6c2431588e20c520f8c14913f107ae20691da83b7076c747824f1afd078e2888b38838b18d40074173838a00dc283821b02e63ab456a81f103c60d4c0f58ba513a243cc5c79365151105ce0e283e706a6078c0f5817313a207c60e286c50d7a0f942cd4173838a078c0f8837d06aa489487b835321e62d540b993650c062b620b9c1c513ee08445e5851102e60f941ec8437088611145e281ab17762efc26c8bd28f0f01ac29a9170816316d405847398b6a45c2058c541016119ee0af8c1286af2d3449342818c1e18e20e2c281038a2af217ec4f522c5071614081c506aa0164552923f01020d5c54a82fd20a6480c96d93b285fb27dc16582bd158a079454f4281838a0a044fb803f00b248fc0638bdb247e020406389f717520d5c58f805d05fa1c2c5c387a115e23f24618435786aa0b2493b93b320a50bf64fb82d306aa057c1548b5f120a0b2c6184235a0a6020461941c5838a0a048fa8059247e031c040823505fa2aa454e824f169e2a4217ec281038a47d402c923f018e02044fb803f046a2f6c5e58b69049e3ab45764235a3ea27dc1a98355046a0d5c5e58b69175243dc9d9927715e22c7c5c3815f05a60bf448b435797c227da11ac9f706a60d545548aa5153a43dc9d98af1153e0b4c17e89aa838b078c0f583550f0e016491f80c7010208d41ab8aa9154a43dc33d93b3010e49dc0e29207152919ee1ab80df15210d5e06389f717c20a0211ac28113ee1ce411a8357158219ec014803f075624d21abc4f513ee0d4c1ab874915222aa48f9825115391ce627a89f70e7209543a48aa88f0f30b45e581e303d60d5402c8ba9247e020406f8aed04aa43dc9d99277038a481c58f473993ee2b042758bac8cf727dc5918b8a8cef07a40c684c88b070aac8f3453386ea10620d5c1ab1b8a33ec0d68dea8a1706a4670446f86be03ac570430581d20252132c35900820e9c9cc41fd875601b20edc25104aa346a01dc4f70b6a009c4288ab11f7a19ec33b879700761e62058c35d00e645c2036c02f10a100ee55681ed03fa05e4237817f155e16d40748215005e0d6405883050a6e1d1c01d87410a162fba01dc03b00da1b9a058c60f069e04e40748215005e0d643c4878d0f0e1dec41b81db102a1ce47fa80b10a16165c29982650b0524ce12a853500d640bc89f8b669237094417e80730471088621187a10e161e5c7e883ab0a2200fc90c8c0b186e4764110805e91e70eac50641ab91e606ac0d38d7691e735240d48f6091b716d469140898f163d8a008c089009e004246acf5f1f5e1a0c7d64897912e06ac0d48d46912f225c7af487981d621e2458c5b5216120f6015883c91372c24266483d804e00bc62247418e8220f47fa489187da102493f478b8356069c6bc43358f16134c19a486b809a372a428cb7f18311f4e3428dea8edf13d42da86850edd1e2e27b85e3213e2bca16ec35b05b91dbe2f1909f08451d2601f8bd68e672f8c3a446fd91e62404499893711c21e2c49046cf849e197a07ad05124ea03d443546bb857a116a35ac0e90b6a236a344c0df00f519e616490508cdf39d422d43858d360e12334c1e91415108675684208be713d491c45cf818a2d2a218c4e5086100f635a803c8a77020436744d786ba3daa120c58b048102ee13c80ba89ab4a2c0408f00893f17cc22a449b83e238ba24bc3550d7500c60188ccc8863137c218403d8d8200f223ac66911e111c627e93bc88d709e405d87532116) (ReplayFast.packedGroup 6 0x34f478581a900d60d7416c845b1c360a9c15e8211007e0c1457042d980be3c8c69e8f290a6a009c775825506961c347fd92431e2a10dc78e41d381d6226203bc0df00ed017e62d853d1b6a017c67682d91b4e00b46d98631153e1e8438587971fa213e46d885ff1b06032c479803f18164864030813903a614fc81a873102c514f66d983db1b56316c2aa805f19da0b646d38db1160618c46c1836b80d6108c3d08715034a1e5c7fd8fd109ea00b4288803f11e630546058a870a1a11e436c80c90272183c2be914f17ca14f41e442d987ca00dc283805f19da36c45818db51b6613c462d836b04a6095410d8da51a120af46c186811b2e0844288803f0b6a0f646d5835d00d614d43a287f30e8e0b647eb8fe1101640049768a870abe44e424c857d0b321dac412436b86d60f646d5436b86d62a94330436b80be0daa330cdb50a6a017c6768db1001e207c4058ffb248636b421b8dae86d70a9407c405f87d20f9c6d38db30c6236d427c836b0f2e1e847e8870b00be316a318c3ab18b5017e9ad805e8c4b1ee47f445ff982a360a2d4c4db09c6287a2c4c2cb07c1017e0438db31b0600fc90c8c0b00be018410180ad02723b1a121c5b505623ef20c9c7af0b4a064c5f584ed048644ca2c2c2f11495072e2c2891e82e7162419e820b039617d436f864520aa411c9b7845b24da47fc229817300c516260e5856f8bea23f225dc9fb124e0bac5084497892e15c42b581cb0bea4e9224bc1cb08ff17d44fb41cb88fe072c051809d1f8a125c25d9143210206f417144bb8146027487f4497a68643fa0e5c47f03964d0c23f84970676072c3639081037a12ec17181ef153611245c88272897711fc25d8497039642040de814f0c4e091c312827b082a1f3c248839f08b63032123c45b00b1072e23f84970676162400a82e902a62a6c0e586e104ee15bc36492d5048e16a48578aa90a5a198420983d9092234620e5c47f0976072c6af8589092e0ba40a9801d15ee0cec13d824105ca06f415185ff0aaa26c42ba878f185517fe2728a791ff2419442892130a660e7c66841cb88fe12ec24b82e902a6105424882e5067606f442481ca8b1311fc1748aab21fd125e24b941889770cf496c849715ee46fc04e90f284bb3db4449825c892f450c1b1887a8397116c22540998416452404c81cb039911fe829833d03460fa4879447d867a068c30190f302660fac22a43fd867a49ba133cb2f13cd04d60bf822f04cd037627b86810a56201440188172006157c26987dd0bb9035e1ec840680af04d406e80d700ad05ae0b5895e879f0c7c8794387859630a2170c0eb1ef50b1e2218fb0857722a425a84b111a10a7e1e78bb4853313ec80741bd8bfe0a640de82c10d362a945929299060e0a7c1638aa90c4e0aea163c29f0bfe171c23f42bb8d8e18949c9805904f609cc0608842853f06f455282c1164a0a642e383090576189414f42bb858206f45528299164a3e545548af71f190a7e1dd80e101b21044001896d03f10a6634d869126de0b0414c81bd154a2c9214cc5ff154a0aec554869b058206f494c830727260a6434b8691053e311c8cd83cf0cfd0aee2ff82bb0b8e422482f827a857706f42e382c106120c7c13e85d501020b1c282903d2336116c8038c0d06de1f3c4fc82bb21be1de2163c29f0b8e4a0c2ff8588853f0b040de85c70d2e1a4456785190c4e2aa434d83090bfe47743d185890976038413d41bd837a0a7c2e382c10612038406c81f905c210540a98081183e12420decaa50fbe005c1c381bd04e2122c7654271a23207aa0dec69b0fbe005c1c382c7154a0fb40de83ff07fa09cc0f541bd8b8e1a6c3ef801700620b041c382c7154a0fb41de829f0d2e1a4418f827d0baa141402c8f9504f610a4138932b092e029c554860708fa06f495087770c620244a10477794a229744969319140106f67da81bd05761de43bb8793106a250c5288a5d263224b24a1cfd521d2292a37cc6c721e10a7e2e382c1053e0a8223fd1dd155911b623689d0858f11fc2e382c100621f8c15082c7060e09ec34b86911ee617b48ee83dd0aa518c695085878dba0d92163c47f0d2e0b1c55486310b0e17b2163c03108fe1f8c2e382c105420c1c1ee82c688ff171c16080310fc60a8a163c5ff272500c601885c7067a0cec151829f802e1f7a018c5ff006106f64a18a02806300c43708d6d037a068c90441bd80621b846b682c722ae450c1744031a28600c40e686f9058e04c48a68af71c02305a018c3e704f6028c04e914307ba2a2c136829f037a1be40188cce853f09ec1ee8a8b04da450c097847f014602742e3829f047e3eec27685f50c0628cc20c86a7072612447a64a3394660e3c1db8f4c853f455c8a185c703460ba414f4425944a109451e4a8b84f604bc2e3914d058e41845058a8a957f020413d43638d360d8c30191fe957b049c8384aada11209ea23fcd6d08fd2aa634b86910a5911f68668d5f0baa22b44d489c311e2271496f86c511d22fcc3f289bb137e26b43de848108fa4b0c1bf8a81137918062f786010b1120ee19e883a8b7b08242de47d78cce1f5a4fbc6df22f123f682a8de0837706ec4fb48b3939622cc02d88fc954f13f434a856b0a3213b2552c2cb08b52a860168a9f89f20dc254ec2791385222e97f888a952f2a6c9a881cc952b)) (q (ReplayFast.packedGroup 6 0xee02080291a2a0f9401d83db1a6e34f4696804300be140489a926b1882466c69c82a71a561dbc68e4043988234b469b8d311a2a34f47e487971ff6117469980730a820f1c1f783c909263fb401784fb042616ac021939d259e092490b8d2f1a72143c132838323dd010e6208d2d1a6e34c468a8d3d1f921e5c7fd845d1a6601cc2a083c909261e7440b87a115a619d4891806101de347402181ec81df0af49398f95039d01866998fc90f3a205c3d0872b0f2e3fb408484fb054a34ac37882b91a3a178c266864924e61344434846723de34ba029c6df02a100ee1f28d3707b634c40208c411a5a34e421187971ff6117421c8d32805308cc01480b11a5900a61198c4105ba08cc69d84f906b2345429b821300520eac01d8d9324ee144c8558511007e1d240be81e3093a486468e82310b6a0b5c3a391710e0203bc1a8806080770b741d58029046634ec27c83591a2a084c2f284d30076144c3ef8017215600fc0298d1d01d2078c90c82312731078e1d5802909f2435a029c1bd245e3ee431582d103c500ee11982dd0756134c68a8d3b0bca0c7c55887970076347402990aa80770ac401d44d39a76179418f82a705960af4289803b1a390b7669c82338bca08cc2898aa505961f7c93b935f002e008c02f90ab26d24d5c16e8e6704a63c9216ec359007e0eac9188fd118160b447dc82dd04a61d0c0748e9e85bb0eac01f821106b239a47288749153e03a404590c4846708cc058935e846708cc2698cab05ba3c92269c23304a631e473382dd88461e5c7e8849d00be108c3cc8ff10f2e3f441d584fb005a0d6485582110e9200fc6058ac70196022c06482dc893b15fc1688c0b215508ce27d802d06b208cc1298c791ca208542da8e6708461e5c855851111e6155c3a342339d3e16d47348213195613ec016836906b23c9461390ab16a2144411987472461014e7e885111816014c16881cf1a6502c62f2845b154a0f6415e82c92156144c02f8211016234ec6208d391a62345468e92bb09ee009c1ae807301d21ce2058c211005602c41298e6718f2394472f80e90b6a0d741ad40b1842232ac7928e691d3e3c2427980e9016106ce36b82a70cea055c0d9805b17ee452c58e81670f6e40643f58087219a26f44a6871d135a205430e81d9015a42b44cf81090b220ba47fc91af121a211a0d9c6d7040a06cc17589ad115a09d44cf849d081a26f224ec861270d06ce456849d138a06cc4a686d70cea134c98d89bf09060102269c0a1054e04243b5449d8dae1764178863b02ce2a74456416782ce452a20fc6d9138503e608481a901f11076879845a87f3264c4c2852913290fce0bc8fd105a62374005897087e300d40ba40d788320f3420340bf817e035a1adc02509e21e1a0becc03084504fe15e8af4827b0f6c7f340979db6093c72e4071950626a2022c2b50566003a020cca51e32384c02280411e3601c404b804500823c6c1f48d35173e0dac78b4097808a010478d83ab00e30f9477840459e0a01141ed8f1a808b3c1402283dd1a69010629a8040808b00947828071012e01143cb8a9f1df5011678285111fa248641308efb06b2011409e40979e0a00945cf84d3012e3bc42118a0d0f2e165c7e8817d2432094c130813d864a398a04bc3d91e0901c61d58efa8083025c09e835d09e2144401f8211027e3bc401483ab084646c4286847911e61e5c06382030b323f444b89219027202b489b80411a6a0d4403d807100be0b7607286e680833fec035900100822a0209fc03707ce116c69a82551dc61f7c15e8fd91e3904f604b835d09e2144401f821109c21d143cf84231de20f9c22d8d35004a01ac12a86f71dc649ac15e805f01d23a6204bc35d09e2144401f8211173e025c3fa87450fe61c3c3da90030f3e3f842b0842312e2165c77883e71a6a0094035813f20022cdc37b925125da02bc1fc81ff030204f43e2409789e20b742cb856110221e7c211809685bb2e7c0be80979de20f9c69a80251e2e025c78e85b30b6a116c7868e99087e0af4614417d8a220eac28682dd108104fe278821107522e7c012806b027e189405a858102fa01043ff880b17ce0b742b240418b5e01041ad8fed1ff61b9c24e91f125da038c786845715690b7630486510bae1b4c3fb883282fb01ac01284f10422143c02083a906b60b743fa91710fe645b437a87010e1a1ed47f086d32482456459b92ed12e2080c0be865317dd04fe035862507e20fcc01282110a1e01041ad84f10f66486481d82270b321d443a68fd11fc204fc2db87131fae400c3ff87f32482456459b92ed0aca2f9c308841f040605f43298be50839025e035844900be06a404b870d1ff6490c21e8f0c8f6324d420c41b9837206fc0fc47a3a0a6017a3bcc8b914022d644ec47778dbe4afa3b5d3830399071e4a38a6900b6234a08ec11d038d1cc615888b087c703ac1af806b07c61ec2385c3d91acd1c0e53e84c68dff272434a85c1154d146628c83ba8d9327044e244ad895a11cc38146978056009c62141cb959a1bfc1ab409b839628b203ac09b00f201d4510469186a61a0c3e94661804e18c6169815f01d218c22b3c7e30ace2b5a318c1110e4217fe7e8817915d246221a6c34f069a282229ec1e925c50d2e4a58903160e248a182c51101b90b666568f2300be009c1f283e707b2) (ReplayFast.packedGroup 6 0x34e27980bf0c6a00f412382a70b2a034c16482bd1b1e36042da858301e2362c41484cf06a9034e2ea80b1048e016406980f303f638a409986c883f73b2413c81fb13ae235c048841d133907ee34186811c4903ce222864a81a7175405882771b1e0d4c12a86830b4e16b44eb84130c8a41543fc840b134d00f605f8247054e086410b80590b2a144401e863509e614ac3ff880506a2205c06980f303f6466c34884cc83f7175416781fb088a3b320fdc4f30a56200c801818301ba3a9a079c2c9057a368406e8d9c81a7144427986350a5620243c1815f05f100f605f8247054e00f416582bd05ae0254169822a807b01641238219017e0094079803f042202c41538ec9007a1074044843708860b1c7cf800f1ed206ac07c846f011607ea044c1751bca11d47ad403d80b2091c10c80bf01e63b2401e808906a60954221838681130a9c11582d30886107417980d2807b091c167800f0b2a091c15384f104560b442888ec901121c9439190031fe21ba42958ab90c56091c02c8ec904f2165420e900d14e6474c242803d05e70954903403d8c5639cc7a185a70b5a00f42e589d08113057c33d8089000908ae0af8c0b0e9e1e0417940f3854e0b348cd809505a6302c3a7877101e610fc2228f9883f7057c0d3867d00b9036e07482d30bfd02fe1238059017e036c221804081b70a9c06d80250456385470b8e191c3613cc119805f03f6097c708422b845608cc16c422b854e3b2406d802504563c7c79284f70466017c0fd8f1104bf10dc020422b854e036c1158233888a0102115c4f3004a0a9c02f8041086e08ac7898f0f173a1a041ec88d91e063a5c49982bd1dc108ae02f822b1e420f644558f08845716cc02f80eb06be13cc108802506b607ec1ec8f0683f71a0497440db9956329c65684f70d020104222843700be08ac65140bf8162091c10b80591d9234e4680851104220f6406d8d3d1a6234ec69b84d9017d036e62087df24ee110c1b38d2b20b205d423a40bf9a6610dc69a40b1848e09dc02c8ec90dc20a9c1b48219042e09e4301847f0b36243c1ba83fd0466068c84088ef0d3a199c331830f08160c7c15e850906fe4acc06d8437016240c483a8a9503f612fc1df825f07060f145278a3d13c602fc50a425f8cea09e42ca8a4104be232c8bd80ce84bf1c6c38c87ab0eba0eb412f825709e214dc8c7852a877f0e0c04888c1118a22d405f88bc87074a8c4bb43799836263a1b5cd590cd635521a8c2ab07e503e604380f8869b4d3c4c4416f828a05ba195c0451b0d007600a801c861317d43bb403186c600c216ec1dd0cd103f60f480fc85af0b24165800e850b077c24d426584220a12124c6c3225d08ce93b85cc846315ac1bc421384a60efa100c251065502e618f80b883db16647d541b584a6301a0a4c19b029103f60ee80fc834b0a3c171419d909e46140eb81b50fcd054604890d1026b42f48aa410195a23352077c333040212d42ad84b30d5e308a073c9d308b5007600e807915ad02fe87c8b450fa21f9426386db149502c61a683e707b209e42488457017e02c402f894d1376267c4e288ad11e226b421388af02fe196a05fc279017e4a7c1ab826714e6441404d40db82ea01045398a5a81a70b2c1628ea4817f3fcc44690f6812f136c27193ca80e722e450089ff01b62812036c6df25fe14b2030c0bf0831010e80f8785026900ee2da806c805300a42d583db07ca01844e4927700761d8c06982cb0d36010c274801703a219fc7ca93788077018493b805f005216ac4e483e500760f6c2aa80ef033a0a9404b80731cb6084c034894f01ce03ac0748ee11d22171416281011f2a1f2a073c35900561bbc37986e70e1e1c9c3cb8093021a016c977407381de093c72f8073049e2d4c0f68e6680c300a41f2803b00c2025c01d802900c203bc012902d0b560f6c280855501ce017c89a919b054e08c403982150b6a05420cec5791dc9054627d8359201e1e5c3ce88170bc619d42b985310e8e14441e840e780c200ec07780e700e503be63c824f1935039e030902d02120a94014803b07b63f243d0872b0de21e7440b87150f2e3f4401680e71cb6399472f8685057201ac5b684cd000a12e495781a509a21b6c11080c90e824622073c03f00c240b408482a500763f243d0872b0de21c543cb802d06b2093c03487431dca039c0d282211dcd01ce6fa824f1c11018601483e500760f6c280926b00be00ac03081a9033a02340d08ef31cca329c7838f230a823f243cb807304fa0ddc1108e1480e713ec1ac805f1d36088c70a406180521404935805f07ca0f6c01d855500c2054403980ef02fa08c41588f271c362ec47918cad03da3c2a118cb7119123a5474d8e9d1bfe07b61d5836a82fb4fe477c40ef80520f94280926b07b6018401d815101dd01ce280867524d601cc077c4530ba203bc18490c880e7017c015807282a319d402f802b054e0af4039c07302a23bd477c8bd91d25018601d80290a0249ac02f802b07ca0f6c03082a7057a01cc0a88c9d1dde39747058e9306ba01ac109803f22ed054602f802b156e396400680e701d22e0c6448dff1d3a0694110407380be00ac38887150e4e1e8408980e9012a4bdc7494061805214042d592cd15c614042d592cd07b607441f2926b01de114a021c5011392162434d916912e5))) (q (q (ReplayFast.packedGroup 6 0x29c42c98a368ac309e451f455f938a1b144dd43439396027c4db41f5868607d439b45518102414c02e82e48a8b0d746cc45418c0603ec35245318c021bfc09e45138aa244aa287c1cf0899138e4b088df09c30bac4b444d3a83e237a268c5f110e1133e0dc804b203512de3329174896724c447880ef11bd126e2bd849a893b02bc1b2449b8db2168224ac03918f1109e0dc86a48847183c1778638883b081c5f48bdd21590ff65e8905e87e71aa435785a087bf168c876833e830f061c630888f240e3caa1e8d19925621b1483e4331866219da1d2c5f520aa11fc823806c80fb01f40418406820f050c08341db874a076c6a543c9983a0d121e2c9b9013e275a1d2c1db17650bde17b83a519290bde1d383ab1d75073e0e788491f2a4952114c2a905a608a47e782f6877f0f74203419d896a067201ec5ab00790e6630b85d2870f15ec36e91808707424c771436b96ca44021add0b7149a487452f4355810209e41ab921d15990d2e13a89a286570c6c9cd8544864b020413c892d12fe042c5004305803203b402442f987e2456a106c2a5096d061e05d83e904190176040827900ba061c56686bf0d6e4d0c2cd42c784f227920c3c05d058e0be48408081030e09d41334187830e21ea17cc2c7210202040b9928b0aaa4e7a163c60300bb017413c8081185609d4351857d0f9e05cc9458f6d09ce1f943de840d14a6213452542318102414a02ec0810c4e0174301905280bb420431186c70d6e08c2002c507006e086c0028cf9088a35ba002cd6f18a20014693805d059635f42da80e91a720a9c013815f086e35d46b4811110f21ca424a882d1aca20c41ef8d7a80bb00140848443059d001615e82c51afa35bc6288d0f007e084469c815f004e351c1538d75112e1a1400287230e521ba4416843700ba13346b4863308de02a41b2429f866e1452145c61b1586120c826424789164102121c32b175d08ae49e893f0ab623da0fdc50112d506b64a390bb11f502c6007815f19d1022604480b109d60daa0c1c947069623ea0bbc48b02ed05e61608af88203049c2de40f39c4e3d047b38f651e8e3d447af8211111103c6116911881bb081c46540d387f60fb205fcb2b008102c66828d1319d62d7c67f4089988a315461f8c390c6a090a01ecec900b209dc12380b1017e00f404480d305920b2c15e82a70b2a2a1406e843714b5037606e8d1319d617ac68540dd8a22037431a80f10b66236a06ec0951ad60b4c37d8c0a81a7022410c82171d92165406980f3020230ec2888c4d08863154627863501b904060448ec901a61074080844302f104062ca8ec9042e0224209821901a603cc20e81010c561b8c4e9888d0c8e191430c843708160a7c1cc81830752357468383051ac5060e9dd89851a89040620e810102f3474c99484751a850406278841d086e04046128d4b06a63fdc6a041018f5e1b245858635001e35ac6bc878b0e161a1c4cb40f3883a33ec6298d4902be11d46b88b5b08862b7436440d39d920b3407984451ae20b346b98d430c6a1a0c53040899d92314468780891a8e10743d78d75161614e2044c2a705920af467c86611a4d00f605f80b1048e0a9c13b80591d9200f4044802501a6392c08082c9057a37bc3188ed482033b247b2841d07b21ebc7d685a30a71034e10b80d324ee1f7c7648279088610742fe817514e614543d78f5881a73b240448025054e16540698101057a060c27b81791b3e16d41ec8de91bb21a0429a8fcc82f30af41538595035a1c84392872902f2400c41681fb0b6a2abc41882d31c8d07ee27b83d91da23afc3408604835b057c01281110cf603a476841839c9a0254318800e82033b2408081fb1ecd0406153859509ee04041a98183171a0c947a385351ebe1a042af88130cf5060e1a980f91ebd040612a810105e625340d68de882033b2420e40d39d92022410c926b02023b240698f6704aa06b420e894c82033d7c46a8255138d034e8cd82790d02104c22289cd27a622ca044c219042e3394639808919ce034c935919b1976325466f868304aa06b416989b325222532069c2a718ca034c15e8c950b6a0b4c074828b19b21dcc21b87290202337a069cc651976073417940898fbe49dc65d8c6506ce0bca01ec059048e02c405f803d01a649dc10b87df054e3b24221841d087a0f648418089129a09547a240d3854e08640698511030633a4278822b19ba0f6421b8ce319a6335c648862e845733a476482bd233632fc0fdc1fb001d060e10b8219054e034c28885950c6a13cc29587ff06a213cc2958805102e0a9c2668183192e338415e86851979060e279852b1006400c06e818319260af465c40d38b2a31d463b84f10c6a0f646388c6f0d0214d444d855e807b02fc0588247054e016401e80d304560b2c16b83d91c9238ec4558e3f086e3912115c2191d9208ac16382f91b12003a17cc2cd088a3912163c10902be0b3c20e844302ea11d4711422b9d92466c162800f1c9e38ac0fdc41d05e5034e01e8025017e02c412380591d9209e42ea863509e6034c084815f0bd61c240fd82bd0b5a08ac209864b0c8a41542058437108a38e2115c22b083a1b22115ce21086e10740ba88a283f70a9c2f5815f09e618d40fd822b0d0206a44fa8e04845738f421b8e4083f7057c01286b5099a380c41687290cf5) (ReplayFast.packedGroup 6 0x131c04d87e50fd6407c3de881d1c86086e41c8a2b1072164c5244189890649ca099c0df079e02040d581730266081413a8279031227a49cf8a5e831302040d581730416037c0e98133040a09d413c8b0f0312295c0c691e2831308143c7857b0afa10344ef41338266062404081ab02e6037c0e5820b03b60cdc8d341db810209e413a85ad125904ce04080df0396082c0e982750266091474488ff045e247a0e9c33720cd04ce06f8081035605cc13c81d3129212bc4a081332761074e04081ab02e6072c47f8931160e220c48f41cb810223c20dacd1726cd06ae0d580df04ea1054014827913860204478800700ba0dfc1028f6d0fca1ef42068a648357001c05d827503560cdc43941ab81be082c0998732833f32ac64e8495188101fe445807e832709e4087c9c3273e267a03fc5f713ed017618580291375001e02e8445000e017420a843707ce0f641f2840d010201fc1fb84910c3a141c01b82790436270c23f8a970c260b944a6822d04fa0a3c1a680f3860226d203fc07f000e017420a840d010243dc13a8483097d01fe003805d082a10340408279138623c413a8205097e120c2af400780ba10542218507006e0f9420680810436001c116827500fe19bc352908114f227dc94582bd061e14b42488fdb0da2020413c84c70fca407c049913913ca279c13386c513b9024e040827906ae292452586c5147101fe13a8007045a0174049840d04f201fc24180f304f24b1c040810f214e131c3f2901f22722792087c093082a156c521855b13d244e43b48793109a295203fc2750126103413c809b00fe03ce524855b1499026e07989e880ff09d400380e1045a0f9c040827922721da43f687930e0643f4945900706fe0b74087400787ce00a402e8443086e141c01b809307b20f940408279000e01fc53c90470c262b34042c55b218d001e0038085004e00ac62a8c4f189600146248bc318750216003800f010a094c0128c56810b00146758cf719e22f0c679407f87ce017420a84430a0e00dc04983d907ca1034040827904ea184c0428457092227dc963807f0326026c524855b26f5026e1c0809a832709e49bd80f38ab6279203fc27900fe28fa04dd0fd0f7e1ef43ea87e521f2131c1028918810b0f941f383d90a0e00dc30982750052086c02e8093081a020413c80850906099c1ab81ab1599021604283e507ce0f64283803704ea00a410d805d082a110c049840d010209e4063849113c241544fb822b258e081426387e5203e1ef40798593227243f40da837f01360012079ca6d0ab629ba04dc4f10aa618ac153928d1d02079c54d84ed06d62d942d7936503b6178404d8d94810b038406c83e70052141c01b821b054e017420a8443086e024c1ec83e5081a020413c819f010a12441cd862b20aa27dc7408553031e08ac27681db13aa16bc27b81930bc23654079809ba016434c76040858102141c01b821b033e4a2c1f283e707b2184c13a80e101b200a402e8093081a105413c8483010a099c1ab9331159a072c0fc80b50dba14a45bd809b0aca06b202ec04104ea017404983e5081a020413c80e70462099c1ab8acd09c606ae05a855b0dba431c04dc49703460ce49458b55063e026c26380430fc90176073845b082a1034959805d01b249a40cfc03725f5060e4dd807f8ab6290a02ec415081a4acc1eb827503060204049928b00ba26ec4ee8f6d0ab61f9480f8a390b26290c5318a2480bb02049458415081a4acc1eb8275030609e402e857b00fe267c20f886109ce273a03fc415081a4acc06c926901c20f9c6ad827507ae024c1ec83e50102095401b85070c260a44010807f24b60a4416582bd0cf20c3c9e582e5089e12ac2a586b70991017620a840d25660f5c13a818301260f944de855b149a017430185df0d49060e04983e7081a105413c82c7138615846ad82531492020413c91390ed21fb43c990fd109a24ec5f68a7481270f9c1f2840d082a020406380930356060c0e9928b06aa4acc7c78fa719b635c46078025033e48742b0435581024a2c206835483a7060c0d58093081a10540408491086e0fdc0e944e3810243da0e9c08104f20d5c566928b2439060e0d5809307ce0f641f2840d082a020413c817303062acc248843717fa0fdc13a8267159a43dc04d8355160e081449841838356024c1f2840d082a02040c1813320a61f3c9598c0e83070f9404985b707ce09d405f808102e606ac13c8de517fa060a0d5c4150126172c3258449010210341f283e703562d8c82784970dbe2de48e79337108a11a40e984e28b97172c1f2844313ed172e22281ab87ce103404081ab039a2ff4819831f04ea0d6c285820511e216b647f8931160e247a285d39f243a277a1adc08104f2429c52f8b0f14ad06ae20681ab01024a2c13c8275159625fa0d5c0812516024c1f383d907ca103413c850b03560c7c1a285a30a720d6c6f586af02be1e3c49641d39ac2142c2d681a91801024e1f383d907ca031c6558f091a760094020844500d63c8402f81a901261c347fd87c7086e074c78945b781be2a9422481cc8b5b3eb41d48f92883f107c4e245a7973200a2186c029061a41922d0c3ed0a2642d220ec05b0839166e09384968b2f16d41a888068b1309e452f45858b5a1b922bcc58513f515964f78be90f1e1f942ad901f13e2)) (q (ReplayFast.packedGroup 6 0xc9498d8a511eea10ac240840d07ed02ee13c820b15de063406c841b03f2470c0a98a5080a709e403f8a5d17da1f9480f8053013e09e452e86db0176103413c8a4920da28ac2c9827513c902ee0218279053a25fc19281f680ff024c0298205013e010c0408f6d0fd21f9c397901700fe0e8c07080bb092e0bc4a10840d065a042c10f92b302c2296409d90c307ae294a05dc07f01c208147b687e50f0a1fa439786dd0126027c3628b2123562d040b2810903b2075452989810c4e082c86e8f3f01be073452c8a2d063e061440082ff060501fe04982d1008602040638415081a29043e7888110fe28e403f82051eda1f943de901f04d202ec87e40e1881a0e8c1028f6d0fce405c0498053013e010c003808101c2125c17892b328420cb410f8a5921863032070c2051eda1f943de86c5149615ec94983a921fa09d44f3409380a6081404f805d000e020413c80e11f7e03d436e8f6d0fd21dec20a840d012615ec90e92930ab205a45f98bb9204e29044c08133061641b4050935f04ea19620b4ca190d8a283a099c081018e0eac3a48c8481eb29745f98a1681c3014c04f805d06120384021808104f2125c17584e116de2854196922a81c3027c2fa86df0c8a017404080df01c200a43b28c2080a7027c02e800704f2270c36e80f5135a0bac5f98139138a2ee48ea894d0212082c2fa80df0612010453c917f00a503d604f8cc305a209e44e182050086020406390cd138a1b144dd841104ea08144de8bed0fca1ef480f86c510da21bc4cf8a6504d202ee09087a6813f02ec04f80f5081a09e496381330086020413c8415014205a45b78a3f214e292413a89e510c23e54528416980ba001c040855b02d2249c2bd8a831bae20820b4c20504ea142a099c05d0086001c0408279140a24c420a840d01420bac9638a43149a09d450d8be913d24acc3f2901f227208b49ac40f58086020407a409f8086020404f80f5935223c44e38415036626ea04fc41500861694040928b04f24b1c09980f5125a297c1ea8325081a2fa404f873b03ee29243f48a2b02f6295c3ea8169035503d609980430b4a0d2405d808101de12cc50282eb05e2042c50d8a6101ea0d4a099c27912fe260c2ad81d2821f00d44b340bb821e10544dd810f017604cc087c0df021d04ce02189a8821f00a402e800715760fb205dc1cb0366271a05ac23d0a2d02666648cc51f86317a02ec0df082a010c00380810a02456c89a83db002e02644b1869b0d26439422983df016a0174823805280bb037c05d84150086001c04082310922119c02e40b59f2a16fc24840998086140489a80bb082a001c04080b51f2a026422a84530922073c4234099816a3e54021915b0026140489a80bb082a001c040827901324a2c099856f021e1244287413393922edc8b489730a1e211a05ac04322b6004c280913501c209d406c8415000e020413c80b513924dc404c846b25160c8c0878bb7259e45a44b9840d073a07d41c186fc821f037c13a80bb082a1554021856f0aa200a40c940b58086140489a800715ca010c8ad80130a0244d406f8415000e090c4fc840d039a02d41cd8186816b037c00381cd08aa114c233818681374194014407f84ea2772021c0430176001c03f827510e501fe04d8339008602ec0d1404382660204945827904ea01fc2aa810f00fe037c014821b0aaa09d420a813301024a2c04d8279008602d456692bd233102d67b6939f0fd6099c4ee881d257a2e6c2ce404380fe037c014821b0aaa09d420a813301024a2c04d8279016a010c9cf8feb13b902d606f8029043609d404d8133010209e416e8043858e25fc5668a5d125a4af45f68a2b0fca010c05a830f881a292216ec07f0aaa04cc040928b0b3a2084122c7ed1ed901fe04d807f048a10540998081251609e416e89c321ee157a16ec24504ea037c20a813300521034040800704f22b345aa826706ae4cc436e8c3d26b22e043f2424584ea037c20a809b0266001c95e9339081a4acc122935925620dbc4ee8977187a289451c87e5016a010a122c081251609e44e189bb137a15ec27389c4845714a44e2421b80fe026a0d5c279147e294409d83f4813f027c8c287e7202e12d481282531095026e04d81330356074e040928b081a074c0ed80ef243a29320edd21d1379074e90e8978835709e404d813313861624546897f06660d6c2068a4904ea27945bb83bd0b45026e099827503a609e44e192c70b1206ac5f4897f01361f943f58333081a407c40e8a4904362ddc89c83bd04a6432c2d18a5683a709e496382750aaa04cc040800703a6076c2ad84b301362fa420687e5149a407c3de913921fa08b41bf80df26b1076e4e38133129a074c13c92c704ea02049458007230a1f943de899f0afa103427389bd14ca2714430837f181a120c4df41d383a610544dd41d38ab6105452141ab810209e449641338416037c04081ab02e604cc2aa8279081a074c13a81db258e08ac1228205098e1f943f5901f103a279410d8a5e848b04cc206855503b60814285422b84f2270c0e582050695076e10580df010206ac0b981d303b6072a099c081035605cc099822b010209e40e589310ab624b2115c22b01be43ca115c3370266037c04081ab02e6001c13c840d07da0ef413a92c70456081426389bd2316267a115d2c7040a) (q (ReplayFast.packedGroup 6 0x1e5c61a8fed0af6182a0b9cc9b005e01ec621802d06d2016465b850112a219d41db8172830f0da402c850112a219d40178c6d0a22326c03d8c43005a42841d18f2b02e705cc0c18cbf053218d4382418393920e1455341738a02326c153915b226a004c1a98401056e1bfc65f410d8ab605aa03dc187021a31ec0178c9b000e01ec1a983dd07ce32e46598caf16261e5c7fd845d196a05cc65f8439196d043664d800700f60d4c0c1802f07ce47ec1f48caf0336043465c8cbd09ea0df4645922f197e05ce31a81728307001c03d83530306061e1f48cbc8307326c9f58cbf07ce32bc3158cb902e71a04383416fa00232ca0b5c03d147d011e169804712e105a61ac901d154105962d589c282c732dc1b4928702ae13c423c803f1c45058617b8eb51d5e0ea4646415b98a2095467241538ce2459a0a7c1f317d90446480822f1241043624b859b20e100c68c9833b00621a92052c5ab0fc101be1488dca805f3b9c7ac81111e6a04340378353005e02946a38f5f06e61e84395814f0cf632ea0a7c10d02223cd40378353014a225c6a382b71ece053c4958160829f01bc1a9815f197502967af810d02223cd40378353005e0dcc3cb8ffb07ba3d1c04384f9000e02947b3814f1ce211740b0410d9eb23d942d5806f06a6044479a802f000e0f6c1f48f471a8e225c0a9841907de32ec0af815b0e56345c08682b701d63d9c0b0c4391ea1056e03587a10f76132c582415380de0d4c0888f35005e0e8c1db879519763d043d0815f11c904460a9815b197601bc1a98443086e3d9c0888f5082b701bc1a98cbb02be009c003817506ea0f947b283e71a8e0f640e68f5f112e3d1c470885d10be227429a805101963d4421e8f670d4a1a0447540cb80d603ac8b2924280df01bc2228f5880df0584037800700f60fb2037ccbb02c23d94713803f000e01ec6a3802517920ef40b480c901960f6479a805906b213e47ac8165154211e43cb815b1fda058c7a081c30c16160408a873504a601ba0b1c3b702c505961ec800702c905a60b483d91e6905a665d81611eca389c01f800706d246c40b2c05907463cac0b1c3fb083105861f28f350a0232ec003807b1a8e00941ed8e27233649dc7a3803f1d523d9c035816102c63d7c21d8b291ea1058e2ea8f5d122a160a0b0c4fb09ee3cd40a9c3e51ec90446773802701d616cc15b815f02221ca441688311ebd053e8fd80330336418c754837d1dcd02960038d4700f60d4c017803317923f243cb87a10f3a3fec395881707d20f747b28f470a6a053c00683c725da3d7c34081c9261e1264266857b0b623ff2006c00d00ce4044052414f856e3b9a0a3d369215104de3ba92f482673a844e340ff8582243207ac4fb074e2d841da40e1800e230206fcb7b0bf5036600380c7007a09ea063c261001102ee6e582c3029d020610c82c3279501763278dca801300f4004836f13ba01743e78081210e09f44dd80bb03e2031c88c822d147e25dc89d8301219628948708a3c818f230451f913b0ff628e205dc05d00121f3c0a387a880bb00247ca803d04ea01746af80bb092e0a7c0638a3f0306487451c40c79abe0dbc88d837f098e29043f4892517f628ea05dc00904ea00f40638515067202ea063c9bb06de357c26389770fce1fac4608925144a405c38e81ae80bb002401e81470b5243c484381a50d6e1b1c3d488ed00ba03b412584dd042e418c15e869f017725dc51f80bb1485017600490f10d8e046401e82751f2a006406b839f0a3643c2004c0c713ba01740048a4301b225dc05dc0ef13750026998898b1076002202ec277147d00269988081118202ec06389dd1482283c307923701be09dc51f80e1147203d400485c305aa1cf402e40f5a662474c4c540e1947e4cc404087fb118100264bb80bb0c1e21fc440895f02d61fa43f387eb0ef6405c38e80cf03ae076405480ab00120b7c375828301d228940d890e12581037e89d89ba818f03640638a3f0b564cc404088c1015a262c4bb80df0dc226ec89d836f098a12c44878a3c81bf25dc5219331010223040ce89ba81b34cc408093310412049c0b7898b014602748e040c784c24cc42ca8abe817707fc4bb40a190ee492c1d58f6e813f0af4486409b842e4a2203fc8bb12ca270a031c59b0b7a125a02ec4851475015e22a818908a5014e9cb89f880871244020400780ae09e40408053125a1034493857b082a2494478809f00ba010c003807f02e6458405083ed061a018a02bc2790102014c496840d124e15ec20a892511e2027c02e8043000e015c1f6809b00ff4a2c273807f125d026e0218057013e02040b9906d0135014e13c804300a62804102809f00ba105420689f913f615ec273847f1405024e501807f84924b22029c05d018e027c02985f501b202040b9820b00fe024c102800725ba199405d8f6d0fd21cbc2298109084e04dc0b140c780a6027c36f805d008617d4848407f840a09e403f8a57018e0a744bf821f0962405c3f384c0818f017404f805301b2082c03f8093000e02ec02e85f525ba03640408173040a001c13c845314ee112c0848427147e120c09b8a5102c6475439686ab0fa22eac18740bb8bea29e436f84c901fe054c213849e80ff01740298309013d014e049809f0086020413c807f1856297436d8bed0fd21f540298a570176) (ReplayFast.packedGroup 6 0x4e74247850105be15cc0f485470ad901fe2d58011091e0a0201dc5ab091d007e029846724e2114a00ac16d037e0822008c0110b56061c2d5820b00a60edc8ad8017002a49c48ff85ab003e49f456482a301da1884174939d1ff22a6c1ca401fa2b6005c938845b0a02007c01d854320be163c31f9248807700ec8ad801724e247fc2808273172e07a4091829b065500ee35b86b91ff209cc1d481e90d3241a200fc50100a616ac2a4848f04de0c4c00f830715121a5416340139a5a34bc69c8c411a0213d40e14011874e004402983db07d213f42d5848b0912111c21c8bb707c219d42b593cb0026414c106401380a6122c24484470b562edc1b184fd0ad64f2c1f0915b004600541f489c908b6004c07687fd02f60b5482987a3054a00ec1568960807737fc74e8e9304423222009c3170645004602984890b56004417c8501259a4e7402983db22b6005c93882c703a2412a008d2710a0247fc029915b002a008c1ed80110486005c009856b27964e9401d807f20a6122c029407f8ad6017c245869900fe00a45e390990a2e4ae410481f880ff15540b2894d04f2042c0ff921d11e900ee34c915b002a47fc2d585550202244c03187d704160b540768273005215d43c78164802319d402983b705f216ac2b593cb274a0b1c34c801100c61f5c4d480ed005100461d18a030112135c2d5807f002200ec02f800f1b1a373c6328dd52206367a01dc0991e4e3a7401d8ef4813302647198f831d6a0b4c0d4895c8133026404a8c9501ea3aea04ccb5f01d206541b640119406071429180110c6a0254074809906e211643cb8e4901b6338a04cc0991ef238dc0358264802300447798ef914623a4a008c011195a00ec644401196261e8439584b903fa085407484591636396470a8011182907f66ff8221040a4762044c315076a02246208d3d1a3a34b42da81fc876b35546938d3916be35f218ac1c519f10be61dc80528307410409391e080a7116c938845508b60ed4029856b0d1e1a5428c85ec80a70ed434d8363062a16ac22d8053064607c484581831819014e1da836305f249dc34d8353079e014a1dac5ab176e16ac10584fd0b56254496783d506ea09345b183b5190610241bf8e610c9a1b4402085ab0aaa2dbc0d7905709750f56827831509fa16ac4a88ae315b62554017862b076a0f3c22d82f9008e11a476d850d0a2238221e7c45b250d0ed618a85ab108e2eda18ac5ab0a02456c00b83b50b8e3ee4105905f062a15242b58ff90c3a16e21dad27108b611521d4c5ab273a402214dc33f06920a6c33385710ad64d0c34c891d09d90e9e2d58186873716ac062820a839327b44d081c915f6255a1cbc86725bd0e4e9848496870b4cf469a43819e2e19747d04281a232082a0ebc83f03ae131209ec5ab0bce1a3c553813c833308240cc81f8835f07540d282eb035d02962c880c5014904e65f687e9106e1dec36d82ef02720b6c140891723a907160e2805e86fb1fc4263436f8af609aa018c3930d4d001e0038030814b001c052400d800e003203fc00700fd0dae003853086b7001c2a04355800e3e5a06ec00701b901ce003807280c3001c03040d7800e035a1a6c0070ef10d2e0038566827b001c09e4325800e1ec20e3c007038d0aee00382ba861f001c299430d800e1f82181c007140d0c060038a6a85ff001c53942f7800e233a16fc00708510b76003927885ab001c6af42d1800e354a163c0070fb50b060038f328533001c81c40fb800e03ea141c007227509ee00384fe84f3001c45640b3800e02ca13ac00725e509a600391fa84cf001c4634249800e4c4a118c007254908be00392a0843f001c94f421b800e2f52107c0071691082e003827a8413001c10741f7800e22820fac00710b107ce003885683ab001c45c41d3800e22fa0e7c0071185072e00388a48393001c45b41b3800e23220d8c00711ad06be00388bc8357001c45341a5800e227a0c9c007118905ce00388ca82df001c46640f98b4a011a03dc3971b95011e0238caf00f60f9465e407b808e32bc07c8047195e326c1ec8cb31972155403d8c43005e0d4c0e6908308b60a9c4558cb502de32fc3528635086e274c340899c82df01ec6218047195e0f646598cb906a6116c15388ab087a32d207cc445196d011e03d8c43008e05bc1a980f9197105be0238c9b00f6310c0179277197e18d40b78cbd15e61e743cd8817200632e498185da82df326c93b8cbf0a02466c6458193196a05bc0b98796832706ac0174047993601ec621802f008e31ec1298cbd0a020f6c6598193196a06941a9919b24ee322c65f81ab98da18d43b641a580f6310c0178b1301d61e5c92c8cb8832701ec621804718f6094c65e83db1966326c01784f502de1e5c7fd8b47092605cc1a9819321060df464582c5039d064e1a985ab06d201ec0178cbf0c6a2d7c3838c8b0cea49cc0e68cb9267e015c1fc41738a0200bc220919b197e322c1a88c6c82df01ec621802d005e13d48074047993601ec621836918da01640b98cbd196e011c0c4847102dd06261db8187800e10620b7c07b18860fbc1fd816e808f00bc288807b188600b427a836919623cac1b882fd0f2e18d47e88cbf008e105c64582d1152505ce0178c6d0a220da4116807b188600b427a855504b21d7440d818702e632c4795837105fa))))) (q (q (q (ReplayFast.packedGroup 6 0x4552049c40b13f5018e4fc81d5074a280c1608a010a521b141a680631212125c02d819080c7024c4ff89f903aa0e945018a010a5201944af87eb103a167427b85d505821b141b783f30fce405c3f287d9003619d4352831f032a021c031896101222c9c40641959336214c4b0409393f207541d28a03140214a403285d50582139c358834d032a006c0499081163a161c48481d908f627f439e837f0649024e043801b0612280c0498961255643745778909177a27f2049c01b0612280c16080871402024c0f089fb08120f2c4fc86a70a520d320f0c1d50af6139c4fc9213026b0ef41c340939402066c0bc89f9033607544d4809315f62812049c37f12c20b0400d81d51352024409a89fb071227f40e88092826b04d454041d18c1a1cf40ec858682f325841bf8a0103aa0b0400d81e1074a280c1d884e70a52016c03286b1121217544d480910b0e07640bc873d096227f484081d082f30b042ea801b02f20c7c35241e183c225820edc96103aa076c50241e1940a28040ea81db95f626a20e8c47b13fd07260ca87b703a9065636d86d714060e94502419184ee05f64b08909140205f400d86dd17da46143e48a03140a0c244ff417d8fd61c740ea80cd02f702444d4417989821fac0ea871d01223f4c95a4165830e0f643534159812205ea094c487030d04762ca841e82234bf41bc40fb803619ba07ac127084103b600d86a4800f006c0034053854e014a039c2c100e5037e01583e281b711b429640d785622362060c293279502f602d8bce814b4c9c59f409984aa0cd2044c12713b501fe0f4843480770b04362401f8252035a00dc07f0b5614042b9801f017a006c58b8538803f16ac04c818707ca00ec05280a1003d00ee28085ab0132061c03f803b273a100c16f401f8036007c24280bd00fe16ac2aa8a3f0112072204cc0c1003f03d406d80bd00fe16ac247801f07ca11541658501259a085c00d80ed030e030c06f911923a64a1c04c40f581b602f403f85ab091e007c1f28455059614049668217003603b40c380c301be059425140db80fe16ac24780ed030e44641f483e5003614042b98b17003e274c8e980bd059a49b4161875301ea036c32f80fb049e31fa07dc07f0b56123c2808573003e0b0c9368753059a006c58b89d3017a15544a691b507020f12076c01f13a6474c2d580ed059a49b407d40ed8036007c10b83e507760e4420483e91f2a274c03f85ab0a024b348b491d3091e02f422a842f089a0b2c06f8ad708e606540fd40bd80fe007c2d580bd066e062c2808a1c817b16ac05e820a8183120400d40bd80fe00ec03f85ab017a1b1c35c81fa817b006c7ca801f04e607a40f080c1017a2e8c08e906107d6028c5d180bd018207bc8c381791d6101fe2d5807f0d82006c2b88fdf071e056203fc01f0ad6006c2b886cb0b56082c03f80ed0d3207442b5801b0ae20444216819109d9044608880ed02fa06462d58159003505f600f856b003615c436585ab041601fc276919b1665044607685ab0d32007c2b5801b0ae21b2c105807f059e04440acc58d030d04462b8856b0c7e0f9422940ed803e15ac00d85710d9616ac105807f0c3e1a8482f82bd223d01fe34a868f123a1af2036ccf909d633aa00fc01b00fe0f6c00881eb0d4e16ac2c886ff07ca007a00dc01b00da01fa06dc04701b626144a2805b0575036e44a873e813316ac24785550946036c7378383022102262be928b0f1d01b62d5820b00da006c2d583db030e00ec2e7406d9446006c2d586e5273a4b3c01d80890c520a4403640898b5607ea036c5ab273a16ac2808217211e0b7a00dc0990812022400d8693013203b40ac8491080a01b20acc099142603b604c85ab01da1644105413d827a003c02f82ab1b3636048ec8c58827b04f404a82a902fa386c8ec8cac827b0ac415b817d191247646ff40ed81da006c34986990ae215ac2d5830d15fe27aa076c01b0d261a6404c85710ad616ac19c820b0b220294024854d13d5022600d86930d3202642d580530672082c062859108120c34182895a803702642048099073616ac09e819100a60dac1f4915310f615ac186821707ca0224272839f0032006c57b820b15ae03b45ab815922be010c99882ff0cbd022604c85ab027a0644029836b07ca022468c413d8ae215ac09e93a48323026404485ab0322124410580a50b22012437f857107ca34a44e681db25ce456a0edc7fd139a44d483a41918812026604c801110aa0b7204cc56b0ae2004404c81910b56076c07d82dc83b7180c00841918bee4e920bdc18109624ad204cc011011216ac18f8339067a135404c89c314ae06cc515897f0962471204cc31f00220cf404c808902f6073c4bc8a47096243520bdc55524390266181855503b502260448099032205ec0e8c5ab10aa4cb407d417b811202640bd83750b564b3c9ce84fd25e225448b48bb508720eec730820a832b1b442d580411852289c9ea819513321a2c47341958aaa25642cf88210fda0a620bdc17b03231024008417b8c0619942d58de110aa03ea04cc5ab07b602642b58571219229ec0f4820b141610c42764165a50e31fc1f486cf185103d62d584a31eba0bda06dc343129902662d5848f0a020f248ce8572811302242d5820b07b612dc8648a7b0b9e079c0f48191009221ac00840898b56) (ReplayFast.packedGroup 6 0x5ac08682ad84b21d7c3f692df01c10a8e521829d82d603bc4bb427f843e0d5c0fe8a2f218d028e3e180a304fd0a36204835684ff027449b42719ef6331c7c38dd10bd63e2a12dc48b032108ee167801083db0f2c0c341dd8ac631820cec6d50ab6415a0cbc591018a0efa0bbc31f064203a60d1801080ab1df4307834f21661f9c41587e9106e1dec39787e50dba0bbc16d8c0520f6108c7fa85b501d2015429192190ea21d3c39488170ee2044c2f1828d03da1a320b8c5d50d4905463ad823b04b504d68ce90e114fe09c206ed219007e18b203fc13514c205cc03f8981033a271203fc18d033e1b740b980dd14960f2c88990ef08661afc360841b085601fc2038a5306fe452c3f487d508c6118450c813b21e224ba06ec18d026a298406e801b02e6067c0a884a70856294c3e08a41242627140438a2e82a3067c2bd813514c20a740b9413582e6067c0a88981222a449c09a8a4a82a305cc0cf815102e2067c36e817322be24bc4e28091163a2904204849d149505c60cd84b702e6006c00882a303ba079c0cb8a2d21b6271419f80910d4a450c6d182ad21e211ec50c8a5304fe05dc68f9253181210e40b842ad802224bc59882e7143105de0f381dd02e6067c1e58a4b0f8205dc52042a3833e05cc0a8d0c921ce0ef4525815113890a860cf86dd125e125c98d429d877a43443de8819150627120fdc223108e07ea14dd3450a5d0a660e28de285270af410c829100ba0f4c9e5428b84460a440fe428187ba078400d912503c2076c13bc53d04e5076e003906483971a2421c8eb0803301e400c801d0d82063a065c4f7019506560e5809111d6156c0ca41cb8396156c0ed410d821a290a132c1fd16aa435410f426384c207820b2c09104ad00f601e8164825300f40944189807a062212fc03d06b5093e01e8354847300f41e841ad807a06b2119c03d1385018601e8060803f00f400f4223807a30aa110c03d07f101d601e8074842700f419241c7807a071a107c03d061d083601e88f8841700f44c94205807a0b7a101c03d0539080601e919883fb00f456641fb807a2dba0fbc03d258d07ae01e8a9883d300f410741e1807a082a0c3c03d030d076e01e81f683ab00f452441b3807a06ca0e4c03d12fd068601e8a16833f00f452e4195807a239a0c8c03d125905fe01e8a5082fb00f452f4179a09240fa0b4c603059d04fe7e282e2822b05bc4e38091130504160748e9681a3111c0e640ab8156034207cc08922d5035e7b08f491a92024c7a940cb83521a0406b40ad8b360e4a04cc34901f101c62bc892680d74f6418382bf0b360d02034d21b04e50166023802f1dca3d8c1a985eb1e9d00b62788ef4801b003464e802d07ca32aa016c00d193a00b41f38c40805b021c0068c9d195201c4635400d801a006c655400d86d231ac654851100b2084464e84f906b200b4344803326b60f74650853506e61e5c3d08df90e8e1cac2d78069195a16d42d98c89194604140068047057a1f2c7ca82a0801b0dcc3d0872b0f2e3fec29a805f0572003497683c709260fbc939933f030d01a6344805f00664b6c4889063008e0a9c64480e91236044c63c819b0a0500b664e8ca918d63104016822d0a22084427c8aa315e61e5c3cc8fed1fa23fec7f88069193e0c2c376860b0be647b47b8860d0af6166489c81150ece01ac29a92ed0d66195c0b44069993a310457980590f2e3fec620804103120fbc1fd9001194100b604c8c9d188231e41298537005a32a403484f90aaa2bcca198fe5033e2c643cb879b0b32069c0d081a91bf2400c11b8aeb015a19547164099805a32b493b805e805b31ac6208c7900d214dc1298c9d005a13e41ac8555019608dc11c826305f604fc04c8fc91216011c0cf87970cea066c1118347057a322209fcc79193a310429f806904a600b427c855515e6067c3cd817f0402117c58c40cb89f249343ac4071988208cc02f8511042213c465383d9194201c4656843d1946024e4c888aa80e3329c0d4802b0aaa1e4449984d901ae084c0238ca3191204fc63c406380c60104221844507b210dc02f82d912662c4478140639c12144401d82111dca0f6476f843f08923b8426c8eea80773824108894f1a563b94023802500be0f6476f835d0a6a032c12f8ee0802300ec0088a04807700ec4b0819103a900ee0088a0503aa214c48482030076024c500857b1eda1fac40e80708023075401d83ef0022024c50080630dba01ce1c3849d077a021c909403b93f600ec204809314020e94039885303b501ce0ea89f91212016c0498a01074a281436a88752296107458e83970fd204240be8087005602ac05487d5033611bc039828b13fa2a6c231887d13e500ee4fd80931402075450186d9007606544fc852902f2242402d89a903921fac8a541c9812628040ea871d103a03349e38091140a125c4b0417993f2280c0e481e10d5e214c4b080c50b22024c50089f90db205e4192840713fe0ef45ff41e193f20754429896103fe024c2738a008393280c0498a0103aa27642be88231212214c4b081ff09cd065620489fa807727ec204803a82f72b9c7b686b10c7900ee50189f9012600ec5004093882627e4049817b1212075402d81c882f705ec50281d510a625840c8c19d135105ee429896103aa0e94501895f0fd61c7420589fb02f6)) (q (ReplayFast.packedGroup 6 0x318c0f28cde80ff116c15e82c9154a1a04007809505b2057c10a8c9118aa335c06f8cd2808724c402d83af0f5a1fac0fb8be8803f002c0f08031003e00cc96d821b208e192c00e834b038200cc344845303d203143a58196803f0aec00d801f058e303200fc1e1001600c415d801b008601fc137815918c22df4447883d030e007c88d85c901420c1c4b9816101960c720acc18907f6006c1f641558366156c0b740f189861fa43f387d50eba0594647407f83c200c415d801b00fe4d62021c00b03c200c415d801b24d649dc26d904701e2010c9ac40f1a4d61374164801124ee006c3ba8bc72132211c4ba847f06921d540dc815501cf0c2c18e82ab02c1038e15b890480db0774185405780363b72025cb43056e0d4a005c0310576006c0f0805701ce012c9aa807f03c2098406b801b04de002c071806d1af6309c7c38e4b01e23ecc15a801102b20b0c98581a702be06d20accfb300f63b543b6843b1f3903c600d8e4b007e49dc282864312e64c2c2e0854f0566057c27680110a120b141148ed480db038c12a8d0f2246355401f80f11afa49dc282864312e601b42e0854f0566057c27680110a120b141148d2681e313e415a868300221c1c67c82c31a4e16d416985dd105e0892071c01b02b5002e0f0826101ae038c006800b04aa311461d815918aa0ad434180f100221c1c61f82c318710566006927702b230e2005c00d0036314c0058ce924ee4c2c0acc2b3025317f4008400b8036331c27a8c75056a00440788c9705864c2c0d38fc91cb21e5c0058c2e81e30ad41a882d30efe0bd2071c1e104de098406b801b26aa15bc1d5818907de0fec0788d571dee38d47bb8025007e144490c85450e9e038c3b8812908a23e2c15a801102b20b0c75b85970b6a0b4c194828882b3006c77b856f00f609c498585d102be4d3424690e1022d04a600d927708720b8498540f18756095427891231a0a353c01f8511243214d43a8874f1fa23f5c40b87ff0a56156c1e1849301e2356493b86430c8233bc0af82290ce63482078c2b50999035e00d9355008e00bc9ae8fcb0756387490c81890ea20fbc1fd8fd720023cb2025c0e700ae00c42b78445086e116c01b84430a0e0734246904720aa01ec10480210f5e01641ec8353008e073400d80d7094a41fc01d402183c2087418882950eae2d7413681f90042012c74040e780ae00c415d80e700d3006c32f928704aa4cea02bc03100ae4fac325405783c200c4034805700ff4464094804880af00c41f38269030e1a2409a93eb00ae01ee121823a80d30f740f086a7030d010e88c806880630aec0f08031008601ec03f82a302b203c40ba41598036061c55e86a504d2110c0698f2a80ff00c415d807b00fe04640f0801b0286056419d8339047e0c1c11e82690022116c0b6c16d07da07b485a416d98c20c2c154816082b300c403d807f023241d40a1804320ca051419e90c902e629640ac8980828b3724080833e82870a8c0f04127859629e208cc1e1024e05b41648035067e41e4151407f83c201fc15141038672004203fc031217205d429d81e100f60aec1bd91172082006c1648c0d067e061c11e90e70b4101ee0218119020601fc03d8031086e0dec221907500b226541ec84a6823301fc081807b00860d1421b91d1132a067c0b990d51301040e03d804300620aec0ba812d069203c61bd928680ff01ec0f082bb0036061c88c826907da0fec0f68995014101ee4298030808700c418f8043063e00c455e819f0dba05cc03f831f0062078483e82c113024364008809103ae046453184c5021203c4057907514961ff44c68295047a2d7403d886a81e3199c0f38143028a1ff45f5821720dd010e55e86c880630aec021803081d3006c0d14031820603c401880470036001c16080e8820703c4018804720fa125c00640f18062011c84e803103c2061c02386c90146006c0c58a61065e00445ae8b9519b5030e28a90c68147067c2ad8a608063061c0518031063e07842c880c52232446c203830701863f6c1e580f1066e0ce44ca8265194d03c6829800c8187078401882bb092200f460640a38576010e16681728063078415181e101e2067400681c704c20aec00d82cf0062010c7928c271d3e3864292921908b62a943a782a7244e3ca2021c55b035a016c0d8403183c203c40ce82cf04da0034130801b0cea010c051845b0a0e00dc5528fff054e0cf419c908100be09a41049065004e0b640c38031053e030c7ef8827105a3f44394824903f224a46e580e30206044c514921906ed09260a6828510e1028e00d81870b1a030c1fd83ed006609a412480a2859f0af41838ac8833b3e5402140f183c203c47ca804908ee0af404f849711c503c61bf831f03c20aec0fe80f10602125c0ce90c72232156c11682d504b21d7c3f6897c81e3087c07880cd059b016c49740f1843e07f40f087170e321ef43ae8a8104ae03c41ab42c781a6061a0cec37f256607f4863821f033a0d5a160c32d13010afe00d8c671bde0ae46c742bb94820e9409c42b983c2098428885ba856307b42d142a3a232061a14fc45b054e133204ac2bd059602520a0c2bd002104e60c381e1223208b4151859102d60ac418f84bd26d64b4414f875716ba085c0708a0f011216341038925028228ec09c861514821cf41bf8e808563) (q (ReplayFast.packedGroup 6 0x7f424b80848057001c000801907ce0016005862b003601a4224802b005e00dc831845b000a05d40b490f304aa00c4792402b8892002c294845b21e6289c0e4401980020104000800b1eba006c05f8255070a1a2414c8007008a004400c83e71d090066344817504a218ac34186351d0e3364134815f092e030c08b4001800200ac019801900760274044403b805600640e0803b067a0af410c80430066086c165868907ce002c3158007013a00fc001804904da24dc4d24049805644640248c7d08ce0b4201fc01b16fa028418e830b0d02431a00cc02b006600ec00d82750696049c00c403b80560f9c003801100021a2481e92db00da136c5fc803b037608244838274807702ac0a1402b805600ec008402b80020a8c003800b007e14a4015801b07da419419c8337058e07b410580a0807f000401d80110592006c0158001007600441658007057a0b1c630831d02c2223c028830a80770a9c003800b0c5600fc02b8223007500fe003800b007e015e151800100560a9c1378007003604640a283070eae08fc0b6403f8c56124416a8f951f7e1b1201dc6db0322059c0d9402b85460004003800b08b61aec2228443086e0a9c01d800500563c9c673809505ae1984726402b803600fc0158def1b1a37746f48d9f0d0213dc8f4402b803600ac0288ed51d862e84768405180a2391c3308cde80a300ac00d81a901961cc41698e4a807f017c0db8f1f1d3a032c792403b88b6141c35d8043054e00dc137826d04c218ac29485210a4e071401d8635001a01442e4803f039203ec54d83371d62092c02684e90b0a036a01fc00d004e116c1538b9d07b20d7c07585b31452084490c803f0ea23f8411387cd0fe6023471883c11a610146013826100ce020c11e8a290422486401f87510e9e1ca440b805103362e741a28675256d0146089846f0209010e148805d04824f2a01dc45b054e18ac16c80950076010c0fe94230391010e08081c8807700ec3308e490352344a01dcce303523152000c0010545001e028831f01c2010c005862b018e098400384bd25a24eec5ab803b02a64994338826f0b0a07b410984ad13a100ee0288261001618ac063803b00860384003801b278a3e8a003c01b00ca001c02b4065830e0fbc103800b02d61b643158283047225dc17d82b1147a06043e484b10fca1f9c91a84c50fb21d743578577015212840a886cc80a30384103804302d601940c39119045a0144141825c80a3061c88a800700a10196005803b008603841038a43053a061c5878a3d031a04d482290ef124a106c21588691475010e0868187223208b4021911501c2043400380510036015e0bb8a2480a3081c0b58a25147a0614122878c808725dc02b810d00a2002c07084d5008605ac86a84b1147a084c1bf81d11475015e086805101c205ac03281ed00ad019608690eb021a0144070816b00af4b0486a405180360c7c0d181f0808704340c3803b0506021c88c801b03b60fb423e845a8077061c88c822d0016000418f80e112be00ec3f287e7021a1e143ae80430506095a021c22d067a0cec0ed9127084a004201dc2a302d608b4000831f05590006130800b0c56000400480010076098400580ab008600bc06b8635088a110c21b83531a963d5402c83d901263d2a021c03b000202ac207800b0036010c00880510a52072419981a302f901460058001007602ac20780430022015c100851503920144199817c80a3006c00581a10c1e13540284057801600ec055840f00ae006c26a84e71eda15ec3f5881d0b3a4f1c12a8a4d000a034c447405780760004055800b081e010c074801080a305c431b4043856a0cb410181ab0a520192000c03b02ae098400680510022116c055840f008602dc0004043801a006c02b8042815700cc06f4051807609b410b805112ea02ac05c80df80f203e205cc00b081e135436282a50391010e0178ee90756010a055c051042e003401d815704c2006c09c883b04d200048a280b8800300bc7048d2b12ee02440004051a2be00ee005862b09223e54028803b0156003416a800b0d8a064402d81b281571b6c31581fd043e125c8a58529217e431a01dc051001618ac2488f9504c2006c134803b0156414c0d1803081570984005862b09223e54028826900760b54136823900ae08f401b8445088610dc336814d033201ea01dc00b0c56006c01780d70a5211140fe803b1dd10146005862b003604e406c805100fe1a9493b82a512ed01fe06880ec80a3006ca0140439db611141f3803a80631ebc28a905c803f078c90c400b8016007c0188aa5003611fc22d8b5b057a274c1648037208e078421b8bdf0086141c1a2823f22ba1b4416a837d00160c7c00f8031154a006c23f845b16b60af442389d309060b2401b904703c210dc5ef822d0086141c1a2823f22ba1b4482a839909da3a041bf91d105aa1d8412c853901e20552021c00b003e116c15e82c9006e00c4552904703c2274c21b8bdf07ce2d6c16a801b08fe0da415d833720ca00f41bf804302aa01fc02883af0e3e02aa021c01f0062002c55281e10036116c4e982bd059200dc823843717be00f41bf9055095208b45ad82d508fe0da418f82bb04b21d7c3f680df0086099a06fc2d512f901fe22d82bd05922a941b481550086156c0c8807f00b6329c6498c7119c6) (ReplayFast.packedGroup 6 0x12042048a45110a221c98d901310d101ce02880750dba0784002801b00e5020e03a86dd00a2055c16a81e1000a12040418a5300fa292c24e87b7243a02440af80a305422602041c05100ea1b740f08005003601cc0f0800509020bc4008807502ae0b5403e8a45169a04ec306873d22120a441bf80830432085c56f408384da49a41379109043201bc120887101034c9c28e407d83c21024002407580a2055c0f08005033e1b6c03a81eb04460a2c7ca895f02fe1fa409d860d10d21f54232841b06fe02040ea91190b220e3403e8dca81030784002849d010e02440e483751aa101d60f08005090201d203bc281241501d60cf817f02ae0b540f0800506ea475c084804880a306cc028815705aa078400281ab00ea125c0b7855b243a10240e7407583c20014244817300ea064c0f981f50746048203ac1e109020012028c15705aa078400283a303ea07cc244848102e6064c09d860d0e7a21a4090837f05de0bc436e8c3d0fd620743f3901703c20014244821f01de05bc0b9819b0022298c88d81d3039e0c9c24d8025133618d458a809504bd00ae0f0800504b6014403a848b005501d60f08a91223101463af87ed25be122c0d24025804a0784002848b00d90096012807503c2001424484810122078400283a3036605cc0c981f503e60482012c1e1000a01d400680250462122424081ab0116013c1ba81c910c621944c0897b00a205ec474852310d2475c2ab851f202501d60ab81e1007e00c4032807700220cfc03a82eb0cce02444b49337284101de0f0803104320e9415e804305fd01d611781af0d5a16fa036c1a50122237a00ac26d006a0b2400a93e112cd019601980050746098400d802f008e019401280751c5201a406e806d08b501d60238033005e0194012800507460984278807500ee2d4415c80dd1d1649dc533407780ea00cc017804700ca094c018856f000a38746fb826d00ee055c0af806d04120bfc1a993b720a101de2788047074611e49b183b71c4501d601784f10066011c0328025000a0e8c130845b00da037403a87090766387a03ac02f0c6a388c2218e2a80db00cc017804700ca00c42b7815702be01d417f4065800a098400d8d491a0648640f18d3f0772350a018c03304c2006c018845b01320d24547802f00ca3524681801f1a7d0196032803106922a3c017809908b60984034855b022901a600d8b7480cb00c41a48a8f005e0264019817d0366019404881c880cb00141d1826100363524681855d0f6500c6002885500da01940028a23006101960368005005e2154511806500d201d6033835280db086415e804324d60b2c00290a3265a01a65aa821f03fa2bec86340678522020412080ba80cb011c01980050746098400d869702be037471481951a0500fe1378033003600fc283845b20be4814014803f0a0e417c22d90fb04de162c0608591000a2154033403f84de164436086b90d8e00cc002801b007e191c53c806500d201b418d87af1cda00bc02384eb213501b60f382e9048e019a034c26f0b221b043638b65101e063c83a8af700cf4a2c17f827e80cb09bc0198028807f09bc2c5858f006600141d1801b24ee1414052905f0b8e00fc2f3812f0bde478483a9053005100fe2e292770036017482187af007e179202ec2cb069100fe00d8e6d005e011c1a984eb09ea0c640af8e251a0606a473b40338066017413a834b0b1e00fc28284d1122100fe02e8005000e0edc019834b0d8201dc134803f07ce1a241d182610036114453c8b6506361ebc017804706a64d8c013815f08f2037470e405d800a001c1ee8fb7007e001c019800500ba0edc04e80f900ce125c0324067806601bc7e2920c80cb00140438007007e0b541db83e7190609fa02ec261000a0e8c344803f0022244402e903d09de01141ee800707ce00cc04383b7013a03e424b83410b46019417880671906028a033c2f1003602c415b82be80cb0b540c881a5126228bc2ad8b0f12710176022802f008e0d4c013815f056e0374715402d800a00341d1801b00ba3bd47058ef7005a0ae202ec005001a0e8c130801b26d2051c0e187991c2e3fc414d4051800a00341d1826100363bdc70c8f2509ea2cec1b8403f800e0f9c0288689000a1224240803f00be00340ae817303260126434804911d10146344805f000a003401f815d07ba001c1db86a70912021c02881d5015e033c38e87eb12be067a028c03f000a003400383e707ba0edc26b86a709021224344805f010e014402bc04f02ba009c5258a45110a05ec2c3886903a23fa405487a480a3021c3fd40498836216a01fc007000a0f741db86a70916021c01dc191005706943fd8926800f010400383750009001e019802b20c61414488803b000e025c09f910910e100ee4888a230009001e00283bb06fe1a240ba808703fa087c0038269251644648988356800f087c0fe8497006e431c36a90570519001600383e70002001400392db00571a2422a4007800201040028001000e0af41518137013e238c1f88496800f0014000800b0c56001c00d802b059208641658175008602fc1c2803705fd00ae005862b0022116c606865f08ee3efc11a9117167900660de80fe800b001c0008019000a002c315801b00661a2483181750056303499d8477008200dc13482750166446403a839c806f)))) (q (q (ReplayFast.packedGroup 6 0x485400b80410046433424b822f000e5082011c01102ea445c93584df004601ac8438bc1046a001c1764023a17205d40f0818304e61be45d34017801e48540f0833d04320b2415e804302ea010487b8013843e001c5aa400f801e1224007800103c2004c15383410692062c0cd858509160b548668017016a181c4e28c11138d005e15390cd08b6271413c89c70bb205e47948ef91cd600e4023400f80260a9c1a0834903c2116c88b83bb001e192c93b87df1222005c0118055013e08fc423804103f60a9c88b8409035e18ac1bf83a30bd2484c28483bd00be016417582fd14360094508405f854e06bc1c3892680ab2d8c32580690ad23ee2007c013054e116c1dd8349222e0d040f0858500aa027c137826d047a261c26782a7001e010202ac2a706820d240c581e12232015406a926b037e136c0458f950afe2b8c360827680ab446422d804120a64f74917845480270044511807b0002004c0438279008f08cc08e840900ea02bc4de40138022078403d83b9057a0864021800104c20b241d1804705aa43dc13c800d00be26b447889c5076e01540cd833707da004c59a906501921d64072836d00d901564a68233002606a402a407b80220b2c16491ac809f0014027407586ca09e2038c22b046501b672e82371ded01a690a904f15c50176000800480b33734660405785aa013e2af8232803f001487b4007800a000400f800703c1007e03e804f0122006c0cd81e104c200c469d8d01001a34e400f820f1a59013e0f0804f000a000404880070c960e140cf807d000a00040288091009e078400380570592116c1dd837f070a192c0ff91311495015e00083850c9605d4994892e80a303b4027c00506ea0014000927702ea02440f08007265206440ff83bb08120dfc89889268093180c008404790aa004201dc9d30021009e020802700bd00d60008040805b13c423c4027805a002c07a84450256009c00d8ab3030e0f341ff8034805b122c005c1090016000424084890466433408e88f123aa04ec4df400b8076002c0f080c503d1002e0058209021d002e01d801b088e41549b7862b00161a2422280471376271c0168788808f44d426d81310076111c82a811f00364dbc315800b208e120c2228011037e03dc4d5803f1376093c03580e6807f09e447889bb017a271a01dc005006f08cc16a90cd0abd00d608d8a34805b0edc163402b805a0e8c1bd80050036061c1f390f5157a1a943d7817521c210dc8da86c9046600ac2948fae800b00140f0402d86f60e8c0178175088610dc00d8187157a1a9483a805921de0882015c059005618d40e28f2105e634da015cf9b1f5a37a45888d74805304b4008402780360b1a012c57b15023fbc7f1401589120052010d1f911e1005600083b90042253416a88f1002a00044e28233023a12044d791d5021201244df4015802a0044085805f20a249d48c1401583c2006c10b82190029008600d90f7219a085c10c81e1002b0a44531908f2212417c102834b1721000e0178069008d000600a81e10002000c018800d005600cc24583a304120084027806d004d00860f08031007e00cc3158029004a0c7c54787af00f6085c10c8020805334e46808d3d09e60ae2001c4890056000400a848b03c2000c18f802500520ce402b804f007500a60008025091601440f0803f006600a411682570ebe1fb4028804f25be0642014c1e104e6029c01485870445000e10481e1007e006c042807b06c200b40018011065a013c46f40038cce085c10c8a63052e0a5410e906f277e03f4001851d09d900b602881e10402022436e825500ae12744b7402b8002122c01685f50baa12043018035004a013c015403580220cb4a108082805b0004245805d006a0212000c07103c200cc000801500360e8c01b81cd0022116c1a08029076e09bc448823d013e17248e8802d252a013c09e402d802a01c402f800d03c200cc00d83a30c5625cc016845100ea0ae470640718916078401980708117000c1d040158116122c0f08033002a01c6204848900e1022e0f08033003610ec90984090b4d005693b848b002a0214076803588ea12240274015a4ea00d40f0880f059203dc19f801525c9022626a81e100ae25bc90e8200810b00940f0803300ca34aa013c01b001a34f469c8d01004e13dc69d402783c2098415c80dd004e0712041c4d5130223a44bd400f8022038c22d800f0556367c6c08d9b09d6316203ac01b08a20784204826100ea1224245807180a2006c9058037077a01c41c3822280eb003477a8e1703863bfa028c051034901ce87d83fc806f08640f0800500360404905840900e649ac8cd80671746144c08890650bca081413990fb006d01ce080821903c207340918293066e4194102827321f600a401bc2d5006e0d5c90e81fc800301cc00081e080e70a0400d81e10066482a02bc005223241947db404f80a201cc02781e1000a0214048840912f1013e039808300a201d436e815705aa0784002801b009e0a047db8a4b110e053c905808706ca076402b91d4809f013c042c1e1000a102403a86dd00a2020c1b281d923aa4b7c3f5871d019a01cc0f08005110e015e2408056809f01cc041805100ea4b7c3f5881d0fd220dc0ab82d503c20014045808f0812292c526817b029e2a0c291851f009e1b7435885771faa) (ReplayFast.packedGroup 5 0x2c029864b242a1fbc93b8011000e004c02092770fde07340184013808248540008021138e21f48d78012802301040028b63242a192c4dd8021108e21f40398019235e018c943400da81a125c02884d28017000400680110036001c00f87ef001601fc00a400b80ba002c4e381cd0025007e00d805d011603b40994013929a0cc44784011801a000402e8036801b122402e800100160034010861d05d20b940088c1f03de052c21c85c700d6190c2fc91d1040a0264339400d801a09e45c989ba8023411c4c8861d0b7e0b94039803f013e26ec022804a8003000400880350002010400d8011000e00e402a80010026016493b843900d202641db80930086007c068915700f201340e5401f929a09a415240138022000400d800701da006c09940018076006c008800700aa00e400f80330002016401e80ad005a004c04b8095027d00f6019807d0061000601d801f0066006c0088007000200f40568065002601ec033907d05322cac1798384807b007c0088001010a00c200fc05500760b54008823304f243dc036801f06fe3db43f287bd150226f41c6838b011a01ba000c03b0022000487b83b7003d00ee0528010803f00e403b808300aa01b404c926900de0234040809480230044002823300ae0b5406c801f04f23db47ca87e909221eac033803b06d2011c1bf803c808f0ebc1d6805b041900ee606847700b21152008c03b074a00144e384830022023c00d81290122011c2228689058e1e22048c129000a08cc16a8f6d0fd21f544d689bf003a118c1bf841b007a114a00ec9ad21f226fa008c3a5000a004401c82330c3a211c033887d0136017c57b809104fa05040ef801d045a0a1c3d780f31299023e00289ba804f4a1c74282b5004d018e047925d056607dc20e4017805e005c69580631dd1008e153802280e715a40f0401183c201cc008403180620782019c03303c10296511801080cf0784033801080cb01940f0400b854e002a013c2a7004d00de15380368147474c008403d807a0782037c06f0021026e04d8010803b00740f040a1854e088a04ec2a70645026682f81e0812b21c40f0409397be0782048cff903c1023e153827a811b09040f0408b854e4332044c1250021021e15388e2810b45cc0084083a11e078203ec367002101ee28a801080ef0a440084075854e08ba036d109002101ae153927c80d317c4008405f851e004202cc2c50021015610c8010808f0b24008404384da078201cc217002100b62f78010804b3cc40b18f5a802f00340178ee91db6253c016400f805e3ba40b18eda800f003c00380010916005413c895300ee021c0234007801e)) (q (ReplayFast.packedGroup 3 0x450c04381428027214c000400d80224f7c5e6800c802300440518000802300042458039000601741198001001600441b4837b07ce10dc0159075055e050418181071eda1fa43f589c50f562074294826b075a15d41bf806080230004008801b0092050c05586a507da040c8324011800600040a180ab002200a4242907521c6002c02e8233060625347b687e90faa271400e89c70a520dfc25a925680230004001800b00ba0224843805f02821ebc006c071005d002e02e89ba80071234000c2630002002c02989910022004c0038015008201d4050800d0ab60cbc00140158002022c0204013800a00da008c0011322) (q (ReplayFast.packedGroup 2 0x49dc126800906c243c42bf87fd013a003c0328bc0801300444c88001179a009401740058036000c13180110002055c0028175222e04244a6899124ee1a24325800b004e00240a480168017000c000817524ee192c00880230081000e000848b00060174008801b0002002c00984d5001a013c5e090f1210e) (ReplayFast.packedGroup 0 0x1b000600440008005000e410488b81751322)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32065 : (runProg 6 (evenMask 217) (s32065,get4 s32065 0) p32065).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5946 := (m.poolC false [53] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 27] [30] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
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
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6401 := (m.poolC false [24, 27] [30] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [27, 57] [30] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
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
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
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
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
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
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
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
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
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
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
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
  intro h32 h44 h48 h82 h84 h86 h88 h96 h102 h104 h106 h110
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u82 Z997 82) 84) 88)
  have u92 := (R u88 (R u84 (R u82 Z1007 82) 84) 88)
  have u68 := (R u88 (R u84 (R u82 Z1008 82) 84) 88)
  have u116 := (R u88 (R u84 (R u82 Z1009 82) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s32065 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3794,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u48 (R u15 Z762 15) 48),(R (R Z5539 u32 32) u96 96),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u104 Z2009 104),(R Z6620 u116 116),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z3009,(R Z7322 u83 83),Z3009,Z3009⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4515 u32 32) u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1241,(R Z5890 u83 83),Z1241,Z1241⟩,⟨(R u106 Z2270 106),(R (R Z6788 u44 44) u68 68),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3194,(R Z7458 u116 116),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z449 65),Z4956,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1468,Z6120,Z1468,Z1468⟩,⟨(R u113 (R u82 Z2574 82) 113),(R (R Z6920 u83 83) u92 92),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3351,(R Z7659 u92 92),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5146 u32 32) u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1770,(R Z6430 u44 44),Z1770,Z1770⟩,⟨(R u63 Z2826 63),(R Z7055 u83 83),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3585,(R Z7762 u44 44),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3831,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z936,Z5651,Z936,Z936⟩,⟨Z2102,(R Z6684 u44 44),Z2102,Z2102⟩,⟨(R u127 Z3057 127),(R Z7347 u83 83),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u102 Z288 102),Z4748,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1285 u81 81),(R Z5980 u68 68),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R Z2319 u47 47),(R (R Z6821 u68 68) u92 92),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R Z3226 u110 110),(R Z7577 u92 92),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u106 Z495 106),Z4992,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1505,(R Z6160 u116 116),Z1505,Z1505⟩,⟨Z2655,Z6961,Z2655,Z2655⟩,⟨Z3412,(R (R Z7683 u92 92) u110 110),Z3412,Z3412⟩⟩,⟨⟨Z682,(R Z5317 u86 86),Z682,Z682⟩,⟨Z1817,(R (R Z6474 u44 44) u92 92),Z1817,Z1817⟩,⟨(R (R Z2884 u24 24) u40 40),Z7105,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3641,(R (R (R Z7843 u44 44) u110 110) u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3868,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1065,(R (R Z5715 u32 32) u96 96),Z1065,Z1065⟩,⟨(R u106 Z2172 106),(R (R Z6719 u68 68) u92 92),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3100,(R (R (R Z7388 u44 44) u83 83) u110 110),Z3100,Z3100⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4849 u32 32) u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1321,(R Z6022 u68 68),Z1321,Z1321⟩,⟨(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),(R (R Z6843 u44 44) u68 68),(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48)⟩,⟨(R u127 Z3254 127),Z7611,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z531 15),Z5048,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z6272 u83 83),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u49 Z2719 49),Z6986,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3463,(R Z7702 u116 116),Z3463,Z3463⟩⟩,⟨⟨Z711,(R (R (R Z5368 u32 32) u86 86) u96 96),Z711,Z711⟩,⟨Z1891,Z6512,Z1891,Z1891⟩,⟨(R u113 Z2940 113),(R Z7124 u110 110),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3684⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4080 u32 32) u96 96),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1129,(R (R Z5752 u32 32) u96 96),Z1129,Z1129⟩,⟨(R (R Z2211 u44 44) u47 47),(R Z6739 u68 68),(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨(R u127 Z3151 127),(R Z7428 u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4911,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1383,Z6078,Z1383,Z1383⟩,⟨(R u113 Z2528 113),(R (R Z6879 u68 68) u110 110),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3292 127),(R Z7637 u92 92),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z5104 u32 32) u96 96),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6328,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2776 u38 38),Z7007,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3534,(R Z7728 u110 110),Z3534,Z3534⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5458 u32 32) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1957 102),(R Z6556 u110 110),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2989 u42 42),(R (R Z7163 u44 44) u110 110),(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3800,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u79 Z785 79),(R (R Z5587 u32 32) u96 96),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u104 (R u102 Z2057 102) 104),(R Z6660 u110 110),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u63 Z3019 63),(R (R Z7332 u83 83) u92 92),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z249,(R (R Z4524 u32 32) u96 96),Z249,Z249⟩,⟨Z1257,(R Z5934 u44 44),Z1257,Z1257⟩,⟨(R u106 Z2282 106),(R (R Z6806 u68 68) u92 92),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3198,(R Z7484 u110 110),Z3198,Z3198⟩⟩,⟨⟨Z459,(R (R Z4968 u32 32) u96 96),Z459,Z459⟩,⟨Z1479,Z6126,Z1479,Z1479⟩,⟨Z2594,(R Z6924 u83 83),Z2594,Z2594⟩,⟨Z3357,(R Z7665 u92 92),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z646 79),Z5156,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1796,(R Z6440 u116 116),Z1796,Z1796⟩,⟨(R u127 Z2846 127),(R (R Z7063 u44 44) u83 83),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3593,(R Z7767 u116 116),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3845,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z941 u20 20),(R (R Z5658 u32 32) u96 96),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2108 u42 42),(R Z6696 u110 110),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3068,(R Z7351 u83 83),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z302 15),Z4763,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1291,(R Z5986 u68 68),Z1291,Z1291⟩,⟨(R Z2344 u110 110),(R (R (R Z6826 u68 68) u92 92) u116 116),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u63 Z3232 63),(R Z7585 u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z499,(R (R Z5006 u32 32) u96 96),Z499,Z499⟩,⟨Z1509,Z6168,Z1509,Z1509⟩,⟨Z2664,Z6970,Z2664,Z2664⟩,⟨Z3418,(R Z7687 u92 92),Z3418,Z3418⟩⟩,⟨⟨Z689,(R (R (R Z5329 u32 32) u86 86) u96 96),Z689,Z689⟩,⟨Z1828,(R (R Z6482 u92 92) u116 116),Z1828,Z1828⟩,⟨(R u88 Z2900 88),(R Z7109 u92 92),(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3651,(R (R Z7847 u44 44) u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3880,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R Z5729 u32 32) u96 96),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R u106 Z2182 106),(R Z6723 u68 68),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z3120 u92 92),(R (R Z7394 u83 83) u110 110),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z354,(R (R Z4856 u32 32) u96 96),Z354,Z354⟩,⟨(R u82 Z1331 82),Z6030,(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨(R u49 Z2509 49),(R Z6847 u68 68),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3258 127),(R (R Z7623 u44 44) u110 110),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z545 79),Z5055,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R (R Z1552 u86 86) u96 96),(R (R Z6284 u83 83) u116 116),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u113 Z2733 113),Z6990,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3498,Z7710,Z3498,Z3498⟩⟩,⟨⟨(R Z720 u110 110),(R Z5380 u86 86),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R Z1896 u38 38),(R Z6521 u116 116),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2952 113),Z7128,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3701⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4169,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1154 u24 24),Z5786,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2218,(R Z6747 u68 68),Z2218,Z2218⟩,⟨(R u127 Z3162 127),(R Z7432 u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4919,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1392 u83 83) u92 92),(R Z6086 u110 110),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨(R u113 Z2534 113),(R Z6883 u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3318,(R Z7641 u92 92),Z3318,Z3318⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z5116 u32 32) u96 96),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1712,(R Z6338 u116 116),Z1712,Z1712⟩,⟨Z2781,(R Z7024 u116 116),Z2781,Z2781⟩,⟨Z3542,Z7732,Z3542,Z3542⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5463 u32 32) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6564,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u106 Z2994 106),(R (R Z7167 u110 110) u116 116),(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3816,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5600 u32 32) u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z2063 104),Z6668,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u63 Z3030 63),(R (R Z7337 u83 83) u92 92),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z261,(R (R Z4543 u32 32) u96 96),Z261,Z261⟩,⟨Z1264,(R Z5954 u68 68),Z1264,Z1264⟩,⟨(R Z2293 u112 112),(R Z6812 u68 68),(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3210,(R Z7567 u92 92),Z3210,Z3210⟩⟩,⟨⟨(R Z483 u42 42),Z4976,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1490,Z6136,Z1490,Z1490⟩,⟨(R u49 Z2598 49),(R Z6930 u83 83),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3376,(R (R Z7675 u92 92) u116 116),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z657 79),Z5182,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1800,(R Z6452 u92 92),Z1800,Z1800⟩,⟨(R u127 Z2852 127),(R Z7067 u83 83),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3603,(R (R Z7791 u110 110) u116 116),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3854,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1026,Z5670,Z1026,Z1026⟩,⟨(R u106 Z2115 106),(R Z6706 u116 116),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3082,(R (R Z7358 u83 83) u110 110),Z3082,Z3082⟩⟩,⟨⟨(R u15 Z315 15),(R Z4797 u86 86),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1298,(R Z5996 u68 68),Z1298,Z1298⟩,⟨(R u48 Z2352 48),(R Z6830 u68 68),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u63 Z3241 63),(R Z7592 u44 44),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z5011 u32 32) u96 96),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1519,(R Z6244 u83 83),Z1519,Z1519⟩,⟨Z2700,(R Z6974 u92 92),Z2700,Z2700⟩,⟨Z3436,(R Z7692 u44 44),Z3436,Z3436⟩⟩,⟨⟨Z693,(R Z5350 u86 86),Z693,Z693⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z6489 u92 92),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u49 Z2914 49),(R (R Z7114 u92 92) u110 110),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3661,(R Z7851 u110 110),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z148,Z3884,Z148,Z148⟩,⟨Z1085,(R (R Z5740 u32 32) u96 96),Z1085,Z1085⟩,⟨(R u106 Z2186 106),(R (R Z6728 u68 68) u116 116),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u63 Z3125 63),(R Z7411 u92 92),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4897,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1341,Z6052,Z1341,Z1341⟩,⟨(R u49 Z2515 49),(R Z6855 u68 68),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3264,(R (R Z7627 u110 110) u116 116),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z556 79),(R Z5083 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6292 u83 83),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2745 113),(R Z6996 u44 44),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3505,(R Z7720 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z727 15),(R Z5407 u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u102 Z1906 102),Z6528,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2958 113),Z7135,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R (R Z4272 u32 32) u86 86) u96 96),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u88 Z1165 88),Z5837,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2225,(R (R (R Z6775 u68 68) u83 83) u110 110),Z2225,Z2225⟩,⟨(R u127 Z3166 127),(R Z7441 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z424 1),(R (R (R Z4941 u32 32) u86 86) u96 96),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1410,Z6094,Z1410,Z1410⟩,⟨(R u49 Z2542 49),Z6893,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3322,(R (R Z7647 u44 44) u92 92),Z3322,Z3322⟩⟩,⟨⟨(R Z613 u68 68),Z5128,(R Z613 u68 68),(R Z613 u68 68)⟩,⟨(R Z1736 u42 42),(R Z6401 u92 92),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u102 Z2796 102),(R Z7029 u44 44),(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3559,Z7739,Z3559,Z3559⟩⟩,⟨⟨(R u79 Z752 79),Z5508,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1989,Z6580,Z1989,Z1989⟩,⟨(R u106 Z3001 106),(R Z7171 u116 116),(R u106 Z3001 106),(R u106 Z3001 106)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3826,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 (R u82 Z905 82) 84),(R (R Z5606 u32 32) u96 96),(R u84 (R u82 Z905 82) 84),(R u84 (R u82 Z905 82) 84)⟩,⟨(R (R u104 Z2081 104) u112 112),(R (R Z6676 u44 44) u110 110),(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨(R u127 Z3049 127),(R (R Z7341 u83 83) u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z275,Z4701,Z275,Z275⟩,⟨Z1273,(R (R Z5966 u68 68) u83 83),Z1273,Z1273⟩,⟨Z2303,(R Z6817 u68 68),Z2303,Z2303⟩,⟨Z3218,(R (R Z7573 u44 44) u92 92),Z3218,Z3218⟩⟩,⟨⟨Z488,(R (R Z4980 u32 32) u96 96),Z488,Z488⟩,⟨Z1496,(R Z6150 u44 44),Z1496,Z1496⟩,⟨(R u113 Z2632 113),(R Z6943 u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3393,(R (R (R Z7679 u44 44) u92 92) u116 116),Z3393,Z3393⟩⟩,⟨⟨Z669,Z5190,Z669,Z669⟩,⟨Z1812,(R Z6464 u92 92),Z1812,Z1812⟩,⟨Z2870,Z7096,Z2870,Z2870⟩,⟨Z3633,(R Z7836 u44 44),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z88,Z3861,Z88,Z88⟩,⟨Z1048,(R (R Z5709 u32 32) u96 96),Z1048,Z1048⟩,⟨(R u106 Z2165 106),(R Z6713 u68 68),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R Z3094 u44 44),(R Z7364 u83 83),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4815 u32 32) u96 96),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1307,(R (R Z6012 u44 44) u68 68),Z1307,Z1307⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6835 u68 68) u110 110),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3250 127),Z7596,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z518 15),Z5031,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1533,(R Z6254 u83 83),Z1533,Z1533⟩,⟨(R u49 Z2712 49),(R (R Z6979 u92 92) u116 116),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3455,Z7696,Z3455,Z3455⟩⟩,⟨⟨Z703,(R Z5361 u86 86),Z703,Z703⟩,⟨(R u104 Z1855 104),Z6496,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u49 Z2929 49),Z7118,(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3668⟩⟩,⟨⟨⟨Z156,(R (R Z4007 u32 32) u96 96),Z156,Z156⟩,⟨(R (R Z1098 u18 18) u24 24),(R (R Z5745 u32 32) u96 96),(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨Z2203,(R Z6735 u68 68),Z2203,Z2203⟩,⟨(R u63 Z3137 63),Z7422,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4907,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1356,Z6058,Z1356,Z1356⟩,⟨(R u49 Z2524 49),(R (R (R Z6875 u44 44) u68 68) u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3269 63),Z7632,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z567,Z5094,Z567,Z567⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6310,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2766,Z7000,Z2766,Z2766⟩,⟨Z3524,(R (R Z7724 u44 44) u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5420 u32 32) u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6540,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2978,(R Z7149 u116 116),Z2978,Z2978⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4423,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z5867,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2236,(R (R Z6781 u68 68) u92 92),Z2236,Z2236⟩,⟨Z3183,(R Z7448 u44 44),Z3183,Z3183⟩⟩,⟨⟨(R u65 Z440 65),(R Z4949 u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1420 u20 20) u32 32),(R Z6106 u83 83),(R (R Z1420 u20 20) u32 32),(R (R Z1420 u20 20) u32 32)⟩,⟨(R u49 Z2547 49),(R Z6898 u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3326,(R Z7651 u92 92),Z3326,Z3326⟩⟩,⟨⟨(R (R Z617 u68 68) u92 92),(R (R Z5140 u32 32) u96 96),(R (R Z617 u68 68) u92 92),(R (R Z617 u68 68) u92 92)⟩,⟨(R u106 Z1753 106),Z6410,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u63 Z2811 63),(R Z7033 u110 110),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3569,Z7747,Z3569,Z3569⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5532 u32 32) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z2002 u40 40) u47 47),Z6608,(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R u106 Z3005 106),(R Z7297 u83 83),(R u106 Z3005 106),(R u106 Z3005 106)⟩,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3795,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z763 15),(R (R Z5540 u32 32) u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 Z2010 104),Z6628,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u106 Z3010 106),(R (R Z7328 u83 83) u110 110),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4516 u32 32) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1247,Z5914,Z1247,Z1247⟩,⟨(R u106 Z2271 106),(R (R Z6790 u68 68) u116 116),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3195,(R Z7476 u116 116),Z3195,Z3195⟩⟩,⟨⟨(R u65 Z450 65),Z4964,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1470,(R Z6121 u92 92),Z1470,Z1470⟩,⟨(R u113 Z2575 113),(R Z6921 u83 83),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3352,(R Z7661 u92 92),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z5147 u32 32) u96 96),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1783,(R Z6432 u44 44),Z1783,Z1783⟩,⟨Z2829,(R (R Z7056 u83 83) u92 92),Z2829,Z2829⟩,⟨Z3587,(R (R Z7763 u110 110) u116 116),Z3587,Z3587⟩⟩⟩,⟨⟨⟨Z35,Z3832,Z35,Z35⟩,⟨Z937,Z5652,Z937,Z937⟩,⟨(R Z2104 u42 42),(R Z6686 u44 44),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3061 127),(R (R Z7348 u44 44) u83 83),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u102 Z291 102),Z4749,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1286 u81 81),(R (R Z5981 u68 68) u92 92),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2341,(R (R Z6823 u68 68) u92 92),Z2341,Z2341⟩,⟨(R Z3227 u110 110),Z7579,(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨Z496,Z5000,Z496,Z496⟩,⟨Z1506,Z6162,Z1506,Z1506⟩,⟨Z2658,Z6965,Z2658,Z2658⟩,⟨Z3413,(R (R Z7684 u92 92) u110 110),Z3413,Z3413⟩⟩,⟨⟨Z684,(R Z5319 u86 86),Z684,Z684⟩,⟨Z1818,(R (R Z6476 u44 44) u92 92),Z1818,Z1818⟩,⟨(R (R Z2885 u24 24) u40 40),Z7106,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3642,(R (R Z7844 u44 44) u110 110),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3874,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1069,(R (R Z5716 u32 32) u96 96),Z1069,Z1069⟩,⟨(R u106 Z2176 106),(R Z6720 u68 68),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3109,(R (R Z7390 u44 44) u83 83),Z3109,Z3109⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4851 u32 32) u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u82 Z1322 82),(R Z6024 u68 68),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u48 (R (R Z2477 u44 44) u47 47) 48),(R (R Z6844 u68 68) u110 110),(R u48 (R (R Z2477 u44 44) u47 47) 48),(R u48 (R (R Z2477 u44 44) u47 47) 48)⟩,⟨(R u127 Z3255 127),(R Z7620 u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z539 79),Z5049,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1549 u96 96),(R (R Z6276 u44 44) u83 83),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u113 Z2727 113),(R Z6987 u44 44),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3464,Z7704,Z3464,Z3464⟩⟩,⟨⟨Z714,(R (R (R Z5370 u32 32) u86 86) u96 96),Z714,Z714⟩,⟨(R Z1892 u38 38),(R Z6514 u44 44),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2943 113),(R Z7125 u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3686⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4145 u32 32) u96 96),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1141,Z5763,Z1141,Z1141⟩,⟨(R (R Z2212 u44 44) u47 47),(R (R Z6744 u68 68) u110 110),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R u127 Z3152 127),(R (R Z7429 u44 44) u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z406,Z4913,Z406,Z406⟩,⟨(R (R Z1388 u83 83) u92 92),Z6080,(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨(R u113 Z2530 113),(R (R Z6880 u68 68) u110 110),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3295 127),(R (R Z7638 u44 44) u92 92),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z588 u44 44),Z5110,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6330 u44 44),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2777 u38 38),Z7008,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3536,(R Z7729 u110 110),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5459 u32 32) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1960 102),(R Z6558 u116 116),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2990 u42 42),(R (R Z7164 u44 44) u116 116),(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3810,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z786 79),Z5595,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z6662 u116 116),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u63 Z3023 63),(R (R Z7333 u83 83) u92 92),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z250,(R (R Z4532 u32 32) u96 96),Z250,Z250⟩,⟨Z1259,(R Z5938 u110 110),Z1259,Z1259⟩,⟨(R u106 Z2283 106),(R Z6807 u68 68),(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨Z3200,(R Z7486 u116 116),Z3200,Z3200⟩⟩,⟨⟨Z471,Z4969,Z471,Z471⟩,⟨Z1480,Z6128,Z1480,Z1480⟩,⟨(R u49 Z2595 49),(R Z6926 u83 83),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3359,(R Z7666 u92 92),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z647 79),Z5166,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1797,Z6442,Z1797,Z1797⟩,⟨(R u127 Z2847 127),(R (R Z7064 u83 83) u110 110),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3594,Z7768,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3847,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z943,(R (R Z5660 u32 32) u96 96),Z943,Z943⟩,⟨(R u106 Z2110 106),(R Z6700 u110 110),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3071,(R Z7352 u83 83),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z305 15),Z4767,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1292,(R Z5988 u68 68),Z1292,Z1292⟩,⟨(R Z2345 u110 110),(R (R Z6827 u68 68) u92 92),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u63 Z3233 63),Z7586,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u106 Z500 106),(R (R Z5007 u32 32) u96 96),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1510,(R Z6234 u83 83),Z1510,Z1510⟩,⟨(R Z2669 u20 20),(R Z6971 u92 92),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3420,Z7688,Z3420,Z3420⟩⟩,⟨⟨Z690,(R Z5340 u86 86),Z690,Z690⟩,⟨Z1834,(R (R Z6484 u92 92) u116 116),Z1834,Z1834⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z7110 u92 92),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,⟨Z3654,(R Z7848 u44 44),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3881,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R Z5730 u32 32) u96 96),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R (R u106 Z2183 106) u110 110),(R Z6725 u68 68),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R (R Z3121 u92 92) u116 116),(R (R Z7395 u83 83) u116 116),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨Z364,(R (R Z4857 u32 32) u96 96),Z364,Z364⟩,⟨(R u82 Z1332 82),Z6032,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R u49 Z2510 49),(R (R Z6851 u44 44) u68 68),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3259 127),(R (R Z7624 u44 44) u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z550 79),Z5056,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1553,(R Z6286 u83 83),Z1553,Z1553⟩,⟨(R u113 Z2739 113),Z6991,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3500,Z7711,Z3500,Z3500⟩⟩,⟨⟨(R Z721 u110 110),(R Z5381 u86 86),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u102 Z1899 102),(R Z6522 u116 116),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2953 113),Z7129,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4263 u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1155,Z5788,Z1155,Z1155⟩,⟨Z2219,(R (R (R Z6767 u68 68) u83 83) u92 92),Z2219,Z2219⟩,⟨(R u127 Z3163 127),(R Z7433 u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4920,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1397,(R Z6088 u110 110),Z1397,Z1397⟩,⟨(R u113 Z2535 113),(R Z6885 u83 83),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3319,(R Z7642 u92 92),Z3319,Z3319⟩⟩,⟨⟨Z595,Z5124,Z595,Z595⟩,⟨(R (R Z1733 u38 38) u42 42),(R Z6340 u116 116),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u102 Z2787 102),Z7026,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3543,Z7733,Z3543,Z3543⟩⟩,⟨⟨(R u79 Z749 79),Z5471,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1969 102),Z6566,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2995,(R Z7168 u110 110),Z2995,Z2995⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3817,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5602 u32 32) u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u102 Z2068 102) 104),Z6670,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u63 Z3031 63),(R (R (R Z7338 u44 44) u83 83) u92 92),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4544 u32 32) u96 96),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1265,(R Z5956 u68 68),Z1265,Z1265⟩,⟨Z2295,(R (R Z6814 u68 68) u110 110),Z2295,Z2295⟩,⟨Z3212,(R Z7568 u92 92),Z3212,Z3212⟩⟩,⟨⟨(R Z484 u42 42),Z4977,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1491,Z6140,Z1491,Z1491⟩,⟨(R u49 Z2607 49),(R Z6931 u83 83),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3378,(R Z7676 u92 92),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z658 79),Z5184,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1808,(R Z6454 u92 92),Z1808,Z1808⟩,⟨Z2855,(R Z7070 u92 92),Z2855,Z2855⟩,⟨Z3613,(R Z7792 u110 110),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3858,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1027,Z5671,Z1027,Z1027⟩,⟨(R u106 Z2116 106),(R Z6708 u116 116),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3084,(R (R Z7359 u83 83) u116 116),Z3084,Z3084⟩⟩,⟨⟨(R u15 Z318 15),(R Z4798 u86 86),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1300,(R Z6000 u68 68),Z1300,Z1300⟩,⟨Z2358,(R Z6831 u68 68),Z2358,Z2358⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7593 u110 110),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u106 Z504 106),Z5013,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1520,(R (R Z6246 u83 83) u92 92),Z1520,Z1520⟩,⟨(R u49 Z2701 49),(R Z6976 u92 92),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3437,(R Z7693 u110 110),Z3437,Z3437⟩⟩,⟨⟨Z694,(R Z5351 u86 86),Z694,Z694⟩,⟨(R u104 Z1845 104),(R Z6490 u92 92),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u49 Z2920 49),(R (R Z7115 u92 92) u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3663,(R Z7852 u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z150,Z3885,Z150,Z150⟩,⟨Z1086,(R (R Z5741 u32 32) u96 96),Z1086,Z1086⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z6729 u68 68),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u63 Z3127 63),Z7412,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4901,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1343,(R Z6053 u92 92),Z1343,Z1343⟩,⟨(R u49 Z2518 49),(R Z6862 u68 68),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3265 63),(R Z7629 u110 110),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z5087 u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6301 u92 92),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2750,(R Z6997 u110 110),Z2750,Z2750⟩,⟨Z3506,Z7721,Z3506,Z3506⟩⟩,⟨⟨(R u15 Z728 15),(R Z5411 u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u102 Z1907 102),Z6530,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2961,Z7136,Z2961,Z2961⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4328 u32 32) u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1181 u83 83),Z5856,(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2229,(R (R (R Z6776 u68 68) u83 83) u116 116),Z2229,Z2229⟩,⟨Z3175,Z7443,Z3175,Z3175⟩⟩,⟨⟨(R u1 Z426 1),(R Z4942 u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1415 u20 20) u32 32),Z6096,(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨(R u49 Z2543 49),Z6895,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3323,(R (R Z7648 u92 92) u110 110),Z3323,Z3323⟩⟩,⟨⟨(R Z614 u92 92),Z5136,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z6404 u92 92),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R Z2801 u86 86),(R Z7030 u44 44),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3560,Z7740,Z3560,Z3560⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5510 u32 32) u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1990,(R Z6584 u44 44),Z1990,Z1990⟩,⟨Z3002,Z7172,Z3002,Z3002⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3827,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R Z5607 u32 32) u96 96),(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86)⟩,⟨Z2083,(R (R Z6678 u44 44) u116 116),Z2083,Z2083⟩,⟨(R u127 Z3050 127),(R (R Z7342 u83 83) u92 92),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u102 Z277 102),Z4732,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1274,(R (R Z5968 u68 68) u83 83),Z1274,Z1274⟩,⟨Z2304,(R (R Z6818 u68 68) u92 92),Z2304,Z2304⟩,⟨Z3221,(R (R Z7574 u92 92) u110 110),Z3221,Z3221⟩⟩,⟨⟨(R u106 Z489 106),Z4981,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1497,(R Z6152 u44 44),Z1497,Z1497⟩,⟨(R u113 Z2634 113),Z6945,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3394,(R (R Z7680 u44 44) u92 92),Z3394,Z3394⟩⟩,⟨⟨Z671,Z5191,Z671,Z671⟩,⟨Z1813,(R Z6470 u92 92),Z1813,Z1813⟩,⟨(R Z2880 u40 40),Z7097,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3635,(R (R Z7837 u110 110) u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3863,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1049,(R (R Z5711 u32 32) u96 96),Z1049,Z1049⟩,⟨(R u106 Z2166 106),(R (R Z6715 u68 68) u83 83),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R Z3095 u44 44),(R Z7376 u83 83),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z334 79),Z4823,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1310 u18 18),(R (R Z6016 u68 68) u110 110),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6836 u68 68) u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3251 127),(R Z7602 u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z519 15),Z5033,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1536,(R Z6256 u83 83),Z1536,Z1536⟩,⟨(R u49 Z2713 49),(R Z6980 u92 92),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3458,Z7697,Z3458,Z3458⟩⟩,⟨⟨Z705,(R (R (R Z5363 u32 32) u86 86) u96 96),Z705,Z705⟩,⟨(R (R Z1868 u68 68) u116 116),Z6502,(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u49 Z2930 49),Z7120,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3670⟩⟩,⟨⟨⟨Z159,(R (R Z4008 u32 32) u96 96),Z159,Z159⟩,⟨(R (R Z1099 u18 18) u24 24),(R (R Z5746 u32 32) u96 96),(R (R Z1099 u18 18) u24 24),(R (R Z1099 u18 18) u24 24)⟩,⟨Z2204,(R (R Z6736 u68 68) u92 92),Z2204,Z2204⟩,⟨(R u63 Z3138 63),(R Z7423 u92 92),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u88 Z393 88),Z4908,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1364,Z6060,Z1364,Z1364⟩,⟨(R u113 Z2525 113),(R (R Z6876 u44 44) u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z7633 u92 92),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨Z573,Z5101,Z573,Z573⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6312,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2768,(R Z7004 u44 44),Z2768,Z2768⟩,⟨Z3525,(R Z7725 u44 44),Z3525,Z3525⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R (R Z5432 u32 32) u96 96),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z6546,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R Z2986 u42 42),Z7151,(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4428 u32 32) u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),Z5868,(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2238,(R Z6782 u68 68),Z2238,Z2238⟩,⟨Z3188,(R Z7450 u116 116),Z3188,Z3188⟩⟩,⟨⟨(R u65 Z441 65),(R Z4950 u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1447,(R Z6108 u83 83),Z1447,Z1447⟩,⟨(R u49 Z2549 49),Z6899,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3327,(R (R Z7655 u44 44) u92 92),Z3327,Z3327⟩⟩,⟨⟨Z618,(R (R Z5142 u32 32) u96 96),Z618,Z618⟩,⟨(R u106 (R u102 Z1755 102) 106),Z6412,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u63 Z2814 63),(R Z7034 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3575,Z7757,Z3575,Z3575⟩⟩,⟨⟨Z758,(R (R Z5534 u32 32) u96 96),Z758,Z758⟩,⟨(R u104 Z2004 104),(R Z6610 u44 44),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z3006,(R (R Z7304 u83 83) u116 116),Z3006,Z3006⟩,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3797,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u48 (R u15 Z765 15) 48),(R (R Z5541 u32 32) u96 96),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R u104 Z2013 104),(R Z6654 u44 44),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z3013,(R Z7330 u83 83),Z3013,Z3013⟩⟩,⟨⟨Z244,(R (R Z4521 u32 32) u96 96),Z244,Z244⟩,⟨Z1254,Z5922,Z1254,Z1254⟩,⟨(R u106 Z2272 106),(R Z6791 u68 68),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3196,(R (R Z7479 u44 44) u110 110),Z3196,Z3196⟩⟩,⟨⟨(R u65 Z452 65),Z4966,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1471,(R Z6122 u92 92),Z1471,Z1471⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z6922 u83 83),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3353,(R (R Z7662 u44 44) u92 92),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z634 15),Z5152,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1788,(R Z6436 u110 110),Z1788,Z1788⟩,⟨(R u127 Z2834 127),(R Z7057 u83 83),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3589,(R Z7765 u110 110),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3837,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z938 u20 20),(R (R Z5653 u32 32) u96 96),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z2105 u42 42),(R Z6688 u44 44),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3062 127),(R (R Z7349 u83 83) u110 110),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z294 u86 86),Z4750,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1287 u81 81),(R (R Z5982 u68 68) u92 92),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R Z2342 u110 110),(R (R (R Z6824 u44 44) u68 68) u92 92),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R Z3228 u110 110),(R Z7583 u44 44),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨Z497,(R (R Z5002 u32 32) u96 96),Z497,Z497⟩,⟨Z1507,Z6164,Z1507,Z1507⟩,⟨Z2659,(R Z6966 u44 44),Z2659,Z2659⟩,⟨Z3415,(R (R Z7685 u92 92) u116 116),Z3415,Z3415⟩⟩,⟨⟨Z686,(R Z5325 u86 86),Z686,Z686⟩,⟨Z1821,(R (R Z6478 u92 92) u110 110),Z1821,Z1821⟩,⟨(R u88 Z2889 88),(R Z7107 u92 92),(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3644,(R (R Z7845 u44 44) u110 110),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3875,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R Z5726 u32 32) u96 96),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R u106 Z2177 106),(R Z6721 u68 68),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R Z3118 u116 116),(R (R Z7391 u44 44) u83 83),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4853 u32 32) u96 96),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u82 Z1323 82),(R Z6026 u68 68),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),(R (R Z6845 u68 68) u116 116),(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,⟨(R u127 Z3256 127),Z7621,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z543 79),Z5050,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R Z6280 u83 83) u110 110),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2731 113),(R Z6988 u110 110),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3465,(R Z7707 u44 44),Z3465,Z3465⟩⟩,⟨⟨Z718,(R (R (R Z5371 u32 32) u86 86) u96 96),Z718,Z718⟩,⟨(R Z1893 u38 38),(R Z6518 u110 110),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2946 113),Z7126,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3688⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R Z4147 u32 32) u96 96),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1148,Z5766,Z1148,Z1148⟩,⟨(R (R Z2214 u44 44) u47 47),(R (R Z6745 u68 68) u116 116),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨(R u127 Z3153 127),(R (R Z7430 u92 92) u110 110),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4916,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1389 u83 83) u92 92),(R Z6082 u44 44),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨(R u113 Z2531 113),(R (R Z6881 u68 68) u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R (R Z3316 u96 96) u112 112),(R (R Z7639 u92 92) u110 110),(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨(R Z589 u44 44),Z5112,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6332 u44 44),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2778 u38 38),(R Z7013 u116 116),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3539,(R Z7730 u116 116),Z3539,Z3539⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5461 u32 32) u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z6560 u116 116),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R Z2991 u42 42),(R Z7165 u44 44),(R Z2991 u42 42),(R Z2991 u42 42)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3813,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z789 79),Z5596,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z6664 u116 116),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u63 Z3024 63),(R (R Z7334 u83 83) u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z255,(R (R Z4536 u32 32) u96 96),Z255,Z255⟩,⟨Z1260,(R Z5942 u116 116),Z1260,Z1260⟩,⟨(R u106 Z2284 106),(R Z6808 u68 68),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3201,(R Z7487 u116 116),Z3201,Z3201⟩⟩,⟨⟨(R Z481 u42 42),Z4971,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1481,Z6130,Z1481,Z1481⟩,⟨(R u49 Z2596 49),(R (R Z6927 u44 44) u83 83),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3372,(R (R Z7673 u44 44) u92 92),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z648 79),Z5167,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1798,Z6448,Z1798,Z1798⟩,⟨(R u127 Z2849 127),(R (R Z7065 u83 83) u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3595,(R (R Z7788 u44 44) u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3848,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1023,(R (R Z5661 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u106 Z2112 106),(R Z6702 u116 116),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3073,(R Z7354 u83 83),Z3073,Z3073⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R Z4788 u32 32) u86 86) u96 96),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1294,(R Z5990 u68 68),Z1294,Z1294⟩,⟨Z2347,(R (R Z6828 u68 68) u92 92),Z2347,Z2347⟩,⟨(R u63 Z3234 63),Z7587,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u106 Z501 106),(R (R Z5009 u32 32) u96 96),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1517,(R Z6236 u83 83),Z1517,Z1517⟩,⟨(R Z2670 u20 20),(R Z6972 u92 92),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3432,Z7689,Z3432,Z3432⟩⟩,⟨⟨Z691,(R (R (R Z5341 u32 32) u86 86) u96 96),Z691,Z691⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z6486 u92 92),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z7112 u92 92),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3656,(R (R Z7849 u110 110) u116 116),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z3882,(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨(R Z1075 u81 81),(R (R Z5731 u32 32) u96 96),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R (R u106 Z2184 106) u110 110),(R (R Z6726 u44 44) u68 68),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R (R Z3122 u92 92) u116 116),(R (R Z7396 u83 83) u116 116),(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4858 u32 32) u96 96),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u82 Z1334 82),(R Z6038 u83 83),(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨(R u49 Z2511 49),(R (R Z6852 u68 68) u110 110),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3261 127),(R Z7625 u44 44),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z5077 u32 32) u86 86) u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6288 u83 83),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2743 113),Z6992,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3501,(R Z7718 u44 44),Z3501,Z3501⟩⟩,⟨⟨(R Z722 u110 110),(R Z5396 u86 86),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u102 Z1901 102),(R Z6524 u116 116),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2955 113),(R Z7132 u44 44),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3704⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R (R Z4269 u32 32) u86 86) u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 Z1158 88),Z5825,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2223,(R (R Z6768 u68 68) u83 83),Z2223,Z2223⟩,⟨(R u127 Z3164 127),Z7434,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4937 u86 86),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1398,(R Z6090 u116 116),Z1398,Z1398⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6889 u92 92),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3320,(R Z7643 u92 92),Z3320,Z3320⟩⟩,⟨⟨Z604,Z5126,Z604,Z604⟩,⟨(R (R Z1734 u38 38) u42 42),Z6344,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2790,(R (R Z7027 u44 44) u110 110),Z2790,Z2790⟩,⟨Z3553,(R Z7736 u44 44),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z750 79),Z5472,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R u102 Z1975 102) u110 110),Z6568,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u106 Z2997 106),(R Z7169 u110 110),(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3820,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5603 u32 32) u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R u102 Z2069 102) 104),Z6672,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R u63 Z3037 63),(R (R (R Z7339 u83 83) u92 92) u110 110),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4548 u32 32) u96 96),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1267,(R Z5958 u68 68),Z1267,Z1267⟩,⟨Z2300,(R (R Z6815 u68 68) u116 116),Z2300,Z2300⟩,⟨Z3214,(R Z7570 u92 92),Z3214,Z3214⟩⟩,⟨⟨(R Z485 u42 42),Z4978,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1494,Z6146,Z1494,Z1494⟩,⟨(R u49 Z2609 49),(R Z6934 u92 92),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3380,(R Z7677 u92 92),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z659 79),Z5185,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1809,(R Z6456 u92 92),Z1809,Z1809⟩,⟨Z2859,Z7071,Z2859,Z2859⟩,⟨Z3620,(R Z7794 u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3859,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1038,Z5701,Z1038,Z1038⟩,⟨Z2135,Z6710,Z2135,Z2135⟩,⟨Z3086,(R Z7360 u83 83),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4802 u32 32) u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1301,(R Z6008 u68 68),Z1301,Z1301⟩,⟨(R u48 Z2364 48),(R Z6833 u68 68),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u127 Z3248 127),(R Z7594 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z506,Z5015,Z506,Z506⟩,⟨(R Z1521 u32 32),(R (R Z6248 u83 83) u92 92),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u49 Z2706 49),(R (R Z6977 u44 44) u92 92),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3439,(R Z7694 u116 116),Z3439,Z3439⟩⟩,⟨⟨Z695,(R (R (R Z5352 u32 32) u86 86) u96 96),Z695,Z695⟩,⟨Z1846,(R Z6492 u92 92),Z1846,Z1846⟩,⟨(R u49 Z2921 49),(R Z7116 u92 92),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3665⟩⟩,⟨⟨⟨Z152,Z3886,Z152,Z152⟩,⟨Z1096,(R (R Z5742 u32 32) u96 96),Z1096,Z1096⟩,⟨(R (R u106 Z2188 106) u110 110),(R Z6730 u68 68),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u63 Z3128 63),Z7417,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u88 Z382 88),Z4902,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1349,(R Z6054 u92 92),Z1349,Z1349⟩,⟨(R u49 Z2520 49),(R (R Z6871 u68 68) u116 116),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 Z3266 63),(R Z7630 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z562,(R (R Z5091 u32 32) u96 96),Z562,Z562⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6302 u92 92),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2753,(R Z6998 u116 116),Z2753,Z2753⟩,⟨Z3517,Z7722,Z3517,Z3517⟩⟩,⟨⟨(R u15 Z731 15),(R Z5415 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1912,Z6532,Z1912,Z1912⟩,⟨Z2965,(R Z7142 u116 116),Z2965,Z2965⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4377 u32 32) u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z5860,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2230,(R (R Z6777 u68 68) u83 83),Z2230,Z2230⟩,⟨Z3177,Z7444,Z3177,Z3177⟩⟩,⟨⟨(R u65 Z434 65),(R Z4944 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1416 u20 20) u32 32),Z6098,(R (R Z1416 u20 20) u32 32),(R (R Z1416 u20 20) u32 32)⟩,⟨(R u49 Z2544 49),(R Z6896 u44 44),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3324,(R (R Z7649 u92 92) u116 116),Z3324,Z3324⟩⟩,⟨⟨(R (R Z615 u68 68) u92 92),Z5137,(R (R Z615 u68 68) u92 92),(R (R Z615 u68 68) u92 92)⟩,⟨(R u106 (R u102 Z1749 102) 106),Z6406,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨Z2806,(R (R Z7031 u110 110) u116 116),Z2806,Z2806⟩,⟨Z3561,(R Z7745 u116 116),Z3561,Z3561⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5521 u32 32) u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1998 u40 40) u47 47),(R Z6592 u116 116),(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨(R u106 Z3003 106),(R (R Z7295 u83 83) u92 92),(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3829,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z934,Z5611,Z934,Z934⟩,⟨Z2096,(R (R Z6680 u44 44) u116 116),Z2096,Z2096⟩,⟨(R u127 Z3051 127),(R Z7343 u83 83),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u102 Z282 102),Z4733,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1282 u81 81),(R Z5970 u68 68),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2312,(R (R Z6819 u68 68) u92 92),Z2312,Z2312⟩,⟨(R Z3224 u110 110),(R (R Z7575 u92 92) u116 116),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨Z491,Z4986,Z491,Z491⟩,⟨Z1499,(R Z6156 u110 110),Z1499,Z1499⟩,⟨(R (R Z2645 u83 83) u116 116),(R Z6959 u92 92),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3395,(R (R Z7681 u44 44) u92 92),Z3395,Z3395⟩⟩,⟨⟨Z676,Z5192,Z676,Z676⟩,⟨Z1814,(R Z6472 u92 92),Z1814,Z1814⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z7103 u110 110),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3637,(R Z7840 u116 116),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3864,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1063,(R (R Z5712 u32 32) u96 96),Z1063,Z1063⟩,⟨(R u106 Z2170 106),(R Z6716 u68 68),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R Z3096 u44 44),(R (R Z7384 u83 83) u110 110),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4827 u32 32) u96 96),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u82 Z1319 82),(R (R Z6018 u68 68) u116 116),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6837 u68 68),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3252 127),Z7606,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z524 15),Z5044,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1545,(R Z6260 u83 83),Z1545,Z1545⟩,⟨(R u49 Z2717 49),(R Z6981 u92 92),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3460,Z7699,Z3460,Z3460⟩⟩,⟨⟨Z708,(R (R (R Z5365 u32 32) u86 86) u96 96),Z708,Z708⟩,⟨Z1871,Z6504,Z1871,Z1871⟩,⟨(R u49 Z2932 49),Z7122,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3680⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4049,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1100 u24 24),(R (R Z5750 u32 32) u96 96),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2205,(R Z6737 u68 68),Z2205,Z2205⟩,⟨(R u63 Z3139 63),(R Z7424 u92 92),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u104 Z394 104),Z4909,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1366,Z6062,Z1366,Z1366⟩,⟨(R u113 Z2526 113),(R (R Z6877 u44 44) u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z7634 u92 92),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨Z576,Z5102,Z576,Z576⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6316,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2771,(R Z7005 u110 110),Z2771,Z2771⟩,⟨Z3528,(R Z7726 u44 44),Z3528,Z3528⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5454 u32 32) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6548,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z2987,(R Z7160 u116 116),Z2987,Z2987⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4472 u32 32) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1235,Z5872,Z1235,Z1235⟩,⟨Z2240,(R Z6783 u68 68),Z2240,Z2240⟩,⟨Z3189,Z7451,Z3189,Z3189⟩⟩,⟨⟨(R u65 Z446 65),(R Z4951 u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1452,Z6110,Z1452,Z1452⟩,⟨(R u113 Z2572 113),Z6900,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3328,(R (R Z7656 u92 92) u110 110),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z5143 u32 32) u96 96),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z6420,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u63 Z2815 63),(R Z7035 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3578,(R (R Z7760 u44 44) u116 116),Z3578,Z3578⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z5536 u32 32) u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 Z2006 104),(R Z6612 u44 44),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u106 Z3007 106),(R Z7306 u83 83),(R u106 Z3007 106),(R u106 Z3007 106)⟩,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3799,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u48 (R u15 Z767 15) 48),Z5550,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z2029,(R Z6656 u44 44),Z2029,Z2029⟩,⟨Z3018,(R Z7331 u83 83),Z3018,Z3018⟩⟩,⟨⟨Z247,(R (R Z4523 u32 32) u96 96),Z247,Z247⟩,⟨Z1256,Z5930,Z1256,Z1256⟩,⟨Z2276,(R Z6792 u68 68),Z2276,Z2276⟩,⟨Z3197,(R (R Z7480 u44 44) u116 116),Z3197,Z3197⟩⟩,⟨⟨Z455,Z4967,Z455,Z455⟩,⟨Z1478,(R Z6124 u92 92),Z1478,Z1478⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z6923 u83 83),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3355,(R (R Z7663 u92 92) u110 110),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z645 79),Z5155,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1789,(R Z6438 u116 116),Z1789,Z1789⟩,⟨(R u127 Z2837 127),(R Z7058 u83 83),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3591,(R Z7766 u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3842,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z940 u20 20),(R (R Z5655 u32 32) u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2107 u42 42),(R (R Z6692 u110 110) u116 116),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3063 127),(R (R Z7350 u83 83) u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z300,(R (R Z4757 u32 32) u96 96),Z300,Z300⟩,⟨Z1288,(R (R Z5984 u68 68) u92 92),Z1288,Z1288⟩,⟨(R Z2343 u110 110),(R (R (R Z6825 u68 68) u92 92) u110 110),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R Z3229 u110 110),(R Z7584 u110 110),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨(R u106 Z498 106),(R (R Z5004 u32 32) u96 96),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1508,Z6166,Z1508,Z1508⟩,⟨Z2661,(R Z6968 u116 116),Z2661,Z2661⟩,⟨Z3417,(R (R Z7686 u92 92) u116 116),Z3417,Z3417⟩⟩,⟨⟨Z688,(R Z5326 u86 86),Z688,Z688⟩,⟨Z1822,(R (R Z6480 u92 92) u110 110),Z1822,Z1822⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z7108 u92 92),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3649,(R (R Z7846 u44 44) u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3878,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1071 u81 81) u86 86),(R (R Z5727 u32 32) u96 96),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R u106 Z2178 106),(R Z6722 u68 68),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R (R Z3119 u92 92) u116 116),(R (R (R Z7392 u83 83) u110 110) u116 116),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨Z353,(R (R Z4854 u32 32) u96 96),Z353,Z353⟩,⟨Z1324,(R Z6028 u68 68),Z1324,Z1324⟩,⟨(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),(R Z6846 u68 68),(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48)⟩,⟨(R u127 Z3257 127),Z7622,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z544 79),Z5054,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1551 u86 86),(R (R Z6282 u83 83) u116 116),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u113 Z2732 113),(R Z6989 u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3467,(R Z7709 u116 116),Z3467,Z3467⟩⟩,⟨⟨(R Z719 u110 110),(R (R (R Z5372 u32 32) u86 86) u96 96),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R Z1894 u38 38),(R Z6520 u110 110),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2947 113),Z7127,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3697⟩⟩,⟨⟨⟨Z194,(R (R Z4148 u32 32) u96 96),Z194,Z194⟩,⟨(R Z1153 u24 24),Z5782,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2217,(R Z6746 u68 68),Z2217,Z2217⟩,⟨(R u127 Z3154 127),(R (R Z7431 u92 92) u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z411 1),Z4918,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1390 u92 92),(R Z6084 u44 44),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u113 Z2532 113),(R (R Z6882 u68 68) u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3317,(R (R Z7640 u92 92) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R Z590 u44 44),Z5115,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6336 u110 110),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2779 u38 38),Z7015,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3540,(R Z7731 u116 116),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5462 u32 32) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6562,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z2992,(R Z7166 u44 44),Z2992,Z2992⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3814,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z810 u96 96) u112 112),(R (R Z5598 u32 32) u96 96),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨(R u104 Z2062 104),Z6666,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u63 Z3025 63),(R (R Z7335 u83 83) u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z259,(R (R Z4541 u32 32) u96 96),Z259,Z259⟩,⟨Z1262,Z5946,Z1262,Z1262⟩,⟨Z2288,(R Z6809 u68 68),Z2288,Z2288⟩,⟨Z3208,Z7488,Z3208,Z3208⟩⟩,⟨⟨(R Z482 u42 42),Z4974,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1482,Z6132,Z1482,Z1482⟩,⟨(R u49 Z2597 49),(R (R Z6929 u83 83) u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3375,(R (R Z7674 u92 92) u110 110),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z656 79),Z5178,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1799,(R Z6450 u92 92),Z1799,Z1799⟩,⟨(R u127 Z2850 127),(R Z7066 u83 83),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3596,(R Z7789 u44 44),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3849,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1025,(R (R Z5662 u32 32) u96 96),Z1025,Z1025⟩,⟨(R u106 Z2113 106),(R Z6704 u116 116),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3075,(R (R Z7357 u44 44) u83 83),Z3075,Z3075⟩⟩,⟨⟨(R u15 Z309 15),(R Z4791 u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1295,(R Z5992 u68 68),Z1295,Z1295⟩,⟨(R u48 Z2351 48),(R Z6829 u68 68),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u63 Z3238 63),Z7588,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z502,(R (R Z5010 u32 32) u96 96),Z502,Z502⟩,⟨Z1518,(R Z6242 u83 83),Z1518,Z1518⟩,⟨(R Z2671 u20 20),(R Z6973 u92 92),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3434,Z7691,Z3434,Z3434⟩⟩,⟨⟨Z692,(R Z5346 u86 86),Z692,Z692⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z6488 u92 92),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨Z2912,(R (R Z7113 u44 44) u92 92),Z2912,Z2912⟩,⟨Z3660,(R (R Z7850 u110 110) u116 116),Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z146,Z3883,Z146,Z146⟩,⟨Z1084,(R (R Z5738 u32 32) u96 96),Z1084,Z1084⟩,⟨(R (R u106 Z2185 106) u110 110),(R (R Z6727 u68 68) u110 110),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R (R Z3123 u92 92) u116 116),(R Z7397 u83 83),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4866,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1337 u92 92),(R Z6040 u83 83),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u49 Z2514 49),(R Z6854 u68 68),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3263 127),(R Z7626 u44 44),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z5078 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6290 u83 83),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2744 113),Z6993,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3503,(R Z7719 u110 110),Z3503,Z3503⟩⟩,⟨⟨(R Z723 u110 110),(R Z5406 u86 86),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u102 Z1905 102),Z6526,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2956 113),(R Z7134 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3706⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R (R Z4271 u32 32) u86 86) u96 96),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u88 Z1159 88),Z5827,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2224,(R (R Z6771 u68 68) u83 83),Z2224,Z2224⟩,⟨(R u127 Z3165 127),(R Z7439 u44 44),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4939 u86 86),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1404,(R Z6092 u116 116),Z1404,Z1404⟩,⟨Z2541,Z6891,Z2541,Z2541⟩,⟨Z3321,(R Z7644 u92 92),Z3321,Z3321⟩⟩,⟨⟨(R (R Z612 u68 68) u92 92),(R (R Z5127 u32 32) u96 96),(R (R Z612 u68 68) u92 92),(R (R Z612 u68 68) u92 92)⟩,⟨(R Z1735 u38 38),Z6348,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u102 Z2793 102),(R (R Z7028 u44 44) u116 116),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3555,(R Z7737 u110 110),Z3555,Z3555⟩⟩,⟨⟨(R u79 Z751 79),Z5486,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1977,Z6572,Z1977,Z1977⟩,⟨Z2998,(R Z7170 u116 116),Z2998,Z2998⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 (R u82 Z904 82) 84),(R (R Z5605 u32 32) u96 96),(R u84 (R u82 Z904 82) 84),(R u84 (R u82 Z904 82) 84)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R (R Z6674 u44 44) u110 110),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u127 Z3045 127),(R (R (R Z7340 u83 83) u92 92) u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4552 u32 32) u96 96),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1268,(R Z5960 u68 68),Z1268,Z1268⟩,⟨Z2302,(R Z6816 u68 68),Z2302,Z2302⟩,⟨Z3216,(R Z7572 u92 92),Z3216,Z3216⟩⟩,⟨⟨Z486,Z4979,Z486,Z486⟩,⟨Z1495,Z6148,Z1495,Z1495⟩,⟨(R u49 Z2610 49),Z6936,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3392,(R (R (R Z7678 u44 44) u92 92) u110 110),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z660 79),Z5186,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1810,(R Z6460 u92 92),Z1810,Z1810⟩,⟨Z2860,(R Z7095 u92 92),Z2860,Z2860⟩,⟨Z3632,(R Z7795 u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3860,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1046,Z5707,Z1046,Z1046⟩,⟨(R u106 Z2164 106),Z6712,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R Z3092 u44 44),(R Z7361 u83 83),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z328 79),Z4803,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1304,(R (R Z6010 u44 44) u68 68),Z1304,Z1304⟩,⟨(R (R Z2373 u38 38) u42 42),(R (R Z6834 u44 44) u68 68),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u127 Z3249 127),Z7595,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z512,Z5020,Z512,Z512⟩,⟨Z1532,(R Z6250 u83 83),Z1532,Z1532⟩,⟨(R u49 Z2707 49),(R (R Z6978 u92 92) u110 110),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3452,Z7695,Z3452,Z3452⟩⟩,⟨⟨Z702,(R Z5353 u86 86),Z702,Z702⟩,⟨(R u104 Z1849 104),Z6494,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u49 Z2927 49),(R Z7117 u92 92),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3666⟩⟩,⟨⟨⟨Z154,(R (R Z4005 u32 32) u96 96),Z154,Z154⟩,⟨(R (R Z1097 u18 18) u24 24),(R (R Z5744 u32 32) u96 96),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨Z2189,(R Z6733 u68 68),Z2189,Z2189⟩,⟨(R u63 Z3136 63),(R Z7420 u116 116),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u104 Z383 104),Z4903,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1355,(R Z6056 u92 92),Z1355,Z1355⟩,⟨(R u49 Z2522 49),(R Z6873 u68 68),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z7631 u116 116),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨Z565,Z5092,Z565,Z565⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6304 u92 92),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2757,Z6999,Z2757,Z2757⟩,⟨Z3521,(R (R Z7723 u44 44) u110 110),Z3521,Z3521⟩⟩,⟨⟨(R u15 Z732 15),(R Z5417 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1923,Z6538,Z1923,Z1923⟩,⟨Z2966,Z7143,Z2966,Z2966⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4380 u32 32) u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z5862,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2235,(R (R Z6778 u68 68) u83 83),Z2235,Z2235⟩,⟨Z3182,Z7445,Z3182,Z3182⟩⟩,⟨⟨(R u65 Z437 65),(R Z4946 u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1418 u20 20),Z6100,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u49 Z2546 49),(R Z6897 u110 110),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3325,(R Z7650 u92 92),Z3325,Z3325⟩⟩,⟨⟨(R (R Z616 u68 68) u92 92),(R (R Z5138 u32 32) u96 96),(R (R Z616 u68 68) u92 92),(R (R Z616 u68 68) u92 92)⟩,⟨(R u106 Z1752 106),Z6408,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u63 Z2808 63),(R Z7032 u110 110),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3564,Z7746,Z3564,Z3564⟩⟩,⟨⟨(R u79 Z755 79),Z5531,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z2001 u40 40) u47 47),Z6596,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨Z3004,(R Z7296 u83 83),Z3004,Z3004⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3830,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z935,Z5616,Z935,Z935⟩,⟨Z2099,(R Z6682 u44 44),Z2099,Z2099⟩,⟨(R u127 Z3056 127),(R Z7344 u83 83),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z284,(R (R Z4740 u32 32) u96 96),Z284,Z284⟩,⟨(R Z1283 u81 81),(R Z5978 u68 68),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R Z2318 u47 47),(R (R Z6820 u68 68) u92 92),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3225,(R Z7576 u92 92),Z3225,Z3225⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z4991 u32 32) u96 96),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1500,(R Z6158 u116 116),Z1500,Z1500⟩,⟨Z2652,Z6960,Z2652,Z2652⟩,⟨Z3399,(R (R (R Z7682 u92 92) u110 110) u116 116),Z3399,Z3399⟩⟩,⟨⟨Z680,(R (R (R Z5316 u32 32) u86 86) u96 96),Z680,Z680⟩,⟨Z1815,(R (R Z6473 u44 44) u92 92),Z1815,Z1815⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7104 u116 116),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3639,Z7842,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3866,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1064,(R (R Z5714 u32 32) u96 96),Z1064,Z1064⟩,⟨(R u106 Z2171 106),(R Z6718 u68 68),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z3097 u44 44),(R Z7387 u83 83),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4838 u32 32) u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1320,(R (R Z6020 u68 68) u116 116),Z1320,Z1320⟩,⟨(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48),(R Z6838 u68 68),(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48)⟩,⟨(R u127 Z3253 127),(R Z7609 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z525 15),Z5046,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R (R Z1547 u86 86) u96 96),(R Z6264 u83 83),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u49 Z2718 49),Z6982,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3462,(R Z7700 u44 44),Z3462,Z3462⟩⟩,⟨⟨Z709,(R (R (R Z5367 u32 32) u86 86) u96 96),Z709,Z709⟩,⟨Z1885,Z6510,Z1885,Z1885⟩,⟨Z2935,(R Z7123 u44 44),Z2935,Z2935⟩,Z3683⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4051,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1102 u18 18) u24 24),(R (R Z5751 u32 32) u96 96),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R (R Z2210 u44 44) u47 47),(R Z6738 u68 68),(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨(R u63 Z3140 63),(R Z7426 u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R (R Z4910 u32 32) u96 96),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1367,Z6064,Z1367,Z1367⟩,⟨(R u113 Z2527 113),(R (R (R Z6878 u68 68) u110 110) u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3291 127),(R Z7635 u92 92),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z579,Z5103,Z579,Z579⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6326,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2774 u38 38),(R Z7006 u116 116),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3533,(R (R Z7727 u110 110) u116 116),Z3533,Z3533⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5456 u32 32) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1956 102),(R Z6552 u44 44),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R Z2988 u42 42),Z7162,(R Z2988 u42 42),(R Z2988 u42 42)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4513 u32 32) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1236,Z5882,Z1236,Z1236⟩,⟨Z2241,(R Z6784 u68 68),Z2241,Z2241⟩,⟨Z3191,Z7452,Z3191,Z3191⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4955 u32 32) u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1465,Z6112,Z1465,Z1465⟩,⟨(R u113 Z2573 113),(R Z6919 u83 83),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3335,(R (R Z7657 u92 92) u116 116),Z3335,Z3335⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5145 u32 32) u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1765,Z6428,Z1765,Z1765⟩,⟨(R u63 Z2820 63),Z7036,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3581,(R Z7761 u44 44),Z3581,Z3581⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5537 u32 32) u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 Z2007 104),(R Z6616 u110 110),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u106 Z3008 106),(R (R Z7320 u83 83) u92 92),(R u106 Z3008 106),(R u106 Z3008 106)⟩,Z3793⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32065 ok32065)
