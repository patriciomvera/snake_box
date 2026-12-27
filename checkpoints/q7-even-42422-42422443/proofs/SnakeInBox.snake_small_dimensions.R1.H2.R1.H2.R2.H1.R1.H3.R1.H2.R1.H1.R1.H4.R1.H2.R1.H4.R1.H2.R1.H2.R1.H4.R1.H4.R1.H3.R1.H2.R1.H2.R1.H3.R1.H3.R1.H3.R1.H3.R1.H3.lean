import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s39992 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17248821441) (lf 13959299120) (lf 57349)) (node (lf 1564823) (lf 123156577935456) (lf 1564823) (lf 1564823)) (node (lf 96718788228421268288176160) (lf 1135009371954053178) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7047274535) (lf 15571083368) (lf 7047274535) (lf 7047274535))) (node (node (lf 11342520453) (lf 3211569) (lf 936849884811231288) (lf 11342520453)) (node (lf 128105521160357) (lf 927847087293972544) (lf 128105521160357) (lf 128105521160357)) (node (lf 14765605004) (lf 9150666020136072118318) (lf 14765605004) (lf 14765605004)) (node (lf 16040943823) (lf 7674692288364302270476) (lf 16040943823) (lf 16040943823))) (node (node (lf 44531361882121) (lf 3408225) (lf 9003056057440805912656) (lf 44531361882121)) (node (lf 133603213631667) (lf 783718703803252752) (lf 133603213631667) (lf 133603213631667)) (node (lf 16443482261) (lf 9150666047623862812768) (lf 16443482261) (lf 16443482261)) (node (lf 7986896983) (lf 990873288056700948) (lf 7986896983) (lf 7986896983))) (node (node (lf 101165808402568) (lf 878297594512916496) (lf 101165808402568) (lf 101165808402568)) (node (lf 12416639145) (lf 1080956280015552540) (lf 12416639145) (lf 12416639145)) (node (lf 16980386013) (lf 12819185706) (lf 16980386013) (lf 16980386013)) (node (lf 68726792364093) (lf 891803990382477350) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1335435) (lf 3293449) (lf 7748461271151486107698) (lf 1335435)) (node (lf 1319057) (lf 837765192699297838) (lf 1319057) (lf 1319057)) (node (lf 1630279) (lf 1117010366607327318) (lf 1630279) (lf 1630279)) (node (lf 66528037642341) (lf 6051198663690790535176) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11476787339) (lf 3506491) (lf 127555966140476) (lf 11476787339)) (node (lf 11745452171) (lf 981897979403911246) (lf 11745452171) (lf 11745452171)) (node (lf 8781650092566125297862) (lf 9150666024534118629430) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 111225898279995991730552880) (lf 7674584206371291693076) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 5570207763) (lf 3342697) (lf 5570207763) (lf 5570207763)) (node (lf 7852154917) (lf 8043564121643404345360) (lf 7852154917) (lf 7852154917)) (node (lf 103367511432038939215151126) (lf 1004400582834143244) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528440295481) (lf 936838887815643172) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14698111115) (lf 1008913528579162128) (lf 14698111115) (lf 14698111115)) (node (lf 94905178124558541550600218) (lf 8855256896282189807644) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1843297) (lf 127550328922160) (lf 1843297) (lf 1843297)) (node (lf 1139548161054572732) (lf 11140956198) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 11074117765) (lf 3326229) (lf 11946262578) (lf 11074117765)) (node (lf 1315106069256880132) (lf 1116988376039227438) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 15638077577) (lf 9150404811357684154414) (lf 15638077577) (lf 15638077577)) (node (lf 16175145129) (lf 103363220307976) (lf 16175145129) (lf 16175145129))) (node (node (lf 10537246859) (lf 3195211) (lf 127556637229126) (lf 10537246859)) (node (lf 12617810060) (lf 1135024766928781398) (lf 12617810060) (lf 12617810060)) (node (lf 16174948559) (lf 8265069192104676802624) (lf 16174948559) (lf 16174948559)) (node (lf 7718199347) (lf 81371108605972) (lf 7718199347) (lf 7718199347))) (node (node (lf 1243008891726479364) (lf 3408249) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1499191) (lf 8855274904083629555728) (lf 1499191) (lf 1499191)) (node (lf 67626072694859) (lf 860290892853379092) (lf 67626072694859) (lf 67626072694859)) (node (lf 141303956283577) (lf 101166076067876) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 121508719730843) (lf 837759151358033948) (lf 121508719730843) (lf 121508719730843)) (node (lf 4094124061) (lf 8855419025868775440412) (lf 4094124061) (lf 4094124061)) (node (lf 942183) (lf 12819300408) (lf 942183) (lf 942183)) (node (lf 2105535) (lf 111062083518506) (lf 2105535) (lf 2105535)))) (node (node (node (lf 11208417415) (lf 3326245) (lf 846777890921480248) (lf 11208417415)) (node (lf 127005875314855) (lf 1116992774085738550) (lf 127005875314855) (lf 127005875314855)) (node (lf 15772377291) (lf 9298023799943902789678) (lf 15772377291) (lf 15772377291)) (node (lf 68727060930667) (lf 9002677717688710758412) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 3154239495) (lf 3342675) (lf 134154512400466) (lf 3154239495)) (node (lf 8781505959233624260750) (lf 1117024662070427760) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12470512451469747699730) (lf 8265123242996786741326) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8389599349) (lf 846758099712180244) (lf 8389599349) (lf 8389599349))) (node (node (lf 12282159251) (lf 3441023) (lf 12282159251) (lf 12282159251)) (node (lf 100617327796375) (lf 8855419019271705673744) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332555816989) (lf 14966620196) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599027) (lf 134151425392676) (lf 16980599027) (lf 16980599027))) (node (node (lf 221207) (lf 95668786282531) (lf 221207) (lf 221207)) (node (lf 16980091037) (lf 1116988376374771758) (lf 16980091037) (lf 16980091037)) (node (lf 1990851) (lf 13288333382) (lf 1990851) (lf 1990851)) (node (lf 8658067521) (lf 1098976173398310960) (lf 8658067521) (lf 8658067521))))) (node (node (node (node (lf 155655) (lf 3195139) (lf 15570108464) (lf 155655)) (node (lf 8191210140627507527822) (lf 131954482937968) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 869299194305118368) (lf 1008911880922333248) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16040927463) (lf 16376127604) (lf 16040927463) (lf 16040927463))) (node (node (lf 1384585) (lf 3391797) (lf 1098979471933505592) (lf 1384585)) (node (lf 1044936279962468516) (lf 981890282822516800) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 61028197556295) (lf 8855274924974350483510) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040714415) (lf 114358605185036) (lf 16040714415) (lf 16040714415))) (node (node (lf 82209907356971112272592904) (lf 3514795) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1089973376620322978) (lf 927833891879370768) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 134155184259220) (lf 1004400582565707784) (lf 134155184259220) (lf 134155184259220)) (node (lf 16712130803) (lf 8560280123490093989908) (lf 16712130803) (lf 16712130803))) (node (node (lf 1946378251) (lf 878304191582781456) (lf 1946378251) (lf 1946378251)) (node (lf 136902151184553) (lf 6862972507520915324956) (lf 136902151184553) (lf 136902151184553)) (node (lf 1810589) (lf 122606955888682) (lf 1810589) (lf 1810589)) (node (lf 114852675792889672121417788) (lf 6936804525309719674918) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 7158066364012550996100) (lf 3244301) (lf 103366038880306) (lf 7158066364012550996100)) (node (lf 15100813457) (lf 878307492130979886) (lf 15100813457) (lf 15100813457)) (node (lf 12027736546106338197510) (lf 1117012565630582874) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1621361844068098150) (lf 738665108900970504) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 13624500363) (lf 3408193) (lf 8117477222917199183932) (lf 13624500363)) (node (lf 15771984011) (lf 1080977171206242382) (lf 15771984011) (lf 15771984011)) (node (lf 8781650092016033906830) (lf 8855301948771138011194) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140753663541480) (lf 747678905225494548) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 10403094675) (lf 3309933) (lf 10403094675) (lf 10403094675)) (node (lf 7852236857) (lf 9297942718657935556624) (lf 7852236857) (lf 7852236857)) (node (lf 999917328870719638) (lf 9396019212) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 66528305946681) (lf 1044925280483147812) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 15944730714125) (lf 1116999919636250640) (lf 15944730714125) (lf 15944730714125)) (node (lf 102816351084699) (lf 9150422815860589019164) (lf 102816351084699) (lf 102816351084699)) (node (lf 106390194929471084095537184) (lf 1004403883919212594) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1056863) (lf 1044926380263669798) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1543577607) (lf 3490077) (lf 8117477217419641045042) (lf 1543577607)) (node (lf 1026913085091496068) (lf 878304194132918326) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15570878600) (lf 7896044228741662457902) (lf 15570878600) (lf 15570878600)) (node (lf 7449976939) (lf 9127526408) (lf 7449976939) (lf 7449976939))) (node (node (lf 1187981) (lf 3342667) (lf 13556711498) (lf 1187981)) (node (lf 91277957943850287122169894) (lf 1080983770423492698) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14027448465) (lf 8855401031261475225664) (lf 14027448465) (lf 14027448465)) (node (lf 16443662547) (lf 97866467393556) (lf 16443662547) (lf 16443662547))) (node (node (lf 10537312389) (lf 3539321) (lf 10537312389) (lf 10537312389)) (node (lf 65424767508519) (lf 7896071233846752313360) (lf 65424767508519) (lf 65424767508519)) (node (lf 104576584825608357357895706) (lf 14966489108) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445854497302812360888) (lf 846766895805202468) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 121506572181645) (lf 927831143905607708) (lf 121506572181645) (lf 121506572181645)) (node (lf 8389140541) (lf 9298167905236374257692) (lf 8389140541) (lf 8389140541)) (node (lf 1892581) (lf 122607895412792) (lf 1892581) (lf 1892581)) (node (lf 2056383) (lf 127554758180906) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1122313) (lf 3309863) (lf 9002857885863061717048) (lf 1122313)) (node (lf 6715398561535624495238) (lf 864793393975787578) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 120410416439435) (lf 8855364992568851546158) (lf 120410416439435) (lf 120410416439435)) (node (lf 1639378441600868458) (lf 828739301008605196) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 13892722831) (lf 3539287) (lf 16375513176) (lf 13892722831)) (node (lf 62126769446929) (lf 1135043458626453624) (lf 62126769446929) (lf 62126769446929)) (node (lf 14430134419) (lf 9150666037728258162766) (lf 14430134419) (lf 14430134419)) (node (lf 139104933028083) (lf 108861583835156) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14429905047) (lf 89619861889040) (lf 14429905047) (lf 14429905047)) (node (lf 9076653869361651925142) (lf 9298167898639304491024) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101305051) (lf 1004406082137194534) (lf 15101305051) (lf 15101305051)) (node (lf 16846315739) (lf 936838889694953508) (lf 16846315739) (lf 16846315739))) (node (node (lf 778263) (lf 100066833752118) (lf 778263) (lf 778263)) (node (lf 516151) (lf 927841590071377974) (lf 516151) (lf 516151)) (node (lf 7852597349) (lf 14966931530) (lf 7852597349) (lf 7852597349)) (node (lf 8657969249) (lf 101160975794224) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 127550328864816) (lf 1138821)) (node (lf 6509830173) (lf 136352529449080) (lf 6509830173) (lf 6509830173)) (node (lf 1153027620231119008) (lf 963883581229940814) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040911047) (lf 122610311200856) (lf 16040911047) (lf 16040911047))) (node (node (lf 2885787659) (lf 3408183) (lf 9003056044246666379320) (lf 2885787659)) (node (lf 1044936279962452104) (lf 1008913531800387648) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 100949364644900102929465358) (lf 8855301946572114755638) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856946225) (lf 9002947933666353479692) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 720655664502898824) (lf 3228003) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 4094107699) (lf 1080956279210246160) (lf 4094107699) (lf 4094107699)) (node (lf 65426915254355) (lf 9127583752) (lf 65426915254355) (lf 65426915254355)) (node (lf 16577880279) (lf 6567788577942053109796) (lf 16577880279) (lf 16577880279))) (node (node (lf 6107389979) (lf 878307490117713936) (lf 6107389979) (lf 6107389979)) (node (lf 1531963) (lf 8043564128240474112028) (lf 1531963) (lf 1531963)) (node (lf 794719) (lf 122608163455024) (lf 794719) (lf 794719)) (node (lf 139105067049149) (lf 103365233573926) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 2483101701) (lf 3375377) (lf 8560136024794692288562) (lf 2483101701)) (node (lf 319523) (lf 963877534318641198) (lf 319523) (lf 319523)) (node (lf 13893165191) (lf 1135030262674980960) (lf 13893165191) (lf 13893165191)) (node (lf 136904835915945) (lf 828737101985349640) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 15944059559941) (lf 3522881) (lf 1044938474623008828) (lf 15944059559941)) (node (lf 11476967565) (lf 1135020366734786638) (lf 11476967565) (lf 11476967565)) (node (lf 62127843434513) (lf 8265123232001670463546) (lf 62127843434513) (lf 62127843434513)) (node (lf 140753663492304) (lf 801722100888240148) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 14161207443) (lf 3457393) (lf 14161207443) (lf 14161207443)) (node (lf 4093943829) (lf 8264961079325340647440) (lf 4093943829) (lf 4093943829)) (node (lf 66526963769431) (lf 122604942622732) (lf 66526963769431) (lf 66526963769431)) (node (lf 113643749955258445950812216) (lf 97867541135396) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 51131384569877) (lf 1135014318145765392) (lf 51131384569877) (lf 51131384569877)) (node (lf 9224227824150620029098) (lf 8043645193033766928412) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1153045214564942032) (lf 14966734898) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 1007679) (lf 97867943788586) (lf 1007679) (lf 1007679)))) (node (node (node (lf 4764917767) (lf 3473695) (lf 1044932977064869938) (lf 4764917767)) (node (lf 10846928735012479320070) (lf 927848737836482614) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 50033081278475) (lf 9150422825756193669166) (lf 50033081278475) (lf 50033081278475)) (node (lf 8255266859) (lf 9002947931467330224136) (lf 8255266859) (lf 8255266859))) (node (node (lf 1286285) (lf 3490127) (lf 115462680232016) (lf 1286285)) (node (lf 96218744414351) (lf 1080987066810892384) (lf 96218744414351) (lf 96218744414351)) (node (lf 1974481) (lf 9298140903429819285568) (lf 1974481) (lf 1974481)) (node (lf 16846315731) (lf 801722103438393364) (lf 16846315731) (lf 16846315731))) (node (node (lf 1237015) (lf 3391869) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855654) (lf 9150449830861283524624) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 120410684874907) (lf 1044940126843371540) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153058410180968632) (lf 108862657576996) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 8117288054694580748428) (lf 981891931620196380) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115557187741) (lf 819750800967778350) (lf 106115557187741) (lf 106115557187741)) (node (lf 1876131) (lf 14966816828) (lf 1876131) (lf 1876131)) (node (lf 1958111) (lf 1044928579286925354) (lf 1958111) (lf 1958111)))) (node (node (node (lf 145136138895364) (lf 3244331) (lf 115461069619256) (lf 145136138895364)) (node (lf 8486322024707295297670) (lf 963877535123947578) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14832771275) (lf 9298122879135705120814) (lf 14832771275) (lf 14832771275)) (node (lf 7584211047) (lf 76973062094860) (lf 7584211047) (lf 7584211047))) (node (node (lf 13892706439) (lf 3342681) (lf 15570141288) (lf 13892706439)) (node (lf 1369155863667154960) (lf 6862891436130552741904) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 133605361377491) (lf 9150593984532266614870) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980582645) (lf 9932832788) (lf 16980582645) (lf 16980582645))) (node (node (lf 10805747849) (lf 123156241842243) (lf 10805747849) (lf 10805747849)) (node (lf 4362543159) (lf 783718704608559132) (lf 4362543159) (lf 4362543159)) (node (lf 16980353243) (lf 1004423674323501094) (lf 16980353243) (lf 16980353243)) (node (lf 16846119099) (lf 1098968476817227812) (lf 16846119099) (lf 16846119099))) (node (node (lf 1319055) (lf 105564391079971) (lf 1319055) (lf 1319055)) (node (lf 1564855) (lf 1116992774421282870) (lf 1564855) (lf 1564855)) (node (lf 7852564517) (lf 14966997074) (lf 7852564517) (lf 7852564517)) (node (lf 17249050865) (lf 12616958000) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 1204359) (lf 3178761) (lf 1099005860212703280) (lf 1204359)) (node (lf 1319069) (lf 138551552704636) (lf 1319069) (lf 1319069)) (node (lf 680003) (lf 1135020367070330958) (lf 680003) (lf 680003)) (node (lf 15503777959) (lf 134155384815724) (lf 15503777959) (lf 15503777959))) (node (node (lf 9597722763) (lf 3277113) (lf 114361826410556) (lf 9597722763)) (node (lf 10994736881380318601250) (lf 1116999922857476160) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 131405666967751) (lf 8265123229802647207990) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129454063665) (lf 6567779561946705330196) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 936836693155217544) (lf 3211625) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 4094058533) (lf 6862972500923845558288) (lf 4094058533) (lf 4094058533)) (node (lf 65426915254295) (lf 1004384090159480844) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577650871) (lf 801730896981262372) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698127515) (lf 963877532305375248) (lf 14698127515) (lf 14698127515)) (node (lf 67623924883483) (lf 9297942725255005323292) (lf 67623924883483) (lf 67623924883483)) (node (lf 1843423) (lf 122609103093808) (lf 1843423) (lf 1843423)) (node (lf 139104664395965) (lf 114360350015526) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 9463472261) (lf 3522833) (lf 114361155321906) (lf 9463472261)) (node (lf 1368227) (lf 1008901980485607470) (lf 1368227) (lf 1368227)) (node (lf 8486466157489704943750) (lf 6863008546213539004462) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835899561) (lf 9002812823478508863496) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1206980094371930122) (lf 3260743) (lf 9003056046445689634876) (lf 1206980094371930122)) (node (lf 12617859236) (lf 1008923977362178134) (lf 12617859236) (lf 12617859236)) (node (lf 1513271052884099088) (lf 9298167921729048674362) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 7852679251) (lf 936830091722620948) (lf 7852679251) (lf 7852679251))) (node (node (lf 7748434236364146507923) (lf 3424627) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11363464596172407341076) (lf 7084387473004291375120) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 1794139) (lf 105013292957716) (lf 1794139) (lf 1794139)) (node (lf 136905775554793) (lf 801730899531415588) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 85837127663781805736280076) (lf 107213659275292) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1548349) (lf 9298023790048298139676) (lf 1548349) (lf 1548349)) (node (lf 1153045214564843680) (lf 1004423675128807474) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 2105595) (lf 9002839863767970807850) (lf 2105595) (lf 2105595)))) (node (node (node (lf 11208302727) (lf 3195173) (lf 990889781804892210) (lf 11208302727)) (node (lf 100617059377319) (lf 1008906383028650038) (lf 100617059377319) (lf 100617059377319)) (node (lf 12175328519691862294538) (lf 8043645202929371578414) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16846250187) (lf 666609713886167052) (lf 16846250187) (lf 16846250187))) (node (node (lf 3154255887) (lf 3293521) (lf 13959528528) (lf 3154255887)) (node (lf 855780147877691534) (lf 1135030262339436640) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16174948497) (lf 9150666030031676768320) (lf 16174948497) (lf 16174948497)) (node (lf 2007157) (lf 6936804515414115024916) (lf 2007157) (lf 2007157))) (node (node (lf 1237139) (lf 3539325) (lf 1237139) (lf 1237139)) (node (lf 101717107957911) (lf 9298086833846011674640) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029609626) (lf 1004403882979688484) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389615675) (lf 11006574628) (lf 8389615675) (lf 8389615675))) (node (node (lf 8117414157133615890572) (lf 1080971123422527516) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 139100906021021) (lf 963865989043896366) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892515) (lf 1004423675799896124) (lf 1892515) (lf 1892515)) (node (lf 2105473) (lf 936846584397054000) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1122439) (lf 3440943) (lf 12348915768) (lf 1122439)) (node (lf 101716168335497) (lf 1080966176089964602) (lf 101716168335497) (lf 101716168335497)) (node (lf 14765654218) (lf 9298140893534214635566) (lf 14765654218) (lf 14765654218)) (node (lf 16175194347) (lf 7674674273965792755724) (lf 16175194347) (lf 16175194347))) (node (node (lf 9346855575561) (lf 3539291) (lf 1098987168514900038) (lf 9346855575561)) (node (lf 3959840787) (lf 8264843985735028801552) (lf 3959840787) (lf 3959840787)) (node (lf 8929206034056095482002) (lf 8855446081551400173658) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2023543) (lf 909808495837659156) (lf 2023543) (lf 2023543))) (node (node (lf 828750302433935496) (lf 878287698908119056) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1405189058732695606) (lf 927833892684677148) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 139103053766813) (lf 1004400584847409194) (lf 139103053766813) (lf 139103053766813)) (node (lf 68727732019293) (lf 93469628776486) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1269903) (lf 113262785265742) (lf 1269903) (lf 1269903)) (node (lf 70922862534705) (lf 981886984623177786) (lf 70922862534705) (lf 70922862534705)) (node (lf 134155989721252) (lf 14967079004) (lf 134155989721252) (lf 134155989721252)) (node (lf 17249018081) (lf 103361341259824) (lf 17249018081) (lf 17249018081)))))) (node (node (node (node (node (lf 90117) (lf 9482761497348356702400) (lf 14093533232) (lf 90117)) (node (lf 1826967) (lf 123156577386563) (lf 1826967) (lf 1826967)) (node (lf 96718788228421268019740704) (lf 927847087629516864) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7986798663) (lf 1564780) (lf 7986798663) (lf 7986798663))) (node (node (lf 11342585993) (lf 3244337) (lf 9002947957855609290808) (lf 11342585993)) (node (lf 128104447385737) (lf 927848738507571264) (lf 128104447385737) (lf 128104447385737)) (node (lf 14765654156) (lf 9298239972726016966702) (lf 14765654156) (lf 14765654156)) (node (lf 16040943791) (lf 846753701665669132) (lf 16040943791) (lf 16040943791))) (node (node (lf 44533509398541) (lf 3440993) (lf 990907372917162066) (lf 44533509398541)) (node (lf 133602945163411) (lf 819747500822282256) (lf 133602945163411) (lf 133602945163411)) (node (lf 16376365266) (lf 9298240000213807661152) (lf 16376365266) (lf 16376365266)) (node (lf 7986896951) (lf 1044916484390453268) (lf 7986896951) (lf 7986896951))) (node (node (lf 101165808386184) (lf 819744752043212816) (lf 101165808386184) (lf 101165808386184)) (node (lf 136901614297257) (lf 1116985077034582044) (lf 136901614297257) (lf 136901614297257)) (node (lf 15101304989) (lf 11409285162) (lf 15101304989) (lf 15101304989)) (node (lf 114852675792889672658419804) (lf 936839987327270950) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1597579) (lf 3326217) (lf 828760193877082162) (lf 1597579)) (node (lf 1581217) (lf 864786790262095907) (lf 1581217) (lf 1581217)) (node (lf 56630687948871) (lf 1135024765116842070) (lf 56630687948871) (lf 56630687948871)) (node (lf 13282196226605860044900) (lf 6567707497755597504520) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 13624270987) (lf 3522875) (lf 12617351228) (lf 13624270987)) (node (lf 15772016811) (lf 981897981551394894) (lf 15772016811) (lf 15772016811)) (node (lf 8191291231262545068174) (lf 9298239977124063477814) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507192074449) (lf 738671708655091732) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3422740499) (lf 3178861) (lf 3422740499) (lf 3422740499)) (node (lf 7852154901) (lf 8264925050528321617936) (lf 7852154901) (lf 7852154901)) (node (lf 103367511432038939215052822) (lf 1004403881369075724) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528440164409) (lf 945846087204601892) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 14698373275) (lf 1080953530431176720) (lf 14698373275) (lf 14698373275)) (node (lf 103916399648939) (lf 7084387479601361141788) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332555800657) (lf 14966161456) (lf 53332555800657) (lf 53332555800657)) (node (lf 1153060609204125884) (lf 134151559610406) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 11074183301) (lf 3375389) (lf 134152364916786) (lf 11074183301)) (node (lf 11342749829) (lf 1116999921649516590) (lf 11342749829) (lf 11342749829)) (node (lf 15570960582) (lf 9297978763947629002798) (lf 15570960582) (lf 15570960582)) (node (lf 16712016041) (lf 7674692286165279014920) (lf 16712016041) (lf 16712016041))) (node (node (lf 1155211) (lf 3244363) (lf 13288439878) (lf 1155211)) (node (lf 1433647) (lf 1008926174237950042) (lf 1433647) (lf 1433647)) (node (lf 14027448465) (lf 8855365002464456196160) (lf 14027448465) (lf 14027448465)) (node (lf 111830139851395719213236274) (lf 1098959680723877908) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10537312403) (lf 3424633) (lf 10537312403) (lf 10537312403)) (node (lf 31339772796967) (lf 9150422809263519252496) (lf 31339772796967) (lf 31339772796967)) (node (lf 67626072629275) (lf 1004406080929234964) (lf 67626072629275) (lf 67626072629275)) (node (lf 136905641238713) (lf 828752498637864996) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 103914654638229) (lf 878304192388087836) (lf 103914654638229) (lf 103914654638229)) (node (lf 8389107771) (lf 9150566931048665137180) (lf 8389107771) (lf 8389107771)) (node (lf 942187) (lf 14966784056) (lf 942187) (lf 942187)) (node (lf 2056439) (lf 114360618450986) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13355901063) (lf 3162407) (lf 8117414170323392626744) (lf 13355901063)) (node (lf 127004935774343) (lf 1116999922186387510) (lf 127004935774343) (lf 127004935774343)) (node (lf 14698504331) (lf 7896134300734210031662) (lf 14698504331) (lf 14698504331)) (node (lf 68727060930661) (lf 90169349013516) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 5301723143) (lf 3359063) (lf 14764703832) (lf 5301723143)) (node (lf 35737416622097) (lf 1135039058432458864) (lf 35737416622097) (lf 35737416622097)) (node (lf 12470512453668770955282) (lf 8855446074954330406990) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8121131109) (lf 8560136008302017871892) (lf 8121131109) (lf 8121131109))) (node (node (lf 14429642899) (lf 3473791) (lf 14429642899) (lf 14429642899)) (node (lf 135801968418983) (lf 9298140877041540218896) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718605853) (lf 1004418176631062564) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599019) (lf 891802893421166628) (lf 16980599019) (lf 16980599019))) (node (node (lf 221199) (lf 95668787241006) (lf 221199) (lf 221199)) (node (lf 1135012671898730652) (lf 1135002774884286510) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990819) (lf 14966898758) (lf 1990819) (lf 1990819)) (node (lf 8658034801) (lf 846777889042399280) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 155659) (lf 3219847) (lf 884784) (lf 155659)) (node (lf 1318945) (lf 136350717116451) (lf 1318945) (lf 1318945)) (node (lf 1153027620231151800) (lf 1080969474960392256) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577798375) (lf 16375513183) (lf 16577798375) (lf 16577798375))) (node (node (lf 1138699) (lf 3424565) (lf 990893080339775544) (lf 1138699)) (node (lf 1044928033423917192) (lf 981891934036115520) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 43435743043599) (lf 7896071254737473241142) (lf 43435743043599) (lf 43435743043599)) (node (lf 8855513644349823500462) (lf 127552744914956) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 82209907429036952849072140) (lf 3539297) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1089971177395601554) (lf 963862688898400272) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16376365204) (lf 1004403881100640264) (lf 16376365204) (lf 16376365204)) (node (lf 16712130791) (lf 990873289130475540) (lf 16712130791) (lf 16712130791))) (node (node (lf 3959660571) (lf 864770297587589136) (lf 3959660571) (lf 3959660571)) (node (lf 16711688377) (lf 7084333436405832597532) (lf 16711688377) (lf 16711688377)) (node (lf 16980353181) (lf 105015306240048) (lf 16980353181) (lf 16980353181)) (node (lf 114852675792886373586534460) (lf 101166210285606) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 1089541) (lf 3260685) (lf 7674692309255023198258) (lf 1089541)) (node (lf 15101075617) (lf 927837191689322542) (lf 15101075617) (lf 15101075617)) (node (lf 12027736550504384708614) (lf 1135026964140097626) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1621361844068098148) (lf 6567779555349635563528) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 7453250302387237781643) (lf 3440961) (lf 8560226102284798001212) (lf 7453250302387237781643)) (node (lf 102816082649227) (lf 1080977173353726030) (lf 102816082649227) (lf 102816082649227)) (node (lf 1712209) (lf 9150449853951027707962) (lf 1712209) (lf 1712209)) (node (lf 132507124957392) (lf 91269397528596) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 12013707411) (lf 3342701) (lf 12013707411) (lf 12013707411)) (node (lf 3825508373) (lf 6863008529720864587792) (lf 3825508373) (lf 3825508373)) (node (lf 1108007568553951382) (lf 14966423564) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 66527500640313) (lf 1098968476816900132) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 51129237069837) (lf 1134986279256350736) (lf 51129237069837) (lf 51129237069837)) (node (lf 138001260109995) (lf 9297996768450533867548) (lf 138001260109995) (lf 138001260109995)) (node (lf 106390194929471084095471648) (lf 1004406082942500914) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1007735) (lf 828755793683021866) (lf 1007735) (lf 1007735)))) (node (node (node (lf 2617319431) (lf 3522845) (lf 909824988512075826) (lf 2617319431)) (node (lf 1368103) (lf 864791194952532022) (lf 1368103) (lf 1368103)) (node (lf 15570960520) (lf 8043618181331607306286) (lf 15570960520) (lf 15570960520)) (node (lf 8255283307) (lf 120955406614536) (lf 8255283307) (lf 8255283307))) (node (node (lf 10537246853) (lf 3359055) (lf 127556905664586) (lf 10537246853)) (node (lf 91277957943850287122169870) (lf 1117012567442522202) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 132506252353743) (lf 8265123235300205346880) (lf 132506252353743) (lf 132506252353743)) (node (lf 16443662515) (lf 7305712375291212873748) (lf 16443662515) (lf 16443662515))) (node (node (lf 1286293) (lf 3187075) (lf 1286293) (lf 1286293)) (node (lf 30239992635415) (lf 8043645186436697161744) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584825607806998102042) (lf 1004411578487455764) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1153058410315284664) (lf 8560136017098110894116) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 121508719730837) (lf 927848736091652124) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723839311901) (lf 9150666010240467468316) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925349) (lf 1099000916973879352) (lf 1925349) (lf 1925349)) (node (lf 2023663) (lf 11409391658) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1188959098322862084) (lf 3326247) (lf 108863999754296) (lf 1188959098322862084)) (node (lf 8486322024707362447522) (lf 878307492936286266) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 129206509461643) (lf 9150512897748741242926) (lf 129206509461643) (lf 129206509461643)) (node (lf 1639378441399517284) (lf 846753699786522636) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 11745222795) (lf 3178841) (lf 127558113624156) (lf 11745222795)) (node (lf 1369129474381430800) (lf 756690508969115664) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 16309248211) (lf 9298239990318203011150) (lf 16309248211) (lf 16309248211)) (node (lf 16712114419) (lf 111060607123476) (lf 16712114419) (lf 16712114419))) (node (node (lf 10134659209) (lf 11275624515) (lf 10134659209) (lf 10134659209)) (node (lf 9076653869361651826838) (lf 9150666003643397701648) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305051) (lf 12819152934) (lf 15101305051) (lf 15101305051)) (node (lf 16846315707) (lf 9002947946860493013028) (lf 16846315707) (lf 16846315707))) (node (node (lf 86441664369572614215221262) (lf 107214598897718) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 516143) (lf 963870387090407478) (lf 516143) (lf 516143)) (node (lf 7047258149) (lf 13959422032) (lf 7047258149) (lf 7047258149)) (node (lf 8657969217) (lf 990893079265738800) (lf 8657969217) (lf 8657969217))))) (node (node (node (node (lf 1204357) (lf 3293443) (lf 134148203937840) (lf 1204357)) (node (lf 4362346513) (lf 138549740404771) (lf 4362346513) (lf 4362346513)) (node (lf 1597507) (lf 1008919577503727694) (lf 1597507) (lf 1597507)) (node (lf 16040911015) (lf 14966161496) (lf 16040911015) (lf 16040911015))) (node (node (lf 5033271307) (lf 3424567) (lf 1098979471933669432) (lf 5033271307)) (node (lf 1400875) (lf 1080969474624847936) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929432590) (lf 9298023804341949300790) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129722695761) (lf 990868890010189836) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7674566190327676371080) (lf 3309923) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 3825623077) (lf 1116985076229275664) (lf 3825623077) (lf 3825623077)) (node (lf 48934106587159) (lf 14966390792) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577880247) (lf 91270471270436) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537361555) (lf 927831143100301328) (lf 10537361555) (lf 10537361555)) (node (lf 33539064487979) (lf 8264925057125391384604) (lf 33539064487979) (lf 33539064487979)) (node (lf 778331) (lf 1564720) (lf 778331) (lf 778331)) (node (lf 141304224719069) (lf 7674692302657953431590) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1409392645) (lf 3408145) (lf 846774593728774194) (lf 1409392645)) (node (lf 352291) (lf 981880387217866798) (lf 352291) (lf 352291)) (node (lf 15503909063) (lf 1117024660258488432) (lf 15503909063) (lf 15503909063)) (node (lf 15638257833) (lf 9127198728) (lf 15638257833) (lf 15638257833))) (node (node (lf 9887580933094851559428) (lf 3547567) (lf 1098981670956761148) (lf 9887580933094851559428)) (node (lf 12684976269) (lf 1135020368882270286) (lf 12684976269) (lf 12684976269)) (node (lf 62128917192721) (lf 8855419042361449857082) (lf 62128917192721) (lf 62128917192721)) (node (lf 1990771) (lf 828743699055116308) (lf 1990771) (lf 1990771))) (node (node (lf 12013756563) (lf 3482023) (lf 12013756563) (lf 12013756563)) (node (lf 7852236837) (lf 8855256889685120040976) (lf 7852236837) (lf 7852236837)) (node (lf 189122443157590) (lf 1099000914021089292) (lf 189122443157590) (lf 189122443157590)) (node (lf 113643491687329514818043960) (lf 7305712384087305895972) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 51131384569869) (lf 92369446002716) (lf 51131384569869) (lf 51131384569869)) (node (lf 9224227824150620029082) (lf 8265006121918684200988) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1013431976714698912) (lf 1004411580500721714) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 974959) (lf 7674647268860702900266) (lf 974959) (lf 974959)))) (node (node (node (lf 4765048839) (lf 3490079) (lf 97863783350322) (lf 4765048839)) (node (lf 10847144912193109418018) (lf 963870386754863158) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12175328519692063694914) (lf 9297996778346138517550) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7181262891) (lf 1044909887320686600) (lf 7181262891) (lf 7181262891))) (node (node (lf 1171471) (lf 3539279) (lf 13959364688) (lf 1171471)) (node (lf 131403384971431) (lf 1080987068958376032) (lf 131403384971431) (lf 131403384971431)) (node (lf 1712273) (lf 8855446067257749012544) (lf 1712273) (lf 1712273)) (node (lf 16846315699) (lf 8560090972305744085012) (lf 16846315699) (lf 16846315699))) (node (node (lf 3691175955) (lf 3416479) (lf 3691175955) (lf 3691175955)) (node (lf 93696104730989123407855638) (lf 9298023783451228373008) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029675210) (lf 122605479493652) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056315) (lf 111061680865316) (lf 2056315) (lf 2056315))) (node (node (lf 8117414157133615939732) (lf 1008895937198424092) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 139101174472891) (lf 837765199477293102) (lf 139101174472891) (lf 139101174472891)) (node (lf 1925351) (lf 1004413780195098684) (lf 1925351) (lf 1925351)) (node (lf 1958079) (lf 828760191729549360) (lf 1958079) (lf 1958079)))) (node (node (node (lf 145136608681990) (lf 3309867) (lf 12348751928) (lf 145136608681990)) (node (lf 101716168335525) (lf 981891933633462330) (lf 101716168335525) (lf 101716168335525)) (node (lf 14027415693) (lf 8265123225404600696878) (lf 14027415693) (lf 14027415693)) (node (lf 7584211023) (lf 6789203536828359393292) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892968591) (lf 3359067) (lf 134155988795496) (lf 13892968591)) (node (lf 1466419) (lf 7084252365015470014480) (lf 1466419) (lf 1466419)) (node (lf 120410953375891) (lf 9298167937122211463254) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712114405) (lf 127553281785876) (lf 16712114405) (lf 16712114405))) (node (node (lf 12416458901) (lf 131952334995523) (lf 12416458901) (lf 12416458901)) (node (lf 8120639543) (lf 819747501627588636) (lf 8120639543) (lf 8120639543)) (node (lf 14832853149) (lf 122606687453222) (lf 14832853149) (lf 14832853149)) (node (lf 9298289549712696230074) (lf 8560280132286187012132) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1564833) (lf 105564391891008) (lf 1564833) (lf 1564833)) (node (lf 1564847) (lf 1135007172930797622) (lf 1564847) (lf 1564847)) (node (lf 16443580645) (lf 778328) (lf 16443580645) (lf 16443580645)) (node (lf 17249050849) (lf 936852081955274800) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 1335431) (lf 3211529) (lf 6936804531906789441586) (lf 1335431)) (node (lf 10805813393) (lf 819750800632234030) (lf 10805813393) (lf 10805813393)) (node (lf 1630403) (lf 981902377785966678) (lf 1630403) (lf 1630403)) (node (lf 9076870068535266164902) (lf 6789032397843495747592) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10403029131) (lf 3359035) (lf 115461338054716) (lf 10403029131)) (node (lf 10994736874783047434250) (lf 1135012670153392192) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 114912858267791) (lf 8855446061760190873654) (lf 114912858267791) (lf 114912858267791)) (node (lf 111225898279995991999184976) (lf 6789140490831622602772) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1204243) (lf 3228009) (lf 1204243) (lf 1204243)) (node (lf 4094058517) (lf 7084333429808762830864) (lf 4094058517) (lf 4094058517)) (node (lf 65426781003847) (lf 1004393985764278284) (lf 65426781003847) (lf 65426781003847)) (node (lf 9150697582724241866934) (lf 828752495148138532) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12550627475) (lf 981874338628845584) (lf 12550627475) (lf 12550627475)) (node (lf 94902964506261946789871642) (lf 7084369465202851627036) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1827035) (lf 122609505796144) (lf 1827035) (lf 1827035)) (node (lf 1153060609606975708) (lf 11140792358) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 10000343173) (lf 3178773) (lf 11946098738) (lf 10000343173)) (node (lf 1400995) (lf 1008913530592428078) (lf 1400995) (lf 1400995)) (node (lf 15638077639) (lf 7084369475098456277038) (lf 15638077639) (lf 15638077639)) (node (lf 15638241449) (lf 101164197019656) (lf 15638241449) (lf 15638241449))) (node (node (lf 1206980094170578948) (lf 3293511) (lf 1098981670956924988) (lf 1206980094170578948)) (node (lf 11409850508) (lf 1080981569252753494) (lf 11409850508) (lf 11409850508)) (node (lf 1513271053890756624) (lf 9150666026733141884986) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 7852679219) (lf 81369766428692) (lf 7852679219) (lf 7852679219))) (node (node (lf 1220629) (lf 3277173) (lf 1220629) (lf 1220629)) (node (lf 11363716799950966112292) (lf 7600896307069098344464) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 51133398278219) (lf 122605479002132) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905775554745) (lf 8560090981101837107236) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 85837127663780156267462668) (lf 783715955829489692) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362575931) (lf 8265069172313467502620) (lf 4362575931) (lf 4362575931)) (node (lf 843877) (lf 122607492759602) (lf 843877) (lf 843877)) (node (lf 2105591) (lf 103365502009386) (lf 2105591) (lf 2105591)))) (node (node (node (lf 13355786375) (lf 3227941) (lf 103366441533496) (lf 13355786375)) (node (lf 96218610196615) (lf 1008913531129298998) (lf 96218610196615) (lf 96218610196615)) (node (lf 14698537163) (lf 8265006131814288850990) (lf 14698537163) (lf 14698537163)) (node (lf 16846250155) (lf 6567707499954620760076) (lf 16846250155) (lf 16846250155))) (node (node (lf 5301739535) (lf 3342673) (lf 134154378182736) (lf 5301739535)) (node (lf 1071961176664260774) (lf 1135030264486920288) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16175079633) (lf 9298239982621621616704) (lf 16175079633) (lf 16175079633)) (node (lf 8121131123) (lf 101165002326036) (lf 8121131123) (lf 8121131123))) (node (node (lf 1237127) (lf 3359103) (lf 1237127) (lf 1237127)) (node (lf 135802102669491) (lf 8855401004873196158992) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956382669815962) (lf 1004406082002976804) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8255332443) (lf 120957285662756) (lf 8255332443) (lf 8255332443))) (node (node (lf 270363) (lf 1116999920441557020) (lf 270363) (lf 270363)) (node (lf 12953559197) (lf 981880387553411118) (lf 12953559197) (lf 12953559197)) (node (lf 1990891) (lf 122608163848252) (lf 1990891) (lf 1990891)) (node (lf 8658067577) (lf 97862440861744) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 11342520455) (lf 3457327) (lf 134152767569976) (lf 11342520455)) (node (lf 128105521160359) (lf 1080971125435793466) (lf 128105521160359) (lf 128105521160359)) (node (lf 120960239353996) (lf 8855446057362144362542) (lf 120960239353996) (lf 120960239353996)) (node (lf 16175194343) (lf 8560117989505461846028) (lf 16175194343) (lf 16175194343))) (node (node (lf 44531361898509) (lf 3342685) (lf 990902974870650954) (lf 44531361898509)) (node (lf 7718002739) (lf 8855139796094808195088) (lf 7718002739) (lf 7718002739)) (node (lf 16443482323) (lf 9150593986731289870426) (lf 16443482323) (lf 16443482323)) (node (lf 8121147507) (lf 8560226080294565445652) (lf 8121147507) (lf 8121147507))) (node (node (lf 87970997764232) (lf 92369916657680) (lf 87970997764232) (lf 87970997764232)) (node (lf 106115288719529) (lf 963862689703706652) (lf 106115288719529) (lf 106115288719529)) (node (lf 1843421) (lf 1004403883382341674) (lf 1843421) (lf 1843421)) (node (lf 68727329366109) (lf 801731996492890150) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1564827) (lf 117660831776854) (lf 1564827) (lf 1564827)) (node (lf 96716463925156082222497824) (lf 1008908582387449914) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1892455) (lf 15570108479) (lf 1892455) (lf 1892455)) (node (lf 17249018049) (lf 1098981670956531760) (lf 17249018049) (lf 17249018049)))))) (node (node (node (node (node (lf 286725) (lf 3162371) (lf 720944) (lf 286725)) (node (lf 1564815) (lf 123158389915744) (lf 1564815) (lf 1564815)) (node (lf 106115557171361) (lf 963875884648546368) (lf 106115557171361) (lf 106115557171361)) (node (lf 7986798631) (lf 884831) (lf 7986798631) (lf 7986798631))) (node (node (lf 1187977) (lf 3326257) (lf 1044936275599753272) (lf 1187977)) (node (lf 128105521160329) (lf 963875884313002048) (lf 128105521160329) (lf 128105521160329)) (node (lf 1695823) (lf 9298276001523035996206) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 846753703007846412) (lf 16040911055) (lf 16040911055))) (node (node (lf 44533509398537) (lf 3473761) (lf 127550597431384) (lf 44533509398537)) (node (lf 133603213598867) (lf 837761899331797008) (lf 133603213598867) (lf 133603213598867)) (node (lf 14765670548) (lf 9298276029010826690656) (lf 14765670548) (lf 14765670548)) (node (lf 7986798647) (lf 81371108933652) (lf 7986798647) (lf 7986798647))) (node (node (lf 1269787) (lf 878301992559493136) (lf 1269787) (lf 1269787)) (node (lf 16711622839) (lf 1134999475544096796) (lf 16711622839) (lf 16711622839)) (node (lf 139103322218653) (lf 14966669354) (lf 139103322218653) (lf 139103322218653)) (node (lf 114852675792889672658419772) (lf 1098969576328527910) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1335443) (lf 3178765) (lf 828760195219259442) (lf 1335443)) (node (lf 1843361) (lf 864786796906020910) (lf 1843361) (lf 1843361)) (node (lf 12027736550504854511682) (lf 1008926174573494362) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1621357445551800420) (lf 81372987424776) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 11476885643) (lf 3350935) (lf 134153036005436) (lf 11476885643)) (node (lf 12550758539) (lf 1008919577168183374) (lf 12550758539) (lf 12550758539)) (node (lf 8781650092566125297806) (lf 9298276005921082507318) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 141303419314385) (lf 8560027921910960783380) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 5570453523) (lf 3195245) (lf 5570453523) (lf 5570453523)) (node (lf 4094107685) (lf 8855220860888101011472) (lf 4094107685) (lf 4094107685)) (node (lf 135804116164807) (lf 1004406080392364044) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528306077785) (lf 90165859450916) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 8043618171440365453450) (lf 1080971122617221136) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 103916399648923) (lf 8264979100320919928860) (lf 103916399648923) (lf 103916399648923)) (node (lf 70925010280529) (lf 134153237332016) (lf 70925010280529) (lf 70925010280529)) (node (lf 1056891) (lf 8560226090190170095654) (lf 1056891) (lf 1056891)))) (node (node (node (lf 738671712145571973) (lf 3391773) (lf 8117459203021131530290) (lf 738671712145571973)) (node (lf 15369314469) (lf 1135002774548742190) (lf 15369314469) (lf 15369314469)) (node (lf 13960265864) (lf 7084387489496965791790) (lf 13960265864) (lf 13960265864)) (node (lf 9150666052579048063144) (lf 9002857859474782650376) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 10537279629) (lf 3260747) (lf 134153707094086) (lf 10537279629)) (node (lf 26941189349415) (lf 1008926176385433690) (lf 26941189349415) (lf 26941189349415)) (node (lf 15101206735) (lf 8043744292016778559552) (lf 15101206735) (lf 15101206735)) (node (lf 16577896691) (lf 6789203541226405904404) (lf 16577896691) (lf 16577896691))) (node (node (lf 1220755) (lf 3449251) (lf 1220755) (lf 1220755)) (node (lf 31339772796951) (lf 9297996761853464100880) (lf 31339772796951) (lf 31339772796951)) (node (lf 104575551798932480008470554) (lf 12819005460) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 141303956185273) (lf 9002839860469435924516) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 121508719763613) (lf 864780749122306076) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723570860061) (lf 8855446047466539712540) (lf 68723570860061) (lf 68723570860061)) (node (lf 942147) (lf 1004418177973239864) (lf 942147) (lf 942147)) (node (lf 2056431) (lf 11409227818) (lf 2056431) (lf 2056431)))) (node (node (node (lf 13356032135) (lf 3211559) (lf 8560136028093227171896) (lf 13356032135)) (node (lf 100617059360903) (lf 1135007172595253302) (lf 100617059360903) (lf 100617059360903)) (node (lf 15772246155) (lf 8043708253324154880046) (lf 15772246155) (lf 15772246155)) (node (lf 13429788193594314408036) (lf 91268860657676) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5301985295) (lf 3424599) (lf 15570108504) (lf 5301985295)) (node (lf 62126769446959) (lf 1135039060579942512) (lf 62126769446959) (lf 62126769446959)) (node (lf 14698602707) (lf 9150593980134220103758) (lf 14698602707) (lf 14698602707)) (node (lf 8389566565) (lf 846758101054357524) (lf 8389566565) (lf 8389566565))) (node (node (lf 12282159239) (lf 3506559) (lf 12282159239) (lf 12282159239)) (node (lf 7010591510958326464662) (lf 8855446040869469945872) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725987057693) (lf 1099000915631702052) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980599003) (lf 909817291930681380) (lf 16980599003) (lf 16980599003))) (node (node (lf 778267) (lf 95668786454574) (lf 778267) (lf 778267)) (node (lf 532543) (lf 837769597523804214) (lf 532543) (lf 532543)) (node (lf 8929278100447367282850) (lf 13557555274) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658034785) (lf 12348489776) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227907) (lf 16375513136) (lf 77978150488493595035746308)) (node (lf 2214830097) (lf 136350717468792) (lf 2214830097) (lf 2214830097)) (node (lf 9445602264933595545760) (lf 1116998271979421760) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15638257863) (lf 16376389748) (lf 15638257863) (lf 15638257863))) (node (node (lf 1006739467) (lf 3506485) (lf 9003002001051137835064) (lf 1006739467)) (node (lf 8560118005452542083208) (lf 1008911880586788928) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 100949364644900102929465414) (lf 8043645207327418089526) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1974385) (lf 9396125708) (lf 1974385) (lf 1974385))) (node (node (lf 82209907429036952849072136) (lf 3162467) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1089973376418857106) (lf 981877087407915024) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1761367) (lf 1004406080123928584) (lf 1761367) (lf 1761367)) (node (lf 16712130775) (lf 1044916484659019796) (lf 16712130775) (lf 16712130775))) (node (node (lf 6107144219) (lf 864780748316999696) (lf 6107144219) (lf 6107144219)) (node (lf 16711622825) (lf 7600842270470639566876) (lf 16711622825) (lf 16711622825)) (node (lf 16980353181) (lf 122607492284464) (lf 16980353181) (lf 16980353181)) (node (lf 139105067245789) (lf 7674674288259443916838) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 872488965) (lf 3293453) (lf 846774592386596914) (lf 872488965)) (node (lf 1335331) (lf 927848737299611694) (lf 1335331) (lf 1335331)) (node (lf 14430101703) (lf 1080987067146436704) (lf 14430101703) (lf 14430101703)) (node (lf 16175145191) (lf 90169080578056) (lf 16175145191) (lf 16175145191))) (node (node (lf 1155085) (lf 3473729) (lf 936852083834486844) (lf 1155085)) (node (lf 8633913991695749628042) (lf 1117005968225271886) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 62128917192783) (lf 9298023806540972556346) (lf 62128917192783) (lf 62128917192783)) (node (lf 140753663541456) (lf 93468420816916) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 14161191059) (lf 3285391) (lf 14161191059) (lf 14161191059)) (node (lf 7852204069) (lf 7084369458605781860368) (lf 7852204069) (lf 7852204069)) (node (lf 1108007568553853078) (lf 1004411577950584844) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 113643749955258445950943320) (lf 6789203550022498926628) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 33537050976269) (lf 1134996725959720976) (lf 33537050976269) (lf 33537050976269)) (node (lf 138001260109979) (lf 7600923335263932383260) (lf 138001260109979) (lf 138001260109979)) (node (lf 106390194929471083827036192) (lf 12819251250) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 1007727) (lf 11408900138) (lf 1007727) (lf 1007727)))) (node (node (node (lf 4764803079) (lf 3359007) (lf 9002947954557074407474) (lf 4764803079)) (node (lf 30239724199943) (lf 878307492667850806) (lf 30239724199943) (lf 30239724199943)) (node (lf 1663051) (lf 8264979110216524578862) (lf 1663051) (lf 1663051)) (node (lf 7315742795) (lf 9127690248) (lf 7315742795) (lf 7315742795))) (node (node (lf 10537246853) (lf 3408207) (lf 13556875338) (lf 10537246853)) (node (lf 91277957943850287122137102) (lf 1135026963804553306) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 132505178595473) (lf 8855419045659984740416) (lf 132505178595473) (lf 132505178595473)) (node (lf 16577880275) (lf 7674647256766074994708) (lf 16577880275) (lf 16577880275))) (node (node (lf 1220741) (lf 3219847) (lf 1220741) (lf 1220741)) (node (lf 65424633258023) (lf 8265006115321614434320) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510733439179) (lf 1004418175557320724) (lf 121510733439179) (lf 121510733439179)) (node (lf 1121531563521933496) (lf 846766897147379748) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 121508719730829) (lf 963877533110681628) (lf 121508719730829) (lf 121508719730829)) (node (lf 8389107741) (lf 9298239962830412316700) (lf 8389107741) (lf 8389107741)) (node (lf 1990885) (lf 12819333180) (lf 1990885) (lf 1990885)) (node (lf 2023647) (lf 134151828045866) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1188959098322862084) (lf 3162411) (lf 111063023042616) (lf 1188959098322862084)) (node (lf 8486285992611741450374) (lf 927843788759089210) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 129207314768011) (lf 9298086850338686091310) (lf 129207314768011) (lf 129207314768011)) (node (lf 1639378441600868452) (lf 9395634188) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 13892706443) (lf 3277145) (lf 14764834908) (lf 13892706443)) (node (lf 1369155863667154990) (lf 6420169578360718196752) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 14698569875) (lf 8265123247394833252438) (lf 14698569875) (lf 14698569875)) (node (lf 16980549875) (lf 114359142055956) (lf 16980549875) (lf 16980549875))) (node (node (lf 12416376981) (lf 105564055560256) (lf 12416376981) (lf 12416376981)) (node (lf 9076653868811560468630) (lf 9298239956233342550032) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103322218715) (lf 14966636582) (lf 139103322218715) (lf 139103322218715)) (node (lf 16846250203) (lf 1044925280483475492) (lf 16846250203) (lf 16846250203))) (node (node (lf 1319067) (lf 102265857007674) (lf 1319067) (lf 1319067)) (node (lf 1581247) (lf 1008906383364194358) (lf 1581247) (lf 1581247)) (node (lf 7852630117) (lf 14966980688) (lf 7852630117) (lf 7852630117)) (node (lf 8657838145) (lf 1044936275599491120) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 120953527566384) (lf 1597573)) (node (lf 6509830161) (lf 138549740724348) (lf 6509830161) (lf 6509830161)) (node (lf 581699) (lf 1080977171541786702) (lf 581699) (lf 581699)) (node (lf 16577781959) (lf 122610311331932) (lf 16577781959) (lf 16577781959))) (node (node (lf 2885902347) (lf 3506487) (lf 108864268189756) (lf 2885902347)) (node (lf 32438747488267) (lf 1080971125838446656) (lf 32438747488267) (lf 32438747488267)) (node (lf 100949364644899552838074382) (lf 8265105215404137693238) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129722695729) (lf 1098955282677858316) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 936828446616682632) (lf 3342691) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 3825623061) (lf 1134999474738790416) (lf 3825623061) (lf 3825623061)) (node (lf 65426915254343) (lf 1099000913752653832) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577781975) (lf 747687705345048612) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537361547) (lf 927848735286345744) (lf 10537361547) (lf 10537361547)) (node (lf 32439015923739) (lf 8855220867485170778140) (lf 32439015923739) (lf 32439015923739)) (node (lf 778327) (lf 778288) (lf 778327) (lf 778327)) (node (lf 141304224719037) (lf 9002857875967457067046) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 2483134469) (lf 3457297) (lf 9002857882564526833714) (lf 2483134469)) (node (lf 417827) (lf 1008901980485435427) (lf 417827) (lf 417827)) (node (lf 14430036103) (lf 1135039058768003184) (lf 14430036103) (lf 14430036103)) (node (lf 16175145189) (lf 1098953083654111240) (lf 16175145189) (lf 16175145189))) (node (node (lf 9887580933094851559428) (lf 3162439) (lf 990895279363031100) (lf 9887580933094851559428)) (node (lf 12684927117) (lf 981902379597906006) (lf 12684927117) (lf 12684927117)) (node (lf 1513271053890756686) (lf 8855446063959214129210) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 7986913395) (lf 846758097833033748) (lf 7986913395) (lf 7986913395))) (node (node (lf 14161240211) (lf 3506545) (lf 14161240211) (lf 14161240211)) (node (lf 7852236821) (lf 9150404794865009737744) (lf 7852236821) (lf 7852236821)) (node (lf 189124053770326) (lf 1004392886789505044) (lf 189124053770326) (lf 189124053770326)) (node (lf 113643749955258445145505848) (lf 7674647265562168016932) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 85835946946058649289785356) (lf 92369916755996) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 9224227824150619963546) (lf 8855301932278463594524) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1153045214564941984) (lf 1004418177570586674) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 909375) (lf 101166478721066) (lf 909375) (lf 909375)))) (node (node (node (lf 9597689991) (lf 3522847) (lf 1098976173398622258) (lf 9597689991)) (node (lf 10847144907794593103878) (lf 963877534855512118) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12175256455500754599946) (lf 7600923345159537033262) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040943819) (lf 74774039166984) (lf 16040943819) (lf 16040943819))) (node (node (lf 1140973579) (lf 3178833) (lf 120960238452816) (lf 1140973579)) (node (lf 131403384971407) (lf 1117015863829921888) (lf 131403384971407) (lf 131403384971407)) (node (lf 16175079633) (lf 9150593972437638709312) (lf 16175079633) (lf 16175079633)) (node (lf 16309182643) (lf 801722104780570644) (lf 16309182643) (lf 16309182643))) (node (node (lf 3691175943) (lf 3441021) (lf 3691175943) (lf 3691175943)) (node (lf 93696104730989123407757334) (lf 8043708236831480463376) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8191345281055680184474) (lf 1099000914557960212) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389615731) (lf 114360215797796) (lf 8389615731) (lf 8389615731))) (node (node (lf 8117414157133615939724) (lf 1008913529384468508) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12685107357) (lf 864786797241565230) (lf 12685107357) (lf 12685107357)) (node (lf 1990887) (lf 1004418178241675324) (lf 1990887) (lf 1990887)) (node (lf 1827007) (lf 846774590507466800) (lf 1827007) (lf 1827007)))) (node (node (node (lf 145136608681988) (lf 3326251) (lf 120958627840056) (lf 145136608681988)) (node (lf 92919941079177) (lf 1008908582051905594) (lf 92919941079177) (lf 92919941079177)) (node (lf 14832722061) (lf 8855419035764380090414) (lf 14832722061) (lf 14832722061)) (node (lf 7584210991) (lf 97865930522636) (lf 7584210991) (lf 7584210991))) (node (node (lf 7600842263877932630150) (lf 3391835) (lf 16375513196) (lf 7600842263877932630150)) (node (lf 3959873587) (lf 7600761199080276983824) (lf 3959873587) (lf 3959873587)) (node (lf 133605092909203) (lf 9150666042126304673878) (lf 133605092909203) (lf 133605092909203)) (node (lf 16980549861) (lf 9932996628) (lf 16980549861) (lf 16980549861))) (node (node (lf 12416360585) (lf 138549404860483) (lf 12416360585) (lf 12416360585)) (node (lf 66524816023607) (lf 837761900137103388) (lf 66524816023607) (lf 66524816023607)) (node (lf 16980353243) (lf 1099000915765919782) (lf 16980353243) (lf 16980353243)) (node (lf 2072701) (lf 990882085223497764) (lf 2072701) (lf 2072701))) (node (node (lf 1826977) (lf 105564391104576) (lf 1826977) (lf 1826977)) (node (lf 1581121) (lf 864793394311331898) (lf 1581121) (lf 1581121)) (node (lf 15638241445) (lf 1826904) (lf 15638241445) (lf 15638241445)) (node (lf 17249050817) (lf 990895278289027120) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 1597575) (lf 3227913) (lf 101167015591986) (lf 1597575)) (node (lf 12953329821) (lf 837765192095219747) (lf 12953329821) (lf 12953329821)) (node (lf 1663171) (lf 1008923975550238806) (lf 1663171) (lf 1663171)) (node (lf 1908841) (lf 6936606350433440595976) (lf 1908841) (lf 1908841))) (node (node (lf 11476770955) (lf 3391803) (lf 12617187388) (lf 11476770955)) (node (lf 10994736881380117200906) (lf 1135014321366990912) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 131405532717255) (lf 9150593966940080570422) (lf 131405532717255) (lf 131405532717255)) (node (lf 111225898279995991999184944) (lf 6936714443421567451156) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 1543675923) (lf 3260777) (lf 1543675923) (lf 1543675923)) (node (lf 7852236851) (lf 7600842263873569800208) (lf 7852236851) (lf 7852236851)) (node (lf 47834326425623) (lf 1004396184787566604) (lf 47834326425623) (lf 47834326425623)) (node (lf 2039929) (lf 846766893926055972) (lf 2039929) (lf 2039929))) (node (node (lf 14698111123) (lf 981891930814890000) (lf 14698111123) (lf 14698111123)) (node (lf 94905178124558541550665770) (lf 8043600157037493141532) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1827031) (lf 122609640030256) (lf 1827031) (lf 1827031)) (node (lf 1153060609606975676) (lf 120957419880486) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 11074084997) (lf 3277077) (lf 120958225186866) (lf 11074084997)) (node (lf 1466531) (lf 1080959579020197934) (lf 1466531) (lf 1466531)) (node (lf 14027382921) (lf 8264961095818015064110) (lf 14027382921) (lf 14027382921)) (node (lf 16712081641) (lf 7674674271766769500168) (lf 16712081641) (lf 16712081641))) (node (node (lf 1206980094371930116) (lf 3342663) (lf 114362497499206) (lf 1206980094371930116)) (node (lf 12617859212) (lf 1080981571400237142) (lf 12617859212) (lf 12617859212)) (node (lf 1712335) (lf 9298239979323086733370) (lf 1712335) (lf 1712335)) (node (lf 7986896979) (lf 990873288056373268) (lf 7986896979) (lf 7986896979))) (node (node (lf 1946329107) (lf 3252619) (lf 1946329107) (lf 1946329107)) (node (lf 11363716799950966112276) (lf 7896044212248988041232) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 67626206978123) (lf 1004400583371014164) (lf 67626206978123) (lf 67626206978123)) (node (lf 136905775456441) (lf 9002812838871671652388) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 85837127663781805736230924) (lf 819744752848519196) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 35738222026781) (lf 8855364982673246896156) (lf 35738222026781) (lf 35738222026781)) (node (lf 876645) (lf 1099000916571226162) (lf 876645) (lf 876645)) (node (lf 2105583) (lf 7674692304856976687146) (lf 2105583) (lf 2105583)))) (node (node (node (lf 11208351879) (lf 3260709) (lf 7305757431078695960632) (lf 11208351879)) (node (lf 127005338443943) (lf 1080963977066709046) (lf 127005338443943) (lf 127005338443943)) (node (lf 15772278987) (lf 8855301942174068244526) (lf 15772278987) (lf 15772278987)) (node (lf 15772246187) (lf 81373255860236) (lf 15772246187) (lf 15772246187))) (node (node (lf 3154239499) (lf 3162451) (lf 127557442535506) (lf 3154239499)) (node (lf 1071961176664260750) (lf 1117024657037197347) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1728595) (lf 9298276011418640646208) (lf 1728595) (lf 1728595)) (node (lf 8389566579) (lf 9002839851673342902292) (lf 8389566579) (lf 8389566579))) (node (node (lf 1499287) (lf 3383707) (lf 1499287) (lf 1499287)) (node (lf 101717107859607) (lf 9298122862643030704144) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810525) (lf 12819136548) (lf 1810525) (lf 1810525)) (node (lf 8255332411) (lf 127554355527716) (lf 8255332411) (lf 8255332411))) (node (node (lf 270359) (lf 1134996726765027356) (lf 270359) (lf 270359)) (node (lf 16980123837) (lf 1008901985317683246) (lf 16980123837) (lf 16980123837)) (node (lf 1925315) (lf 1099000917242314812) (lf 1925315) (lf 1925315)) (node (lf 8658067569) (lf 990889780730806320) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 11342520453) (lf 3506479) (lf 936849883469054008) (lf 11342520453)) (node (lf 128104447402121) (lf 1116999922454822970) (lf 128104447402121) (lf 128104447402121)) (node (lf 13960298636) (lf 9150593962542034059310) (lf 13960298636) (lf 13960298636)) (node (lf 16175194319) (lf 9002839847275296391180) (lf 16175194319) (lf 16175194319))) (node (node (lf 44533509398543) (lf 3318163) (lf 1044949469739286608) (lf 44533509398543)) (node (lf 63225878437907) (lf 9150287701274697891856) (lf 63225878437907) (lf 63225878437907)) (node (lf 14832787605) (lf 9298239996915272777818) (lf 14832787605) (lf 14832787605)) (node (lf 8121147479) (lf 936830093601931284) (lf 8121147479) (lf 8121147479))) (node (node (lf 101165808402580) (lf 107213659176976) (lf 101165808402580) (lf 101165808402580)) (node (lf 12953526455) (lf 981877088213221404) (lf 12953526455) (lf 12953526455)) (node (lf 16980386013) (lf 1004406082405629994) (lf 16980386013) (lf 16980386013)) (node (lf 68727329366077) (lf 846767993437683750) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1826971) (lf 119859855032410) (lf 1826971) (lf 1826971)) (node (lf 96718788228421268288241712) (lf 1080966176425508922) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7449944167) (lf 15570821224) (lf 7449944167) (lf 7449944167)) (node (lf 17248952545) (lf 13288128560) (lf 17248952545) (lf 17248952545)))))) (node (node (node (node (node (lf 90119) (lf 3187075) (lf 14764703792) (lf 90119)) (node (lf 1826959) (lf 131952670957680) (lf 1826959) (lf 1826959)) (node (lf 141300197728441) (lf 981890283158061120) (lf 141300197728441) (lf 141300197728441)) (node (lf 6912794663) (lf 1826924) (lf 6912794663) (lf 6912794663))) (node (node (lf 11342585993) (lf 3375413) (lf 101162318233656) (lf 11342585993)) (node (lf 828755251310133384) (lf 963877535526600768) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 44535523139655) (lf 8264979114614571089974) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040911023) (lf 111060070252556) (lf 16040911023) (lf 16040911023))) (node (node (lf 44533509529617) (lf 3490145) (lf 1099005860212736104) (lf 44533509529617)) (node (lf 837769598262853778) (lf 864783497096069136) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16376283284) (lf 9298276037806919712880) (lf 16376283284) (lf 16376283284)) (node (lf 7986667575) (lf 1098959680724205588) (lf 7986667575) (lf 7986667575))) (node (node (lf 1946378259) (lf 837759150552727568) (lf 1946378259) (lf 1946378259)) (node (lf 12953526441) (lf 6715398554930970476572) (lf 12953526441) (lf 12953526441)) (node (lf 2072797) (lf 1004423674591936554) (lf 2072797) (lf 2072797)) (node (lf 114852675792889672658288700) (lf 97867675353126) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1597587) (lf 3195149) (lf 9002839868166017318962) (lf 1597587)) (node (lf 12953329809) (lf 864786790463569966) (lf 12953329809) (lf 12953329809)) (node (lf 12027664488512300269574) (lf 1080983768611553370) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1621361843598311524) (lf 9002677715489687502856) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 13624369291) (lf 3375425) (lf 8117459208518689669180) (lf 13624369291)) (node (lf 15772115115) (lf 1008919579315667022) (lf 15772115115) (lf 15772115115)) (node (lf 8781650092566125265038) (lf 8265006138411358617658) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1153054011731804368) (lf 9002749779680795328532) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 10134659219) (lf 3244397) (lf 10134659219) (lf 10134659219)) (node (lf 4094107669) (lf 9150368766067990708240) (lf 4094107669) (lf 4094107669)) (node (lf 1108007568553951430) (lf 12818939916) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 66528306077753) (lf 990882084149395492) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1286173) (lf 1116982327450206224) (lf 1286173) (lf 1286173)) (node (lf 138001394393267) (lf 8855274910680699322396) (lf 138001394393267) (lf 138001394393267)) (node (lf 106390194929471084095537232) (lf 134155384815664) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 1056887) (lf 1098969576328855590) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1105927) (lf 3440925) (lf 9002902918560800620594) (lf 1105927)) (node (lf 15369281669) (lf 1135014320159031342) (lf 15369281669) (lf 15369281669)) (node (lf 127557309087880) (lf 7600896323561772761134) (lf 127557309087880) (lf 127557309087880)) (node (lf 1925227) (lf 114358336749576) (lf 1925227) (lf 1925227))) (node (node (lf 10537279629) (lf 3293515) (lf 114362765934666) (lf 10537279629)) (node (lf 61026184060967) (lf 1080983768276009050) (lf 61026184060967) (lf 61026184060967)) (node (lf 16174948559) (lf 8265105220901695832128) (lf 16174948559) (lf 16174948559)) (node (lf 16846332147) (lf 6936777493816350752788) (lf 16846332147) (lf 16846332147))) (node (node (lf 10537312403) (lf 3506553) (lf 10537312403) (lf 10537312403)) (node (lf 31339772698647) (lf 7600923328666862616592) (lf 31339772698647) (lf 31339772698647)) (node (lf 104576584825608357357961242) (lf 9932890132) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153058410315284712) (lf 103365099356196) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 103914386137229) (lf 878307490923020316) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362575901) (lf 9150593952646429409308) (lf 4362575901) (lf 4362575901)) (node (lf 106994141370981130044981282) (lf 1004423675531460664) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056415) (lf 120957688315946) (lf 2056415) (lf 2056415)))) (node (node (node (lf 7305658333200028598407) (lf 3227943) (lf 846777892263657528) (lf 7305658333200028598407)) (node (lf 127005875364007) (lf 1135014320695902262) (lf 127005875364007) (lf 127005875364007)) (node (lf 129207314800843) (lf 8265069182209072152622) (lf 129207314800843) (lf 129207314800843)) (node (lf 1639371844329750628) (lf 93467883945996) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 11745239183) (lf 3490135) (lf 884824) (lf 11745239183)) (node (lf 62125695688721) (lf 1135043453861691459) (lf 62125695688721) (lf 62125695688721)) (node (lf 16309215443) (lf 9298167932724164952142) (lf 16309215443) (lf 16309215443)) (node (lf 13724936103172250681444) (lf 9002857866071852417044) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14429642887) (lf 3539327) (lf 14429642887) (lf 14429642887)) (node (lf 9076653869361651925158) (lf 9150593946049359642640) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1567320846287716380) (lf 1004403883113906214) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 16980598971) (lf 8560226089090658467876) (lf 16980598971) (lf 16980598971))) (node (node (lf 188431) (lf 107214062026798) (lf 188431) (lf 188431)) (node (lf 516155) (lf 864791195288076342) (lf 516155) (lf 516155)) (node (lf 7315726437) (lf 13556768842) (lf 7315726437) (lf 7315726437)) (node (lf 8658034753) (lf 936849882931986480) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 1098992666072973360) (lf 1106053)) (node (lf 4362346525) (lf 136350717116483) (lf 4362346525) (lf 4362346525)) (node (lf 1153027620231151776) (lf 1135012670488936512) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15638257831) (lf 1099000918718709842) (lf 15638257831) (lf 15638257831))) (node (node (lf 1812045835) (lf 3359031) (lf 1044936275868319800) (lf 1812045835)) (node (lf 1044936279962468488) (lf 1008911876090257472) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 100948774286038799349235726) (lf 8265006136212335362102) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129856946281) (lf 134149814779916) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 82209907429036952849055752) (lf 3195235) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8929061901273685835922) (lf 1008898685172187152) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 48934106587207) (lf 12818907144) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712130743) (lf 747687701318516772) (lf 16712130743) (lf 16712130743))) (node (node (lf 3959644179) (lf 864770297789153296) (lf 3959644179) (lf 3959644179)) (node (lf 1116998273120780456) (lf 7895990175650529263644) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1826911) (lf 122607894986800) (lf 1826911) (lf 1826911)) (node (lf 139105067245757) (lf 9002839861568947552294) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 1409359877) (lf 3326221) (lf 8117414167024857743410) (lf 1409359877)) (node (lf 303139) (lf 963865988708352046) (lf 303139) (lf 303139)) (node (lf 15503843527) (lf 1117015864165466208) (lf 15503843527) (lf 15503843527)) (node (lf 16712016103) (lf 801715503818473480) (lf 16712016103) (lf 16712016103))) (node (node (lf 15944059559947) (lf 3506497) (lf 990895278289256508) (lf 15944059559947)) (node (lf 12684976293) (lf 1117005970372755534) (lf 12684976293) (lf 12684976293)) (node (lf 53331750412305) (lf 8855401027962940342330) (lf 53331750412305) (lf 53331750412305)) (node (lf 1153054011731804368) (lf 7305676346494193844244) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 12013723795) (lf 3375473) (lf 12013723795) (lf 12013723795)) (node (lf 7852204053) (lf 7896026197850478526480) (lf 7852204053) (lf 7852204053)) (node (lf 9076798001593970114710) (lf 1004423672578670604) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955258445950943288) (lf 6936777502612443775012) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 51129237020685) (lf 1134986279256612880) (lf 51129237020685) (lf 51129237020685)) (node (lf 7010609527555859234970) (lf 7896071240443822080028) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 123709890896033) (lf 11946156082) (lf 123709890896033) (lf 123709890896033)) (node (lf 1007711) (lf 936842186350526506) (lf 1007711) (lf 1007711)))) (node (node (node (lf 2617434119) (lf 3408159) (lf 9002956961756329164850) (lf 2617434119)) (node (lf 56628540203047) (lf 927841589735833654) (lf 56628540203047) (lf 56628540203047)) (node (lf 58829979639883) (lf 8855274920576303972398) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315742763) (lf 134149546344456) (lf 7315742763) (lf 7315742763))) (node (node (lf 1155205) (lf 3457359) (lf 134153975529546) (lf 1155205)) (node (lf 91277957943849737030778894) (lf 1135026965952036954) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1843409) (lf 9150566950839874437184) (lf 1843409) (lf 1843409)) (node (lf 16577880243) (lf 7748434233061047418900) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537312389) (lf 3375485) (lf 10537312389) (lf 10537312389)) (node (lf 65424633159703) (lf 8855301925681393827856) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510733439131) (lf 1004423673115541524) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153058410315186360) (lf 9002857874867945439268) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 6936696433977169445004) (lf 981874339434151964) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12953559227) (lf 9298275991627431346204) (lf 12953559227) (lf 12953559227)) (node (lf 1876163) (lf 12617244732) (lf 1876163) (lf 1876163)) (node (lf 2023615) (lf 8560226092389193351210) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1188959098322862084) (lf 3195179) (lf 114361557975096) (lf 1188959098322862084)) (node (lf 8486322021408760414342) (lf 927848738104918074) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8634058124478159274122) (lf 8855401021365870575662) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1957999) (lf 990868890009862156) (lf 1957999) (lf 1957999))) (node (node (lf 11745222791) (lf 3293529) (lf 134155183489116) (lf 11745222791)) (node (lf 1369155862660497424) (lf 6715317483540607893520) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 16309182611) (lf 8855419057754612645974) (lf 16309182611) (lf 16309182611)) (node (lf 139104933028069) (lf 115458653700116) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12416376969) (lf 113260637044803) (lf 12416376969) (lf 12416376969)) (node (lf 1515577) (lf 9298275985030361579536) (lf 1515577) (lf 1515577)) (node (lf 1810651) (lf 1004417077253636134) (lf 1810651) (lf 1810651)) (node (lf 16846250171) (lf 90167201955876) (lf 16846250171) (lf 16846250171))) (node (node (lf 1319063) (lf 107214867333178) (lf 1319063) (lf 1319063)) (node (lf 1564859) (lf 1080963977402253366) (lf 1564859) (lf 1564859)) (node (lf 7315693605) (lf 14094426194) (lf 7315693605) (lf 7315693605)) (node (lf 17249050873) (lf 1098979471933243440) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 1098999263142838320) (lf 1138823)) (node (lf 6510092321) (lf 138549740404803) (lf 6510092321) (lf 6510092321)) (node (lf 614467) (lf 1117005968560816206) (lf 614467) (lf 614467)) (node (lf 16577781927) (lf 1099000919389798492) (lf 16577781927) (lf 16577781927))) (node (node (lf 5033517067) (lf 3522871) (lf 111063291478076) (lf 5033517067)) (node (lf 58827831894059) (lf 1116998271643877440) (lf 58827831894059) (lf 58827831894059)) (node (lf 114912858300615) (lf 8855401025763917086774) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129722499121) (lf 738671705970737172) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 936836693155233932) (lf 3178857) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 7852204083) (lf 6715398548333900709904) (lf 7852204083) (lf 7852204083)) (node (lf 48934106488855) (lf 860268902083624972) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577781943) (lf 93469494558756) (lf 16577781943) (lf 16577781943))) (node (node (lf 12550643867) (lf 963859940119330832) (lf 12550643867) (lf 12550643867)) (node (lf 67623924949035) (lf 9150368772665060474908) (lf 67623924949035) (lf 67623924949035)) (node (lf 778319) (lf 1826864) (lf 778319) (lf 778319)) (node (lf 141304224522429) (lf 111061815083046) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 2483200005) (lf 3490065) (lf 108863597101106) (lf 2483200005)) (node (lf 1351843) (lf 1008901984982138926) (lf 1351843) (lf 1351843)) (node (lf 15503777927) (lf 1135043456814514296) (lf 15503777927) (lf 15503777927)) (node (lf 16712016101) (lf 97865662087176) (lf 16712016101) (lf 16712016101))) (node (node (lf 1206973497100812292) (lf 3211591) (lf 1044938474891575356) (lf 1206973497100812292)) (node (lf 103365502861452) (lf 1008923975214694486) (lf 103365502861452) (lf 103365502861452)) (node (lf 1513262256791076880) (lf 9150593969139103825978) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 8255348851) (lf 9932505108) (lf 8255348851) (lf 8255348851))) (node (node (lf 14161436819) (lf 3539313) (lf 14161436819) (lf 14161436819)) (node (lf 7852040213) (lf 9297978747454954586128) (lf 7852040213) (lf 7852040213)) (node (lf 189124053827673) (lf 860280997248581652) (lf 189124053827673) (lf 189124053827673)) (node (lf 113643749955257345633878072) (lf 7748434241857140441124) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 85837127663781805736280084) (lf 92369446264860) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 9224227823600260169882) (lf 9150449837458353291292) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9445746397716005126304) (lf 122607492595762) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 115457138689183988937637950) (lf 7674674290458467172394) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 10134560903) (lf 3178789) (lf 8560280139982768406578) (lf 10134560903)) (node (lf 10847144912192639614982) (lf 981891933365026870) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12175328513094792527882) (lf 7896071250339426730030) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040943787) (lf 990866692060708872) (lf 16040943787) (lf 16040943787))) (node (node (lf 1140973575) (lf 3211601) (lf 127557308317776) (lf 1140973575)) (node (lf 131403384938639) (lf 1117015865977405536) (lf 131403384938639) (lf 131403384938639)) (node (lf 15101206673) (lf 9298167925027583557696) (lf 15101206673) (lf 15101206673)) (node (lf 9224480056519836713138) (lf 9002812830075578630164) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5838921751) (lf 3506557) (lf 5838921751) (lf 5838921751)) (node (lf 101717107957927) (lf 9150512881256066826256) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029675162) (lf 1004400584444756004) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615707) (lf 115459727441956) (lf 8389615707) (lf 8389615707))) (node (node (lf 8117414155484147122316) (lf 1080953531236483100) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16980091067) (lf 927837192024866862) (lf 16980091067) (lf 16980091067)) (node (lf 1892547) (lf 122608163684412) (lf 1892547) (lf 1892547)) (node (lf 9445859000902036996286) (lf 11945787440) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 11342520455) (lf 3359023) (lf 127555697705016) (lf 11342520455)) (node (lf 128104447402149) (lf 1008913531397734458) (lf 128104447402149) (lf 128104447402149)) (node (lf 14832771213) (lf 9150566940944269787182) (lf 14832771213) (lf 14832771213)) (node (lf 7449731119) (lf 101164465455116) (lf 7449731119) (lf 7449731119))) (node (node (lf 1187857) (lf 3490139) (lf 990900775847395398) (lf 1187857)) (node (lf 3691405331) (lf 8043483056850111528976) (lf 3691405331) (lf 3691405331)) (node (lf 133605361344659) (lf 9298239994716249522262) (lf 133605361344659) (lf 133605361344659)) (node (lf 1135043461982863588) (lf 134150351650836) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12416458889) (lf 734172510832263184) (lf 12416458889) (lf 12416458889)) (node (lf 8120705081) (lf 864783497901375516) (lf 8120705081) (lf 8120705081)) (node (lf 14832853149) (lf 122606955397162) (lf 14832853149) (lf 14832853149)) (node (lf 68727732084845) (lf 1044925280752042020) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1269911) (lf 113260973285454) (lf 1269911) (lf 1269911)) (node (lf 35738222010417) (lf 963872586113663034) (lf 35738222010417) (lf 35738222010417)) (node (lf 16443547813) (lf 14764728412) (lf 16443547813) (lf 16443547813)) (node (lf 17249018097) (lf 1044938474622779440) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 1204363) (lf 3260681) (lf 7305739413381651562546) (lf 1204363)) (node (lf 15100813469) (lf 837765199141748782) (lf 15100813469) (lf 15100813469)) (node (lf 1728707) (lf 1080981569588297814) (lf 1728707) (lf 1728707)) (node (lf 66528037642343) (lf 76974940848136) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 13624254603) (lf 3440955) (lf 120958896275516) (lf 13624254603)) (node (lf 12550791339) (lf 963883583041880142) (lf 12550791339) (lf 12550791339)) (node (lf 113813078204559) (lf 9298167919530025418806) (lf 113813078204559) (lf 113813078204559)) (node (lf 111225898279995991998988336) (lf 90169885884436) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 3422724115) (lf 3309929) (lf 3422724115) (lf 3422724115)) (node (lf 3422855189) (lf 7895990169053459496976) (lf 3422855189) (lf 3422855189)) (node (lf 65426781003799) (lf 122604942131212) (lf 65426781003799) (lf 65426781003799)) (node (lf 66528440295513) (lf 11006246948) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12550627467) (lf 1008895936393117712) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124558541550665754) (lf 8264961085922410414108) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827023) (lf 122610311200816) (lf 1827023) (lf 1827023)) (node (lf 1153060609606779068) (lf 127554489745446) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 10000375941) (lf 3293461) (lf 127555295051826) (lf 10000375941)) (node (lf 1351717) (lf 1080971124630487086) (lf 1351717) (lf 1351717)) (node (lf 15637995657) (lf 8855256906177794457646) (lf 15637995657) (lf 15637995657)) (node (lf 136905372803241) (lf 828737104132898824) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10537246859) (lf 3162443) (lf 120959567364166) (lf 10537246859)) (node (lf 103365502861452) (lf 1117010368419266646) (lf 103365502861452) (lf 103365502861452)) (node (lf 15101206735) (lf 9298276008120105762874) (lf 15101206735) (lf 15101206735)) (node (lf 7986896947) (lf 1044916484390125588) (lf 7986896947) (lf 7986896947))) (node (node (lf 1946329093) (lf 3375481) (lf 1946329093) (lf 1946329093)) (node (lf 11363716799950965997588) (lf 8264979093723850162192) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 51133398212635) (lf 860288693830090772) (lf 51133398212635) (lf 51133398212635)) (node (lf 141303956283625) (lf 6936804524210208047140) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 103914386186389) (lf 878301993364799516) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723839311931) (lf 9298122869240100470812) (lf 68723839311931) (lf 68723839311931)) (node (lf 876647) (lf 1004406083345154104) (lf 876647) (lf 876647)) (node (lf 2105567) (lf 9002857878166480322602) (lf 2105567) (lf 2105567)))) (node (node (node (lf 13355835527) (lf 3309861) (lf 7748479288848530505784) (lf 13355835527)) (node (lf 100616656707719) (lf 1080971125167358006) (lf 100616656707719) (lf 100616656707719)) (node (lf 13893197963) (lf 9150449847353957941294) (lf 13893197963) (lf 13893197963)) (node (lf 1126030764498567338) (lf 666609716570521612) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 5301723147) (lf 3277139) (lf 14093746258) (lf 5301723147)) (node (lf 1071961176664227982) (lf 1117024659922944112) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 63227757748243) (lf 8265105228598277226574) (lf 63227757748243) (lf 63227757748243)) (node (lf 68727597867109) (lf 103364025614356) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1761431) (lf 3408255) (lf 1761431) (lf 1761431)) (node (lf 135802102669479) (lf 8265123208911926280208) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725987057755) (lf 11006631972) (lf 68725987057755) (lf 68725987057755)) (node (lf 8255135803) (lf 11006738468) (lf 8255135803) (lf 8255135803))) (node (node (lf 778273) (lf 1135014318951071772) (lf 778273) (lf 778273)) (node (lf 139101174472861) (lf 1080959579355742254) (lf 139101174472861) (lf 139101174472861)) (node (lf 1925283) (lf 13289119814) (lf 1925283) (lf 1925283)) (node (lf 8658067553) (lf 1044932977064558640) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1122437) (lf 3522863) (lf 8560226100085774745656) (lf 1122437)) (node (lf 101716168319113) (lf 1135014320964337722) (lf 101716168319113) (lf 101716168319113)) (node (lf 120960239353996) (lf 9298167915131978907694) (lf 120960239353996) (lf 120960239353996)) (node (lf 16175194287) (lf 103363488743436) (lf 16175194287) (lf 16175194287))) (node (node (lf 26939175837705) (lf 3375457) (lf 114356457766992) (lf 26939175837705)) (node (lf 102816619585683) (lf 9297861653864642740240) (lf 102816619585683) (lf 102816619585683)) (node (lf 16443400341) (lf 9298276025712291807322) (lf 16443400341) (lf 16443400341)) (node (lf 8121147447) (lf 9002947938064399990804) (lf 8121147447) (lf 8121147447))) (node (node (lf 101165137297544) (lf 783715955024183312) (lf 101165137297544) (lf 101165137297544)) (node (lf 136902151184567) (lf 1008898685977493532) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101304989) (lf 11409023018) (lf 15101304989) (lf 15101304989)) (node (lf 68727329235005) (lf 11140464678) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1237135) (lf 123156577386531) (lf 1237135) (lf 1237135)) (node (lf 96718788228421268288241696) (lf 1116994973444538426) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047274567) (lf 15570108511) (lf 7047274567) (lf 7047274567)) (node (lf 17248952513) (lf 13556596784) (lf 17248952513) (lf 17248952513)))))))
set_option maxRecDepth 524288 in
private def p39992 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x497e10783bd24bb062c0db525b8422242c0db884b9166212a921c217248549663b383b08b5b16442d652578cf619e42f2525587e205741b252539206250e4a28942a4a3183c322524f8f761f0c3cd524d883e141a925c195017e073a924c59d0e2a10cc2965247844a05f2922c7f1235248dc2f252438b221fb42d491b70801490620e865d0bc90ece1f783b2a47f07b40fb8178a47b08942da523b8c9e02442e3829b122a21d64528874a473016413752378c2e184c3eb5235853e0ec2919c21902f148c65a88cd9245f0b9c62f522d8ece0eca8d4c7f1235148ae3fa840ca45317fc0268627244f01c4912c91f104323f44105223844206028abc2390c1e09aa43bd15710ed488606c82cc8d7f181435f834d0b8e095c40b8914876b0fbc1da521f87de1d9c1da521d832e075290dc7db0dc21e1a16fc3f305bd48661f6821d0811485e16d92158d0e1a0c2f252138a1e14d2908c23301220a722dcc4db0ffa16e2907c44b0892126421c4e698896448c224441190021042718c23704e60da41384e1b9c3638c40808e689c37040c0828e1aa41b1f0c3dc874ea4171f743c3520982be14aa903c3ef0d8e1b2c1db514b882e194c8a59200a40b07b40fb817aa4070fbc36386cb076148061198097053947fe3648504a3fb07b40fb8180a25f17dc37b483f91fa20fa420c8a51081244630c912e90e31fd43cf4835896608543f485910cea0fac06c839111fe24144ae8933109a21dc4ad8835126247e4166810b021a1a7c35082930c02012c048802d0c9e179c14e887310e223f449e88131222219c00685c704ae054c38181eb0f6e06143a983b4a3f72004115840ea3f319d41f582e701b20b2a8fbc0e7022d47d61ef91f38fea103a8f8c7e107fd47be2c887e9096616aa8f6c227081d45462f69150a3d721b442b51e9a3961fbc3eb51e78836167c2ce8438a3c320048f051e58e7a1d143eb4119812e0a6a08ac11903e204528f1c237008609228f0c599045616e2089c22101d2044a8efd1df0be217bc87a51df9ebe17b47b04183a1b217b486d417f82fe07bc0c151dd826e13e21a9c3e906a5476e0168e88a3670f948d951bd8836017c07984389adf106c2cf91bd1add47661ab912ea3af00a489b830306d1475645391d392ba21da8e8c901239f254c42251cd82be06028e5c7630ec217928e4c6550d15471e11c826ca25f08e489751c587da1fec1bf8410a3870fb420851c18be61d0c32251bf831a1522252c59f01e612928dec065087146ee3b484eb0aad46e62c88217236616ac8dbc8af120f242448351b587ba1e728d9c217080546c601f8127005146be0ae822306fa06028d6c75f03220e7a8d5c3ef0ede46a633c87d6a34f166c1f787710fad469636a81370615076607382270221075e0eb81ed03b146362e3918d0cd5468e3038053085546860cd8028a33f0904037919d90b2206e4a6881aa33719fc356519980ca11223a8c47708951d363a887bb0e99465e3f8879aa32b45f442d519388e6112a493c02d020202da407c80f124e199a8c8c85f0481463e2e3918d9246252c486518b8d2a199a8c4c693230f193433351858c9e199a8c1c22302f94606300917f8d2a18928bec93d124d45ee38c816906d145e607f80b6a2ef05c40b58208a2eb1b4c3b8830ca2e71c640b4852aa2e308440f585a9109a257447f483d925a20f28b7c1eb11ea254c42748bf817622fc4a58824a2db1ce439f87d6a2d713048b4c67d0d59459e0f881ef05be1f2c1b551658cfe0b7a8b1c7650aad19b62cc85b88cd3183c13d835d00c209ba2dec66d0b7a19a28b0c1730d6305b410446ab8d561ef4358515f8c9a19aa8aec76f076145562df8624824f04a4093820890c7455443144a58d1212928adc3f30d120b7a3d1c3f305b91e863d087b90f45447e11e911e90d7167c2524817902e21aa45dc8fd117545663db86a112b6455e4ae892e916b252c45f4807900e22d2002c0050002180412a51559296245a436c94b10d922de45b88c0a29b193c8a65153800a000c327829aa2a31df4335514f82be082246fc64f0c9a3f02408c81111bd2466313880b9016246245bc80b116d4536491866aa297115c8a4c81510e5451e0168e62918f22fc4a5892290cb253443242d987e60b6240ac815118d4516432894d10dd450e4a58862a28324f4438513f8c02189a087c10f227b241489dc933106944e60b18167005144de0b28161005144d60ad81590051103e1f6840ea2671d940cc8556a2630364171810ca25f0194137512d8b36130422d84a4a2570f4410e840ea253226c4ae894e88030f94200512782560c2a892c7c10f7a0a8416e4bf1a24a0ddc1b88bf0a24b30341b98be6a24712f421c51218d321a5c847511f82561b2c185511d83de07dc0ea511982ba060288ac1f103f20752120c22f04813fe688c8ff9222a3d3c1899034a2371f043dc82a50769446688c832906220c9479e50b7a16e0ca41928f2aa22b0c5c1968f2e947f28fc54a899105ce28a251fd115147e0b8c4d24ff99ff2446688c831d06663cb288ccf450632409a88bc2e505d22c6285bcf1b06663fba7fccf3f20360c848344ff79ff21a5c3498ff69ff33fe434c90b6a22b0b941748980a2271f043df911180ba0184104510f85ca0ba4593510d84e60b02885c38102ba05fa884c21707fd) (q (ReplayFast.packedGroup 6 0x156297cc42d094e4bde3e5852ca5eb08ac8dc52f3841e4bc63f58400a5df134c08b52ed81b61004975c10d25d320dc45752e781ce1e8a972c7ed08014b8e01e8248a5c302b496fc44d09014b7637a879a891b1134210848ca5b747bc96cd1d103714b5e483887ca5ab1fb49688400a5a705fc0ae838ea5a346dc2d552cf81b61242966c9310d414b2e0648482a593160491e52c78eca1562962c8b1126d4b0e01e929aa5834af42d652bf8b564af64838934a577039c14f92b98cfe1e8a95bc6890f454ad633b82cca567043493686a0a5630f3c18652af8eae151a956c0db10254aae0ff8180a5531e24953c93b12014a968f792a3a27a0432950c4d10d5510461f68410a53f160c2db487590ea215294ec043253717d41245299828a05f202bc05500ae082294bc14700514a560068852a527088c8e1410f8966043c8f7528583d6245293fc10b0d3e49b641c8936a48b19f4253523b84324a0a91ac0c100514886216852ca42f036c08651f18fbe15942d451d785be45743438644a37f19fc16d51b9899e19b28d4c8a31215467e09b86d5061945c63c385ed0f1120d61f78834a2cf0fcc93f514b84724912898c233247538c671891c6a2470fc48eb51098b2245c216ec23905b93af611c928484db08e413646bf84621afa6b7c3f3242d259e018919e92cb08e4936496387ca46e24b0c5991d79257e3b191a892bb025c8a5495387d648824a8c3f3246925361f291f0929716746b741198ca604624a2c7ff0d5924f62c991be926707cc8b349098bd60902201c3e508050b2e1f582ca853308cc14c429d84660a7214dc233053523f610991308b5716442d54425882a1092215c41508550d561f4835484af08c412b42538462094a12ac23104a909461188250859b0fac1664457882e115a1a8c3e906a10e761f3839c859f0fac16742c987d60b2247bc3e522110ffe1f283fe87fb0f941fe43fb87ca0fea459c41b2245138620c84e0884f10542134429882a10a22a2c5930a8915262c985488923165c248484d91662132458c8b31161228e45988a2912f22cc44b487f916621fa41cc8b3107107ae48481ea9093242442448d192122342452c90911ed20de4848836910b22944424861914a2182417c8a5105d208e4528822801b23f400648ef91fa23ba46cc8fd11b120b647e882c926324cc49848cf9266233a43dc93310f51b0e4a286c29117251444548e5928a239249dc95312a123d64a988f4913b254c44e488992a62222487c95d121d204e4ae881291e7257447948e392ba238a465c95d1195226e4ae889a911f2574447492d925a24ea476c92d11d922664968898918724f44614883927a220a414c93d1051235e4a688d691032534440490d92962432402c94b100923764a588dc8f6f258c3db495b92ce1eda49cc95f0f6d24564b287b6922725843db490f92b61eda361c9390d85171e48785c6921b24342e34855922a171a429c9130b8d07ae42981ea90a321440f5484d90aa07aa409c84d03d50036409800c901b2034006480990120032402c8050019211610885910b5624044a98845031606dc4a887590f0e23fc4ae889b06460e7a948c46f251f125c241439b87ce0e6a1cfc3e7073d0e861f383a08a97164c2a545478b26151a290c5950a41148e2ca8522891f165c24744958b2e1252246c5970919124e2cb849288ab105c22a4459882e1162229c41708a5138e20c84e28b5316442d445a78b22169a930c21724c149661f79258a2c7166c8b145b98b3216e2915c3ed245510461158410a47b166491e5239847248e2904c59d2411490611d9240a45b0fbc91651d98c3247628f7c21523dd46ce3f691b2a403194c90051dd844e47da8ddc6d523b945d611e9174a35b0f9c8d651a3882a468a8b2c59b237545761f99164a2670fbc8ae45798af244ca16dc3f305b50b861f982e0849308dc12444a98b3e12a22a9c59b0aa511be20e846ea24f08f489344a38b3e128a250c59f0941129e2cf84a686cf0fc41b3436b87e20daa1b6c3f106d90ede1f783b687630fbc1d843af87de0eba137c23904dd09ae11c826a84e308e41384307847a0c1a185c23d061513e620f84f884d308e4134452f8b3a14ba296c59d0a5914ae2ce852a86cb0fc41b2436987e20da2892c0eb224944ae1f7912a861f08f41874309847a0c22186c23d06190ab611d82ac8873106c21c45278b3a149a294c59d0a51102e1f6840a881b0fb4206440987da10222dac5990b6944b633e912c8ab7166c2ad45578b36155a2aac59b0aa915662cd85588b6716642d945b18b3216c22dbc5990b6d49a620d9268a4c70e14931528d8bee478a8fac21d23e945ce2ce9172a34b08f48d2517b87e245ea334c2390cd14a2e2cc857b24794a262f986f6a50f01748e342dd84d209bc30982dca50b2444137860f08914a0e0a5817aa50313448cd484f909e07aa136c5c90bea4664136527f825a049c90491bca4fb17cc322927b8baa1bda473c90911cd224e4a28892a4f319fc3545277832e073a93ac26904d6003c2e48248a4e708742075271871e49be111840ea4db017493391c6a4d708940c0519980b24662934c0650c3210e2933c0ef01d600a2932c5d7003a471a931c3f10e1e05741b452618b221fb42d44ebd8afa16d2737cebd1fea06b4737511b833e446a924c15f2491) (ReplayFast.packedGroup 6 0xdc756549b847608e416d549989ea14baa4bc7ff268152563fb863f0d511b3e36986cea9271bfc17a837306a152463ac8788a7d300a493393e8a91f1bb437a9214a91b1e8c16f82a304ba1792a00c61d0d2a5004224539d81ca4e72a45c15f02f532b61e68caca9131eec3e586a8a837157c3ab87df04224de41e6941aa90f028c04c847ca863085406d94310b5952161118408a907068c3b88556a9031fbc378874aa83b1f7ca0e547f8ff21d2aa3ac57f0ff251d2a3ed2e9080551ee0c58759073d51e61eb921ea8ef1f7c2af85aaa8eb087c2da51138f7a444c16f53bf842a12bc9df54738e0e055c1aa5469871251a2a38c565037151be44e8938a8db218442a546ba54e1e2aa34c7fb2385519e44b890aa363027411d91b0a5b308440c6856125b216a29fbc21127ed441e37f8354a11f519c8478729220d519e392872b2125397e0d881b31cbd239e37e9461128e241c47385ad03ba1482a32c1690a5d518e3ab92a8a8c31bf43984131826a04c4104536f97fa30d49b78b80a8bf13942934cb38eb21d5c659545d87de065c1045283832e0ed2674c219246a4a0a5abcb571a022dac2578ce896af2d5c25984b119c92d5e5b384ad16ad516e34480f3094d503e0ab940ea8b3508c7fc52e5842e4b92a2bc75f263951562c6879ea8a7065c9164b3586e22cd2a28c21323f21fac8e988a708054fde0c5875f0ac20e849fb81b8a89f161c9f953a9921e4ea2a26c0db041a12bc9bc944ba27a042aa24c29f0769511e0ab870703d622541a9544581de099416f5443828a0534014485190a2042aa20c4e50a5550fe0258256a87b13b428254138d12504aa1dc2d9287307fc1b6543785ce1a7aa1ad3f7036d38d61908e34a8671f0c8ba8368a8631244a17c8cf1209487606883d5243950b61b28713061950ae26785b2a853064c0a381d0a84f0bd48d6542585ea0e7aa0cc1572831508e0958306a84305a4296541f82be14b2a0ec5a928374a9c3c354198b2a0f9c38382f506a6225c4ad52a98fbe4aa2817c2f5205d505e93382dea82b107c20e8554a82703cc16f54118b12052c1ed935781a2075a91ac58903ee056c0ac930326ae48d2a07c70706a550361ed840ea80f133ca03540b88c606842ac5409a81206040bf814d2269502603b807d226a4a6401454078af616ca9ffc45b27fd50160ab87072509500e0ce8208a80301a408653ff8f721ef49fec55903f221aa9fdc37b23861eec3de93e2a7f3212c0dc53f7909222829fac56f27e7116c23c53f18ad616d29f7c56f0ab14fb622680ad08f94fae1e78408a5fb15bc97e48458aca21129f4c2a10f454f9e0af9220a7cb07e42ac45c79016171a9f0c25905b60b643e593e0a70f124c24885ff270e11629f1c25905be4f860ff836aa7bf0c24183813322c94f762729172a7b7063c1cf53b9879e4ee295bc0f3256d4f660068872830f04f40c353d78ede0a9c1da40578076015c01453d589ba14129e9c6d909ba141a984c76526114f463fe85b0a79f116c2d985b103da1ee42ac53cd914a06343ab81eb0a26151a9e5c5870f3d4f260ae817ca5ab085c96a51a1833e46829d8c2a527614f1e47a8900a78b10049e1c1b92783212445753bf81b6042a9dec7f123354eee2fa828123c54ee69b9829f081e07b40f89370a76f1f1499653b583e2103a9d9c26527630bfc014536d83164db29d7c193032a00a29b6c3c526d907560cc81d490a344ec42853ad84960daa9d5c8f511994ea6497869ea74f08640a59205039d4e963dd87c30f3d4e8e417892aa74309dc946539f8e221f5a9cec67709211b3e36787d6a7371ffc20753998cee0b2a9cbc21d24394e560568480a727189c9c8c80b10b14e3e9488480a71b1ef416f538b915e4e2648385aca70f205442953858ede0ed29c1c21903014e0627285570f8614aa93fc0d90cea49fa9bfc29f265a07e490f537d87961f84200537b81b20b8c08553798aca4dde3ef85aaa6eb1fd49375373853e1ee43de83b503f24cb241ac2e710694dc699687c507694dbe0c5936d8eb20e828a7c59d229d4dae200878926d324ec45453678c824a8294bc149252d4d96896845b01e203b42aa84ed005116163f984cf0b094d8e4009340a6c3160c10f935f900216d29aec0bb0c4e202c413535b8b06087c2d952c1a5821a7a9acc4e524114d5e066814f03a14d562268490a6231d9498853538fe616042d853058b021fcc9825351a3a620c29a7c1ff02f14d36151865ea69744dc1b5534981ca124a9a3c7f325914d16936810aa6871dc42ad534184460e1c8e14187830e06da99fc70702ae148a99ec0830442044299dc4b305d24b5299cc15d06d14cde22692cf8ce64b3a99ac4cf23c14cce17180d926631004974810aa65f1dac0cd8305076d4cae33a82e526554cb614f87a2a6574bcc994d2c50d3d4c9e2bd85b0a64b1904355484b90962562991c1910ebe0e82990c6ed0f354c7e2c48502a63b06442a4531b855a0aea98cc1f103fe05ea98bc15d06d54c5602c91c6a5534aa42d553138c1e471a2dbc67d24d1161610f85850b6d4a7e10f929ea5eb1ff497a531189ca154a987c67309214c360c6856326171d5c2a4530988b61562089c08502254c1e8ca866aa5b7084496d5305845616d2981c21902960742980c45b09494bfe49a86a0a5fb116c97dc1a30ee2))) (q (ReplayFast.packedGroup 6 0x2f32573cd4f1aa6170468c8e010fa21f1c10387bf03ea0ad415880c91a861e7c69d87a30d52103c3c0869519b6320c1718b6c8b8f171c31145c19a92462c6b08e011c0e179cad4958b0b8213f457384fd2b6237c2573cd852b4e37c4119864f0832463c2388dec8b83562c2e08d848b8b1dec37345c1ab8638042f3823315ce17142e086b32ad656ec6f84ae7ab8638043e387bf0f9a53943cd87470c9e08cc2f395a71bf238343bd8ae72319539632782330bce5714ab594e4ab7756ec48b8626ab8b193c11985e70d9253966f895a708325392ae1ce012b861c946fa55c3ab1638346c285f71c021c742f382330c9e570cab586f70eea19ac4918df12b4e1064add55c3840e562c3e887a30faa080c3e6859b0b3e175435985db0d9611bc00b8e3123ce179c6f195a71b2e35b420a82c5226157061629536ab7f0d5c13455bd8096259aaddc64f10da2434a6086c10d720e446d895871c1956e667e95b78ac2340a8c5d18b1b2d538ea718240a31756a4ac58e012b6a216c8be85eb1c0e3614327918aab6b00d448455b3a7260902ad8c6b92b5556a6ad48e06ab5f207441480b68853121c21455ad99520b9c62255a99a924e54ad495ab8a023832ad4d5a90c9a37a2ad4cde90f9a1b643df93951a921d1c3e886a91c0213f420b85e71be2569c6fa8d970d721c948c5869512462b7448655a78b3a167c30085ff1ada49a46f155a58a7e14f494255a3a4d21122ab5c59d0b3655aaad0c53b2a49567e095830cab3b09fc971559b8d96551aaccc82f0175565e39689139286244a214c0530c0e10a2acad2530e69564e02d91e6917f22fc22c5591ab0a140aac7c5db09f156361728c78a32320b48c8558b8b36167cac4c0a90cba11baac3c12b09171b2c18640e38a3a146c24584892509037e06f80e3100955ee174957aab0b16742cd91baa73303949cc558383ea05f2ac0d2bd0b5555fe3e887bf0d5155f6414881caaf71fac3398213096255e69668402aaef1fa425991ef257b4af4350546f8ebe51bca1355758fd60ff2966d2cd115955ce10b87ed0eae157c1e494a526d21e1aab8d4d900e955be300804b2adb0b1412a556b825a13e28ddc41f23751e2e3ef878aaad31dc40d183b4a6d71f843ab936aaacf0eec19191acaacb088c1c591c2aac708e411b8288aac3131c253555fa4a61cc2aaec7f70e9d556e1c0836aaab3014c12a4e2b8c1e5512711c89d073d3886711832106463882711ce23066e38aa2e1c5c309c5533e049864d299d555e41e882aaaab1fdc3a387cb0d4d463e8c794ccaaa71d942a955518baa09baaa7c5c30cc9553604980b6aa9706642ad55498c02012c12a554787460c3222bc64d08ad55161ab826eaa871d9c3ce55418bfe189a404c865101154fe1ab830aa8cb1c64a32553d8872016c225553b806a00c470f5539854a067c1d7553784aa0bbc4418866aa6b05ec142817caa671fb42d555319aba345c6d6831f1a894f1610793c4aa4b0494a92552f8f320f8aa92c6c109c553bea6b8914a967193c3354d518806350645889489a7f1f9c2014d3789fa1e6a68bd5251aba53bca918d37065e345c15a83291a8134de1f783f1060e0c242ed83f3003e0ab4a598e032a52548c6b587c90fa61f04a978d171a7e34dc15a82810f3a350469c8d510d521df41628695190554be69382b5066a3732a96d14304a954ae0e683e2aa530fbc1f894c4aa4f007c1835525aa46351419b94ef85e653baa91c3ef07e2508aa90c2c505d953ce0258070a94f21844844d6b9ad653cca53551f812614ec22c54a7a94e36b28cad1950ccd542603794f7a44a1892a74c72b0c4d529ea7b94a72a1217ac6c9824110b645f4a74551d8d321892a7bd4a700620c4c6878d6b29ee3702a74d4a72a1217ac70194e92315546e0498456aa3317bca8bc03104815456687802d1a4d53a6327864d29d15426a848dfcaa27209c40d806eaa231a54a87c5ff0c494e8e05d93a322bd529ea538d5caa1b22dc22b5275847249d2a85c873105a530aa53cd6b294e54261f88d6b07e6455c13d827d2a09541e36485e4aa0b08040f98180aa07024404994e99b0253a46f248758ca621d49005501904601c2a53d4a729aa1122a53c275294d53fe092880490ef0b9c922887712a553f607f806ea9f7175413554f98bb61bdaa7bc279294d52b61f883ed295953d60268070a9e70fbc1f883f306120c1c2ea94f1803209c2a77c3ef07e23824a628daca9db027415654eb812202daa74c3ef07e6539e32e80a9055953962e38626a9c74e4431254e18ca6115aa6fc27323c5537627094db902222e2a6cd19d0481535e2cb80e503d553561f883f329a718640328270a9a318f43a354cf90ae217c42d88b5105a45f422b80b70962199a212c5ff084953363498666a997025c3298458a99345f433254c78bce462aa62c6cb0611530e04880baa983193c90854bf8bce1a5431554bd90b2202c42d917d0bd61a54a5dc6670b7e188aa5cc5ff009a10aaa5bc089030152d6360812509c152ce1f783f106120c1c2e694b180260922a56d4ad071d52be10081f302f552b63e087cf0e8d52ae01e94a98bee0922a53c3f107e650de02c8268a48b19d4a1b44cd899a4912a52c3c91299528e1f38759121d52861df81570e0e0bd41b88353129a223c453549f8fd6084c1749330a93b) (q (ReplayFast.packedGroup 6 0x462930d261236e23da9c5c7ed271623dab00c227238557fe2c3879aabfb04c427c5595ab2a16b2afdc82d2a9902f6414886681731bfc39a4003817a000c05c55f9a4a616b2afbc0e705b157d648289310d3557ce66d86e119b157c6370837720d157be097830aabdb16fca6355eb82660c2aaf4c6010c49579e00580ba9a9f0d5c6a79544abcb1f143de92dcabc7064c09c4875882e21d29f4d49b27d1523690a948ca88f1654a2348e78a62239a9d9c23d276549fe173927ea663084c99851238bc2448aaecc7112bb117162f685c4a99b179ca66517f8bce45faa31c55f28c550c6257943090ef19d443b5471842251c291ac1ef24694cae3f5932aa667084c999484587862112ac6c2112b1954f610a953ca5b3158496c55b9806a09028c4c5e72311535e1f594d6a8a30ba4a28511381de444a96ec58725b94dee109937aa677085499d55618ffe470aaadc1652b7152660ae955aa8f719f4ab044c98e225262089c4c902254f3e1e2947aa6fb083c9be537984224de2984c575261125863f98960823308cc08c48f78fda23da7e7c4bf279d171e09d85c6899b03a426645798b3615e27d2cfcf058a3e92af0c1ed03f2045aaefc213129a4ba408455dd8122576e327829aabb3178c2f09139005210d429655d788be03b425154218e325082aeac6090c161f5aa06c21d281957262b995c8aba71bfc1a955d1850e17d414755cf853e55a2ae6c09d01321e8aae5c5ab285e124aae4c4e50332155aae3c7cb0f8a1b5c92b55c583ee07bc0e855c38caa11baaddc05f041156e612f836aab6f036c257848ea09b039433b84949d47413476883191d454136198831b1e713bfe30082549d9b3b3418f833720993b3677f83211d9956c68628321206d4b0e14192c2a95b4a348f185f5295956a6367830cab1b15842d451818a624602ab5c2f50679559634085e4a79f15ac9e7553d85ce0364259944b23dd258e3f68962aa3f036c258867309254d7e115935eaa3b1ef43e2879aaa231fbc3a354038b36500aa72c7fb2ac9536610e840ca94f19ccabb52d9831a462a900c211036d463e10a84af28ed462e10881b881bf036c06f8825016d46063f294609aaf0cdc1918d569c2f143ca5a4e158b9e1bda708c37d02f9376e2ce859b1b131b2427c4d7588423622677c6cb2a7d0b766b484210c3a11246778d6d1aa60b746b04cef9bea35a421087d10f7e16742cd861d0b82352469584ff1c0e37c428785011bf235d46f4853b1b2e1aa434a8cee9bb31b2c37b4dd7855e1e8a6e3c8e3127d36ee2fb8273049136e63f292d88b8714ec2e1951e9aeb11cc22142dd8faa081c19b833106560c7c6dc8d751bba372c6de805904f20d5caa285d505b936e618f832b066235b46e88dc31b6209e436587d1040e01641ab82690612368e1d187a29b3f17341244d9b9176217a6c4c61d0891361e256941a9afb00c42f5917f1ae7529c4904d71806224226b4cd691bc50b7618483a305b935a62cf859d24d235b26a9c2752955353e00c830a9a6704ec0bd4d318062012c697d4d900e134b642c82409a4309e491c4d1fa286206268ec233058a046268dc357061132ae2f5951c95cf168c25d4add9a92171e5738cab1a36171a3a4d53d0885171e3e887bf08ee1a9c23a8e011a3a13f43e68e072b4e370c6f88de91bda1a4c20c864d0a021d2470687270d722b742e34d1d8bce381a68dcae7195633f423b859d0b3e112ca9e827f0b92478a67ec477088532ae2e08d2a821f08540874ae78b8238043e387bf0b3a07f42cf8ae719561dd43cd879f0bee0abc15a94791a3a34c468f95870c9e179c34a8d210cca248c4929143101633f46918d2f1a3649a4a888d2c9a5f1804162834304a533f62f382b529be460468d4cab95ce170470087d10f8e081c3df859903fa166c67e8cab1a5e0ad415886a90f460ed46a78d9b0bee561ca6f8d331c2a35cc6d18ddb1b1236ec16283931896157c6264d3383fa1f1c1da82070fa21e8c6998d9f1b7237646c38d710d2a0e4c1628c4e9a67081c3e887a30b32166c3c08d911ad2354c6be4d2f9c021f4410387bf0b32166c6978d310ef61e046998d250bee0abca6f87a31a3a1aa468f8d1b1aa70b1434a8c750abe31ea655ce010fa2081c10187bf0f9a354c1b58cab1a5e34c46918d1b0ef61e046998d25223e0abc69087a31a3a1aa468f8343058a1a5461f4cab8f9a1efc3a782030f9a354c1b58e010fa21f1c3df81f503fa0ad415886a923860ed46a78d9b223e371c6d18dc91b76384c6ed8d8907ee0e4c3958caa9b8f07d43df91c31bae1e046cf8dc71c220fdc34a872b19b1375e10187cd06d636fc6d58d911ad2375c1a186950e5632826cdce191c2e1e046ee4d539aa64a3413a8d77840607d40c04d539a9e34cc70c8e170f020ad46ee4d4f9a9e1dec3bf8d31056a376a6a7cd2f1c2a1df415a8dd89a770c2c1db4cfd95ce170470087d10f8e1efc0fa81fd0d5234ec67e8d4f1a5e385415a82b10d2a103c6ec83b519b60eec65e4cfd8fa2081c3df81f50b3633f434a8d31056a0ac420787a32b1a33426a7cd3b1a9e1a547034d4f8b32052c6a74d3b8b32166c68f8da31b3e0ad415885e71b2235dc6a98d9908e6034469d8d9a9aa7193c8af8097124621b445a920108b20e4c29d8d8d2b0a36726a7d5b7179934ee3498d19ab72) (ReplayFast.packedGroup 6 0x1b2c185573781d2128ab9ad70719520f045da57338fca1f9c669561b8fce586a842d0870d2a4212b98c5ff22fd41467b68f03063e4142b77c0612ddd5cbe274852aa20b04dc2954f0d9e1a1a6434b9104ae5b1bf437f8c96ae5743a4190903aa0a7336c1e68bb4a0a3414434a9052ae53195c1565709ae122eca98dc01104864c6ab93c01f06195c2e2e4970aae4b0c6c813572399b62ed41e28ca8ae4341a476c832320355c7e3e987cb2dda38c4147570dae1a2eda668cbb90ac23342b8ed55b22451e9eb4c87a697570eec1e383c917555c6e36596e4ae3309142fc5717847608dc15d57158bde3ea2b89c7c50f7a15c43cf520fa41e1844224411581920452b88c2bd07660ab264ac7e706de5b0c45589432d221cd437e8c94adf70dbcb7d570f84225922b7dc3c72df55c365cb82e517955c26b848bc4ae17172c345570985ca2e4ab6bc6ff1929498693088f70aba22aca8e89432dad5bf637a951cabe30f24af853c1841e0f1cb6193c103694f0e10783c727865b0ab7dd6112df65bf2b83c3c707762e9ab82d70105ca5c0e1e383c917315c061e383c917995be63e987c50fa21ef4b7c56ef8fa61f143e887bd2ddd5bfe1db83e2adfb3404b088cd8adf70b9463e56f985220a2c1c096eeadef1b2c89756f58fa61f44b79c09b01320822b78c133074a0c1a27bc4f70aad5bbe91b8270accf0844b3356b98fca22544478907127e5ae2b76c6090c260a3ab75c30d06d95ba6282850b0d921bdab73c41f0a055b96b4a8506adc7107cb1656e1a40e1bdab6fc1f9076d5b7611d823d151258a453456db8ade154ab6cd6ab14955b5e36c8732ad7707bcb5d5129a2525242b6ac18d03d55abe3ab8563031a5aba884c561031a4422b69c56f29055b462af8bdaad9f15c462c56cd8ade4592b65c211031657d48d4839aad931f143de879cad8f15bc2ab56b98b4e1cc42ae96b8a87708ec11c823d28755b1646888aea447020c0ae838124455b0e10783c707fd5b0610a84af0b5959661bb9658ad7f17542ed868aad5f06dc425c84b2435452e3e987c50fa21f2c92b914b047608f4b5756bd8dda5a32b5dc1ff022d5abeb57836cad731b64a8e56b783da103ab58c7db2d611e2e2d4941d120624043d5894312761cb434a878aad6b07dc8b156b385ea240c47f88931136524c162839aad630844b3d56af83ee0edab56c58903ad5aae11c823d06cd59ee1e685650dc259ec2d456a9a9461d641e2894f0f0d5a9e3048644a86b4f3c1e2818b28695a96216968aaacb1a14ab24f05a10e1a5c34a907d08764212781cf050d2a3c0ab51c7bd25155a8612d8066ad3f5a54a324e539ca63ea47b6569d89ce14aab49c38d2d255a6e2f29699883e106c29356978dd61792b4ac23d083e1b542f253fb86f64fec12c8932ad271ef43e586430e9d5a461ba80b8ad1f08ec11c95f68f4f44e4296473789ce4822399c7370f4e1ccab46c5872a395a2e2738526ad13139c8b945b9844a16e2b43c38104e15a160cc81d0ad070224148568181ea0822b3ec6e10fca59f2b3fc21115e525062ba855891130bd437f833b1112221c0f0967e91130cec4438889113625041cf87a50e5d59fe44795d2acfb169cb3dc9031202250c49d87310f56486ab3cc4dd0ab559de3ab818d0f0e212c0db439d8eb20e72b3ac589090559ce2fb90f4ace315942af8af32b922d2ab2ed65d0e6159be37f94a2acdb164c92d566b8fca16b2b34c16906d9599e1e69648accb1f94370946aa8df243440c452182ae1482a35c56526f20f34a354e6182ea112a72dce610642396a92dc3e928dd3dae92d85aa9e6b1584ae54ecd8fca30ca750cecd1ed63a841918f34acc722ecaac566183da155ab2fc56507964982968c7ed25a223dab2ec93b128157d63f485acaae31fa42d34fd18ebe506272ac7e92bea16b2729ce530d2a39527d4c0312ae13e967d286971f520b147e8565b90da4842846c7810efa42327dbc2c51f6d59661e39260acaf0b14aac9145023159560b4836aaa5b54b442b54c9a992216ab29c64f0cce5946491892b10da21848a98240aab3181caac564f91a2124ab0cc1332c3134b64408d2cac9b083c1e5894ca32323d44544e398b124c0a713c56f08dd08a611484d7022d388601a9191000506f611f8e211c4e0c7c71c41bb8376076c0de564b806e0902b24c56526f247440de564799b6334c5da8ca9108b1f7c4225645a4d246f416c56438b121202b20c0a908f958fe1b98b2cac7b1574241563b96222c24b1cc4ad161d420689090810d2a41fab1bc06104dd58d60988506ac67467c1b65631899e30b2b17c4fb0a5558b62748028ac5715d43cd562983460edab13c065238d0d76030835c9edf133c2254f6d9eda1a547b7562598661b8461a562391122242b05c0eb2c15588630095492c3f218c312561d998612bc669561b87fe350439a555f8dc2557c2d65619874a0c32b0bc56f09ca140a87fc3230e613bf634a90d89df73bf477d50fd85ea574a786d0fd0d2a43fa77ec6990d2e3c3277dcefd0d2a3beab0ac7db0dc21cc2b09c66904113c461918f10ac1f208ca7a4f7780da208443948bb90d222ec8d1435d86ba09ba7b4cf690d2e583a7b4cf770d323da2b08c2172715583e34a8f66ac1b00bc716560b813a0b62b04c5890a15581e1e9830cac0b1084224560390da)))) (q (q (ReplayFast.packedGroup 6 0x421c37f82150f7a4d043f287c50b5a240c4a187310db257fc6dcc2151b7238fa5adc42316b6421e255907d8112112a5adc0d116b5394ebaa8b5296b7263c7b987bd26820e0459686ff06de1f942c88423015a1f143e58e530a6202245a4922f2492507c0af93e7241210d434591a52df2195c15a83b11f6e0b94b838b5a9f6f19bc3e58af3167251041e0925b1695394e3de93412e1a0e04596836f0fca16b44858e5311625c22729c6ff0f7a4d04481890b128622c405c96150e625e043108b530db202247298f8d8f8a1ef415a879c9e0b0f0c6544b5196a20ba4bb24e5587721e7a71fc7e52ef259ecbb14db9ae0a4e2a64acb4f2ec22c924c7cf730f7a4d042be8e4890e30f742c388708afb4a84211c7bd26823254304861d1ee61f2c31d86411c92108c2be837306ee02245a8955b2932092c4c79775221d263e7248377147e1f2c1b996d916a20574b0d9779267202b433787e5042a262c62e8e5501b2263c91886fd0a6216b448188ff1202250c8e991cf0e5a0b3c19783292be60a4c0da8185031651e4654498b8f960dcc1bb8b51267212cc4c7898b2461263e3e5920902fe47f4b4a919f0276195cb3394792ec5262e25982e7042a1f941bb87c50f7a1bf429885ad1206250c39686d90dc20ca4bb18db92d9e1e6a2bec64108463dcc7248c950f7a02244c5910f24d648f4bba817f2dde0724143857d0a020ad44c797792ec61b841e69068931f0ba417195f11905262e06882150112190451f863b0c12187405687cb13165d7c4c7955b293209dc71f8e5519163324a0f8f35087641f272ac7cb095e330cbbd95649c7f08543e584b319163324a0f8f351e09322e3f286fd0a6256524c7c61d131618243e58c8b18ba263ca0f93e7087610d43458cc304e2195c2578fb71f19263e918898f0a6212ac71f4c8b8c3a1f2c259898f283e10ec837498fa46214c4645498b8fca1f2c17482e3172a0f1cb6188af10924b6463a86db2cbe498464146db8a624d6466444239ee619047248a3f0c76325430480ad0f965da48438b3506ee5aacaad815d26725dd40448b4f1636443cb0d8af308462d24904969f02fe47f4b4a919f168e04ec32b9479095a5df2211c6090c3a14c437e8377131e262c3e596ab0cde0844bbd95650bca2d1c32384ad0b5a395448188ff1286232c39693490dc61b8436d84232319421e7b986411c92325430e87bd2516443c0448a3f0f96421ca0f93e7241205fc21a973f007e04b4bc1c0c300515df6b338b52a10f022451f87cb24625df4b55955b02ba421cb0dc0bf252e48ca843d7690a621bf439a89491162251c483961b2f022bcc10890870b595e06b61977f85ca2bb2bbed2310a621bf40688c8b2c36421e34b9086ad3f1a04216969eaef75aac06180cf22455dd63e5949902ba089413e8180ac7f0dc46204b51aeea324259acb352c7e2d4259ac37716691dde48787770e595de65da977785ce2e2abb1ccdb05ce3182596cb2d2ec62ccabbac2e718755dce3ef95caaee30f74438576f86623bb2bb6c3c9078e2bfabb5c57b08f15da63f387e3169d5d9e4d182e513195d961718c3eaec70b9458b561b95f6586c5a751b58f8a1ef48da5761aeaa0b94b2f8afa992b034464a575d947e14c4bae8cc8aebf2a4c1738a24aebb08643e5941f27ce522c21a973f252d5d5659482e516d95cb607a8130adf74d7c23b91e0992b5a8c64a561b841e586a918ccc916932d2458f510fa21e5cb2664d75505ce0b8c6644c95815a32541c3828106de18247b9863b0c8228fc72492311e6a443e88782e92df53cd633787cb0a621f9410a975d05ce0b8c06c8bb515263324b529209283e330c2728421095e3cd4666575d842a19bc3e597552412507c210842d0d16195c15c83b92c9e317462a8b8b0966036c27295cb2eb7158462c564f85d223dc63488af01b612bcb27575598ae0ba46375231a4625cb6bb08b64a46319bc3e585310fca48bc5a49209283e1084216868b0cae0ae41dc8b5b15e62d3c5a3821109ca03942568f3516952d6e17288f715f622bc272884925b22d825a4cb4905ca2d6a917cb1b15da2c7cb6183c7241213944578b2110924b62887ccd305c631ea724ce49221e33641718c80a21f443c9174e49aebe2daa64ac3870c820a04142836f0c1218747b987cb07023254b96868b0cae5d5472482b924620ee4869810516ca2d3c59982172eb55cb6222838106de3dcc21697551c9248c4b9697330e6a2524458975d2e132d3cb618afaa46348c40828b6a992b0e04320836f0c3a12ac21d941f2462322cb848c9519a62d34b7dc2e718b5322e3f296fb042a16b448189430e6a02e437e972d05d2322ab7dc7e52df6251c48385ad2e1b085cb3f56fb8e6a02e4597c6fd165d48c6b8696fb2461586e1e3961aaec32c8c1728b4caebf443c5a856a58f965a94ab2575d820a434abadc6ff2c355d660968502aeaf467cac38504aeab434c34b90e6aea710c40334e3f9c7e041483e53218f8a1ef499057518d9244baba7c7db19ad415e26c847c9ee7021cb9d4f099e123dcc18f9056a8ab1f143de83e128a95d3615280aaae971fac1ff574984fe09d41b5574789165d168cf8506ae870da413c836cae830294b94573f8bb2177c345573d8fce0ffa856c611087142ae856869521555c9e9d897272e515cee2698114ae73) (q (ReplayFast.packedGroup 6 0x443c1f1878b057a56b45dc82932be5222616797171ee61ef49a08a3f169244a44444b498f8a1f443e58219032e0f5494181cf07660a940a48143252e44d45b0945c91133dcc3de93410e4628fc16797170f9622245a4949902ba4ce4180955b04c20bfc5ad82bd05760e9412182452e9200a4ab291c9015607c488c4b5b86025c5c1d1972704860b025a4c7cb0f7a4d047b98e49221e1cc43c582150f8a2cb41b98e3f0a623324044924924124f9c8fe91a50d16195c1db48898f961ef49a08f731c92443c39187310f16085451f82cf2e2e1f141b783811c7e14c4664941f249248249f38435234a5c2c3458f350cae090c8d083b68f171b8417182e906ee55cc5ca96b10db631d2398cb5b05d25d8a391cf730f7a4d0488787310f16394ca2a8f730f7a4d048428a3f1c920b3cb8b87c50f96421c1e08d87169e2d24391855d0ac21e6cb7e8b4b0db2502cb9482bb047e2224a4c933904c2467ca144889a10a392459a8b2d27be0bd4444869520491c8e7b982cf2e2e1ef49a08e49210a421c6c38b49169e0f040c5970d07ce1f942c88a3f0cde1f2c7db94992672556c13082f3233e44cc15d823f048a09dc8909429169646b43af88a11146256c48387230b5150a63e285712642154c32a85e4a2431f143de91210b56240c47f888b11360cec8d686d92c562d2a899d19f05e61ef49a090850782062c3f28a3f2e2e1f143e582930cae539cba0839b2636156c45097271696241c39b958d0a6248c27dbcb4f163639243f28591166a2cb437f96b324b616ac5a586970ae2422a5a4c7bd26822c6c84290870782062cb8683e70fca164451f866f06de0e0459686ff05ea496c5a5857126425bf4ab28b4701ca511c5a4815f1f6d361e3de93410782062c3f287cb06ee5b0c45588a71116224c44d8d87165a0e040ae933905e60e6c14982bb047e5d2419c813b02fd361e37f82f5284e524c1a9940f073605445a482c528822c823c5cf730f7a4d04842910f1c920b3c3e5878b07861d646c39133129e486c2ae855f169650660cc9302a2671ef49a0908522661f942c8866f0f96528c37e86ff16922cb499c919f22e544ce3ac83c30fca16443de93410f8a19bc1b78381165a1bfca0c94a31692253cb38921a9b0f08643de9341210a1d641e186e10fca164433787cb06ee085ca5288ab114e22a44a194a31276460437f921b16922cb42ae873707024ce4a14830c8e633dcc3de9341221e28fc16797170fa61f143e887cb0e62394c3c58219032e0f5494181cf07660a940a48143226a4a5c1048b6180ba03c4a4c96bf06151e2e72486e1221e1f94b8690870aca0f345b08b4f0f1639248878b61169e1b842988b4902be4f9ca208b471b0e2d2a5b0c5650dc20ddcab996590a622d240af944122662d82398cf730f7a4d0472487e5147e0b3cb8b87c50f960f5c3ce879f05820af436c855d04860a9489a961528aa5c342d48903128658bc39893392ab64ec2398ce49166a1cc2b17c36f07021cc6398961b8dfe2cb2b0ac5312c5e2d22843d08715f557ce88797790aca56b49b6818b1142241c42493790206462a842d08516814a9e953921aabe314bc54353218ae24c8273ccd412c2938f673c80ff1c790ade11d8237056d56561e68b52a7970bd449c889d279d4e2e8cf9464a45f014c12b4bb185c62ec463a95c919913c161e48f04a2672d2c1728b20a2530f5c3e287bd2795421ebbf8af2a10b445c59c4e239c4622427e8c56926bd2d46894936c965b2d445964bb987820f0c5dc4841908224827c6c7e72e9d38c606d80d918cd36e61e696ae992b06349e1457d85665bfa167c57d059d324e1b982e90fc60b9c62c8fd118892ec637087db04260ddca528d4128c10b3e7b987bd26820b3c945910e96b75d8c1718c82931f0dcc649498b8abe2ec2211ced920360c7c79f42cf8afa034421190871c62325410a8b5b0f7a4d044c787e50b42108c056866f0f9616b44c588ff120a474c89d8db906ee0dcc5da8c5d16a20364a4c8109049601a416782911f1a0a4c15a97632c8e414caf98565283a1d5cab48ccc9b7332543de934108462d6c718898b042a263c3f285ad120a44ec48588b1015a48bc6dc8b511f1a01a408480d918ba5b0c5ca4f8d8f964ce43e28291056a0ac47c64e31992a2d6c3de9341131e108c3e987c50f9614c40448cc92dda0a4414791fd283e057c90482b505620ed421a919f1c61262e3de9341192a0ba4bbc8b5b131e1f9421180ad1ee61f143e580892dda0a4415a8245056242141b9898b16a21c9c34a933928d65d8c7c6cf8d0d9644ca64ac0d116b61ef49a0898f08463dcc3e287cb192a14c40448b49052247f4a0f815f24120ad415883b5086a467cb8f4c959ee61ef49a08c9516b6108c3e287cb166a556c99c977b01120a4415a82b12267442c8fe83b52b3d32562118b5b1ee61ef49a0898f226644845a78afb192a59642b08b612e260ad4b4151339ee61ef49a0970d131e1f942d6890b11625c24842c423210a2d6e3de9341131e1f942118f730f960dbc1c08b5b16a21bfc917853101123324924941f02be4f9c9048421086a1a2c8d296f90cae0ad48999261017e5d72930d38b096649829c5c5910cde1f2cb9a938b1952510492d8ccca7170b8cb275261842a19bc3e582e905ce5de462a80db2b965104bad522f81a2) (ReplayFast.packedGroup 6 0x12deb3d85970b22381425b88d711aa23b425a48d7916a114c23a8de6896f382c69484b71bfe165c2c88e050d2612d446c891f11ae24946ca94c70b7e45fa25bc5f51abe12dc19b8d46896f17d46af85cd2f7600d42cb8591096e236c41794eb0666360c1908dcf1b5e04acaa3567b9c1638146fb877b1b2a165c2c886972cf612d222ac5970b261152bddc1031b295ee604f8028af6f027401448ed8d2e3652475c8dd11d5114e2cb85930c9a114a212c5970b2a1092299c8ed0a6511560498454884f04b4014418f809a109a04ac86d012a0a740c7880483bb16340ee57b58fea102a22cc64d08b101be016806eaf6715941e5933aa47b1fe491e57b18fd216aabd7d2e32f5b172498a52d1842e4b42bd5c3f10e1e1f5abd4c2250b6544468888270af475e8c19b83211d915e9e38a852caf4b107c2749266af473a7c1918f30af431b3c1845613ac264572368c6d10d9a1f5abcfc7110fae1b4429742edab6a216c44182ec9a5b34b4176579d8c1e09ba362c6c70d8a1f5abcdc767076d051e0a3814f24cd5e663fb919aa56b039495a57978e161c242f257958ce612c434f435384260d4a959c21301b61fac33984b125655e4e1c29316aabb10b491081ff094d51f631e955c86a751f408642f785ee0d4abc8c2e929255e3e317978eaf131fa4bc44d518fca0ddc6a89180af1f18dc8e5578d8fde1e6abc5c42d28b55e2610a84b30b595e1e374951080eb1c34296407380ea00040395785aef22f7c58882e318155e0630a87d6aefb0dcc596577ba40a0742bbcd77905d20b94580577997aa0b9c58357758ff216d20a4c14902860fcc9338209032a4a5abb4d49b0052499c02c82deaecb303458982e918655d8e11c82e0aec3084cb2f56a180ee5a82bafc41d090136262858d890a095d761098400aeb751f4085575582ba05e22c1c21302124ba41ff421f8b06087ca154bb18962527a36dc23d02b205745d841dd87c21e820edc1dd03b61b6a5a4c8ab114e224c44d8b4906a55d3e3e287b90d515d06316863523955cce2c387a0ac6705a4a10917328a658ca7f9cff71fe55c9e3e287b90d595c7e0ae836c85bb0b747005713844a1fe433653298fd64ca41fe570d8c7e1fdc35757098c9a531aac0c7e904225602b83cb7117020b945bb41b3835e06cc75a56d988365b62b82cb77181e0f145fa56fd877e2f32b17c2d32c5d336e3f487df19b55be65d98cd70ac6332a67cccf91a06158c5e256ef9862158c5bf4f8d8fca3e32b4ec7112d395bb63f19732ad171c44b4553498cee4d22b2ac5ef2b711cde3888736ac4f1c64b2a54538c32589a264c16309910f661ec9452a8031a4ca0055a58b265692071c59701c54f362c993cc81bf023406f544f897a513a9b2d41526c939a69908e68a41f4c8490756d98c221792b6bc7e50b515b3e80887290e564062b5cc54f03495ace0b78208ad3f1824345569b885a5082b17c0592c5d5a0e0fb8556816b029c2a881a48017002c05a567b91ae24942de4bf9831a062c5fc46138c2609aa95fc7e9257e1a7ab3cc5f52d4d126630884990d15597eb2f92f0ace330245f68375185d597e9629012a9c3025ca70529580a64a52b27c4310889591e2f585ef21e158be30991c6ac2b04c40d251c9893a4722af9d13503013e06026804b1f0157ae01b8e24a59b1fac96692f2ab5b06342b09200aabf275c2b08ac6a9271fac20154298dfa5b5a809c7eb0d3d40467f490110e4e404a960c7e925814f9e10b87ed0b5a46dc972469d8fd61a729c1d2c525e14c8620d8448a637106c2225261819211f28d4c1370a0d468614f819707aa0ed2899c29f07ae0ae2894c757031a158c2a34229819208a2890c12d0dad44669bc91a926d9421e1da95eb076142164a488b12d85409639b969a9f6f1f94aaf4f35830a59e273ec2af051538fe3708e238fca14c4afc9180999302241474c93a6ce0b3a5d8c30b0bc244d2444c1031cf91e2e0fb81ff015644d2391c7312e0a0f34bbc46db9c46574a167d6a31ee61ef49a08e49059e1c8c44486db28aa3dcc16787bd2682392439188890db628fc3e5878b0702057499c955b17620aecba496bd07021f2c99c959f22152ec6b8b865726365af4b93478b8f7a4d043918f73059e392488788890db61e2cad697790782062c1f382152e2e2cb437f837305ea2ec41228c9302a2057cae992310a62511c07e96b8976322247b987bd2682392439182cf0db6443c3c58b2d2b5a5de41e0818b17620aea649c66f0b221f94ad686ff24b628fc3e58c932aca0bd41b983e7042a38fc17380d91992333271fcc5518b2036c664d44728823322649c66f0f964c8439b8ccd192648c25d8c2f51c920dcc37f910f0fca1f2c149839b113e224ca0795d319920544296842127ce49823c5c7bd268228fcb8b87cb05c60ba41bb9707189e2e5447b818b1156229c449889b0f162cb41c0949926720984179919f235a0e6c63a82932852091415d478b85ea503cae9942719920544a208c748db71ef49a0910f0fca164433787cb0e621e2c10c86db2b5a0f0c3ac8bb116c22cb40ae8d8705765d249c14d878fa61f4432b82ad2e8202841044b6187ce1bfc1b98b6097630f9c1b78381165a1bfc5b0c2f512b6225c4518b5baba62d260f0839e8db71b843e287cb05c60ba41bb957318ea1b6c5d8478b8e62))) (q (ReplayFast.packedGroup 6 0x30fa413cd9303e621041f783f3104e2adc1428a8f17a52ade6ae82eb1a2e36b41898dc0951f07cc1758d171b5a364c42083f107e60bd45e8482785d6345c6d68d271b2607cc4208d8107de0fcc15a82831b9a0e4c5e942eb83e636047018d931082577443788651ad655646ef81f31b02380c6c988412bba21b4491864f298e37f421f81f31b02380c6c988412bba21cc4169503015a343ca8a917883e7364c5ad8d2705d603fc68781f31aba0abc6e68cd31b5a46dc67241f39b262d6c69382eb01fe343c0f983f307de539c6f28e030c9a35acb2a8e5910ae1a548a18dfd2ab22ada175cb5b1a4e0fcc1f794e71bca380c1758dcd055e37ba175c1f316b635ac1f883f307720b046698dad19ca0bac5e894ad16910bae5ad83b90582349c6698dad19ca540c17580b7236e5452175cb5b07720b040f98d93104a209c8a18881198e2a3c1754ce5863635120f9c3f307de539c6f28e0316b6349ca81864d1b26339417382e301fe343c72c8d5d055e37346698dad03e624a44168e09236e3512704c033035a02ea0f9ce0316b6349c1f983ef29ce37943268e591aba0abc6e68cd31b5a364c0f981fb07da4544a6385bd1c1237f43ba8e6b0506073cb824e598bde4654b2a4ce596b6349c1f983ef29ce37947018ce51bdf3574b2a80352bf6217a672c3f307de539c6f28e0316b6349c32682af1b9a334c6d68def2a2a3394aa68e09105e24ac8a84def9bde0abc6e68e59236f39ac18e8e089cd74a3413f83111b8139666e683f307de539c6f28e0316b6349ca81864d082e364c6b5823103e607ec1f883ed1a8a073c019811f035a5534412882f100a24ac126866705ca2e6a6f7ce030bda179c7048dfd2a5236b49618ce587e60fbca738de516b6349ca8184171ad608c46879515009655344128805024a047c6f784ff1a892d6e1588d5d05662d6c6e64cd3aa52548c70483351a89331e6b5827f0502343caa48dfc96b702b468b83191b592d261a18dc0956f10fc6ef4a8f87ee3702420cd6b058a36020d9c1b31cb206c473546c38466024440245fd84624a521a8d17d23090bb635c84e283cb54b412041db86e60bd437f87590fb61b8455b8887127e253cab5833b0e5e1e142f381db113e0e7c0f28b610d1e17f40f4c03729c5076e37087590fb60bd41b98ab7129e1e143c3855d0dfe24fc39785e70c3a221cab5833b006e04ec5a481db129a20c41a0871d11260d44ae9940f0c02079c0a881e902a62d84337868f0c9221045ad82ed0d860e1c8c146c3845e00dc6698a8f198e1aa43dd92092882137466586c30ac6243441d814085db4d7c11297a90b6a05ec25587fd00d2020c5a7810d02120b1c1764b5b96b64d7c1c79246908315940a088410c492d6e6168c090ffe1aa20edc37305ea076a55bc88f11362d6a3d7c565042250723d4d789236e5e422d8c6f32d2d11b61f986870fad077e364920880af015c2bd84ab2f52015e2d880570b2e16542c88cdf156e4fe45dd846d086a10ccb63843f0b2e164c2c88ce1154e2a946e7859519be1ebc0ef87a909ca2a9c55286d902be48243868ce52f9a155c2ae85010ae205ec0bf8ce704460dbcbe18cc0af9b0684a219204af8f0684be356c78b2a16442cb85b119be164c67084e508da10d45538aa50956112cb6381a1033a00a401d97ccad8f16542c885970b62337c2c98ce109ca2adc5538aa508da10cc6e796c6af7300e4bdc446d8b2216c42cb8ab7154e2a942ca8cdf0b263384255844500fe11b2be6c56f0a095f2e1ed939aa7f316c42cb85930b2233842bb93f8af93057c9ffc21902f54fe606884ab09052ade70280570be62adc2d88057095617cc2cb85910d56338a676d3f90f0d16c667685b1095615bc9ff57c387964fca676cced2abb12acaa3c57b2f5133b625585b10b2616442ca846919d94fce3c393692e7916c62d893f300ae12acaa345b1a7e610b49f9968b0b624fccaae85930b225f0cbdf8ac3158a12acab284a703fe1174bd385e4af87015c25585f308855efe2558478aabb4fcc255934388b610b49a153f3aaba16c42c885950b2633b425593f2a9b30dfca6c567b9b9e17942338558aabb16c42ca85910b2615bc67645b18af616c2aa3c4fb0b1d16c625585b0a7df068c3b883b29b430e2c2054ab78d2e1a4c6d046af9a821cba2c7c42d2f7d12de20e954688d31ef43dd955c840b18f435740578956015cb3d85692f51015e02b97c12cf5015ebe1967b096e163c2ca85910956107c9f7844509ca2adc27684eb2aca128425384690aa215340f8820500ae142a9f7c41f2f8659ec25b85950b2212ac216842f156e373c27595650bca119c43581f927dd5f1e0ce8028af8b16442cb85952c2e337abe1c5970b22165466f96172cf55f062b7850288db1394b45945f0a521f0c38a81f722721794236855aadb71184b6d57bb88b621aab3dc5970b2616542c884ab2cf65eec6768ce111aa5efe294852703fe1f2c25357bd8ff24a2abddd67b0af6140ab3dd67b2d4b0894a03567b8b22164c561859719c21654676841f096e12ac46a96a5094e07fcbd392210f961c44250954788ba17929f2c4a109461f2c0ff852ea687128425187c527c9382e0d193429b9f1da43b685e49b5f182c38885e49b071fc435648eda2fe365246bc7f90b6123562cb85930b2a1644676842d19c1) (q (ReplayFast.packedGroup 6 0x10fc35597b92c1643345ef827f20f21cac3149603122d347601e9641005102de11d805b083600e4bdb409d9c42023434a85e7087a3de43008625123e246c46c917d1a3a08ec04e8f551eb202dc8c48f52813b347411d808d0d2a179c7108f790c02189448d917d087a016c20d803d013a00a486980a92312432268ec08d0d2a38847bc85e70c02189448b886d22860d2478b809d1f890d26162864f1dfe001c14d40b7887a3d5402d841b2f72398c8c2866702063c5c32384bb097202a42d184851c4e3d6a04ec08d0d2a179c7108f790c02189448d917d122e21b421e805b0842106c11b803d0052022c05b97b9013a237c68e91890692399268ed0c7119f34747e140b78d2a179c3008625123645f448b886d016e3a248a88fc30152461c86340b78116590434a85e70c02189448d917d23122484442891f11b220b448b9143016e53321a4c2c5053502de02b864b0c92193c7338d7f020616f425c80b709760bbc1788003209a00042d283cb11a6233c12b88b10f6e0d2447b4f798bce10f402d841b1f323e6c7898237007a00a47c5862b123645f48c48f9701523de432794cc9f171cac3928f8b1f463a1e13f94aa9c43023434a85e71c4237ec1204e218836016c21e808d1c4200e434a85e7087e1aac7d28f990c023a1c3128029122e02744368fc3058a454a7d2c0370836016c21e808d1c4200e434a81f3087e1aac7d28d6d1d563a1c0148099013645da7d2c695087a10fc35586011956245c48d914322fa00148c482c51cca3a1e0448a069ccb00e402d841b2f7200a404e8fc09c43179c71095b504823994744802b0c0232ac48b891b228645f40029189058a3a1cbe18e669c431a542f38dfb90b657b442c408d887a10fc2108fa52c8e5de486b8f9f1bf637fc8788e8b02061a5c04680352caa388442f885b299e2364441917d09720bbc17885bd209a5b14b265779887e3e9421e805b083600e4be5802904765de2be5c09d2ef3435c7cf90f1236e3f227d2c05b08365f2c11b803d00525f4421e841b00b608dc01e80292fa610fc21e97cd1f4a02140449779160253948f092e317c22f742fb84b322021b845f197d587ba4dd2be9c0a9013a11f2be8d26705420b62be7d3ab20995f36042841b00b608dc01e8029087a10fc35580891622030c23e848308be118c2c3844d0aba16242bd8c15184e30d45c08c2d031a1d5c10687df095e1522be5c43f1eb95f0e11d80a900515d8e21c85d308dd5b562c3850aada71c3c1b64f3b88360b6c95b82d9011e1f2c85684f524cd3a96752831b1e75023e2ed808ead8f106c21996890bc95a5e20d84330e6e1792b35c1f105bd13d620d843302c614ac27a85e4acd32c1c1ba8b02aca70b0404e82b8abdb202c8be95ed0c4911ae235886aac2b514c48892b722f649a2afdd19f22f55536a21817caa5b19f4856552982be4bbe386852a81c70fac0719348818f031c9775515842215842d5550b842a59aaa81c3e90dfe24520fdc3f3044a453c053932d043e07eaa71c15d2c6d536638c9668a7273f8418f8ec2951f33947b043f9aa1653021a3c2232ea90b1e153876f076d023e1518d6e811b595442d888310be20b442b91430bde00d408186971c4202dc17782f11cb2001c046808f058e083c1fc85bf0c96095c1a383492509220630094e889bf013420c8807100a137ca5c486f951e49a2432c86f11020bba311d3932b69094e34a86010bce4544162886f10ca202c44082530c460dd4a90515784de455c02e87a2a96f0c8419983371d8d3b5e76b831f066240d276bcee706323b5a463c0db041e0f942cb97912af622bcb6a88c6a95b07fc0f8807f029a05eaa48c22502ba0e04a5b53f98e1e5e4a463c8ad126222bc468883705d21fac10997950ce6036c2f3849102161934057866b118e11629e3c38729094e7e1de92f2a717062c1e281b89b431fec6d0536da71645ea9aac2110ac25ec49e38546a57b2c541748c0ea52b47fc37b51b78bde0b1434b9652a2a30b14aee4e6b97562ee45d14e0387ba103a6fec8af11a212c433980db26aa036c25888af106e042c23fc0ad08fd37be17a901a9bcb16749cf4ddf86461e1a6e6c4e52da537063fe84d50d591e0e17484b12cbd08a607382288e0b226c2b2875903164db41e294a3292245c4a3887030e0a44c2336c18b073516ce10e97ca833b0674276855483f707f40fd81f903ee07b433685b30f7615acb0a852a884f00ec21346df8dbe198c3c14dad8fc206342b193c49763036c5d845498b564f1c2a44d938ffe102a6c0c4af26f135761ee97b49a8b0c8c7954d278786076a68bc7fb29b1343e3e287d10f7a57548e0463985ce19d43f4978909664af2318c6310c721792672c23f2f46334e821831f1ded331e2f590769873174c2e5864496b7175c2e78644969317642e88644956f08ecbb14a8fa2e62442420c37707921b8419e48278c7e1fdc1c1874e90131c3c1b447c18e1e4c5a175d3af039d0a66044817e84ab202412a41f39ad60fbc1f883f31b2607cc6c0884105d6349c68b8dad0f820a6415a8dcd072630e45e983430502370214ccd931ad61f044138d0f00960bac68b8dad1c0607cc6c0864f108235742f780310482215c436914305320bd412847c185d6345c6d68d9303e6210470183ef0fa61f041f883f31bfa1aa434a8c4f05ea) (ReplayFast.packedGroup 6 0x30d41dc95de91d310f421f86ab182a036c056836f00d22ff446694e52e26302c61683bb0fda160a466c8cd2faa0e3a471cc15095e30b2046c43d087e3bf41678e67011a0dbc21f843d0d561084044808502ea2f7cbc28b1123c20df4a728c2d17de30cc3f286ff21923bc48808c15085a307c0ab852311d2238c44b893f21fe503a880c4af21a543263f2821501b210842988c1f09d210b42828c150aba19dc25795caa11f1d9cbb8508395f60b8c5ca5081a9b23da609b91729ccf09e4a2942cf81120b3a732c1f10f7a1e8a6bfc4e90a09347615080c305750b3e167842d1a3a21bc488917b026e514c83f80b7233e016c20d829f057600e4bc14d1d859e399c21e843f0d56016c0468163010a5e1468e8e651afd347616784e901190b3e8478e67087a10fc355805b1a3a42b434482cf21053c362ba91629a3b3474046801f002610fc05b82891cce41fc21e86ab0836021489a978505be39960f892989a3b10f49348d1d094a0224a294d1da11e399c21e843f0d5602247328f0d20e634746194e65a4d20224a2992b70152127c02d861923ce5354847907f016e10f421f86ab083643247b490811cca00a41958efb02e2049a864cc33183e538c2988c2d2886491a855c7f9253d423e044843f0e9a423c7d2891128a6186421e805b083601fca7192630d964fa4095813702fa21bc0f8886b256e1bcc920508fa11e07fc0f8841b20fe023400f805b2a99423e21f80b705123e94733843d0d560b7c841c0852f0941fe11c80250119414e0b192ee9f8b0f8c1604fa58f961ef43a7446b81da11aa7cdd6471ebe179c7ae4f8b8dd21bbc2f24e678112399a7bcc3db24313cee1e795869dfb3cec34c8efc9e77435c34b90f09ccf106c733808d0026007c0128223226a4a6273dc4b31089399e73387bb2525399e949805b28a6106c3de8e670022007c9f44e6780fe399a732c03b016e10f421f8f691cca4202733c05b0c32479c48894530472106c01491370446459c0be4e6586563bea05bc085011202da713c45d087132d66808c9b1a0622266938cb48b4b040c67640b7816e00f421e843f0d56016c97185c90bee1d342d294850446357415783cf23861eec3de8e6505b6222471384ba9ccb106ca2994e32c2a4fa4095817c91134c5c46645a5887e02dc97185f70e9a016c2e491e7046e10f4355841b2eca389c444808d2f0a2c440ac81490b49389e78690810e56423c39486972201222620d805b046e4b8c2e491e728a6538c0a4843f0bee1d34bb2843d162216962fb88890b4a34761bb8c0a8b4b17dc2d2907291130ee4b9a888926e6550cb804149843205240be488987725cd482993732a8516962d2872520d2420c15a88888b4b419483f82b5020639ea074c91105bd02de02d803d04fe05bc0bb80e907e608dc20d85a505624adc05b861924d221bc8f396f32c5902de2d282b50562016c01e827f010a03a474382371e760b6c2e487bd24de02da2d2c05b007a05dc0ba80e91d0e08dc21e841b0b4a0a8c150829f0052347423e94130836016c01e8237005205bc0ba827f087a11bc241854d25c617242e68d7f03f246f409c9173061135fe16f915b0f9648248564d1d87e6186416891e72c69169602d827f02de05d407492b725c617242e684390b4a0df49dc89110612023416c81f909d204e22d2c05b01d24adc13f92e30b9210e48f385cb007a02140b781771d0e08dc21e85a505b61ef405b45a5a56e106c437847d05e200a4279846e85e30fcc07580a70411089e7fb90aa81d309fc07492e2822f13a428340e984fe514c046801f1d0e00f411b843d087e1aac02d841b0b9217348f380852f0a44d40ba817729ca0df407482f10b4a103c15a83cf07ba045c11385250a0d1696355978507da007c3dd87b90fea101c1d888cd0b4a10b4b96852a919b30d45fe8c331a4e2fba2d2c6ab2f0a478478684bb0b4a14c45fd8c311a4e2fb22d2cbd905ce2c2a25dcbe105ce2c4a178c13306120f3c20787b907690bb61f182bc844f5e14a72837d0e35045e1f685c923ce009400f80130d56106c89a8117044e0bc40938506844f0bc409841178b92479c2e685cb08725c2c29587d709e61dca074c27f25c6172c2e4808d003e10f402d82b1055e0bb4b5d95e123da4774113811701d21eec3dc8439220a5c42176c43d07da016c8f3808d004a007c009841b226a05dc93787bb0f7a0bb4156819b041203d4178c49f08f90bb616f972f237902de0468025003e004c21e843f0d56016c20d9785226a0b6c95b87cb08721d1c295838f026e536204ec08d003e046c21e84211eaa02740818f5f1eb23c4c3008625122e247c490891b11ba20b446c888522fa000c25d84b905e20bbca6391890b7a15942d2848507964134323864b1ea63d6c466846f127614e42a6878705da3d5a04ecf5f1e26398c3008625122e246c436914322fa0d2478b809d1eb616f43c082b31e8d0276312891b22fa462423a8f52811b023421e805b083602747d090d90c0235fc7e5823b016e3a347138d1d1ebd389e65593912b6935fe046809d1f42180421e90d9087e0b146bf8f5f2c8e32ac710c9171242450c4308005048135fe04e8fa1058a023421e90d90d3210fc355805b083608dc01e80291afe3a3408197d117be021c5924d7f8836016c11b803d00523e8430090e7087a))))) (q (q (q (ReplayFast.packedGroup 6 0x4b6c42191cf11362404a1385ab14be1f9433f949514c55a1620e841f2faa2b3c9a087b90aa539569fd820d277202b453b8a5b2faa2b6c72a938b1086226cb40c2f5279d59ae20e97be938726e49dc93fb137e270cb3594e513b559aebea8d2713bd591e20e841f282a154c0fc87c50f4559065728a7b108a2b4ab1ec41d083e50542a981ed2c6b1ee42074107878a041a80bc561159d3c9e7ee901706423c9ab17c41d083e554aaa1ca73030a5052a66c7f507a65adc9164e55a77239529d5d3ab0ac6159456253ab93aa157c4e84e55a7f639544ea89c3137e157c69389d113b650540f694689cab158c2b28ac514ee296ca0a8d2703da51a456b44d5883a13543e293ab299a271c4c8867f0f7a39548c5d5431521395620f841d0aa62a2c0c6820d152a535454184b10fd215842d58901239e5d7c056962f2316395454e562f952a1fa42b0820d29aa2a0c258818d0b5624048e783cd28e1533620e94cd27574eac2c489c6a7574eacb16c5871539580e402881900e14eae0d3899109aa19fc2bd87752c0524f698793ab1279589638696988a37106c20f86ff0dfa2934a328a8689ab146c20e84d52c17134423c44d58b121574a6a8a831322146c26a8a91095e08544e3962523364ef43ec8a9d2c1616aab12c4d10a3513562bd84d5083a11e228dc51b099e1074bb5451b952a2644a6a8a8309622a4410a95e1138e146cb128a9d26f2582e48091cf0aca107420f960b08f9589620e961f8b0e11e228dc991152257844e38a95083a580c28d95f18b0e120228dc41d083e02b423b851b2aa62a2a28dc7e9042a535454186730962036c2cb841b083e06342b0951525b6572c47f890707724e949bf8a6b07ce1d7c48a881326aa146c0a895f0ac072a444e38215152a535454184b1083a107c54e856526f224048e796032c1702b49c58a6b1c162a2c1e692d8ac0753545418a9509622a444e38a9d26f2240449d91cf0aca107424083cd0ade2a2c3ab95ad241657b609d86d924995786068841d2c85577e3219320ab9b106c20f954d82be14a2aa1c4cf08f1541e37896e6a9ab1a24a6a54f994d61d5c7058a8aa9ab106c20e80f30951533e0fb81ef03a553360688480a97b19f42505403833250529eac2e920254f26267847aa6a31304250531da77e4d449cc530186fe102a954c37f0e1e0da40f791c4a53f062c10887e50a62563448188ff1202250c44d91cf235a06dc18a832328c14a661c293c8a4ef2444a09521984461ffc1be91c2a3bb0864b425187832215228adc6972231454e7b0907b06563bda899c2e918113d367728f4d066e42ea79ecf3d06663b5a79ecf3d1d4e0c7474c4f3d86360cd479e45098b0e1422882cbdd05c63022880c3d524ed252e4a58c2ca1970df492a507f833e5d327b3cb75170a349c5b94eff842215847b54e678aca08449544dfb97aa37ec6014e21814e11ba6fdd42f26912a3ebd18a8e96a34af461a4495892a281a4a5cb0f05ce2f72474c41b0866541c97748cd93e625ec17189e28c935bccb404583acd6103a24ac9f305d225ea1aecc0d17fe0efc61b42cf8f76470a0fdc7b90dad07a63879480820f1f7c2b28b5081fb0b4c15d408d810a10f421f8efd011902deb9180b7174e0f2c65e40b7877a5bf2046c2cf02ea023204ec561192902362c1843d087e1aac167809d04f22c44083805b0c32479c690835d23b202341b7907f016e106c07e84a508fa11e4934886f182a00e406180d10aba12bc0148c2d02ee0df41c29353251613cc4748c0b2eca5cd4b128c350fb232cc9f940fd887a10fc355827916221864690844d01fa49a460a84af185a07a415d84752f5107a6168962f03f503f634480f3256e4c049968293184e2ff40c8875f01fa23e498e854b0aba4f5207ecbfd11460e841dc82c106fa0344b9a409d8b060234167836f087e02dc7cd842101fa02747ae40fd858607a477990f121ca00dc696824110be216c46c888322fa0bbc33385bd020e040c07e864d0c921f8474590cb08ea43ac2d18781096a0ffcb62849483d307a46fd8241000200dc75586012c3e3bfa0f4cfa103d23bd22c1c2cf087e10f42c182791dfa23320f4c60103d1233604682c3087e02dc7cd843d119a3e6486b86011c421892466c43f016e3e6c21e809d1ecd160e21e843f0b063bf44664583859e016c733801302de05dc0ba801f0b0602341f9907f016e10f420d824b0c324764690894b06be0df416082bb11d20a8c168962f2806082409893af10de0f8c43592910f221e5c3eb48cda20244142c1808d059e0dbc05b843d087e1aac21094131622305416082bb01b60ee414f88cd1816084cb9e88af11a2123c226847c919b0df44665105887a10fc3558efd18654406167858306de02dc21e843f0d565394b8982c107723bf46058c2d2c7a4b42733c5831ccd43fea5e95b4a193172ca7c4e67811a41fc05b805b083601fc014893f85420aea2c1c08d059e41fc02d841b007205dc0b7858300525bd4ae64583a0fe023401c82cf02ea05dc0b785830c32476421e824b12960fcc49f813110de1a2443584750a0924fe30c81f9237a5e9409c48e987e6066c09c82092f4a46f22c1c2cf015a02341b780b7087a10fc355806928263bf45888c1501b624fc5fe88e906fa0e14605976507761f9c2c1493fa7720a7c8998c0b0572) (q (ReplayFast.packedGroup 6 0x31e063820b06fe501c54840c7818e132c20f841d14d6382c5458563031a039c54c87db0a36007451483eb0986164c48a88a50a8e4c2c468895b06fe2a440ed884d097e2a1caae80e2897f054438240c7883e10745358e0b1516158c0c684cb01ce2a643ed851b003a28a41f584c30b262454452930b0f6e21ec1bf8a9108362a0c06384bf152a5cdc4c8895d23f1132e20e841f0eb253e21bfc4c301ce2a643ed851b003a28a41f5841d083e1644108856506fe16a447f8907122a528ca7c44c3803a28a420d841d0cde19d433b8a9526a22a0a1bfc5312b9a2a1a073c1db003a28a41f597bd152216443ef82110aca589454380e7151606343ab837f279a24d42618a830cee2454288851922de151a261c01d0836107425e9737088612844c8861d0c7a19bc54a8a3f09661a821bfc18d2c4a2a1c1088591003a28a41f585a9221223fc0ab88f3149a151c38797930a3e499448788270cea2a520edc01d1452106c20e80d901ca264454181d989865cda073d7bd1522106c20e841f1c1615bc2a994150f8a07e42548a8314d60f142b281a70eea106c20e83e3108a429c24390a8818f106c20e867d0996128200ec1db003a535454180e703b22a4406384ad25762a52063c1db018e0dfc00e89c7083e10740738e0b1516063454e81d915221f7c1e682110ac63dacaf6941a81cf039c0ecc22903b5039e0ed80c706fe00745358a9d138e107454888450956498200ec5e1004e4ee418680e7003a175c16784d504de57dc16f87bd23da0acc04281d889ab039c9a093c7267a1ef415992e689134eac80b89de882715b4b17437f83b6086e20e858709a611e2063c1db0436039c06341db89aa12240ed84130b120dfa524d4b71dad262632685fc86ff26e41c3837e901315ec4ea437f86fe20244ec94d5139612c42ae89891aba277a4c4c41113aa107c11191c328d210243dd89db07720dccb3e853124122732404c5b3292e26e2209c1db09aa104c7bc837d070e27aa209c9bf27f626e20edc4d50912104c9dc837f29aa076c06d8ab314de53944048d27155d076ea6a93b906fe15740ed88098aba178401394e5061a0b3c5288a6314ce29243ed86e10eb20f143c38957120e15bc2bd8a57231e296a167c22306fa0574167836883b7535440493b9083a107c1f481db030a06340c58a7314fe29bc2ad94e50ea61ee453e83cd0fb61bfc90d83730dc225544a78943121e1cbc339861d24f229ea404c41b083e16542cb954d153d076e9dc820d29aa395448594e5209205440ab90fd1312539440483c503b62b5c6c08aaea1fb106c20f852914e141262f085cf0dee0fa440981eb10862254450904914fe0f340db813b24994126b408ae906e643f272ac3e92772083442681571caa2622822c7cb05b53956a7295cd14e2349c55f4989ab9a2b02404d4e502ae05448fd83b90e0a29c40ed8abe8e0b106c20f85288a5f12bc42244138b0e12221bfc37f0af626821bfc01d0bae106c20f852f12f2084420989a50ffe1c1493c861d101226c46ae83dd06de4e6c0f8915d04f609bca32837f1332322c4d448098ffe1c149dc884513111c16255919a8827104ca7289a8882720244c483e70fd215742978979042253544ca84ad0b56240449d91cf120e23fc33985970586104c4be93fb130a1c1437f89b1122a15d43af899c90131fa42ae852f12f20844a6a8995095a16ac48386730b2e20244be93fb2a062612404c41f083a382c4ce87570b0e26c2297d4d5132a165c2ae841d083e39544c283e90a5e26a43f286ff1012269433984ad208a23fc48787532a9626743ab858d136141163f285a70a6257344cc48098ffe47d48959273238a26c2297c7fb2819122626a852f1caa2614980880913521bfc94f92f513421f94a6a89950b2e1784013841b083a47d4b178979133a15849af83b92c0e0f4c4c482f524b641142449048a6bf1ffc9375301a53e1ffc93789b1101226a49dc91c5877226140ed8988901320241c4897c90134a7c404867f003a175cab081f122ba525413748098ffe19fc1f985e1004e17741bf870f238a4c040f681ef03e207d4a0a880925721f5cb0383a30ee54a7ea7294d5132a26943398597083a26a43f1940316b64fec4c2929f07d21bfc487935f11fe268425680892b9a0e1c9e3934102fe12044cc91fd0fea071c298941513624eac2d3540392fa0224990529f8bc2009c20e841f0ea6154c4ce875f0eae26244d8830b299939569fd897c938725e4a01899c8a5f13544e191f50a5d27f64fe8ad70fd22b824fec7e30fca2b4a297c21d0a5e51a472a49ef81a20b02297c5b32806535420d841f07b650349dc91fb0fb21eec3fd89f9141228644fe89ef140a28442cb80db0ce6463c3ab83e70322085447f8907122a204c37e81510a5e27ea72ac5e10b9e107c37b850285c3445417049c389aa5d7caa1935f13863954a38929ea02f405c56d547193fa1584502529f89aa5d7c05689c31caa4d7caa194712772106c20f94e514321fd4bb883dd081e1f0c0f7852f13de27f45028a1113f60f0494f5471acd64ee49d59470aa8758f41599646a8e30834a38938b13dd51c68e7890126f2281272ad363277202b4b358e552d0a51c4bea8a7ea8e34de448091cf28e20ee49e35471a8e24b64aa15685acd64fec106818b108a0f04b42856125b2) (ReplayFast.packedGroup 6 0x20c2ae8da1018e1cd417989df24c629524efc7e10796107420f82f506e229c4b268e0b115e22a455a884912761d5c6ef89c293a317842e7814b0afd271e221844501122d6a4c8cab90b0e15bc5608981956a0f3447acac104221c7420f88f50a0e04ecb5748f58bc2385244ac41b083e426c28790949123161c56d484f89a25e62420c3e5279a22bc9be408381060b02404c63d09a2110a382c3cb0fda08440c68f6b0b5604ec480924d12761b644ae469b8b2607ac427891511ea0dfa041d5cd010515fe20f86f70a0d020e2f085cf0afe1c74041924d0f321bda041c57f0396020c4e685311011020e01385010afe178434d808306161c141c38407108226044fd48418afe1b8439a853114324b2450247358b0e2b02382c5e1004e0c2c382872920391c162f080270616409c4c0837314a9020e013813b0772178420e841f06fa46bc167830d2c0e1cd45608e0b156a5abc10689fb0106266234dc1cb02760ee42ae80c706ee1f9c10783ff115622bc44588491082270c44a8531138e209c567457f8772157420e841f0d360dbc382813b03962244063857f070a276c4c888af1092497c4e18a7d1c162b2a4c8c8f72c9a5b0c56b8ae90fb24b222bfc1cb1122031c09d836f0aba26441c6857f13f5225620e841f24be270c5388e0b156915fe2bf940f13d515fe06383b90aba22544478849114e23dc4e3857f138626e24e3c3b90aba1e5c964857113aa2b144e1c20f031a06da4c8cabf13b6298c107940f112a223c42488a724be529453e83d715d122461c3838b14211c1634d836f0bc2173c92687990dee1c149318891071615fe1dc80c7104e2ad45678a57281e223c45388f72c9a2b142bf89d091231a6c92686d90f3217842e786f70e0a498c1b783b90716031c4c889c315822244a0749c38aba55cc4ae895512b2224c458940f2c9a2ae44dfc57f139926462ae8a672ae6257452d89590afe22c4b2689be91231574448888f1276229c47b895d0af62b6a4aec7570fc21e1a413c41d083e382c2b983e28e0b49342f085cf0f321bdc01387048d370ee42f08027083a107c2c4869b06160c347058735157e273455a81e90e1e2b044ae924d25321b641128ab9104e506a4aecab5139a063420e813b0a021d2ca3f87d915723bfc413c4ab08f91cd641385010e6a257420d906b06563ba239ac41f0a1e1cd47ab841f06563bba413c41f104e264428790e09323106c86248278836209c4ae832d20d5257620d8f50904f107c2878735065a3d5a39ac41f20e11a6e20d841f12ba1a6c39a850113020cb441349818836107c827850f208d257655f926314aa5394063837120391a6e20d841f0d361cd41958827a03e143c81047358836107c79b850f1e651a6e20d841f1d9e143c76543678e1e0d9a2a0c197075d086e2a085cf002a086c12445d7883612ac221421b8112086a2b5d4e5018d1506af0856b1eb2086c2f08027083e15042c3850502ea0f5c1869073062640ea2a0c5e10b9e107c2eb85030db21bdcbde8827043615040448a048a830ee410d841d083e1a6c042873512f24eac4e88215220643ec2a0941c904f086c0448a188e6b382ca7283e28d37159487145d7843617842e7841f0d361bdc2eb469b8bc2009c34d85011de20c7c195903b20e61c161c2830a8d37107c10d85d7a1d2141c0ba832d20e516a68118321211115ae2b5909c8adb45d42a9456b9eb20c94198821b20e605d4778451f8b121476068814b03ad146e01885ef232a09020f2c60703c914663fd840a89af141c3cc8504897f1404240421b8836112428c86410c86187498d84ab083e133c26984bd13fa086c5698aab134a2b84b6082151206250c25f969114be519455e8377191512fe20d84490c824c6c26784ab018e135c9e3421b8a32401420d84490c86190498d84cf13fa12f4269861d095612fc51f821b13420b9c51d421b843618e4bc48a431206250c28d86f90dfa5a64518451b8e6a1cb41b78d5d0dc2291a10dc591132a26a44c0867307d6146c28e957104365f544d8451d920623fc482894312621a6c39a877706de35744d8451b8df21bf4b4c8998897f007417489a91342085cafa890312865a4425f89848a33106c224861d263612ac26784d309a212f4502897d141227e43f482152bea18e4339890513ce24c400e82e90d4114463e187b90e95135e1ed83dd079e59044ec44d593964df455944cb8c0e48ba261c7c30f3912fe2f08027070209649f09255053e0c3210dc55d0aca157c4e140c7897e031c10d8a9c83b3106c20e81d8897f1074265918b018e2a74265962f1516130c056801d097e2a5451489912a7a158406889c68997130c05684bf152a264400e8a290aba132ca9e8a908997031c2c08a9c89875d7c063962c897f031c54e841d0b0e582a063c0c7138e162406380e3138d0dfe288854683b7106c20e94bc81cf085425992be81c70344baf40c7883a0dfc54880c7041a264426b9260818f031c0738a990fb6132c261801d14520fac28d837f1522038c49c889d279e0bcc4ad818b03b6107420f884d02a212fc5438157149a1354545856b0aa61f0c99c836d0702499226ac01d14520fac0738a990a361f6c26584c306fe2a44071895b018e062c0ed884d097e2a1c48a88a50836158c2a393cd0a3a15ec87b40e38b26165c5458fcf1505))) (q (ReplayFast.packedGroup 6 0x20c3788ac10aca1f7c1e69677156a382c5389587286a498c17a8a54810700744e680e31572084420f80150a0a04ec28185e10b9e2afc37b87e52c5e2ad40c6856101063dac0e6c3c72faa031a087c7f51c05020e20d84ab088a043c04281db0105038e20f80150a0617842e782252eea258437b40c58ce61e0a00ec0e3002b15ec00a81cd003a031423b810f8836271a062c7c1140900760e695cd003a14c40628ae10f822822062c1cd002a02b42ae841b08ee110c2228069010a02245ad8413018a043c2c4897888275394063855d078e4cec4be40c5ab9a00742988981018a104c3e0897c818b005427087c1018a26e2270d5cd003a14c400a84e113b5073600a841b039a18f467e41cd802a106c23b84430c820732209c57b2b9a104c00e452f86e25292209c9a10a6226a20e6c57b2b9a00745028531142100762c380150192104c063857f1572073400e8a31002a02b42ae89992a7a4d7c55e41cd958215fc55c81cd139a104c00e8a31018e0054056855d0bae2664a9e8477079e2af40ed8a710a5e2a7a2ebc015083611dc04284448aff104c06396fb0029073600a81cd0826031c6d084e088270054056855d08262ae43f68827157e0ddc27089cd0bae4f0c2ee8ac089c317842e781c90b1615fa209c01509c20054056855d157e1f9c1bb869b0b0a104c4e68c9515691a6e55f8015015a157456089bf0baf0f2437083770fce107420f820f27864fcc0c2818d0ea6156c55a44e188ee5c4a041c999095e2a7a00ac5d70b42573400a8531010626444e64083802a1c742c589d0804707dc0be4015912200542f085cf083e276c2c586f7263d005604185cf002a09242eb855d0bc2009c270830b0046488c04489a9264246bc32080c715c20f1c99d40238bc2009c18580830b9e0054124802307061c3c36d93f92e9209dc0bf85010e99138604185cf002a09243e084e106de175c10880830b9e005412487050b42157420e841f0d36382c5658089031a4c6c99091fd02fe12ac320922d027627f457483cd1ed5138604185cf002a0924382808926420a0427093c70a25138620d841f2036417482f92130a1e049436088eb09c11a6e04185cf002a092453e83c10d35224604185cf002a09243e0c0892bbd1c1604185cf002a0abc12485e1004e107c382838d29ca2244283874d02964b0c13b91fd0f820c2c28883b70b0e0f8a448c5cf002a09241c687358a020a62382c0830b9e005412483b90d37175c2d080830aba022498d932109560a04320817f13fa04ec0a5869b13b608447b5818d0ade2b2a34dd5cd0bae16842ae8531139a08447b588f50bbb06342b88ab48baf020c2ae85cf002a15ec26a95cd157216542c38adb0ade2b143ab85d70772177456b86fd0fb609249b3921b15a6253c3da890e8bbb175c1dc857b0ade2b142c489d50b0e2b6c041855d0b9e005412494e5071a031c3f085dd027614044e1874d239e09dc45487c12d860dc452d45dd8b9e00542a182488baf15ecae68ab9112a15ec2c38adb0b120f344ea4543871a0a62289c3c7018d020e041841d09a211f2041c41b0a86144c22184ab0af6150c28980830836110c22484d3097a01a44d08aa7112215ec39a89df01b608342eb801d05d24bac9be45d7841a1f7406d87b50b2a28ec4f5810d106244ec8e988cb115a0b2c9a4937d0526145406382bf29460f3c53b44d587ca0fac00e8a3a81071cd404182f30aba106c29885d70bba112426984bd00d21a6c10a91ef13022414485913b1162043406d80d90e0a161c2c484d50039177620d84428a8715ec39a859501060bcc20e8ad30a622b842c385890ade498c57289d91592297c0c683e902ae11f410884ab09a612f49bc89a515564ab447f45138c3a15ec2898543147626542558985125e24dc8e988b113d6177426989a10fd647e4bae829307720afa2eec543018e008c2ee89e693d728ec01185dd05ca031c4f3c2c105760f3c15649858f6a261435082e7140a3dcc4d049cb8fd60b943504995883a11f24c2c7dd1121150e2bd85130c3a1cd4a6a801d154e150c4c289a105d24acc034931a930b08848fb45438a86134c4d04543895600743f583e529aa2a9c3da861d0b2a107420f821305d255ec06d86a106de110449a892f11a2547c98791fd0a2a145c8ac88130ea6150c2ad8ac48f6b19cc33a8aa729aa28ea289c61d0e6a020c179855d083a14c44f3869b042a47bc25988ff130211f4abb8675294e144c38294d50b12272a289c55d2b0219d4289870529aa15bc5514705897a28b2289c6750cde1ed43d685950aba106c20e818d26aa144c40980d30952161c5598a2d0e0a00724c0c2e905ce007406394e514851a6e3f485310b2a157420d841d1352498c2c385890ade26144d88979133a0fa40ab870704221d5c0c68981132a12f425184a101a619bc34d49818fd212b4339898093cf1074269847c8e6b573439a49df8b1227524c0c915120e5452413c827011227ea413d3210c8627ea39ac5e10b9e1cd41dc8587104e2afc2bd88f5139a072c2bf4827904e5ef455c482781061cd42c394e5018e085c56083b905e6107c4138ab513021b6418b83230a0e52940e588af139a2124ad64981956a2b04ab9926306e2295239ac7350eea277c55f8589139a15ec2b78981157123d62b78ab911ea2ad24efc589139a) (q (ReplayFast.packedGroup 6 0x8ec17487eb04263f647d78f8306970e541cb834b069a4a12448c239047646fa421c2b702260cf4421869b8d36267a421c2b702260cf4413c4b309622a923fbc98d130e0ef44bb47b5895e4b5234ed33b25aa1a6e25689928ca3159496a45e18d3a4b14aba4541847a08ec1d783b103f21f1455b40c58426031219ec0f30d122ada15bc113293608e411d82d903e21ef48dc42218ce612b4809411393c64d9c08941b989a2120a089c221056e044c0ee89ba82270adc3f98a1f03161784512820f147a1fac1e387b507fe22bc4838849268e28dc19e81b926765ec4056811312fd0cf615b833d268e28dc09d85e1144a0f1c1108a3d047a08dc0d7839b12fe2ec42598a2b097a3a821cdc0c92e2d0cf62f08a25078e083c51e87eb0f6a0ffc4568931114e226c455888b056e1fcc50f818b0eea1a6c9e0839f06720cf41cd87530f5a19442f880350122150414d8a3710e621b4416892329d652cc25993d48fe708f411d83d724b11a6e2f08a25078e083c51e87eb0f6a0ffc457884924be0bd450d823d0472157415b822102ba493c1b645418bc228941e3820f147a1fac3da83ff115e212492f855d056e08843f9879a856f08842f08a25148a15044dd820f07961fdc45788a71092226c4138a3309aa287c1f193cf056e04ec191869a904f1784512820f0fee22a449d88af114a212445588930f6a0f2c11c818d0ac61d5c404921b036e151c520832309ba4fe4a948a1b281e28ba15bc5e1144a0f2c107818b036a02b415b47b58bc2289411c837706e229049fc8a1a8a83034452285e1144a150450f83bf147a1ed44bf821f146e4cec2ae855f283228ca3dacf7313c5088651e8221148a1b642f08a250bc608f42e882390dee0f243da8a370ff251d44dd820f0fee229c454889b1276202451984d50ad2287c2da93cf05ea07bcb698a1a9013158c4ae47b58bc2289452283c90db2085c3da89bb0a82287c3ac87f7115224ec905855d0abe28cc0cc80d126051fde2f08a25079208f411c894d06de0dc492a8a1a8a8308f411d83d50a811ed62f08a25148a0f24bd9897f0f6a287c26a8a3309c255cc09d836f0532278a3dac0c9034e17841c883e3056d08862f08a25147a1fac11087b50f8226ec10786db07ae287c9a38a3713c61b6411b823901121fdc520828d871a190c14647f78bc2289411e823906ee0ffc455888b1286460451794d92916286c09d956a8f830f8436d47b58bc2289411e823b077249641dd8a1e844328f42f08a25047a08ec0f6979b143e089451b83bb044208644dd4221847a08ec0f6979b143e1784512822112fe4cec17484b30ac24e7c51988af0eca4c244a088d1266e28aa3c1c0ad2e2d1c161ee86db846e08ec15c463f87b60afe11b823b01a20afa2f0c23d047217848658a1a8bc3539436d863f143e08f452085e105ea349c1b9901b07ba291236dc63f143e0f041e18a4523ea26ea357c3af03da58d41d8469b847a08dc76b8f4e8c7f08f411d83cf075e07b41d887b9081a17861c389e289ab068c26a4113895a044c51540b98fca02e22eecb13161614c458745d78c1e09f491c45cf802a1bc43e1978f2a21169e10b84ad0ce6086a2bfc7cb0f7a1d1a2b5c70b0c3508163fb8204836706cc73745138422083c1068b4c89ab08f411d8771076d1226107820d1319107e33e87f70982081220ec983131a26b44c394a1132d086e3f59578802b005410d441b896649fa209c3891ab90f4e3fb94d086ff190c14741db81b612bc95196c083b31c3c1b541cd8fca169a00ec5970039038e3fa9340818f1f94ac6408381a2590a013c3c524b9007633b94ee802b573400a841f003a0734071923d13aa140c28284130db204ec56d83cd01062b4c0138489158a031c424895712ba15aa063c18d0fee270c0db80c7041a0e2cb0089a0804f073400a80e3247a020c569841315b600744ea83cd083e141409d85030db21784013841d1c16154c53b830d24c6296c17a93cf113e222cab5836f241a18fc5024083839a0054071923d08262b6c26a801d13aa020c2ca85e1004e107420f87b50fba0764705855314ee0c343a9926314b61c1c9e541d9839a0054071923d08262b6c3ee87b5003a27541e6841f0a061b6426a80830b2a1224562818d0eae482c4ab894f114a0dfc48740e383b6020c0ec86fd039a165400e80150bc2173c20f850301c61b6437b89d52c5e022456293210c3a190456989fd0f6a0f4c063820f078e0ddc357973c87a7088c1c391af2456296c1dc83d324b629da0edc1cd01c628120ecc1cd01c62b5a0e6c083003a00542f085cf083e14c40ec89db0a06141409d86f72c5e2b2c0e6818d0836076c3f68eff09562844044844483b7031c3fa93411421076600e81d90f8226e20ecc1d90772368428941d983b6005420f85030db2141409d84e10ac2063490091cf1202104c108841b03b2202457241d9af6247bc25689b103b22aca270c56104221f7cb3b4413802a541a0edc41303b61fb42b54413802a5b9a0edc6f1002a107c282813b0826076c2b287c11431104e1088015083a2b3c20993952c91104e20d84ab0886111431e8085159212cc4ce41db82761b6420e841f1c1650542a99587030a1d4c93192011086212444d89570f0e29fca128a668107007400a841d083e273428185050db204ec0718ab90422) (ReplayFast.packedGroup 6 0x134016809300e255f405d4a7187c2075a45dc8bb09952746307823913a118ae32d85e48c531b2c2fb848b0612004c12c82488b7718ac2dd862894df00bc0384a6b8c225e02533c4ef0d9604e20a4c3771cf2529200ac0150291298e00a8f8a94bf0054a0b408f802a023a213c015084d18c600a86308b6300542d84a5b802a5ee252bc0152cf5295600a8dce94a700546d74a51802a5f1a175c01505d5293600a9768828f00540a34a4b802a4eba523c0152f1d291600a9796948700549a54a41802a5d0251fc0152be51e2e00a878a947b00549d84a3b802a559251bc015229528ce00a95c694630054a474a2f802a4fa2516c015291928ae00a8ce89453005494b4a25802a510a50fc0152361286e00a92149433005491a4a11802a4eca504c0152811259600a8964940b005492b49fd802a35ba4fdc01523d127e600a91ca93d7005489b49e3802a44d24efc015227100a600a80288bcb00542f249db844a50aa4ecc589243927561e1942693a300548b6865b0b6127366a28f1893971b6c3f983e11381271e11e823704720cdc78849bf847208f436d815d27f20db456a86f90f761f0c3e587e70d4e187439786d90dc22b643f983e1134a1e6c4e98a7515861574ab3925e8fef1fdc23e497d8b9a25f2404c3cb101126ee33a89ca93730f5c9bf49b187723cf24d4c3cb1b591f4e3e98d0e934b1d94b1547a9842e1ea217bc15305ed268607796a092bb178c4ae489f8bc6227a4a0c765128126763ff919a868f0df41a3499984265e424cac2752f5d264638497868d031fb466d446b8d0211aa4c2c0571bd5260600a82c30226499a4bfc2111ed525f62ea971a92f315bc9b2496186de5b3a4aec7132e3924de3ef946a90eb17bcb284233846621d247ac3e9288d239e3f288e6913f1c4c891489587762ee2448c0f12ea5210e95b96448fef120c2bb846e8d7f044c35f82e305ce2a4a35fd76702250a36044828c8a834b948ea82cc86cf0fec3f3836f06ce2b5228cca690316271224ac5190aca125228cc9cf0abe274a24ac5631585124e3a987570eb25b721d0d2e52eba267a1cbc7e12eba4df44bb4297873e0a5c1d0434b8c86558a1a2c1990ae64c0a19ed44b0b550afe1c4851883ab08740ea42b7847a08e48654297852e1afa089c2b7057e08f411d823902260b640fc949b0f8a0edc53a87cb287629640f8833d151a0d1450083dd28d22b646938ad4867b227c15b8113067a0afc552968f133e2244568878317610afe0898239047657dc1a582be868b08e411d949b05b20b863de93b4857f044c1a282bf13e60ee42a089ed077e0ef450a82e113690d1615f8345069627ca1cac2d90f7a07c48e1434b82260afc1a584ab047208eca4d82d90f7a07c49dc940d081e25744f64393908a26b21a2c7ed057e0d2c2558113047208ec8df82d901a60e4c1cb811329361f2ca1d823b04720b640ff81f901a60d2c3e2834513050e4e1fa8494857f0e541c987e902260d2c255823904760b6406982bf05d2227c1cbc78326610afe11e811329361f1411d823905b207e41db87cb287607fc069839507ea0d2c4c182bf068b08f411d83b7130e12ac1cb89ad068a10764bb839981a25c5a1cbc23d04760edc4c382370fee0ae2146c23704720a321cac113069612ac11b823929361f2c1ca898d042a0f641b780892d260a2c54b861d0876322ca0f8a84872b0e540894393822622444d1949b0f7a0e4c9a08a928727044c49b949b11ea22441a584ab09260efc1de8ae328aa275a1a5c113072e0d2cb47884311ea12bc44889a286970e5c0898393047a08e411d968f293646fc16c897b0f9619bc3de87c51346034c0fc81ff28760edc9a087e9131a085c4c389830b220afc1a587f7135a10741b892d10abe0e621a2c759042e0fa42c8818b26f2159447f92d11136204c1a2839e8fef085c1f483e112ee0dc417a818b25a2511c2b08997073351044cd434b87d208f411c823b20563ef41a58f92857f0ee415f87f6872708dc11d889507260e5c089823d047208eca4d82d90f7a1f140fc81f1076e0e644f689f3081e50344aec3dd136a211450a439982260e4ca4d87cb28761ef41cc9341149523ae2968a528733044ca4d8239047646fc1c98397072a2a4c11e87c505b207e41db8a690fd20f6417a8fb306de0fa40ff80d30cde1f2c10a8591071a2a5c37f8b6124b60e64544944728822a121ecc239046e25721cad49b0f7a4d021c9c397042a03dc2c88113067a08e411d83d912c20ba41c9869d25ca23aca4d82d90f9619bc069943b072a293a1c9c113072e0f644b082e907250b8611c823b0b1a515406882e0872708f411d8fd907263eba4b0c237047623d44488a07112a124e06d8215046e08e411d949b05b21f2c33787c503f207fca1d8a5d09260dbc4aec089050d124e3f683e511ee4b44457855d11a2124c2488421089a14b42ac8abb158e1c1c0ab95a487b3044c1cb83d9126f08f411c823b293646fc16c87c52dbe29e247ac33d047208ec8df8aa887b3085419e823d05d2227c96a92e511d629b426a8aa10ac2157c4e483d9156123ae2ae82e91bf9227e11b823b112b0ee415c4397856e044c19e8aa51402224456886730b2e08f411c823b2d1e526c16c899f10861f2c3de87c501a607e4a1d83b714b229d41ca934115190e561f4823d0472)))) (q (q (ReplayFast.packedGroup 6 0x13c487413d822600741738675004203643f485910db60ee41f597b32ec2527c34e93e725ca15043318779115e229c456890f106e474c498860511fa47e44dd802d0122013e38f935c8043044c00e86db077204f406c822b0042013c54640218456044c09e80d9003a008436d83b9043e013c4e2422b804208ac36d83db13a508ae1158113003a0084161868d2e7e4d8408986750db627743ee83cf1fa22704400859907da1b6c1dc85e30bbe273c3b987d70df259b415b89bc8457008436d822b07be4c144e9422b80421b6c119822b07c22722119c6db07c2274a115c113027a036400e82e700421b6c1dc8585138a1faca4f975d015a22bc46892cf089a16049e4413d883a0086089801d0d1a19d4010813d1326267c4c39347135a1f7411586bf01c908ae11582b71306349c4d3946912f503960c5811301ca165c36d83b9047a08e4244898d080222bc45394d723a6528c0a882cd0df20d3c1b68982827b1b6c09e83dd003a061c9a38a8c830f044c06c86db0772013a09ec01d004204f40c393351549061e0c38ad926c628520c3c11305ce061c119936312e20be214acec31d620c8474b4233a6c629d20c3d335140104f601081a707c61b6a027c783293d008600e86db0772044c010804f05ce08341e787f315b22a6c55887eb2eba133c2bd8dfc809f1b6c1eb89ac804300743ee84d50722044c33a868d0db60ee41f583cf0d7e12240108993133626342cb80e5031a1d5c2b1936b080224f433188af114e229446891d3121e4abc9a493990c06013a010c7dd09aa069c36d83b90042157424a856315122a84bae84cf1bf900861c880212d4a2a32027c6bd0465008608980d90fba19d436d83b9045a5d84a4f975d0cc202bc05888af114e212441b88d123a6061c47e91f9059a012c9088873001a1054a8f896e803b1b6c089801d00420e640278989027a29d44e983cf0fe608345468ad905c62ad4464413d8db60a541b3813d079e525c4f6413d842a164408980d90db60ee41f5896d150229a433b84d50fe62a2454d818d0ac24de43ef8493027a518a1b3c6db0772044c17187ed25aa4b94999855d0aca158445780ad11a20d9c35a8a6c86cf13543f98acc852b1b6c1dc81131382272c26a83cf13ba271424a82e325a904f6bb9941b11fe152477f864d121e1b9436e89c708a204fc09e86030bf9014626a899b0ac2063436d83b9079e1fcc4c689ad0fda4b44a0d832f1dfd013e1cc801d0db60ee408983eb072e013c4bb8993133e08440c583930b2e03944c693e725ca4b54457855d0aca158446881eb135a266c9ce93490a2e1d9422688cc809f0e5c1cc80210db60ee408983eb045a03641b38591042a013c3829717015a042c41888332276474c46591cf120a26d40c5937925b2204c0da8ab112ea04fc09e939d26924e6402882951019013e1b382150b22044c06c839707220e6436d83b907d608b41d08519138a25b45409717015a042c428931d106220cc14a91d31196473c95a939d036a4b64027813f027a20321d0c1130db60ee43f6878326650d9e1cb83990042007436d83b9047a08e455289d3041a062c5598a8d156a29644df8367074126fe11c823d0226083455a8a59115622bc45389431092535c44d815106ca0dbc26889be956b044c06c86db07720dc41fd88af106e1e0c0854ab392e21c1456c82f98f060be21cbc39900420074089898905c62acc1cb8a01292e2a32559c9c5136b525c4da439780420e5c3828845292e28521cbc397004126260108973a6ce25ea1c9c705072523362a984e5132d232636d83b902262a3455287e126665d7445788a7106e23448e988fd26924ad401684cb10d22084a7a48c3a73a4d249cc94cb2c1e23221cbd367104d008600e86db134600844eb839707b61afa1cbc6db072e0f6c549439795a21f0457187df0db60ee408992d52666157c0568345158d008608989a3003a2b4455486db07720e5c0108ae30e0a2a4c3f692e525aa4ccc457855d015a234435ad2df2739008636d83b90aca4b5454983cf00410e5e36d86bf07ba0f3c5718021908a29e200ec02102260b0c00d80f5043e16e4b9f8aa9268e2b8c00e86bf08221ad4503838906f629e456f8d2714b9007657189a313ae08342cb811301b216641f585e3004a00842ef839707da08ac40086b514f21d640c58fd1158e06943b982090fae054437c81eb003a22843ed89d515be5eac52e42f9831608342cb811301b21b6c1dc83eb045a042c42888311066474c44d88cb239e4e6495a93cf273a4e2c0da8295009e0be42b1813f101b203446194ca8d6b0f3c36d439795c6268c4eb820d022619dc2cb89730db60ee41f583e3152613543f08397158e4ccc45788a711521d5c2b180af0162212445288d123a624ec48787870f12061c8b8930d26924ad430286b51311209e08982c311991a6e413869a955f278c0bd4aab80c656ea553c6370c5e1792551c7dd0dc20ddc3c293692ae92a7e37684eb0a052a7652581d09533086491f81ce952f092c91b860f05b92a567a783231e5d2a46078802895170edc10482d1250d2a1e27294410ae25ad2542c18d255e4644b264549831a08442a44a83896608549524a7f896258e253ec52728421c44185486590ca57722ecc5d90c1e183453dc067005129de2b485b503de5102539c10d0216) (q (ReplayFast.packedGroup 6 0x1afc102834b071a25ea0c3c23d0472061c1cc82b714c249541c08a0c872f15ec28542b7872e0e841cc80950db60f741ef86e1056e29921efc23d046e3f84795831306960adc1c389e887430e6408986bf05ce0adc52e4399830e1b6c089839707320b9c56f83dd079e2b8c6938a7887330e5c0c38095003a08dc102834b070e28345a483991e563ca43928f24873308141a5823d07320c849c98175097a112a1cccfe11fbe1c947ed4205804208f411b8204872f1afc04a823d046e0e4e78f8389a01a0c847eb428d871e2fc41a54187851a061a102c3431fc20cb478c4187a9ca061c25597130409061e4f98187140d008611e823704720082028c23d046e01421a5c23d046e03967f78f1b06423f4a04ac6db0226178c2e880e5012a1afc1c482e70696281a1c4c6bf0db6178c2e8897b06970f7437b8389069502560728095072653944134095803a19f404a4393803a19f4263970c812b131c04a436781a238e2072c0e5003a0d3e25e900080470864981814b0045042e10a810a84571fa435041918ac62a12072c4ab0bc61744072971326a61bda072c4ab003a03940c8867d2e1a02520c8c0e50956007436d85e30ba208ac568828d15be1bdc3f2879908f2120c22d80ad0fe62b1c53c81910db60ee41ee83e11526275caaf93c48457039411b823904560a5e044828a8457044c33a805709561b6400e86db0772178c11e80250ba208e430e86430dee1e6411584b315aa1f8c23c848308b602b43f98ac314ea1d7c0c88b6107ba0f8452c8a8d13a653641bb93c102763622115c1130cea015c255801d0db60ee41f5823d0472267c4d387e908f2116c4cd87f3130e1d7c5b0898329b2265c37e85312b2d03960728205940e25ec2598a0081cb12ac00e867d040a02562f185d11b061bda028ce291c6a38ba010cf7b1e1e0c847c2401d80a2008400e8095155212bcb528ad0812b014400e8095095e4d9c4fb40958b724d9c5004051804225cc4d14021803a12ac34d8021132601449a389ac80a3044c33a868d0fba478435f91e1047a08ec9ad928b280e25dc3dc81ed01ca0edc4c34021822619d402b84ab05ce12c49a38ab10fba00848f08a8080431b6c1dc975d114e4d1c55880212e262ab2010c23d047208ec94594070f761ee40f681ef06da0edc527966f14d9007636d83b90226007433a802100a208ac17380d905f20254bb0949f25ca150445788a7115a20dc8e9893111fa47e414b89ba85f3085406c82e70fd219d446988cb10fe20e449791f9059a043408592450d420a5e025802d0c9e179c335892903b720840384095803a014411583670042085408982e70fd2164433a92cf2a3e0be404a92bf258214f429f8396812b044c1cc844f08a2105c06c82e7045a076c8f78a832a7a529c47f802d009a179c2ff88f30cd64634491875b012a137c2a341db82260e6410a82e70ac214f429f81db277e0e4c89d89052be9076e20b82150226036417387e90b2219d436d83b907d60d3c31c95f503b6179c47f802d009a474c44d890f07f20a5c166434f88421fa42c881130cea0fac11e823907421a848ac8935125e1be428a94d723a605441a782cc8743179c2ff915f124624a44928807105a202ca618627000214c4215439988a2085406c82e70fd219d48fc931d10fa474c4838837125e545408692450d4200b42f393a2872f108408982e70cea0fac11e823910ee1a7c9d489350df21454a6b8151069f0d3c1b688ea8727085408980d905ce1fa42c8867507d64efc42888310a2e474c48782cd069e22ea17cc22b003a01441b392cf0042044c17387e90cea0be443e893523f2491435085e702790d9e1b386da85f3044c36d82f906cf2ac41ee8a8085f3085406c82e7106e042c086802d0fd2241c2d597890b220fac967951f01260be428b81eb0356159cacc88fa85f30364173867505f224bc8e991f9059a532c45b91a285f30b9c33a92450d42116445b94b88457014436d89ad04560f744c6423389ca14a2115c051135a264c0108113003a19d436d83b905ca1a7497282172cbe22bc45388ad11a2474c498939d273226ec2f387c112ee158409ed4cb116a4532028c01d00421fa42c881130cea1b6c1dc83eb027a264c02882e50d3a4f9c97282172cbe157c3bc88af114e266c48788d10df24d24210851528be265a028c98d0c7e25dc0288845130d04f6010801d027a08543f481130466106c06c82e70cea1a7c49a8837021a00b449791d311a24afc2b286db0772518c461822a846708cc08985650f0654f2119c11305ce19d406c87e9045608cc97f811305ce036433a8215046621f416691f90cc2198c3f48591046e08e430e836711a620e4086810b00d2012c17c828b12d50d9e08982e701b219d4119887d059a47e433086630fd216441f5822d259e547c20b809700a60d9c17c93bf2a7a20c42af8779121e4e1c381870111750d9e089887d23f24b3c04b841705ce036433a82cd0c02198433187e90b220fac1168a830abe1de4a659387122a230437d891885f3228436d83b902260fac116802d07f2530c3ac8825122a025414b42338cc20854483883711a251dc086810b005a4b3c04988be84571b6c4e483db1501013e33182e70cea085406c87e90b220fac45788a7120e20dc8e997890b56043408591f9059a1de401680910c02) (ReplayFast.packedGroup 6 0x4840068587009d003629082b11a4a562c6e9809308b2159c6a184df1bba3a1c686802f07be11ec11f833b110e223c3e882070f7e16740fa8e0105ba569c1d0823104aa00341618869287e503c3548d91081e0444918452189be37742fb86cb08b21f1c0fe87cd076a14662458d1b0612004ca4c824889bf137c19a8dd089bf11642b38d4887bf11ec1ef831d06360c6428b8d551aca137c2e34517823637e42808d4889133a1c24443df87be116623d8dc287bf0f7c18f8d6107be0c8c22c8e871c1911660fa82031a660f7a1fcd2c309110f7e17984591a9208d423d811b1bf213f41ef83f90a2e37146ac8419024a4b0c2cf8d0b056a0abc6e48d671a4635ec6c7804b005a02449ec91508a2f0f7c1fc93bb1ac1137e6e593bb1ac90fe6190811b2b5637e21efc11b1bf2140423d85c707be0fe46e543df85e6137c190811b1bf214046d38e012b4e38640ba8d7d07bd137e2e38d6088b311ec6df8d4308b214846ad93bb15b9116622c8d4288f711ec26f92c306de35da26fc36f040611ec2e39582892b190c6ec447b88f635841958d4888f711643138d6088b3046c2808df888374664137411b8b82106c3e68203092a116416e824b06d6046c23d8d49223e145a23dc32b0235116622c811b0aba16742cd832d0626137c6de44598236106c6e58459064236a222cc55d2b21046e28c8d13092a358456e85c70836157410187cd0bbe0b74125836b0bc202b40d78033023620ec8a18459087a150423d4459892a0b7420d8dc30b8e15742ce859b1bc6132c1a184591b61178620d84950bbe0b741258d6115ba171c2ae87d1040e1efc0fa81fd1a560ad420681d31ba255fc6cb82df03620224b8345df892a358456e841b1b860cbc706411b8282046c08f81211bb65ce46da4519892a177c56e8d61092a38042e085df1a92569c20d82030f9a00c42f585e10496012c1b58071065a208c706892129d214622f0c2dd0c4d177e034841b040607d409d81788b8722d446e85c28b3f17d413b91e2892b106c101859d0f9a167c2e086050bc249a41b585df092a17f46b08517862636c224ac5e10c06157428184950a2d189e1968e0c8bbf15742ce859b0bbd17862f08de28c0b17842e0855d0b3a166c6c48505003256143018d4b062a36ca301c59d0b3e17422f0c5c10bc256143018d49062a36c2301c5e109fe56142e08db1062e38322f0cdf50aba141428185c10bc2106c6b682030f9a180c1b49587025607d40c0860f04721f44103805904fa00ec01491c705561e8a301c55d0a0a140c2e085e1083617f46b6911f0bae358430183131b69180e6d88d131c2e0134018950111c117f610181f5251a0a0c0c045e18bc237d429f8df08bc31574281850508361f34101824b06d6447c6d888bd102e0d0c26545dfa376447c28145d18c1a10e22e0c41b1b851616287853f29b652d228cd11f062636da20dc41b0f8e1f543df8519152e092c16e827b0b3a167c93485f30e8649442688445262a15740ba93bd252916066d8831f1a9114862908ddd063236f22b3d3bb0b8d14f62688444892b16742cd859f002e0064228d58f08dd106e20d8d6d1c02114424a8d610a9235240ba853c8a930cc46e845478abe2df229ecd611a2601460258050892b14f420d84510a8e04ec2e08d611b2e34ac15984948a8f15746a485052b0a358418f8db08a7b37b42ae84ab08f212ac20d853c8a8315742ce859b0b3e112c6c4805b003e5d8a29ec55d0b3a166c2cf84830896110c04f805b2ec5106e3e682030aba106c282958506da14643a185f30f8e4a54438820303ea0e3c142817a883714f420d453f8a1e468a29ec51909fe35b46f88df500a6181c287842b117a22e440b8811296a36c488f83410995106e2288de30c1a10fc21d91e7008e37b4689841b1ac2381c68985ef12cd148619083331b550f7e68483211a290f662cd859d07b246ec1ef8d4c8a331464706855d0a0656141908db08a3311446b045178aba145621d847889bf46ec281449588e635b47008d85058a381c46f8875298d124e57f8af70abe2be2228c4510502171c13f8489840607d40bd4459a3761412228c451277617d42ae859d0b3609240098d8888a3171c2ae859d0b36142c6c485f72961113e31985e4883f241c0f585170b5910760249602883704146cb441580f200a20a4c2170a621bf40a443f9864235621efce0f066e358a1ecc3d91aaa34d41908d3c87b3355c6de831f1ac90e86025804d1ad10e6661886e1185d0d2e2c386f1249d0ade50d8a5e852f1c1c290428d814a05dcb59422d85c62f72102d453284103c607680f11449025653e81630a51013e2f987431bb1008645689310fba19d425997b3248a013c350401d803a0084263867d0d5a08b41028021012a08f411c87bb0ffe209cb8f828c845b007420f8020840b007401084c72649076e11e8239070249520c3d46d2ca9015e19b8ec480a335c401881db10bd00860c3897b046e08e414b818713460d2c15b836f0db60ee410289a7070e2634aba88ad126222ac4a188a7012a00843f181130cea187414280510bc226ec02b838106de269c4b4811307d608b44c186ff049e243c39780730c961adc371946e86970adc0c38205134e1b6c35f837b13060f741e789ad1a4e261a15bc18707b225ea102c187012a08f493194e51306))) (q (ReplayFast.packedGroup 6 0x2a4e3e587bd0e952a36213953102612a2e3b5876f0c6127a67b4917a8a8315044f44a898cbe294a542c76b076d29f63e18a7c950329143a3498b8aca262a53ec65f135929e6097880094eb1dc4b144a6d8f86197a535c6b1087129a622f886a94cb1b8466a4a61a4d22976afd917294b3161c2414a4f8c0a44ba444cd011112326a526d4f1061526d63c889b4943f0fcc16d87a300ba27ca50ac05d04dd25b600b896c941b3d1479683231d35270607789c094031fbc2fe49fb82b6019a4fbc2d106d927ce2cc826e93db08441068b0e812b469404a49e98ed617924b6c00f12d927766f287150bc921fe43f8cd493af1bfc1b98fb693a7410418f8ef493a310cc30d49cf9a3e01c24e6c0cd0089051e1618113028d272e99783b713931dbc2f249c787e61a748de49c581fe01ca4e0ca2502f526fe2a69588937b56242ba8482936b1e5c28b49ad8e2e1c4c2f249a78a02120a4d1cfa72cc643e24cfca510ab1266e16181130d0e1a0c2d8857e932f196428b49938dea17924c6c4770a15262639d87410a2d261e09c898092f7028407a472792f61c9c85c872921611c9e393872b2165260e204840b03e24e324bdd06920ca1c94830497788fa120c4bac56f2b1125ce740810301fe390a4b8c7ef0f3925be1378a4b13d608224b6c0191499074e0fc81f103a525ae6048969981a14c4602495f84f6494249ec219229d246683483371db123ee0958800860b0c142f248f1948a159a475c7f50b05238613c931491a75b1c93448cd82ee05bc31348c982ee05bc10448c386ae534a460c04b0c02542245fc32f1e9d22ee5258208917304ac01448b7831a1d5c6764827904e2732447c32b065e3caa443c5db061121fe1b98c8e90ef29442ab4873815600a2428c2a70cbd20ee3dd87cb0d5920e60d282089067023c2f24827866e4e4a412c5b108b1205e05380a30be120368b2846e900b0b8c5ec46c3a9d61b0c41248018bbe0c2a23dca5508f51fce7928ebb063e3f6a35cd19f25f646ea090c50f02421ae4a6e853e8faf0cc41998ec28fab118c2aa47d1826200a23e6c19f0f8f066c01447c18e961c2418547bf901616ea3d7c02d22f105860b081388f0707c49a7475f87e20574104475b803e06848ba855a8e0b292454a8e9c8e071394b6d42ab8556067c9b847018746467a37dc49724d11b96030805d04111b8e09b86d52a7d1b46ad780728d9f17a489f46c5814a082235fc759078a1eba35ec38d02fd1ade26c92ca8c570fb495485fd0bbe18aa35ac4af01b6085489d8931280208aa006c00d15151ac60068aaa8d5300344e8469d801a29aa146c00d05191a6e00697a085e300341784649801a192200ac00d002911b6006846c8cef0034bcf463f801a56a231cc00d2c25189e00696f28c4700343684605801a1b12301c00d222117f600697aa8be300348bb45e1801a57522efc00d0d9d171e006945c8b83003450f4131801a04c22cec00d22cd166e006895e8b33003491b4581801a47922b3c00d13f51526006916c8a8300348d54521801a458228cc00d0d61049e00681268a2f00343eb4209801a082226fc18b0eb233b2244c2192b8a05f223dc00d0da257f222cca450e950fe634b851a87bf1754366836d2e864c521d0c05904fa4c4a19dc3cb25a10b762598c12840f2164405950e8407063477f41fd888a183432241f58b9a191208dc4af18050446928836c801b07d408d8111001a11643e8820704fe0abcace8d6d0f465eb20fac20303ea1164088856702f5046e2cd859d07be046c6c691bb08b204442b381fc8237046c10181f508b204442b3806902f5046e12582070fa20b7c088811b001a11643df85990b3a1f3416e827f25860abc700874706761aa41628bdf17c22f745ec86950a62384a16ec4590222159c08d83df0b3a166c16e8d0886771164088856702360f7c2ce859b1af20b768dd850683fb046c28341119bea0b740fe833b0222358410181f502f6344c6f880310742484cb0788f08743013401883a12c1e22f21d0c11b1c1a1c94700850f001a11643e882070a7e10ac6b685fb06ae09ec1358da328450cee16e811b1ac238342f88d131a6235a216ec45902ea352408d813b03fa141a08dc2dd1ac2116408d8df90a02122216ec47b07f20b7419d8d131a56381cb2a919d074111ee1fc82dd0676046c6fc84fb1a5637c46fa847b0b92564c7038de32caa366c29f447b87be36c419d8d2b001a046c6fc83f91c0217acad387991bb21c74311433b801a046c6fc87990a02116419d811b1bf211d423b823f1c023e6cad38e071bd237b43498625123645f4b848d9687f3046c6fc800d0f32140422c833b809e1602006c00d067615246b0433b8a2e0cec70643d980b2095219dc33b1ba10e8601894f2867700341998d6084ab09ec71541fd823637e426e84fb09fa0f62006c3df023637e426f800d09f656146de400d87be00346d8411187be36c2006c7c703fa00341da84df1c1a11643e686cb0bee1462006c00d09be11642b387bf03ea07f415881cf04aa38342078d2b040e11640fa8e870562044468982dd0496081c3e882df15ba562c1d083f9067636621fccadd035a1f443df80ff15da2bcc17286a915f50cee0498417006608c46ce8121100a2094704425588b2159c1fc400d89be11642b3811b1bf237546a18ddd0832) (q (ReplayFast.packedGroup 6 0x38be18591a520a538aea4191a527dd38a63e59438997f0f041e68cbe9c4f28ec2504e19985e12cc5894e158a0e15342854d01a926100cb768d009c2720dc90b4e0fa33e1c12706ce3106a533ae15189ac99cf33ac7068b690962339a706c4ad09662d62705d72b1eb1382673a83211d1d381e87a8321208106460c88c248c471d1c3118aa69c07436c700c321207137e68778321207937d633a8673171926c64d88df186660c6482149b19ec20c74798470593621c126f6cd771e9526f64de847c9bd71a248564545831a15120f7c42f096d07160fb81ee838307140e082089397066c4e54da594aa155a6c5c6931d8134e669c8da50646362a53ec7cb14f937a62e4927a99d72db468184af19d537961988eb69b6b36d474b44cd825e13324e8c9d113f1378e3e195c89b5f36bc2d840b7816e39ac1e692bc9bbf17acad94ddd857636cc1604ddb87ba0b026eac69521cd374eb0c830d07520af26e8d2fb233d2b46099812f15a20c226e7d19f0a05356e7598fef06463f4a32cc3310cb1223e4478d5a90730fb420283cf1071196618f8fd48cab195432c85811871260e15789829b970cac7764dc985760b041eb94e6904b18bc412497588fa25d42414dc5807a4a6c97185f70e992b763fa8adc932f19544cb4dc387b607526dfc56f287936f619a90189b6f0c0c1b6488f911e3a5c1968ec29b6b0cd47954db3853e0f8a55fcabf1e3936c609591a89b5f196c32b89889b5b347c245482792c22d5a14ac827052919de97b86769b5749dca2d4da99d2606b47804da7a2322fd26c2c2a31b09368e38b87191c4e26b201ac035006e39725dcc1971771367e3e187b90e8d3676a7393ef2b1126fe23e89bf090507d62ea81f49b3719cc60c4d99ad9630025e2c2a5005125864b090111fda1c947f74bbd85ce2f4253fcfdf20320c8c75f48e3977a2bec2578bc4897712ec61942ddac76238cb1d8a7f05b9365e51d84a69b23286c16f4d8f9cda00cc75b4d8da88a28ba6c2c2670bc936064d68a4295832b047ea4d7d8a16141c2b484f89af71f2c1b64d79a8a618644214d779aee0cc418c8ed29aef40c418f8ee29adf3cc474f831b1e8d35b675f8f29063e3f7a6b5c1192292532a0f7c1ef039d2a562d08a948c070e843014d6982ba5baa010c2e900410bae36d82ea92f30e6c4bc4a79840229e21efc6d507bd0be625982f8953f15c454f4a5fa936297a047c5cb011d25f62ed897c945b021c51649fd810e27f2691c0431a452ba63698ae895531f8c55447d5842247c2381c76d0e0506860d087d4855703ac1554d6789624b3a4d0c15b13410c3e369830e87370e6c00e4087ad1e0072040c08100f6021c00e80288b33092c2cc4d658b2a5012420c563108123a64748074918f12c4463463987e618e236fc7e30dbd358e38c96329aa3085c6a84d6184325dea51ec23d1479356e7598f1b066e3fba6acc33106663b726abd48701e90c16014819b060935566c196bd1409353635d91309a973aac18f8f8688533d4c7898f511eaa10a478b4d499d6e3c7c18f8fd69a8b1ffc949428d81420a326a1c0a1014a17c269ec31f205134ee8068f1f066e3ada69ac47d08de34ce2b784828ffb1ff49934d199fa63acc18f8f1a99af335c1e48d189a570da4b5589ea957b29d41f14365957a08e41b24d258576347c1564d239b3e567a68fc2bb07460b0268cc3cd1765335e5e483c719ad29965328cd69a2b1b845e34d138fb64fca521d6ab1485343e1eb919f09ad343615796fe97370a941db43058db60c141da46b7886a5b8a266c133041104560648115173610fc26686b720ae4b0c4bac9750575342e00f819f1a752f9e6068be717ea349c6074d0980961804ae04ca79a120f1c1e08ca69a132ecc1dd8ba499d32fb46188c2f1a4e2fea66dcbc9173e349c5d24cad858a219264dcea31dc23d2418f902c992b31fc61e8c7d1a4e3132647c7db0dc21cba645cc31079a2dfa5efc6f514090c1615383050765225644a8cac9783277c2954bb9814a0ab227ac02509e9136628281311b11045626c8114973713643554b7d97565c125adcd8705752d2631e86aa93bb277428b48278276209a57bc5870f3f1fc43cf46138cfe184a574c3a706112b9631a85e4901b20342f24ae3874e18fa570c63d2aa92b7e107840295bb1d9428b4adb8f8a1e7a56cc7e707f92a263e18a888b3335ac2cc4205840a5362353c7b90f8a1a9a56bc5e9118129465288554875b07dc05589ea861f0eb4099830e956b0ed40cd8801076119de33b97a70bc9058e0b18ab493a31c544e84ad597d20dd46014ad39e423ae41958fe695a30fbc1044acf8db6298c3ce40738bce18040394acd80c6057c21c4acb824e04c42834653814e29442374487886a00a2214c653012e121ca8684289593278c014812702f92b1e85d8ee5064640ca562c60b0e352b0e3f8879c95833fec1918eb4957f3ad419b8ffa80e753dc0394abd935a0da255dc9ad26712ae60ff81f102f919a60ff866905bd2ade4d6836c8c07088c1f691af23fa180a55ac4e90a511326aec84f509912ace3b7876b154d2ac68d28506955b17848e04aab97f61d646184aa98fca1f6c68149c9876e1dac4e44aa58be6181437b46038c1e180a550cbb706e62e6a54dc6050c46141a23dc47b0a2d2a5e1698286952b34642b2855f1781) (ReplayFast.packedGroup 6 0x52bc5354f4584f63b9e13c844a94d74814224948b14d53aa67548f849d4f0c2c1848133243d3a761c097549d3726046acca1b0f452ce6a2282650f96290a48cc2e7167122fe48c8ee71ab222fc74e4d5986520c9c7534919923235647a283351d35105603f84148f9f1eec3e750f99f7a30041e08b84895310ec25450f7a4a207d44fe41fd83fa112a0b2c07b04be059444850ef842a59fa773c32b064a0cb47734ec79d8e5c827f7d78512c13f4e7f18fef063a3f4a871c4cd060d149e2198526a1c31eb499450cb885e1a142504195832a02aa862c2e92eed42de5bf8b830a622dea858ca3b10d53c3e88d80289d533aa419b8f0e997f096c65f50a984b628ba80fd01f071d429e1d283e2a13b004c84dd53f0baa55123e8c01d051a25ec3e843a786b60e9c28b44a781da129a849cedf066e4292701ce031ea942361f78306a1170a848164a69805203b4534508194be42047624b4d969a2d3a844cef3063e40fa832c4071005415e5f18c3505ce2c5282acb03160a349c58a4e538a06411427c47318e62394a827c9fd265e40b2824c1052b793f4672783211c6d294e529941e9c3f04140818e1e85c30b6417082da969b3f445a640f580be03d2823c6b10ba10c1636d94e701520c12822d7590a15371e007929a8a471bfc29881570a46371c05c4f4b9e9600a27b3cf67170540f661b85312d2e308a81ac58926ad3c1e59f90b31e0e0c6c82a502d93020b6265fc2d3145d2ea665f8bcf07862ea25e8cbd11a093b4612d8028977b30dc617856517052d9e5de8bee967f2cfc19a832320592cfe768831d1dc12cc65b38b691662349c59f4ec5a37a0b7a391c7231d8940c60678028945302fc0658a28a0571864032902a9e330c6c32c8f18945308645148aaea05735e44219686a04f0ccc806502385160e04a69502187762dd280fc9ad1f15405e6bc9016a033010ca6f8fe0a02f27f42ea8842a027096414550119fae0c74806498785b207e40ff89869b6f41146db4fed93360b6a7f0c2db13fa0b643e587c5130204ac8904fdf93363f6e4c087a29fb3534c22449c185b207c40ff80eb138136de4fe82d903fe36dc4c04fbd879a3ef2735c4212a3d2eae27e9208912b39ac5d588949fa312b42598b469f9f447c8d285049f7b0f0c5ba48d391a624427dbc6d50a0533062588cc0922b19d448a4fb389662a52548caa90fbe1fa468340ed81da2a427d7d25928f2066cb9c4fa79be23dea7c9c4ad15e93e2eb8f838e9f0719d43398bd690e70cc41998ef6893710c424d849710e53dee7a3902906424292369d423224e1b4c94149eb93d60db24e8c7c513a104464d681109ee754a48b9838e9ed7057c29587bb0f861f2c4ee4f69a33209a277fd127061605640bd4a79a24e29e40bd40b5826a02d255acab506125afc34d4ab5876a2ad40fc96bf1dfd3d5e28391a50e093d464718af909622eea3e7c7c30f961f3c4ee4ad195a20c2a66ec5c90ba61754acf8aba8d8b1b1454c498f931e33724c9c04b0c02264a7a7cb1306e62c0a56acad5182d1cb63f295f90fca1cb2763cf4f065e0c5c7634f4f9dce0c5481a4e1d9c8203fc73f40a18d620824050802890ff21fc1b88377193925ce4b98103020a38727a5c9e300cd3d264d693169e7f03c43c14f3da322515a362c0cb017e278c91940cd81421b12060c0cd0182278a31fc12b0c7d3cde50286ac8eff4234849877f21153cce199907a9e632c1cb088b0e9daf237c1fc4ec5aeda56545794e31960e2bac1e58b1488d34a8432084689c37004469a43ad83fe0eb26aac31d066a3b1267dc0d12ce92f462b18cfa8a8f15942a34a7b85c60dd45e84993a44e1892402c6ed132515f658392d1161d14f64028c0488d316e40bf8145029a11a42be853d127b19fc6c6453da8a614f22bec469122214f2234c63d08d235142be907288d311a46a2857d9dae2fc22add01d1e820c8483d44698c6a11a42688115003a3552234c4d10c5a18d40bf929d1d9e45746a291fd022a007441d9727088a41bc98b8f3308d219e433e8a05204a1774b66893c88d320ec98b811502fe41bc22297271d9e45746a291fd0d5a11a42ee814b1c36156c8d2857d1ff1156e2ee8ecf23fa140c23a886b0ab624f67188a7b220911a698b95051d9e47f449e84692412469479b83b31e620eda799d06f2512447c39b814b0bba386c7998f3796fa0f8c82d4f33950a0acc1d94f31856626fa794cc0d05c62f82792c09f0552197a790c0cf00893c4e020929a8a5b50842964f11985e0ddc6044e3182fe052c5668a7b0302082c6048c1d16fe30c47188841184929ee2578c170a6230423c5c0ab0f1629ea780d4c904813bfe266830a8cef052c0bf41df82be277433b87cb03be5b62772c223147d3b8e25e847c9db317442224ed7a62e134441d4ed397da0dcc6174ecf83e24aaa765d669162538e621a80669c6b42dc71a8e391ff538f670d8e3d1fcd3b0e2f085e490c7218c3674ec18c1e455a75cc5070a1615bc8dd4eb3802e0064b5c86b09d4724442244ea1a3321864734465b8be6191232bc6570cb61522749d45308893a061d481a48a5b58dc29644d389a6296273cc60d088901d6488963700e92d7e2b18b5e8c2f45cc48885270a52185cb1b4e6f8cea4b0272ac3171e31390e09983b49233246479f4e39865a3c7271ad0b71fc5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b8474181af215d3a9e8498f469d4b17242e68a4c8c2318448e44e938d2a0bba659ccb31a253a06ac483ae9ca306b4746413d8a7604f2366c60104ad149629286150d9a1c6a70fc3a321c537ee3d5872e950317e45404ded8bde4c1cb2a4227844e3fca6ead1091705372680390eb0d2a43b26c2cdc9090135de1ab94fb2a7d11ae23586951e11355e8be94b29a7b554c0d24d25847201940144c998d963a9a5dbd557028117a62f490f30bda43c22f4c5e70bd12e7e3de92708bd317a487a4b559baa439257acaf51de92d2e1d490e2965f3ebc90186f695eb0cd487a4ae18de25cca520cd3d1e8d28ce1b88377194125de0af817c927b15bc231848086970d2ca4048879aee3a946f64839816a1202373c7bb0f864e94280879c8aa3539caf84451826a029c2a884508afb278c512817c899b0fc43af84cd0af918e664f8b9f0ac63262273c5e909cd15f60528e8089df347c4438d24861f0c3c55a44e78e4a1b9a253c15d02f511ae7ba8f0b063e41621fec6ff165d0f4e2b18565184908b65fe8bd305ce2c120b0c1610fe2007411695fe82c3058400e846b07a636c4a9183fd029605cc0a6817507c60e9429080f11302134487d8d5687fb05841e995231b6211ac3ff840502da05d41be830b2de22004b4e867d09a21aac823844487a7058400e83d309ce134499286ab0c5a18d40ba84a707fa11121f7c3ef0346028453a44e788d6058400e87ff09a21aac35691690c5a18d45198a05025a139c275814b02da05d42228439002e017c41c446b88d613440b08e61277618d431684ef0a06467cb4a8545854e0ae2277c46b1b6205842689325003a39849af814d02ea11140b9814b2a464eec31684fd1ee615bc277952d1d6913be00b86b1034a0ea415c446b82c213447308ae1003a4d7c2358503094f05d42228145029a05cc0b69325071e18b441d91491f161ef4a29826512ca3f6c51280a50c7111ae2688161264a4d7c0ba844515c2398431a862d003a13f41fec38f10765c9c7c586d728a621bc13285e508d62892116ca412e9d05862688ae1264a05843f88507003a1aac356919b0c5a18d433c83df2d2a452c80f416182c23acc1c79421086a1084b4d92490a0e139408b815d0b721374285855d09a20dbc00e86ab2e4e452431a843f0fb21ef46c8948b2f92082c253847d12ee11341dc893d045a0ff45db900087fb13bc1fe88af114a23442be904d15ea15145aa422d845a387c27783ff115e2294468857d209a2c222becaed0a8a2c82277cb5315e62d2c58d8b472f9e4c32116c57d1ca213bc968822c89df29946fd85aa894f3c9481843df87423a4a0b0ceb3071e0574283850b09a20074355883b2e4e18b431a91490f7a13bc1ef84a7127a01fc0bb8d8d1b6204d47c58161001a54ac15d493da63248ec3e8d32d07c5129e96182af108611121efc4d110761aac0ae83f10a0e00748ab87d100f201fc1d0817707be10fc1b696191b62467c68f84a70c911f4641d815d229a1112277c01d09a2141c759838f02ba4524355863510761f449b9919f1f16457c16082b91b0a13bc067893ca2bf13447598507003a0e3c0ae91490fa24dcc8cf86ab1e264b0c9d38895227d1f4626886ab107605741f8850722ae0ae43e8914da8a645323e8c6ab0c6a18b4b93844500f201fc0bb87d1060a52f28abc15d2536003c989914d9d720db28a4c6ab0c6a18b441d838f0d5a466c33c8a052d2a0f7c7498f8a9d67134400e87ff07da141c28585b3128a1aac8b486790cf618d42f284e709d613bc9af8223079e3acc222807900fe05bc01496f522911a9e52086a6a29746d44a2514992ee11f469a84051c42521c1044eb39d6610e289fd0a520520c8c76f4cd1808209221e9c63d07a5262e4c58cd087a752241e9508d9f960244746497792ee0af27bdc01f09d22f0204ad42101293c76321844a99830c6475849b193623dea5a6cb4d2c3a12cc6604eb597a210e225ac4850969196675a86591e3920068468800938f271c16f4bb79c6604047364baf976e2ecc2988bae88db1c5c2365139862640e289bd1fd1d9e02aa89ad07b0642407266fc5910b2a165c66f51318ade502a807c7cb0f45337698a8cdd286d3fa603c8aae9d231d0c93e4e519ca23a4407f900e94c7298c522846c9fcf3fac7f485a31fcd136e26d93d08f8f0ebca9c87c682c336346c284ef02c1350e6a18a24904b2914412874ea25710bc6cb4f0f85fe3c3a891c6430e994486189905a9e670c947995025917e567c7fc4d918f9e4092571d459117d272e0438d908e2b1ee45714025804a272a293c7150a4d0f461e89396952316845484add87da2b72047c087011d22e6042973a847b08f445c4a07803a045450346b58ce61ad23bbc7db0eed2a360128a8c92df08e44b7441f8b22107a264c5cd099118ae3fd862a801b0fbc0064a898f962a22684c6951a1122de2b188b695470f245514d6587d23592420c20f10812b8e3e28ae2959f1fbc5675111865a416a884cc290ac230ba881d5a3051d2f4625e8bd0a1fb020422250fb8d6211125e8c43114d12f0e5e88bc7179e157c5e14f938876019a7c2c28104fe112a7a8c277089510c621884a69ccb102c732840899ff4ee425d4ba595e22e9c2598ba491c7238c7a884b311c63e4c7a84bd197a215942b08cfe9c870c2c721830894d7) (q (ReplayFast.packedGroup 6 0xfc4f181f30ea2082232bcb67160514ae2958f730f7649ba136c26d27760ac415a803f028a195c35792751fbe2e7c7ed46afa3c6173432b9127056a4a3401f814b2e6605141bf82b1015a40b4369806720ae49bc8fd8da10d5e1f6425d86e1045a33a47b389ed1f7a062c3ac856519d91b4e8088ff08caf0ad494681f304da05cc01f816d02965ccc313801d144a05148f185cd02ea4eec1bf82b106fa195c81680671fe22254ab48e61089211dc21a8e528caf09b40f9817302da189c00e8a2527764662136c2b1056a00fc369812b1a4633442e6830b15a6195c1da87c51b1a09b232bc65723f92b4e369812b056a0ac46918cd10b9a0c2c32b93170f8647f41da46d3807e4a6c946874d0da52a7606888948ebb3f4c188832920851d460a289808da7195c15a9485251a0dfc15891fd1d9e0ebc36980672eca1e8c39380d12d9202da369c2b1056a4a34a428fd317e245ec92a8d790891195e061801d00f228921bfd2a126ce00fc94d406785620ad411f813b2f0a019c179812b06fe0dbc1c683811c92324c596911f234a1b4c40092092e6648c43988723281e1b84b11833e86ff019cbc2837f0b0b00fc03b8523818608f21bfc12b2f0a091415882b5003a00fc8fe81c9061a0c1c147c0c312b907261da86570ed6449a033d785048a0ac415a81c901a21d441bf828f04ee0a0c54e875d09fe1874724801d007e49547678145165a161404f847313c600a4bd48067221e108421a85232461161654e875d2f0a324c23c9785003a18cc21d85850e4627e48074a9da4aa35ca3aec7a10eba1cc2147c7512f0a0914158801d01120a3c225844908e6534c53e933886ff1d44bc2926306fd29b65da90c515e50dfe04486431fb20dfa3a8c1c90ea2276c8874751af0a09fc140827306de03440e4824505620ad411f81f3015a04ec0b6838d070205cc724862715a62a74093851914da49643d081a509fe554c239875094db2cb472487310e4629b43708ff7165e3efcb8790bb1f2a42e472290c51a112b4e56987310e461b8419f888d1116212445588f7176a15940dd4ad38b4249643d097350db20cfc446888b109222ac47b8bb51952144c0c581b4953b5e1415a81c901a20e04596838d1c920a0415881f9075e02b409d8a6d274a1e84bc2838d19260a04139809903e207e412282b1003a07cc51286b10c3620144fc875108e6197a536c7310e46349c7fb91172e1e2e8a2c2d06120363e2482f858520b9072628081c88ea35e141408e608393072415a87512e661c8a3a8c2b505625e14122857b09fa11d40f9875114da5ccc3984a6daf0a324c724801d0dc242cc3bf815f1ed624fe536852a8ea35e1427e8475048a0ac400e893f050209fc3a8493f952614443a6865f148a1b5c318477f9172443c91885311c911d763bf906920c61dec83342fd8eba0bf49ed473f85420b4c3e58a970486290a32bc3af27ae0c042f8c5e50ad709847a4405580aa17c21f9c5e72451070610c88b9003a01fc03c816f03822a72100c17f07e610f445c8543043205f40ad801d00fe278c0ac82010e9a3e9494c80bf145e52ac7b482bb0ad60aa42d843f387e6150c100874d02fe52ac45c801d043205f403f89e329ca2b4cbc280bf127d0fce2a1820102fe42ac45c821902fa01fc0ac8fa5003a2f4416e42018432150c45c801d07e61d0c0be817f040201fc4f1873f0e8618dc00e80bf29560aec32b882487e70fcc8b34a4b9fae3adc191900c87e745bc10c92990bae01fc1f9817d02b2150c94d8a930a8622e4a728a5f2f0a223a1f9c8b9003a01fc03c8a4b04324a642a1916d071605bc10483f32f0a34e44be8308a2df2ae43a19608a2db08644ec4a29a7fe056c10c88b9003a28a488051679172007451540c19172007406047c1a23e1f02728ce511de945863e6921e9317262cb7c48018f760d6c4004951a76e25428afc1ff02f9455ea0f85dc9ae75df472443ad875a29f41b54cab9ae632aa103c5eb040e592a8a6c5eb22970134697514982ea4ce2884c82d124d371e13b8dc7262543eeabe94eaa1d70a0494d40bb81224504414917d298202ec1e294b2a1cb09fcb9d4db5879a0f245bb4abf8f761ffc7c547d7957e1f5c6da4e678eb20f147334edd890212f4ac44d559aaa5c9476e50afac4e514c9b650938892125c22547638ec64d327bdc275058129c696b91f88af3594c04041dd8af20772254c4a910d515e61f080d1057a163453884ff0af23decac49059897a120a7bdc0d12be13b0e3d384879ef6121a0a1c1432bc5130e3dd84c2948f1b6c52346058f261e343028ec2a09b0a8c50f4ea78fce1cba561d727158521ce4398ea6a08f4a74741c2811d053c062f78f00a01f197c40244b7898219f4216844309425a2c31a862d096d353e2e685c91a9d3fce8d2948327bd3ebe08a81609eeb058ca5680ec9d9b3dd43f48ecc9eeb30b43f18c2e9db33b642254a47948e25c27a3c64f05393c96172938313753c2e15d9653054a0f8a3c4c7e10f112b6e3de8ada91d70f744754f099e122dfc6188c1d09ca0f4a784cf090aca158461184e518553c265bd8b8509ca151a770c44d1acd3ad68b9852b201e534a759c4d12f0929de2b484e514ee16d43e196609d070a0c2344d2f806234ba6d3cb771b4e303a0fdc7bb03f5397e1ed82c09b533a0c72f8da89d07) (ReplayFast.packedGroup 6 0x41474690d905623f2c162956f10ce4504059406f84fe39348058ef500de03dc07f80671d1901be77a811f09fe437c13f800b04e63e84015806f1d1a024e064806680df39348788601009602b403782bd1032024c8a1911f068250fa049d04121e23934025806f1032450caa482c3005a08d404990cd2126367208fcef504fe39341398fa12016002c87890f521ca019c74680ff017b439c025872500de4894367402b855e002c8788fcb0056393474390f502ea402c77a808d2186439c39280bd1f420b144319558817b3a1c87a827f12ba0c8c820402ba0160ad474680ff005a3f2c87d802a8167046423990cc80db00b407f80ad1f964234ab780bd016500ae4e2900a80174b0c14090eb1e26003c009802b1c9a3a3400582af2016423407f806d2082426c597406d80da43d419187d280db0a047898e8d25863934005900b01fe43ac01581ad055e4234059882b107a1f4c0098b672082047c0a0400b85023c4c0f987d3035a43ac00993bb0bea428c1d581d72016002c03643ab95ea428a0ebc2811e260af2036c31b2081002e51b848b009e075c14f83ab211e1e7cb834003aa26000a004c0ff001601b40038009176e02ca005c81f103a20f4414800b02812d7eaf381408fa74eec77a44db8bea0a0411b874309b5081618e8ef6835b4eec77a8b5f064608140d644dba4fa1f4c61c8604835b0a045af8f1309b606b485144db86363a12102cb5f05e64eec14092c3295e43ac0078f13055e081474a8e710e862e7c1ee87950f1e2ab445c931925724c4c7c58eb3107508165af82f321ce06bc87a82af27760a0496194af0e862e7c1ee87990f2a1e3c1c79015155a22e498c92b9040a395c07f84db0bb92e7e3a182af0bea4eec14092c3295e08dc37b8e9121921b245cd84450c2e058480f46178c2e35e25cdc6a50d462a925b3c48b07ae013a51bc8010d96013cb9c848b0f261e3428b8a3715592d7e1408f1327763944851904125863934875800f00260a0484d82af00563c4c7468b5f1f9602445974b5f81fe402a597cfcb20163e8402582c500d620644369143053616fcab64ad3a5422c4254ec5312dad2a361398910940b120c24084c12b11279e76e8482924f12f4a2d482f820200b4411882f00da001c493492b83fa17d4225491388661122166c67505990fc61f887190b3523ee3d28dfa89ef1f1423a84f72b851df63be8b5084a34514128430ba0a645cc18544c98bb6132225bd52311f5106636d9160846b106411a4431873612da00dc01b086117060f985c090031f2c400414382b2050a3e4c19f17351c563e4871484d309bc2ea82390b92356413448d3842e22e48774885a3663402423c01f15191ede11c88d2814308ec05045e38266374a264c5e3099118ae11d862a8863003c21846b3810e3a6a33dc3b91e3119e62bb80d11b85184e47f91d312160fac42682cd02a24eb2303c6f12f1910a611293f0882f0fa43ed86ff0f6d0fb6674853117d6308c6938bf682c30584950422f92261cba0efc83b283d0586bea84d102c21ffc21f8d4502de05d49619219292e1ab430994e526be0fd408a801d0d1a18d450286b31f5e1b2c94a81df056611d46a483ed0852105c11789d30c9a17bc3338d4b124624ac4868861110a181cb2595211d5d0fb61f68ef91eca0c7c82543ed88523f0486391b71f2d077e3ff86ad0cf245a411183ed1a6a033415d41618ffe1ab433c9169292e4d7c31a8161056a386c12441618ffe1ab408a801d0c6a4c9c90c94970c2619e433d972722d2466c30e8d4506de4d7c11183ed02c21b640ef84451db22b3400b86b102f614041e78223088a2b340bd813b030a48ec1dc94e5003a361c4f380ad108e434c7b38ce92e1e40f2423cf6719d227b40da88471116250c19f8a9d200e3e747e391b721d92a765de85a30e65058608a81611a89113e31d844e952b36d460783c71709294611d948329ce294252bc10d24da08aa50ac6f30c6e1d324e0c33721e525766a792e29103459452b481191024894a7946e7809a259a2f5c5eb0d26455472c46d38626410a357c14b053116160ff836914290dfe54a8cf8861f15945af4235846a53fa147c477088902fe2c28fd480cf0ad413693c704da02fc139837f056200fc1478ad300cd0a3e13680bf04fe09cc9dd824506fe0ac415a801d03e60e040a5816d02e60e340a289c10c4e2894147895d1ede112444886d310060c3c358428f83e65ccc2c38b2f09fe112c22484731a7a1ac205fc26d003a00fc05f817100ee030c2be40bf8d5e0ad47f880bf056a1b9c14782b123fa51e4ac393390a0213fc9a386f101a21abc1bf9735194e20442398fe7166a12cc8004811953a3ffc8018fad0a76532c4628fd71022568254ecfeb06223f7205fc0c301a21abc13682b1056a0074512807723fa3fc444a80bf075d25768979203112a3fc2147c2b50d5e25741478fd5056a16167fd83171fc50a3e2c2812b04da00fca11828f0619257654e82b52e6602fe095826d007e1614a11830d112a02fc4ae458584da091415882b5003a16148fe81c8953b09b415882b5003a00fc54e87c7075e01dc8fe4a9d856a5ccc54e4ad3828a40b23b1c6830ec51abe061837f00ce09b4158801d007e2b4c35781f902523b4416c4ad3803a09b41bf8067056207c416c825b14491abe00e837f00ce))) (q (ReplayFast.packedGroup 6 0x23560c78b60918b063cb5448bd831e528a0f5c18f03d5204e0c78812909b063c42648bb831e256a43bc18f12711b960c7890e8d6b1e543c785168d3b359c9708bb0844324c41108e6b0d69163678f80371d6d074e0a5858d03a6533c45d923a8cf7196433d8cc11d2d165e11e8d2a8b2b49a44e34593ab8a08640bd81d103f222ea2c8c765281515de168896e8a671b9413744638e061f3a14bc18f02ae0fa448188ff11ca204c79a829688ab179cb10418f831e37ca229c2232915063e4c2818f0b2a164429988c4831f063c23984531c0910ce53b87bb0f722f12212c78f0f2a1a720c7c985097a10cc694818f130a10942cb85930b2233842bb91dc8867133c4c244259a8e133c2cb8591097a2eec0d785970b2237dc2c9856f19c1063e4c28d29031e10946e18d87087a34446d78d711abe08dc02185f70902125c267847111aa337c2318433086a295443b442590ae22d422a8de7092e36bc2cb8591099e13446718db51c09063e6f08985084a063c2208d10831f00b4026818f117a208ca7e8d94884b37fc2128807122e17fc4768e049b8714046c3445388a6379a6c3cd87130936d634a8d949b5f10ec6ff4d878b2e164c2c884cf097a5f14670418f8b2e16540c74aad9d221e545564bb9977238f471d8f412e2a41e25dcc43b1fca39dc71d80ff1e8241e483585ef0dcd073e5dc81ce9b034b4c9ff4d73801e005c7f44d5993325b14a8f4d53843222e400e924b155d3516109975a917722e400e807d00ee22ea318c6312419350e40b842690ef00a4279887693e71b944f9406d85ca0b348ea806c99a717bc9838240941b45f48c44057941a015c6694d3d863e410a02bc32100ad34e60c5839e9a030d5c57448cd8cfa116c26093fc83e707cc4664a3783e628da05ec1f30179136e0f984da973707cc5cd48c983e6232202ac1f300a907060f981c0902f07cc40b40cd83e60332302c1f30c092d2e0f98b4a99f307cc70f4ced83e636ba656c1f321c50e9e0f983a6994f07cc6a14bf783e63daa31fc1f30c7d02860f980a0959707cc565465583e619524cbc1f3132d188e0f9862289b307cc26c49dd83e62772564c1f3159126d60f989b4953707cc54d4aa583e62a92527c1f3149d11ee0f9847a93e707cc4f9498983e62622478c1f311e11b960f986e492df07cc4b746b183e61ac234ec1f30d390a360f9828c8d3707cc34d464983e61922313c1f30c4d2fae0f9914e8bc307cc2f045df83e6177a098c1f30261166e0f9859a8b0307cc2c0456783e6159a2a4c1f30a9114860f985208a3307cc28c412783e6049a28bc1f30a2d08260f98208979707cc3f887650bc12f16a2084e52d052ede0f98115003a465c2cd88048d5307cc16986a897471594108937923a24e2a5cfc31306563b225b3c32d1ded2cbe0f980cd05591fe61c2870f0ff248f411292990a021d2a102c31b040915063e18540955b07cc556878f1d212bd60a597c895bf004456f48bb83e6086445d4adf803e422a55ac225141129ee8548a5e802b057400a433b8aca0cea4e2c03f1f8916be2d7850a85ff004c17f8d2a92bb181c37887650ec2394a4a8c3ab1129245614f952e90c707bc858483d86824692359cd2717950fde0b0838e868708ec5e2431184e6353c12441c9a9a645cc93441ada002218c83781ad055e426441e928d008617dc11b86cb2b3e245488f41ada0de4a347e181ad0622426415a8e8921b2072472380ff195a3e642cf844a83930a0c6a990d704a63e620d6cfc320de4a340e49099056a3a2486c8efd27420a0c7cc8e4700960b140d683410686447c81c41c9a0de0ee441e928d0d96447c28081c92ab61c3c9d2912e83931b2cacf928d008617dc11b87cd03910c4694680430bee0ee436d886320de0c441fb86cb2b3e447c0958501278e435448a8fc30d6655a427f90d112a23a0c355495183e61b6c62e8ccd058a3e6429d836304c2097c86385e51e1e265a48aca3d04be0ec2431cf8525190c4681c831120dd20f618890388bd717ac9c89654869321b48a1834890573ca453d8968905311a4bc2481f84ee49423e9c32506220c9c74c475d80ee05e2304c29f209d122e174937c87630a9c1528d80875f0fac48a43ab853e0ebc0fc8950833f067c44a83b909160af20cfc8950772182406781f30f8a122c1da819f033607b41d887bd0f961b6c014868b156a0eacaad468b84b640b2304c8950772122c78982b88a8b11047c9448b853e0a9cb4f43ab8c120a0415c8545053e1a2a05fc75d017d09b617380d902150946185920e846b17bc69741d780ee01f401441ad84a257720a0c8b91ae5047e45c8b34817b17843a7406d8fd62b7a015c9c52afa1eba004d4a90026122a001c009000600ac03696730167334415e406d805601b477a8335214501be04a8eb880db000c004802b057a22e41364009800600ac851800b21e20ac4746806d1c9a00248f19673201603fc18e90411a9e02f47d04009856200ac8518e511dea3a340368e4d005a0024805406d8056428c743817515e9000e0368fcb016609fc726806f005e04ec1398fa1009600ac85182b11d1a3944001406d816609fc726806f001643c41398fa10c02012c805802b21460a4c162956f2a6e219c77e91410232433423890ed036201b42398e8c8167002c87882731f4209fc726900b01fe) (q (ReplayFast.packedGroup 6 0x2e0c9dc829f181a39441e5811516264adc60b84af00ba4b52064c5a1037230cc0648e190b66303411084d306ba0f5c3cf95cf1baa2e0c4bcc3c725a91e7e2d981b90442032426985a11866386458983d706ba2e0c5078a0b17c220d480091ef0aba375497d94830f42373423984ff036516ce0648b1304420f5c3b381b91866283c50593b917c220d48f7855d2ee1134e67f976481930324269422197fe0884bea8c0c84430d745c183bd1c8a06e461984b305d24b9445788ad11a2400425e8c3305d2088460b41b986ba2e0c2d0811516260584606897917fe0ef42c385a525ca1e7c4578dd5106e1d942d98c17277e02b40dc49798ece0f5c57b48cd938a47f2356c4d10fe22b0c35686ed17bd10c608a8431162516ce2ba88cc86bb5044606835d12f2077461b85b325aa15742af80d1283230a21aec35d28221ed645c97648b671ed4606435d92f20d74268900086bb13442d9811516263ca460681dd2e4e46841ae85a492f312ac67d48418b7230ba2d2c3f5022a2c4c79485b9185e1fb410984d119f61aac9de8b8300ba005461b8bbd17fe0dbc7d7833b0eb2062c36c85a48f6b0f2461b479f8f3e07741e38b828f3f1fc4617811516264b54218c4af22d6305a07dc115162626a41e592d5248612bc07d8c17108210c461040f7985e045458980f7186e0f2c96a84af182e44b40fc94ad12f103de08a8b130aea1d943cf88cd07721ed460b405d81ee5d9433f89b9186e30345c183cb053e46fc95c805d256e305c2dc8c2f177a12bc968836f1caf07fc0f8805315713946b528e509cab133c8004e5198662e0c6068c37185e5ecc722c8b91625129e1c78225094d38f678986aa941b283442d4cd990fe12cc2aa4a33906a47ba389d2550e26567a2aaca330aa9324664883772c7d324661d837318bd1556648837319b1154e2aa855303ee50ca072c0e507b239547954e27960a2fd41748bfc9c3f173c2c3860693ef07fc4fb4e1b97da2fcc88c8be49c2322e4bc24a638dde298a702c26905b109c6bc28291050e183c1384ae58c5a2b92440c8811b1135ae78b8d6b1ea502a6a9d91471c5900d632e80a9252100ce01a8e6300663a7a053d487014e08226ffc9111b1a514a6fdc00d0741378e6f193589bef05cc0b68053810e0534512814500a537ce2c393a49bdb190c148439f8eb20bd41e1839e924b17542e691c7156d212e3ed965d0f0d009e3ac884b004d1efe3df892488473b7c211832b062a3cba6f3c03d008605fa6d4c0f11571267694694ab02fd15b60ce856c84d709ac4ce838e9b0f17dc6684d199a9e49425afcb61009d205e40b8a24940b0574af749c580f201fc3e6489f91a6144c5d94847906a5e2241fc329064e3bda419d4e324d51f861d787a2837f06fc0e182088ad300dcb0644338ad210ca369c15f270115de3f387e11a0d0f6619686d2836706cc3bf8da8860702248fe41fb905a20fc0d78b5e83cb193c6f641438eca2812029c0cd1fb5003633f896d001a361a01dc05303c900363208161002a213c08a801d0c6a18b400683d9060620ca006c641022a1104b93867f1b06466c009801502ee18b400f803b258605844b681750cd2213c00e8abf028604d400683e30aee064e06882ba8287004c09c81430f9a0f8a01dc64102c200540bb867f12da05d4334884f022a007401d8a2f088218d4316919b1b0656749b982b905820a8c05685e5060607ec5338193112a290476f430386060e3a0fdd59d03f6407c1688846807700e401e82c0802b4a043528641002a00ec7678de722b900ee33f8115003a25b42eb82df237e329c55c4015a5021eec33f944526724c5c307801500762ae495c82a1054601fc33f9445022a007444f8ae4807700ec68c40158cfe511408a801d002a4a043dd93390fe21ffc3208ecf02fe4cb4691812b138a36326f3c9110bae11126f0c0eb144a2ae252bc21514ad19461e586508ad722e400e85c90ba615aa1b2d69506c934a60828fa893e72ba4b7889f294371cec35a86e90dde286a205d1c3081607c4694458385b60abc2c14dc3820217bcadc896710be001c88447938abe301a3c6c78d0f26145a4a2c4c70cfa2512545ca8b241936be29897889b2322e400e8d910c1a294a6cad105161d35b6111815d1c21357e94485f30fe23cda68cc12b145d1fce11194851abe1fcc1e78d948fe7088c8e187f502c253946d7927d1abe37a491c8411290a52ac45c87bd1b86374c68c8ed31ada25dc03487f30bba1cac6198be11ef203645de8a829ba70f3c6da4dc3a2be0b7a6d7cdaf1abe52140b083cf0446470c3fa94e5117236545258db58cae12ec82b8d27045936be11191c30f7a25b40be81591b0d3656183815902f9361e03f8a2e9abf05748c14d47986e0dcc5f94d2b81fa324a694c2af05b134468b18de894d309cca2945938296164a260c115003a13045344493806257aa187c493061e2d8c2b08b6896cf0cac5b34ce3a2e61c048bd4cdf844a1d7a660d0c52efd2f161dc836317775e1414f82b886c70d8c5bb83c117e90d8e1e3902086b70d6c1b1828696c30f5cac38d0e94ef11747134a5596ae0ddc5a649c79c663c7c80589858062334a4adc599238d24e689e9788875f0b0c0898a1a831f063c1d74417831e105a309c18f0c2508be0c7822e921f063c9d44777831e1dda476c18f22b1) (ReplayFast.packedGroup 6 0x3455287ff0d4a050c875912f1e262afc135800f006a5a2491d8ed9112a12144b99099097239fc720882f11b5050e08a801d024a19fc427862d154a1a94006804f0cd21904160965305720a8c5728abf04d65114512920514ce033c5174125822a007435640358c62050c16081430be61d0c3cf8d492016050c3a184ff0f3217cc3cf87750d1a40142de892311ba401c78f8e6d1fae400c36081250b86385c27181e51ffe3ff429c80351f59050e3ba868d0016411c0a187990b7a24a40fdcd8f200e3adc0fd8e6c82870af43b486a31be61fc408a801d0b36145c1ae81428ed343ac008800f0fe2045400e86410be61d0c41d97271b064ef46af859b12b65ca436594cd203d18c63a1804f25122e6c6f486311d0e1da4875800f088a1db439b84388edb19048b48945157e371c06589511fe11da6875800f1d0e1d0c32092891736013c15783f72d12111476c8d79157e45a2318c2bb0e8619045cd804f08fa34ccb3a958922d2251455f8ddd07bd160e3b4876d0c61102603f8079117200744f1842702f908de5988c9505ce32d2042c03d010a08dc03382b50562022497194e52faa01e4a42926f0b9217341be87b90f7a390c13782db20860b946da85c6846f403404292c308120224a72807925c6172413788d502ea1734bea8237011a110c2c191fb24de0af43dd941f11ce27149dc88c9097a25ea473c30907da3c1a2c1c0892586023422184ab010a1024a72807925c6172413788d502ea0dbc02e85cd2faa00f415783cf080e36d418485830586261c3e584dd283e4cd467483ed11ce268a1f6c3ed00b9235602e97d5044652148e18961055e0f3c3de82db1b6910260448408916f0f3cba24409a5c6088c1be82cf1ada1734204812b256121c6053847c90c71d3402e478985b238a416d43118622003c84e476186822442388c8631b2d152e230880482c7058c87e41b9885a3dd497c40fba81e519c54e405780ae03ec19681b889171c4476341138586044c51886b483ab03440ea440d830205f403c881687a71394a944399a3fa3b3c66f409d8d1a12ac04e91e105ba4fd41cc8c2509662c321ccc68d095602748f082dd19f600742458b7f0732161c70f887107ba1fd423c908f0f42017476687530ec22fec37a83c103de365c49381f117ba103433a88d506fa2fb21ccc4ab19f602748f0848b16fe27b434682dd003a30c43ee8cfb23c22dfc9fa8c3107a6322c2a5847d015a22dca7283988a971d5c226845d261a23cc4a7878889171a34255809d23c20b7467d801d09662bac2b0848b162a1d5c2a5847d089a117498688f3129e0f343c4d21b147601722a5ccfb15d615842458b1523c227b43f480ad079a22dc37084a5a9ca0172245c58707ba423c58283c1213d02762558cfb0d1a00742458aeb160e12943f5935314b2387c16e8b0f015a01749fa8377013a2c32245c4ab19f612cc245844d2ed611e46048b7f0ade0ba43c48c24891712cc2558cfb0d1a0074aae82dd18122dfc3f5821305d24fd4612818d0f12122c618858714b2387c78880ad00ba100c9e088ab115e04ec4a188a50a0a142c26e86d90dda1bd42a588fb03de1874221448b891623e68c8930c8f1311f423c80ad0b0e26a461844a5895633ec34684a52aba11345838aeb041e2c5434682dd161e116c2b2878916191296255976b094a0b723c4cb0715d62c547188757261a23e447988b1129e4bc434b8788894b2c1c67d8aeb08fa129423c80ad2f0a161c2b78b1513522c3251dc7fb07160c52362c14b0d89122632794c70692248a0e8d0cb14761f1c2f241c181a216242448a790432052c0e881f903823582244c14b0b12122253cc14b2d59044661c811094c7258402e4a0f8a6251849298a9c941722e400e8d728da7066436949b9866a3ac22e3c205158107162e38cac8197052c10c817b1aa6032c0e2498f8572071c15d4713a85a4c5a1b5c71306d522164c7837106ee3292428c5db158a265a22fc45f1dc521061c69122907f388474048258fde298a2d4c3d90b5103de2e680f6903f022478e47c78ede2142260c67d09811d760078b3884db12cc136470b8bde46122a0c7b90a81059e0b38e388d17056c3ae44d3801e1a2a05ec70b0179076e0ed84d28e2320fc6aa42b78b920ada264c711099115de3f585768f3f2d846ec42ff803e0bfa36dc5f5103d08ee0fc823a8037006400d456b870215aa295c15f0a5518160ba8cdc8be3177c53c44d59d6a14a21f7c4d507dd175636d8f0e8b67408c14845a587ea2212269c3810be110c61ec913486bb17cc3024315942a2092172c6db0f8d0ade2ea912a810f021c15b423b83da2d2a114c23b19d9088611d8ca683730c5c1978e9881f73bdc821831500ad03de2ed86cb157503261118acd0301017602e8c2f266a03246198c0d01ee0b945f0976500ba08a461740f780ba30bc72a84ab00ba30bc9ad80c900ba30bc9a98e508193210402ec35d1706032461b805d17fe03dc6198e7b1c8903de07b835d170601745ff80c9186e1ffc218884481ef032461b805d17fe0d745c183c5181a39442d2835d0b4203245de8c3701ee2e0a02ec35d0b4203245de8c37170601740dc8c0d1ca204545898f2901ef03ec07b8c2883730f3c5058a0f06ba16840648bbd00ba2f8445c8b1314660584619405d819230dc1ae85a1177a)))) (q (q (ReplayFast.packedGroup 6 0x49f41c3873303f6434c56f898108763d2a1f8c14d028a052c2f987430016257c36c861d0dda021c0fd8387155a4dd20fdc8b90e665e148878e490702234cb0d872c8367002c45c801d0e8617cc0fa8c3903fa1c4403f86531191050e0118ecd1f0642dc2ee86a1041a4d12088cea71a8234fa005c74300162d7c092400b82c219043a1838f02ba22e400e85f30c5a002c5cd928921921cdc55b81110286360400688e082871d0c32085f302c20e3c0ae87c300162e6c9448737117200748648ab702220f8c6fd9205240e0a7c1ef411182ea05140a684450b6e37fa005c7431172007437684d11abd00263a180090016044489787990285044600485f305021d0c26c838f02ba52a4009800b146e4eeca559319001e22e400e85db124a049433f8dd6801717cc9dd8743252a002414084d9071e002c1f88d9080171d0c2f9800927764a5414094ab240a52a400988b9003a36245e5854b258d00269dd828129564c64902874309b20e3c3af820b02ba360425394a9002617cc668800b117200741b7861d155a257c49584db2cf207d4322811124fa4924255860b00121dd46c489cb234e5e140d987d903f612f449485bd1bea1a8410d893517662ebc9c444d9a7760a04a5593190e86114c0b083470446136cb3c81f524fa2b1456e84d88f871d0c09247a585660334014814d00891db66d1847308891da68878e491c4648c23adccd916691cce52a8b57169a238c39996ed21091646109820f15f515a62b48e9e8a5b389418f8e36847317d4b9983dd0a1209ec6a782390c6a09ec45c9785072508e6af297330a1209ec1ee82390b9a172c553838f06be26d4132860f0eb614b42c8475b887610fc24182b3019e1e8c6c681f10b3a4c622c8c50b1ca6164451245098eb61734284959f0ed217d42ad45098eb617d402b919f0a1117f62fe8ec08ed35ccc1ee875b0c6e18ec2e687691b620c323b4cbf126721eec3e192dc8eb70f5cb99473f9566483219ec215067905e61c381d702f1123eb02848e8d6f1e943d686a08d5b431c4678f988d171ad41f143a7874e12da175caeb161e159458a407d829608643458a9900fa0baa351c3d724590f0e04483c28cf3022457a45118962485a23fc14b1ac10f46413900082c71adc0b143c382961af20e8d59d070a172469041c5a00206e6a729784804f08f48ba899f09fa1d6a011c47f186a071401183cd004d008eb528c2d004601740e88531183e06e423f8c35038a15941be8bef1a4e0f343708bfd1b9a309c3ab941b243612ac3608956804f06e4b528c2d004601740e882230a62307c23f8c35038a159445c8b11042a25dc09d80271b722ff46e68c2683a306e423f8c352d4a30b40e2802300ba088c0e8836f0dc21afc9f58bfc83a35a94616847f186a071401196b100b906e60e2847f186a302c1e596a5185a1594011805d1172281c0e88531183e057c1e192d5095606e416e43c380460174b528c2d0a62307c60581c508fe30d445c978507860ddc19d43c389565e2c16e41d1838a11fc61a8c0b2d4a30b42b280232cb201720e2cb810046017423f8c352d4a30b4a088c0b0dc20ddc0a49573183e378c613402388fe30d4b528c2d0046302c0e88b810b1219e4068821d07b60f4488e9115184e345c5fe81c50abe2fbc1e1902e83a3008c605847f186a5a9461681d1108a19a45fe41d188fe30d41e696a511720b74255802318164fd4613847f186a1d5c6168565034e1f7c36088a112ae1e1c36c838b0046302c25588b92d4a0b743fd847f140e285418a8a930a22176c22e865f03a21a8a011c47f186a22e458896a5185a08541fa802309560b7467d93f51702309c1e586c1114222bc9be894d2f0a4adc35686a28d83212445292d927da4c32011d6a5185a11fc61a86c1170203441e4802325a2157c1a28c26804703442c4836f00451b061fa847f186a5a9461688b90aca0f2c19d92d52f0a1ab44228bfc8d5b0dbc503868d8d0e4cb40778de08d0f1a0c54986870b6119a61e78da08403052c100447f940e387cbea85871172302c0ee8b81078e5a94616868d11ee22bc4688849120e22ac4a1805d16220854503847f0cd204ec0a683d72b5a2ff4613818b0eca06d4056913114b257c482c89e30956113460a950b2b6e14c42108233183d11fe60596a5185a22e40ee8b81078e1a3447b88af120e22ac4a1805d140e19a423f97850a161b643ca878f0dea28c40899181183e1c6482689dc8cd322e40ee8b8100ba5a9461687a1274a1b648c08c1f02be4d649108c2705ba19a223fd6a5185a07745c083c70d1a23dc457884900ba11fc28585050db213946a88c1e8d470a4c9b744878e1a121a346c36f06ee0dc402e81e917dd11fe4838b81184e11fc25596310cd3083c2b0953288ff0ee45c08c270cd211349a98c2d25b2161c23f4669984e2e043188c3507724d4c1eb8c2d17fa158479e92e48c6323e49be45c38aba0ee496a459b8e121b5a271c00f002e099452143ab875629b225cc6730fd250c21d5ccc121050d7688b8c4f05c62d02135d3e319d64f820f2c73f27c104960b084d1107600d4092864107be3ebc0278f8a828700d432090eb1b8e3c4c008801309a20af431e8115003a190441d8161071e3e2c0a18ae5054e35a20a1c5db06020ab201acfaf024a013c1d5867f0cd2213c320868d0c5a) (q (ReplayFast.packedGroup 6 0x41bc148805b00720cac1898eed0a4640e2033d0011dfa07140338387200241bc1a483351c8e03fc37b8e8888ab0ca484c4335a0de0cd49e3434988223de46ae906f11722db457d8b650652211484c83cf1681019e0e290011dfa436486b88b900ce426415a82af1d123f0c1a4906f066a391c07f8b4f06ee207c724434984fe09cc723860b1f31019e0e2900121ae43642f38efd065241bc13f82731c8e3e640338eed005e11541588fc30692193c162892318ba0f2433244559c8e435c86c85e71dfa3a2407f88c080cf391c8008efd21ae22e403381ad1d12476c86d80ff15ad0ca6194832721b606b477641c58ca6400201dd00108aa1ab4800803b1172115427b9785038a5f5425d927d20ae1b8486d44f789ee1c460058fae89ef41bc800803b088a0e8441d8455262e058445c90d3283e1ff46ca947d1056455a22ac45520de111422182831eaa1256192832d0626426486d90390be62d8424a4455888a0a142214335a002265414182b5055e3e6486c90d71d12094c7e1403ba0020b0c01d84f721b20cd4140827f04e6435c77e8e4708aa3e6219ac03b066a391c2ded2c308850cd680086ad007613dc004c00921b64eec7768f131d12436419183352072426418882af0b7a3f0a27bc03b09ee1c44223929d02fd1c4627b803b200200f494d86ac8def22e415a806721320c9c77646ad8d56194a27bc03b28b60b0c85e90010486091437b827705063e6456f8e470096556443488671042450438882b1205a0b644fe82db0d5a07e427b4711a0023a248ed94fc8def42f4161803b21ae17fc800844704ea3e64aac9143122e45fc86c46858112391a04fc2c30542027c7e18119218d1976192909880773d5432e8685007200ec06186f720de01e411e91388def372c837403b80761112342ce4721b242f47aa85ef229500ee7aa90d90bde0b0c85e81751dda00dc342803b1f311a1602c844304aa002c701465da8b625d232cc5ef21b1194e77e80228c1703fc68445bd9f32012c01690010b6f03fc7bb91508acf359ca1791ee8ab31d3416c8fef00b9152e44a86090e4514ae06c82e715051466282848109ca197494843179ab60cbc18b8eb08a2f39b474586951d190d761ae8c4512320d7465444db853e29d226cc8b9003a003c00b801900ee3b3c7a544a98052033481643f18a2e18442ac4395ae2e183c07e82390acd081689f8205072902ce05982b8872b410c19a8ec8856f12f4710420ba24e2ae456841fb9e720c5c7b841b38f3e5ed46ec419f872a0b6a0a1c9970901029e2598a56810f1bdc44a86c70765013e37483af0acd002e0538743001617cc0a196a7070e0a14043895f0a024c640cf804f05b2162448a404f8e86002c2f981432d4e021c280804f0012324c6a4419f8e86002c2f981432d4e0a140438501240a013c1c387c512be00241d9819f2826324c32c80cb1129067e0a187c50e86002c2f996a7050a021c2809205009e0ecc0cf83870aba002445c801d06de1b64515856f112a428c32c82c12ca6033c23b8aaf2132082c5a68b5719ce1a5c659419fad46050e05396a50a95029e2c38087810e47fc053808703da07dc0fc9205141654d422081b308f1029e2f987430dee4d1c0538143010e002c4af8009117200741b786d92faa067c9d282b92ca607ecbdf92c70a0a033c23c843b08821e9c98c8aaf2376272c105922d0ed2136ca7641fb801622e400e87430be6562492080cf08e636fc319802900f207f20cfc5f30e861bdc05380870016257c45c801d155a0acc3ca878f050a0e0422789fd2632067c04f885102ce35fc818419f850a1d0c32f8c9309b5029e00488b9003a029c22782bb0cba12020a1c14303e2021c45c85f323fe00740acc4bd0e21050e2f98087117200740a1801300fe52b4a459205110212f415b4143810e17cc3a1800b12be22e400e814302b254d45568645187249f48f99249289e14148dd901e82b322e400e85f303ee07fc0ac815f13c6027c25486851101050e04385f31172007405382850c6654d4a45920502b22202053c00b00122ab416040878be61d0c005895f117200740ba816d02e6021c07888910a32289404d9058810f05340a2817309fe17cc3a1800b12be07ec4ed80a702862ab40fa927d0a5647cc043877e8287029c4ed81fb028a05cc0b6817509fe002445c801d0286120c15d82c108760fc44d087a482870e1c0a6814502e605b427f800b117200743a186270052050c21d954d13421dfa0a1c145029a22e400e816d02e6189c014814b015a002c1c3863302ea04ec2f9874312be0dbc22284350d62017c3bf818505b2023c52f82b3100a067c84c8b4d11c615dc9e040a793b605340a2814b02e605b40ba813b001622e400e874306de17cc0a1844503fa40041c397bf169a2d5c47180a709065bb401480ad0d6206149e0414393b607ec0a68145029605cc0b6817509fe17cc3a1800b12be22e400e861d095610ecaa684d9015a189c7a584db01a62604b4f854b0dda113c0a1454b80161d0c93e8aa5070e200a26cc8b9001610ec0a6814502e605d427f85f30e86257c00e848109b6136449e8f4b03f2344440644db80121d0c32390c90eea271a26cce2108de028c28c43f189021974597948313cd07ee4ed88b902ea17cc3a1800b12be40140a681450296007436c861d07e2) (ReplayFast.packedGroup 6 0x22e425d4967873629f24b0c39b1591256e45c89ec929b0e6c55d447b873611ea4a2c39b13590b7645c82dc91e30e6c47840f1873603c249fc39b154d24f61cd8aae8b9f0e6c2e745139172144a2eec8b90bb923a61cd88e892570e6cb4b464991721922213c39b084d16c61cd85b0924f0e6c52d492587365e9248cc39b148923e61cd8a3e91cf22e459648e1917248c246dc8b9221d1e9e1cd87a691ab22e472448cf87362892464c8b916ad23061cd8a0891330e6c4fc48818736278a434c39b13bd219e45c8b1890cb22e44d74863917226aa014c39b0051217645c8b0a90a322e4580484f91722c0a417c8b915d520ae45c8b06905322e45a0482791722caa40dc8b91685204645c8b44901b22e459e47ff91722c122f2c39b0bc91ff645c8b208ff722e457647f791722c5a3f8c8b916511f4e45c8b1a8f8722e459147af91722cea3d2c8b916111df645c8b588ec322e458e475f91722d1a3a1c8b9161d1cce45c8b1e8e5322e4593472791722c5237bc8b9166d1ba645c8b6e8d5b22e457946a791722bc2342c8b915dd199645c8afc8cbb22e457c465991722daa329c8b91665191e45c8b6c8c8b22e4592462b91722bfa312c8b916d1182e45c8b5c8ae722e45a9454791722d8a1f3c8b9161907562b981d480d701ac6158547184907161f381c48ba3267453145b7927e2fda2bec96110c50c7e18f8ede8a3716fc28d411586ee017200ec58709a2045400e86a7254218b441d8bb6883f06ac20f4549a54e4dda29ac5e7005a2042286c6932975029639388628137026c05282ba82fb08640a58115003a28640be44f7808243aa277cc09230e301a24acb0725aa2c3a22cd2c308d10c46139831088ab547c96684238162198c914440ba5d2485a1bcc4230fa63b6c198831b1e590d26ab083e2866b1b2c3748d0c865322e400e801f003215f2177c4ef05760a94a93429b8c864a6a129c47725f5041e8ad8106846b006403b8a7b152e134a0ebc55d01a2164a0e2c18b03d506b62a4865a832308240df90a706d9060e55183c921c1027e53094d280d714e4b7785470ac22e12033cb7f0322302202dcf031d7500ee7b196631e29002603580070f5d0016002800900761c4400a403b800a00ec800809f011a391c30680671256196c7aa818300b6001401d90d3013e1834033865b21b64004046892b1eaa0174394906f23b23802033d0d9013e002401d80050c1a22e400e90010c6e019c6d59413256e1a240e282a30d520abc478862b21b61df484c40678e3a001401d80091172007403385d1035a05340eb859f0389075e56f808f09922a9a0e2c0050e3a3d5404f803b00460714837800b23b2380a0e2d0010076027c0468e4721b217bc018824110ba226442f88211f5253cc1748f990ec20de20d6c50d21a6436477681ad1eaa17bcb25885f11de14d20d6c09f000a06b400590eb0022010423e850709ca195423741ada00200ec046817e80cf001431b803b21b240040468e470012003c023843500ca18240d68eed14de206c42c95191eaa43ac03341ad808e00ec86c9001011a391c0e290db035a08d47aa41c5a00200ec04f808d1c8e0194004800f0032297c3de808f205a001431b8609008e436445c801d0db217b422c90eb1eaa259c07f8e890566034484c8da1148e2df20dcc14d0479027e01d8005087e391c04f906f0016060c14081b91ea9027e01d8005001210fc723900106de071413b8f550cb2027c95b8fa901fe3a24159865c813f00ec0028009087e391c800836f038a09dc7aa86592a2e215c43692690c763ea407f8d2f1d12001c04f81d7099205346e541d780760014004843f1c8e09dc7aa86592a2e215c43682c30c1a22e400e8a2d0bca0b44323829b1f85071601d8005001210fc30688b9003a0a1ca098adf011e574412185e50c121324033c009011e2b7c01d80050c1a3b1442187bd05620abc4de840b0fee225484c4009a00222e401d806706de07140eb80091eaa125400241d7811a20a20e2c0091eaa019c196832b064a0c4c86d8eed21323cec81c406780123d5483780050016060c03382851c8e06e613d805a80cf41bc0048f5520020014005818300760234723945300b734c47cc4009800a00ec21f8e4700b641bc140800880b700ec002843f0bea183445c900106de016c23481b90c89016e800803b000a10fc72390d904ee3e64025832921320ad41578e8923b616dc7e140058d56400477e80051d12019c86b805b21ae179c86c405b80460b0c800805b1eaa071483781d7055e43647e1886504a603fc7cc82751c8d075e22a906e80b70b0cada885b11060bbc07f8684800b019c16190d72002436477e805b0046075c1588f55066a09e47cc860122fe245c490914310c20014484433583ae0acc84c82b11eaa019c14f90d720023bf486c85e70586391c01895171a5a2164405862507ea16fc7828f0083af435c80080671dfa008c02d90d90bce0b0c7e181c51eaa21d438541c584fe09cc72396211f31016e83786f700b5019e0338f55066a42640e2832520dd0716033833521323d54bb78067066a594c84c81c51eaa00ec45c801d063240e4461812b03ae0a2a19ac0671eaa0cd4241847d0576539c68f9039063e380c2808eec866b43640e283351dce0acc7e190d7200212247cc433580ce016e7aa81c50076))) (q (ReplayFast.packedGroup 6 0xa8c41280df089201fc4b6896102e2138c1f1899d298a0de2271c307091b099c2d840df887a49a4488806502fe1c3406f440b809e102c046844a8817013c22143a58956516c16e431582560eda183c04f0e990b56183830900325542027c04f15be0b5407788cf15710b56027868705bd06b665682d50d35013e0278193a53a0186961817e809f539403086a90576034429185f30c1e1ce4027848d07c61cfc34381ac80c3018415d8193029a030c18a801915263f6a18ac60f08165e740dc85728327018415d83150186064a18ac60f00c21fbc28488990bfa1a0c18a41938c1e1234030819300ae0aec1f183a509c607c454987a289c7015c29980cf14210186151893f091a0acc16882d305460a8430785cd11e2377403096e500ad01860a681bf038601844b7448d8a4636842468a2b2ca60ae43549025117e3fe45718709029a138c11e448d9e264a7415e829f0d52123424545738e1e16122a3d1330e8514a641782e916ed148e2688b488983008c85086952145029601190a10d2a52ac20a80a502ea36c4563448da33e18a4283440b85b21e8c13487cb0b2d10262688023081237247898f5a88133724876843b0bde452c85f440193da00121f7c0690046100496a88af115a157441b88d11262102433983ef04560bac30e80d1090212342244409a2ce2de21f7d2d50aba4efc9708d6685ef008c17b882f16fe2de45bb868125d90bde17b8c0f0e4e306420592f285ef0bdc4158c031812036c2b28a8285ef4bcc32888af1826384c3a142c7aca6030cacd82ba84674f1c3bf420f8c82236c31d820f0466190446d863b0c8602240bf8ecf029a28b416c87a30db6096c3e587c51a560b1c36b812d018600a2163c14d0a4508ce32088db27c218cc31d8643011205fc76791fd0296447c51682d913461b6c15c86ed07c5083e005828104f60aec16c81f103fe033c7f095348417002c13d951d05b5079e1f580d91099077e31a81df08d201e421f81712a9a507c4e5840914760aa44ba41df82fe10fc0ef41558d56055400d81e70d5610fc55c947a83cf1c4435541a18e22112a0aac01b0e2205fa00dc14d0cfa006c0a284c081bf0534517801f0b2d02e606f93350171037e05c86f715161ba431280df0a62182c393813f84460e1c04491cc81bf1c9c1c3907281731bdc545857307725a9431288f7114e22bc42488ab1126085c37487e70342242c37f83e910ca218c05c85310c16057c0f381ed03e2086431583e305ee08cc3be820f041605c40bb8edb027e13446e68547031a4b6405680df08fa204cac481550d863ed2119c42d25f208cc25595150a8d082e31587370dd21f9c0d0890b041e1344105420f8c4a25eca8a8dcd0a8d082e99283f702fe449c22582c714a5079e37496a50c4a02e4298860b0e6e1bdc5458573077223dc457884903ce25dc8e6820b0276052c03c82210c5629d41f141e78dd25a9431280b90a62182c39b815f0dee2a2c2b983b911ee22bc424838f01122bd4a458eff0c560f8c09d814d028a56b42a383ef046502e62b996a50c4a085c37487e70342252448586f7151616b405c90730956187483e838e83431bdc54586e9077222c40d085732e7a23dc1078625043e18aa0d0c8a3112e1bdc54586e907724cd431287e507b60f3c54b862b1022574ca078d39235a08440f381510c161eb42a3816109ca14a42108435085a1df44bd95cb0aba068446785048ea305343a84a75ab5a29d42a34a97879e0bd44084a8b86e61ba232ecd8b200115a6109865c8927124c2b44a8986323b22540c35d0e62235469388e694fb0f6c6c046b397422f343598ba692bf3e0403845b787c60e3c00e924f03ea35a411c895e87370e6c2db44158736105245cc39b1e7d125645c8494809f0e6c0274591917216423b6c39b0ed929de1cd8da489530e6c254455991721562537c39b1d850d7645c835c8ed322e43b4454b9172152a3adc8b90eb51a1e1cd868681eb22e407a4179873605e2013c39b004d23361cd88cc8e7f0e6c39f41638736058a243c39b090d29b61cd8ee485d722e417543d191720f42346c39b0d19299e1cd8e1e81ef0e6c07b45838736160a11bc8b9046d10361cd840c813b22e404e4a6187363d2a135c39b04d5295645c8a5494b722e45984a579172389a529c39b15c9291e1cd8a80948b0e6c53b4a43873636a2138c8b904e128fe1cd8a8a913f22e444f48178736205a4e2c39b138928ee1cd8d42861f22e41874a1b8736286a51bc8b9178928c645c8dd2945722e45dd4a2591723652362c39b0d89118e1cd846287630e6c1d84541873615020acc39b02b128661cd8ab4941322e4569444f8736113a3e6c39b0f99195e45c8656875722e41d54a0791722d424f5c39b13d50eb61cd83ac93f322e48ab49ed91723aca116c8b904590ff645c83fc93c722e45d249df91722d32412c39b10490c561cd831493bb0e6c5e84605873618124e8c8b920a91cc645c873093970e6c52949c99172415a4a5c8b9129503b61cd80ec938f0e6c5fb49af873627423e7c39b0f9d126e1cd849a816f22e405b472391721c8a4d6c8b91e9d07be1cd81ee935722e476549a991723cc2402c39b1009268e1cd89c8933f0e6c7a44987917238c23c5c39b0f1525ee45c8ce68c470e6c31148e39172238a4bac39b151125ce1cd8bc08977) (q (ReplayFast.packedGroup 6 0xb7400240b380364adc16e8023009e017409c82bd01663c4c2e681550a52281c54a85472cca1a548504155a7720b8468d8e648273013cb7b801b01d2055416c82db01de59e40dc813927725d1209cc01b256e0b74011804f027201720aac04f2dee006c95b82dd0046017418886db02aa0b549dc8529140e151c5f896650dc21a5484841558622006c132815505ae395a0aac311003603a43d187bd024a4a4c1f1412594220c0412387e081d3013c02e801b0022007c0758adf05424adc95c82dd004603a409286db0492173418693b9027314a450385472cca1b8434a90f2824b347400d40e9803e013cb7b82c680ab030c07e401b80aa4a8400d408f813a008a00dc01b1c2247ec02784bb00aa03a4a0897d51392008c4a582e7105e0f348508ff70d2a599202ac04f024a12ec70897d513921b8400d926f0f7647ec766805506fa023c30e836f01d20fac011894b0cae19d417386ff045e20bc3ab96b107ce4d642ee412580aa006c0278124811f015400d804f024a015400d804f1c2230e410e808f09ee4eec0e782bc811f006c4f7405581d2023c173802325420076074808f05ce008c22c801b01d2023c17380230272594c15c801d009e18b431a854102aa22fc7fc81b90752015423441559bb223341d9413980360ae4b29972901d2023c171801b05ce008c6c9811b180610046e084af1449023e00d94851c2204e4027808f011a16e41d08441107627e498b89ab20e5023e0aa80ad0272384400e81d1009e066c04789870b7205fc51282eb02765c3c0dd84ab239e077c48085dd0fa9066e00d80ca82ab04e4708801b08b20b0209cc13900365214415413987ea4a8470840e98036013c02e885102722f740748161004612cca4294112faa0dbc5b889c926f20f34b328565120e1a5403340e982722f744288e1101d2100209cc01b23f616e470840e9895e046c5eb40678dc2251c4ab88fb2435006e00d80e91c22008c1ed806681d3006c027805d0772058404781dd07aa087c0e8819b144a1b843ac80e91056045410b81491a2655cc09c855d0da60f9a074c1610036023c0ee81d107aa066c3ac804f00ba1b8410f8a250772085407481150292344c1719573027215743698bda81d30584027805d03ba07441ea821f144a08547c68be702fa358c1b780d102720d143c98a0e811f2dc45bb82e3105d006e047816101d2023c0d08a25009e017400d8531027227b40ef86aa8237131c0aa401b809e41cc08a811b03fe300c263801a83ff20ac2578400823720ac55c817f011a51ec08d8400834316e404740e981d207fc0e8808f0b72013c02e87db0dc20fdc1b78a2512b6159450781392d361c64a0f9359011a082419d84ab034108264158c07180612bca0d41ff803a023a0e8cc0f17c60b8c393419b97ea2f4c17187fe827314f442e40e982c2023e0278e1107ba0f3c51889c906fa013c02e86e1045a008c7088411215e252c73d85dd0d7d013e291804f29ca3842033cb7105ce20ba027c1c129ca013c291808f00ce002c0748ddd1d0e17dc22481390166405c1f189130336262434183af11d207dc19a419b8d8e1dbc2f24139853e002c03f40e98e76002c4c88a1b0dde0ebc16082bd2b3a26243c682a1054611243b2938e80cf03a40338d9f0afe04e43f78a01143e0a8c1578a468273019c2bf8d9f01d2023ca72804f1bba0f8c157932d05b607e41888d0c80cf148c02794e501d204e403386550d061f1c1f14067a9ca019c28585070272066c047844101d2074415d83e30bea18bc49f9695240a2a120e8d4e5027236cc074419b809e1d1404780670a4611f432a854d03361a2495b858115360a7c3b9419b88de26fc00890eb057504e603396d481d3023c03382bd053e141c8cf8204811f53940278523011e0ee451b8f131b0e0ac46688d9f0afe25c416d8d4f12a1023ea72804f011e361c0748a1b05660f8c067804f14361cec3a0800b00ce148c37986eb13363fb47ef87e11312469c0cd81f103fe340409c84fb0b6a01ac235802281d3013c0478d8729ca148c0338edf14560e14a628a40811f53942918067009e142c047850701d23c4c15880411fbe3fb495b84e903a249a414740e99456383a047c2b3056a033c2838a8f00eb1b8c09b902c80cf013c0ba814d027653941b78523011e1374096838502e605b44c0820909fe13f491e80e90e8a1cf49dd8a37013617641148911072a01d422280ad12ba12ac503863708f60ebc27580230a525c3c0334229813600a44c089fb205a0a7c05a851481d311244cd80e8811f013c0ba808f08920c1c1bc86190452185a1bcc52329ca013c0ba808f060e4a3451b873b13360b6c14f868b09810c1e22494e50a4615fc205837910de1fbc18382da881715fc6cf844929ca148ca0992b712220a7c500807e811f013c0b9804f0e7a002c3a2838502da54a42468911081637ac04787c50d6224fc2cd860d0476210a246c04f02ea11140b693bb0e7a002c0a694e50ea2049c104809b0a06298423b8395872a3772205c9110c1a023c762862325dd0de63a38d9f0afe1c342ca4307853e01fa06fcc0505d2217205bc529004501fe05b83e30981013e02792b728260c1c06f807f1b55037e151848c80ff12f4027c04f1f4a01fc0778e5680ff148c2058201009e48347d294e5060e0b7c99687a30542) (ReplayFast.packedGroup 6 0xeac0a088e7078237ba059d7330bee1bb42c38adb013e4e94a548ae105b65f54319861b14de12f400a88d50db20774267801511c212ac46d81fb1c4610f41b79102813f226432f85e4812f0ac402082b5016603a406180d1012e027c00a824505c209542a5889500520974092409f802a025c06880e901660ad49e38722812f0ad405982b101d208141558097000a09dc239843b1f763e4484b96572129025e0498edf21420b9413a8e41005e428c34a85e7000a3eec2399185212e248c494809710da22d44108f472bb65384a7a83910586121404f909485cb428417290a2855703a405982b100820ad487582730556428400182e59f7612247c842ab802a02cc139804101a203a412282b5278e152a102c0b309563e140598093053103a6059809301d211dc10241258f9a0492102cf850531077e875828302fd03a615a8ff101a2030c05982450562010415a809301d211ccb74801520020afc46b889519ae55a40ef900681d3142c28286c92ea20afc44a956901d21ae427c801905c903a624380e8824b4cbc9c285e4816702cc00d8d870562010415a820519a2172409280930a0d049609b919f234a40b44b282ab024908166c382b501260812059c0151b0e024c15a8f13004602cc4c69000893b2b042e389b920850f7e112893c85c30b841398e64816f005405b40b3a01612ac3498ff71b7a02ca113c015004601ac6e44161811252aa00ac4d1002a1aaa08dc6190b3a349200ac71102c213449b3883b002a006c1ef93171fca16e431e822702364d9cb3889ab095e2b52246c0690019035e06b810c827304e47fc447b886e186a215c2af1579094e2398252884f083c7f243658cee07ea0b4c619087a514c032843b05221bec8b9816913d2109c2fb836508ca090c01444278c3210f4a29843b05221bec8b9816913d2090cb8c8d2508ca0d92103c0a301e9003671d8037040e110404480051fca006c046800d0749081e71d8207006d0a260618f0a840f557402cc441000900de71d848d1fca41dc7a090790d2a081c00286ab00460a2402c842720da11f423d803708f2030c76d81b90a02156a213d0771e8241e434a82070d56008c1448059000a331c2f58e77018611d483a842b1db606e4213901d0632416c83984430566168c7da870b10ea24a416188d9096a0722215c695006e592c655885b0b7e203a103d07720f21a547a08cc720ee10f483590730bfe543c10389171242247448d8edb100e2184496917d12120004215850f20e213f427f907520f61decaa784e6891b38ec2468fe5011a16f2246ce3b011241cc2209077007a3714a54907b0e4a017223fc3371db511ee2f38a0d048111be288957b229a3562235c0490096441a234c6f10e9911663ed87570ac61e1c4aa894f12861b94347872e8183162c060847e85fb012c048415382a6580a05dc67501b21fa410a951f2b96159417c40918c9e024401680712c06206440e886d121a02ec17e8f4688171bc489143a9a4920ea2204c5cf0c0d10062a1804e87ef12f452c43a9900a585a1d3c6ad176612bc2598bad02362ed217dc7b3043506be17d918c80a30dbc97988a723a622bc41b88ab11164b3406c949f11fa254c0d78051067d0e8641a85aa873b057438943958fca283a1bcc7cf09e90ca60098328869312f49a14335874e18fa187cb6119310c1e2f9850886034fbc41f42e3829628a211cc5f3047108a62e58228858f005c3ae42558032134a124c04f0f69091e649801a847b04ac3e0422f878a137a116c14b1b0108a62ed8a44844f134400241ad857606b41774209980246b461540c1818248ea100c37320e507fe24e89dc821712cc49c810a83f7144c4698569113d077e7d9830e83a31cc437088d4839f41cc2d481fa83433c7c196900c833701ac803417daca606e20aac17d040103a638687a681673bec32e8ebe811f0064459407f834a153c41c40358036013c059829f011e0acc01a802321f201fc93e8227214211dc239869502aa42d203fc0350166023c15882b300360a7c074804f0272066cacf942306fa07d403f419b803602cc14f90f9006a008c04782b10566013c7a686950336428201ac035254104e645f8ae3029a1d7411e40358166023c159801b006a0052047c01b01660a8c0748139011e046c69a408f8272023c00241398166006c14f82a3009e04e40cd867f0d4a177c529419ba33e49f40fa959f0a0d04e600d80b3053e0a4c25590f905e6013c02e92a10046073c09c808d033630c40d08531012a308a0cdc023003602cc14f84ab21f203a4027805d03a2295c5fd8b750aca4de4b3289070d2a019c0cd836f0fe50746027805d01660a4c00d829f0dc23b3401190f901d20bcc3ac839d1136253c3c287870d2a157403590a11fe60f8c0cd8d6c839f006c14f82930e8620bc39381070ffd04e605992a100360a7c03f802321f203a409c819b039e0d1c3c1822319f1073e00d80b3053e1014203837d035906865c28d991861066e00d814d047a04aca11888104ca0df43894139a142390434a80ff1d0902ce00d80b3237e04e415d831109a200543554139803602cc95c80ef03e246fc33f80e903361aac71e8ec104aa0ae4067813883371344059413994220d22059c02301660aec09c847708e605542048dc90882392a0aac06b1ba215b209cc01b256e))))) (q (q (q (ReplayFast.packedGroup 6 0x30241e592f30a9622bc242867317620314468845505ed153e04e80228a9b008c5bf84b3105d152e027854b0a822de22a5c6511826150625e8004802b005435944c1802a1302052c015014908ce00a823283a300540e842f7802a0bda29ec01515010fbe00a83ee874b00541d24533802a16421f8c01507e114a600a855886bb00541ae4523802a1da228ac0150a95144e00a875a8047005401143d1802a0f4211bc015046d021600a80848a1f005452a4509802a222227cc01514ad09c600a827089ef00542aa44f5802a15da275c015146d13a600a8a2a89c7005436d43ab802a0eaa26fc015140d0dfe00a837e828300540a044d3802a5a7a268c01513bd07f600a81fc898f005430844bf802a1cc225dc01520c912d600a8a90893300543914497802a1692244c01524f9121e00a88e283eb00540fa447b802a2aa216ec01505b9092600a82488873005461c4437802a1a02206c01509310ebe00a88e6874f00543bf436d802a236a197c0152dd90c9e00a88d486370054464430f802a4942183c01510050bb600a882885cb005465d42e1802a317216ac01519850ad600a8c688563005463742ad802a32ba155c015192d0a0e00a8ccc84ef00546404263802a1962130c0150ca5097600a864684ab0054322423d802a3222102c015189d07a600a8cf483bf005463d41c9802a2e520d8c015187d04f600a8ca0826b005467b40fd802a340a054c0151945028e00a8cbc812700546414065802a341a02fc01518e9011e005806501263e6c01f814b02da05cc0ba81450c4e00a4023813d1a4a017c14580a300360b6416f82b30f7a49bc04b40a39c6634bc78f40658362019494684ff0296028c0b6817307020e1c1c6911f225e4324363850101fa02a4a419291097d02a60a58065014605b40b9928d070e0e0488f838d225e1b1c07e90c90016010c6dd8175112a0f8c15e8ff1214239041568003058602a207ec0cd0f920bb2054c6950bce58847c840a38146140409a40a381461bb43788065251a010c6dd817501520e040b38437100a1c6c25f8461132e56243ca82bc8153019427f85f7015203f440284bf08ca233a07ec5d3138d02a6032928d0dda17dc0518a2d0a0213fc0218439215a185435a82bd14a2279a051c05f119e028c25f40658a02120c05481b109fe14040328481092e072407e8df6815306c40058f9b0a02120c21e80a903be090442b914311ba07a40f7cf9b1c6634c47bf41e9802a0a2c280802309fe006c15d82c3053e279cac3853903d240fca9290dc83d31a5472695491f41077e00a828b00463c7c7af86951eb906c60ba813d8016112209ad28f097d0496349900a80df01bc8068fe5065e3ada037c507002a292c14085f509ee1b54037860d0bca10ec32a847c81d3005468c403780c20acc1ee8037019e161c074804f00360e3c092951d208a3f6a092c6f502260d7c6db40e980c201040748b611a9200dc03083dd01d21bc41c7800b0dea030c15984ff02ea233c7b9812512ce1c5c23990930e9104960058b610de246647c540e980c200dc2c383d707ba0f84020924f01d20a540a28175024a299c1c74125819e030c440838506da16dc692844881d3161c6e740df86ae0b5201bc06107ae0acc02080e9024a00dc06f8a630036161ca8e87a305b60b541328e5681bf00dc03082b30082015c072814d028a006cb468fda806f010403082b3024a03a49a383dd0eea1bd437687950f1e2d8401b880501be006c1d789fd0f461d8ca7181f10819037e09a804100ba037c8bd8fe51e220ddc4b4900481bf2fc491c80df1c7504d6020925517e2037c00640378ba616644a689fd17e2006c06f8036824b005407481250f2a1e3c2f0865a824b0f5c0928d0f00ad049600a80e903ea567c072801b060e43da074c04f0de21fbc0f4888f047a039206fd00b1f563c6c32789848167010415c4061819e018204fc50102fd01869a380412faa01842c393a52ca607745708a6f082a05146df8505237604d43518015004601741b18ff10a8e037c2988c9a812f005451b84c080c3025c9a380410b0e4e9456d97330dea594c537809f002a0ae40ee8ae103fa112425e926900c2006c14f88eb06c6130204fc00b02fd025e00a93470082161c9d28adb2e661bd4b298ae109fe25cc0fe84bd012e002c928843b119e3b3c4fd4097889221bc030801b028a297a030c1dd15c240147f890b72faa0f1c4b54041812e0ad402080610b0e52a43d040618082024c059809f21d6018204fc2b50082025c0618029048a0ac404982990b0e4e9456d97330dda09cc13f847b2326027a059c2b50562025c05980931d6e3fc4074858715b6010400c8419024a35743fa837b0d360c6c7eb4125812e0ad402082b1003210643ba80b32016024c75b8ff10b0e07748038fad0362049480084731ffe0c9c18d8fe51fae43ac09b90092006179c09e4125802a0e9c1dd89e281d34d1c04b40b3812e02ccb0f8097056a161c56d80c32e6602cc07493a5008252a437685f7012604940ef861b040a01ec0408a6f03de36fcbb14205ae6652a422581df850639e2092c587274a5ccca5486ed0bee179422e81df14de1d22074c041295209d47a840b3802a025c15a858715b60104b9994a90dda17dc0618ae103ba0ac4239809f0166098c130827304ba106418797b506ba) (q (ReplayFast.packedGroup 6 0xd14603429d97ea008c41584b307e61c745bb83e31cf6161c01b848120b2113460180db0ce6159c25c84910ac225a417c8c07053a2f52221c3b906fe0d8a1f9c3f303822dda1f9c0231056110c259855500ba110c011882b0966085412483f314ce303a221c05d2f7a302220fca712f1103ce0798689024e277220dc8052da9100e1958ede87df1b8436e85c487a709dc04982051a4e06c2103c49f040d0f46259941a87531204227844d091d08a622d842d0452575c9f284f109e6113c0408446872f0ddc3d4433d8e060ea218bc571274a2a1a085c7e90cea03641368d45021620dc39589350455001e10a87e923de54f4194933b12c623fc482890701ba0ef41ba91d31262001a186c4bd27e90b36173867510fa24d44a986a104961874664429d861a585a12bc6f50dda28b2048c6210121035633083290fd221544298823102a095ca26833d01aa115a12bd1ef120a44ec47f88cb042a02c4a8d951f29ea1442070c0b3062e0b0206ec67511fe241448591d3227624c4458895311fa26ec34f85350805001e3f48675137639bc3108721031e192c335892310da450c070829d000e037436682cc81c30b2c16480e104ad0dfe14f80b286cf0f3c9e343298c3e19c4ac042979206239499f84210946128406987c5052d0c8e9dc801a862f090c1a1419983320d9a186c1130dea118a13fc4650f1509d64cc957b1ab217fc02685e7114e226c048422187ea11e423e961f0aba02b466b93c483ff030c22f41cd84460e1c04491c3053222e419484450f7a05340ff886a833f0f74570416f8eb222f4348878482c3552402589ce816702cc15e411788ba2012055c67505ce1594abb40a588f2249c2414095a1ea1a542dd872b21d1021602791d70035007e0b0801e80b7260c0cf403d8e3a2b841bf401f80b6007c03c8220803f016c157803d012a01e4245801f051a00a200fc05b055e025400f8117093a01041578a790112006c027829f014a47ecbea82cf010a0fb459f40a5a5860d8c052409592fa36c402d8415054a0c3202dc03d07a6016c6d892c3012a56740ba827f06221c542e69747082a40b4685801b070a01740b79008812b0f4c02d8db1008207344be97470bc60f3c4be85070a164b0c3a68db101122ae420a8a050a5202ac92389951c2a4adc8dd8471012a02341e841cd80b64b0c6d88041007a022403c88cf102e348c83f8981003615f202dc1cd04ea016c96180890af9073602d81cd062e40320e6c05b039909d613a8089003509d601e832304ea09147f0432380f2051446789811fb609a43e5914884130f5c1e781d0839b022455c801b00f21e8c70287cb2671016e01e90eb02ea0fbc02d8a7f02df4014392900c80b70f4c1f7845502ea141c26e850b0aba09fc01e90eb06de0ee404684430956162402d84df016e10ac20f87db0dc21d4c3c3895712b2241c45288b126f244a4b6183971995016e01e90eb04fe023422184ab00360f4c1f784550e3a05d4285855d02ee05bc03c85072b3a17241dc93b9059e021420d8e050952008c49284ed072e33a41f6805b039a23fc191889b0dc2082222ac1752da9107e1f189c51a190fbe0ba827f07de092452543ef84fe12921e9c04105790dfe44a8da117510d2e0618870824b001477e90090d32049218ac9c11de50ade4cb82b685fb539405e40778f7e531a007c00f002e01dc47c40d788d6035a17bc8a7113622bc41b88fd26f6024499542b985fa0b320f3c4b30fd254544828931227623fc44d91d3121606342b082150cea03640f382cd23f209b429592452aee012430085e70121082e0ba92b7029a0ae415d898f04160f8c17b827b062a13f423b886f08890c5615d80c3029a263c15c820b07c60bdc13d83150e8a013c1a5861d256e011c1b7814502e60e1494589810a423f6c4f981fb034619bcae197bf0436262c793420b806e161c105434b8576030c4c782b9029a05d41f182f704f60c543a28315009e0f8c023814502e60e1494589810a4234944f981a3088a0dfc23b8f26862b0e3c13288ce85ef0b6c16c902d0f8a07e418a42698036055656f82a104d102f6011804f02aa0bdc1a597bd03f60fbc3f483d30de2102457087910f2e11a4549855d077202f430e863711e2125499d94a72aee300c3d6867517aa1d8c1eb844d08ce13bc5fa43d38046055417b834b2f7a0fbc3f481fb009e303c3938b8507ca11542ae806b142a0f4c54a8c2325ca22bc456883711a224c424286eb0a96306406d951f083e4efa2a5ca4302b1121602780230e9a142c8228a930c3a053411589dd1b35115617b8c0f02aa0d2cbde83ef00461c9c5098a170fd207ec02785ab25aa0ee45be8835119a1cfca248be287df013c01181fb18122dfc61886f108122b843cb84690e960ee430e863712323c949668bdd0ce61d8c22e8c1286970bdc255971305ba0d2c61886f108122b843cb84690e9618dc384891902b208a421f8ece8697008c259834b0e4d0bde2a781552f7a07ec01187dd0eea013c22a89b316fe26dc4178b770a96121480582f707722df43c088cd0e7e0e84a248b7085ef2ddc5bf81fb07de0bda22ac1552f7a07ec011804f0e3a1154328882b07e615562a08c0287e74de44828931227615943ee867301b65134a5395cb0a225e5405883f288ab0554bde81fb0eea013c38e80230e86) (ReplayFast.packedGroup 6 0x154405940118022005c152841882df03541938c5f018e09dc259819f011203045cb83c725aa15841358c77289e31aa0a4c4e502922a1c2938805249d057e1358c6482931184988413381c6031c0338c6101260e5c03380e318c212fc06380930966067c2988c710112057c91d837717325c0c4b1855d0ac231e4135834918d9038e033819f01aa038c03380d5033e0d9c62980c7070e52141dc93410f721eec11180932f1223fc44d820118860574167955b05e6467c8d68c79226215bc4678557026605e2071c531027e31c206ac0e3033d031e033819f0fe2038c39480670fe209543f187d306ee03543fd83c72d8622bc48380c70a62052439940c784aa584406381638956073c14d414984aa067c0a484ab053629642c781ff019e058a0a4c2550fc6545419e87fc81ab019c0ee87f080cf019c39480d50fa60954370814906ee55cc39987fd03321fec19d856f06920a6a06ac255033e50443fd836710ce211425581cd0535019e0cf821500ce035413b84b302de08747bc83db06f631040ea8c7728ee23fc44d89d513b231420b7c0d504ee019c0cf8c5f0792075c99d40d5862e05bc0338229065212cc10a819f06de1b8471180d50cf2315a06ac6e1096608543ef83e51a7e1ea44b181830222229c3bc871f01a90ca60cf82e10292022457a82b084531abc0cf416f80ce504411480670eea16840cf82e1065211541bb816f2c210ca614e82708453019c10a819f096608a418b82190296022474e89d7075d0c5ea088066845316840cf816f070e1aba0b7c679074d019e0338b9704520c5c19486e1120224ec47f81c90fbe067c1b3813f278e2e245c783b90dfa05ba18bc229062e0ca60e4819f1b5e04fc5c74317839212cc10a88ff120a232c89d9001097a2e3406d951f14e6359a114c7751716072486284b32e06400413584bd1719035634786e480cf019c11480d505c2194425582fd836e09c206ac22900ce5ecc62f84b3144e159419491ef11fe226c480893b062e31145118215079a1b84b32854905fa198c3aa80d50ace4bf462a43178aca1f7c3ac83c51746446473393cf0f0e1b7c6a6422980ce067c1148e7b062e08542b284b3079a15243aa96650cc639ec1e88a1d144203548008567097a311a1e8c367033d08a62b2821504ee1b840cf813f01120ac41ca8373235e06c2033c565042a1f7c0cf8067045209dc37093c7079e08144228103045d08a603383cd0aca1f7c2d0819f096647bc73d890311fe24044a1893b04520f4449b87870d221a543d587b107ba1ddc1198531079e31221eec317033d0f460cf86e1062f0d9c6284229827e067a033c3cd0aca08543ba85a1064e074411482e105fa12cc8f796650a92240c47f89070d221a543d587b112861ddc03383a727ba3242114c77503a20c9c2b285a1033e5ecc1bb96592ae60cec1d3805f095608a413842fd85c20f4462c4271896609c214dc4ad09661d82138c4af05690626259818884d74b9499d8bb1115e157405688d11dc212020fec6512f664df41e584ab095a22bc3608761039f4fd43fe41a78ac6069a0ddc7ed04aa084c2d686512a2a14c4049805f067a0ac20dbd37d079622bc36093f500bd067e0cf8bdd0a9e133c002419f90a2008c00d84b3036e04740dd8be303ba2dc44bc81b703762f8c0ee8b71023a2144011819f00ba15845ed8397067a14c45ec41bb803606dc08e8851004612cc0cf865116e20d140cc96d112c506de4288215004612cc4f089e5003650445b8819f00ba5f545f186e10aca2114b3283cd28362f4c331854917b61d5497e80d50ace2f5a0cfc1b7282206dc0cf8be310a2008c2598b71108a19a45e941b7803604744288023096606245f1865103822dc20c4cae10b861022080c64305f903260318de70535018e25584450c1a03242e6863b0bea17cc03182dd0956111430680c90b9a18ec2fa85f300c63b3c33b817f085a04041ee83cf235e567c1f681ce8203047408a810128261a2411c87d08203006c7f24063a3c220cc9358399159a018c502941304e20392064c4ab2a8e12ac0fe80c902fe07fc18b40c989561114306817f027619dc1dc80c90a1e134418d848706ca41cc71d973d115e2124080855d0b46120c1598426820306dc0dd8189020200b436841e583ca09aa231c2c329cd117e19690a488bb11ec27a84b519a9115ea418ff329ce154a22ac09307920b82223c00d1c5a10761898e3687e70ba40114363828a298217dc381224d021e6ec808682230bec0884345822a047218bc145119e1054b2742f9840604ec0d3429d897a33ea11cc239061d069e3ab912927a6482a08ec11d181215ec08e89db1811047608e8b77029604745bb829d077240d208ec29d034e0d8c14e83b905f202ca07cc0f91026047420e429d853a147c14e80b305f22fd41498023105612cc5bb8da703160c5c8f792db11fe02b444d82c12646007c6038e410aea03fc7fa431787e61c7441580230ac2301c01b944f2be2300c22684b9062e25a217cc29307e61c744f889f51056008c14f801b17aa107c51989690aba14746e68b7703ce301a14ec023105612cc10a85a107e627c44fa829d07aa0f5c5bb8c0f0dc259942b2941b0cc6152460387550a82300c2b380d5003600d426d429d97ea008c41584b3042a0fcc14e81dd181e1d642a4855f01a2))) (q (ReplayFast.packedGroup 6 0xa4ca738b8b0782062c9fb92db18b215744a095532e6606740f681f709fe02040bd4011804e01246308027033e5ccc36c805f002230ea02fc02700522b840b782e10fa612cc10a819f06820dcc711805f18ad004605982a70ece00441c0856b02ba2014261879d06d2556c2ea81b9048622fa02fc7670e6e492484382a7089e179440297188093067c15f802901c60122014c19f004e316c1b380d4804f5a940148027009331f40b78132804f017c0248377004e00a406387a905d212cc298834f004e00a40638999115e234448382e90266067c0448083067a024c5c685a71aea547a049c0270052031c17484b30fd60f1ca8a815e8107009c01480c705d22e3c63183c704d5012602f837707ea07ec01387eb07ca1f0c51c8a3506da2e4c4cc83c7115622bc45388a9111620dc49d804918fe1b844048c730126020c1868c671c1a2ec423780af016203e419f40938f86009c258830d18cd020e0f186e106ee2664454893b1156222c1e387eb030604446a286610cc6187c0d581a924360cfc3aa818680931dd402f8b930f860ddc013804903c206344638c73289e319a024c05f17260f1c0cf808907ea020c06083d71c821dd41bb80270f860db451a8a3903f61fac0248c67097a112c11097330c66045a024c999115e20dc455888b114e0f1c1f28bb1118e11bc05780b101f2012419c81232c05020e3ba8377004e1f0c4cc88a7113622bc468883700be2e4c1e383f506da28d451c81fb0106319c25880c51762359ca8f92172af609d432685ff0c4206bc33640839726062c1e3819f01120fd41b680270fd612f4a278c73284e46b461e82f30896088452c816502ba0e041b4863b0ed9017e014821f00be07740998c7e80bf052c10c821f0052067c3ba806701123a741718c94805300a40cf8643004e036c174821301262b8438e87eb2f7a31fc1e490a125e222bc45488ad02f2212441b88a511a224ec4988b9300be31cc1868c6709625e5490b951f08462ec2014c02701b60ba40498ae1020612cc07b89630aba00a40a4819727ae0a7404180d106020af47f989e68293009c25982e92e0609ac0a484bd213105260138b8d2f6631b2014c0f701262b84081819f0c861c3c1c1955b0e9e0bfc246819f223600a4121905b2e06053c4e640f781262b84081819f06de448c50a86eb01ee0c0c9eb81da81ef067c1b880db01262b840138c4307865ecc5c340db833e036c1e1809315c21fc4bde87c30ff60f2c013819f0c8642840fe86950d3224da06dc1cf033d024e533809302060f5407b87f101b61fea07bc3b914ce024c08183d5004e0ba4259826b200212f46368b8d01b70ee40498217033e190c01397b301b65d2c297836f0fee0a6489180890ad61c3c931955b01ee13fc1858e6881b7009cbd988af1152241c42488a512764de402f816281270ee453380270fd60fd4bde8c7f06da1f0cbae88af1152212445288d11276024c0bc8b9300be31cc186869d18cd017e2b1805e8127009c3f587c307ea0db4bae88a9127622bc45288490aba16242b78b9318e6017e4e1813b034d009e013809314ce009c049934703be1fb412a8213033e09dc1bb816907720f5c1f083ff0182072445588af114e062c4a1884911a2226c0448587029204ecad693c100be02b4a278a9f2be209c415a846101b60ea20a4c587033e02249a381df2daa442c36c81b12302509c158814900bd05a60138093033e05a40e981c882d309dc12a819f078e02247208169095604140c44169804e024c9a381df0fda0ddcb6188af120e0f1c12a82130b565454b08855d00be14c49d28a870561009e0cf819903621dd401381332922077a013c19903621c3c0cf83810eea1fe40ef810305fe556c0db81c90796498c9fc80890c8621042a184490db204ec78e84e100be05340b480268333067c1a08089033209dc1ba87750266077c10f81c92c9a22a449d88ab1286224c37f819f01120d0437083d3191e202430e805f0ee2068c21982b128e6503c12582f3076e39f49f741b7a2da087c08181de8333190c1c6844929a633220c4d54703be095467d81c90312024c1e392e5115e21244838a6714b209dc05681bb25b209c4a27805e8313077c12a8cfb03920bf432841038206030406a84bf18c206640c48b988333024c3f883bd2676158463c80930fe209ac1868c6c820704cc06a84370182067c0c488d30332095417081c9108a15942558271036e040c11781cf8db221020ccc0d50182073c0cc8e7b171506660cf97b3033215742af8b91071a160c89888c103da21042a184ff0aad073e06087fb108a067c255881e83330efc99d4189826605e61e1819e81ab539406a8189026704cc0bc4189833e03041c3948507724d8ca0880d518fe31f45c98c950eb20b3c179919f279e226c4a7921b0aba5d5c28140c1831231440608133189a066410f8b888333219c10280c118a60664622835d26fa08340c48c51026631342bd84cf2516501c6fe84790f7a07c4623844d2f7618c46254199831231440608133189a4d8c0cf40c1840a062462887e310ce067c9a38c4d0966038c6228377072e266429888af1892241c04480c11712545419e8c4a83135ef40c4819918a506260cf841306ba31141028867268e06246264199840a219c0cf8c4d29ca3114bd983c3171105e60338c84802f) (q (ReplayFast.packedGroup 6 0xb0c21e804a811f002c80486cb0bde090442c880b10b645f438e83852a82377c28697391c5e3ff42fd808f2001024e11f8d1f2e89024618a86951dea0cdc87a4083871a013a03ec069001a0c4c820903b1cea40fc39590fe80e301a45cf800c80df01a4006832b1d6d012611f804880db008c04e805880cf3bcc3958ef080cb01a40068325062640a202fc23f10e50146192840280973ff4aac8f7e809301241988a4080932a2476f402987f655d4299402780164eec0374021a772004200bc24304464d0400a912511f1001e0e0801b000e557472a40078052001c00d801500ba04740118011002e0084393882f013a1942010c53103f6008c08e87eb0966042c06e91ef0aba01ac784948316fa5d7401080671709005e00a81fb0052001c00d900b00ba04740118011004e30c44ff8a0316fe0f2c04e80168053006c8024027ad4a1d0a003c015000d005e06c87eb1e4a5d7439585e70c3e5144036835300960bda003c03707ee00dc0ee934703f61dd4011811d002219d402e801b05ba161c6c295f1089a0454a49821b115e187446885d1273a304c3d28b79000e0e5c1e3872500a1005699a801107d6088ca08801729ca0d9c09f8089021e46bc00a823714b60364013867500522f246798c9f1a0a32e4106805e8053088c08794e506ce02248d78a5b26821f6409f9411005232dc64e8bc719e21d640c5820d1ac900a6a7283670446043c04491af2016009c9a087b90fb24f1c1dc813f070e50443708cdb285200a4643837308b232c489888c080531b8469388c50c721574a0588c0804f142407e4015811246bc111810f027e0d9ca729411002a0844013802901b2012403280a3026a02a402fc18b05ea0dcc47a40498422012417281e9027a062c1cf8157038a2282024c56504221b8402482ad047a0dcc1ca40498dc2349c35f8531055500a6131826104ba349c1764027a82253941b38223021e005404491af26821f649e3813f070e19d401380b9005212ac2568049039a0c6a024c223021e539404491af278e02e42b293410fb204fc1b386e107fa23140e687ae80530844422881b101a209c1b98e3e804f08441f580d909660b34483883723de09b40d5818102a207aa00ac089235e4d043ec93c7027e0e1c00a80290966009c1668bcf177e241c6d74029817219943428d270d4d009e10a93410f721f64044838704460b9c25982cd120e47bca3b855d235e2304a058fe517860dcc5ce4017a8224cd4008801b00465f5401487e90092009c417854d170a26dc4d98b73042a539402e801716ea0f3c1d0884700d6373485b40178dfe085433a80d90fd20fac3ac88bd082e23b448788bb106221ec310861f114609b400b810c804f4cd4bea80490052004400d94e50422008c3f486752822088c1f5805d00be1c9c175884f0dfe009c47f91d3117a1b943ff8757079e0f9cab481a305260b2c9cc80d30f4a2fac25e845b10ba177414b405fa822017c011867501b212cc03e856526f22114073953d0a5623fc33080b1009601c48e988192cb60b2a03ec0230966036411882110fd219d41f58a1717e6079c37f824f049a30ac03388ff120a474c44d86e5227624c416586b704da0434048924480cf008c25991ef1b5e15747848c230692553460c84210175017e10880230cea017c06c84b312a621e443e91d31126241c41b892f2f124de4136810d04561cac38f8a1714262fcc05780b106aa035c0a9405f80461fa433a83eb0e4e0bac42786ff004e23fc8e988bd0dca0b243ff875705260f3cab483e680930df40148011004619d400d941104465394a4282cf238601741e782f30f7642bc98b824b009220bc5bd895325ae36ba024c0230cea084402487271802308c06c818b0c2636ba024c211004619d42b2802711fe474c44d8953279e1ffa014c011004619d4a0883eb16fe30c43ee802906fa5394a4282cf00ba0f3c1798bfb155642bc9e78c1d113a1bf443b402997da30c4a088c8b00520f3c334805d00be1d5c0248c2480bf1bfc0118c310fba1d0c33a83eb082e1b9443d894f23f2486c149956900d500a6a728ce8804f008c04e97b0802f0ae48fc4011ad4a009c0cf802900220ee400b82e10fd2017c62f813307ae03042c3808900ce04ec14c850b22164c6490284d700161e3c3ca86ed0dea30ec22481590dfe149462a83f10ce659b462c40678052005c013805f18be00441dc813307c22e2c1eb80c10fa60b843f4818b0b0e12cc10a820318b20cf41868c5718aa14c46d786732862240422691cf090202b40da405f804e005c0cf838d00be102c630405f8052009c00b87d305c212cc008877502060f545c5937911fe232c0cf86430112112478e8421097a547c62a401780220f3c06a40118052067c0088067057e00a40088017004e1f4c17084b3042a02b43ba810300ce067c8b68b8b0aca0f349bc966725b6241409d81e32276042403486bc809315bc71540178052004403387750206067c1c68a3f002e012438793f92ab63dec35e91fd029a28f41da4049805200440338da1004e067c1c68775020601f45c580490e6a2102024c011079a00a401382e10fa612cc9bc8901127623fc47985650fbe38ac17c8c58802f54e41d981ed11810046013801101aa318400b80270022035402080ad0052318417087d30182067c05981dd2ca6) (ReplayFast.packedGroup 6 0x411f901306fe531202fc0b3053e508cacf838503e900ce02f806500aa00d4019814b00c203a45708da1009e2a547f840618066017c0328055047e006401a816d0296008c16080b302fa0a7c0778545013a018487c909880bf00d402a801900be01b6059829f0702508a032c03500aa01b411f91df003202cc14f80df00c901d634a802280db006401a8001047e0a2c12d817d00bd015600c8035000208fcb2980b3053e04e4ac3817e80a337940008e411a623df200cc0550036014401a80190016409c7f8401980aa006c028900b0bde00d400c812b008e35dc032c06d00c9006602a801b00a200d4000823f0fae07bcadf801919dd01b6199800100ed01560288035000208fc02a804723be01b413d8075066601de7278d311f4501d611f804723be019600080651c8101b60288001047e0a2c461844880ab014401a80550016017a02ac23f0002124c028803505163e6c461824110b2202c02a83311d6e3ba477a97311de501568508ff121465cc484a405180a200d411f89ee80a300d4000823f00aa006c71a80510256561c88f8d1f073202cc280806109fe115c0cd4055847e00d40008291050e183c02a86cb149a0d6caad817d0095015601a805480cb34c47c840559e664444852405180a23b6c198905a806b01b4032803500aa5bc4095814d00e32604290406d806a01548d2911f00da00d402a94230746019495b91270b9a176c095800100e20534816868d0f6e0c3c224407180ca08fc000828704b600d402a9423079e0f5c14481b880db072c281406580da00d402a96f1234a447c11f82ef0a4203c4281809901ea0192036c03500aa449c88f806d003615f4037c10103e901b601a8055234a447c000823f050e534c28182ef00cb00041474055806a01541ac806500da019402a8035000201a61ab835902562004023814d1b1a40b44c08173235e1ef426689a50321019601a814b000200d48d7805502e60d640958801008e01a411f814d00de0f5c01b8b5b00c901be01a8001235e01541c2817300d2006c1ab8359025620040c880ed00de10e4a0384d309760cd2037c001047e07ba02ac0350256000411f814d00de05740c082c71b1a24cc02a81b880df01a400d8001235e047403781151fc901be000806902ba0764a298101089101b60a381be80d300d403481cb00da011c7db82fa80db00d403481c3047e00041ad82872ab60d840dc80cd131d01a6000823f07020a1c12c8069047e00041ad955b235e00d4467823f00020a4431d879f05120f5c032824703423f92034c23f000237b2032d19f07c626d42814035800208fc0198b610d96012c005806500d21e7c6a78a0502f648ec112803503dd01a6019804b00161b2c00083852e722ba47178019241e2622032c033047e012c00586cb00020a2c68086e319de0d5c68d8019025e0e8c032879f1d4a4c6426a920f0f45019611f800b00020a2c67780190dc61b2c1288988809700040bf4033847e00cc69d809300023c8402580c301a200dc1ef8034809708fc69d898d009608fc8ef8f45000a41247d183371d55012e0008e25066e393a019c23f16ce11fc8a9400180660004034804b008e0192034c033009200060198069047e012c000812b008e561c280800d064a3fc4851806d2142040422085f30366029403d84e880db1a540448022800300cc028804b00d20034005800121420cc4779400180de012c019805100d200340388ef5047e1a540118579026e09e4036800b1f363bc47558eef2bd2245c490891b100e450c430917d0a7e09047748001087a1b34002834123123bac23a8fce80e308fc0058f9b00660cc4b2588591016428c34a80232bd209e47c8406f80663adc1988ff08097012c0ba803300d20034799845e80db00cc11f82c0809700cc02f4039866e34f2019c03302ea00e4034800d06263f5c820903b00960acc7d8864f00da40fc22080050d2e46dc011827d1f0d01b6395869500ed012e01c8069001a0c4c01983d91fae01f422089a6806700e4025806d19ca002c01989d3211201bc34a892112360acc430917d12121c2ca4e4033847e012c01c8ce500163e6c036803304822164405806f847e3e6c4e990890d2a008caf482791a9501b601c8067847e3522025c071007300e40ba8039025601b40258069047e00346d6806680db05ac0b886270829019e11f91df065a3a3cadc8859101602548798441000a02242a74039809601bc01c806700da002c044801b011a0acc03a8cfd0a0901b6040806d0121020601180c31b620202033c069001a2d9c5b086cb00ce0404944406780d200341958ef50bde01bc02580671de61a542dd82b312360d44756406f809608fc019806f0126002c7cd824110ae216443688072286202c047879f0112008c6a780a316aa049428b8695087a3e7c86091510a7e3f2438090dc814743c48738fa12bd2049421e90c30a7e132c41e90de811f0e1468f94c480db0a14036406f809601a4006832b16ce3bd472e8b610d9617bcadc8859101601bc9448ef300ce52fa037c71d020252fc779404b80d2012c037900d065a05d4006406f809604ac80584ff16c2561c280959b0722520c8038fad00de39b40e3808913b601aa037c5ef2b7247aca60404b847e402c2f7858d048234ec037800b10ae450c047879f0112008c0038d4f024a)))) (q (q (ReplayFast.packedGroup 6 0x4d406687950f1e045c40240cd803617e44a28db102662b2a022c2c107720aec25596a5071e0574022814d008e05cc2fc80cd011e006c0b28099249213242f2404585820ee415d838f008a023c00d816501261c645374165823a0fcc2ee89a880ab483c75e800701a100e6161803880230154008416386fe004202fc05f002101b6036801080e301c4008406980d200420afc443002100561618014800f0b0c00340f381e600420acc1e50021055e12b801082ab05540084153841600420a8c2c30411016e02d80108237046c008401b8586006a00ec2c30039053e161823282930b0c0e84147858614f20a1c3a5002100ee11a80108003000401d41418952004209fc2c306b904f616185228227044c00841398f12004209bc0011ad5014e0298010826b3774008413393ee0042098c2c314d104be53d801082531824008412595be0042091c2c3075504661618140822f11b4008411585861812088d0810021043e1618304821b0b0c263410b858612fa084ccbf0021041e6c68010820b406400841039fc2004207fc2c3093103f60008d6e81f30b0c30140f79302004207ac2f1002103c652f801081df268400840eda8260042075c2c3075d03a6161824681cf0b0c1d340e385860db206fc2c3064d03760008f6c81b728b400840d7a88a004206ad1130021034e2ce801081a30b7c00840c785b20042062c2db0021030616b8010817703ac00840b98d060042058c0011e8102be12d80108153099c00840a585a2004204cc2a30021024e150801081230b4c008408f80023c7a046c0011eb102060008f4280ff000419c407b80020cfa03bc0011e71019e14f801080cb449400840618f460042028c265002101360008f22809700047b04049919e0aa44024039896e00e48934035828a05342908071006900fe3ca87990de214144028525028500e62ed840c806b1124103848080635b841f14019870a3a8a004c5070b5e04c46be4001801200d401880390002053401f80c314da04741f98019047e111cb8a8098807f002401a803f000200c401c8ecf02960534011804f003608fc15d8293053e0a8453688f9110202dc27c82250a8e041c26f8a59119e08e42a2403f801200c401a8039029a013c000823f1f3600fc0618a6d023a0fcc0048001022a3ea471d403f800200d401c844b0956002401891fd0296053409d8023009e01743f1801b047e0b0415d83b9053e0a8453688f9023a02dc27c822507e6062c2a3897f04060bac1f38f0d09fe012201cc031009500d60188092806701fcbe081a4806300c40048023003208fc03b8019047e19ec5248065001600fc34a80328063002401a80370566033c06880c3003208fc026804723be0244018824110be208401c80511f5253d4082808080a3011c0334039847e00641c9803900f50136000804d080a24f2026c0090032000411f83e3240a4c641db87c50f46006c6a44035806a011c0338039009a01ea01cc00900461a540474035847e0aec14980012a7600240118019006a376ca728405059e0f3c02e89d10072002c7cd93352916090467483ed10b6145c6a4908900a2274c20f8883011900e600c8001047e0a5401c81bd01fe396a01ac23f0576002401180190002047401a800b00c2006c027844920a20fcc1508a7d094e177448a851880fb0f5c4da8838809b0064000823f0016477c7e8807d011e34bc6e1804d0103020400240a3a1421a547f8409585863f62046c0ff1d2500961618d9c80130094004808d06324482046c01920520c9480e4009847e000401282910092023400482b3001200640008099012a107471d4099803241e41899040812b024c01885ef0482215c45a809506263ed432783f9000a11dc239907520da532c29d84ff20e1025601885ef0482217c410801929ea34a481b843b0009002604a8313000254ec00c80931c6e410473a96550012217a04ac001047e2ee2004c82d1042002473a409380323f5c1898fe4811b00940254049803210c2012c019047e0094024803300163e9a019c019047e221c8508047006501260248047012202340474091803200047e8408d811a01241598047004a006411f839300f6024423b84751dae0012048c019047e382c1c991df0062090442f88d91bf2024437395b10876001434b8ae6812300c4120885b22fa215c43682b3020a001423988df0cce334c173877b219e04647e6408f8032381a046c049008e00640008fd10092011c033823f23be0004a9d824110be20b4410807d001303fc0044081887656c203ec0191c1101ee00c903f064243ca024c019047e01240128019211101260058a8e804b0e1c00c823f004a012403bc0471f4d012600c804880cb0c6418f403f803240cc1988ed4804b08fc000861d05160064032804700ee3f44061803f0566034430e823f008e17e400c8001006235c442f882129ea56c42259199097a18644598d2508e605cc4348129004a0de4324876307c501de032861d029a0004224823f051601542d9406780320e22032c051047e0004249890910b2202c00c8d4913a61a5428d917e80c30064033405585760b4465f8173024d014600c80010a5900d600c8ce4806737c400cc06100aa08fc019800b1f36011c3658019006a00041bf80df061201441a384f9023a0eec260406180aa00cc0058019006a) (q (ReplayFast.packedGroup 6 0x31c0d287bd02ce10a420783ed055e0374802400980060df475140018002002400180890fe5004600b8290801305fc000c001003e000c1c5837d070e0022000c001015a000c1be9411070e0e2cbea800903e64cd420a8dbf000e0174011806b004227447b390f919d22fe496d40098446282c98c845300a9000615d829300060b042038405079e0ee472f8ddb06de0df41c3838b141606b454786d91bd24324137800700ba008c7b3809301da27441068a6b082a4cd46df89e71a6a02746748e1b00d613ec21e839507d21bfcaa68c2318361164000400380060024008874d0026007c94684ff08923324a948ea08027000c0088013011202f2009c29101790046004814b000604ec38e836f071a05d404180471cc2047400c8d9f0afe12ac011808f23c617242e58011004a402c0099004804b0ee45678a94802700a445588ad111624c403d807f13761aec7bf86cf123e2474477892d0a6e139c1f789628023057c04080c48013000c2a180bd0382000c1c284010a86002400f931908922a3400880452952004cb9c85f70de2008c33a811d0fd6112c2558421240a0dbc1f28a9500523fc445788a7055e0f8c68688d113461d4c9a49249085e1b945f487071821004602080c7055e019c53c803d1fe100260018401011d000e001834506de0224148824500820024664814d0022051404a8449089646642b580250686297473440118012000c1b7834501120a441228ecf01b63324057814d028a1cdc907812e8013000c1b782990689000e0048037000633240089073005e4d1c14c814504860914020801f089611246928025055e0424154892b029d00be0018037053205143578009199200441218245003e01042258449004a0abc08480ff20b5009669291fd093644dc9348465125500267f28003802200dc13983810486007c0208025000608640a581dd220224f40a381248007004401b8f850012011c0128011006e09cc1218245008200bc01f801f04e639048508003014638740398f90805f12ac0048047027600940088037048a007c02083b9055e041409180df08921084017934707ae038c197813f031625fc2ae84810a0602d401a402f81be12ac08581490fb601ec446888b120e2344455937926925b0c07184c505aa0b9c3af4009802200dc7c28011003e009401b82730702090c12280410956112400480b3099e07ec01c86d9005e01d409e9249086a26bc08795f080eb0094008801f089200dc122838104e6002412184cf263200e40ab802f8db207ec2558011006e09cc1218245003e14548648e4121423b7c495802f027a05847c84039807200feb998514807317a400f8e4121423b7c01780030d2a264c7c84009803e481498c82af018e00fc06f80eb0dfe03a41dc801f240a4c6428585070aba14948d289b51a1a0f8c08581490ea61dac3b7884b125600240734025802200dc121801f0082009410c814b0b26032c49e9319055e06542388f84804b004401b8f85004a011c0b9816d002200dc1c08243003e112401c80b31fe2051480680a1063a08ec7eb40398022007c0208037048a00940238449055e041401c95f10b0e04342818035249e01f201cc011006e09cc00f82450702009402380410486112421083b9055e0414267900d03f612ac09d83e3060e00e4802842b097a01d42ae84fd012206140fc87cd02ce025c22e808712fe2992048c3e303f60ee44d18d0d0a4e1d4c0488097975e258c68a8bc8812311740438a650b5625fc1018903120e07846468ccf05063314449818f220e0d3407d4087892e258c457884911a2270c9a48ce080eb112428180350902149415b4025802200dc7c28011003e481498c80370702112403a8245008200fc0598ff1010e055c25e95f10b0e3f3c012403f80820abc0188425007d01d601b8381008b2ac452540378022007c1168037023a004400f817f1d9e04ec94684490afa092405b801b0fce0f1cb61905b11560abc44580c72c2a0bcc03f40378022007c1c7815d247600441c7811d003e112402280b700360f1c26082af006e04e40638069263100de157801b071e0574020835f0c2e00dc021817309fa046c07a8480806f0e3c00d80a9003e481498c831100360abc03a8036808b004400f8449071e057408e804500ba001c0af8ad91156222c048813b0086478c03f85c905e635ec0884091803e4c640638081855e3fc2022c01f08920e3c0ae804102620d7c0548045251a010c0b9811b01a603d404980bb020e41fc059902b09aa1ef43e28d3707c501161c7801f089204c40548311094e4c64902804501020abc04c88050939020600f9319026201d603080b9083501161838037016612740488a4e806f0abc68687c500c1004601b81c1002100de2468fe5010241dc1488074802300dc00880891e8a0a2a008c0370702022414580112ca64664467828b012a058c7ab94c501f9004601b80110702022414582b308ee11cc06180cf097a22042249269012a34946bf804702e6049c09685f901820e6a008c03707020224145910d0576023c6958449012a026409a8045029a0042022c619100a135c2858525136900de01b811d008a0fcc77e8a08808b402c80490010d26008a01bc0452d4a00dc04b808e806f00dc23b83e304a6089a022c2c105760e3c022828d02ee1054047801b0132) (ReplayFast.packedGroup 5 0x564b5282bb19c60046073808c80175a9400080030202001c004806301620d1431d8ecf0cee04ec1dc8119023e13dc43f80db05d22a8400580ad05665c3c03088850f961ef43e283d72846044c3cd84fd0dad002e00080030202001c00480b102320d14143814d057605140844009800e00040478003020200242fa929d0c660abc2cf8043008219dc0648ecf23fa4004018843b028a0d8c13f88048013023c02080070002000c2cf8e6d008617d41578103253a402c1dc81010c3a19dc0649001087613647f284cf06ca00244cf9255075a11940dc4009823e13dc43f80d90cea3c940538aa1005a02ac4af900d103a3eb42f68d56800f05fc001c00329ca000400380030716000400482810bea4a6c2718027295a0212004c0010016002400189b106fa0e1c11181f51dfd00260018387011e006c00183cf0012000420283db029a002c0a280710136069429c8033056615bc07996170a06114409b40098006000400580090fae1c142838f57233e0dec191400980060f3c000800b0a0e467c54740038002002c001801f087e0a140ba8009070a013c2eb8295200a3adc8068ffd1d524694090804c80130004001800780b20a1421f80072aba050a001c00100064eec0098003001200049dd800b002200640b98381011e03a44d885f12e66501c18340198002004400180092776002c03689b08023000c00093bb0022006c0474011800605cc1c7814d001200049dd965311020b04059805f0022014405285c08013000c0a5800300024eec00480138c86013c047400980020024001800b27760e04009808f00420aec00c83d708c657c2010c00302e6053400093bb0016030c075940700320f5c2c3813f249e0bd453780e7284601da00cc1490095004e0018001001218ec13d814d00160494076812902060f8c15989bd087603bc4674009800e0024001817302da0e3c0a6812500d200464f587cb01ae014a004c0070006000411c83e32776019c0a940038002002c001828107022ac454740038006013c00080270006013c000800b052a0e140058ab08007000400193190012002c38287d709d25d12001c0012632000c004c4e3004e17d40424003a6320004005808f0036141c54786e30e02031a000c0010296000ca728009002212340008003044635740448079082252148e183cf0f76004c98b802300ba3b4c6a389ad1ece0dcc259884517c9004e11191c30f7a05ac08a8052802300040ba800980065394001800900220024000800304463b3c8d7818102b60534536801502a90026001838700065f54000816d04460df40a681450012008c00a8021024a03dc03880f10282))) (q (ReplayFast.packedGroup 4 0x5402d40078006001445f88b700ad00160018005091a000408080890689001600380010006040400485f509c602cc0c98243001605fc767800d0022046409288f9044a144c002843b06c500460ae83b106d500360018001000e002402085f5016605fc8fe81930c66003405f84ff013e29dc4f3400d8002000c004810109c605fc095800d073a508a006c0010006001c00480410202138c059800b02fe04ac767819301c20a940ad88910a8a28642879000801700240008003000e064c12186330166040427185f50d8a0a648398ecf1fca416c28a93470016055c0a781670091002e9a387a109865b240688bab029d002600380030d8a0004080817f2ca6053400482870162023c005825f119d002e00080030202046401d88ce80130d1482d84eb1fc9001e000800700120534005929b055e167c00181010c3a032476780c701be003408c949907320574b1386f906ca083c1b580e702a21cb2006c0070002002c2cf82af0012000c76780c723fa19dc2fa8041020200348398011268e0f5c0738167119e022c52e813f01d6508c17a802b1ce5004601881491f720b147c7400b800e002409d83b90002000c080867700c602c41a2863b2d4a002c0ac812301c6004c056970f02160f5c52e8010802700040018101001202c41a2863b0016) (q (ReplayFast.packedGroup 2 0x3c03288ce800f000c0028001000e35740808488800f00140048003002e00240018287000e0014004814d000600049a080f900ca29b2004c007000a000c000806f001246bc8934009800e05340018001253a03940018001003a001411182cf1d9e47f453691c301aa09a2003c00300020014080800709c6) (ReplayFast.packedGroup 1 0x1400080070882000c111808900f21fcc0b5834b119d001e0028003000e005c0018007050e00040018005000e088c0bf934101f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39992 : (runProg 6 (evenMask 217) (s39992,get4 s39992 0) p39992).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6309 := (m.poolC false [20, 33] [30] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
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
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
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
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h26 h34 h76 h86 h88 h90 h100 h102 h106 h108 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s39992 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3300 127),(R (R (R Z7524 u34 34) u88 88) u98 98),(R u1 Z3 1)⟩,⟨(R u79 Z752 79),(R Z4238 u20 20),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1630,(R Z5257 u20 20),Z1630,Z1630⟩,⟨(R u49 Z2598 49),(R (R Z6560 u34 34) u98 98),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u100 Z183 100),Z3546,(R Z7671 u118 118),(R u100 Z183 100)⟩,⟨Z1011,Z4522,Z1011,Z1011⟩,⟨(R (R u102 (R Z1975 u98 98) 102) u118 118),Z5506,(R (R u102 (R Z1975 u98 98) 102) u118 118),(R (R u102 (R Z1975 u98 98) 102) u118 118)⟩,⟨(R u127 Z2846 127),Z6985,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z366,Z3759,Z7831,Z366⟩,⟨Z1274,(R Z4769 u20 20),Z1274,Z1274⟩,⟨(R u106 Z2181 106),Z5869,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u63 Z3030 63),(R Z7163 u108 108),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z3992,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨(R u76 Z1428 76),(R Z5070 u20 20),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u102 Z2388 102),(R (R Z6310 u34 34) u98 98),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3197,(R Z7311 u88 88),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3357,Z7572,(R u65 Z29 65)⟩,⟨(R u79 (R u76 Z789 76) 79),Z4323,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1765,(R Z5301 u20 20),Z1765,Z1765⟩,⟨Z2658,Z6731,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z232 65),Z3595,(R (R Z7694 u34 34) u98 98),(R u65 Z232 65)⟩,⟨(R u86 Z1052 86),Z4630,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2024,Z5650,Z2024,Z2024⟩,⟨Z2884,Z7046,Z2884,Z2884⟩⟩,⟨⟨(R u1 Z415 1),Z3800,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1297 26),Z4808,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2212,Z6052,Z2212,Z2212⟩,⟨Z3080,(R Z7208 u88 88),Z3080,Z3080⟩⟩,⟨⟨(R u79 Z659 79),Z4036,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1471,Z5124,Z1471,Z1471⟩,⟨Z2454,(R Z6391 u88 88),Z2454,Z2454⟩,⟨(R Z3228 u118 118),(R (R (R Z7360 u34 34) u98 98) u118 118),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3420,(R (R (R Z7595 u34 34) u98 98) u118 118),(R u65 Z67 65)⟩,⟨(R (R Z887 u20 20) u22 22),Z4362,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u100 Z1863 100),Z5441,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u100 Z2692 100),(R (R Z6829 u34 34) u98 98),(R u100 Z2692 100),(R u100 Z2692 100)⟩⟩,⟨⟨(R u102 Z282 102),Z3663,(R (R Z7738 u34 34) u98 98),(R u102 Z282 102)⟩,⟨(R (R (R u86 Z1128 86) u88 88) u118 118),Z4692,(R (R (R u86 Z1128 86) u88 88) u118 118),(R (R (R u86 Z1128 86) u88 88) u118 118)⟩,⟨(R u102 Z2059 102),Z5728,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u49 Z2932 49),(R (R Z7093 u88 88) u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z3859,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1341,Z4846,Z1341,Z1341⟩,⟨Z2312,Z6126,Z2312,Z2312⟩,⟨Z3110,(R (R Z7228 u34 34) u98 98),Z3110,Z3110⟩⟩,⟨⟨Z707,Z4142,Z707,Z707⟩,⟨(R u26 Z1506 26),Z5184,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2515 49),(R (R Z6454 u34 34) u98 98),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3252 127),(R (R Z7445 u34 34) u98 98),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3496,(R Z7638 u108 108),(R u65 Z128 65)⟩,⟨Z952,Z4462,Z952,Z952⟩,⟨(R u102 Z1905 102),Z5463,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2755,Z6900,Z2755,Z2755⟩⟩,⟨⟨(R u15 Z317 15),Z3706,(R (R Z7758 u34 34) u98 98),(R u15 Z317 15)⟩,⟨Z1181,Z4724,Z1181,Z1181⟩,⟨(R Z2107 u42 42),Z5828,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u26 Z2978 26),(R Z7123 u108 108),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u79 Z550 79),Z3883,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1381,Z4895,Z1381,Z1381⟩,⟨Z2352,(R (R Z6196 u34 34) u98 98),Z2352,Z2352⟩,⟨(R u127 Z3151 127),(R (R Z7256 u34 34) u98 98),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4193 u20 20),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u86 Z1546 86),(R Z5220 u20 20),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2537 113),(R (R Z6535 u34 34) u98 98),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3268 63),(R Z7500 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3319,(R (R (R Z7528 u34 34) u88 88) u98 98),(R u1 Z9 1)⟩,⟨(R u79 Z757 79),(R Z4244 u20 20),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1653 u88 88),(R Z5264 u20 20),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2621 113),(R (R Z6566 u34 34) u98 98),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z3564,(R Z7681 u108 108),(R u100 (R u76 Z187 76) 100)⟩,⟨(R Z1018 u88 88),Z4534,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z1989,Z5595,Z1989,Z1989⟩,⟨(R u127 Z2852 127),(R (R Z6994 u34 34) u98 98),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z375,Z3763,Z375,Z375⟩,⟨(R Z1283 u90 90),(R Z4776 u20 20),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u106 (R Z2187 u98 98) 106),Z5980,(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨(R u127 Z3045 127),Z7167,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4004,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1438,Z5090,Z1438,Z1438⟩,⟨(R u106 (R u102 Z2392 102) 106),(R Z6344 u118 118),(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨Z3201,Z7332,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3375,(R (R Z7578 u34 34) u98 98),(R u65 Z34 65)⟩,⟨(R u79 Z793 79),Z4328,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1788 u36 36),(R Z5305 u20 20),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z6750 u88 88),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z239 65),Z3615,Z7708,(R u65 Z239 65)⟩,⟨(R u86 Z1059 86),Z4638,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2029,Z5660,Z2029,Z2029⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z7054 u88 88),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z437 65),Z3816,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1301 26),Z4812,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R Z2237 u108 108),(R (R Z6063 u34 34) u98 98),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3087,(R Z7212 u88 88),Z3087,Z3087⟩⟩,⟨⟨Z676,Z4044,Z676,Z676⟩,⟨Z1490,Z5136,Z1490,Z1490⟩,⟨Z2477,Z6404,Z2477,Z2477⟩,⟨(R u63 Z3235 63),(R Z7395 u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3456,Z7608,(R u1 Z90 1)⟩,⟨(R Z914 u90 90),Z4424,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R (R u100 (R Z1868 u98 98) 100) u108 108),Z5448,(R (R u100 (R Z1868 u98 98) 100) u108 108),(R (R u100 (R Z1868 u98 98) 100) u108 108)⟩,⟨(R u49 Z2701 49),(R (R (R Z6843 u34 34) u98 98) u108 108),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z3670,(R (R (R Z7743 u34 34) u98 98) u108 108),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1151,Z4700,Z1151,Z1151⟩,⟨(R u100 Z2063 100),Z5740,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u113 Z2946 113),(R (R Z7097 u34 34) u98 98),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u76 Z496 76),Z3864,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1350,Z4853,Z1350,Z1350⟩,⟨Z2319,(R (R Z6132 u34 34) u98 98),Z2319,Z2319⟩,⟨Z3119,(R Z7243 u108 108),Z3119,Z3119⟩⟩,⟨⟨Z715,Z4158,Z715,Z715⟩,⟨(R u26 Z1513 26),Z5189,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2525 113),(R Z6488 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3256 127),(R (R Z7450 u34 34) u98 98),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨Z141,Z3505,Z7642,Z141⟩,⟨Z964,Z4470,Z964,Z964⟩,⟨Z1912,Z5485,Z1912,Z1912⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6947 u88 88),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u79 Z335 79),Z3724,(R (R (R Z7762 u34 34) u98 98) u108 108),(R u79 Z335 79)⟩,⟨Z1202,Z4732,Z1202,Z1202⟩,⟨(R u106 Z2113 106),Z5835,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z2992,(R (R Z7128 u34 34) u98 98),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z557 79),Z3895,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1390,Z4900,Z1390,Z1390⟩,⟨(R u106 Z2375 106),Z6252,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3162 127),(R Z7276 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4202 u20 20),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5239 u20 20),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2543 49),(R (R Z6540 u34 34) u98 98),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3272 63),(R (R Z7507 u88 88) u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3324,(R (R Z7558 u88 88) u108 108),(R u65 Z20 65)⟩,⟨(R u15 Z762 15),(R Z4248 u20 20),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1657 u88 88),(R Z5286 u20 20),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2632 113),(R Z6676 u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3574,Z7686,(R u1 Z200 1)⟩,⟨(R Z1022 u88 88),Z4540,(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨Z2001,Z5605,Z2001,Z2001⟩,⟨Z2863,Z7021,Z2863,Z2863⟩⟩,⟨⟨(R Z400 u88 88),Z3769,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u26 Z1289 26),(R Z4781 u20 20),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2192,(R (R Z5991 u34 34) u98 98),Z2192,Z2192⟩,⟨(R u127 Z3056 127),Z7175,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4008,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1447,Z5097,Z1447,Z1447⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6360 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3213,(R (R Z7343 u34 34) u98 98),Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3392,Z7585,(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4348,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u100 Z1798 100),(R Z5309 u20 20),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2682,(R Z6794 u88 88),Z2682,Z2682⟩⟩,⟨⟨Z258,Z3619,(R Z7724 u108 108),Z258⟩,⟨(R u86 Z1108 86),Z4646,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2040,Z5698,Z2040,Z2040⟩,⟨(R (R Z2911 u88 88) u118 118),(R Z7082 u88 88),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z447 65),Z3829,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u26 Z1305 26),Z4834,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2248,(R Z6096 u118 118),Z2248,Z2248⟩,⟨Z3094,(R (R Z7217 u34 34) u98 98),Z3094,Z3094⟩⟩,⟨⟨Z690,Z4048,Z690,Z690⟩,⟨Z1495,Z5143,Z1495,Z1495⟩,⟨(R Z2501 u108 108),(R (R Z6412 u34 34) u98 98),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨(R u63 Z3240 63),(R (R Z7413 u34 34) u98 98),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3464,(R Z7624 u108 108),(R u1 Z103 1)⟩,⟨(R Z938 u20 20),Z4440,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1886,Z5452,Z1886,Z1886⟩,⟨(R u49 Z2718 49),Z6868,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z3686,(R (R Z7748 u34 34) u98 98),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1167,Z4710,Z1167,Z1167⟩,⟨(R u102 (R u100 Z2068 100) 102),Z5746,(R u102 (R u100 Z2068 100) 102),(R u102 (R u100 Z2068 100) 102)⟩,⟨(R u113 Z2955 113),(R Z7102 u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z512,Z3874,Z512,Z512⟩,⟨Z1363,Z4857,Z1363,Z1363⟩,⟨Z2339,Z6158,Z2339,Z2339⟩,⟨(R Z3123 u108 108),(R (R Z7248 u34 34) u98 98),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z719,Z4172,Z719,Z719⟩,⟨Z1529,(R Z5209 u20 20),Z1529,Z1529⟩,⟨(R u113 Z2529 113),(R (R Z6496 u34 34) u98 98),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3260 127),(R Z7486 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z3521,(R (R Z7646 u34 34) u98 98),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨Z969,Z4492,Z969,Z969⟩,⟨(R u102 Z1952 102),Z5498,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u63 Z2811 63),(R (R Z6957 u88 88) u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3732,(R (R (R Z7766 u34 34) u98 98) u118 118),(R u79 Z344 79)⟩,⟨(R (R Z1208 u20 20) u22 22),Z4756,(R (R Z1208 u20 20) u22 22),(R (R Z1208 u20 20) u22 22)⟩,⟨Z2121,Z5858,Z2121,Z2121⟩,⟨(R u106 Z3003 106),(R (R (R Z7132 u34 34) u98 98) u108 108),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u76 Z602 76),Z3959,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u26 Z1395 26),(R Z5058 u20 20),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u106 Z2380 106),Z6280,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3166 127),(R Z7286 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4209 u20 20),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5245 u20 20),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2550 49),(R (R Z6548 u34 34) u98 98),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3292 127),(R (R (R Z7512 u34 34) u88 88) u98 98),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3351,(R Z7565 u88 88),(R u65 Z25 65)⟩,⟨(R u79 (R u76 Z785 76) 79),(R Z4252 u20 20),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5291 u20 20),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2636 113),(R Z6712 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3585,(R (R Z7690 u34 34) u98 98),(R u65 Z221 65)⟩,⟨(R Z1045 u22 22),Z4548,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2009,Z5643,Z2009,Z2009⟩,⟨Z2878,Z7040,Z2878,Z2878⟩⟩,⟨⟨(R Z405 u88 88),Z3794,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u26 Z1293 26),Z4801,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2199,Z6032,Z2199,Z2199⟩,⟨(R u127 Z3063 127),(R Z7202 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4028,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1467,Z5101,Z1467,Z1467⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6372 u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3222,(R (R Z7355 u34 34) u98 98),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3399,(R (R Z7590 u34 34) u98 98),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4355,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1817,Z5431,Z1817,Z1817⟩,⟨Z2688,Z6817,Z2688,Z2688⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3647,Z7731,(R (R Z271 u22 22) u38 38)⟩,⟨(R (R (R u86 Z1124 86) u88 88) u118 118),Z4680,(R (R (R u86 Z1124 86) u88 88) u118 118),(R (R (R u86 Z1124 86) u88 88) u118 118)⟩,⟨(R (R Z2053 u36 36) u38 38),Z5704,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u49 Z2920 49),(R Z7088 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z455,Z3837,Z455,Z455⟩,⟨(R u26 Z1309 26),Z4838,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2295,(R Z6114 u88 88),Z2295,Z2295⟩,⟨Z3099,(R Z7222 u108 108),Z3099,Z3099⟩⟩,⟨⟨Z695,(R Z4124 u20 20),Z695,Z695⟩,⟨Z1500,Z5147,Z1500,Z1500⟩,⟨(R Z2505 u108 108),Z6436,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u127 Z3248 127),Z7433,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3489,(R Z7628 u118 118),(R u65 Z117 65)⟩,⟨Z948,Z4454,Z948,Z948⟩,⟨(R Z1896 u38 38),Z5459,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2743 113),(R Z6887 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3694,(R (R (R Z7752 u34 34) u98 98) u118 118),(R u15 Z308 15)⟩,⟨(R Z1176 u88 88),Z4718,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u102 Z2072 102),Z5750,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2965,Z7107,Z2965,Z2965⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3879,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1370,Z4882,Z1370,Z1370⟩,⟨Z2345,Z6188,Z2345,Z2345⟩,⟨(R u63 Z3128 63),(R (R (R Z7252 u34 34) u98 98) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z723,Z4180,Z723,Z723⟩,⟨Z1536,(R Z5216 u20 20),Z1536,Z1536⟩,⟨(R u113 Z2533 113),Z6520,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3264,(R Z7494 u88 88),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z3539,(R (R (R Z7650 u34 34) u98 98) u118 118),(R u100 (R u76 Z176 76) 100)⟩,⟨Z1004,Z4502,Z1004,Z1004⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u118 118),Z5502,(R (R u102 (R Z1971 u98 98) 102) u118 118),(R (R u102 (R Z1971 u98 98) 102) u118 118)⟩,⟨(R u127 Z2834 127),Z6975,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z354,Z3741,(R Z7790 u108 108),Z354⟩,⟨(R u26 Z1241 26),Z4764,(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2135,Z5863,Z2135,Z2135⟩,⟨Z3018,(R Z7150 u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z612 76),Z3980,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R (R Z1419 u12 12) u20 20),(R Z5065 u20 20),(R (R Z1419 u12 12) u20 20),(R (R Z1419 u12 12) u20 20)⟩,⟨Z2384,Z6300,Z2384,Z2384⟩,⟨Z3185,(R (R Z7297 u34 34) u98 98),Z3185,Z3185⟩⟩,⟨⟨(R u79 Z748 79),(R Z4224 u20 20),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1624,(R Z5253 u20 20),Z1624,Z1624⟩,⟨(R (R Z2593 u98 98) u118 118),(R (R Z6556 u34 34) u98 98),(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,⟨(R u127 Z3296 127),(R (R Z7520 u88 88) u118 118),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3316,(R (R (R Z7525 u34 34) u88 88) u98 98),(R u1 Z4 1)⟩,⟨(R u79 Z753 79),(R Z4239 u20 20),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1631,(R Z5260 u20 20),Z1631,Z1631⟩,⟨(R u49 Z2608 49),(R (R (R Z6562 u34 34) u98 98) u118 118),(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u76 Z184 76),Z3547,Z7672,(R u76 Z184 76)⟩,⟨Z1012,Z4524,Z1012,Z1012⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u118 118),Z5507,(R (R u102 (R Z1976 u98 98) 102) u118 118),(R (R u102 (R Z1976 u98 98) 102) u118 118)⟩,⟨(R u127 Z2847 127),(R Z6987 u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z369,Z3760,(R Z7833 u108 108),Z369⟩,⟨Z1277,(R Z4771 u20 20),Z1277,Z1277⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),Z5870,(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,⟨(R u63 Z3031 63),(R Z7164 u108 108),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z3998,(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨Z1429,(R Z5071 u20 20),Z1429,Z1429⟩,⟨(R u102 Z2389 102),(R (R Z6311 u34 34) u98 98),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3198,(R Z7313 u88 88),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3359,(R Z7573 u108 108),(R u65 Z30 65)⟩,⟨(R u79 (R u76 Z790 76) 79),Z4325,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1782,(R Z5302 u20 20),Z1782,Z1782⟩,⟨(R Z2669 u20 20),Z6735,(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R u65 Z233 65),Z3596,(R (R (R Z7695 u34 34) u98 98) u118 118),(R u65 Z233 65)⟩,⟨(R u86 Z1053 86),Z4632,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2025,Z5651,Z2025,Z2025⟩,⟨Z2891,(R Z7048 u108 108),Z2891,Z2891⟩⟩,⟨⟨(R u1 Z420 1),Z3810,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u26 Z1298 26),Z4809,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2214,Z6056,Z2214,Z2214⟩,⟨Z3081,(R Z7209 u88 88),Z3081,Z3081⟩⟩,⟨⟨(R u79 Z660 79),Z4038,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1478,Z5127,Z1478,Z1478⟩,⟨Z2465,(R (R Z6396 u88 88) u118 118),Z2465,Z2465⟩,⟨(R Z3229 u118 118),(R (R Z7361 u34 34) u98 98),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3451,(R (R Z7596 u34 34) u98 98),(R u65 Z69 65)⟩,⟨(R u86 Z902 86),Z4364,(R u86 Z902 86),(R u86 Z902 86)⟩,⟨(R (R u100 (R Z1865 u98 98) 100) u108 108),Z5442,(R (R u100 (R Z1865 u98 98) 100) u108 108),(R (R u100 (R Z1865 u98 98) 100) u108 108)⟩,⟨(R u100 Z2693 100),Z6832,(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z3665,(R (R (R Z7739 u34 34) u98 98) u118 118),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1129,Z4694,Z1129,Z1129⟩,⟨(R u102 Z2060 102),Z5729,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z2935,(R Z7094 u88 88),Z2935,Z2935⟩⟩,⟨⟨(R u76 Z486 76),Z3860,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1343,Z4847,Z1343,Z1343⟩,⟨Z2315,Z6128,Z2315,Z2315⟩,⟨Z3112,(R Z7236 u118 118),Z3112,Z3112⟩⟩,⟨⟨Z709,Z4144,Z709,Z709⟩,⟨(R u26 Z1507 26),Z5185,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2518 49),(R (R Z6456 u34 34) u98 98),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3253 127),(R (R Z7446 u34 34) u98 98),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3498,Z7639,(R u65 Z129 65)⟩,⟨Z953,Z4464,Z953,Z953⟩,⟨(R u102 Z1906 102),Z5482,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2764,(R (R Z6907 u34 34) u98 98),Z2764,Z2764⟩⟩,⟨⟨(R u15 Z318 15),Z3716,(R (R (R Z7759 u34 34) u98 98) u108 108),(R u15 Z318 15)⟩,⟨Z1190,Z4726,Z1190,Z1190⟩,⟨(R Z2108 u42 42),Z5832,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u26 Z2980 26),Z7125,(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨(R u79 Z551 79),Z3884,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1382,Z4897,Z1382,Z1382⟩,⟨Z2358,Z6212,Z2358,Z2358⟩,⟨(R u127 Z3152 127),(R Z7263 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4194 u20 20),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1549 u90 90),(R Z5221 u20 20),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2538 113),(R (R Z6536 u34 34) u98 98),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3269 63),(R Z7501 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3320,(R (R (R (R Z7529 u34 34) u88 88) u98 98) u118 118),(R u1 Z12 1)⟩,⟨Z758,(R Z4245 u20 20),Z758,Z758⟩,⟨(R Z1654 u88 88),(R Z5265 u20 20),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2622 113),(R (R Z6567 u34 34) u98 98),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z194,Z3566,(R Z7683 u118 118),Z194⟩,⟨(R Z1019 u88 88),Z4536,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z1990,Z5602,Z1990,Z1990⟩,⟨Z2855,(R (R Z6998 u34 34) u98 98),Z2855,Z2855⟩⟩,⟨⟨Z377,Z3764,Z377,Z377⟩,⟨(R Z1285 u90 90),(R Z4778 u20 20),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),Z5984,(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,⟨(R u127 Z3049 127),(R Z7168 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4005,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u76 Z1439 76),Z5091,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u106 Z2393 106),(R Z6350 u88 88),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3203,(R (R Z7333 u34 34) u98 98),Z3203,Z3203⟩⟩⟩,⟨⟨⟨Z35,Z3376,Z7581,Z35⟩,⟨(R u79 Z794 79),Z4338,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1789 u36 36),(R Z5306 u20 20),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6751,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩⟩,⟨⟨Z244,Z3616,Z7715,Z244⟩,⟨Z1063,Z4640,Z1063,Z1063⟩,⟨Z2030,Z5661,Z2030,Z2030⟩,⟨(R (R Z2908 u88 88) u118 118),(R (R Z7058 u34 34) u98 98),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z440 65),Z3817,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1302 26),Z4826,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R Z2238 u108 108),(R (R Z6064 u34 34) u98 98),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3091,(R Z7214 u88 88),Z3091,Z3091⟩⟩,⟨⟨Z680,Z4045,Z680,Z680⟩,⟨Z1491,Z5137,Z1491,Z1491⟩,⟨Z2478,Z6408,Z2478,Z2478⟩,⟨(R u63 Z3237 63),(R Z7399 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3458,(R Z7610 u118 118),(R u1 Z91 1)⟩,⟨Z917,Z4426,Z917,Z917⟩,⟨(R (R u100 (R Z1870 u98 98) 100) u108 108),Z5449,(R (R u100 (R Z1870 u98 98) 100) u108 108),(R (R u100 (R Z1870 u98 98) 100) u108 108)⟩,⟨(R u49 Z2705 49),(R (R Z6844 u34 34) u98 98),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u86 Z290 86),Z3680,(R (R Z7745 u34 34) u98 98),(R u86 Z290 86)⟩,⟨Z1153,Z4704,Z1153,Z1153⟩,⟨Z2064,Z5743,Z2064,Z2064⟩,⟨(R u113 Z2947 113),Z7098,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z3866,(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,⟨Z1355,Z4854,Z1355,Z1355⟩,⟨Z2321,Z6136,Z2321,Z2321⟩,⟨(R Z3120 u108 108),Z7245,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z716,Z4160,Z716,Z716⟩,⟨Z1516,Z5190,Z1516,Z1516⟩,⟨(R u113 Z2526 113),Z6492,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3257 127),(R (R (R Z7451 u34 34) u98 98) u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3506,(R (R Z7643 u34 34) u98 98),(R (R Z162 u12 12) u20 20)⟩,⟨Z965,Z4472,Z965,Z965⟩,⟨Z1913,Z5486,Z1913,Z1913⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6948 u88 88),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u79 Z340 79),Z3725,(R (R Z7763 u34 34) u98 98),(R u79 Z340 79)⟩,⟨(R (R Z1203 u20 20) u22 22),(R Z4751 u20 20),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R u106 Z2115 106),Z5836,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u106 Z2994 106),(R (R Z7129 u34 34) u98 98),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u76 Z593 76),(R Z3907 u20 20),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1392,Z4901,Z1392,Z1392⟩,⟨(R u102 Z2376 102),(R (R Z6254 u34 34) u98 98),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3163 127),Z7277,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4204 u20 20),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5241 u20 20),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2545 49),(R (R Z6543 u34 34) u98 98),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3273 63),(R Z7508 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3325,(R (R Z7560 u88 88) u108 108),(R u65 Z21 65)⟩,⟨(R u15 Z766 15),(R Z4249 u20 20),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1659,(R Z5288 u20 20),Z1659,Z1659⟩,⟨(R u113 Z2633 113),(R (R Z6684 u108 108) u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3575,(R Z7687 u118 118),(R u1 Z201 1)⟩,⟨Z1023,Z4542,Z1023,Z1023⟩,⟨Z2002,Z5607,Z2002,Z2002⟩,⟨Z2871,(R Z7027 u108 108),Z2871,Z2871⟩⟩,⟨⟨Z401,Z3773,Z401,Z401⟩,⟨(R u26 Z1290 26),(R Z4782 u20 20),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2193,(R (R Z5992 u34 34) u98 98),Z2193,Z2193⟩,⟨(R u127 Z3057 127),(R (R Z7178 u34 34) u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4018,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1452,Z5098,Z1452,Z1452⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z6362 u34 34) u88 88) u98 98),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3215,Z7346,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3393,(R Z7586 u118 118),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4350,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u100 Z1799 100),(R Z5310 u20 20),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u100 Z2683 100),(R (R (R Z6796 u34 34) u88 88) u98 98),(R u100 Z2683 100),(R u100 Z2683 100)⟩⟩,⟨⟨(R Z268 u22 22),Z3620,(R Z7726 u108 108),(R Z268 u22 22)⟩,⟨(R u86 Z1110 86),Z4648,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2050,Z5699,Z2050,Z2050⟩,⟨Z2912,(R Z7083 u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z449 65),Z3830,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1306 26),Z4835,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R (R (R Z2264 u12 12) u36 36) u42 42),Z6100,(R (R (R Z2264 u12 12) u36 36) u42 42),(R (R (R Z2264 u12 12) u36 36) u42 42)⟩,⟨Z3095,Z7218,Z3095,Z3095⟩⟩,⟨⟨Z691,(R Z4121 u20 20),Z691,Z691⟩,⟨Z1496,Z5144,Z1496,Z1496⟩,⟨(R Z2502 u108 108),Z6416,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨(R u63 Z3241 63),Z7416,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3465,(R (R Z7625 u108 108) u118 118),(R u1 Z104 1)⟩,⟨(R Z939 u20 20),Z4446,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R Z1892 u38 38),Z5453,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2719 49),(R Z6875 u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z300,Z3688,(R (R (R Z7749 u34 34) u98 98) u108 108),Z300⟩,⟨Z1168,Z4712,Z1168,Z1168⟩,⟨(R u102 (R u100 Z2069 100) 102),Z5747,(R u102 (R u100 Z2069 100) 102),(R u102 (R u100 Z2069 100) 102)⟩,⟨(R u113 Z2956 113),Z7104,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z524 15),Z3875,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1364,Z4858,Z1364,Z1364⟩,⟨Z2342,(R Z6164 u118 118),Z2342,Z2342⟩,⟨Z3124,(R (R Z7249 u34 34) u98 98),Z3124,Z3124⟩⟩,⟨⟨Z720,Z4174,Z720,Z720⟩,⟨Z1530,(R Z5210 u20 20),Z1530,Z1530⟩,⟨(R u113 Z2530 113),Z6504,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3261 127),(R Z7489 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z3524,(R (R (R Z7647 u34 34) u98 98) u108 108),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨Z998,Z4496,Z998,Z998⟩,⟨(R u102 Z1954 102),Z5499,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u63 Z2814 63),Z6959,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3733,(R (R Z7767 u34 34) u98 98),(R u79 Z346 79)⟩,⟨Z1235,Z4757,Z1235,Z1235⟩,⟨Z2122,Z5859,Z2122,Z2122⟩,⟨(R u106 Z3005 106),(R (R Z7134 u34 34) u98 98),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u76 Z603 76),Z3963,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u26 Z1398 26),(R Z5060 u20 20),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u106 Z2381 106),(R Z6288 u118 118),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3175,Z7287,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z745 79),(R Z4210 u20 20),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5246 u20 20),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2569 113),(R (R (R Z6551 u34 34) u98 98) u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3293 127),(R Z7515 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3352,Z7567,(R u65 Z26 65)⟩,⟨(R u79 Z786 79),Z4318,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5298 u20 20),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2645,Z6719,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z225 65),Z3589,(R (R Z7691 u34 34) u98 98),(R u65 Z225 65)⟩,⟨(R Z1046 u22 22),Z4550,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2010,Z5647,Z2010,Z2010⟩,⟨Z2880,Z7041,Z2880,Z2880⟩⟩,⟨⟨Z406,Z3795,Z406,Z406⟩,⟨(R u26 Z1294 26),Z4802,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2203,Z6040,Z2203,Z2203⟩,⟨Z3068,(R Z7203 u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z656 79),Z4030,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1468,Z5116,Z1468,Z1468⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6376 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R Z3224 u118 118),(R (R (R Z7357 u34 34) u98 98) u108 108),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3412,(R (R (R Z7592 u34 34) u98 98) u108 108),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4356,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u100 Z1850 100),Z5432,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u100 Z2689 100),(R (R Z6819 u34 34) u98 98),(R u100 Z2689 100),(R u100 Z2689 100)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3649,(R Z7732 u118 118),(R (R Z272 u22 22) u38 38)⟩,⟨(R (R (R u86 Z1125 86) u88 88) u118 118),Z4682,(R (R (R u86 Z1125 86) u88 88) u118 118),(R (R (R u86 Z1125 86) u88 88) u118 118)⟩,⟨(R (R Z2056 u36 36) u38 38),Z5705,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u49 Z2921 49),(R (R Z7090 u88 88) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z459,Z3847,Z459,Z459⟩,⟨(R u26 Z1310 26),Z4841,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2300,(R Z6116 u88 88),Z2300,Z2300⟩,⟨Z3101,Z7224,Z3101,Z3101⟩⟩,⟨⟨Z696,Z4130,Z696,Z696⟩,⟨(R u26 Z1501 26),Z5168,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u49 Z2509 49),(R Z6444 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3249 127),(R (R Z7434 u34 34) u98 98),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3491,(R (R Z7633 u34 34) u98 98),(R u65 Z118 65)⟩,⟨Z949,Z4456,Z949,Z949⟩,⟨(R u102 Z1899 102),Z5460,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2744 113),Z6888,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3696,(R (R Z7753 u34 34) u98 98),(R u15 Z309 15)⟩,⟨(R Z1177 u88 88),Z4720,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u100 Z2073 100),Z5751,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u26 Z2969 26),(R (R Z7108 u34 34) u98 98),(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3880,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1371,Z4891,Z1371,Z1371⟩,⟨Z2347,Z6192,Z2347,Z2347⟩,⟨(R u63 Z3136 63),(R (R Z7253 u34 34) u98 98),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4184,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u86 Z1540 86),(R Z5217 u20 20),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2534 113),(R Z6528 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3265 63),(R (R Z7496 u88 88) u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3540,(R (R Z7651 u34 34) u98 98),(R u100 Z177 100)⟩,⟨Z1005,Z4504,Z1005,Z1005⟩,⟨(R u102 (R Z1972 u98 98) 102),Z5503,(R u102 (R Z1972 u98 98) 102),(R u102 (R Z1972 u98 98) 102)⟩,⟨(R u127 Z2837 127),Z6979,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z357,Z3749,(R Z7808 u108 108),Z357⟩,⟨(R u26 Z1242 26),Z4765,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R u106 Z2168 106),Z5864,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u63 Z3019 63),Z7155,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),(R Z3982 u20 20),(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨Z1425,(R Z5067 u20 20),Z1425,Z1425⟩,⟨(R u106 (R u102 Z2385 102) 106),Z6304,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨Z3194,(R Z7307 u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z749 79),(R Z4232 u20 20),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1627,(R Z5254 u20 20),Z1627,Z1627⟩,⟨Z2594,(R (R Z6557 u34 34) u98 98),Z2594,Z2594⟩,⟨(R u127 Z3297 127),(R Z7521 u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3317,(R (R (R (R Z7526 u34 34) u88 88) u98 98) u108 108),(R u1 Z6 1)⟩,⟨(R u79 Z754 79),(R Z4240 u20 20),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1644,(R Z5262 u20 20),Z1644,Z1644⟩,⟨(R u49 Z2609 49),(R (R (R Z6563 u34 34) u98 98) u118 118),(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z3551,(R Z7679 u108 108),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1016,Z4530,Z1016,Z1016⟩,⟨Z1977,Z5508,Z1977,Z1977⟩,⟨(R u127 Z2849 127),(R Z6990 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z372,Z3761,(R (R Z7846 u108 108) u118 118),Z372⟩,⟨Z1280,(R Z4772 u20 20),Z1280,Z1280⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),Z5871,(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,⟨(R u63 Z3036 63),(R (R Z7165 u108 108) u118 118),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z618,Z4000,Z618,Z618⟩,⟨(R u76 Z1430 76),(R Z5072 u20 20),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2390,(R (R Z6312 u34 34) u98 98),Z2390,Z2390⟩,⟨Z3199,(R Z7319 u88 88),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3372,(R Z7576 u118 118),(R u65 Z31 65)⟩,⟨(R u79 (R u76 Z791 76) 79),Z4326,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1786 u36 36),(R Z5303 u20 20),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2670 u20 20) u36 36),(R (R Z6738 u34 34) u98 98),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z237 65),Z3613,(R (R Z7696 u34 34) u98 98),(R u65 Z237 65)⟩,⟨(R u86 Z1057 86),Z4634,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2027,Z5652,Z2027,Z2027⟩,⟨Z2902,Z7050,Z2902,Z2902⟩⟩,⟨⟨(R u1 Z426 1),Z3811,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1299 26),Z4810,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2229,Z6060,Z2229,Z2229⟩,⟨Z3085,(R (R Z7210 u88 88) u108 108),Z3085,Z3085⟩⟩,⟨⟨Z669,Z4040,Z669,Z669⟩,⟨Z1479,Z5134,Z1479,Z1479⟩,⟨Z2471,(R Z6398 u88 88),Z2471,Z2471⟩,⟨(R u63 Z3232 63),Z7380,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3452,Z7601,(R Z87 u98 98)⟩,⟨(R u86 Z903 86),Z4366,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R (R u100 (R Z1866 u98 98) 100) u108 108),Z5443,(R (R u100 (R Z1866 u98 98) 100) u108 108),(R (R u100 (R Z1866 u98 98) 100) u108 108)⟩,⟨Z2695,Z6838,Z2695,Z2695⟩⟩,⟨⟨(R u86 Z287 86),Z3666,(R (R Z7740 u34 34) u98 98),(R u86 Z287 86)⟩,⟨Z1130,Z4696,Z1130,Z1130⟩,⟨(R u100 Z2061 100),Z5738,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u113 Z2940 113),Z7095,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z3861,(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,⟨Z1344,Z4848,Z1344,Z1344⟩,⟨Z2317,(R (R Z6130 u34 34) u98 98),Z2317,Z2317⟩,⟨Z3115,Z7237,Z3115,Z3115⟩⟩,⟨⟨Z713,Z4146,Z713,Z713⟩,⟨Z1510,Z5187,Z1510,Z1510⟩,⟨(R u49 Z2521 49),Z6472,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3254 127),(R (R (R Z7448 u34 34) u98 98) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3500,Z7640,(R u65 Z130 65)⟩,⟨Z960,Z4466,Z960,Z960⟩,⟨(R u102 Z1907 102),Z5483,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R Z2775 u22 22),(R (R Z6922 u34 34) u98 98),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u15 Z320 15),Z3719,(R (R (R Z7760 u34 34) u98 98) u108 108),(R u15 Z320 15)⟩,⟨Z1191,Z4728,Z1191,Z1191⟩,⟨(R u106 Z2110 106),Z5833,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u26 Z2983 26),(R Z7126 u118 118),(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨(R u79 Z555 79),Z3885,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1388,Z4898,Z1388,Z1388⟩,⟨Z2364,Z6232,Z2364,Z2364⟩,⟨(R u127 Z3153 127),(R Z7270 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4195 u20 20),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5235 u20 20),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2540 113),(R (R Z6538 u34 34) u98 98),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3270 63),(R (R (R Z7502 u34 34) u88 88) u98 98),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3321,(R (R (R Z7530 u34 34) u88 88) u98 98),(R u1 Z18 1)⟩,⟨(R u15 Z760 15),(R Z4246 u20 20),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1655,(R Z5266 u20 20),Z1655,Z1655⟩,⟨(R u113 Z2623 113),(R (R Z6568 u34 34) u98 98),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3569,Z7684,(R u1 Z195 1)⟩,⟨Z1020,Z4538,Z1020,Z1020⟩,⟨Z1998,Z5603,Z1998,Z1998⟩,⟨Z2859,(R (R (R Z6999 u34 34) u98 98) u118 118),Z2859,Z2859⟩⟩,⟨⟨Z378,Z3765,Z378,Z378⟩,⟨(R Z1286 u90 90),(R Z4779 u20 20),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2189,Z5988,Z2189,Z2189⟩,⟨(R u127 Z3050 127),(R Z7170 u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4006,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u76 Z1440 76),Z5094,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u102 Z2394 102),(R Z6352 u88 88),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3209,Z7336,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3378,(R Z7583 u108 108),(R u1 Z36 1)⟩,⟨Z811,Z4340,Z811,Z811⟩,⟨(R u100 Z1796 100),(R Z5307 u20 20),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u100 Z2679 100),(R (R Z6754 u34 34) u98 98),(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨Z247,Z3617,(R Z7716 u118 118),Z247⟩,⟨Z1075,Z4642,Z1075,Z1075⟩,⟨Z2038,Z5662,Z2038,Z2038⟩,⟨(R (R Z2909 u88 88) u118 118),(R (R Z7072 u34 34) u98 98),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z441 65),Z3823,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 Z1303 26),Z4827,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R Z2240 u108 108),Z6068,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3092,Z7215,Z3092,Z3092⟩⟩,⟨⟨Z688,Z4046,Z688,Z688⟩,⟨Z1492,Z5140,Z1492,Z1492⟩,⟨Z2479,(R (R Z6410 u34 34) u98 98),Z2479,Z2479⟩,⟨(R u63 Z3238 63),(R (R (R Z7401 u34 34) u88 88) u98 98),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3460,Z7617,(R u1 Z92 1)⟩,⟨Z934,Z4428,Z934,Z934⟩,⟨Z1871,Z5450,Z1871,Z1871⟩,⟨(R u49 Z2706 49),(R (R (R Z6846 u34 34) u98 98) u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u102 Z291 102),Z3682,(R (R (R Z7746 u34 34) u98 98) u118 118),(R u102 Z291 102)⟩,⟨Z1154,Z4706,Z1154,Z1154⟩,⟨Z2066,Z5744,Z2066,Z2066⟩,⟨(R u113 Z2952 113),Z7100,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z3868,(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,⟨Z1356,Z4855,Z1356,Z1356⟩,⟨Z2326,Z6148,Z2326,Z2326⟩,⟨(R Z3121 u108 108),(R Z7246 u118 118),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z717,Z4168,Z717,Z717⟩,⟨(R u26 Z1519 26),Z5191,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2527 113),(R (R Z6494 u34 34) u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3258 127),(R (R Z7452 u34 34) u98 98),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3517,(R (R Z7644 u34 34) u98 98),(R (R Z163 u12 12) u36 36)⟩,⟨Z966,Z4482,Z966,Z966⟩,⟨Z1917,Z5487,Z1917,Z1917⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R (R Z6949 u34 34) u88 88) u98 98),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u79 Z341 79),Z3729,(R (R (R Z7764 u34 34) u98 98) u118 118),(R u79 Z341 79)⟩,⟨(R (R Z1204 u20 20) u22 22),Z4753,(R (R Z1204 u20 20) u22 22),(R (R Z1204 u20 20) u22 22)⟩,⟨(R u106 Z2116 106),Z5853,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u106 Z2997 106),(R (R Z7130 u34 34) u98 98),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u76 Z594 76),Z3931,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1393,Z4902,Z1393,Z1393⟩,⟨Z2377,(R (R Z6256 u34 34) u98 98),Z2377,Z2377⟩,⟨(R u127 Z3164 127),(R Z7284 u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4206 u20 20),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5243 u20 20),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2546 49),(R (R Z6544 u34 34) u98 98),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3274 63),(R Z7509 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3326,(R (R Z7562 u88 88) u118 118),(R u65 Z23 65)⟩,⟨(R u15 Z767 15),(R Z4250 u20 20),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5289 u20 20),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2634 113),(R Z6696 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3578,(R (R Z7688 u34 34) u98 98),(R u1 Z211 1)⟩,⟨Z1037,Z4544,Z1037,Z1037⟩,⟨Z2003,Z5639,Z2003,Z2003⟩,⟨Z2872,(R Z7036 u118 118),Z2872,Z2872⟩⟩,⟨⟨(R Z402 u88 88),Z3774,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u26 Z1291 26),(R Z4783 u20 20),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2197,Z6028,Z2197,Z2197⟩,⟨(R u127 Z3061 127),(R Z7186 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4020,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1464,Z5099,Z1464,Z1464⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z6363 u34 34) u88 88) u98 98),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3216,Z7352,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3395,Z7587,(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4353,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u100 Z1800 100),(R Z5311 u20 20),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u100 Z2685 100),(R Z6805 u88 88),(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨(R Z269 u38 38),Z3642,(R Z7728 u118 118),(R Z269 u38 38)⟩,⟨(R u86 Z1119 86),Z4676,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R (R Z2051 u36 36) u38 38),Z5702,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u49 Z2914 49),(R Z7084 u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z450 65),Z3831,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u26 Z1307 26),Z4836,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R (R (R Z2266 u12 12) u36 36) u42 42),Z6104,(R (R (R Z2266 u12 12) u36 36) u42 42),(R (R (R Z2266 u12 12) u36 36) u42 42)⟩,⟨Z3096,Z7220,Z3096,Z3096⟩⟩,⟨⟨Z692,(R Z4122 u20 20),Z692,Z692⟩,⟨Z1497,Z5145,Z1497,Z1497⟩,⟨(R Z2503 u108 108),Z6428,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3245 63),(R (R Z7424 u34 34) u98 98),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3467,(R Z7626 u108 108),(R u65 Z115 65)⟩,⟨(R Z940 u20 20),Z4448,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1893 u38 38),Z5456,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2738 113),(R (R Z6876 u108 108) u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3689,(R (R Z7750 u34 34) u98 98),(R u15 Z302 15)⟩,⟨Z1171,Z4714,Z1171,Z1171⟩,⟨(R u102 Z2070 102),Z5748,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u113 Z2958 113),(R Z7105 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z529 15),Z3876,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1366,Z4878,Z1366,Z1366⟩,⟨Z2343,Z6168,Z2343,Z2343⟩,⟨(R u63 Z3125 63),(R (R Z7250 u34 34) u98 98),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z721,Z4176,Z721,Z721⟩,⟨(R u86 Z1534 86),(R Z5211 u20 20),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2531 113),Z6512,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3262 127),(R Z7490 u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u12 12) u20 20) u36 36),Z3525,(R (R Z7648 u34 34) u98 98),(R (R (R Z167 u12 12) u20 20) u36 36)⟩,⟨Z999,Z4498,Z999,Z999⟩,⟨(R u102 Z1959 102),Z5500,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u63 Z2815 63),(R (R Z6961 u34 34) u98 98),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z349,Z3735,(R (R (R Z7768 u34 34) u98 98) u118 118),Z349⟩,⟨(R u26 Z1236 26),Z4760,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2125,Z5860,Z2125,Z2125⟩,⟨(R u106 Z3008 106),(R (R (R Z7135 u34 34) u98 98) u118 118),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u76 Z605 76),Z3971,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1401,(R Z5061 u20 20),Z1401,Z1401⟩,⟨(R u102 Z2382 102),Z6292,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3177,(R Z7288 u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z746 79),(R Z4211 u20 20),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1606,(R Z5247 u20 20),Z1606,Z1606⟩,⟨(R u113 Z2571 113),(R (R (R Z6552 u34 34) u98 98) u108 108),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3294 127),(R Z7518 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3353,(R (R Z7568 u34 34) u98 98),(R u65 Z27 65)⟩,⟨(R u79 Z787 79),Z4321,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5299 u20 20),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2647,Z6720,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z226 65),Z3591,(R (R (R Z7692 u34 34) u98 98) u108 108),(R u65 Z226 65)⟩,⟨(R Z1048 u22 22),Z4552,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2015,Z5648,Z2015,Z2015⟩,⟨Z2881,Z7042,Z2881,Z2881⟩⟩,⟨⟨(R u1 Z408 1),Z3797,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u26 Z1295 26),Z4805,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2204,Z6044,Z2204,Z2204⟩,⟨Z3071,(R Z7204 u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z657 79),Z4032,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1469,Z5122,Z1469,Z1469⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6380 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3225 u118 118),(R (R Z7358 u34 34) u98 98),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3417,(R (R Z7593 u34 34) u98 98),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4358,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u100 Z1851 100),Z5439,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u100 Z2690 100),Z6822,(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3651,(R (R Z7734 u34 34) u98 98),(R (R Z273 u22 22) u38 38)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),Z4684,(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨(R u102 (R u100 Z2057 100) 102),Z5706,(R u102 (R u100 Z2057 100) 102),(R u102 (R u100 Z2057 100) 102)⟩,⟨(R u49 Z2926 49),(R Z7091 u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u26 Z465 26),Z3854,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R u26 Z1311 26),Z4843,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2303,Z6120,Z2303,Z2303⟩,⟨Z3106,Z7226,Z3106,Z3106⟩⟩,⟨⟨Z697,Z4138,Z697,Z697⟩,⟨Z1503,Z5169,Z1503,Z1503⟩,⟨(R u49 Z2510 49),Z6448,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3250 127),Z7437,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3493,Z7634,(R u65 Z126 65)⟩,⟨Z950,Z4458,Z950,Z950⟩,⟨(R u102 Z1900 102),Z5461,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2745 113),(R (R Z6891 u34 34) u98 98),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3697,(R (R Z7756 u34 34) u98 98),(R u15 Z314 15)⟩,⟨(R Z1179 u88 88),Z4721,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2083,Z5752,Z2083,Z2083⟩,⟨(R u26 Z2972 26),Z7117,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3881,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1375,Z4893,Z1375,Z1375⟩,⟨Z2348,(R (R Z6194 u34 34) u98 98),Z2348,Z2348⟩,⟨(R u63 Z3137 63),(R (R Z7254 u34 34) u98 98),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4186,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u86 Z1541 86),(R Z5218 u20 20),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2535 113),Z6532,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3266 63),(R Z7497 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3542,(R Z7668 u108 108),(R u76 Z181 76)⟩,⟨Z1006,Z4508,Z1006,Z1006⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u118 118),Z5504,(R (R u102 (R Z1973 u98 98) 102) u118 118),(R (R u102 (R Z1973 u98 98) 102) u118 118)⟩,⟨(R u127 Z2840 127),Z6981,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z363,Z3756,(R Z7824 u108 108),Z363⟩,⟨Z1254,Z4766,Z1254,Z1254⟩,⟨(R u106 Z2169 106),Z5867,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u63 Z3024 63),(R Z7156 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R Z3984 u20 20),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨(R u76 Z1426 76),(R Z5068 u20 20),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u106 Z2386 106),Z6308,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3195,(R Z7309 u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z750 79),(R Z4236 u20 20),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1628,(R Z5255 u20 20),Z1628,Z1628⟩,⟨(R u49 Z2595 49),(R (R Z6558 u34 34) u98 98),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3298 127),(R (R (R Z7522 u34 34) u88 88) u98 98),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3318,(R (R (R Z7527 u34 34) u88 88) u98 98),(R u1 Z8 1)⟩,⟨(R u79 Z755 79),(R Z4242 u20 20),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1645,(R Z5263 u20 20),Z1645,Z1645⟩,⟨(R u49 Z2610 49),(R (R (R Z6564 u34 34) u98 98) u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u100 Z186 100),Z3563,(R (R Z7680 u108 108) u118 118),(R u100 Z186 100)⟩,⟨(R Z1017 u88 88),Z4532,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z1978,Z5594,Z1978,Z1978⟩,⟨(R u127 Z2850 127),(R (R Z6993 u34 34) u98 98),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z373,Z3762,(R Z7852 u118 118),Z373⟩,⟨(R Z1282 u90 90),(R Z4773 u20 20),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),Z5872,(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨(R u63 Z3037 63),(R Z7166 u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4002,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u76 Z1437 76),Z5089,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R u106 (R u102 Z2391 102) 106),Z6336,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨Z3200,(R (R Z7322 u34 34) u98 98),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3373,Z7577,(R u65 Z32 65)⟩,⟨(R u79 Z792 79),Z4327,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1787 u36 36),(R Z5304 u20 20),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6747,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z238 65),Z3614,Z7701,(R u65 Z238 65)⟩,⟨(R u86 Z1058 86),Z4636,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2028,Z5659,Z2028,Z2028⟩,⟨(R Z2906 u118 118),Z7052,(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨(R u65 Z434 65),Z3813,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1300 26),Z4811,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R Z2236 u108 108),(R (R Z6062 u34 34) u98 98),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3086,(R Z7211 u88 88),Z3086,Z3086⟩⟩,⟨⟨Z671,Z4042,Z671,Z671⟩,⟨Z1480,Z5135,Z1480,Z1480⟩,⟨Z2475,(R Z6400 u88 88),Z2475,Z2475⟩,⟨(R u63 Z3233 63),(R Z7391 u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨Z88,Z3454,Z7604,Z88⟩,⟨(R u86 Z909 86),Z4368,(R u86 Z909 86),(R u86 Z909 86)⟩,⟨(R u100 (R Z1867 u98 98) 100),Z5446,(R u100 (R Z1867 u98 98) 100),(R u100 (R Z1867 u98 98) 100)⟩,⟨Z2700,(R (R Z6841 u34 34) u98 98),Z2700,Z2700⟩⟩,⟨⟨(R u102 Z288 102),Z3668,(R (R Z7741 u34 34) u98 98),(R u102 Z288 102)⟩,⟨Z1136,Z4698,Z1136,Z1136⟩,⟨(R u100 Z2062 100),Z5739,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u113 Z2943 113),Z7096,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u106 Z492 106),Z3863,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1349,Z4851,Z1349,Z1349⟩,⟨Z2318,(R (R Z6131 u34 34) u98 98),Z2318,Z2318⟩,⟨(R Z3118 u108 108),(R (R Z7238 u34 34) u98 98),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z714,Z4148,Z714,Z714⟩,⟨(R u26 Z1512 26),Z5188,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 Z2524 49),Z6480,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3255 127),(R (R Z7449 u34 34) u98 98),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨Z139,Z3501,(R Z7641 u118 118),Z139⟩,⟨Z961,Z4468,Z961,Z961⟩,⟨Z1911,Z5484,Z1911,Z1911⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z6936 u34 34) u98 98),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u79 Z334 79),Z3722,(R (R (R (R Z7761 u34 34) u98 98) u108 108) u118 118),(R u79 Z334 79)⟩,⟨Z1192,Z4731,Z1192,Z1192⟩,⟨(R u106 Z2112 106),Z5834,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R Z2986 u42 42),Z7127,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u79 Z556 79),Z3886,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1389,Z4899,Z1389,Z1389⟩,⟨(R (R Z2373 u38 38) u42 42),Z6248,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u127 Z3154 127),Z7275,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4196 u20 20),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5236 u20 20),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2542 49),(R (R Z6539 u34 34) u98 98),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3271 63),(R Z7505 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3322,(R Z7551 u88 88),(R u65 Z19 65)⟩,⟨(R u15 Z761 15),(R Z4247 u20 20),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1656 u88 88),(R Z5267 u20 20),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2624 113),Z6672,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3572,(R Z7685 u118 118),(R u1 Z199 1)⟩,⟨(R Z1021 u88 88),Z4539,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z1999,Z5604,Z1999,Z1999⟩,⟨Z2860,(R (R Z7000 u34 34) u98 98),Z2860,Z2860⟩⟩,⟨⟨Z379,Z3767,Z379,Z379⟩,⟨Z1287,(R Z4780 u20 20),Z1287,Z1287⟩,⟨Z2191,(R (R Z5990 u34 34) u98 98),Z2191,Z2191⟩,⟨(R u127 Z3051 127),(R Z7174 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4007,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1442 u90 90),Z5096,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2401,(R Z6356 u88 88),Z2401,Z2401⟩,⟨Z3210,Z7342,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3380,Z7584,(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4346,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u100 Z1797 100),(R Z5308 u20 20),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u100 Z2681 100),(R Z6793 u88 88),(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨Z249,Z3618,(R Z7723 u108 108),Z249⟩,⟨(R u86 Z1107 86),Z4644,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z2039,Z5695,Z2039,Z2039⟩,⟨(R Z2910 u88 88),Z7073,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u65 Z446 65),Z3826,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1304 26),Z4832,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2241,Z6088,Z2241,Z2241⟩,⟨Z3093,Z7216,Z3093,Z3093⟩⟩,⟨⟨Z689,Z4047,Z689,Z689⟩,⟨Z1494,Z5142,Z1494,Z1494⟩,⟨Z2495,(R (R Z6411 u34 34) u98 98),Z2495,Z2495⟩,⟨(R u63 Z3239 63),(R Z7404 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3462,Z7622,(R u1 Z102 1)⟩,⟨Z935,Z4438,Z935,Z935⟩,⟨Z1885,Z5451,Z1885,Z1885⟩,⟨(R u49 Z2707 49),(R (R Z6847 u34 34) u98 98),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z3684,(R (R Z7747 u34 34) u98 98),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1155,Z4708,Z1155,Z1155⟩,⟨(R u102 (R u100 Z2067 100) 102),Z5745,(R u102 (R u100 Z2067 100) 102),(R u102 (R u100 Z2067 100) 102)⟩,⟨(R u113 Z2953 113),Z7101,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u106 Z503 106),Z3873,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1361,Z4856,Z1361,Z1361⟩,⟨Z2328,Z6156,Z2328,Z2328⟩,⟨(R Z3122 u108 108),Z7247,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z718,Z4170,Z718,Z718⟩,⟨(R u86 Z1528 86),Z5192,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2528 113),(R (R Z6495 u34 34) u98 98),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3259 127),Z7471,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3519,(R (R Z7645 u34 34) u98 98),(R (R Z164 u20 20) u36 36)⟩,⟨Z967,Z4484,Z967,Z967⟩,⟨Z1923,Z5496,Z1923,Z1923⟩,⟨Z2806,(R Z6955 u88 88),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z343 79),Z3730,(R (R Z7765 u34 34) u98 98),(R u79 Z343 79)⟩,⟨(R (R Z1205 u20 20) u22 22),Z4755,(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨(R u106 Z2119 106),Z5854,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z3002,(R (R Z7131 u34 34) u98 98),Z3002,Z3002⟩⟩,⟨⟨(R u76 Z599 76),Z3943,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1394,Z4903,Z1394,Z1394⟩,⟨(R u106 (R u102 Z2379 102) 106),Z6268,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨(R u127 Z3165 127),(R (R Z7285 u108 108) u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4208 u20 20),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5244 u20 20),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2548 49),(R (R Z6546 u34 34) u98 98),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3291 127),(R Z7511 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3328,(R Z7563 u88 88),(R u65 Z24 65)⟩,⟨(R u15 Z768 15),(R Z4251 u20 20),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5290 u20 20),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2635 113),Z6700,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3579,(R (R Z7689 u34 34) u98 98),(R u1 Z213 1)⟩,⟨Z1038,Z4546,Z1038,Z1038⟩,⟨Z2004,Z5640,Z2004,Z2004⟩,⟨Z2875,(R Z7039 u88 88),Z2875,Z2875⟩⟩,⟨⟨(R Z403 u88 88),Z3793,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u26 Z1292 26),Z4800,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2198,Z6030,Z2198,Z2198⟩,⟨(R u127 Z3062 127),(R (R Z7192 u34 34) u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4026,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1465,Z5100,Z1465,Z1465⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z6364 u34 34) u88 88) u98 98),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3219,(R (R Z7354 u34 34) u98 98),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3397,(R (R Z7588 u34 34) u98 98),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4354,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u100 Z1801 100),(R Z5312 u20 20),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u100 Z2687 100),(R (R Z6808 u34 34) u98 98),(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3644,(R Z7730 u118 118),(R (R Z270 u22 22) u38 38)⟩,⟨(R (R u86 Z1123 86) u88 88),Z4678,(R (R u86 Z1123 86) u88 88),(R (R u86 Z1123 86) u88 88)⟩,⟨(R (R Z2052 u36 36) u38 38),Z5703,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u49 Z2917 49),(R (R (R Z7085 u34 34) u88 88) u98 98),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3832,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u26 Z1308 26),Z4837,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R (R (R Z2268 u12 12) u36 36) u42 42),Z6110,(R (R (R Z2268 u12 12) u36 36) u42 42),(R (R (R Z2268 u12 12) u36 36) u42 42)⟩,⟨Z3097,Z7221,Z3097,Z3097⟩⟩,⟨⟨Z694,(R Z4123 u20 20),Z694,Z694⟩,⟨Z1499,Z5146,Z1499,Z1499⟩,⟨Z2504,(R Z6432 u108 108),Z2504,Z2504⟩,⟨(R u63 Z3247 63),Z7427,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3488,Z7627,(R u65 Z116 65)⟩,⟨(R Z941 u20 20),Z4452,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1894 u38 38),Z5458,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2739 113),(R Z6879 u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3690,(R (R Z7751 u34 34) u98 98),(R u15 Z305 15)⟩,⟨Z1174,Z4716,Z1174,Z1174⟩,⟨(R u102 Z2071 102),Z5749,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z2961,Z7106,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z531 15),Z3878,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1369,Z4881,Z1369,Z1369⟩,⟨Z2344,Z6184,Z2344,Z2344⟩,⟨(R u63 Z3127 63),(R (R Z7251 u34 34) u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z722,Z4178,Z722,Z722⟩,⟨(R u86 Z1535 86),(R Z5214 u20 20),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2532 113),(R Z6516 u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3263 127),(R (R (R Z7491 u34 34) u88 88) u98 98),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3536,(R (R Z7649 u34 34) u98 98),(R u76 Z175 76)⟩,⟨Z1000,Z4500,Z1000,Z1000⟩,⟨(R u102 Z1965 102),Z5501,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u63 Z2826 63),(R (R Z6972 u34 34) u98 98),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z353,Z3739,(R Z7787 u108 108),Z353⟩,⟨(R u26 Z1238 26),Z4763,(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2128,Z5861,Z2128,Z2128⟩,⟨(R Z3013 u90 90),(R (R Z7136 u34 34) u98 98),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u76 Z608 76),Z3978,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u26 Z1407 26),(R Z5062 u20 20),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u102 Z2383 102),(R Z6296 u88 88),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3182,(R Z7290 u118 118),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z747 79),(R Z4222 u20 20),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1617,(R Z5252 u20 20),Z1617,Z1617⟩,⟨(R u113 Z2576 113),(R (R Z6555 u34 34) u98 98),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u127 Z3295 127),(R Z7519 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3355,Z7569,(R u65 Z28 65)⟩,⟨(R u79 Z788 79),Z4322,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5300 u20 20),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2652,(R (R Z6721 u34 34) u98 98),Z2652,Z2652⟩⟩,⟨⟨(R u65 Z227 65),Z3593,(R (R Z7693 u34 34) u98 98),(R u65 Z227 65)⟩,⟨(R u86 Z1051 86),Z4628,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2016,Z5649,Z2016,Z2016⟩,⟨Z2883,(R (R Z7043 u34 34) u98 98),Z2883,Z2883⟩⟩,⟨⟨(R u1 Z414 1),Z3799,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1296 26),Z4807,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2205,(R Z6048 u88 88),Z2205,Z2205⟩,⟨Z3079,(R (R (R Z7205 u34 34) u88 88) u98 98),Z3079,Z3079⟩⟩,⟨⟨(R u79 Z658 79),Z4034,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1470,Z5123,Z1470,Z1470⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6388 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R Z3227 u118 118),(R (R Z7359 u34 34) u98 98),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3418,(R (R Z7594 u34 34) u98 98),(R u65 Z66 65)⟩,⟨Z864,Z4360,Z864,Z864⟩,⟨(R u100 Z1854 100),Z5440,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2691,(R Z6824 u108 108),Z2691,Z2691⟩⟩,⟨⟨(R u86 Z281 86),Z3661,(R (R Z7737 u34 34) u98 98),(R u86 Z281 86)⟩,⟨(R (R u86 Z1127 86) u118 118),Z4688,(R (R u86 Z1127 86) u118 118),(R (R u86 Z1127 86) u118 118)⟩,⟨(R u102 Z2058 102),Z5707,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u49 Z2927 49),(R Z7092 u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u26 Z476 26),Z3858,(R u26 Z476 26),(R u26 Z476 26)⟩,⟨(R u26 Z1314 26),Z4845,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2304,Z6122,Z2304,Z2304⟩,⟨Z3108,Z7227,Z3108,Z3108⟩⟩,⟨⟨Z703,Z4140,Z703,Z703⟩,⟨Z1504,Z5182,Z1504,Z1504⟩,⟨(R u49 Z2514 49),Z6452,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3251 127),Z7443,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3495,Z7637,(R u65 Z127 65)⟩,⟨Z951,Z4460,Z951,Z951⟩,⟨(R u102 Z1901 102),Z5462,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z2750 u118 118),(R Z6896 u108 108),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u15 Z315 15),Z3703,(R (R (R Z7757 u34 34) u98 98) u118 118),(R u15 Z315 15)⟩,⟨(R Z1180 u88 88),Z4722,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2099,Z5824,Z2099,Z2099⟩,⟨Z2976,(R (R Z7118 u34 34) u98 98),Z2976,Z2976⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3882,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1376,Z4894,Z1376,Z1376⟩,⟨Z2351,(R (R Z6195 u34 34) u98 98),Z2351,Z2351⟩,⟨(R u63 Z3140 63),(R (R (R Z7255 u34 34) u98 98) u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4188,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1542,(R Z5219 u20 20),Z1542,Z1542⟩,⟨(R u113 Z2536 113),(R (R Z6534 u34 34) u98 98),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3267 63),(R Z7498 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3543,Z7670,(R u100 (R u76 Z182 76) 100)⟩,⟨Z1010,Z4512,Z1010,Z1010⟩,⟨(R (R u102 Z1974 102) u118 118),Z5505,(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨(R u127 Z2841 127),(R (R Z6982 u34 34) u98 98),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z365,Z3758,(R (R Z7825 u108 108) u118 118),Z365⟩,⟨Z1273,Z4767,Z1273,Z1273⟩,⟨(R u106 Z2172 106),Z5868,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3025 63),Z7157,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z3990,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1427,(R Z5069 u20 20),Z1427,Z1427⟩,⟨(R u106 Z2387 106),(R (R Z6309 u34 34) u98 98),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3196,(R (R (R Z7310 u34 34) u88 88) u98 98),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z751 79),(R Z4237 u20 20),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1629,(R Z5256 u20 20),Z1629,Z1629⟩,⟨(R u49 Z2597 49),(R (R Z6559 u34 34) u98 98),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3299 127),(R (R (R Z7523 u34 34) u88 88) u98 98),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39992 ok39992)
