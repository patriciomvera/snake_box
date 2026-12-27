import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1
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
private def s23670 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10939760698) (lf 57349) (lf 57349)) (node (lf 1433647) (lf 123151745237032) (lf 1433647) (lf 1433647)) (node (lf 68725987057755) (lf 882806688410271800) (lf 68725987057755) (lf 68725987057755)) (node (lf 3260675) (lf 945863679390810148) (lf 3260675) (lf 3260675))) (node (node (lf 684626317392527492) (lf 1117024662070427760) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11511308769138242289688) (lf 113254932676666) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 7852630117) (lf 1044909887320064008) (lf 7852630117) (lf 7852630117)) (node (lf 3375425) (lf 9002893914660080746552) (lf 3375425) (lf 3375425))) (node (node (lf 1677910035) (lf 8855364976076177129488) (lf 1677910035) (lf 1677910035)) (node (lf 129207314784459) (lf 1008926171620704346) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175194343) (lf 1098953083654602760) (lf 16175194343) (lf 16175194343)) (lf 3539313)) (node (node (lf 1237135) (lf 9150666008041444212760) (lf 1237135) (lf 1237135)) (node (lf 1089990970752647314) (lf 945860935041040404) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 136905775554793) (lf 990873288056274964) (lf 136905775554793) (lf 136905775554793)) (lf 89620399226904))) (node (node (node (lf 1204363) (lf 131954482479168) (lf 1204363) (lf 1204363)) (node (lf 63225878470707) (lf 1080977167783411752) (lf 63225878470707) (lf 63225878470707)) (node (lf 8389369885) (lf 1044942872669577284) (lf 8389369885) (lf 8389369885)) (node (lf 3440913) (lf 134148204101668) (lf 3440913) (lf 3440913))) (node (node (lf 9887797112474236461060) (lf 783705503086903312) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1564847) (lf 1117004865827602496) (lf 1564847) (lf 1564847)) (node (lf 6912794663) (lf 990866690986508296) (lf 6912794663) (lf 6912794663)) (node (lf 3293511) (lf 7748542345840383574084) (lf 3293511) (lf 3293511))) (node (node (lf 31338296188949) (lf 1080947480969052184) (lf 31338296188949) (lf 31338296188949)) (node (lf 59928551710733) (lf 860285394489851912) (lf 59928551710733) (lf 59928551710733)) (node (lf 2105585) (lf 127550328438796) (lf 2105585) (lf 2105585)) (lf 3408255)) (node (node (lf 15100813465) (lf 1008906378532012060) (lf 15100813465) (lf 15100813465)) (node (lf 7852499013) (lf 107764957872164) (lf 7852499013) (lf 7852499013)) (node (lf 8255135803) (lf 7748461254658811691028) (lf 8255135803) (lf 8255135803)) (lf 117660831105052))) (node (node (node (lf 10000343173) (lf 1117004870861127756) (lf 10000343173) (lf 10000343173)) (node (lf 16443187349) (lf 1008901980485582894) (lf 16443187349) (lf 16443187349)) (node (lf 1827023) (lf 1099000917913403462) (lf 1827023) (lf 1827023)) (node (lf 3178789) (lf 8560172046994641551398) (lf 3178789) (lf 3178789))) (node (node (lf 10035172900632860393480) (lf 1116971880478474256) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 15369609413) (lf 1117015860944044096) (lf 15369609413) (lf 15369609413)) (node (lf 108807751488355205487820840) (lf 945830694041763848) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3293529) (lf 8117513257211776352326) (lf 3293529) (lf 3293529))) (node (node (lf 828750302635262088) (lf 7527091320773662916632) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12322920488879339913230) (lf 1004423672310235144) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 2007157) (lf 1044936275599491084) (lf 2007157) (lf 2007157)) (lf 927848735286345744)) (node (node (lf 56628003282983) (lf 1117004865827602460) (lf 56628003282983) (lf 56628003282983)) (node (lf 712729) (lf 134148203995172) (lf 712729) (lf 712729)) (node (lf 1007711) (lf 8560235087493820203028) (lf 1007711) (lf 1007711)) (lf 112161125400616))) (node (node (node (lf 13355901063) (lf 1080981571400237142) (lf 13355901063) (lf 13355901063)) (node (lf 9076653869361651925142) (lf 927841584031465526) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1876163) (lf 1099000919389798492) (lf 1876163) (lf 1876163)) (node (lf 3326251) (lf 1098986069003108394) (lf 3326251) (lf 3326251))) (node (node (lf 10403094675) (lf 918813493921579024) (lf 10403094675) (lf 10403094675)) (node (lf 1630345) (lf 8855446073854818779212) (lf 1630345) (lf 1630345)) (node (lf 137454927306954) (lf 8117450172732132589576) (lf 137454927306954) (lf 137454927306954)) (lf 3260771)) (node (node (lf 10478164982626875817996) (lf 7600977376260437671960) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1843405) (lf 108864469516300) (lf 1843405) (lf 1843405)) (node (lf 16712130803) (lf 111057922768908) (lf 16712130803) (lf 16712130803)) (lf 89620398686232)) (node (node (lf 57728185999399) (lf 136347764326428) (lf 57728185999399) (lf 57728185999399)) (node (lf 138003542139091) (lf 1098983323579875366) (lf 138003542139091) (lf 138003542139091)) (node (lf 8658067569) (lf 91266713174052) (lf 8658067569) (lf 8658067569)) (lf 1116999921649516590)))) (node (node (node (node (lf 155659) (lf 113262784528448) (lf 155659) (lf 155659)) (node (lf 11142328850567594819598) (lf 117653516058664) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6241869853) (lf 105015709368376) (lf 6241869853) (lf 6241869853)) (node (lf 3326211) (lf 1098986069003108388) (lf 3326211) (lf 3326211))) (node (node (lf 2885902347) (lf 684626310076760080) (lf 2885902347) (lf 2885902347)) (node (lf 16711622809) (lf 136347495432250) (lf 16711622809) (lf 16711622809)) (node (lf 7852564517) (lf 666607514460258312) (lf 7852564517) (lf 7852564517)) (node (lf 3506497) (lf 909828287046959160) (lf 3506497) (lf 3506497))) (node (node (lf 5838921751) (lf 8265123208911926280208) (lf 5838921751) (lf 5838921751)) (node (lf 129207314768011) (lf 1117024657305698416) (lf 129207314768011) (lf 129207314768011)) (node (lf 8855513644349823500462) (lf 882786895388639244) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3424633)) (node (node (lf 1318945) (lf 4295295004) (lf 1318945) (lf 1318945)) (node (lf 958547) (lf 1004423673115541524) (lf 958547) (lf 958547)) (node (lf 141303956185273) (lf 747678904822841364) (lf 141303956185273) (lf 141303956185273)) (lf 95668450738204))) (node (node (node (lf 7158066364012550996100) (lf 136352529055808) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11289920813158002606098) (lf 1080981565829988392) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 123160135155916) (lf 1098986074036666436) (lf 123160135155916) (lf 123160135155916)) (node (lf 3277077) (lf 1098969576328478758) (lf 3277077) (lf 3277077))) (node (node (lf 3154255887) (lf 918813493921284112) (lf 3154255887) (lf 3154255887)) (node (lf 1441222253865320480) (lf 1008919572671742016) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16040911047) (lf 747672307753074696) (lf 16040911047) (lf 16040911047)) (node (lf 3244363) (lf 9002920942854914785348) (lf 3244363) (lf 3244363))) (node (node (lf 3825410057) (lf 83566776352792) (lf 3825410057) (lf 3825410057)) (node (lf 59929625468941) (lf 882780300131205128) (lf 59929625468941) (lf 59929625468941)) (node (lf 7852679219) (lf 828753594659684364) (lf 7852679219) (lf 7852679219)) (lf 100066497421366)) (node (node (lf 319523) (lf 113254932676636) (lf 319523) (lf 319523)) (node (lf 1761367) (lf 108858027065380) (lf 1761367) (lf 1761367)) (node (lf 68727732084845) (lf 7453367392674450538516) (lf 68727732084845) (lf 68727732084845)) (lf 131952334995484))) (node (node (node (lf 1006706695) (lf 1008919577168183374) (lf 1006706695) (lf 1006706695)) (node (lf 31339772796967) (lf 7896125293534955274286) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101304993) (lf 111063493083210) (lf 15101304993) (lf 15101304993)) (node (lf 3309861) (lf 909818391442309158) (lf 3309861) (lf 3309861))) (node (node (lf 1224996691971768328) (lf 7527055287578597376016) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 56630687948871) (lf 136347764326464) (lf 56630687948871) (lf 56630687948871)) (node (lf 13282196226605860028456) (lf 1098953083654062088) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3473755) (lf 990902975944425546) (lf 3473755) (lf 3473755))) (node (node (lf 3959660571) (lf 9150404799263056248856) (lf 3959660571) (lf 3959660571)) (node (lf 13893197967) (lf 74774039224328) (lf 13893197967) (lf 13893197967)) (node (lf 13724936103172250681444) (lf 909834881834975244) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 1008895936393117712)) (node (node (lf 88859811120682653817520134) (lf 1080977167783411740) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 991329) (lf 882810541465698342) (lf 991329) (lf 991329)) (node (lf 115457138689183988937637950) (lf 9003001981259928535060) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 10939760680))) (node (node (node (lf 22541129293831) (lf 117660831416406) (lf 22541129293831) (lf 22541129293831)) (node (lf 35737953558569) (lf 100063880151094) (lf 35737953558569) (lf 35737953558569)) (node (lf 1892547) (lf 1099005860212703327) (lf 1892547) (lf 1892547)) (node (lf 3506479) (lf 7231952437086679138354) (lf 3506479) (lf 3506479))) (node (node (lf 14161436819) (lf 1008885487811166224) (lf 14161436819) (lf 14161436819)) (node (lf 1908873) (lf 1080976069077368908) (lf 1908873) (lf 1908873)) (node (lf 68727060930637) (lf 7748542312855034740744) (lf 68727060930637) (lf 68727060930637)) (lf 3211625)) (node (node (lf 270351) (lf 9150503878454858579992) (lf 270351) (lf 270351)) (node (lf 1974497) (lf 127556167467020) (lf 1974497) (lf 1974497)) (node (lf 16577880279) (lf 115455969345548) (lf 16577880279) (lf 16577880279)) (lf 918841536568459288)) (node (node (lf 57727112224777) (lf 1008901980485435432) (lf 57727112224777) (lf 57727112224777)) (node (lf 138003542139035) (lf 122608700391466) (lf 138003542139035) (lf 138003542139035)) (node (lf 8658034785) (lf 127550328487972) (lf 8658034785) (lf 8658034785)) (lf 107214598045750)))) (node (node (node (node (lf 1138821) (lf 119859854393408) (lf 1138821) (lf 1138821)) (node (lf 131403384938639) (lf 8322023464) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510321741) (lf 909834883244310596) (lf 6510321741) (lf 6510321741)) (node (lf 3293449) (lf 1098989367538040868) (lf 3293449) (lf 3293449))) (node (node (lf 111061010333835) (lf 684626312492679184) (lf 111061010333835) (lf 111061010333835)) (node (lf 11585104751532957909018) (lf 1080976068271767610) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16443547845) (lf 9002677715489687502856) (lf 16443547845) (lf 16443547845)) (node (lf 3195205) (lf 9002956965054864048184) (lf 3195205) (lf 3195205))) (node (node (lf 14429659287) (lf 9150666003643397701648) (lf 14429659287) (lf 14429659287)) (node (lf 8634058123378647646346) (lf 74773166129160) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13577380161132323242088) (lf 81371108376588) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3219847)) (node (node (lf 6509830173) (lf 131948911853596) (lf 6509830173) (lf 6509830173)) (node (lf 5570600981) (lf 105013293449236) (lf 5570600981) (lf 5570600981)) (node (lf 1121531563521933496) (lf 9002758786880050085908) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 13086752796))) (node (node (node (lf 2483101701) (lf 927853686511222860) (lf 2483101701) (lf 2483101701)) (node (lf 1089971177395601554) (lf 1117015860944044072) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 15034196172) (lf 945864779774967878) (lf 15034196172) (lf 15034196172)) (node (lf 3391773) (lf 7231952430489609371686) (lf 3391773) (lf 3391773))) (node (node (lf 13892706443) (lf 1116971880478375952) (lf 13892706443) (lf 13892706443)) (node (lf 614467) (lf 1008923970718318656) (lf 614467) (lf 614467)) (node (lf 15503777959) (lf 7453232278088559411208) (lf 15503777959) (lf 15503777959)) (node (lf 3359055) (lf 8560280149878373056580) (lf 3359055) (lf 3359055))) (node (node (lf 88520954912905) (lf 1008889885857480728) (lf 88520954912905) (lf 88520954912905)) (node (lf 13758980293) (lf 1004411577682149384) (lf 13758980293) (lf 13758980293)) (node (lf 16577896691) (lf 91266713174028) (lf 16577896691) (lf 16577896691)) (lf 783715955024183312)) (node (node (lf 1466531) (lf 131948912050204) (lf 1466531) (lf 1466531)) (node (lf 135804116164807) (lf 115455096930340) (lf 135804116164807) (lf 135804116164807)) (node (lf 14020102025499227619420) (lf 882786898073387028) (lf 14020102025499227619420) (lf 14020102025499227619420)) (lf 10939760668))) (node (node (node (lf 2617434119) (lf 1117005968225271886) (lf 2617434119) (lf 2617434119)) (node (lf 93694038668630720082395158) (lf 8265069182209072152622) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 942181) (lf 1044957723190165586) (lf 942181) (lf 942181)) (node (lf 3309863) (lf 1044926380263669798) (lf 3309863) (lf 3309863))) (node (node (lf 1319057) (lf 819734301314039824) (lf 1319057) (lf 1319057)) (node (lf 12027736550504384708614) (lf 9150512914241415659596) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1117024664621465828) (lf 7453313342881852227592) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3408225) (lf 990907373990936658) (lf 3408225) (lf 3408225))) (node (node (lf 14698111123) (lf 1116976278525132824) (lf 14698111123) (lf 14698111123)) (node (lf 15101190349) (lf 81370235961356) (lf 15101190349) (lf 15101190349)) (node (lf 2023543) (lf 107759387836428) (lf 2023543) (lf 2023543)) (lf 1116982327450206224)) (node (node (lf 1035927981531652258) (lf 1117010363385823260) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1549304248956272664) (lf 909832139229970470) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 2105535) (lf 91262283989028) (lf 2105535) (lf 2105535)) (lf 95668450885678))) (node (node (node (lf 9740061023700435124228) (lf 1117012567442522202) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 66524279136297) (lf 8855355989767643299894) (lf 66524279136297) (lf 66524279136297)) (node (lf 1925283) (lf 666607512983797768) (lf 1925283) (lf 1925283)) (node (lf 3424567) (lf 9002956961756329164850) (lf 3424567) (lf 3424567))) (node (node (lf 1946329107) (lf 7600977371862391160848) (lf 1946329107) (lf 1946329107)) (node (lf 58829174317131) (lf 8855446074954330406990) (lf 58829174317131) (lf 58829174317131)) (node (lf 1957999) (lf 9002920909869565952008) (lf 1957999) (lf 1957999)) (lf 3244397)) (node (node (lf 1319063) (lf 9150512885654113337368) (lf 1319063) (lf 1319063)) (node (lf 1728595) (lf 134148203995148) (lf 1728595) (lf 1728595)) (node (lf 16577650871) (lf 1099005860212703244) (lf 16577650871) (lf 16577650871)) (lf 963877532842246168)) (node (node (lf 10920940888539839889416) (lf 918834384642424872) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 9224371956933029675210) (lf 882810542271004722) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8657838145) (lf 882806686598234148) (lf 8657838145) (lf 8657838145)) (lf 1080963977066709046)))) (node (node (node (node (lf 1138823) (lf 123158389325888) (lf 1138823) (lf 1138823)) (node (lf 1974417) (lf 1080976068271767592) (lf 1974417) (lf 1974417)) (node (lf 53332555702301) (lf 1004418178778546244) (lf 53332555702301) (lf 53332555702301)) (node (lf 3293453) (lf 120953527566372) (lf 3293453) (lf 3293453))) (node (node (lf 9887580933094851559428) (lf 8855121781696298680336) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 516155) (lf 963882476215304256) (lf 516155) (lf 516155)) (node (lf 7047274567) (lf 828737101985251336) (lf 7047274567) (lf 7047274567)) (node (lf 3162439) (lf 1098979471933669432) (lf 3162439) (lf 3162439))) (node (node (lf 14429642887) (lf 819738698689249304) (lf 14429642887) (lf 14429642887)) (node (lf 59928551710789) (lf 74773166325768) (lf 59928551710789) (lf 59928551710789)) (node (lf 1657395039200706664) (lf 101158828146700) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3506557)) (node (node (lf 4362346513) (lf 963865983540641820) (lf 4362346513) (lf 4362346513)) (node (lf 761877) (lf 122606686879780) (lf 761877) (lf 761877)) (node (lf 8389615707) (lf 7231925398996240449556) (lf 8389615707) (lf 8389615707)) (lf 112163272884252))) (node (node (node (lf 4630618117) (lf 1008918479804039244) (lf 4630618117) (lf 4630618117)) (node (lf 2007219) (lf 136347764326440) (lf 2007219) (lf 2007219)) (node (lf 778319) (lf 1044943972181205062) (lf 778319) (lf 778319)) (node (lf 3359007) (lf 8560118003799113007142) (lf 3359007) (lf 3359007))) (node (node (lf 1187857) (lf 918813493921382416) (lf 1187857) (lf 1187857)) (node (lf 1663171) (lf 1080983764853276736) (lf 1663171) (lf 1663171)) (node (lf 66528037642341) (lf 747672312182259720) (lf 66528037642341) (lf 66528037642341)) (node (lf 3539279) (lf 9003056050843736145988) (lf 3539279) (lf 3539279))) (node (node (lf 720660063086346376) (lf 783709902341521432) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 120960038027460) (lf 945830694914506760) (lf 120960038027460) (lf 120960038027460)) (node (lf 16577880275) (lf 1044932977064558604) (lf 16577880275) (lf 16577880275)) (lf 107212047908880)) (node (node (lf 10773348921001831055364) (lf 963882476215304220) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1108007568553853078) (lf 127556167467044) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1056879) (lf 7748542319452104507412) (lf 1056879) (lf 1056879)) (lf 4295295011))) (node (node (node (lf 11208302727) (lf 981902379597906006) (lf 11208302727) (lf 11208302727)) (node (lf 100617327796375) (lf 1008901982364893230) (lf 100617327796375) (lf 100617327796375)) (node (lf 106994141370981130044981282) (lf 1044957723861254236) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162411) (lf 882806686598234154) (lf 3162411) (lf 3162411))) (node (node (lf 5570207763) (lf 819734305340571664) (lf 5570207763) (lf 5570207763)) (node (lf 14430036103) (lf 9150548943038434689100) (lf 14430036103) (lf 14430036103)) (node (lf 7315742763) (lf 828737105475076104) (lf 7315742763) (lf 7315742763)) (node (lf 3539297) (lf 1044956067077619804) (lf 3539297) (lf 3539297))) (node (node (lf 18143888187405) (lf 1008889885857677336) (lf 18143888187405) (lf 18143888187405)) (node (lf 1974479) (lf 105015306240012) (lf 1974479) (lf 1974479)) (node (lf 7986798679) (lf 108858899480588) (lf 7986798679) (lf 7986798679)) (lf 107212584484888)) (node (node (lf 31338833174565) (lf 1080987063388209180) (lf 31338833174565) (lf 31338833174565)) (node (lf 104576584825608357357961290) (lf 1004423674323501094) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2023615) (lf 891803990382395428) (lf 2023615) (lf 2023615)) (lf 981891932828155950))) (node (node (node (lf 84122371432583) (lf 1117015863829921888) (lf 84122371432583) (lf 84122371432583)) (node (lf 66524816023577) (lf 9150593966940080570422) (lf 66524816023577) (lf 66524816023577)) (node (lf 7315726437) (lf 882780298318807048) (lf 7315726437) (lf 7315726437)) (node (lf 3391803) (lf 7748515317645549535288) (lf 3391803) (lf 3391803))) (node (node (lf 10268876947) (lf 9150503874056812068880) (lf 10268876947) (lf 10268876947)) (node (lf 99740291233316286277107722) (lf 8855446079352376918102) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7584210991) (lf 990866692060708872) (lf 7584210991) (lf 7584210991)) (lf 3441009)) (node (node (lf 1269911) (lf 963853891463200792) (lf 1269911) (lf 1269911)) (node (lf 120410953375891) (lf 882810540257738772) (lf 120410953375891) (lf 120410953375891)) (node (lf 66528306077753) (lf 828743699055018004) (lf 66528306077753) (lf 66528306077753)) (lf 1080953530968047640)) (node (node (lf 58827831894059) (lf 1116992771199516712) (lf 58827831894059) (lf 58827831894059)) (node (lf 9224371956382669815962) (lf 1044940128856637490) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162371) (lf 1044936275599491108) (lf 3162371) (lf 3162371)) (lf 10939269178))))) (node (node (node (node (node (lf 90117) (lf 112161125400640) (lf 90117) (lf 90117)) (node (lf 25841409253391) (lf 131948912001064) (lf 25841409253391) (lf 25841409253391)) (node (lf 53332555816989) (lf 891813887665029176) (lf 53332555816989) (lf 53332555816989)) (node (lf 3285391) (lf 990899676335603748) (lf 3285391) (lf 3285391))) (node (node (lf 1138699) (lf 131952335093872) (lf 1138699) (lf 1138699)) (node (lf 12416639129) (lf 117653516058682) (lf 12416639129) (lf 12416639129)) (node (lf 7315693637) (lf 74774038544392) (lf 7315693637) (lf 7315693637)) (node (lf 3408193) (lf 7748524324844804292664) (lf 3408193) (lf 3408193))) (node (node (lf 1677910023) (lf 927820696397660176) (lf 1677910023) (lf 1677910023)) (node (lf 129206375243915) (lf 9150666047623862812768) (lf 129206375243915) (lf 129206375243915)) (node (lf 16040943791) (lf 81366276538380) (lf 16040943791) (lf 16040943791)) (lf 3277173)) (node (node (lf 1564823) (lf 1080947481775046680) (lf 1564823) (lf 1564823)) (node (lf 8929206034056095482002) (lf 945837291984273428) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905775456441) (lf 1044916484390027284) (lf 136905775456441) (lf 136905775456441)) (lf 107212585271320))) (node (node (node (lf 1335435) (lf 136347495432227) (lf 1335435) (lf 1335435)) (node (lf 63225610002451) (lf 1117005965339246632) (lf 63225610002451) (lf 63225610002451)) (node (lf 68725718491165) (lf 1044957722250641476) (lf 68725718491165) (lf 68725718491165)) (node (lf 3457297) (lf 828753594659717158) (lf 3457297) (lf 3457297))) (node (node (lf 1171471) (lf 819734300642738192) (lf 1171471) (lf 1171471)) (node (lf 1441187619047669792) (lf 112158508154944) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 16040927463) (lf 1044909887320260616) (lf 16040927463) (lf 16040927463)) (node (lf 3342663) (lf 8117477227315245695044) (lf 3342663) (lf 3342663))) (node (node (lf 31337759285257) (lf 1116976278524887064) (lf 31337759285257) (lf 31337759285257)) (node (lf 59929625468997) (lf 860288693024784392) (lf 59929625468997) (lf 59929625468997)) (node (lf 1990771) (lf 7248052236) (lf 1990771) (lf 1990771)) (lf 3473791)) (node (node (lf 123156108083344) (lf 1116992771199516700) (lf 123156108083344) (lf 123156108083344)) (node (lf 6241689621) (lf 107758515421220) (lf 6241689621) (lf 6241689621)) (node (lf 16846315739) (lf 8560117993903508357140) (lf 16846315739) (lf 16846315739)) (lf 119859854393372))) (node (node (node (lf 13221666949) (lf 112161125793868) (lf 13221666949) (lf 13221666949)) (node (lf 2007189) (lf 1080959575597252654) (lf 2007189) (lf 2007189)) (node (lf 1843297) (lf 990902975072010314) (lf 1843297) (lf 1843297)) (node (lf 3195173) (lf 882796793678037030) (lf 3195173) (lf 3195173))) (node (node (lf 1224988445433233416) (lf 79173159026704) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 13758931077) (lf 123153624596544) (lf 13758931077) (lf 13758931077)) (node (lf 13282160193960349040680) (lf 990866690986557448) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3342681) (lf 9003002008747719229510) (lf 3342681) (lf 3342681))) (node (node (lf 1269787) (lf 7896026202248525037592) (lf 1269787) (lf 1269787)) (node (lf 100949364644899552838074382) (lf 1044940126038065160) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8121131123) (lf 101162317971468) (lf 8121131123) (lf 8121131123)) (lf 963859940119330832)) (node (node (lf 30239724199943) (lf 112158508154908) (lf 30239724199943) (lf 30239724199943)) (node (lf 8120967255) (lf 105014500868134) (lf 8120967255) (lf 8120967255)) (node (lf 974959) (lf 945837292856688660) (lf 974959) (lf 974959)) (lf 113260637044776))) (node (node (node (lf 13356032135) (lf 1117010366271782998) (lf 13356032135) (lf 13356032135)) (node (lf 9076653869361651826838) (lf 1008906378532094006) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1876131) (lf 127556167499880) (lf 1876131) (lf 1876131)) (node (lf 3359023) (lf 1044946171204288554) (lf 3359023) (lf 3359023))) (node (node (lf 14161191059) (lf 927820693310537744) (lf 14161191059) (lf 14161191059)) (node (lf 1908933) (lf 9150593979034708475980) (lf 1908933) (lf 1908933)) (node (lf 68727060930667) (lf 8560172030501967134728) (lf 68727060930667) (lf 68727060930667)) (lf 3309923)) (node (node (lf 10478164980977407000588) (lf 7896125281440327368728) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1974477) (lf 108858027065356) (lf 1974477) (lf 1974477)) (node (lf 16712130791) (lf 1098989367538040844) (lf 16712130791) (lf 16712130791)) (lf 89620398735384)) (node (node (lf 57727112241161) (lf 95661806960680) (lf 57727112241161) (lf 57727112241161)) (node (lf 121510733439131) (lf 1098969576328912934) (lf 121510733439131) (lf 121510733439131)) (node (lf 8658067553) (lf 1098969576328445988) (lf 8658067553) (lf 8658067553)) (lf 95668451377198)))) (node (node (node (node (lf 548883) (lf 117658683621440) (lf 548883) (lf 548883)) (node (lf 11745419407) (lf 123151745286184) (lf 11745419407) (lf 11745419407)) (node (lf 68725718605901) (lf 891820491177246788) (lf 68725718605901) (lf 68725718605901)) (node (lf 3350935) (lf 1044943972181000228) (lf 3350935) (lf 3350935))) (node (node (lf 5033517067) (lf 684626310882066448) (lf 5033517067) (lf 5033517067)) (node (lf 136351858475160) (lf 8322023482) (lf 136351858475160) (lf 136351858475160)) (node (lf 6778560549) (lf 6789068426640514777096) (lf 6778560549) (lf 6778560549)) (node (lf 3522881) (lf 9002920936257845018680) (lf 3522881) (lf 3522881))) (node (node (lf 10268893331) (lf 8855446040869469945872) (lf 10268893331) (lf 10268893331)) (node (lf 8634058124478226456770) (lf 107764958093380) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1974385) (lf 909808493555515404) (lf 1974385) (lf 1974385)) (lf 3449251)) (node (node (lf 2214830105) (lf 112155286634524) (lf 2214830105) (lf 2214830105)) (node (lf 679957) (lf 1044940126843371540) (lf 679957) (lf 679957)) (node (lf 1153058410315284712) (lf 6567788569145960087572) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 100066497314844))) (node (node (node (lf 1089541) (lf 10939760704) (lf 1089541) (lf 1089541)) (node (lf 11289920815357025861650) (lf 1117010363385823272) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 15034196186) (lf 1098986069003329604) (lf 15034196186) (lf 15034196186)) (node (lf 3293461) (lf 6789203551122010554406) (lf 3293461) (lf 3293461))) (node (node (lf 5301739535) (lf 963849490866077712) (lf 5301739535) (lf 5301739535)) (node (lf 1597507) (lf 1080977167783411776) (lf 1597507) (lf 1597507)) (node (lf 16040911015) (lf 6789149491433807593480) (lf 16040911015) (lf 16040911015)) (node (lf 3293515) (lf 8117513256112264724548) (lf 3293515) (lf 3293515))) (node (node (lf 84626873552489231146975240) (lf 83567179005976) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12249124504285601153092) (lf 1004410478170505224) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7986896947) (lf 882796790993436684) (lf 7986896947) (lf 7986896947)) (lf 10939293760)) (node (node (lf 352291) (lf 117653516058652) (lf 352291) (lf 352291)) (node (lf 5839151175) (lf 122608834625572) (lf 5839151175) (lf 5839151175)) (node (lf 70926889558125) (lf 7748515297854340235284) (lf 70926889558125) (lf 70926889558125)) (lf 131954482479132))) (node (node (node (lf 1543577607) (lf 1008919579315667022) (lf 1543577607) (lf 1543577607)) (node (lf 65424767508531) (lf 8265060175009817395246) (lf 65424767508531) (lf 65424767508531)) (node (lf 141302345474209) (lf 1099000918181838922) (lf 141302345474209) (lf 141302345474209)) (node (lf 3326245) (lf 9002956955159259398182) (lf 3326245) (lf 3326245))) (node (node (lf 9731956873) (lf 7895990169053459496976) (lf 9731956873) (lf 9731956873)) (node (lf 12027736550504854511682) (lf 7896134317226884448332) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16712016103) (lf 6789203534629336137736) (lf 16712016103) (lf 16712016103)) (node (lf 3490139) (lf 1044946171472969802) (lf 3490139) (lf 3490139))) (node (node (lf 6107144219) (lf 819738703387082776) (lf 6107144219) (lf 6107144219)) (node (lf 16040714439) (lf 1098983321566609416) (lf 16040714439) (lf 16040714439)) (node (lf 16712114419) (lf 945863679390810124) (lf 16712114419) (lf 16712114419)) (lf 1008913528579162128)) (node (node (lf 100617059360903) (lf 1117005965339246620) (lf 100617059360903) (lf 100617059360903)) (node (lf 794649) (lf 882796792805621798) (lf 794649) (lf 794649)) (node (lf 2105595) (lf 1044916484659019796) (lf 2105595) (lf 2105595)) (lf 8322048040))) (node (node (node (lf 22541666164743) (lf 1008926176385433690) (lf 22541666164743) (lf 22541666164743)) (node (lf 35737953558553) (lf 7600977392753112088630) (lf 35737953558553) (lf 35737953558553)) (node (lf 1892515) (lf 1099005867393450088) (lf 1892515) (lf 1892515)) (node (lf 3162419) (lf 7748515314347014651954) (lf 3162419) (lf 3162419))) (node (node (lf 7748434236364146507923) (lf 1080943082922835984) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 127556637982856) (lf 1117004866096398412) (lf 127556637982856) (lf 127556637982856)) (node (lf 13429788193594314408036) (lf 8117477194329896861704) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3309929)) (node (node (lf 221199) (lf 918817895189413912) (lf 221199) (lf 221199)) (node (lf 1843345) (lf 127550328922124) (lf 1843345) (lf 1843345)) (node (lf 16577880247) (lf 1044956066809085964) (lf 16577880247) (lf 16577880247)) (lf 927831143637172248)) (node (node (lf 57728185999369) (lf 1116988373152940072) (lf 57728185999369) (lf 57728185999369)) (node (lf 120410684874907) (lf 108864469516330) (lf 120410684874907) (lf 120410684874907)) (node (lf 8658034753) (lf 134148203560996) (lf 8658034753) (lf 8658034753)) (lf 918834390481076278)))) (node (node (node (node (lf 1204357) (lf 123151745286179) (lf 1204357) (lf 1204357)) (node (lf 1071961176664227982) (lf 927853678659469352) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8389402717) (lf 1004413780731969604) (lf 8389402717) (lf 8389402717)) (node (lf 3326217) (lf 990907372917112868) (lf 3326217) (lf 3326217))) (node (node (lf 15944059559947) (lf 7526956208386795044880) (lf 15944059559947) (lf 15944059559947)) (node (lf 11585104751532957843482) (lf 1008919572671742010) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 134155989721284) (lf 747672307484622856) (lf 134155989721284) (lf 134155989721284)) (node (lf 3227973) (lf 8560280143281303289912) (lf 3227973) (lf 3227973))) (node (node (lf 12282159251) (lf 1116971880747565072) (lf 12282159251) (lf 12282159251)) (node (lf 8634058124478159274122) (lf 860268901815189512) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1657386792662171752) (lf 1098959680723648524) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3375485)) (node (node (lf 2214797329) (lf 136347495235612) (lf 2214797329) (lf 2214797329)) (node (lf 7852417045) (lf 81371108990996) (lf 7852417045) (lf 7852417045)) (node (lf 1153058410315186360) (lf 882786895388819476) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 112155286593564))) (node (node (node (lf 4630585349) (lf 963882483530252364) (lf 4630585349) (lf 4630585349)) (node (lf 1515699) (lf 123153624596520) (lf 1515699) (lf 1515699)) (node (lf 794719) (lf 1004418178912763974) (lf 794719) (lf 794719)) (node (lf 3473693) (lf 7305739406784581795878) (lf 3473693) (lf 3473693))) (node (node (lf 11745222791) (lf 79173158928400) (lf 11745222791) (lf 11745222791)) (node (lf 680003) (lf 1080981565829988416) (lf 680003) (lf 680003)) (node (lf 1908841) (lf 7748380183268449107976) (lf 1908841) (lf 1908841)) (node (lf 3408207) (lf 990899677409542212) (lf 3408207) (lf 3408207))) (node (node (lf 101715094446217) (lf 1080947480969150488) (lf 101715094446217) (lf 101715094446217)) (node (lf 14832738507) (lf 909832137216704520) (lf 14832738507) (lf 14832738507)) (node (lf 16846332147) (lf 1098969576328445964) (lf 16846332147) (lf 16846332147)) (lf 783705504496336912)) (node (node (lf 1315073083908046852) (lf 136347495432220) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 1108007568553951430) (lf 122609640030244) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 14020102025499227553884) (lf 9002893894868871446548) (lf 14020102025499227553884) (lf 14020102025499227553884)) (lf 13087244316))) (node (node (node (lf 4765048839) (lf 1117005970372755534) (lf 4765048839) (lf 4765048839)) (node (lf 93696104730989123407757334) (lf 927837189072076846) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 876647) (lf 115461539594322) (lf 876647) (lf 876647)) (node (lf 3326247) (lf 9003056034351061729318) (lf 3326247) (lf 3326247))) (node (node (lf 1204243) (lf 7527091316375616405520) (lf 1204243) (lf 1204243)) (node (lf 98531217821735768159698950) (lf 927853681746493516) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925227) (lf 7748461248061741924360) (lf 1925227) (lf 1925227)) (node (lf 3473761) (lf 9003002015344788996178) (lf 3473761) (lf 3473761))) (node (node (lf 14698111115) (lf 918817891968090136) (lf 14698111115) (lf 14698111115)) (node (lf 16174932173) (lf 12818087948) (lf 16174932173) (lf 16174932173)) (node (lf 8121147479) (lf 1098986069003108364) (lf 8121147479) (lf 8121147479)) (lf 89619862355984)) (node (node (lf 1035923583015338118) (lf 117656066375708) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1794139) (lf 945860936248999974) (lf 1794139) (lf 1794139)) (node (lf 2056439) (lf 801731996492808228) (lf 2056439) (lf 2056439)) (lf 107214061174830))) (node (node (node (lf 9740061028098481635332) (lf 119859854671962) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 66524279136281) (lf 9150503894947532996662) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990851) (lf 74769206706184) (lf 1990851) (lf 1990851)) (node (lf 3506487) (lf 1044932977333436466) (lf 3506487) (lf 3506487))) (node (node (lf 15944596496389) (lf 7896125277042280857616) (lf 15944596496389) (lf 15944596496389)) (node (lf 58829174300683) (lf 9150593980134220103758) (lf 58829174300683) (lf 58829174300683)) (node (lf 7584211051) (lf 8117513223126915891208) (lf 7584211051) (lf 7584211051)) (lf 3285391)) (node (node (lf 1319055) (lf 8265105198911463276568) (lf 1319055) (lf 1319055)) (node (lf 6107619411) (lf 105013292859412) (lf 6107619411) (lf 6107619411)) (node (lf 9150697582724241866934) (lf 134148204101644) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 981891931351760920)) (node (node (lf 10920940896786378440712) (lf 927841584031383592) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 8191345281055680184474) (lf 1004410480989077554) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17249018097) (lf 891813885987192868) (lf 17249018097) (lf 17249018097)) (lf 1116992774085738550)))) (node (node (node (node (lf 1204359) (lf 131948912050211) (lf 1204359) (lf 1204359)) (node (lf 16107552912) (lf 1117004865827602472) (lf 16107552912) (lf 16107552912)) (node (lf 68725987057693) (lf 990899676537126980) (lf 68725987057693) (lf 68725987057693)) (node (lf 3326221) (lf 1098999263142838308) (lf 3326221) (lf 3326221))) (node (node (lf 9887797105876965343236) (lf 9150269686876188377104) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 516151) (lf 981896874993221696) (lf 516151) (lf 516151)) (node (lf 7047274535) (lf 882780298319003656) (lf 7047274535) (lf 7047274535)) (node (lf 3211591) (lf 7453376426261984362564) (lf 3211591) (lf 3211591))) (node (node (lf 14429905047) (lf 83567178907672) (lf 14429905047) (lf 14429905047)) (node (lf 42336231399437) (lf 860278797419986952) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194345) (lf 107756703219724) (lf 16175194345) (lf 16175194345)) (lf 3539325)) (node (node (lf 6509830161) (lf 1116988373152940060) (lf 6509830161) (lf 6509830161)) (node (lf 958533) (lf 12818137124) (lf 958533) (lf 958533)) (node (lf 8389615675) (lf 7748434233061047418900) (lf 8389615675) (lf 8389615675)) (lf 113260637044764))) (node (node (node (lf 2483200005) (lf 1080976071694614604) (lf 2483200005) (lf 2483200005)) (node (lf 16443138197) (lf 95661807058990) (lf 16443138197) (lf 16443138197)) (node (lf 1843423) (lf 108864469827654) (lf 1843423) (lf 1843423)) (node (lf 3473695) (lf 828753598149492774) (lf 3473695) (lf 3473695))) (node (node (lf 9346855575561) (lf 927820693310341136) (lf 9346855575561) (lf 9346855575561)) (node (lf 1728707) (lf 1117012562409111616) (lf 1728707) (lf 1728707)) (node (lf 62129454227497) (lf 9002758780282980319240) (lf 62129454227497) (lf 62129454227497)) (node (lf 3162451) (lf 1098986069003436100) (lf 3162451) (lf 3162451))) (node (node (lf 828750302635278484) (lf 783709906368053272) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1695823) (lf 1004418174752014344) (lf 1695823) (lf 1695823)) (node (lf 16846315731) (lf 882806686598234124) (lf 16846315731) (lf 16846315731)) (lf 918823943845543952)) (node (node (lf 1315106069256880132) (lf 981896874993221660) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 9076798001593970114710) (lf 12818677796) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1056863) (lf 8560199058696801173524) (lf 1056863) (lf 1056863)) (lf 10939269160))) (node (node (node (lf 11208351879) (lf 1008923975214694486) (lf 11208351879) (lf 11208351879)) (node (lf 135801968320663) (lf 100059853570102) (lf 135801968320663) (lf 135801968320663)) (node (lf 1892581) (lf 120959097733212) (lf 1892581) (lf 1892581)) (node (lf 3244331) (lf 1044936275599491114) (lf 3244331) (lf 3244331))) (node (node (lf 3422740499) (lf 79169132642320) (lf 3422740499) (lf 3422740499)) (node (lf 8486466157489704943750) (lf 963882478765523020) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7181262891) (lf 9002839845076273135624) (lf 7181262891) (lf 7181262891)) (node (lf 3162467) (lf 9003056064037875679324) (lf 3162467) (lf 3162467))) (node (node (lf 51129237020685) (lf 1080947480969347096) (lf 51129237020685) (lf 51129237020685)) (node (lf 1695889) (lf 105015708942348) (lf 1695889) (lf 1695889)) (node (lf 7986798647) (lf 945866977925742604) (lf 7986798647) (lf 7986798647)) (lf 783715955561054232)) (node (node (lf 22542605918217) (lf 1117015860944044060) (lf 22542605918217) (lf 22542605918217)) (node (lf 104576584825608357357961242) (lf 1044940128051331110) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445859000902036996286) (lf 909818389160312868) (lf 9445859000902036996286) (lf 9445859000902036996286)) (lf 1008913530592428078))) (node (node (node (lf 10268778631) (lf 1117015865977405536) (lf 10268778631) (lf 10268778631)) (node (lf 66524279021593) (lf 1008906380411404342) (lf 66524279021593) (lf 66524279021593)) (node (lf 7852597349) (lf 909801896485683208) (lf 7852597349) (lf 7852597349)) (node (lf 3506491) (lf 8117450199120411656248) (lf 3506491) (lf 3506491))) (node (node (lf 10268876933) (lf 918813497142902800) (lf 10268876933) (lf 10268876933)) (node (lf 120410416455883) (lf 9150593984532266614870) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449927727) (lf 9003001974662858768392) (lf 7449927727) (lf 7449927727)) (lf 3457393)) (node (node (lf 1269903) (lf 8855446045267516456984) (lf 1269903) (lf 1269903)) (node (lf 1089990970954113218) (lf 882786897200971796) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8121131065) (lf 882786895388770324) (lf 8121131065) (lf 8121131065)) (lf 1080971123154092056)) (node (node (lf 10994736881380318601250) (lf 100063880069160) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1810525) (lf 105015306715186) (lf 1810525) (lf 1810525)) (node (lf 3187075) (lf 101162317971492) (lf 3187075) (lf 3187075)) (lf 13086752826))))) (node (node (node (node (node (lf 90119) (lf 112163272884288) (lf 90119) (lf 90119)) (node (lf 61026049810471) (lf 112155286831144) (lf 61026049810471) (lf 61026049810471)) (node (lf 6241869901) (lf 1004423675531460664) (lf 6241869901) (lf 6241869901)) (node (lf 3293443) (lf 1044942872669356068) (lf 3293443) (lf 3293443))) (node (node (lf 2885787659) (lf 136350381604984) (lf 2885787659) (lf 2885787659)) (node (lf 16711622839) (lf 123151745286202) (lf 16711622839) (lf 16711622839)) (node (lf 7315693605) (lf 1098953083653816328) (lf 7315693605) (lf 7315693605)) (node (lf 3440961) (lf 8117477220718175928376) (lf 3440961) (lf 3440961))) (node (node (lf 3691192343) (lf 8265105194513416765456) (lf 3691192343) (lf 3691192343)) (node (lf 129207314800843) (lf 1080987064193646688) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911023) (lf 747678904554258444) (lf 16040911023) (lf 16040911023)) (lf 3252619)) (node (node (lf 1826967) (lf 1116976278794076184) (lf 1826967) (lf 1826967)) (node (lf 761939) (lf 1004418175557320724) (lf 761939) (lf 761939)) (node (lf 141303956283625) (lf 81371108507668) (lf 141303956283625) (lf 141303956283625)) (lf 10939072540))) (node (node (node (lf 1597579) (lf 136350381572160) (lf 1597579) (lf 1597579)) (node (lf 63225878437907) (lf 113258019799080) (lf 63225878437907) (lf 63225878437907)) (node (lf 123709890977997) (lf 107764958199876) (lf 123709890977997) (lf 123709890977997)) (node (lf 3490065) (lf 882796790993469478) (lf 3490065) (lf 3490065))) (node (node (lf 1140973579) (lf 79168729743376) (lf 1140973579) (lf 1140973579)) (node (lf 1441222253865320504) (lf 963883575726948416) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 16577798375) (lf 74774038741000) (lf 16577798375) (lf 16577798375)) (node (lf 3162443) (lf 8560199085085080240196) (lf 3162443) (lf 3162443))) (node (node (lf 1677893641) (lf 83571205439512) (lf 1677893641) (lf 1677893641)) (node (lf 51132458639373) (lf 828737104602660872) (lf 51132458639373) (lf 51132458639373)) (node (lf 7986913395) (lf 134148203511820) (lf 7986913395) (lf 7986913395)) (lf 3506559)) (node (node (lf 1335331) (lf 123151745237020) (lf 1335331) (lf 1335331)) (node (lf 7852498965) (lf 122608700391460) (lf 7852498965) (lf 7852498965)) (node (lf 16846250203) (lf 828743702544842772) (lf 16846250203) (lf 16846250203)) (lf 123156241842204))) (node (node (node (lf 107762072748165) (lf 112163273277516) (lf 107762072748165) (lf 107762072748165)) (node (lf 134152768077972) (lf 1116988373153087534) (lf 134152768077972) (lf 134152768077972)) (node (lf 12987084341976450695200) (lf 1004423676739420234) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3227941) (lf 9002893904764476096550) (lf 3227941) (lf 3227941))) (node (node (lf 1224996691971784716) (lf 783705503892357136) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1026932878448541828) (lf 1117024657037197376) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13282196222757368004648) (lf 1044909887320309768) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3359067) (lf 1044943972449714246) (lf 3359067) (lf 3359067))) (node (node (lf 1946378259) (lf 8264961083723387158552) (lf 1946378259) (lf 1946378259)) (node (lf 13893198023) (lf 1044909887320743944) (lf 13893198023) (lf 13893198023)) (node (lf 8389566579) (lf 1098979471933243404) (lf 8389566579) (lf 8389566579)) (lf 963877532305375248)) (node (node (lf 88859811120685952419553314) (lf 963883575726948380) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 6510272537) (lf 860285396503117862) (lf 6510272537) (lf 6510272537)) (node (lf 974911) (lf 9002956945263654748180) (lf 974911) (lf 974911)) (lf 123156241842216))) (node (node (node (lf 1122313) (lf 1117010368419266646) (lf 1122313) (lf 1122313)) (node (lf 9076653868811560468630) (lf 1080963973643763766) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925351) (lf 127550597431391) (lf 1925351) (lf 1925351)) (node (lf 3408175) (lf 1044956066809085994) (lf 3408175) (lf 3408175))) (node (node (lf 14161207443) (lf 963849490866372624) (lf 14161207443) (lf 14161207443)) (node (lf 1613961) (lf 1008918475039309900) (lf 1613961) (lf 1613961)) (node (lf 62129722712141) (lf 882780301003620360) (lf 62129722712141) (lf 62129722712141)) (lf 3342691)) (node (node (lf 10478164982626875768844) (lf 8265060162915189489688) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1679505) (lf 122610311200780) (lf 1679505) (lf 1679505)) (node (lf 16712130775) (lf 990907372917112844) (lf 16712130775) (lf 16712130775)) (lf 107212584779800)) (node (node (lf 31338833158153) (lf 918829986595848232) (lf 31338833158153) (lf 31338833158153)) (node (lf 138003542139083) (lf 1099000915765919782) (lf 138003542139083) (lf 138003542139083)) (node (lf 8658067521) (lf 101158828195876) (lf 8658067521) (lf 8658067521)) (lf 100066497347638)))) (node (node (node (node (lf 77978150488493595035746308) (lf 117660831105088) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16040452263) (lf 131948912050216) (lf 16040452263) (lf 16040452263)) (node (lf 51133398229021) (lf 891820484734795844) (lf 51133398229021) (lf 51133398229021)) (node (lf 3178761) (lf 1044946171204288548) (lf 3178761) (lf 3178761))) (node (node (lf 13624270987) (lf 6420151563962208682000) (lf 13624270987) (lf 13624270987)) (node (lf 32439015923739) (lf 927853678659469370) (lf 32439015923739) (lf 32439015923739)) (node (lf 16443580645) (lf 7231790284410349322248) (lf 16443580645) (lf 16443580645)) (node (lf 3547567) (lf 8117513249515194957880) (lf 3547567) (lf 3547567))) (node (node (lf 10268893319) (lf 9150593946049359642640) (lf 10268893319) (lf 10268893319)) (node (lf 8043708269824413548682) (lf 127556167467103) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129856946281) (lf 990873288056143884) (lf 62129856946281) (lf 62129856946281)) (lf 3539321)) (node (node (lf 2214830097) (lf 113254932480028) (lf 2214830097) (lf 2214830097)) (node (lf 6241804357) (lf 1044916484390510612) (lf 6241804357) (lf 6241804357)) (node (lf 9445854497302812360888) (lf 7231871355800711905300) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 10939219996))) (node (node (node (lf 872488965) (lf 13087244352) (lf 872488965) (lf 872488965)) (node (lf 12282388627) (lf 117656066375720) (lf 12282388627) (lf 12282388627)) (node (lf 123160135155916) (lf 1099000917779185732) (lf 123160135155916) (lf 123160135155916)) (node (lf 3408153) (lf 801732000385220646) (lf 3408153) (lf 3408153))) (node (node (lf 5301985295) (lf 1008885487810871312) (lf 5301985295) (lf 5301985295)) (node (lf 565315) (lf 1117005965339246656) (lf 565315) (lf 565315)) (node (lf 16577781959) (lf 7231871349203642138632) (lf 16577781959) (lf 16577781959)) (node (lf 3342667) (lf 945863681135755332) (lf 3342667) (lf 3342667))) (node (node (lf 84122774184073) (lf 918817891967893528) (lf 84122774184073) (lf 84122774184073)) (node (lf 12249052438445024641036) (lf 891817738707189768) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 8255332403) (lf 909818389160312844) (lf 8255332403) (lf 8255332403)) (lf 89619861569552)) (node (node (lf 417827) (lf 119852807749660) (lf 417827) (lf 417827)) (node (lf 7986667591) (lf 111063492804644) (lf 7986667591) (lf 7986667591)) (node (lf 68727329366109) (lf 8117450179329202356244) (lf 68727329366109) (lf 68727329366109)) (lf 136350381572124))) (node (node (node (lf 2617319431) (lf 1080977171206242382) (lf 2617319431) (lf 2617319431)) (node (lf 65424633258023) (lf 8855355985369596788782) (lf 65424633258023) (lf 65424633258023)) (node (lf 1153045214564941984) (lf 1004423677276291154) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3162407) (lf 8560280133385698639910) (lf 3162407) (lf 3162407))) (node (node (lf 1187983) (lf 9150368766067990708240) (lf 1187983) (lf 1187983)) (node (lf 12027664488512300269574) (lf 8265069198701746569292) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16712016101) (lf 7231952413996934955016) (lf 16712016101) (lf 16712016101)) (node (lf 3318163) (lf 9003056054142271029322) (lf 3318163) (lf 3318163))) (node (node (lf 3959644179) (lf 83567179153432) (lf 3959644179) (lf 3959644179)) (node (lf 8781650092016033906830) (lf 1098953083654496264) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712114405) (lf 990899676335603724) (lf 16712114405) (lf 16712114405)) (lf 1080953530431176720)) (node (node (lf 127005875364007) (lf 113258019799068) (lf 127005875364007) (lf 127005875364007)) (node (lf 991257) (lf 1004410480183771174) (lf 991257) (lf 991257)) (node (lf 2105591) (lf 9003056024455457079316) (lf 2105591) (lf 2105591)) (lf 819750800632234030))) (node (node (node (lf 22541666230281) (lf 1080983768276009050) (lf 22541666230281) (lf 22541666230281)) (node (lf 66524816023607) (lf 7896125297933001785398) (lf 66524816023607) (lf 66524816023607)) (node (lf 1990891) (lf 134148204101727) (lf 1990891) (lf 1990891)) (node (lf 3195187) (lf 9002893911361545863218) (lf 3195187) (lf 3195187))) (node (node (lf 1220629) (lf 1116971880478670864) (lf 1220629) (lf 1220629)) (node (lf 1663051) (lf 8265105228598277226574) (lf 1663051) (lf 1663051)) (node (lf 13429734148749317144652) (lf 8560199052099731406856) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3342697)) (node (node (lf 86441664369572614215221262) (lf 7896134288639582126104) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1974417) (lf 7248535564) (lf 1974417) (lf 1974417)) (node (lf 16577781975) (lf 120953527566348) (lf 16577781975) (lf 16577781975)) (lf 927848735823216664)) (node (node (lf 10920724715757726105608) (lf 100059450884136) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 138003407855771) (lf 122610311200810) (lf 138003407855771) (lf 138003407855771)) (node (lf 8657969249) (lf 828760191729549348) (lf 8657969249) (lf 8657969249)) (lf 918841538581725238)))) (node (node (node (node (lf 1335429) (lf 123156241842240) (lf 1335429) (lf 1335429)) (node (lf 1433745) (lf 963882476215304232) (lf 1433745) (lf 1433745)) (node (lf 6510321693) (lf 945863686705791044) (lf 6510321693) (lf 6510321693)) (node (lf 3178765) (lf 1098993765584617508) (lf 3178765) (lf 3178765))) (node (node (lf 15944059559941) (lf 7895891089861657165840) (lf 15944059559941) (lf 15944059559941)) (node (lf 1564735) (lf 1080987063388209210) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 74769609555976) (lf 1892455) (lf 1892455)) (node (lf 3293509) (lf 990893080339775544) (lf 3293509) (lf 3293509))) (node (node (lf 14429642899) (lf 83565568294936) (lf 14429642899) (lf 14429642899)) (node (lf 1679437) (lf 666607518017028104) (lf 1679437) (lf 1679437)) (node (lf 1657395039200723052) (lf 91262015537164) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3391869)) (node (node (lf 4362346521) (lf 8321826844) (lf 4362346521) (lf 4362346521)) (node (lf 761925) (lf 1099000914557960212) (lf 761925) (lf 761925)) (node (lf 1153058410180968632) (lf 1044916484390076436) (lf 1153058410180968632) (lf 1153058410180968632)) (lf 112161125400604))) (node (node (node (lf 1409392645) (lf 981896882039767116) (lf 1409392645) (lf 1409392645)) (node (lf 12416606357) (lf 1117024657037197352) (lf 12416606357) (lf 12416606357)) (node (lf 778331) (lf 990900776048754758) (lf 778331) (lf 778331)) (node (lf 3490077) (lf 7453313359374526644262) (lf 3490077) (lf 3490077))) (node (node (lf 13892968591) (lf 819734300642836496) (lf 13892968591) (lf 13892968591)) (node (lf 1614019) (lf 1117010363385823296) (lf 1614019) (lf 1614019)) (node (lf 66528037642343) (lf 8117315064743311228936) (lf 66528037642343) (lf 66528037642343)) (node (lf 3457359) (lf 9003002007648207601732) (lf 3457359) (lf 3457359))) (node (node (lf 101715631349897) (lf 1116976278524985368) (lf 101715631349897) (lf 101715631349897)) (node (lf 121509793849541) (lf 909801897895477256) (lf 121509793849541) (lf 121509793849541)) (node (lf 16443662547) (lf 107756703268876) (lf 16443662547) (lf 16443662547)) (lf 819744752043212816)) (node (node (lf 1315106069458231330) (lf 8322023452) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 999917328870719638) (lf 120952655151140) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1056891) (lf 8560181044298291658772) (lf 1056891) (lf 1056891)) (lf 95668450738216))) (node (node (node (lf 9597689991) (lf 113260637421646) (lf 9597689991) (lf 9597689991)) (node (lf 101717107859607) (lf 8855446057362144362542) (lf 101717107859607) (lf 101717107859607)) (node (lf 942183) (lf 1099000918718709842) (lf 942183) (lf 942183)) (node (lf 3375401) (lf 1098969576329019430) (lf 3375401) (lf 3375401))) (node (node (lf 1543675923) (lf 8264961079325340647440) (lf 1543675923) (lf 1543675923)) (node (lf 14430101703) (lf 8265105227498765598796) (lf 14430101703) (lf 14430101703)) (node (lf 8255283307) (lf 8117396129536604045320) (lf 8255283307) (lf 8255283307)) (node (lf 3490145) (lf 9003056058540317540434) (lf 3490145) (lf 3490145))) (node (node (lf 119857170497674) (lf 927825091357048856) (lf 119857170497674) (lf 119857170497674)) (node (lf 13893214353) (lf 6375637004) (lf 13893214353) (lf 13893214353)) (node (lf 8121147447) (lf 909835981346619404) (lf 8121147447) (lf 8121147447)) (lf 107212048400400)) (node (node (lf 1035927981061849222) (lf 1008926169741606940) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 67626206978123) (lf 1004418176765280294) (lf 67626206978123) (lf 67626206978123)) (node (lf 2056431) (lf 828753594659684388) (lf 2056431) (lf 2056431)) (lf 918841538044854318))) (node (node (node (lf 9740061028098951421958) (lf 1080987066810892384) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 35737953443865) (lf 8265069186607118663734) (lf 35737953443865) (lf 35737953443865)) (node (lf 1990819) (lf 747672307484426248) (lf 1990819) (lf 1990819)) (node (lf 3277113) (lf 7305793459875714990136) (lf 3277113) (lf 3277113))) (node (node (lf 1946361877) (lf 8265060158517142978576) (lf 1946361877) (lf 1946361877)) (node (lf 99739700883462732043010058) (lf 1008919574550937678) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584211047) (lf 9002956938666584981512) (lf 7584211047) (lf 7584211047)) (lf 3375473)) (node (node (lf 1564833) (lf 8855401009271242670104) (lf 1564833) (lf 1564833)) (node (lf 102158438020456222074355730) (lf 81370236092436) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2039929) (lf 747678904554389524) (lf 2039929) (lf 2039929)) (lf 1008895936929988632)) (node (node (lf 10920940896786378424328) (lf 1008906378532012072) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 9224371956933029675162) (lf 891817741525762098) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249018081) (lf 945857082320945188) (lf 17249018081) (lf 17249018081)) (lf 1116999922186387510)))) (node (node (node (node (lf 1335431) (lf 131952334995520) (lf 1335431) (lf 1335431)) (node (lf 1466419) (lf 112158508154920) (lf 1466419) (lf 1466419)) (node (lf 8389369933) (lf 1004423676336767044) (lf 8389369933) (lf 8389369933)) (node (lf 3375377) (lf 127550597431332) (lf 3375377) (lf 3375377))) (node (node (lf 9887797112474236461066) (lf 684626316519211024) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 516143) (lf 1008918473160097856) (lf 516143) (lf 516143)) (node (lf 7986798663) (lf 891787497707962376) (lf 7986798663) (lf 7986798663)) (node (lf 3227975) (lf 8560181070686570725444) (lf 3227975) (lf 3227975))) (node (node (lf 7896026202252887867526) (lf 918817891967795224) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 59929625469003) (lf 1004393985495842824) (lf 59929625469003) (lf 59929625469003)) (node (lf 17248952553) (lf 111055640756236) (lf 17248952553) (lf 17248952553)) (lf 3359103)) (node (node (lf 6510092321) (lf 100059853537308) (lf 6510092321) (lf 6510092321)) (node (lf 565269) (lf 105015306240036) (lf 565269) (lf 565269)) (node (lf 8255332443) (lf 7231952420594004721684) (lf 8255332443) (lf 8255332443)) (lf 113262784528412))) (node (node (node (lf 4630683653) (lf 1080976073842098252) (lf 4630683653) (lf 4630683653)) (node (lf 1515669) (lf 918829986595995694) (lf 1515669) (lf 1515669)) (node (lf 1827035) (lf 108858899685446) (lf 1827035) (lf 1827035)) (node (lf 3490079) (lf 9002839861568947552294) (lf 3490079) (lf 3490079))) (node (node (lf 18143082815497) (lf 1008885487810969616) (lf 18143082815497) (lf 18143082815497)) (node (lf 1613893) (lf 119855089664064) (lf 1613893) (lf 1613893)) (node (lf 66528037642281) (lf 828737101985300488) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227993) (lf 8560199086184591867974) (lf 3227993) (lf 3227993))) (node (node (lf 828746454143238280) (lf 819738698957897752) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12322920488879339946054) (lf 990896930509520904) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16309182643) (lf 909828284765110284) (lf 16309182643) (lf 16309182643)) (lf 918841536031588368)) (node (node (lf 1368103) (lf 1008918473160097820) (lf 1368103) (lf 1368103)) (node (lf 794711) (lf 7248535588) (lf 794711) (lf 794711)) (node (lf 1007735) (lf 909808495837659156) (lf 1007735) (lf 1007735)) (lf 4496818216))) (node (node (node (lf 13355835527) (lf 1008923977362178134) (lf 13355835527) (lf 13355835527)) (node (lf 7010591510958326464662) (lf 918834384642457654) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1925349) (lf 120953527591004) (lf 1925349) (lf 1925349)) (node (lf 3260715) (lf 1044942872669356074) (lf 3260715) (lf 3260715))) (node (node (lf 5570453523) (lf 918813493921529872) (lf 5570453523) (lf 5570453523)) (node (lf 1630405) (lf 8265123241897275113548) (lf 1630405) (lf 1630405)) (node (lf 16040943819) (lf 7453367386077380771848) (lf 16040943819) (lf 16040943819)) (node (lf 3195235) (lf 1098999263142969436) (lf 3195235) (lf 3195235))) (node (node (lf 85837127537679366701088780) (lf 1116976278525181976) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 15101190289) (lf 107764957872140) (lf 15101190289) (lf 15101190289)) (node (lf 7986667575) (lf 990902974870536204) (lf 7986667575) (lf 7986667575)) (lf 819744752580083736)) (node (node (lf 57727112241189) (lf 123153624596508) (lf 57727112241189) (lf 57727112241189)) (node (lf 104576584825608357357895706) (lf 1044926379995160614) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105473) (lf 990883183660941348) (lf 2105473) (lf 2105473)) (lf 1080959579020197934))) (node (node (node (lf 10268778629) (lf 123158389555296) (lf 10268778629) (lf 10268778629)) (node (lf 11511056563710617518104) (lf 9150666024534118629430) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 7047258181) (lf 945830694041518088) (lf 7047258181) (lf 7047258181)) (node (lf 3522875) (lf 8560172056890246201400) (lf 3522875) (lf 3522875))) (node (node (lf 83572884127876) (lf 7896134284241535614992) (lf 83572884127876) (lf 83572884127876)) (node (lf 129206509478091) (lf 1008923972597448790) (lf 129206509478091) (lf 129206509478091)) (node (lf 7449731119) (lf 1044909887589253128) (lf 7449731119) (lf 7449731119)) (lf 3482023)) (node (node (lf 1564827) (lf 9150593950447406153752) (lf 1564827) (lf 1564827)) (node (lf 981902380672499858) (lf 891794096455729172) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121032761) (lf 909808493555646484) (lf 8121032761) (lf 8121032761)) (lf 1116982327987077144)) (node (node (lf 10994736874783047434250) (lf 4295442472) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6510321755) (lf 1099000916571226162) (lf 6510321755) (lf 6510321755)) (node (lf 3195139) (lf 1098979471933243428) (lf 3195139) (lf 3195139)) (lf 112163272884282))))) (node (node (node (node (node (lf 155655) (lf 113260637044800) (lf 155655) (lf 155655)) (node (lf 11142328850567594852366) (lf 113254932676648) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8389369947) (lf 1044940129259290680) (lf 8389369947) (lf 8389369947)) (node (lf 3318163) (lf 107759387836452) (lf 3318163) (lf 3318163))) (node (node (lf 5033271307) (lf 136352529088632) (lf 5033271307) (lf 5033271307)) (node (lf 136901614297241) (lf 131948912050234) (lf 136901614297241) (lf 136901614297241)) (node (lf 7852564549) (lf 666607514057605128) (lf 7852564549) (lf 7852564549)) (node (lf 3473729) (lf 8560199078488010473528) (lf 3473729) (lf 3473729))) (node (node (lf 5838675991) (lf 9150548910053085855760) (lf 5838675991) (lf 5838675991)) (node (lf 129206509461643) (lf 1117015861212676192) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040714415) (lf 828743699054886924) (lf 16040714415) (lf 16040714415)) (lf 3277175)) (node (node (lf 8191210140627507527822) (lf 100059182333980) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 680005) (lf 990873288258060308) (lf 680005) (lf 680005)) (node (lf 136905641238713) (lf 1098959680723779604) (lf 136905641238713) (lf 136905641238713)) (lf 4496621596))) (node (node (node (lf 1597587) (lf 136347495456832) (lf 1597587) (lf 1597587)) (node (lf 11289668611578869858322) (lf 1008923970718318632) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 123160135155916) (lf 107759388057668) (lf 123160135155916) (lf 123160135155916)) (node (lf 3522833) (lf 1044926379994726438) (lf 3522833) (lf 3522833))) (node (node (lf 1140973575) (lf 79169132396560) (lf 1140973575) (lf 1140973575)) (node (lf 11806492703664705568800) (lf 981897974504865856) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15638257831) (lf 1098953083654012936) (lf 15638257831) (lf 15638257831)) (node (lf 3195211) (lf 909834884116725828) (lf 3195211) (lf 3195211))) (node (node (lf 3825410069) (lf 819738698689347608) (lf 3825410069) (lf 3825410069)) (node (lf 59928551661581) (lf 882810539452432392) (lf 59928551661581) (lf 59928551661581)) (node (lf 7852679251) (lf 801731996492808204) (lf 7852679251) (lf 7852679251)) (lf 3539327)) (node (node (lf 303139) (lf 112155286831132) (lf 303139) (lf 303139)) (node (lf 7852302357) (lf 108864469516324) (lf 7852302357) (lf 7852302357)) (node (lf 138004951548122) (lf 9002839851673342902292) (lf 138004951548122) (lf 138004951548122)) (lf 123158389325852))) (node (node (node (lf 1105927) (lf 963883583041880142) (lf 1105927) (lf 1105927)) (node (lf 1499191) (lf 95665833639982) (lf 1499191) (lf 1499191)) (node (lf 17248821469) (lf 1044946171204460618) (lf 17248821469) (lf 17248821469)) (node (lf 3260709) (lf 8117459196424061763622) (lf 3260709) (lf 3260709))) (node (node (lf 1224996691971784712) (lf 783705504295010320) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1630279) (lf 131949717749824) (lf 1630279) (lf 1630279)) (node (lf 13282196226605860044840) (lf 74774038790152) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3391835) (lf 945866979670638666) (lf 3391835) (lf 3391835))) (node (node (lf 1946378251) (lf 8855256894083166552088) (lf 1946378251) (lf 1946378251)) (node (lf 16040714443) (lf 105012488142856) (lf 16040714443) (lf 16040714443)) (node (lf 8389599349) (lf 891820483057057804) (lf 8389599349) (lf 8389599349)) (lf 981891930814890000)) (node (node (lf 88859811084653856798556166) (lf 1008919572671741980) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8120885273) (lf 860288695038050342) (lf 8120885273) (lf 8120885273)) (node (lf 909407) (lf 990873289130475540) (lf 909407) (lf 909407)) (lf 131952334995496))) (node (node (node (lf 13745036271623) (lf 117658683932758) (lf 13745036271623) (lf 13745036271623)) (node (lf 1515577) (lf 1116992771199598646) (lf 1515577) (lf 1515577)) (node (lf 1990887) (lf 1099005865245966440) (lf 1990887) (lf 1990887)) (node (lf 3440943) (lf 1099005860212703274) (lf 3440943) (lf 3440943))) (node (node (lf 14161240211) (lf 981863889644290064) (lf 14161240211) (lf 14161240211)) (node (lf 15637979273) (lf 9150666036628746534988) (lf 15637979273) (lf 15637979273)) (node (lf 68727060930661) (lf 9002893888271801679880) (lf 68727060930661) (lf 68727060930661)) (lf 3178857)) (node (node (lf 270363) (lf 8855355973274968883224) (lf 270363) (lf 270363)) (node (lf 15101173905) (lf 127550328659980) (lf 15101173905) (lf 15101173905)) (node (lf 16712130743) (lf 1044950569250865164) (lf 16712130743) (lf 16712130743)) (lf 918823944382414872)) (node (node (lf 57728185999397) (lf 927837185984806952) (lf 57728185999397) (lf 57728185999397)) (node (lf 121510733373595) (lf 107764957872170) (lf 121510733373595) (lf 121510733373595)) (node (lf 8658034801) (lf 107756703268900) (lf 8658034801) (lf 8658034801)) (lf 100066497396790)))) (node (node (node (node (lf 1106053) (lf 119857706909760) (lf 1106053) (lf 1106053)) (node (lf 16040452239) (lf 136347495432232) (lf 16040452239) (lf 16040452239)) (node (lf 68725718605853) (lf 1004411581708681284) (lf 68725718605853) (lf 68725718605853)) (node (lf 3211529) (lf 111057922768932) (lf 3211529) (lf 3211529))) (node (node (lf 13624369291) (lf 684626312090026000) (lf 13624369291) (lf 13624369291)) (node (lf 67623924949035) (lf 1008918473160097850) (lf 67623924949035) (lf 67623924949035)) (node (lf 15638241477) (lf 666607518889443336) (lf 15638241477) (lf 15638241477)) (node (lf 3178821) (lf 8560235107285029503032) (lf 3178821) (lf 3178821))) (node (node (lf 12282175639) (lf 1008885489690476560) (lf 12282175639) (lf 12282175639)) (node (lf 8634004080183119200394) (lf 105012487356424) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 70926084186217) (lf 1044916484389896204) (lf 70926084186217) (lf 70926084186217)) (lf 3187075)) (node (node (lf 4362346525) (lf 123151745089564) (lf 4362346525) (lf 4362346525)) (node (lf 7852417093) (lf 1044957719029415956) (lf 7852417093) (lf 7852417093)) (node (lf 1153058410315284664) (lf 747678909252026388) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 10939269148))) (node (node (node (lf 1409359877) (lf 927853684363739212) (lf 1409359877) (lf 1409359877)) (node (lf 16308953267) (lf 1080987063388209192) (lf 16308953267) (lf 16308953267)) (node (lf 14832845004) (lf 909835982755938374) (lf 14832845004) (lf 14832845004)) (node (lf 3424537) (lf 9002812839971183280166) (lf 3424537) (lf 3424537))) (node (node (lf 11745222795) (lf 1080943082922541072) (lf 11745222795) (lf 11745222795)) (node (lf 581699) (lf 113258019799104) (lf 581699) (lf 581699)) (node (lf 16577781927) (lf 7305658325498614562824) (lf 16577781927) (lf 16577781927)) (node (lf 3490125) (lf 9002956971651933814852) (lf 3490125) (lf 3490125))) (node (node (lf 101715094462601) (lf 963853888912687128) (lf 101715094462601) (lf 101715094462601)) (node (lf 12249124504285601103884) (lf 891787499385962504) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7718199347) (lf 1044926379994693644) (lf 7718199347) (lf 7718199347)) (lf 89619861667856)) (node (node (lf 1368227) (lf 123151745286172) (lf 1368227) (lf 1368227)) (node (lf 5839052823) (lf 111057050353700) (lf 5839052823) (lf 5839052823)) (node (lf 114852675792889672658419804) (lf 8560172037099036901396) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 136352529055772))) (node (node (node (lf 4764803079) (lf 1080977173353726030) (lf 4764803079) (lf 4764803079)) (node (lf 65424633159703) (lf 9150503890549486485550) (lf 65424633159703) (lf 65424633159703)) (node (lf 843877) (lf 1044950569250971730) (lf 843877) (lf 843877)) (node (lf 3211559) (lf 9003001991155533185062) (lf 3211559) (lf 3211559))) (node (node (lf 1187977) (lf 783705508321542160) (lf 1187977) (lf 1187977)) (node (lf 12027736546106338197510) (lf 8855365009061525962828) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16712081641) (lf 7305739390291907379208) (lf 16712081641) (lf 16712081641)) (node (lf 3375457) (lf 1098989367538319434) (lf 3375457) (lf 3375457))) (node (node (lf 6107389979) (lf 918817891968040984) (lf 6107389979) (lf 6107389979)) (node (lf 1695949) (lf 105013292728332) (lf 1695949) (lf 1695949)) (node (lf 136355885498596) (lf 1044942872669356044) (lf 136355885498596) (lf 136355885498596)) (lf 1080971122617221136)) (node (node (lf 819750800901554310) (lf 1008923970718318620) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8120967193) (lf 891817740720455718) (lf 8120967193) (lf 8120967193)) (node (lf 2105583) (lf 1098959680724369428) (lf 2105583) (lf 2105583)) (lf 95668450836526))) (node (node (node (lf 9739988966106397196292) (lf 1080983770423492698) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 31339772715033) (lf 8265060179407863906358) (lf 31339772715033) (lf 31339772715033)) (node (lf 1925315) (lf 134155384815724) (lf 1925315) (lf 1925315)) (node (lf 3277107) (lf 8560199075189475590194) (lf 3277107) (lf 3277107))) (node (node (lf 15944596496403) (lf 79173159223312) (lf 15944596496403) (lf 15944596496403)) (node (lf 50033081294923) (lf 8265123242996786741326) (lf 50033081294923) (lf 50033081294923)) (node (lf 13429788191944845590604) (lf 909801898767892488) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3178861)) (node (node (lf 1319067) (lf 8265069170114444247064) (lf 1319067) (lf 1319067)) (node (lf 1080987069697327248) (lf 134153237331980) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 16577781943) (lf 127550597431308) (lf 16577781943) (lf 16577781943)) (lf 963859940656201752)) (node (node (lf 10920940896786378440740) (lf 100059853537320) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 138003407790235) (lf 127556167467050) (lf 138003407790235) (lf 138003407790235)) (node (lf 8657969217) (lf 1044932977064558628) (lf 8657969217) (lf 8657969217)) (lf 1008906383028650038)))) (node (node (node (node (lf 1597573) (lf 123151745310784) (lf 1597573) (lf 1597573)) (node (lf 1974447) (lf 1008918473160097832) (lf 1974447) (lf 1974447)) (node (lf 68725987057741) (lf 945863680263340100) (lf 68725987057741) (lf 68725987057741)) (node (lf 3244301) (lf 1044956066809085988) (lf 3244301) (lf 3244301))) (node (node (lf 42333143965709) (lf 8264825971336519286800) (lf 42333143965709) (lf 42333143965709)) (node (lf 532543) (lf 927853678659469376) (lf 532543) (lf 532543)) (node (lf 7986815079) (lf 801715503818375176) (lf 7986815079) (lf 7986815079)) (node (lf 3342661) (lf 1044936275868319800) (lf 3342661) (lf 3342661))) (node (node (lf 12282159239) (lf 783709901133414424) (lf 12282159239) (lf 12282159239)) (node (lf 51132458688581) (lf 105012487553032) (lf 51132458688581) (lf 51132458688581)) (node (lf 1657395039200723048) (lf 97859890610188) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3416479)) (node (node (lf 6509830169) (lf 95661806960668) (lf 6509830169) (lf 6509830169)) (node (lf 958557) (lf 105014500835364) (lf 958557) (lf 958557)) (node (lf 2056315) (lf 1098959680723828756) (lf 2056315) (lf 2056315)) (lf 112155286855708))) (node (node (node (lf 2483134469) (lf 1008918477656555596) (lf 2483134469) (lf 2483134469)) (node (lf 1466517) (lf 131949717749800) (lf 1466517) (lf 1466517)) (node (lf 778327) (lf 1004423676470984774) (lf 778327) (lf 778327)) (node (lf 3522845) (lf 8117396146029278461990) (lf 3522845) (lf 3522845))) (node (node (lf 7600842263877932630150) (lf 79169132494864) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1630403) (lf 117656066375744) (lf 1630403) (lf 1630403)) (node (lf 62129454243881) (lf 8560036922513145774088) (lf 62129454243881) (lf 62129454243881)) (node (lf 3490127) (lf 1044942872938086468) (lf 3490127) (lf 3490127))) (node (node (lf 6789122479188201341064) (lf 83571205537816) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 14832738501) (lf 945860934235734024) (lf 14832738501) (lf 14832738501)) (node (lf 16443662515) (lf 127550328487948) (lf 16443662515) (lf 16443662515)) (lf 89619861864464)) (node (node (lf 10773348921001831055364) (lf 927853678659469340) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1108007568553951382) (lf 122610311200804) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1056887) (lf 9002902902068126203924) (lf 1056887) (lf 1056887)) (lf 10939220008))) (node (node (node (lf 10134560903) (lf 113262784905294) (lf 10134560903) (lf 10134560903)) (node (lf 135802102669479) (lf 9150593962542034059310) (lf 135802102669479) (lf 135802102669479)) (node (lf 942147) (lf 1044956066809110620) (lf 942147) (lf 942147)) (node (lf 3424553) (lf 1044932977064558634) (lf 3424553) (lf 3424553))) (node (node (lf 3422724115) (lf 9150404794865009737744) (lf 3422724115) (lf 3422724115)) (node (lf 15503909063) (lf 8855401037858544992332) (lf 15503909063) (lf 15503909063)) (node (lf 7315742795) (lf 8560117987306438590472) (lf 7315742795) (lf 7315742795)) (node (lf 3514795) (lf 1098993765584830546) (lf 3514795) (lf 3514795))) (node (node (lf 15944730714125) (lf 963853888912883736) (lf 15944730714125) (lf 15944730714125)) (node (lf 1843407) (lf 105014500835340) (lf 1843407) (lf 1843407)) (node (lf 7986896983) (lf 1044943972181000204) (lf 7986896983) (lf 7986896983)) (lf 89620398440472)) (node (node (lf 8486322024707295297670) (lf 119855089664028) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51133398212635) (lf 990896932522786854) (lf 51133398212635) (lf 51133398212635)) (node (lf 2023663) (lf 882796790993436708) (lf 2023663) (lf 2023663)) (lf 927848737299611694))) (node (node (node (lf 9740061028098951421956) (lf 1080987068958376032) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 66524816023593) (lf 9150512902146787754038) (lf 66524816023593) (lf 66524816023593)) (node (lf 8929278100447367282850) (lf 828737101985054728) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359035) (lf 7453367412465659838520) (lf 3359035) (lf 3359035))) (node (node (lf 10182728842672787832836) (lf 8855355968876922372112) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 99740291179273090748661770) (lf 1117005965608026190) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584211023) (lf 8560280116893024223240) (lf 7584211023) (lf 7584211023)) (lf 3408241)) (node (node (lf 1826977) (lf 9150548914451132366872) (lf 1826977) (lf 1826977)) (node (lf 133605361377491) (lf 860278798225293332) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121131113) (lf 81366679322644) (lf 8121131113) (lf 8121131113)) (lf 1008913529116033048)) (node (node (lf 32438747488267) (lf 1080963973643681832) (lf 32438747488267) (lf 32438747488267)) (node (lf 9224371956933029609626) (lf 1004423675128807474) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141303889133792) (lf 990893079265738788) (lf 141303889133792) (lf 141303889133792)) (lf 100066497888310)))) (node (node (node (node (lf 1597575) (lf 131948912074816) (lf 1597575) (lf 1597575)) (node (lf 32439284424723) (lf 1008919572671741992) (lf 32439284424723) (lf 32439284424723)) (node (lf 6241755165) (lf 1044942878508122180) (lf 6241755165) (lf 6241755165)) (node (lf 3408145) (lf 1099005860212703268) (lf 3408145) (lf 3408145))) (node (node (lf 9887797112474035109892) (lf 79167521783824) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1564855) (lf 1080976068271767616) (lf 1564855) (lf 1564855)) (node (lf 7986798631) (lf 909801896485879816) (lf 7986798631) (lf 7986798631)) (node (lf 3260743) (lf 891820485607211076) (lf 3260743) (lf 3260743))) (node (node (lf 1253401) (lf 1008889885857382424) (lf 1253401) (lf 1253401)) (node (lf 51132458688525) (lf 105012487602184) (lf 51132458688525) (lf 51132458688525)) (node (lf 1974505) (lf 120952453365772) (lf 1974505) (lf 1974505)) (lf 3383707)) (node (node (lf 10805780625) (lf 918834384642424860) (lf 10805780625) (lf 10805780625)) (node (lf 958485) (lf 105015708942372) (lf 958485) (lf 958485)) (node (lf 8255332411) (lf 7305739396888977145876) (lf 8255332411) (lf 8255332411)) (lf 117658683621404))) (node (node (node (lf 4630814725) (lf 1117004868713644108) (lf 4630814725) (lf 4630814725)) (node (lf 2007225) (lf 927837185984954414) (lf 2007225) (lf 2007225)) (node (lf 1827031) (lf 1098987168514957382) (lf 1827031) (lf 1827031)) (node (lf 3522847) (lf 7453367402570055188518) (lf 3522847) (lf 3522847))) (node (node (lf 10035172900632860393480) (lf 1080943082922639376) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 11953940561512599404548) (lf 1080987063388209216) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 13282196226605860044900) (lf 882780298319052808) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3277145) (lf 909835983628353606) (lf 3277145) (lf 3277145))) (node (node (lf 828750302635278472) (lf 819738699360550936) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12322920488879339945998) (lf 990866691188293640) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 9224480056519836713138) (lf 990893079265738764) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 927831143100301328)) (node (node (lf 30239724216359) (lf 1080976068271767580) (lf 30239724216359) (lf 30239724216359)) (node (lf 991319) (lf 134153237332004) (lf 991319) (lf 991319)) (node (lf 1007727) (lf 8117513229723985657876) (lf 1007727) (lf 1007727)) (lf 13086752808))) (node (node (node (lf 11208417415) (lf 1080981569252753494) (lf 11208417415) (lf 11208417415)) (node (lf 9076653869361651925158) (lf 918834384642506806) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1990885) (lf 122610311331932) (lf 1990885) (lf 1990885)) (node (lf 3309867) (lf 107759387836458) (lf 3309867) (lf 3309867))) (node (node (lf 10134659219) (lf 1008885487811117072) (lf 10134659219) (lf 10134659219)) (node (lf 1908935) (lf 981896877275037772) (lf 1908935) (lf 1908935)) (node (lf 16846250187) (lf 7748515291257270468616) (lf 16846250187) (lf 16846250187)) (node (lf 3228003) (lf 1099005860212736104) (lf 3228003) (lf 3228003))) (node (node (lf 10478164982626875818004) (lf 83571205734424) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 16174932113) (lf 107758515421196) (lf 16174932113) (lf 16174932113)) (node (lf 113038991888536552793096246) (lf 1044946171204288524) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (lf 878301993096364056)) (node (node (lf 31338833174537) (lf 1117024657037197340) (lf 31338833174537) (lf 31338833174537)) (node (lf 121510733439179) (lf 105014501408806) (lf 121510733439179) (lf 121510733439179)) (node (lf 8658067577) (lf 1044926379994693668) (lf 8658067577) (lf 8658067577)) (lf 1116988376039227438))) (node (node (node (lf 10268844169) (lf 1117024659922944112) (lf 10268844169) (lf 10268844169)) (node (lf 11511308769138242404392) (lf 112155286831162) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 7047258149) (lf 990866690986311688) (lf 7047258149) (lf 7047258149)) (node (lf 3350935) (lf 882806689282687032) (lf 3350935) (lf 3350935))) (node (node (lf 1237015) (lf 8265069165716397735952) (lf 1237015) (lf 1237015)) (node (lf 113813212455051) (lf 1080981566635507798) (lf 113813212455051) (lf 113813212455051)) (node (lf 16175194347) (lf 9003056017858387312648) (lf 16175194347) (lf 16175194347)) (lf 3506545)) (node (node (lf 1826971) (lf 1008889887736987672) (lf 1826971) (lf 1826971)) (node (lf 1089988771729391762) (lf 909808494965243924) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 113643749955258445950943288) (lf 945837291111481364) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 1116999920173121560)) (node (node (lf 10994736881380117200906) (lf 112155286781992) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 53332555817037) (lf 882810542673657912) (lf 53332555817037) (lf 53332555817037)) (node (lf 3219847) (lf 909834881834975268) (lf 3219847) (lf 3219847)) (lf 131952334995514))))))
set_option maxRecDepth 524288 in
private def p23670 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1aa230bc7050c2d1b6e38786da8bf31c3c2fc46bb8e1e1aea2e4c7230b911c1e39385c88dcb1c842e446e38e4a1722370c71d0b91157e383855e88b31b8422c46df8dbe116236ec6dd08b11b6e36d84588c7f1b9422c463d8dc611620b6c63d02d918ee31d816c8c7318fc0b646098c7205b2006c60900191816302800c8c03180400645fd8bfa00322fcc5f900193ed602182c485230a64148429385320a4a1edc43507b50d0e21c8342867b10e419e434188720d0217ac2b105e90be615882f89dcf0e747734f8f88763e3a7c0c1af1f013d9e21f8f669f170aec7c54fb383363d5a770c5f11dc13d3629e8f4c9f6312140dd4f27855e3c9a109c2a104250d36220834c87e310f41f8431385720c4a186c2b906190c2e15c830a84bf0a7c12f4263853e098a132c29f04c90dee15d837a83ab06bc0ea41d1835e07420ebc1af03ad0e0e15d838286fb0aec1be41cf835e073a1ddc43f07750ee621f83b8876f10fc1db425d853e0972130c29f04c108c60d8823085b70adc16d430f85720c3a188c2b906210e0615d8380876710fc1d943b5887e0ed2226c43b08990fe621e83f887eb10f41fa43f3887a0fca1fbc43d07ed3ea615b8fa89f4b0a1c7d24f7f85763dfa785c43f1e153c3e14f8f0e9e0b06bc7824faf80861aaa385c7170e2a16c2317c70b0c5d3eb677681d5094e0baa0e9c4b103a536366c68d91073a391232bc70b0cad19c638586708cab3d1432a4fab834204fa108c5db0422061a7d4c06309620b6a059c0b3015e00a27d3c469003e3ce27d2c29f0ace043c1304fa387120e7c1cd8daa86ff0aec1bf4d8d873e0e6c6c64f9582223e527d0c18f1f3f05240af463783221b640af85a18d1a18da0a7c14f0b420dcc1ed49ef87920efc558497387920efc5134501879a0f241df897289ff140427f8476927f0a7c087825c8e131c2c3844927927e27bc495826d124d27be13c827313dd24fe13d827104ee24fa7cecab306e62ae27cdc4a709a13e6602c80410101358e18c83271ac53e5e335868e93f336cc1c58eae86ff14f41bf494993f225227cac43f0ada0b5c1dc4f93972a31541c88c2c86ff03a41bf4f91882a107c5714f8f834211327c6c4d9010a11640fe86e50cc319fc33049f99f1a09d413589f89f1b283c1378a669293252449a826912b93e2e07183809f13005c00f80809f0f12ac7c04f85808203f47c1c01b01013e0602c81d49eff10f421f837a895712bc25585da845306b41144f7d8576038c1bf4f7b85760dfa7bcc499009e13140398f778dd6184636686109eeb067c09f4f73835e129c0e84f018a2e198e78086628c1702a4104449f893e14ac12684590392182c3724f719eda35427b7c47d09893576282850308ed35460d5808503fd0d2e175834b05b5353609481251a0d0c5e6ae83171a9a0c646b643179aba3dbc18b8d509edf0c746ae4d61868e0c4a6aecd611aba0c8c6a44f6d8cb218527b5c5d30b96164a7b4c5e10b613d9e08883b69ecb0c7c18d8eb29ec705bc0bc81388d2b1b3434a4f6182de05e409f462b8d9a18aa28dc51d0a36176a7afc323064a320a7aec45d08be169a776c4b11dd93d6e2f0859909d2102c2d985150e2a1c5c37b4f598bca0a9a7abc4330bda11127aac48509b206ac04281bb03fa19643204f538b0616242ed4f51811607f2335c70f0cd53d3e7a781e503be375a7a7ce3103b637c20a0c1410912121475d41419c0e1204704413d827a05c40a04f4d81d20e0a7a5c60f0d213b8614b8ee09e9300cc15f41d3835e018c10681d29e570a5c2f68f2b1e5e3d1e3408f458e3e198a7a1c6d10c631c5c3184f41822204fa79fc5ed086613dc1a08f3d8a2e3cee78086b09e7306bc0e94eed835e3bb279bc4df061e0c2c01185a308ed161e246858709a13cd60b580c49e67052c1ee4f3189f2145a797c4f9037e0822796c433033a3b8422286890dab1b5c36a4f2b853609a47704f1988b23c642774f2984ea09bc52f41b988fe06e2793c4a100a60b42792c1db1e4706dc03887118c86183e388860e8b2b069c32081b88b2316542e685909e431bc43224f1f83d206da78ec5ad065213ba78dc5fb0d1d3c66377870f0db506ee0d3803703753c5e26b84ec9e2b069c0dd4f1389b213b2788c2bf09de1a4e34986f18e0a1bc2787c57102360982352c15b013d04c6352870f0c8104b6098812d030d3c3624481ba9e1715c408d83b68c53191c37986289e131a9438786149e0f16042c285da9e0b129c12a805f03a93bf626b831d09dd038607080df030d19362628efd0c993c0e22085070699194e1a7898c8c17182c32946a18d9a1a82780c71f0de91a6638786a4858b0ad416245fb8bf61a6277fc6991dfb1c3c37346ab856a1aaa32cc70f0cb11ba633686a68d3704440c3466f89320b3a2ffc5ff0dd1180e301866e8cdb17fc34d464f8c9e1c443364efb8c0e197a77cc4ef0d4a1c3c3774ef78bc2145a355c4910589181e30386aa9deb1c3c326465b8e0a196a779c6d30c471bf43114ef1822a04640144113822e044c0144eef821a042c0144eed80c60752154c297055125de1e583c9077a25da775c385072a39e2774cee91d120c9c73b4ee986420c6c73f41b7834e06da773c387072a36fa772cee31dca00b40188d029dcb3b8c643803718e13b8e0178035007631ca770c19d054d) (q (ReplayFast.packedGroup 6 0x3d546a8808521620a3427c809b031a182c0af86350cd142ae8558b1aa17742e45cb8fb121663f7285cc4d9178542de30b809aa1670c9c5e4848f216542d615090a6a1670c541938fb5179142c6042809e8c2f185c3224bcf898a12645e750af80e6013c5e7c2dd179d42b624c804f05a13dbe24c8f6ea1570b9c5e4460181721802854c2a1019e429e28f821aa14b0a7c15090a380b2073a850c4f90a29427e14c859b0dc142762f78ff783323fda84dc68b0e0d426680381b6a12f166c2d950958342044422685cd077140ae056902aa127044409c509180620794244908f80e6423638881b6a11717d42c750899fa20a9a843c149210b166c14850838bc61004222508182ae030283fc19b203541f62ae810904a541ee2118ff0a0f3192c31f5077822600a41168260a0eb13dc28a46338df618ca839c55504a541c68388e970af63b7a838c5770afa3a627e0c4bd1f813b2627b86e08777046c1dd4ea3862e1c5475183271d91039e07380e5030d0ffe20b841907fe275a492c925082e106c48e492592d61064492506f943a27fc807898a94db04140838a6c85ff103c17c40b181620bfa836c293202719e434146918d220afa7e7c19d1f9d3c3621184e90bc206448098f0d1f19040e0c685e1012e040a81ac6e120693cd60c686250c6a3cd2834c09720d140c60c685ed082a40c2835c0ab20d3063480990679de6031231dc63b0189419602681c8a0c70644809467b8cf6057a830d06113b6108c57150618836105c4e04f8788263e1a35ac6b50da5417e083816ca0bb046c1dc4f879ed23e1c7d9505b82220ee27c6c5e31f19416615d82b907e5415e31c86b8a0ab04242ae8f48a0a73eec06341619fde058233dc6350cf53fc60a4859b1fe20582786c6d30b7e3c32828c1111e49408e1a0833f0932408c17c504f8136186c34b504d83fe0134825c6050cbd1a4626285ff0d214126087813aa033406419f50478d8e1b42822cfd11dc1410e0c9806d018d41061548161207f18d4344501b81560312300c50b0435040e274901a8203040c08082290c06180281ec4f91e5e198c28a503b8a6a3df231dc6230c7540e60de8262a06f3cec19f46b38d8e1aca81ac6f50a2940ce1638340a06340447d9502f8bca3fda816c6b1067d40ae27e833ea05313f41035027898a40962ff8642a047181c31e50218ba60eda80fc5f9203b190478a501b815213e479b50199f7603122adc18d0ab6404a80bc0a9018940562eb8212a027106c2f18444a0231b4c37d86230d9e3d1405484f91e62182c0f180c6a01f05242cd82928d3710fc34d455f8abe1162806c5e5055216cc805c6f30d053d660ce8f589feb17bc7fa500982d63fda803c64b0d2d40167a2861ca007044c1315001815a0d027ffc18f08363d627fec43107ed156e2cd81490532106c2f1819108661b3c36886770c621bcc149829102be05842d985b11ac2021426c852901ae025c27686ef0cb219ac36d81fd0452156c27d86e09ff7043c1304fcd89ee3f327fcc0a91fef0aa47e880c49feb3f6c7f9cfc50a293fc62d98fef8b421c6a7f6c173030204e27f5c10f04c53fa602c8f389f1b3e342224fe7894e3ce27f2c5e505513f8e27b833e87bb16641ee4fe1815613dc06381e90a2d3f7e2428fb11fbb3c8427742ff85fe024228cc0f502bd144e28c85b90a253f6e0c78fd98bde0aa27ebc5b30b7e14527eac0ab05523f4e0638fd18c4a1a227e7c5f105513d662f88f589f9b02ac19f4fcb8df6145a7e4c14902c13f1e0b08f4308893f1634587008c5b18c43164fc3829616641b983da9f8313dc28b4fbf888a3ef636a86fe9f771ac430e4fb989fa08227dbc0c71e66145a7d6c181027d3e362d98f878de61b427b2cfb31de6031a7acc2a90d121b5422246618cc218fa02bc05500ae061a7a8c6050c793cd679a81609e9305b43714f37818a1454799c6270e013cb600c80809e4b0b541dc4f1d8b321b32788c0ab018d3c3637d85148cfb19f436c4d618b6212042d94595890e1652108c2a1042127e60d58f8c92930ae46b04727855a3c42392c1af1f59127e0d4849e8e4706bc7c3472180623c9238fcfa313f11c762408f1c8e2f0a5c796414f886a053a38ac3211ec9182e14e860a8e1f249c4a44705852e3d6237ec2ad1e911b5e26d8f508d9b10d4799466f855e19ba365c03b1e1906e60d381b88d1b0ae479b4227835a089a0d9c1a70365081e14e820683f706ac0fd41ff835607fa0fec1ab03f91116219844485970abc16542d1855e0b42129c29b04a507260d481c8838b06a40e241c78352071a104c29d04110bde15882f684a30a6c12841b5834e06d2115c1ad04550a9e14b82a6854b0a5c15242a3852e0a8a15fc2ad057d0b3615782cc859f0abc16742d3855e0b4a1bac2b306e90f7621a83dc867f10e419f43d9886a0f6231cc68d0c711a2e346868a8cfb1a3433e46278d1a189a0b6c6d702d918d636b86348d5f1b5c35746b78dae1ada33fc6d70d95189636b8624801b19fc006464b8cfe192a30dc67f0c35184e33f86128c0b1b3430246c18d9a1b0230cc6cd0c311bee37e86fa8d6b1bf435a46f38e2e1c52363c7170d8d19e638b86788dc31c7c37046098e3e1822362c71f0d891ac638f86b08cef1c7c33b455f8de6157a381c6f30e051afe37986be8ceb1bcc33a46a98e0a) (ReplayFast.packedGroup 6 0x4192605c49909892fee19082f6877715c41dd4bf580320c3a5f5c08709ae0c8477c82f6978b00dc0188c78969f0f7c7c54b3d969e2d72327c4890a5206dc228c2290cd619020e2cb3d0c8206dc228844f0452193c0e24b3d9dea19ac59e4b4f873a2d3a5d6c18f20812e9e245803f1e291c36345870c972f17ac1534b73847a2dca5c0c24307362efa5bbc45d08da153a5b0c199205d2cf60e2845504512cde2748f36964f08dc5ae90bd164e0e1c5c04b27873a2d72590c2a104352c7e26c871c94bb3c8427646eb810e0bda337c0850c82192432286590c321bc40fe809b09da13bc27c85e11e02182a300c4d917dd130e24c84c28117022c1b182a106ca086a2cac0ad1e55150e29a8f7a85cf16b417344e582524242140ca5d036d022e1408b77011513060428be681172f1404582ff85fe11fc23e8ba085ff307c2458bb881172f14045828085e30f7c1bd4223809e01ca091c03b02460794847408b972e0a840458c0b183e2e8424c90a5164e013c0f48031036e192432186110bfe01c430084c283af4094260408b84462e5c2a18529166e022c5d38c3b03ae07a45b041d7972e30ec0eb84d917d5022e59b808b17761bac01f84990a5206b4156804f03d2409c84c85fb0db60afc16783a1071e0cec1788c5b18a631241ef82fe81172cdc24c8529035a0ab414f82a109ca429458b804f0066073c0e8801908ca2e6c26c808b0c7a2eb4350866f061d139629484e503d242940eb84d9163d150e2ca854317f116565908543853e0a845fd81ce89cb00fc0d38499055a06dc2ca86490c861a542ff82bf1ede130c2a184e50db5088e14f82a104462cf45908bf517f7006c118846703a12fd614f82a1039d2e76027812300e52c865cb829f05422fc45fa8b9d17f6073c01f8059164207a480c81b6967b319c11c8bf88447088c60f8b379772318c8528b4316d20c9c37e8b338d2e2cb63258fb08cdf0cec1674225810a026a111c223044a19bc8528b268cdf19bc375d0a5168d19be33784d90dd519be8598b2d03ae14bc3374b2da14a2cca337c03f053e0a840e781d1214a19bc00c8465166e17ec188868f07be0afc1918b3c83af42cc15681d7035a1b74336866f972e0a7c15081cf03a24294023801908ca2cb4599830f067619ba0ebcb97053e0a8424a849903ae016459650b3863200fc78a8a5d8c921a5415f46eba14a2c7a112c223214a2c5a111cb97053e0a8437581e9039e07445d08ba71776011c00c8465092a00cc5cd808b175a0c3c19d866f0bf61a3c85c86fc8117136415681ad053e0c6404582bf0d1e1b6c2fc822504462972375cb970dd6302c5d38c3b16c300fc5cb81b70c921a5437e832716c11bae8558ba1177600cc24c804f21661bac26290b9057e1a3c34b85fb0c260b441e38072a1730c9c5a950b38066126402786a10c220b441e08072a03300cc32486950dfa0c9c18c9018a13300c484c50198932013c32086490c8617ec30885ff0cde01cc03884c3032602ac2869018a15700c424c804f0372192432186110bfe01cc1e684c4a04f00c432081b8978b0a0414f82a1178a116c0e84efd806206e25f0c4d90db52f7e14f870e97af004c1624bc5978a0a025e8c47f204e06e25e4c439015a05b25e3c3ab05952f1614f82a1058a003c0e74b97853e0a84258806303ad2dde14f82a11ee52d5e267858a85ff0a7c150830b061a119400c81d685cf121478a8f211df90a065e38bc905022f5c5cb8b57006e2f1432086490c8a1a6430c86f105ce0c541988bdf17a2121485c8efd010e0bfc04f42e7978e2f241408bd705ce2ddc7d7839717c12f165cb8b57006e2f125e3c28117ae0b9c5bb83a121550a061fd82e705022e5c5e38315066e0ccc5e48bdf16ae2f44245803f21723ec404386410c92191434c86190de20be404f84ef0296063c5edcfe517a740fc0af4bc785ce2ddc5e38bdb21662f2486182e716ee060c2ec83b9070e0e6c5e9903b17c1430e5e382df17b542ce2478fb4a15f021c3248619013d42ae1218be0978f2f1c5e982e716ee0e1c5e48faf07122f825e3c4b305ce2ddc2e885d9178e3ed45e4839b17c2090429a85930a9d2f3e24c82ca978f0b9c5bb8b9708fe117c7be8bc717922e5c01f8f150c921a541738b7708be3e2c1ef8bd1057e0c645ef4bc78306176416e83b885cf0b9c5e74b1b8116136c17c42e7a1662e5c01d90ab0c9218442e885d9073a0e2c5e48bd3092214d411f8bc70a9e164c1738b1b03ca42ba859c23f216542fe043809ea167049c5e350ab972e00ec5e2cf15091611fc5e482e317b5163615784990db50a065e28bc90b1a0a045e7c39f17c10a065cb828117b611fc2c6803b1e2a190c2ff823f178e079c2be8bce978b2d5c5cb828117b611fc2c6803b1e2a192434a8bdf17870c9c15f458d96ee08f41218b9705022f6c5e381e70ba217645f0858d0af2283a140c281172e122c8594281a17e2f845cb8bc300763c5432386750c9218ac5e290ab050203da860c5350a9d42ae092839d21550a062468bc3172e03d411f8bc707160e745e98bc90a6a153c2ba828103ca0b9c58d50bf873e2f0a5e2c0d901ae2f4c5e290bd853e42ee074853d046142ce1718bc897872d5c5bb8bdf21722e5c1218be1091208dc5e28fb1216642ec32285ad0de213b45e18fb10c9218643208659006e))) (q (ReplayFast.packedGroup 6 0x247a884c5990296103c1ed467da0c619f48074fc7882e1112753c179030202447774ea383363f1a38ac42311e90c5e18b8ea30e2a0ca41928ea69f8f025c20c8fc6a20f014c0e4451988421462882c0ab0152294254dca9b1545440e0ca818b114d0306060844481d303a41c051018bde0a9a87fc0e301f909460828250895312a416d50fd863636c287dc4e91f1943e62f485eb157d43de0ce8191032e246a86ad0db21a943d68748704a1e725640c589ae86970d2c25482eaa1e3108c2078adc9e97120c7a550ef89ba0c3a876c82d101220343fd85df0a8e10e42a990dea1d7008407e4a9b881e2a6a874c6b70d1108be141822ea1cf119c2368508a1cb05245e450e3a13e1a0208bc26104be045c79c50e1835e06c412f50dfa13e166c38985b08d8f10dc62585990d8e1b92251c4a309a119ee2109087029219ea86ec6890c6a3e826e1cdc3070e36c286dc2bb056e0eca86ccf0b051508be1178ffaa1af04946ba50d59de20ee2869c5470b6143360c888a69fdf0ee486683b282bf16640a585b11fde057a316c62d0255434608d8264a19f173c2eb858a8c6f18dc22250cd822a0e02865c3f707e205447bd50278062409a774cee91a8634ec18c8d3c8b5316a437050c999fa33b41908c80a14b046c1314ef3807e06da140c03f0501030677980c08c2f3b2c6b7831b1d6d059e0c7870482cb00dc1128617036d04c609882f882c7058c0b3816493ef283413689f6a10709ec4ad506580be075282ec933141a09ac4fb4e0f9c0e348c18d8e0ea0af24cc1e58a2ea02f25741e58ac09ff3018c79c4f7f80be3dfa7f2c3271a293f0e1918d1a9f2701347a546a18aaa04147a446518ca21a847934f7f84aa07527bbc321067d3d36338907c814317ec168402f805e326a04ec59d05f101c67bb807080070284001809c9e9700cc0388ecf9e961bf268ecd1d1bfe0c8468d4d1d864e0c6468e4d739d763b3c18d8d729e8f12644fc4f2f81ae0bca118c01b04611a4623e8690929313744a4472789061c9a57dc19915f53c7e01c8bc292ef06647fc4723a14a1c8a280c50112ed2f360cd8bcc9dfb00dc0db4c6f807606da62dc49b18b52f2614e8bc898d7066480b4c4b88123f0a620c29d1e5d30662458c18983f078c60f4bc5807e2f12619c18f1fc930b60d08f408daf06ac36b46cb834e1b2a60cc03f057d304e23e86fc97fb02145f9c4d903f92fa61ef831097cb15c482e4bd7894612942ed4bd5888a1ad41a0405d80ba061a1a1c0ad09fa0d0a57dc2a31e8e182a337c4d90cdd1dc604581dd03b2301a3b7c76f0ee211da43cc18f03320654444486390c60f1443c497792ee25f44bb83c115f52f3605490671f651c5e2f88716976702ac27b8340973b023c1f38310967713dc8324b2b8336420a58ec18f1f9111661be845f17ad0bce294822882ef2e141ce81771e562c741c58c1882ef2cec01d847f034e2c740bb82af166210fc21e8441173a2f34616839318320aec7a6837d1efe2fcc069802108ce148c236831318260bcc5958f81048e08a4301845909b62fa25cecb3b08fe069c58e80ed02ee0abc598843f087a11041d38f9317ca0aec7a6837d1efe2ff406980210036119c291846d0626312c5ce8229174b091c0ea42f388fe069c157804f1e3e19042fd85f90db60bcc6244b9d8c06116426b8c6e96772c7459d839d073e30b259dcb3b163a3cac1ce8c1896772c741c88ba4963b05dc58e845f1efe0b9459d4b1d85ca05dc21f843d163a2cec1be801318d52cee5ce838b16752e760768ee5173a0e2c5d94b9d88fe07a409282230c1e190c78f4b958d42192258ecb1d1e560e641cf8c60963b0e641c58c4c830b00bc5ce417782ee10fc2208b9482ef2e145ea8b1d024a07a40768177030a04e421d843f181f24c41de892e97ab0b845c282e5073a303a598c49909362f545988c4097ab0e7c5c24b318932126c7958b3107162e12598c43f08822f547d48c32963b10fc2208b311f522c7262cc1e91df9183677a860c98ab184c3514be1835611e45f045a18b421c1a390c04d0e412eae59982be9733016480441c7893601340f181c6972b2e647d48baa970b42645c28c5517120e5c5ca4c55970a316479b8385072e31521ebd057067d0f561eb83d51e9143160678f98988310fc2208be51f52310262ccb851e6e31341c48c6098a32f647d48c36970b090c5c2423b84762fda611c6990d1e0afa5c7c039013e186c34b82be970b3cac5c48385170906ee23f81ba871b0e3462c8b8f1e560e14628438d871a308c21d843d066e109a1c6cb8f1e56314421d843d071a10ac62c4c6b866e0b125c7cc6b218a0e7c5c750c78d522fea862cc6b1e6e0e2462850c3887e10f4220830d0616008485ec46d070542e6198843d08820c34185801108ba0b12859c43f087a3c02814c0ad2051426621d843d08553ef60c88fbd088942462f784f7033242367e582a6a0cb17b47d98fbd9f7a145a820c5ef05493f2e7e58686a05f402c2d85027a11a01da80cc059008204cc804c0cf01013dbe11f85929e6f10fc21e8f209e5714d47bf4f2181c60df2780c2bb1e993be62118097031a17848049040845714b42cd822a9aa317cc2c94c5b88fa15f40f084c498a7021c190809a97f7021c26b8bfa98931264167c04f059d0bde26b82f6987713646a84c1f8936) (q (ReplayFast.packedGroup 6 0x121401b81a916160a5414f8239048608fc5f88b7917fe0a3414780d703b2092411484570a5617e4028827f02b204848ba427f82da1a24371827f14d23f64275427f8bca177c13f438d9b860e741c58eac85031364277423b893609240f084c50dce3bd433581c9000e08a20bbc1ab010a17e206cc1a91ea1034e5db80d3168203641728c1c81b303646308f2b070e313206cc3a7071e2fdc5c440d396ca00dc0d3843f087a08ec06c8c61091242cc1408c4517da02140bb81b70c820e3460e82ad0bf20e3c069837d18990e3601b81b70c82069c21e844106620c2c86184d3189a0acc36d82e316620e320bbc1770bfa0b8c60e45fd97da021424480370bfa183c1938c5e8c1f413c37e45fd8882076c0f4803702ee2fb4244843b0172147c1b7831518be19bc5d3428181b231842448b65050205dc1718c1d06361bf434b864b174d0a0604382b1047600dc0d381b70c822e142fc40d981b208ee21f8441009a013c62840d996ca00dc0d3823b062a0a0462282b1010e0c6c60e8faf1712036417182dd0bfa04940bb8c370c1e088a140cc5f064e42e460e423b96ca2fb40428281183a3cac62682b317b2036406e823b17112e1606c8b8497b300dc0d386050c92316479b428189160a040ed81e522d22f6460284a70a3e161a79bc2e307192fde79b8c4c81b3036406b8bf682ef0e340ee8176a16714a42938bf797ee42cc626502588fe07a462c9025181546ee2b283b28a0b0a8428285daa373090c11f813aa36f08e478751ab82a646aa8dac08d061d05860b085b0a01716c48058b96a3671c6c8d8c68b055146be2108fa09e4b1594792470d8e1a15fa8d6c6ef1e2546ae0a88028a3530e6c1cb838918360f7c60b51a7842a29428d2c2890279468e1cd8c208b4b168c2d28476a1d7004487551a189d2309a252c4a50ad211da8cfc2151ff1467632586c2984700e461182f4a33717cc8ccc5650b153dd600d80fc85eb10e421a82f4979f10e421b8bce98df079c63742f5810e0bd20a6c04f0599022632c808903fe05342fc452f8a5e08a203cc0791ee9465e26b82f89f1f17d47c7516b815a45aa330c1ab0cc1465614f85670bb5464e2b683b8a32314ec29c85daa31f0e841d38d808a67129c0ea45318a6614c42ed4fb9815a3ee28c6c4fd037e182a8c5c5630ac211da844c19921113fae1438feaa313133c6a8518798a63c245fd5185833201b4844d089018d460e25e85e7015231067988663188101de1708c2c80eb15941dc400180ee000403a5179815a45e28c0c5f5089945fe0d78212a2fb06647e25015a02a09928bdc199055145e627c85150cc608228b5c4fd205645ac1045177a11203128bac03b036e18a631480f6a2e714d41bd517189f21b828b7c4f71f8945b626f830aa2d71adc334516982ee0e327f9c5ef1fe60a927dec5ed1f79459e0b5833ea2cb09d41348944a2a317b42f18ac69e3f120c78f51238916448a881c193220543e62f390f8a00313f4800510d890a3bf2117c56b045d42962b890a49ff312c47fc43d5886a0f521ebc43907ad40f614e903c82030414080434ba21a0d2a895d15122c644ac550516384d209dc539512b84e2297a431d12b22c6218c550516384ee09ec4a9486384ea25a242dc85b10c61df242dd1630eea0f1c42d5163879e0f0c3b74fa38796256a6e2c2d517c91c7e38f8fa3073a0e1c6e25161811e0fac0aa51419d720774722513b9a6634940ee8d709c9f34ac68d81dd1a9d393676d8e1b03ba393a4bec27712f929e68a0826904ee29e26eed13b1bba07a40ed8e4ca2bf02b4620515d878a2aca8adc953078a2a624bac3bd12e94566531826f12b1455e532826f12b5198626d86610dad3efe2f68fbf0a29289e1e08a26a2ab12f47e55153925a281413589f0a2a3286c502826d13e132e665c8dfb22a2329265cd15322a2076465c515399b2076c71d515183ca077c6f0514f9c120e7c6bd514d9b0a0e7c710514b9aee0e7c6f55149873e34928a3ca050e2e285a8a2cc85073e31c2894d1291ca238740ed8cfca25344a465281dd197144a60f491289f8b3f147ec51439f8a0a8a8a0cac104e2298a89fca0b13ea09b45184fc59f8a443a89ec38b07323b4a6dfc39f072e0e246df4c8d873e323289dccb51942077467b51398466099289bcd2103b634ba71ec1e503b638f289ac1df1bc53d460298f50a26731d40ee8c80a26334840f18d149bbb385c0f18ddc8e231c440d9512f870e3852896ca15078a24b2895c92d143609e45024ddb9c1a078c6ed51299bc2078c70e5007974e401c60c406f806201bc3888f14a23f11fc76f4ca3a24e32dc6518c9303c2326265bd11f03ce076465b511fa23e335a893d12703d6077c0f28ddea24f44946ea81e31bf144960f481db1c71448e241847d1c39448623f848509163ada88fc1dd195532a666281dd19513c8e0ed8f22a23b090409c49f793ee28d2713ce2703c607a46e84e279bd2076c7134f23809a12140188f229daf0e1c67ac39b19e914f629e8ebb07123ab229ec38707363b5a074c53d01d1446e01d8c8ca23312140db510b89060502879d10b21e53f2e2f78fcb1fb5444635a902aa1ef05245d65017a02e0f3488850f3a1ee43ca88bc3cb12394456073837ca227122c140511187922562887c5ef0a29443615b82b505d5442e87b8195031e) (ReplayFast.packedGroup 6 0x40e0818ef903861f623a0c74102063be40e187d6908f0adc15d83b502f20ae486d85d307f210ba419c3c90efd1d163d08bd310ba0da4430836b0e8a0d844198d9906ae211a6ccc18d012e13dc055816910d12f4e1fd8f5906a52e5e1de83c10eed214e15b82b905763b1c1d58ebe905b0f043bf48299d420eac74d482197a645ea3acc5c9079a1d6240ccb9703851fd61778f1c8ebf0adc15d85c916560eec3af83cd0fe920462cc85e50b6107fe04384db03fd2036809908690130aec4048387073a203412182391b352036404839b070e0ad415d871f046e39c2404c2b50576202438f8237056a0aec73583891cd9202615a82bb048608e46cc838b1cd505fe0bf85da900b122c77947fb8ace097a3f4c65923591f860d38037010e407a3eac1a7090a135c83c8f148fa700c42428a5d036d1efe27c84f70f231f547a888308ecb13e427b88531ea21f8239cc48309da1a4c37e46e59d9e01ca33cc5d30b96163a212c10f050e3eaa1b3c19504ea44021afc4a1220d0d4e41683530f210d560cd906708890d4e1af873910320d4c0c6836686a71fec40288290bbe1d941af835303861f4c14e87bf0e72206440486e50cf2421c10e870702920d5415c82bb0c7203fc410880d02121fa48238811084a0fc42e98fa704c9411e0e187d3053a201441487bf0bbe1d941af83530e72206440487070ff605241aa8639208e208420790eca08f1ce440c835106bd202621c83511011208607f90468ecb166c3fd4739900a1d921a9c1c30fa613e427e882106a620221aac1c30fa602a4056873906aa2022402c80510320ef4595880c900b0d841af436786ce1ce21afd0832166201484e835f1041201640c81910bc6201421181c30fa6202422286cf0da21ac431886f320561fec7e48321212d42ce84188190322178c40284230e72111436886311f121fea84ec80503861f4c081835b0e71420e402908306d22082841c1c30fa6040c1b58738838708540e1506d8bce3ede05584f7097a3eda829c25703a93efe0cd8fbea09f0adc15d843708721db41558846a08f0adc15d83b49fd744c40f491369f1b3e3443d85ed11013e362f385e910ed1b3621084130f4d1ace7f186b30d993e2604b8fc89657159486d47bf856e0aec2aa85530fd20eec4064765879220a20e1c21703861efa2e4c2b705760aae08883b483873d4440487390b9220b40e18f8d10320d84410882d0bc20ad415c880509d23394677907506361bfc31280c28387208441685e10b923d4440484f7056a0adc3b282ab06c20bac40284b3038613a428b8f8f0dee0fec37990970ff50aae39c882d10423d44404820110320dbc15a82b906721fec2cd819b0bc213dc21c82ab07f611147df8b3b0f221b3c36884e7096e41ac33e909f0de627e42928f688b931ce47c4882d00ca20847a8880909ee02ac21c82b70bc21fec14c859b1fd62cac2e488290aa2154c82d880c9fd7188c063818d0f212cae2f080651ea2202427b843905762cac1db8feb101a0a1c3f4829b0aba17227a8c5071ea13fae2f082bb076e203421b806509ee3e3440c836105d220142c984e90aa241d437a909f0ff53e36055819b018e188c36990630f212cae15c82bb0b96173c2fa8f51103220b4404819b0156031c31186d31f662cac1fd83f110213d4615b82b9016a0d323b2c7390eca01b43df4f3782661642781c0b51e053cae267919a9c1f13a47df4d1d9a3a383a75cc4211379370e8078a848a9b15342c84c6198c60c9c5b44c5f883606447c64c51815a13f45ea453f8b9614fa626c54d092531164ad915d157d30de1e58af8985314d41c04c258bae173c2c94c1da242448c70384791c0902be15080af011e061a60cc3c9077a28aa60ace7907123a02602cdb3072e36b25ffc39d0736373a5fbc4ad0aca0b6a5f8c5771c512fb66d7839f1d712f9e1e48a9c97b337e42bb8dfc916b22dc13688b4976f34840ad8d82876f04442b283b68ceb052c33a4bab8322100c2224ba1894e2e125c4cf1b18312e160879064847714a411d4b798ae243425b2c3df01d12d7632c86411f612d068c88380966302341a4830c96170f948b649818a6a1f2e1ef83808f0f02ac21c86850d1218bc312816d210204aa3b4c5671fd51b9e20a87168ceb06442018f57208e0f6a337c243167917f601c832709062eaa0b4c5e1166d03261058f388187030c0b480c88a5f05d40c1813889df02ac84e44c18156414c5d944579fb605248364441a00a031a21fc5670b250e3e1f0837a852b1da43b3802881bb0374297428d891611fc73e427f84ee420a13ec98104ea2b12126c24d15b20f044b4424d877e0f344b1420388ca117426841c388d21184268412188d6118c26840db97ca3fe485240518ace0982005c29f052a022c58581a917422f9c5ae8c25098200dc26c8fb11eaa190432482050cb219ac0ff80511852036c0058bff047a2de406b82f3049a070c0df86050f0e1ef43e58159054616ac871400b89b23ec4320865903fe191437886470cea192430c866b1eaa080c1028485006e076400540db80a230a414f8bf1217608dc60a839316f1002e26c828d051e14a412482290016001c06d849f04fe04840c7818b04f9048604c8199133901465f38c2509b22d742608ba11f62190432c81ff0c8a1bc432386750cd6022c7aa8203040a)))) (q (q (ReplayFast.packedGroup 6 0x13c4109817303020a2409f46618a2e06bc2598289224d14b606381b1035e13dc5d990751fc63f8428b82af096611e425b81e31c4e374c330852b0a5a1b823bcc0c70e021cc43e184f7176641d428b84790efd0eb610b8700867f3f3c34486251eb21a042f8819d052e1c0439881af109a1d343e380ab1e221d140328779067e13c41098173030204e411e813e867f1c04398884d0d6e10cc0d78341067e0b1c1768783042605ec3c485d30b2e416c37083ad10bd1e261fd83f707fa21b23c1c2ed058e0fec2eb85d520b6217c1d783ad02da0f540a183f710d91dfe1e483cb1ef11dee05590888eef10547ac47739c763a5c0ee8dfa8e7f0d8439f476d832a09d41da47679ede162a3b2c19922011d7e13b8741897a0ed239fc7010e820da439f475b835e1d667f5913318e51cfe1b587310e7d1d3e27b8f5a8e7f1cfc3a6884d103a1ea405580971fee1794441473f8e9e1cfc3a9872d0e6e13dc2748ff48e9f1d3c3cd87b10f1e13a43aac19922dd1d3e04b818d0e9e13dc05584ef02d220aa3a7c8551df2201a3a0c36b0e761d043ca88430e021cc441784f7031a02ac0d788030f8230cc7e58689096612f4312883f1e22410c89382890ecd1d1613a91848e830da441d4731816a141c8bf46b385de1aca382c4f7221d1c063f187cf0b361e240a487d10bca1c04382818f0a1630cc34486810d0618d433b86f30526108458e900d1ac21fa45fe47058e02086438287d10f121cc404b87e30bca43dc3e74705883e1e22380c7e30fa21e240c787410e0a1a1438487010fba17bc3e787450e9e1d6c14182890f6a1f343ef84bd0aaa151c2bf474f8fa2063c38286890c6a052428c47458fa2063c38286890c6a06c412280ed235d1d063c487e30e0206c413382450f9e052407687d1031e10845ed47018f121f443ee87e30a8217bc3e7859b0207108408146e5832601b409546e38a3e1342316c18b0c5a3e7a281c50304251b362f590888d8f141c87746a189ee0ed22e4c5e5205e0a92239c843106e1e54401846f88361c5a06cc4a101b111a61cd83891d5511861cb8395070a3aba216c4090842105458043f18322063c0c688e88183064420c809701810f7643c82a2876b17bc8464353819e328a15dc4110e2d0ae62f98b56856f159c8c441178472045a15ac56704c50a5601986e484e735cc6b18ea90642354a0e1c1952201057e345917a820740bc61940278d6e19fc177916707b9005e01380170b922cac3504027856e0aec00b83b502e209cc86d85cd089a17245958777079a21ea00bc273002e040c7c7829510fa1b3401388770e8a070c2f0816f02be41644354027852a09cc00b81031f1e21f43668027099e090c37141c384e6005c0818f8f052a1d1415c82bb0d9a1784144815f10d641641f88179237219e20afc29504e6005c0818f8f03861e9c0af82b705760dcc36383ad1d81040e0af801704e60ae415d82b5034211341b5836906ae0d842e583f102060efc42042b5852a1c040af4295877a057e3d0801704e611cc23082b905760a5442e81a1089a0d4c8c085dd0b96063c43283f110d2153c42c84210a8e44f40af42958f4209cc15a82bb082a009c14a8eab0736090c76942958f4210540138273056a0e1c1c482431d69009e13982b50576007e7738dad07163aaa00bc01f0f4211bc234846108e61dbc1398027056a005c15d80fd01ea3b9c6d68025870a36aa00fc273004e005c2168b9701fa17d41ab844d02de0d8482c83c1004e007c01280170ee61db414a82b905760dcc1778741073a36e23a5cc1507360e1c748473d82f204ea350c3cb10650e362f2908884e709cc350873d06c60e32380c3bf10f50e361c6873d0e9e1c045e982b5056e0bac1b2834f00ca1d2c425887d071a1e9c0c680ab018e188c3438c3306a5070e14b829d03861f6a3a7c38d04e60ef443b470189661cf41c68bd30e9e1c0434583530bde0d948bd874a8e9f1d141a987478bde145a3a2c4f709f2212c7a887da8e7b0e3413983bd10711b8e15a82b71e6e0baa1c6c273071a0d841b486a1108a202410e836b0e7a20f43df85e10dc610dc3fe8799053205242cd83bf031a21047d290550fd91b8e05580a90f211a8615a82b705761b8c350874106421d146a546e3856e0aec3718853063635a41d58d588e8b0eac6a34741856a0adc15c82bb10511a8619383190d411b8e15a82b705763ab41d58e9e871b0da41e0838c8207040c3ce884f0e82215a081c1030e8e1d3c3aa82ef09d2214a081c10305de214c35080970f5613a43d946a1856e0ae415d8d550756356a081c7a310e6040c437438d803e005c0138361004a0a543bd82b505761e0c27480fd071910b61df882c84e71d1459587d704e61d643d74273856e436c2eb82b905760ed40c0834d02f2174c1fc875f053615442e48b2b0fb210b43bf83631f1a09cc43d8871110e22043b284330b321b8c36a8baa84e7062c15b82b9069a0a6c1e7827310d6212c43b887d086a052c27b85990d421b84056868110321f6a3bfc7770efe1dcc3b6904f0f0617a42cc836317561dec76486ce8fb31724013801f004a005c3ec836105291f663af836103160adc86d85d705720aec1da8181069a05e42e983f905362cac42088351062211421a814b0bbe16641b4836b107a1cf43df80ab0d411f5e3a28315108d) (q (ReplayFast.packedGroup 6 0x44a41b5835b0432005413381c1067e43e400e852d0d121a0435b8f4506ca1ebc7dc882e803b070419f881d100e3ee43318fc0802b06bc10287a3040a07040d780231baa115c00a827b04ee06c40d787010fcd005600e81af002a1fcc3a887a101021df40368c92804707040d7820507aa0d4c22b8e3b090a34a419f82011f621914378821b035e388c01184710a163c4c18a83211c6a0d64187445784e209a441243d5840a06bc3d1435387aa08143f981c1035e1f9c13b8d29075a38ea102c1b1035e1fec102835308ae1f9c13a84630f160dac7ff87ee88af0cfc10087e7043609d423184570eb90eb624280371f62192432287f70f161f9c3f286190de230cc3408677201e0eb405c8219044a13a43f843ad867e080439a83ad04350d4e10281af03621fec0e0833f040237547118d291c7612141a980b91f6219143c5821b0de20eb604b850b1e250d4e0d78d291baa38ec39a846b075908160e081af040a0d4c6ea8e231a5238ec01b846b044a0c9c71882e505c6328a235c6190c923ec21d6c1af1baa00dc711802308e2089462983151c6a0d6c1874353840a09a439b882b035e0d4c3c7833f0432207427c84b306d619847de8814840b07040d881af040a11ac24f8dd11ba6378429282e905ca0b846ef8dd7075a3762292c1af01720cfc10090a71945127e102846b038206bc0f2849f194632e459982e31e3e32b224fc1e708d607040d782e91ca20b945998f1f1c8111ae0e081af1a2a07940f38c7505d234ba102c1c1036206bc7158e231a5238ec10282e905c20b9471c8e331c620eb624c82af1e3e1a3c32c8be1044230ea102c1c1035e38ec71184d91a52375401b833f015232ac65181e905c638c419387270e72178462041c183820db419f81bf040a118c1d6833f053a06c40d787f710021ec43a9910310562de40a480a90546219c313868888c71fdc3d08780840b070419f81bf043208141d684570eba1d8c3da82770ef9115e28581a50f420da4394878b0fca1cd42ad87ee875b09d439f42058382086419f81bf040a1ed43f3878b0e6a0a4c34486250f560d8c3f542058382086419f81bf036206bc1d682050fce1d8c4128b79078e202a102c33f037e070410c83ad0bca08143be875101521d12102c1c104320cfc1498681037e0eb40d881af08ae2de41028757078e1e7a102c5e5079a19dc19f829d08ea118c238846b0ede1d8421b85530b3608148074457867e06fc1e6875c875b1e841b487e70f161f9439a87f30fde17941f8859b0292106c805839f1041070619f81bf0382080410d87a704ce115c1d687a10fce1e2c3f887f3031e13e43a043ad867e07040df845705160dac1d6445784ce0cfc0d2857506d61ed414487ef0e521f9c3fb878b0fca1fc43ae84331f9e17c420d859b09f20f14340849f0b92115c84f84d909ce14942af47a7867e080410d81bf08c611ac3d384d106d61ed43f787e70fee3ffc3c547a7867e08043d3821a8f6b06c40d782850ff51ece19f820106d2086a3a1c7490ea20f0c3a147af867e0ca41908717205621223d5c33f012e31aa3d3c1af06a51e8e10c812106a50f560d881af127e005400e80811946118c3fd83d48f4306c40d78283127d1e767138ca919291e665bc828a8f2b022c5dc81e1173d1e4626785651aa11e2669481dd1a8105fe0be817e8f0706641534469872e11a23bfc40b0fe91de62f290968e8f13e43a3476b8636308a29dc76b196d0e3e29d838e8eeb11fc6374079821a01e231bc5f122a102ce00b8201067e02ca0d6c1910c6d04060d681008a33062c28c476b83ca44923b3c39f22791cfe13381b1035e09bc13d87e70ff62092398c20104351c0649f87628dc706c40d78b790f3e0f141e187570ed21eb2330c78f08362052127c6811e8a1a2414e80a90332182c127816c852717948bd8c330e5907e614881f90525081610286e08a5b06c40d782a9054a3f3c0ca82670f8a14b43ba4627886e417a2cbc6890d6e40aa279c0392161127e0c7900c83f307e424f433f8e7e0cfc27988148a5b09a449f87ee89e70a5c39f87010e620cfc4248439042a1d240558199042e21d42f78fd90d121a0434386250d6e1bec29687c4867f1c0410a833e87ab11ac37143ad88ea06c42318471035e11ac5bc83ad05060a1442d43ad836206bc5bc847508c611c4235893f0ff6216a19fc4330e021cc40d7833f09e6066c40387bb01560eb440e85ed09ee19843b3862700ca0b847db8f11104a187431187690dde1ac436987e710163f8c7d9829b0212157417683fb0c121b841ea81430b2e0fdc407476782420b7c37783bd10151bbe08880748c4f0cfc27987010e621cfc1d6836f103a1eec0d78627066e3774209882a8c4f1c04398880709ee17b4055819b035e0bac1638bb31e7e2f5435c86b10c4e1bd40638fe103c60e546eb466187961d8a279c737067f0eb419f87010e623f3c34386fb0be213cc051917f0bae13c42e785170966198405587c3097a1d9c42846618966173c2eb872f097a1d9c3a844f3875a0cfc7ac84f308261d4a279cfcf0d0e1bec34486b70c4a1a1438486811eb217c40ce829708661c043988463035e11ac7fb80c7005a1de43a2852d0ed6198426888511c4e09dc25e83b50a26170c2798bfd0afe1964377871c8cc301947e786870df617c438081af0cc2) (ReplayFast.packedGroup 6 0x8fc2c547cd93f628441368a38823b159408e478f95ea40ac52c4127824e1e3a3e4c4e1004d1f1649583c514111f0e500859b1465121e243848b221638822e7c77d1b9103ae119823d01d5163e2eb85cf0b1d1efe2e987be8f830d742c547bf89c215aa3ddc05d05b51ede3958f7a880f25cc20347b58e72073a3d9c737062d1ec6865837a84c744e413147af85063fea3d6c26b13f51eae25581d48f53095c2ed47a783460a2c12a818689d73bb42758fa88f4b0e8c1d38e1a8f471e8c56140c182d603023d1c95f078a2ada330c66107960f04558460d8c1a01ca093cd4d024e31c23cfcd431a7a0c7469f479b8e561e560738f7a8f1f353463b478d8aee35023c5d0fd1b791e166848d110632342a3c0c9e10826276a3bec39d073e0e6475a456b8ade15ac01343f7875a0fda2bcc4df0bb504de0b981810e8604da11dc57908f608ea3bbc45b03a912be25790528ee304740c3476f869a0dba3b1c135025e061a3b0cf7104491d760bd818101d50c4e00b831287eb0eb41fa46a5810e1a923adc4850912373a098c4d7026104b6047808d02591d5e5208aa922be298a189c4df06250fb61f6817e8ea7021c2fc4751811e0c423a6d11120c51d2614f810f030d1d0e07c80fb01651d0688e813e8e7f0684088813a8e7702cc109473980be016c0c34737861e0c3426f83f48e6b15942c9473185c20ee2069c0d3025204946bc40d39932049c643405d81a60172057c0d3015d1cbe0698b408a0b034c282472d81a64452395c0d3232114c606985308e53034c8ca412d81a604b2391c0d317ad146e069851a81cf034c073405781a6015a108c0d3042112ae06984aa8e07034c391470181a63d4a371c0d31e0d038606980e08bb7034c2ed418781a6061a331c5df21a505860a4859b02c119864ac83bd12ad194660783cb144d14961ae858e87ff0ffc29246478bea4662313c1bf22d517e67d88037216d16be05584628987190c2ff84c28b57117c26845278a4e2f822d2cfe7042e3e6a2afc327222510f6018804d03b601ca203cc191461034e203909901a510ee33580dc885b42f41894407887610f4216855f07fa101c4ee455f887a10ec21689d7082627522a4c07b005114b61de83cb12c5149620189c3080226ea201c40308362b7a27fc1e703ca432227dc7710f2913ae11f91b686a3105c38b426584ca0f241e5893484cb24c41e68a308363005439787b70f0a1f243dd8c330d1218d413287c10daa06c483183510f8913262b2858e898f17b428b44a58152118a149c4e9228509960c684231f1106c60d8833f0a161cc2127c105020e11420d8c1b1049e09943c687770ff1093e0d8824f0e5a1d243bb8736849f0a4c252819b067e02a42f88fcf1eb225dc34486810c4a1adc7a280c7002a00b43c287c30292106420190011f722f2412783af08a10a4e0d88265802a1f12127d02b200240a47dc918d16361ab435386130cda088c1e28f2683630da442688830f521ffc2cd8149103a1d343d4818d067e13f421c829d036206bc2f282930d121a045e486e101fe154412782650fe1129600a87ba834b069409c405d80c2017224fc4cd0996009a23bc0971e6911ce06285b9205a1872238c2832091118e0cd8f6488af105c70744518ca20d7a227c4c9089e131a00bc0170b490f5600b84a4875b005c8d5435d802e462a1a9c01720050a3e00b8ea6843f005c83b4219802e35720e0c01709fd044e00b8112834b005c7774081802e3bc2014c0170051009e00b8476803b102c27b84e90bc2166401387190b5d005600a823f003a091c00a8267038206c40d78081051608f408f82191bc638bc6998e5517c638a46c8803b1f62035c24284d90c82192432286590c561bc461d80f704420a3c0ad81a5104a172444241a5867e06942aa821f0e5620ac36d85df09f6437a10fc33f053a17ac15285c90d0245c42754219873e0054040823d04ce07040d78d8f1aea34146c484d91f62190432286590de230ec58f821f104a1eb486e8218843f3ec432286f109020cfc2a384eb0f6220ac27c9154813343741524081803a00540e08099010108162b290508133099c19f8289013208143ab8105032a0f2c15187a50d0a1a043388f4504a63ee42e1879b06ba2bec396420581ea1d843c0859b08420e7c2e440998ec603d43c740818aea007400a8267038206c40d281af047a0a246c78d911aea362c6828d891f621204294803708d6021432086470c8a196438186f11876152458f821f0b56020439587630f1e17e4082806b0c59020600e801504ce0a9434286890c5e18d47d0875701320414372401d802a0074144801d002a07040d787b5047a08fc3ae878b06a608141d680f51ae9007600a81c10102007411f823d040902060e08015047e08f41a9401d802a099c00e88250102086682082a310fe066410c875081030054412826703820cfc10086890d021adc7a28fb910a20d6c1ab80810435007600a81c1035e007411e823f0fee0d4c10283ad0a8e378a00ec01504ce070419f8201036206bc5bc801d043608f411f82050f661d0c1ea836308e50f5604b86e30f4908160d881af1a2a349c68282051a650d4e0d881af1bc238b46c78e55040b035c365852908a102061ac83630f5e0cfc39d8803105e13f457d402386420c9c71f401d835e086409080cf0eb6))) (q (q (ReplayFast.packedGroup 6 0x297478a484d8e560dea423c84d04ea211a426c89104ee226a1a9c06306a51fe65f2884c82ab006c0aa47ad8ff221943d64a15925a0f0450a4809895620221c7c38f0e3d018603082ea937726ec2c84aa597ca101a524ca1514360f0c50b4a2d8792283a513c11117ca464c0ea4a0989ee115a4fac175030604fa4f9c1731f5922d645a88c08e471c8c63b49c39f6a04f24ddc243027926960ec8cac8e4735040f48d188a13176c39185088ff71fec122499d891e3e6a4bec483064e3e4a283c507016a084a445c88b118209e445b4979879e24724bbc06d11e925d6175835905b5055600c81550e7125ce0078f748ad715ac12f485f97fe217a4b1c1d91969255e1b2843091bf2f9415c484da0ca0ee2422ce9719b207a46fd47cf848616423e0c39f19b51e363c68d448f4b3ea4175477d89f22132316ccdb0b5f38f46fe42b99dda419403a42a5873637c2110c5f30e51046606d81cf1ff2074408c91928167440415390f91605009611f8025053e0a2c06785d905420ae410d4025804a0a941ab8369047e033c11082e105162f941728853108a02cc38f8f7b08da0c3c1268273073e1e12152c02505c21f5c14540b3819e02ca110c2e105162f941b08500804b0ba41528565004a17d43e74025804a033c152856505c206c442290d500820b9411f84310b9d009606782a50aca0b845f283b3077203fc0d8884521aa010401581810752099c11f80cf06c6086c18a82e90aea0b94867858b0bba42ec60e8213037a3e0424a87a5019e0d3c1b08363062a01941fd8333004a0f2c38b887f1f4616bc4484025a1e601940128959150a18b44d74025819e0b9403283dd0d0a18bc32b802503da22f43bd8a1e804b401c78a86490d820f44095839f01ea3aec7368ea91342269411087d4803f3b9c00f839900491dc63128f108b9f173c3be42a5847a0a1406782e510a60a9411f87710572158442b477185d2033c17082e510a6086c0d887710bea1f0423688568ee30dbc0d180b51e061dc438f42a5850a033c174826706c60d8410d823f219e43cc42d86610bde0a9434486350c4a194406782e510a60ba4032871f1ef6119c7c0821312ae028c1fd80c70e2e237c456889701ea3e7a4abc77d072a0e6c7264943958e100455c494187120e7c6bf4235846a3b541c58dcc846b0e241cf8dc08167086c1458853108a06c40208f99046a044c0599014925f0ef41e58978910f2bf41e0897e8ee3039c8b08770910b0eb4405488391060efc1e0895c91072ad41e6895691030f34497487f8796255243ec4651f02140a43dcad115960f1c4b048779c120e24700452d8a5a2b541e0896490eb216478a44a98426141c25445d18bb217442c547bf8bae1efa3c5c5d90ba2164a21fc5f5087d1e163c2878b06420c9c6d4430b89ba0c2a439c46d061520665f4846d0f950fb61f6881890e33c4479990748af3259c56b83c715cd1416873853089bb13742bc42118a0a3dfc108486f8e521eaa436ca49078a292a435c955078a2a92434d12d142d216601f88588f8331343e048678b7e4032432c27504d2252a430c5f506dd215e7bd871e8f5b1eb43fc456f8cfa27f210fc567043d0eee2b78fe884ff3c3c5b283ba84fb09f44998857141909f613f827c90bf3aec1cf8db090bb1984328916504ea09a41de894290b7216c4ba897a90b70f0461b462d81ea18b23f3c0390fcd216601b803b1a11172e2e985cb0b1504561dc83b3022a260206cc4d901b116ae23385aa906b20d48a947a58efa401c8c787a51b0d15a62a790c10ad1215e13c8a3490ab224c47c83c711e5214e0098f8290a312f447c46d78dae3bec58d44038832100a410c3df066a1174188802108be0e02255c1bd09551e1e0c987868fc30634410460f8066183a158c2b10fc102260d58088909f179c7e0484d88323ef210fd0e1043d212e51e8a05037e297a424c41f083a2772423c27b11d921160088f2c908702dc0c345cf872a173a3bec77d180920fe41f8d9d071639e23e4c36d03621f222e7c39b0b9d21065f38aa0907f0e1c1ce8da0906b3ca441a483b9586107454e47d18fa220ea41ec27913111f463e8827504f62b0241dca0b146209e449848398bd22b2241bc5df20150d4e87083528ad315a41d9483592a609a44a04833936609c44ce4831999a0c9c66c482f86423a12416c0f902751fe63fc895e8f5b1eb449b47c983821f223a9c3210ea520ae2098aa29053065c4a94825904a31ec18c8c82904b0c9c18d8cee903b104440a481981ce1cba40ac413082a270a407c5f118a1202e047830c90131ce479c480781f603e401448038116200c0ef81d9162d200e0458b2303b62e7a400cf4f1999116e22d82c48fff06f40e884ab811612aa3eac2b10fa91ff60bc809102251fee1bf871e8ea30eb43a847f9942209bc53447f799aa3a4c0f48df68feb3d143f741d783ae06e23f9c931141609ac4fa47f1a2b62a723e2c7c5141503f65168937078a28ca070c0e101f91dc602b87708fdf06fc7dc47ed882a104c4ca47eb882a10444c547e9807e34623f3c03d1a051f967188df103ba39f23f1c1e103ce375a3c4c7891a311f7e4f9826d140d1f764c9898704da2622030c06102220b6a1afc1dd06bd1f6e6ed8c9e8fb309ec13a89b281bb3e5c06e47d797ca140206cc2af01b11f464be89588f9f) (ReplayFast.packedGroup 6 0x15be4c4856f142114fe77687b502f201d2297c31b1c85131621481e91a390eee2e6853e87630e7c6b843a1802a0db4622428f876212b429c857280e301c4262419f821620b209fc25d07763fea048c4851fba443203fc08b16961c845df4015819e067c00a818300f304fc11e852e802b033c00a40618e9621dc04881e51349005603f836b06ca0d6c03082e3033e04fc08780790a6612cc0cf8215027a03ec09f810f06da090c3be81410862005465c828f05da0e8440e8a7b10760e5c134862c87430db405c85a91a52351c4b183a08efb1df43f58d3e80c30d6c1b2836b00fe01e40cf813f021e3d0409e80611f6a08542a681cf1601018609e89f3033e3d0403084670f2a090c218846080ff01fc17180cf18e208f47b14c71833e03340c3810d050608540e7869b05122c061b583650862101c3ac91291bba0ca43c0881d18e121de5808876904b0e2466f407f86b60dac03f836d033e08540668289047a08fc84981390bee042c6a5871e8853209466e434783ce07946714311868e05fe047831102fd0fa61f484289aa3021c8cb448786fe09120a0c487028135360d78063005129ee53d842113411fde64781e91b091cee047830e87df1cec3fb431187de0c426a5c79521ce1eda3d4c20d0f51351e7a781e503be3f922d4c5a91eb22a5c425916b147934a6400832718ee34643908d288efb34fc7ac898913c628343be8a0495f70764720480b87ce202a3dfcafb06423a922d4c9bd15c22a742d48a4a86471efc6a78d6f064635aa3dfc7bf1d6e0c9476c47bf86520c9c75847af8f7e1eba23dc47b1c3a120470f447b88fe11ec23c8e209a8b2b8c4278acc9a7f263c4f48a0b0b5228ba69ecaa914c6189c5204d33959a189c52545a989f23f2a286c50d0b5134465178a1709d228ca684c8b9117e13a44614913922624323c3c06d0f0d33fe1f5830c99ef37743ac8329225133be6e583271a1d33766728cdd064231e258dcb1b1a4920ee415883a87e71cdc1f94ce18fb607a40ee8cb0878726cc4d783c3135532de36b87da995b35ac63f81e91a3d2bb643c891a934710cc21b843915d903060608ea28fdb1fb44d18a3293c341844f08aea91f701ec0d244198836106447d4081810201d2655c8ad1152105c45946918a96127a205c57d0d210ffe1c38d7e87670ecc1ff89bd13ba102c4ea49e1a0c2278420c8b0682e705cc0c0874302752b5e2fa85928ebb45948ac473b95ae33dc0f38ca08adb084c3ae873a88070ba409e43b388060eca10fc285043d0b5e2b682d697c7110c5f147358bea1cd23e3c1b106da1f1a0fcc5bd03f132a653c913e810305e40c0808098df02148588f6d03f90e866508ca70742326a3ddc52f0f752de63fe826096030e6c89747bb9ec60bac84987ba81d303a41bd838116f2082c073454980fa1522515c19b21990186030813e8a23179c28849c384ee09c4468493585ca270a440c88114560f0449a4881877e22021d9d0f116010b5e16b83b295372a6c4d34abd957a31bc4da4941928238541c58d8698eb0f24638c3bf15a92af62068423157931be20589ac98d7068409c4c5185ba2f9256fc40915bd1dbe16e876e989b291c8158aae98830eb441943d587aa416a44ac3bf11292c06572840d160130de51c8a310836264a3c0c781082a10845834c2386f61c7a60cc033007a321a421c73904aa210a60ac097132907fe320865903fd303e1638bb2980b33fc0ed8e5297eb07a40ee8cba8f4b0d5c3d24be7930a106c49149138836244a5f1d0f90bc617b45844bdb851e04e24f3c4f909ee279a49ecb9d1279024676b83870736392c0ed8e14810302440404bd783b632fa4ebc72b1ef911a62348421083e2872234c995083a262a230c46108d1101620e841f080a275a234c4691d6a0e1c7694bd389f2450a5d5c4bd0a252e5e520917915512d5e25e8f30905710444154b419c12339c0ed8e449667329c70f81e31bc52cae04b80c282d313dc0b44b1f819e086a58dc5771a412c5e144802496070a0c0124afd98e607ac6904afb86360c9c76549db921a025c4ed469384ee248a276c69309d92b9e7af8ce5065231e256bc1e503d6385a419c01707f11f7641987dc94bb262404b88b6934710844c74833906609dc13489a294b72874210898a945b15ec2be8d709447207475c8ae493eb0ccc2184137826e084a445c46517e9211e423888a927b0d240c3426f927a09d41378a5a927b2534134893c93d7136443249bb864e3382418c83118ed1a4e34982be8ffb06043fe497594ba25d419283271d2925d66a183231a7d21765508a9d079e254a407ce7d199a07a46f847838f06147c17587b3842e3fe23c1c80f0f06147c4dd47838f06203c2f9851f0b2630947b5872906d2159442e4783901e17cc28f85930aca158c2c8821719461e0c7b0813d06d240ec1b1835912ea006437384310f651e0e1b485f30a3e164c2b2836d0f8a0d8c175835910d20b1c07e83510bca22f44f48a1f0f0643a4800480f86d228b428f8ad713ea27cc7b0821705d60d641b182c71946101c34d90a5031244fc3f583c9141e27ac4078a2295af28b410b870f01b61402516c2170a3e0db465182eb06b20d8c16386e7145a263c50f8a0b117a27a404b90011f7631aa516c2bb14591b9e50b8a050dce262a52ece7f1cf60ca469d4865890a)) (q (ReplayFast.packedGroup 6 0x2c9c3378b3d16d22dbc5ac823b047a2d6a006c0bd002a02e4005807f05fe027c0068374817b002c03f82ff013e0194150800d8116078c0268033055a06a405e8bbb17360c9c66e808518260a545c78697001a03bc5b940bd8116078c2af823d047e2ffa04fc08b009a00cc1568bb903b60ebc05e8efd17de318463186410c921914042865902ee1864378809f01e20a021d7c08b03b62fbc630816486eb019404584fb00160a7c038892714e10a861508c2280e30134019847d093601c2104c133004901fe104807f0a3e08f41d7880306ea114c1d84455831a0a02229c55f00150ec6005866f07362dba140c3271e262ff461d84f3050210842f08f9f0c663cc21d7c2a1163d0dd600582090a3e122c854808b164202e43908b46859f1364276420980fe2e04005407f841242a40a0800b00fe02e485a407f873601fa104c2a10a3e086c05c90a9167a002c045823f10060824589897d17210b261e083cd13a10ad60ad8cf8801b024c033800c84ab2f8c2224209873a002a0fec8f710a222e20e4c51d0b1216aa0abc2550f69048e27c820881ef0a1415a40d588ce08bc0ea40078c9e001c0e44089810a120c15684d902b2055c016872709da1bf430785e10d1e02ec32c8bfd09f2145c37f816d01aa012c0bb400980123482037c821058a004400988188013061418a80091a1e0b746ab848505ca01bc0278c8080df0b746ab806f05da0b947da8c8108ba00c478a86410cb217ec1668f2705a20cec229830f1a6e020c8b581fc80df0ea41d58d671efa117c7da40098076121400486a30c963c52004c485030a0b746ab831505ca32040278123057a0bb403784550942127400482cd07520eac1d78d6706fe34e406b80890cd608a412986730d5e0e64196408980764072004c2dd1aae128401d82ed06760b248b5901d1a6e0b746ab84a11a5e115424a84530cb21aec0fe800901060c3c186845d08da0f4c1628375001e004c6b381d518a23dea037c125009e00ec157848516ce2dac16782d107520eac1d78d671a6e0dfc26c8d3901ae3c5403786410c9202ac044862b0c76063407b4185862a16a418c83210f7e353c2728d0f030a08fc1d841859a1e0b9464080311a82079488c86490c220b740c28d5689cb0b946408faf05ba35c46ab804f09ca08f46a047bf8b520c8469045a99c1a16a46af87bf090a3a1c1728ced05ba34fc0278ebc8b5308f46af87bf1c1a12146dd82e519da00d416e8ebd055e013c7318085046638340d38dbb1cde035c80f43ed888e10c20bec17d07d904c62428130819317642d4405b80b603223f3c2bd0fcd023e0478cfe9457067422190f3002a28aa421c29f108502ce77080b281d30a7c0744b79a1c22de249ec333127913b624184ec87db05bc1f64c918d9e3d1436c829d0c72082407f903897af05ac7514afb831606340c78890898f031c79984c695d32bec70247d38fa617bc2f28ae88fa72a7c2f08aa28eb73dac61284e0881f373c2078db31b0e344c2af87d31b9a0ba43ad8c908fa7373c6c3840f1b66344c2af87d303d2079c6488da71a522f5c0124d29881e36cc6a58dcf0906344c19382bf0d1e19646944d4b881e36cc01f8d868eb7076c0f28d910eb6369a394c69908560f4c8cb440f85c6354c6a541318642021c886813109ae0c84394840f0121354e6e78dcd1b0e356c23c8d468fa7361c6e78d9709b235746d98d551aa632442858d590fa5357628f8dcd1b0e354c648850b0986356e16e8db69aab35546a98c9103d2361a6a9c2e51b0e36cc1748dcd1ab6142c01f847f1b9e354c2764d5b9b66373c6acc3271a25355628f8dcc8eb71d6c6e7851f1b2e344c0428d87090a0ba46488d550436123c05c8db3064e183a3adcd971b9e08041748c911b0e344c3ad8bfd0cbe0b8c34a8db3064e1bf26aacff9094e074426888df050e086c1b582e31b660d9468983270a59354e26c8d969a970b946484d4783d242aa69fc12903ca20b2694c20117fa365a5dbcbb71c2d307e7d4825e8ad73e6c101856a907b20f44c94bd7802a086a300c60118c519360f1864d183d2b3e23c8f788fc71f8c3f24a7181162e7c59182ff0e4129365eb8e248cab29345678a71037e07b432a8fb887030eb41c04225806e0892671c18b21c925364a6827504f62a224a6c95104ee25323bece130716360208ec5d70ba617340078013023912ae2e985cd09561df266fcf3b109d15562f7829704da155484d876490df3dac612886e85f33ec4320869909ae021c17c83d3085533761938f4a99732c0c7c044c388fe07a42618c5898e311fc0f4804f10590146142805098bf1ce42994c458b36317a611c78304352f667f78c22977f01340ed882c8e5300dc8578efc8af72f642be857b1c3d149e7bd846087ff149c1ce83fe8a4f38041c58d7a85670acc293454d95ae15341ae411d8e520472580c4e917550bbe1778fcc852713dc1494abda2861a2431286b71eee031254dc2df20b529ee27c8f31015a40da29bd0e104be14dc013450989ba14224b1ce7b200e37da251c58f09451f9e42c87e6901b2034619482990522a740ca89649053067441445b38bca16ca41dceeb1cf60e1c746413b81ce2602072cf7b1efa039409d482d8062423a02ac055016d1fae55e8a9a8efb095c0e8415d831a025c0ae462d83c6435a2d4c739095d) (ReplayFast.packedGroup 6 0xd3c4e3434585a60cc418a8b7f05ea1a9c336866f05ba2df2169c2d305ca2c52169c33705ca0e6459f424185c60b741728241162a2df45c6869b16e9090612082dd00ce124421b843305a62ea41c5866f024a2ec434f86bf07a215d486042d385c60b74033843708660b4c35186c30cde30e409283d10afa08fc60142d380ce1aac009800f05c6184c339838b024a0e64627843d18ae30a42a183e117ba0fb462882ce84830b8c16e806705ca2d1458c8b2f179e1a8c3258775047e2c92094c3db05a60b7417086e31652019c21b8433048230045d1857d025231648ce83d085a7019c1698c0d1f5e0c5419882e305ca30bc61c8b2f05ea1ab43258c5917510b4e1ea82d3068a1a8c3258481184d0d16337834489030f541a283d500ce147c5d184851dfa07940ed8c011796129c2c342d387aa30845e786a30c96309c169870116510b4e6108bcf0d46192c23c8ba3006e0b4c77e8bcb03ce406460043d580ce3ebc18a833105c60b9424086a30d3a192c35482f5188e0f5459a4481979e19bc5a244758486019a1edc06707b6090c5a843db873a2d7c17282e305ba2c447718b6b16aa2d8c0f48bcf024a3154111414d9616111c1144067829a019c5aa83db05ca2c421edc067029a0b8c5b581e900ce05341718b6b07b62db424082dd0aee2d8c6058eff0cdd0d161748b28829b019c35d8b5e80cf019c0a686bb184d05361ed82dd05c60b9461e8c65169215dc8128bbc80cf0f6c1a282dd05c60b941c4806718622ce46278577204a2ec2033c439072e11d40a6806717f61aa435e447588722cbc5a28b3f179e002c34e90c71669019e1cb839f090210e421b8433005a05345fd8beb230e1a9c2a3866d07a2019c1668b7d00861aca0a6c439086e11d432085fb029a30bc0058c348d67120421c843708662fac2a383d1023e43fa23ac47518ae31645da44758016311c1eacc59175d0d161ed8439086e0d1417482df0d762ca4606804f059a1a743548bfb18220e7c1c4839723522dec60b8c1b1e423e2c199846d08be11d45f483d521d50d161ed91a307b60e6c1ed843708660d1459482e1019e30345e785770d3e1afc1e8839f023e1aca1a2c3db068a1c0662c8ba2868b10e432085fb0d322f3c5fd8c0d18220e7c1c4839716f6305c1a28c1a8dc70b7416f8c20868b0d148d48b4f066621ca359cf8516f5193e359864e8d770e6c1ed46b39e362f3a264c5f509910f6e1ed8c6c8d372f3c35186738c9631621edc3db1781193e2418bc287b70f6c3278c2b16e20c9c3398c3f171219ba339cb710c9e30ac1ed855f03d20b7c634466f887210dc0a6464f8c9e0b8c634464f87b610e462c86410bf6312416e8c3e87b72d345b882e50bfa30aa169c499087210dc0ee8053036e2e5416943418d621b141a085bf07b5193621c8a9708660d5c54e42b784ce218c15b88348c670b8c18b462b855e3d1a314c01506da455c00a836d04ea09a44a344599be20c9c6fd437b88b20dea307c2e502791806007801911f5176e67d8e1b18e23b0a2ecc03b0c523c522e8c19922ed13ee27d85088b5304443988f408b430d5c16f82e10f7514fe2f0907a8a630ab416743858efa0e141cc8d7e8a3b1d9c6df840e8a3731cc0ad8ca0856b323c15a8c828523052414845098fca1f8c57445058a3607640f38e5089f7141427d8509064e146e70e81e11bc1142669081e11a2914163b983270f1113ee0ec81e71a5e0c9c72841579a0a340c0ee8d0e800f001c0ab44e5800e1d8a070c00701c104b6003812c89bb001c43744a1800e317a24ec0070a11122e003853e8277001c09d447d800e1ea222ac00713ad114e003893c881b001c426440b800e20221d8c0070f6d05560038154875f001c3ca43a3800e1372185c00706150dd6003850485ff001c3d342cf800e1eaa156c0070e710176003805c8543001c397429f800e1cb214ac0070e550a0600385308497001c34d4249800e146a073c00701cd015e00380568477001c380422b800e1b8a114c0070bb5061e0038186844f001c3cd41c58ef6284a0c8c41b0322418c7a18fc88307066427b80ab157a1d920bbcf59074105d64a9806d140902661cb809882cb06340c78953002a2382078c18f052e166c33d842101323e8412585a0817b0e6c1ce840e813f25dc50b408b8b5a103a03fc20d1fcd01e620686b280df126c3264007800e0b940c1817500f2176400382dd03060ee417182e5011601bc3c58bdf180e2c8c0f1888080df001c171829f051608fc2e8400d95f6440c576400b866a01ba003c07f000e2da403f800d000e2d0c17f8bb9001600e404f8b8b041213ec40286410c92191432c86190de231846318bef02ca1154858409f801600e4003807f17722c340458c6118c618041d38c6704722fe406b8ba710ca0e8c7ef86410bc219ac11f822b09f6301c7b482490e260714114822709f214ac84f40078016027c01c80bd000e033c590850b01e22eec5cd8327059d03c604581dd0abe0e745c84007817a001c006800b162608fc1d38b4a817b08f4003409f800e003459e8209161d001e0038b5b000e2e7c03f84fb0016157c604400780fe13ec00580070072022c24d809f0815001e045849b00162c9c3378b53007e06e43208b6f16b23bd41248006813f022c01c8327177606e432185ff18b5003603f808b001a))))) (q (q (q (ReplayFast.packedGroup 6 0x339a17ec2a91fb219b2152c1490fc109be43188350ace422a135c26f04d627f2147cde70dae37fa12dc5f310c100ce0198bc5193600b468d412d825a201a12cc5350f6107563f381af05ca3b920d7c8591a3600d46bd414d942e259413a8a9c82070db482e89e706ca0dac41a827921e6115c3d640df8bca46cc40840dd8bae0a3c1a6407f94560fc44d7405f970a3eaa015c5f509b9009e015802700be3c1425381d504b20912015c2e300be14cc02f807f091a017c01585850b4900ae12d84a7035e040c1d187fd004e0ba40224027848605c40c08ba1004e010c07040279e0a129c02f81d504b63f9c10b80270b56422c0158315086225d2015c05f1fce3c14100802b054a37f2015d0071cb239fc7aa8d3a804f017c2538f051742075412c811b048e431421d8141004e00ac7748f7d01b9009e21d84a700be075408d80271efa3c1402f8ba1218a129c0ea811b00563f9c0a0825904b6091c10680dd062a25d4266850106ae0532015c033178a37c2013c05f094e3f9c10a8217087605040ea825904b6046c12380df1e0a06bc2b5802721160c1418a830306020bf4014842d00560372182c36f060e0c1401483830056109c4ba80dc8877129c02f8fe7042e083406f8f05035e123c021899d004e00a433c84e106063ed206ec43b1be237d46f680dd057d10ee78a90070c8239a421d8e7888e70cc4175403d812e066405584731fed00ee01f8c18805f00f401d802e8cdb17ac2f28b0881b314a406b80d88c9f2bc47dc8a548c9b061476c463b990a07a46b845b9916a270c2dc46399c6e3a546fb8f2319a917f649b893309d224b2263c19b098d174605480c71f7640aa25cc4b904e516e646088ed04d2235a25cc577030a41c223ccda51af217446d184790b72367417284b88ba316e41718d9c8b730af46bc8d9d1a0e17f46d244b999160b741718d9f1a8e368a17ac55105e912b62c083a3020500ce01c8033007e31ca16dcf0f05b612b460f44378be2178c41c42798eba1fca0afc06d03161a14344862f0c4a05b484086e4813b02744dc83bf02bd02760af809d137a16e44bc409d86d2269c31c85b910f2057c2f5891d04f20a9c34386fb0d121adc4548357136e02ac1d487930f2e26fc31d84f720ea3f8c8488bb30ba2135c25a84b9058e42b40438be50d3a19b44cf86a90dba027421b4639802a24740af83cf06d626f20afc639222e270432789bf0c72269c0af864c8cdf4014788464f8c9e0d644db464f86da22a40558639134e17c44c58745123a16e4326c3bd137118e64de8369138226f431c891d134e262c13a836b115201b41ab863b915226fc2f7877b136d18e64d3864d06d218e44dc89bf0bde00544548199131613dc212899f04d244041da877b0d0a078c7a64425850e1094174843e8b73269c2dc89c10aca18e48c4836904ce18ec4de45b98b72269a31dc81d0e2d16e62dc83c9137916e61b485b904ee262a2dcc63b185a019400a88a90b7219361ab89b68c770d5c00a88a9137e099c3b286870df626dc427898a8c7326fc0afc111002a22a437782c702be3c944db415f8bde2ecc0af86b88b730664055877b1e221b342dc861d13821ac481986ee8c1317ac05585d08b8f05bc39e45c198ea2b641de8ae284d724a413589ec8b770ebc38f435380320d4a17dc68b05f5161e8dd85351fdd15567b390d88a1b08cc3cc44818232328a23ec03122351066655834988321c5448740558692015223ac1a10e9107061b681b10381086635580130a85017602e8bf681e3080419f821880cf019c078443980ce3242044c067011110de0338554886b019c286443380ce3d221fac06720690fb6033909e87b7019c31d416d80ce05b21eac0670c110d16033863885f7019c38342f580ce1b82120c2ad03a904ee23e828a825340841fa4103891a0a04013406785ea019c17d82410206112409d847502520e745c142f5870e04a209dc33307be2cc409d424188ea0f52081c4350866040c4ea843915de0f6c1a7835b04822b72081c10305ea0ccc17dc129073a11d409483db16fe2e4c241876a85eb10c4081c3db05ea0db40818359087210cc4e38acd012e23fa17ac2f5002a0bec1ad847502520f6c21c8433138e2b344b7832501ea2e1a17dc36505eb11d42e384370866040c1b7834515aa26f4570864d05aa0bec1f682f516f90fb61ed85c702b630d417ac2f51f950bee23a858707b5040e21c843307da0bec55481030901161e5c9815b18b9120621c843315e9040e21c8433138e019c2a085c10b76040a1f6c129057a0ce21eac12907aa0e545c343d5873a04a21a2c12907b60c9c1928c5c85eb0f6c09480390c9d090604b890882530f6c1208129068a2dec033843907aa0d5c1b0836b06d20fb44db80f505ea25821f6c43907da272461384e913990fb621c80971202468448143d5887210cc1ea89c700ce15042e085bb02b610e42198af50b621c6c3458c3315510f56219834f07aa26f40ad843118350f561ac843307aa276461384e913b90f561ac835b0866025c48591a1121d0d161ed843708660d144e789a3069e0d6c56a809712090d1621c843706c20dac1ab89c51596025c47e42f5847e1cfa120c12904810b4e78490be84830f6c120831506620cdc169834507aa056c62182f50d4e19b433782dd18690f5621c843306c2) (q (ReplayFast.packedGroup 6 0x546518215023214021bac53f17ca0a1428041038aca161a05bc215002a0dac87980d106b60b8c06780b906ea1a74218823f07de02dc628848b020618e205bc2e306d6033c00a836d016e0fbc06d80fd080a1f121bac21509220d6c1b5836d0bee0dd230bc69d1bb916be8a380db09d2344438b8a10864b386469183251c0d16160a0801f183910fe21f8567003e422a262c4c50b03061430b4293832a0a4a202c4e908850d36202834c8adb0db406d454f810a412c5fe425f9f9a1ad47d94027804e097a29bc0bd229d12b62118442893b0c84708448d8d4e1c8a22cc04112e64022201c03f1e290e0e89a85ae853f0a7c28e433f912a226a115c96d077e25c2090c4591a31007e12182e30472048400f823f091a08aa090c51f003e100c11f848d02421c3a15cc3c1079a241a135c01900224022115d0c1107d007e28f801e822f25fc036890e803f0b7c00f821b06d6100c87981170b0216142a0822b0baa0ae413587ad0b360cfc1ad83b90b0e12740bc83651ff90ae6121801f04360dac06780b9022e3dcc11f84790732255c31c422b8456007c10d835b06d6132c08b836505710cfe3d682790c6e104c2d8871b2362198215cc21b019e02e47b98403047e1234346869d086218e43198834822f08fc2c0801f0996045a0aac1e50ca1007e00f84cb02aa08fc2c082e905c608e45bc824300890556100833f0b02161411f848d095a0e8c1068536803f0ba42468201067e132c10a85850a9e08341158281002e14cc00d84cb05720e0c201824302aa068c1718449003d153e100833f0a9e140c348454f891a08e42c08201067e132c107822b002e090c36e8201067e132c246822b002e45cc2a7856c8dbb0b7c2c346c394ee09a4556403180621c4421e4403848608fc201454f85c60112101c51f04050dd61ba854e8d7f06640c788ae8a4f02ac268c4f71e7a3f8a017c02f1af50e561ef898100420c3216bc2d705c620c216bc395091a149c08a80b709a21afc86082d68d7f3ebc09e80b70499149e666900719310e5618a82e3199a31dc1ca833319b2334404383611e3e1ca4347439585c633341ca8cd484c3149c23080e30b9d009e01382608d7b14ac811469380da3c422dac5b50b7e145a2b8ca630aba2ac2263c1a12125090638b898e8317082c3a4824082c7246c349891481cf02ac27b84c681b728dc06d8933141a26441378a0281b7264406d8a2901ce0ef451740e7941a1af445f835706c2288450c80ab012e2d8451b40db8d7e068406d8565051216a206dc6bf034204443e3842d02c6099c4fb873f17ca08bc2b880db1e16062c07d874301cd058e36186bd117e1afc5068a370842059c344863502c6025c1b08a188d871af445f818d0d7e283451b84210a8e03b439f8267106e166c50146bf945e10547ac8a0c84df052413746bd802a0dac82b44878a86121a219c1490b3610ca1c0c57d1d01039e0c380e707011ae671086b905d23b7a35dc1e708591ae635c8e990966079c35946b985ca0094099885e8d6741c42c8842c8d53121488f46a795fa079c0f28c80801300246b745198292146234fc42308ed01de377828900ed1a7640e88491445170e6028b32860b063404b8304854f09dc25e875f054e170c386469b862a11a223acf6113e611d2345c60b209a081a339c5e317ae41a2336c39f1f0d18b63588c0e8c03349c69c81dd1a2d17c657385f086033b5c18045f198fe26ec67c449b8932126c72345db8afa10b22e4ce1103d233c22b5c31d232d11f600a81b10c0108462ed8eda82ff06740cd88ec8197002c65940c98192084202ac0cb00a901c60f18070800f05e4003417d874605fa0bdc17b02f906be3f381ae86a717bc336418b801e0d4a01fc03f08f905960c5816485f30c8417c4121824215aa282c1e90c59102e3d087ae8423084420543118a0a1dca09fc3a30621043e087813e8b4b0cdc49a453f802a0a2a21acd6f00120c8a216c42d08691076274841d0887219c7e2442d885a0da4518442d941e110c216448f882e43ea240c5e31f8d10d621a8a39132612041b58434890328d450788c11df20d8450d4435941e10b65188c371eb10d3604e842115bd09be619903f0a3104762168953023a3d644b2411d92d602744a98c330d061bcc216834d04ce04744b385e104de150421a85b0885b25ac210809c869b25ac04e842112a630cc34186f30d020a5c240836b112617d408e8967129e166c3bc85c9085a42441a6442d8a8217842164481813a25ac4b485470842254c2e484358b36253a216c4b3085a10d221dc26704dd10b62a8858a86bb179c5ab434d86ae258208ec2b706d225944a98ee10d121b544a9836912ca17c41b6889303321114209896a822b0da408a80b714360f2450b411585c60b9405b8ca30b82085c08c40b785c6164424882c50022045439a821906d606c456b835d06ae02dc8c0816f0e6e1d6a05bc2e30b223ebc08a83570e6a1244162801108920b9409e8ad7023a003c1b581b106ba1d6c4058187016e082c6518a14822b0d342168791022910b6171834d18a216447d782e5027a109c41a86e6884f0854240434d85c616447d782e5027a14b208ac2e305ca16447d7813d184a0b742968c510aca01d40c0876f106a045451183ef228d0c1e23283a310650c16274853e86070e7423c4301904a) (ReplayFast.packedGroup 6 0x3f422b836514fe0274068811c81fb13e4133801506d643cc2f687ad136a2a2c2b3814906b60d94557882b015a10e422240f7802a01c44cb8a47127228ec068d0630da218c428c406f80e20284068871706ca0d6c00a836b21e601bc5238a3f141228f2037c0710142034438b85ed002a0dac87984450da61bec36786b11e8a0d941ad85750006033c798806f07960472037c4bb09f2115c6268aaf05da1fbc7dc806f085103461b2836b0d3902860388365103a0344050836506b60dac03880f70c5242940bb40f780060db438b8a9f01ee0bb477440d186ca0d6c038836d01a218dc00a836b21e6099c142881d088a1c5c3678a6514861fd455540f7958e290c4d8874d1555032e21886168143034400180cf233e0bac1b2836b00e2132c46f80a101960e82068c07106da005413e80d101ee01c400a836d04fa034407e83cf158903f623783cf13bd03de1e78b0881a300541b68921130611bc4ad407186b60dac08c80d11586178400a8959135e282c07e8003019e02e410a807104f2050c5548a41015a13dc28a8b970dfe1bd40de81df03c23d1407b8ce51906134481480ff0072136c18d8ce30ec101c61b58aa9148202b42f085750006033c05c812b028e336473f8d43172e01c4268836506362a720a3c36b028713a41b28a9c82570dac5548a41015a13dc2f08817002a256440989af21e6000c142858514c61d5c69e8105207a06fc33386691e8a135c5e484e90ce21adc37a81470296094412986bd0a2d046610a836b023228cc068801512fe0d9c34386fb0d023d1434486b70006033c52c874706b60d9457a878f15ca3ee417681e30851046600a836b02320344879836d02560d94688412b86d61fb4221411981a200541b590f30256050c13a891f095a04620a1c36b228613dc27c821506b62942095c35b01a213a408c83670d023d1413a80fd002a0dac87980cf06ca2b3427b83b50966085452587ef1f7229bc0de82851945046600a8365023903f606880fd0bc20dac08c8a0b135e2b0425e835b06ca2aa454e84f709d2108c28886f70de6425c542411981a203f400a836b0fa243cc1b691010d0e1bec08c914309d20d6c1b28d451a21046600a836b21e61f4488084f709f2046410a8a5682331a1c37d80fd06d60d6c1b28a1f16022b3207ec01506d643cc5198ac3160e1d7c27b835b15e903461b5836d157e0db41b5801512f6036c13a836b06da2764582835b06ca2b8454a842302ce1a0c37986890c6a2c743bc8321042a1a32066cf5906ca2492065cf590836105c04e40b79c32347c1938e0280070d94001408f87320e5c20740058fee372a001c005000602dc16e82e306d600543eb80cf002a14fc38788450d65001600182dd06b60b8c1b580cf002a0014628807502e2023c0668215091644a45088a051256282c4f380ca819b0b8c05b8003000a314416e807502e2023c1ad859104ce033c10a848b2252279c7f9408f819e0db406d9129042a122a002c2e3016e000c2c8826706b6033c002808f2251032e0cb8456811f06f406880cd0b22099c1b58015042a001c25581870b16177404787f107421e8c06585150dfe1bd436a8f45172e12040cb886b1f7224e2065c3a1002a13dc4358374811f0dac00a80cb011e0474414863917a621b2065c36b002a02840659143032a06744bf40cb89ee13e452940a1802a0db44c18aff078a2c12047c14306d600541b68351011e2be452a864f15e225ec0838669032a2f22047c36b06ea3fca002c35b06d600541b680db10d21f1407e869b0e2e24c41498a1e80070dac00a800304ca02dc171859104ce000c1b5836d0fda16ba001c2dd05c6033c0028003011e02848dd80cb0eb20c8419487db00163772065c2dd011e028403a817105c602dc2c88215000d0286213808f80060dac00a836d10b613a44978886800700541b5852d0006109c2c38638800708540688c51002a047400280b705c6000c2138591091608f42824003802a314441a836b1052034408e82dd06b60b8c067836d0172195425e800315c62b4442e8a730b2a293a001c3a900ea122c07f8759192632744258f2722021a8c342861b0c5e000c09584310a35001616e82e3019e02e431381e903ba034408c80cb075231440478639096e08542458759195e3ec42fc8641000a0282047c11905c602dc06786270b220344066835b06d6085404740cb842a0b8c05b81190b220344066862703ba079c1ad836b019e0054047811d0c721fc40e1886d0d023d147dc8acd078a2b2a047c1dd03d20c740478cfb197618ec0038321030e202c678408f811e061c0038759196a0c841c480cb1961023e047869106420e24674880b19e51a461c48c7c811f023c2188cad064233aa18ec1e9063a0ca4642913318f60e240038c7d011e061a213c2e3019e314429f84268c4f02dc1ad82e306d60db408c859104ce161c31c800906520c8410a868d0742290c5558c510c4e2992346c36b002a0db438b897b14aa2bc4582819521ea40aa31cc36b002a0db408e83cb15c1161e1ad836b002a161c08e86390eda13dc1e58acc8c7300541b58633823a0f2c54e458785c602dc2c8835b06d613a400483290642161c56185ed042a291c53d8aae8b0f099c1ad836b002a1c5c1ba876d12fd0dd627b84f9234d046616e82e306d600541ba836b019e))) (q (ReplayFast.packedGroup 6 0xa1c04e816503a60da41ab8a9f20da2a5a143c841068a085c1a284cf0c660d6454b81d3153a066c51e83731f72199c33486710c4a1adc788900100ca0b1c17586ef022a2a64133828720fa297a1b9c633037a1da44254345908207643198345153905160548149028a1a2a1a2c205077a2a6214cc3bf154101e6055807882d302ac0b4410188363ecc36886f30c621b3c33b86d90bc60a6484b908702923f242cd867d012616c42948101068a0f54053854e837306e488c8dca83830dcc0df40f1838203c207ec18d01f900ce1d1803285af08fc16b4055811a0152003c171000d14ae35c8d0080cf1794033417582ea074a183c45d060d0e36882838c87b313a44ad407f85da0f6201dc3f1145600ec03f437386e6086a0e6c1cd00b5118e516878c81e303c402d404585860112200d0c905ca1602169c0cf05d5021e06d82a91eb21a2434386250d6e1bec169808708260a82169c4131449021e7ac869b20fe3f34382802d132a021c20082d30ad503a606d80e907c2263c4c689890c6e3f52074c46314220a8451280e91fb5118e29583cf140e282c055841b08c514ae7ed8fff0d12287c3b88326868b0a7405483448703151c51942498a1633e465089eb198502662bb8380807f0e7c04c403b83320922017c03b007e00ba1d3cdc7074e3b720d8c3c5150e2ecc540413f83621522001c003027d04ae001812a8a4b000c35f41178006045a0bfc00302fd0c1e0d88306825b06c4096425b8006096a03fc00300fd146e0d885248693000c1a4409f8006027a094c1b102510036001800c83fb000c0fe45198362201a288c1b10a9902060d880808a0b000c48944db8006342220cc00308310fde0d883f689af000c3b744d183623102264c00313b5130e0d88bda8963000c421449f8006297224dc0030b71125e0d888328917000c423448983622212240c00310a511fe0018854862706c4189446783621d4217fc00305fd112e0d8849e834b06c40d243f180060fc21eec00307b9005e0d88016875b06c41d641138362044a0d1c003034510e60018898884f000c462441780061cca014c1b100510f8e00188b887c3000c44f43cf800622da1e2c00311b50e86001888e871f000c450438b8006233a1c4c00311910e0e00188c686eb000c45d436f8006238a1b6c00311390dae001890c86cf000c4854365800623aa1aec00311e10d6e00188d286a3000c47a433f800623e2193c00311790c7600188d48637000c47942f18006232a164c00311190ae600188cc854f000c44b42a18006230a14ac00311b10a4e00188d084f7000c453427980062292138c0031111099600188a284a3000c4584249800622b2118c003122108ae00188908437000c4724219800623a210ac00311d907de00188aa83bf000c45941d980060dba0ebc00311b9074e00188e08393000c48741c3800623ba0dfc00311cd06c600181b081430a6405040719946007c0df8cdb00e2329a0dfce3d070505de0bb84c8824f14041b0824d024e090c23c883f07320c0c29a8e7b05e23ba2093c50106c2093400181bf003e0d5c17282dd1f5e086423c81c3024e025c16441c3910608ac1c581831bea3a0c74784c319a506fe15c833e833b1e7c194882e832f08c40e74177803e1cd2044c085064e120c0448b8e827f2b8c09f88f482db066c8228f1082c71b0c138827714c1051e1b485008287016426785f309b904fe88286cc81a3126c068412b916e3d6445e411982c61f6441e40fd812e406a07bcbb31f9602542738f7881d33f4478840d188fe075a067c2890c1e0b8c3e740cd89121aa2050c14902d9016e001821a802702cc05085cf0e3e14dc6c680cf03d202e400984a700b63dcc2998201041a006c06685cd0ba614e42c1857305421f2c09d853f07a63c0c263851f10be0dbc18a900701a23d5436b8d4881a3364c1cf8e60819b129c38f87f9019a07247bd405b894e016c38f85cf04ae2f941418285071e09242d58bd90b76000c22483e305fd004e29b80cf03d202e428f84b11efe3bb47fc8537019e07a405c871f0b9e016c00985890b5617dc225818707c603a2009c1d300c612bc7768537019e07a405c871f0b9e08a41f082a100260084114821f1eba3e6a067c0bd191a339a059c2e1014202cc6c640cd8e3e173c14a822907c22f6205cc0bd17d902ce02c84af0e3e173c58190a31f02082c2338bd907c6139401240a1837a14dc0ed80bd014202cc1749140816706f40ed80a103ba0e7c1748dae814332345a0407183b232ea037ce991d020c647454033827e1cea00acf1f0dfa31da001c0a100e201bc2f680150006033c05c82150066278c50889fd0ade26243de84f903ee106c8318c4503223c347de86cf013619dc1f68615210e14ac24b8be081430054038836b0fda3d62037c56d002b0854038836b002a0db405085ed00de033487980d101661c5c34386fb01ee0f3c1538bab06ba16b449d40f786d60d944f040d18bda0dac00a90f301fa111436986fb01a2005407b83cf148a13e422b836515410346564835d148d03360378071002a033406880fd86ca20aa068c01500e2028403780cd06d643cc2f684450da61bec07b87d904f62b24068894c81ef24e41ae895c819b09dc13a8be71eb101be03780f704ea0054066807081ef01bc00a836b21e6028403880f709f2) (q (ReplayFast.packedGroup 6 0xe2c0d3859b0292403c21185e50b66133c5d68f551c2d077e1c7827903be09ec14e84fd0b36179417d83dc83eb0bb401c80d1035e045401282170a3e33dc21a81bd0306025c8b582851332245c1e3899a83e70bb401c80d1035e045411e80251dca0034133850b00a2027408e83dd0d0a1a2432b8625039e11fc055806d017e092415a81f502b627ac64441d39f7207cc0368388839f027408a8039047a03440128ee5042e142c14284cf030644a43ce89eb176d06be1b4803d10d1069e17882c9078e0ae20a1c6b713fe27945098ce31f72093c1a1411586d227d2068c0390506085c176836901a201440878a6f1a66285a087c69d1eb1034610b803901a2015603e807b09120152068c51f05da0da401e821700720a0c0c180ca818300ec21b8f59088a0f0c36780971e8a0dbc1c187ef0525015602a84e48073147c060836900720b940ba40c1807204541768369007b1a6c09581a7131e282c01e8a1e80731e0c01c81cf00f604b40d7806506d2147c28582e1026203042ba81430d3a27d427d80b701a20c8a060c03906d20b8410b807b025a0194060822f021e2f9411c822d10ad073e032836905da027410b803b00a206ee0dd86890c4a073c7ac8fff06923c4456941cf959a0d442e88a4a837730cc7e78ae480731e0c135830f09be119426990ef06d2019428f82ed042e43cc7f4803909f61a6c09581a7143e17444f440398072218c11088348073142c01b803909da401c6fd41a79eb226243398a10832f1a6c0ac849f012e090200dc01b0761064e04681868307074444581ce818332a4895849b0fba10dc0604159879e1c5c1934131860600da063cae30d9a0d42053c0a7018d026e2f982850ffd02667ff809c812331cc1908c9e80b30fec0ce879f063e3a2201cc0390fd100de00582e9006a002c73f8df1051a39f40d380991a7600dc02c847902b6056472c808509b202445ae8bfd040204c473480d71f62190432486450d32186437881831cee3ba46298bfb1e2e026c15880530981060e73c8e7b05c20f7c73a82af0932181436d80530a5238c474090a304fe45ca098c035013234ec02c847902b6024473c8e7b16ca00d46f8828d1cfe026469d80911cf2016423c8e591f62191437886490c32190434c8ef52176091c0ac80371cfa39dc7748c5317f63c5c04d835f0981024601a80590121026e04286410c92196434c861917fa2fec04d84fd0cde182a048c371107d016601a800b1be239fc69d80410262060c73d89751cb2024428482e100b22e64513883b1cf639f481d8e810b2215dc2d68aea830737c473f8d3b1cb23d54218820106d2016a098c035001639fc09883331cee37c469d836105f104c618a80411be239fc69d8e7b06723964048850900b204b45cc409189b202442d682431d01026601a8d3b006a002c04c89751be200dc73f81831cb102666f880371cfe04c472c8099062a060e23590b0813337c401b8e7d03060b8473a849901322f442848059025a431204cc2430131060e774809c826337c401b8e7f02620c541998e7708d642fa098ce7d1cfe04c437686ad0d460b8473a849903260cec0c1809d1dd20e5441f41839be20a3473e8e810b2215dc25f82511366060c04e41939cfa12641658bfb07520eac73b8e7907be45cc780824482632cb46f8403585ca002e66c8c9918ee32f400582011ea9002e65e819703a6065c16b8cd7026215040388ff9199e12640de8193199a31dc01a8cd1066207fc5fe916b0376190432486450bf6186437882bf19aa002c5e38cd283ff2d7463b4035832e0b5c66b81310a8201c47fc8ccf093206f463b81bb03fe0c8426c803703763d543a987d51fbe27ac32480a90b3e143c30c8123006a1c2c332419798ee04c40c98ccd19b60a6423c86cb0c820a1c66b853b197a3d541008ff9199e0abc24c82b317c2334c29185291996065c628837e8533064c6668cdb18ee04c424281a705c6335c29d81bb0c8208dc6658cbd0a5213647aa82011ff21634667413198ee0a1c66b84850326333488681310c8617fc14c86ab19b615dc60582dd199d0afe26c8193199a0ca438e803519b63ebc23c4299a21a192430c8cbd03263334021847905323354194803485330a1c66b8193199a010c23c910d0c8617fc24287c10326333424882dd0b4a333c60585750ad2049a143c19305c63332098c193199a0cdc1988cd502623342112c3211aa100d60ad80352161064e0c98cd883a7090c23c419383a60af42a08c99032631dc64c80710abd074e1cd8cda802b2ff432f86950029064e4188c77032606f4666803909060afc34786970cb2186c65e8bfd044a13cc0548123031a11020c9c83118ee333464c8cbd007227aa0bac69d08620fba08dc1850012193418f8eca820b2e7422991b5030d01460288a9905322a8c082811d050e109452f829b03a60d5c54b80ab00a22a64084809d02ca0da454f84f70aba1f4c2198a7e820b01441e08a9880a3041414381d306ae2f9454b82c700a22a841b48a9f140a337c5d94051820a0a1c212811d013a059408d80f500a229fc10e867b15450416502810502ea0a24502810502ea0a1c550834500ca08f42634175850e30b403282e90e6a0d145504105850e04741ab8a9714be04140e98193106a05d45028f110c4218bc37280f501390dce08a8782868b) (ReplayFast.packedGroup 6 0x48c02690310cee2a240fc83ec845b0ef455a422193660d845508a8902ce08541828ac8842f02e4098c2e50a6d02e601b813105ca15f405c4131806e164417286bb017101be07b8bfc806f019401b81310736085c6fe845900f6019401b82bd025a01bc803421780ca090c09840e78afa039a0d8c57502c61f7a0cfc1991fa60a8a07bc20100b5019e07b87ed00ce284407b8f59146503de033836106ae0a845128a1d0156265406d8a110bde0a8404b8ff68133084c02d406780ce036c2f080f7131202640cf833b010f26244c7803b010e03a207bc0670076036c2ba811f01ee3ffc1e781b1140e0d3c33980508363418c36986fb0c46106c2f084f7015641ac59d8bd51e2241d404a8ace81ef019c01d857501b6047c1938a0b01323f6c0cf8689067613dc27787550d6e03dc074419f8ca63ffc1a78a1e8133019c0cf8099142d067e033803b01cb036c34d840480cf036c1b0835700ce284c4c683751df2281a033c5f500ce11b422f854b0a35019e0d883611f1e10bc2fa81a101ca067c033859321160c1c17481790e81067e225851080cf158c0d0819f06c2085c06d84f71f1e10bc212845d00ce03b48d285c7027e0c2424b421781b613dc2f083cf13120144055818d012e2cda033c0db042e13a404e89f100ce27fa10bc0db22fa3fd41f041b1834215942d44003800606c2074c00301d1073600181cc810f000c04341ff8006149206dc00301b507f600182fc83ef000c1a941f5800617f20f9c00304a907ae00181fc83bf000c25141dd8006136a0ecc00309ad075e001894283ab000c2bc41d3800616aa0e8c0030c6d073e00190f88377000c7ce41b9800617da0d7c0030871069e0018aaa833b000c4ec419780060d9a0c9c00306c9060e00189b082db000c532416780062b120afc003157d05660018a86828f000c55c4143800608c208dc003152904560018a7c8227000c40d41078006207a06fc00312b503460018ab28197000c57040c180062a4204dc003158d02460018b0480b7000c02d408b8006076202cc00307b2257a027c003023a25fc274897a807b044c12e4039815202945f94033800609f2011cb170b21000e1b18002800f2ccc5fa85c28007000c01e800706d20a0c14485c11f2a008c10b81d080470da4011809b0a3e032a011c065000600f4003805106d20d6414482670072205438b40078136147c003804f00ca0b942008d1d03ba008c0198007000600f41b4804f05ca0c5c290828321461c0c10583e909c9008e04d80070a3e013c0328401000600f41728d1d03ba0a0c01182172145008e011852f1c91013e04d851f000e013c3ac9129030a0c84670404f8136000c1ac803d05120da4027828313c20164264821701823e540e84059800600f4027828906d2278404d851f086232b2027c09b0006147c003823f046608f406884c505ba0164200818500123b1473980051d96387402780d7019a0ac202cc09b0a3e001c2bb8059012207a40458d248123024464240d18a3e001c03282e5018f10042bb82728137000c01e828904ce10b41ac836901361a6c0cb80bf82b202fc50f8609141502fe2f4871706aa02ac503409b86d2000c13386e6807b0da4001823f017e00f428f821700062c5c2e5809b019502fe01e851f017e466c32840bf847e000a01ec147007a000a048c3210a55022e1908e2080b31724766400380060dcc1b48007011610c402c819d1d29022e0018783012212cc003808b0be6164c61285911ed6158c14084910f91022e045809103d6176a048c00701220b8c08d83690861024628f85808117001c001842905c64324285857d011613fc216844f0b221bb47d7864b03aa1dd40dc408b8122329201ccacd06a22b8c50b80ab04ee031a001c36900760d641748065000e085c05f8051000616447b5854100720adc03e807b08620fdc1d98f5915ca037c56e403980720d441c68ae48073027438b846f083205b45694003817e014410b835905c20da40328039000644ac5f2808b04ee2922001c0bf00ca0da41708359042e00e404e8051082a000a01cc05100721c5c001403980a244ac5f28a491eb200e205fc36905ca001c218831681173e4404e403984ee2b8a019cd2d1a620c64695400786b2147c01c803301a2003410b82ed06d2001c028809d023a284c0dd806d06b900e60688039047e3cac01ec50d05161ecc5f24033822a034401c8025047a08fc10b826705da059c259808b000f045401c80d1004a085c176852106d2068c01e8cf7000e060c2558033032612c2045cee5001a014404e811d052e0f7434486810c4a3d140a181a70156057c03680bf020e092415a8adb02b6022a0d3c38903ae0c6c0838ce282cf034401c821704ce0bb40d781670aa217140d38051013a04740e783dd05161a1434086571e8a074c0de826301fe1e1c19f85530635069e0b382ed0072034410b81f503be069c0fb85530aba0944142826483bf086c2a9855d042a0a1414941a78b7a16dc13383dd0d021a0c33b86f30b2e0bc4213838b082e15642ab8149201e108c2d98d6113f22eb20b3c2ed0072034408a821704ce07cc0fa81df034e0b241b683a104560a7427e85e502ce166c17d41a784ce077c00681a707060f1410d829d09fa02b40a4810707ad069e13381df07ba1a2434086830d6e19dc379902b084e)))) (q (q (ReplayFast.packedGroup 6 0xb44d7801d005a2b040e78059012a12f410c805d12b227bc03c8aa9109e1be437f87090d6e2ecc1638be520b629e42a8807f0afd01e600e802d158227bc02c809504320d3c16a8dc500a2298c8c18a411e060bb404686ff00f22eaa046c097083e18d431286af018a0cb40b5839d02b901fe2a38ac280f313a4561405d803a047c80b402d80b20f24016821515760ff47d986cf0d62017411682151b8a2f946078aac80bb025402c805d079205fc2f68215005a2aec1fe8fb32022291403c84b709761b4c37d86cf0d8a1ac4413882314ce0a6c1de8ab5022201fc55684f717660bbc16383b920ea07e417a407f805a2aec05a807f0b322b2203cc215005a2aec1fe8fb30da61bec36786c5167616d455680b500f208b403fd051038e03741b8807e80f300b455d8dc5156a053c544407785d2085a02ec01d202d016600e815f0792059a02bc05b040201567aa8e5c805313dc77b401d803a0292010c4f717663cec77b401d803a00a418a80950fd60d5c02a802100ae2b2455d821500f22ab202bc16d09d22eac37f86350c4a19fc3578057012e04040c680c5065e2a9c0b591090722057202bc36f0efe06fa02ac1930306026c0d381470efe1b2431180fc8043060c4da89a90e9e26b200ec029062a1fac02a85f5012a10bc7c78357003a008428e846108b225cc02182e321d63ed410f87771bb9008618a837d06f610340108949062d007618a842f0fd615048b9801d00ae025c6b68d6500b20f040dd84e9156d015e0c981c3038213a4768401d830626d44d4801d135901560148095062a15942fa835706160154323810305ba0b842624055862a0b7c2fa807502e210bc226402980ae0d5c01480550aca01740d68ad680bb015c1ab802900aa15942fa84cd0996005c11482df23760ddc0784055805a02541e680ef01be246c08089548053015c088802900f6077a014c0570222077c04a805700ee00b402e831500aa044417481330052061425e81930306025c39882e5095e048c3c2405d83423d0403e807b075a092c0b9805a80ab015c7ca81a1012a01547a082e900fa01ec18883ad0316016a02ac05700ee00b418a81a106ae025402e8029026601541ef83eb212a092c16f82dd011a0c8c2f8830f0aee07a45bb8e2080ab04440d082ab05b2146407d812906120412014c1111f2a06841ab84c708fa015403e80af061e00a422e8379058a1684155405d80ae01dc0168111012a077c03282e9080212f40c981830136063404b84230bbe3fc40ac405782d205841188221084a0d5c02b81c304360dbc14985e109d213dc14d855d07ea166c1e2405782d208c41108357084a058402b84e9136a2adc5578a69031a025c055829b02120f6c0a48a8a80af05a41188221034217d404a805d02a2061c0a982e900ae0a2426e831082a7054402d84250342033c2fa81df03020434113872507f2140c2d1844b098905460bc815102a604fc0efcc6b047a3eaa0c3c23100b6083c2ea85d702d208840d080cf07f2061c1d7810d0492117c29a834b03be08f442f405d862a08c402d8169044217d41ab8f8f084a068406783e707be0f94298805d0bae083c3638187003209241a5801f0a790926174812f15ad017606780950452084c02e824905d20a2427d424985d6160c4f9423182c20d5c2f38095097a08c40b684e90846144c37b86f3212e0f140808a8084630efc4d5416d8386040455741618136060c2118193012e0634068816902da00b42ef854702c205620b6c1930306025c0c6842506ae05b40d3829b021202ac1ed814902b105a60b480df078203420b4c16904620f0455b423182d2003404a823104920d5c1b7424984f6108c27485e109ee145437b86f3212e0f12118c4e90bc201b4118887106ae26a2118c4e90bc2108c595861f0c4a1bcc37f8fd682d30034077895f1236025c0b4835712a9025650880db079e262404a8a05060a27f203cc59900f1025604a8248814b0d84028409581b60f3c11885e70f721ef44fe8a11131202942cd8c45060a106c831814909ce014436786d1069e19dc3798a07210a16c412f8529012908c606d8a11079e27f41188a05060a2622118c361046109261b08a0a814b05242f0841b0149090619b82ea846308c449583cb141508c6216828900cd08be1a7897084570d3c028420788461a7c37f87191fad06be22b85bf091d06b611f864681df0db413881af01de13a4211822b001a110a077c1ad01de0a9a0d6c2711ffe08aa080c0fd1e66213a077c3610239029605280ef035903ce7b5801f0cf102967d986d10c62066c08080f31f3d025627484e3040e17b431f863d0c26181c04a906b06aa029417b40959f661b4c37d86230d9e1ac40cd80950dd62ecc42782231e21029e03480a6840f12d427a8fbc83f313542cc859d1e31071e16a82aa832300dc005404d838e01343064145830a3872091c39d1c9d02a6283805a812702dc1948fc2805b0854413882302ce0f4c1108ac102fe17b456489b320c6106c36786d10cee18c4379802d04022a2433e8c450b360c140c882911f3e136436b8bfd09ce16c404a80d704be197432d85450a9e2ab430186df008e141c1798495174900b60b38a4509f22b2410a8221158226cc83186cf1e8a106c2528823104e2f3401680930da61bec2f690a10152081c26c814509ce) (q (ReplayFast.packedGroup 6 0x34341738d0a81a3320c15a90b1198d031e5fe80b980ae332464483931981029e02b81e703ca33147aa8cfc806b029c11b823305c6015c02d8201017200d404880c580ae12340f48e971eaa396a05cc0a7000608e411b823305c6087402b8591027a01d405bc27504ee0172057c057086210ac02282c1066a1342038c0af073601c202ac057014607a402a40b5804e074a053c2370472029a059c1770f4902be02b88011e9e2692053c233017a029c0a08875015b190432c808c814f015c04840a398f233945fe8cbe812304f403a408d811a079469d8e7f00de3962046c05718f233940378cbe803b007402bc2e5011a02440998057014e0ba403d803700ce000c216812d046e090c13684b90926102c4f8408d811a024402b805b00f601f458182e905ca0b8405380ab004301941338003162e10b42f580a5047e031c11f806504ce000c58b842d0bd6029434d805b00f601f40978135015e1224186813f09ca03ac05183df033e077401040ab816a3c0c272887d08cd029e02b8065069e0d8404d40a5838a0f8a046c08d00ca064402b8091034211c406d806700061f7424d87cd1df20d84895408d85d202e4052809100fa1aac048805700ce0ba40328191085a0b84001826d00f6101c2be83a9144e023474e84511c81029602b809100ce10b4032819101b60d3c1708aa5093632a407387de813700ec074409180ea015e02d809105ca015c032807b0322079c174809b200e023409684008137080402a409180ae04cc172823f0165015675b80551a9d01de00184d91eaa055c89d86010d96035c32085d90cb207ec1d290f680af0b9422c8065004a064402b807703ce007c046d007073a33ba02bc065004a06440f38077003e3adc02b8d4e80f30a8c82081fe80eb01e41b0808d00ea000c0ca80db1fb21a2404d89950122287204dc00300ea0654072809d01b63f643448635013603d47cf89fe8137000c03a819501ca296a048c69b08ed0236150807900ea000c0ca80db06c210741f1407980ea0f2c5198003131e09bc500407580ea24c40018f59082624da03ac00306c203bc0cc893701b607d408e869b08850186120808a805313a40c784ac804f007c265858f05be016c013807511be0604109402785c6133400f807901e6018402d82010076000c16f858f01da12cc0138315069e0234225851b0bba0aa434486870c6a1bec0488339046e0eec79083d300521b5c04d86d7051e34d417c8e5e8137401c1cd8dea8123007c28d85dd000603b425982ed00530254048809b005206748d7811a8137271c8d78a9281232bd40e48527012102567ac83bd082610544e9408d88da1384199826080c3016c0bb82df06c2009e17480270116007c2c784cb00c2017c09b4061803e0b8c013808b211615840068261003e163c07984cd05c60ba412d851b09c2022c8458561087e01e4224880b169e12843a5800308761eb420e806101b5009e04a82e305d23c0c2838357011a159c7fd80270862000c34e8f59029a17c40aa80b6811b00ec1768079003e0b8c29989730006163c03384310d3a3d6423084550bba0aa4344809b04d229bc18e808d1341026e4ba8962812b08dc03cc01f05c6091416f87fb23762f9485d405d92ba248c4c2880d12a101664a589451ffe2462028c2a5140100b60a1825106d614147ab4021874e3aca00ec347101d000e0108059005a000c03c801d07fa3ecc36886310d9e1b1435883bd00a226ac55b80a5150501461db86ef040a0dc41638bb3155e44244d4401d8042016400e802d000601e41fe8fb30d9e1b1435883cb00ba0144330895f12360d3c884887f06e22ecc16391ba80f30f4c0cd81d103ae0f2c1de80df01a20edc377820506e20b1c0d3844501561b3c1a0814b0305000e01080590006044c083809b0306156c0ac4003804201640cd81d1005a000c4da83cb082a0ef44af8445156e02b436786ef0c5a2aba001c02100b200b404a86cf0da61ac43118079077a02b400189a9014e26aa001c3bd012a1b4431886cf0d62029400140a7814e2eca056c05d04550296209819b0149000e0018a83014f0b1c37740a58b3619b47cf409588263eca03cc05d00a2008402c834f10fe13dc2098fbf004201640cd81d1088a1b3c3588095014e007433083a900ba01441a7887f1f9a41fc59d8bb3044a12dc37482d080bb008402c819b005a10447ab86d30c4606bc4da80fd07960ef4557895f040a2ada02cc02100b20ef410d4059805a008402c81c303a200741e580ef040a1bbc1b782c70116064c27b8413062a00ec13d8f5717aa1b3c05686b1067a1b5c33e83c480b309ec0e1859907a6064c010802d0cea0dc41e581c1076e03ba010c01d1586007403c8059005a025402e828902be178410c8aa909ee03140108ef7058e1bd437780a50ae20fb454240c5851208641f8815f0966164406282c70982019412191a4818b12cc144815f0bc208641f886ef05a62ac403280371e2221c40f0861d09d23d1433b86b10d8a3ee47e68c4b0dae370a02ec01d012a016403c8219155202ac1f889592086187c318842101ea0172052c5671ff608740af84f71dee1bd433b9087150901fe2f084e9040d01e602c801d02be08645618421069e0144218809709d235b202ecf9f1509016600e89ae805b0074016821900b206344d74059803a) (ReplayFast.packedGroup 6 0x44004801980023b9463981ed194a325c6438c95193a06a4029801781ae0abc2a740119dda12a2004c001034204e4086810b098e0d5c004801112823dec1be846d01aa0f4c1878cb70f39002600981a1027203fc77281a50986020c1768008802700048a48d028013000423d82dd06ae00240f580051c39002635b80bb014203047e68a8c800b00040f78e1f1bde360c6f480d91c1500060008035000a002400f824501da000c009801700ae0b8c5e281411e2a190432c805b040202d400c80a30be210a41c38b4f19e9006606d85ef00ea047c4169027009206640728c151fed005e06d85ef07c602744ff84690549004e0048005003e004c01a8245016a0b8c00b801912e6038c7bd8f0f0a65006602b874b03ca0c02009c057000a3d84004805b00020b8c0098017094e062c0d084310be207944ba401780ae01c2009c05700120b8c002801f178a005a004c0090486001402b805b0402029c0484009800a000402d8201014e036c00185ef0b221acc21681dd08c645ec7aa86810cee41bc2748c14800b08f411f800505c6004c00e4005847a08fc00e8013005e003402d801d040208f402b8ee5047e033478a86410cb201dc10681bd0c921b0433585fb04ce000c0008009050a172c7768019008e07a42ba8077037a000c03c86850ce20004002907d0036022c19d804b00d604941668db480970aec1e8401b8c8e17d4167801b0469011e03c86890c4a1a14338811d007200fa00cc05701ce037c7aa8018807f027c03684191eb100e632385f506ae29b42c5855104a60d6c3498a6a801300bc02d801d040208f402b8ee5047e033478a86410cb201dc106820b0072007411e80571dca08fc0668f150c82196403b828b04ae091c3358001008e314400281e901be00fc07384470892089c7aa80b8800b015c01a8009017e2ff4002839f1dbd00e600e805b040208f402b8ee5047e033478a86410cb201dc017828b04ae0034106820b04ce000c03c8001008e0b7401c404783720bfc0be81d880731a24312800117ca0d5c43d8001007207a478881ea8073000c35081d4805f007411e823f002600bc15e801d00b6080411e80571dca08fc0668f150c82196403b820d0416099c00180790d121abc000803903b20bb434e843106560cb401f8bfd1cc900e611e8057003a016c1008ee5047e033478a86410cb201dc105801d047a015c772823f019a3c543208659007201da01fc05703d2037c0738bfd0652330a017c01d00b6080411e80571dca08fc0668f150c82196403b82831dda0834105802f007306842638f63055a03541d7823503d2037c06380e6805f000404e8003051207dc08f8267047e015c0ec869d13ea08447ac803f151d007611e8075023e036c1338057003a0b8c11f802f028206dc14182890c82000c02d86592082080405e86850d02028c338804a803b08fc02b807501b60a2421685e700060a0c08f8267000203340da86412082196434286810ce2012c07381dd211200e400cccc9073e322200bc1411e2a190432c90070119000600b8315003200040138031200e0072018c06700e9000602b8019178a005c18a8001200e007400f8141015a3c52000c05700322f1400b831500ea036c889842d023e179c02d8201000606cc32086490cb21844051843d04460004039917b008e1a2435b8bb30062014423a872480a30d3c3f68f59143d00c601a893f0a0e06c47184019802e0b8c00c80cf006201d200cc2e3002e0064018c0f7014d006602b807501b610b42f3813d01da0d3c1b080030fda021c0958f5900a1005e018805b04020a2403a8285062a401c02b823d047e01bc0a084030c821964051805503b61334265808f0e4a083400c823b069e0c4c00b836108560ce2037c03100b60a14144807504020b8c02b823d1dca08fc0668f150c82196403b8eed0c92186418a8473048201bc00280c501cd01be02b8ee505c601ba03bc05700ed00c618a900700ae08f411f805b1dca0114100803102823c543208659014602bc03a828b00aa076c04781cb03a6080c1b0820b03720bfc09d83ad0b4d02be02b8031062a401c02d8201047a3b9411f81411e2a190432c80a30006099c03c86850ce21a0408f82830026012a047c057149a390c5fe8d2a80972efc14b842d105a409c024804b033241cc1ea89ed0292261a018c057047a011402d823f0062082c106808f0516072c1b080ae817f395c7338f2f1b2902be1458257039a068c0dc82ff02f60eb42aa80af053d023e0188057047a3b9411f82e3019a3c5432486190006099c03c86890daa011418a82831dda02fc2398241011e001406880c583d203a2047c2e300620a0c776805704ce000c11e823f008a01e434486d5017e09042398ee500df033478a86410cb2031403780dd03d2023c66140dd85c6399c1cb8e64818b0b8c02b8cad0732037205fc11f05c6015c21684730482130c1b081890fda07cc1c082108063015c11e8ee5047e0b8c0668f150c82196402d820104ce02a4018807500ef1e748948bfd0eb100c602b82e3019a080400181f7006a047c018879d00ee44a2018c11f0402000c02b80db085a3fb410984f106c200ec3f6809b076a450c05f80311eaa2fc2053c057091a029c062800a81d335bc76c86a51d95039e02b852b073e323a06fc0572289037602b8ee5081e))) (q (q (ReplayFast.packedGroup 5 0x2cac89540098002024c1924007800a001c2c88001048600c465180f3001205d41a7804509d60184239838501020962004c02b0166003c0054007800e090c11c800880230044216400980023b9402d800501a604f40778075091a0024787850100023c3c09e8075091a328c06980ef0f4a002c161824d012e0464093400b86c21aaa004c00100ea328c100870f1dda002c6fd8de51bda11e46f980690356005a003c00100b600142bd842d194612341058007001208dc0098f0f0a020004787857b085a328c3d2804321d6038487f816f06ae11241b083f3069a0fba009c00108f608043878eed1bf237ec6f28dfd1bda37cc294862a801300040698245043a0172003c42d194604f47b0823701f603e40038eed1a9a018c23a82db016205d2003c42d1946001c0ba878104820fba003c2eb06c2116c02f4005800a001c06d82670006410434186f3162e10b40088209004a0024054836105ca0082004c025047e2c5c216805b00062c0c65c8eed041611942728361000201ec03e80db0bce01941338467015602940048144800f08f4003400980022c6c2bb849d1c41001e00280751dca0014144842d00060a0c133823f00f2001c34186f3001200463f683c914661f0c331400984ce000c03c86870df61a14338805b0402036c2f78fed023e31ac07f8361001241cc0de804d042613c428b400981b627c44fd8029130d00160008005047a08fc0984005800208f411f80050a6d001e0008ca7073e321a002c00500b6080411f823d1dca004c18a802f0012136463783370662001a004c0012295001e00e84090002007401a815b0dae35da002c001047e08f429b8267000601e4342865700b6080411f823d04660024002800705ba0064009802f06521c5c027811700da13a40cb400780f21a1432b811d007e0b7400c400584ce000c03c86850cae080411f823d04660044772826705ba0d5c00c8013000a00bc1908329006a00744058449000d00460068267000601e434486250d0a19c432b8201047e08f4119811d1dca099c16e8019002601b400281e303d60a1401c40098006016c11f823d04660a0c0048011002600bc1948431003900467b18fed04ce01e434286571dca080426381a1027204340088019002600140178321006a0d5c0034035800235f41cf8e10805f00048a640078002078c194801d088e2c2c0648007073e35d200ec0011c360e7c6c04005800211ec70e8de9010a0012004c289047a099c00180790d0a195c344805b047e08cc04e81650012000400180790d0a195c0458507037a07bc087801b819612f4571400985123fb4141820104ce131c0d08139021a) (ReplayFast.packedGroup 4 0x7c0018297000a000401382e30966091410e801d00ea02dc0c884790016005c0048089001d007609e8001847a001411f82e3000214da00dc001024100660008876802f00046f84013841a016a007c0011a31002e0008dfa801300046f24007800207ba002c007000a00dc004800f0082431411b82430046002a007c009000e001401b82170472003c0098001000601d4240827504d201641ff8f0f0a85004e1728006801f001c0028009001e05dc17280010902121c1ff400f800e0014004803700ca003400180750066122c08c81fd04ea09dc34489850c4a01fc788822f10c5002e135803d0e1d00260008007000a00dc02d8009046e090c011857b001e0004011842d00f604b400182e5092634741b0840b22c50026002800700b605cc001807b006e019410b8239001630940188fa5013209a426e8eed144e00ac2ee803b05521a2431282e5002e3c44009834f08621a740048f5914dd005e14a831d1ffe0992009c09514e9002e10b8239000607dc005800f806e000c01d81fd0d121894032800f0a0e24fc04d849b1e22058a007c003007607f434186f3037a004400081fd0d12189436a86850cae09dc0f8802d01863c44007834f13c23d64264801a801f272c5798fff15ed002e001803700ca0684238849b0fba45ec344862506c2)) (q (ReplayFast.packedGroup 2 0x22008c075000604644a6827704ea3e844c2842317ce218c1b087d0800f00044f9801d01f208dc00282e3016a001c04c85d700322a6c7bd40078006009c17184b3037a129c009805f007606e40fe86850d121a0c32b86d50de60044003827704d21e040108f0f08aa0062010c49b19523ecc08a401d800a) (ReplayFast.packedGroup 1 0x141748005003e00141718141003a03b40008027000e003400180f703fa1a2431a80110016005c00d800f002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23670 : (runProg 6 (evenMask 217) (s23670,get4 s23670 0) p23670).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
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
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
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
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h42 h44 h84 h86 h88 h90 h94 h100 h104 h106
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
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
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u94 (R u90 (R u86 Z1531 86) 90) 94)
  have u96 := (R u94 (R u90 (R u86 Z1537 86) 90) 94)
  have u78 := (R u94 (R u90 (R u86 Z1543 86) 90) 94)
  have u126 := (R u94 (R u90 (R u86 Z1544 86) 90) 94)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s23670 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4510 u93 93) u126 126),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1129,(R (R Z5254 u84 84) u93 93),Z1129,Z1129⟩,⟨Z2351,Z6455,Z2351,Z2351⟩,⟨Z3323,(R Z7251 u82 82),Z3323,Z3323⟩⟩,⟨⟨(R Z188 u84 84),Z4724,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1420 u26 26),(R (R Z5655 u93 93) u96 96),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u49 Z2546 49),(R Z6728 u70 70),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3614,Z7651,Z3614,Z3614⟩⟩,⟨⟨(R u15 Z513 15),Z4880,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1905,(R Z5865 u126 126),Z1905,Z1905⟩,⟨(R u127 Z2837 127),(R Z6883 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3832⟩,⟨⟨(R u79 Z751 79),Z5054,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2134 u106 106),Z6146,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3099,(R Z7049 u82 82),Z3099,Z3099⟩,(R Z4118 u126 126)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4544 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1248,(R Z5289 u84 84),Z1248,Z1248⟩,⟨(R u42 Z2367 42),Z6559,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3394,(R (R Z7292 u82 82) u118 118),Z3394,Z3394⟩⟩,⟨⟨(R Z273 u22 22),(R Z4753 u78 78),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5723 u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2610 49),(R Z6760 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3649,Z7742,Z3649,Z3649⟩⟩,⟨⟨Z577,(R Z4918 u78 78),Z577,Z577⟩,⟨Z1934,Z5978,Z1934,Z1934⟩,⟨(R u104 (R u88 Z2905 88) 104),(R (R Z6914 u70 70) u82 82),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3882⟩,⟨⟨(R u79 Z791 79),(R Z5123 u78 78),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u42 Z2153 42),(R Z6194 u82 82),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u63 Z3140 63),Z7112,(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4168 u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4616,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u90 Z1330 90),(R Z5460 u96 96),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6600,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3488,Z7359,Z3488,Z3488⟩⟩,⟨⟨(R Z375 u40 40),(R Z4782 u84 84),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u100 Z1750 100),(R Z5748 u96 96),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2669,(R Z6787 u85 85),Z2669,Z2669⟩,⟨Z3730,Z7783,Z3730,Z3730⟩⟩,⟨⟨(R Z617 u108 108),Z4982,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R Z2002 u40 40),Z6016,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2965,(R Z6979 u70 70),Z2965,Z2965⟩,Z4020⟩,⟨⟨Z924,(R Z5163 u78 78),Z924,Z924⟩,⟨(R u44 (R u42 Z2246 42) 44),(R Z6231 u82 82),(R u44 (R u42 Z2246 42) 44),(R u44 (R u42 Z2246 42) 44)⟩,⟨(R u63 Z3239 63),Z7160,(R u63 Z3239 63),(R u63 Z3239 63)⟩,(R Z4218 u84 84)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4684,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1390,(R Z5600 u96 96),Z1390,Z1390⟩,⟨(R u113 Z2528 113),Z6700,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3525,(R Z7452 u85 85),Z3525,Z3525⟩⟩,⟨⟨(R u65 Z437 65),(R Z4850 u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z5811,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R (R Z2750 u85 85) u118 118),Z6844,(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,Z3771⟩,⟨⟨(R Z695 u30 30),Z5021,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u104 (R u100 Z2067 100) 104),(R Z6066 u70 70),(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨(R u127 Z3045 127),(R (R Z7014 u70 70) u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4074 u93 93)⟩,⟨⟨Z979,(R (R Z5192 u78 78) u126 126),Z979,Z979⟩,⟨Z2327,Z6290,Z2327,Z2327⟩,⟨(R u63 Z3266 63),(R (R Z7186 u82 82) u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩,Z4364⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4524 u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1154 u24 24),(R (R Z5262 u84 84) u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u42 Z2355 42),(R Z6486 u118 118),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3327,(R Z7256 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u1 Z211 1),(R Z4733 u78 78),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u90 Z1436 90),(R (R Z5661 u93 93) u96 96),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u49 Z2550 49),(R Z6733 u85 85),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3618,(R Z7665 u118 118),Z3618,Z3618⟩⟩,⟨⟨(R u15 Z531 15),Z4894,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1917,(R Z5872 u126 126),Z1917,Z1917⟩,⟨Z2855,(R Z6891 u70 70),Z2855,Z2855⟩,Z3860⟩,⟨⟨Z758,(R (R (R Z5062 u78 78) u84 84) u96 96),Z758,Z758⟩,⟨(R u44 (R u42 Z2139 42) 44),Z6156,(R u44 (R u42 Z2139 42) 44),(R u44 (R u42 Z2139 42) 44)⟩,⟨Z3115,(R Z7053 u85 85),Z3115,Z3115⟩,(R Z4130 u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4548 u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1259 u26 26),(R Z5300 u84 84),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R (R Z2396 u78 78) u106 106),Z6566,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3417,(R Z7306 u85 85),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z308 15),(R Z4759 u78 78),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5728 u96 96),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2632 113),(R Z6764 u85 85),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3665,Z7747,Z3665,Z3665⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4925 u84 84) u93 93),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1944,Z5991,Z1944,Z1944⟩,⟨(R u49 Z2921 49),(R Z6920 u70 70),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3923⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5140 u78 78) u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2189,(R Z6199 u82 82),Z2189,Z2189⟩,⟨Z3182,Z7129,Z3182,Z3182⟩,(R Z4178 u78 78)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4634,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1343,Z5475,Z1343,Z1343⟩,⟨(R u104 Z2495 104),(R Z6622 u118 118),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3495,(R Z7375 u118 118),Z3495,Z3495⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4804,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1782,(R (R Z5752 u96 96) u126 126),Z1782,Z1782⟩,⟨(R Z2673 u36 36),(R Z6792 u85 85),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3738,(R Z7813 u118 118),Z3738,Z3738⟩⟩,⟨⟨(R u15 Z621 15),Z4989,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u104 Z2007 104),(R Z6023 u118 118),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R Z2987 u26 26),(R Z6993 u70 70),(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z4034⟩,⟨⟨Z941,(R Z5169 u78 78),Z941,Z941⟩,⟨(R u44 (R u42 Z2254 42) 44),Z6254,(R u44 (R u42 Z2254 42) 44),(R u44 (R u42 Z2254 42) 44)⟩,⟨(R u63 Z3247 63),Z7169,(R u63 Z3247 63),(R u63 Z3247 63)⟩,(R (R Z4250 u84 84) u126 126)⟩⟩,⟨⟨⟨Z147,(R Z4692 u126 126),Z147,Z147⟩,⟨Z1399,(R (R Z5607 u96 96) u126 126),Z1399,Z1399⟩,⟨(R u113 Z2532 113),Z6707,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3542,Z7568,Z3542,Z3542⟩⟩,⟨⟨(R u65 Z452 65),(R Z4855 u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z5815 u126 126),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨Z2767,Z6857,Z2767,Z2767⟩,Z3794⟩,⟨⟨(R u15 Z728 15),Z5027,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 (R u100 Z2073 100) 104),(R Z6090 u70 70),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u127 Z3056 127),(R (R Z7025 u70 70) u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4088⟩,⟨⟨Z986,(R Z5218 u84 84),Z986,Z986⟩,⟨Z2331,(R Z6312 u85 85),Z2331,Z2331⟩,⟨(R u63 Z3270 63),(R (R Z7199 u82 82) u85 85),(R u63 Z3270 63),(R u63 Z3270 63)⟩,(R Z4428 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4536 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1174,(R (R (R Z5267 u84 84) u96 96) u126 126),Z1174,Z1174⟩,⟨(R u42 Z2359 42),Z6539,(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨Z3357,(R Z7271 u82 82),Z3357,Z3357⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),(R Z4740 u96 96),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R Z1470 u30 30),(R Z5677 u93 93),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2575 113),Z6747,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3633,Z7677,Z3633,Z3633⟩⟩,⟨⟨(R u79 Z545 79),Z4901,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1922,(R Z5955 u70 70),Z1922,Z1922⟩,⟨(R Z2880 u40 40),(R (R Z6899 u70 70) u118 118),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3868⟩,⟨⟨(R u15 Z762 15),(R (R Z5070 u78 78) u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u42 Z2145 42),(R Z6162 u118 118),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R Z3121 u108 108),Z7067,(R Z3121 u108 108),(R Z3121 u108 108)⟩,(R (R Z4148 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4592,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1287 u93 93),(R Z5308 u84 84),(R Z1287 u93 93),(R Z1287 u93 93)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u126 126),Z6579,(R (R (R Z2400 u78 78) u106 106) u126 126),(R (R (R Z2400 u78 78) u106 106) u126 126)⟩,⟨Z3452,Z7333,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z341 79),(R Z4766 u78 78),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5739 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2636 113),Z6771,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3680,Z7763,Z3680,Z3680⟩⟩,⟨⟨Z602,(R Z4933 u84 84),Z602,Z602⟩,⟨(R u104 Z1951 104),Z5996,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u113 Z2940 113),(R (R Z6930 u70 70) u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3990⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5145 u78 78) u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2229,(R Z6211 u82 82),Z2229,Z2229⟩,⟨(R Z3200 u30 30),(R Z7135 u118 118),(R Z3200 u30 30),(R Z3200 u30 30)⟩,(R (R Z4186 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4642,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1362,Z5484,Z1362,Z1362⟩,⟨(R u49 Z2511 49),Z6664,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3505,(R Z7395 u118 118),Z3505,Z3505⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4827 u96 96),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R Z1789 u36 36),Z5794,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2695 u84 84),Z6821,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3759,(R Z7838 u118 118),Z3759,Z3759⟩⟩,⟨⟨(R u79 Z657 79),(R Z5000 u93 93),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u104 Z2058 104),(R Z6031 u70 70),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z3018,(R (R Z6999 u70 70) u118 118),Z3018,Z3018⟩,Z4042⟩,⟨⟨(R Z965 u84 84),(R Z5181 u78 78),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u44 (R Z2267 u36 36) 44),Z6262,(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,⟨(R u127 Z3252 127),(R (R Z7173 u82 82) u85 85),(R u127 Z3252 127),(R u127 Z3252 127)⟩,(R Z4326 u96 96)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4704,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1403,Z5622,Z1403,Z1403⟩,⟨(R u113 Z2536 113),(R Z6713 u70 70),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3575,Z7622,Z3575,Z3575⟩⟩,⟨⟨(R u42 Z466 42),Z4868,(R u42 Z466 42),(R u42 Z466 42)⟩,⟨Z1874,Z5832,Z1874,Z1874⟩,⟨Z2806,Z6862,Z2806,Z2806⟩,Z3813⟩,⟨⟨(R u79 Z743 79),Z5034,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2083,(R Z6099 u70 70),Z2083,Z2083⟩,⟨(R u127 Z3063 127),(R Z7035 u70 70),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4100⟩,⟨⟨(R Z993 u24 24),(R Z5238 u84 84),(R Z993 u24 24),(R Z993 u24 24)⟩,⟨Z2342,Z6410,Z2342,Z2342⟩,⟨(R u63 Z3274 63),(R Z7228 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩,Z4458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4540 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z5282 u84 84),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2363,Z6548,Z2363,Z2363⟩,⟨Z3378,(R (R Z7288 u82 82) u118 118),Z3378,Z3378⟩⟩,⟨⟨(R Z268 u22 22),Z4748,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5719 u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2597 49),(R Z6752 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3642,(R Z7687 u118 118),Z3642,Z3642⟩⟩,⟨⟨(R u79 Z556 79),(R Z4908 u78 78),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1930,(R Z5963 u82 82),Z1930,Z1930⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6905 u70 70) u82 82),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3878⟩,⟨⟨(R u15 Z766 15),(R Z5096 u78 78),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u44 (R u42 Z2149 42) 44),(R Z6172 u82 82),(R u44 (R u42 Z2149 42) 44),(R u44 (R u42 Z2149 42) 44)⟩,⟨(R u63 Z3127 63),Z7097,(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4156 u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4608,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u94 (R u90 Z1321 90) 94),(R (R Z5312 u84 84) u126 126),(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6591,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3460,Z7340,Z3460,Z3460⟩⟩,⟨⟨Z353,(R Z4775 u84 84),Z353,Z353⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5744 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2658,(R Z6777 u118 118),Z2658,Z2658⟩,⟨Z3688,Z7767,Z3688,Z3688⟩⟩,⟨⟨(R Z613 u108 108),(R Z4955 u96 96),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R (R Z1975 u70 70) u118 118),Z6007,(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨(R u113 Z2952 113),(R Z6968 u70 70),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z4008 u96 96)⟩,⟨⟨(R Z888 u26 26),(R Z5159 u78 78),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z2240 u108 108),(R Z6222 u82 82),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3234 63),Z7146,(R u63 Z3234 63),(R u63 Z3234 63)⟩,(R (R Z4209 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4676,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1381,(R Z5505 u126 126),Z1381,Z1381⟩,⟨(R u49 Z2524 49),Z6692,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3517,(R Z7424 u85 85),Z3517,Z3517⟩⟩,⟨⟨(R u1 Z415 1),(R Z4837 u126 126),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u100 Z1800 100),Z5805,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2707 49),(R Z6827 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3764,(R Z7849 u118 118),Z3764,Z3764⟩⟩,⟨⟨Z682,(R Z5008 u96 96),Z682,Z682⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z6050 u70 70),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u63 Z3035 63),(R (R Z7007 u70 70) u118 118),(R u63 Z3035 63),(R u63 Z3035 63)⟩,(R Z4052 u78 78)⟩,⟨⟨Z972,(R Z5187 u78 78),Z972,Z972⟩,⟨Z2316,Z6280,Z2316,Z2316⟩,⟨(R u127 Z3259 127),(R Z7179 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩,Z4352⟩⟩,⟨⟨⟨Z172,Z4714,Z172,Z172⟩,⟨Z1413,Z5648,Z1413,Z1413⟩,⟨(R u49 Z2542 49),(R Z6721 u70 70),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3591,Z7646,Z3591,Z3591⟩⟩,⟨⟨(R u90 Z488 90),Z4874,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1896,Z5857,Z1896,Z1896⟩,⟨(R u63 Z2815 63),(R Z6879 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3828⟩,⟨⟨(R u79 Z747 79),(R Z5046 u126 126),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2122,Z6130,Z2122,Z2122⟩,⟨Z3086,(R Z7041 u82 82),Z3086,Z3086⟩,Z4110⟩,⟨⟨Z1038,(R Z5245 u84 84),Z1038,Z1038⟩,⟨Z2347,Z6438,Z2347,Z2347⟩,⟨Z3317,(R Z7235 u82 82),Z3317,Z3317⟩,(R (R Z4470 u93 93) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4518 u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1141,(R (R Z5255 u84 84) u93 93),Z1141,Z1141⟩,⟨Z2352,Z6459,Z2352,Z2352⟩,⟨Z3324,(R Z7253 u82 82),Z3324,Z3324⟩⟩,⟨⟨Z194,(R Z4726 u126 126),Z194,Z194⟩,⟨(R u90 Z1423 90),(R (R Z5657 u93 93) u96 96),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u49 Z2547 49),(R (R Z6729 u70 70) u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3615,Z7654,Z3615,Z3615⟩⟩,⟨⟨(R u15 Z517 15),(R Z4882 u126 126),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1907,Z5869,Z1907,Z1907⟩,⟨(R u127 Z2847 127),(R (R Z6884 u70 70) u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3847⟩,⟨⟨(R u79 Z752 79),(R Z5055 u126 126),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2135,Z6147,Z2135,Z2135⟩,⟨Z3106,(R Z7050 u82 82),Z3106,Z3106⟩,(R Z4120 u126 126)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4545 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1251,(R Z5290 u84 84),Z1251,Z1251⟩,⟨Z2368,Z6560,Z2368,Z2368⟩,⟨Z3395,(R Z7295 u85 85),Z3395,Z3395⟩⟩,⟨⟨Z300,(R Z4755 u78 78),Z300,Z300⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R Z5724 u96 96) u126 126),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2621 113),(R Z6761 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3651,Z7744,Z3651,Z3651⟩⟩,⟨⟨Z579,(R Z4919 u78 78),Z579,Z579⟩,⟨Z1941,Z5982,Z1941,Z1941⟩,⟨Z2912,(R (R (R Z6915 u70 70) u82 82) u118 118),Z2912,Z2912⟩,Z3884⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z5125 u78 78),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u42 Z2154 42),(R Z6195 u82 82),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u127 Z3162 127),Z7115,(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4172 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4618 u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u94 (R u90 Z1333 90) 94),(R Z5461 u96 96),(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨Z2454,Z6615,Z2454,Z2454⟩,⟨Z3489,(R Z7360 u118 118),Z3489,Z3489⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4783 u84 84) u126 126),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u100 Z1751 100),(R (R Z5749 u96 96) u126 126),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R Z2670 u36 36),(R Z6789 u85 85),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3732,Z7793,Z3732,Z3732⟩⟩,⟨⟨Z618,Z4985,Z618,Z618⟩,⟨Z2003,Z6018,Z2003,Z2003⟩,⟨(R u42 Z2968 42),(R (R Z6980 u70 70) u118 118),(R u42 Z2968 42),(R u42 Z2968 42)⟩,Z4026⟩,⟨⟨Z934,(R (R Z5164 u78 78) u126 126),Z934,Z934⟩,⟨(R u44 Z2248 44),(R Z6234 u85 85),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u63 Z3241 63),(R Z7161 u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩,(R Z4222 u84 84)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4686,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1392,(R Z5604 u96 96),Z1392,Z1392⟩,⟨(R u113 Z2529 113),(R Z6702 u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3536,(R Z7465 u85 85),Z3536,Z3536⟩⟩,⟨⟨(R u65 Z441 65),(R Z4851 u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u104 (R u100 Z1856 100) 104),Z5812,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨Z2755,Z6845,Z2755,Z2755⟩,Z3773⟩,⟨⟨(R Z696 u30 30),Z5023,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u104 (R u100 Z2068 100) 104),(R Z6067 u70 70),(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨(R u127 Z3049 127),(R Z7015 u70 70),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4078 u96 96)⟩,⟨⟨Z980,(R (R Z5211 u84 84) u96 96),Z980,Z980⟩,⟨Z2328,Z6291,Z2328,Z2328⟩,⟨(R u63 Z3267 63),(R Z7187 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩,(R Z4366 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4530 u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u88 Z1161 88),(R (R Z5264 u84 84) u96 96),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2356,Z6534,Z2356,Z2356⟩,⟨Z3328,(R Z7262 u82 82),Z3328,Z3328⟩⟩,⟨⟨(R u1 Z213 1),(R Z4734 u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1445 u84 84) u96 96),(R (R (R Z5662 u93 93) u96 96) u126 126),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u49 Z2551 49),Z6736,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3619,Z7666,Z3619,Z3619⟩⟩,⟨⟨(R u79 Z539 79),Z4898,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1918,Z5915,Z1918,Z1918⟩,⟨Z2859,(R Z6893 u70 70),Z2859,Z2859⟩,Z3861⟩,⟨⟨(R u15 Z759 15),(R (R Z5064 u78 78) u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u44 (R u42 Z2140 42) 44),Z6158,(R u44 (R u42 Z2140 42) 44),(R u44 (R u42 Z2140 42) 44)⟩,⟨(R Z3118 u108 108),Z7055,(R Z3118 u108 108),(R Z3118 u108 108)⟩,(R Z4138 u78 78)⟩⟩,⟨⟨⟨Z35,(R (R Z4550 u96 96) u126 126),Z35,Z35⟩,⟨(R Z1260 u26 26),(R Z5301 u84 84),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u126 126),Z6567,(R (R (R Z2397 u78 78) u106 106) u126 126),(R (R (R Z2397 u78 78) u106 106) u126 126)⟩,⟨Z3418,Z7320,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z309 15),(R Z4762 u78 78),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1659,(R Z5729 u96 96),Z1659,Z1659⟩,⟨(R u113 Z2633 113),Z6767,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3668,Z7755,Z3668,Z3668⟩⟩,⟨⟨Z586,(R (R Z4926 u84 84) u96 96),Z586,Z586⟩,⟨(R Z1945 u40 40),Z5992,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u49 Z2927 49),(R Z6922 u70 70),(R u49 Z2927 49),(R u49 Z2927 49)⟩,(R Z3931 u96 96)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5142 u78 78) u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u44 Z2191 44),(R Z6200 u82 82),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3188,Z7131,Z3188,Z3188⟩,(R Z4180 u78 78)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4636,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1345,Z5477,Z1345,Z1345⟩,⟨Z2496,Z6628,Z2496,Z2496⟩,⟨Z3496,Z7387,Z3496,Z3496⟩⟩,⟨⟨(R u104 Z386 104),Z4807,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R Z1786 u36 36),Z5790,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u100 Z2681 100),Z6806,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3739,(R Z7815 u118 118),Z3739,Z3739⟩⟩,⟨⟨(R u15 Z622 15),(R Z4990 u126 126),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u104 Z2009 104),Z6026,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u90 Z2995 90),(R Z6995 u70 70),(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z4036⟩,⟨⟨Z960,(R Z5170 u78 78),Z960,Z960⟩,⟨(R u44 (R u42 Z2255 42) 44),Z6255,(R u44 (R u42 Z2255 42) 44),(R u44 (R u42 Z2255 42) 44)⟩,⟨(R u127 Z3248 127),(R Z7170 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩,(R (R Z4251 u84 84) u126 126)⟩⟩,⟨⟨⟨Z149,Z4696,Z149,Z149⟩,⟨Z1400,Z5617,Z1400,Z1400⟩,⟨(R u113 Z2533 113),Z6708,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3553,Z7591,Z3553,Z3553⟩⟩,⟨⟨Z455,(R Z4856 u96 96),Z455,Z455⟩,⟨(R (R u100 Z1868 100) u108 108),(R Z5816 u126 126),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R Z2775 u22 22),Z6859,(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3799⟩,⟨⟨(R u15 Z732 15),(R Z5028 u126 126),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z6091 u70 70),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u127 Z3057 127),(R Z7031 u70 70),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4090⟩,⟨⟨Z990,(R Z5220 u84 84),Z990,Z990⟩,⟨Z2339,(R Z6314 u85 85),Z2339,Z2339⟩,⟨(R u63 Z3271 63),(R (R Z7201 u82 82) u85 85),(R u63 Z3271 63),(R u63 Z3271 63)⟩,Z4434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4537 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1181 u85 85),(R Z5277 u84 84),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R u42 Z2360 42),Z6540,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3359,(R Z7279 u82 82),Z3359,Z3359⟩⟩,⟨⟨Z249,Z4742,Z249,Z249⟩,⟨(R Z1471 u30 30),(R Z5683 u93 93),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6748 u82 82),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3635,Z7682,Z3635,Z3635⟩⟩,⟨⟨(R u79 Z550 79),(R Z4903 u126 126),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1923,Z5958,Z1923,Z1923⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6900 u70 70),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3873⟩,⟨⟨(R u15 Z763 15),(R (R Z5071 u78 78) u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u42 Z2146 42),(R Z6163 u118 118),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R Z3122 u108 108),(R Z7072 u85 85),(R Z3122 u108 108),(R Z3122 u108 108)⟩,(R Z4153 u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4600,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R (R Z5309 u84 84) u126 126),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6580,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3455,Z7334,Z3455,Z3455⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4767 u78 78) u126 126),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5740 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2647,Z6773,Z2647,Z2647⟩,⟨Z3682,(R Z7764 u118 118),Z3682,Z3682⟩⟩,⟨⟨Z605,(R Z4934 u84 84),Z605,Z605⟩,⟨(R u104 Z1952 104),Z5998,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u113 Z2943 113),(R Z6931 u70 70),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3991⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R (R Z5146 u78 78) u96 96),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R Z2236 u108 108),(R Z6212 u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3201 u30 30),Z7136,(R Z3201 u30 30),(R Z3201 u30 30)⟩,(R (R Z4188 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4644,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1366,(R Z5487 u126 126),Z1366,Z1366⟩,⟨(R u49 Z2514 49),(R Z6666 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3506,Z7396,Z3506,Z3506⟩⟩,⟨⟨Z406,Z4829,Z406,Z406⟩,⟨Z1791,(R Z5795 u126 126),Z1791,Z1791⟩,⟨Z2700,Z6823,Z2700,Z2700⟩,⟨Z3761,Z7839,Z3761,Z3761⟩⟩,⟨⟨(R u79 Z659 79),(R Z5003 u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u104 Z2059 104),(R (R Z6034 u70 70) u82 82),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u63 Z3024 63),(R Z7000 u70 70),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4046 u126 126)⟩,⟨⟨(R Z966 u84 84),(R (R Z5182 u78 78) u126 126),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2295,Z6270,Z2295,Z2295⟩,⟨(R u127 Z3253 127),(R Z7175 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩,(R Z4328 u96 96)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4708 u126 126),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1404,Z5623,Z1404,Z1404⟩,⟨(R u113 Z2537 113),(R (R Z6714 u70 70) u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3578,(R Z7630 u118 118),Z3578,Z3578⟩⟩,⟨⟨Z470,Z4870,Z470,Z470⟩,⟨Z1887,Z5833,Z1887,Z1887⟩,⟨(R u63 Z2808 63),Z6870,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3823⟩,⟨⟨(R u79 Z744 79),Z5043,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u42 Z2084 42),(R Z6102 u82 82),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z3068,(R (R Z7036 u70 70) u118 118),Z3068,Z3068⟩,Z4104⟩,⟨⟨(R Z995 u24 24),(R Z5239 u84 84),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2343,Z6412,Z2343,Z2343⟩,⟨(R u127 Z3295 127),(R Z7229 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩,Z4462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4541 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R Z5283 u84 84),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2364,Z6555,Z2364,Z2364⟩,⟨Z3380,(R Z7289 u82 82),Z3380,Z3380⟩⟩,⟨⟨(R Z270 u22 22),Z4749,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5720 u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2598 49),(R Z6754 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3644,Z7733,Z3644,Z3644⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4910 u78 78) u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1931,Z5966,Z1931,Z1931⟩,⟨(R u88 Z2892 88),(R (R Z6907 u70 70) u82 82),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3879⟩,⟨⟨(R u15 Z767 15),(R Z5100 u78 78),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u44 (R u42 Z2150 42) 44),(R (R Z6174 u82 82) u85 85),(R u44 (R u42 Z2150 42) 44),(R u44 (R u42 Z2150 42) 44)⟩,⟨(R u63 Z3128 63),Z7101,(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4158 u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4610,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u90 Z1324 90),(R (R Z5443 u93 93) u96 96),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6594 u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3464,(R Z7341 u118 118),Z3464,Z3464⟩⟩,⟨⟨Z354,(R Z4776 u84 84),Z354,Z354⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5745 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2660,Z6778,Z2660,Z2660⟩,⟨Z3697,(R Z7768 u118 118),Z3697,Z3697⟩⟩,⟨⟨(R Z614 u108 108),(R Z4965 u126 126),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1977,Z6008,Z1977,Z1977⟩,⟨(R u113 Z2955 113),(R Z6972 u70 70),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z4014⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R Z5160 u78 78),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2241,(R (R Z6226 u82 82) u118 118),Z2241,Z2241⟩,⟨(R u63 Z3235 63),Z7149,(R u63 Z3235 63),(R u63 Z3235 63)⟩,(R (R Z4210 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4678,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1387,(R (R Z5587 u93 93) u96 96),Z1387,Z1387⟩,⟨(R u113 Z2525 113),(R Z6694 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3521,(R Z7431 u85 85),Z3521,Z3521⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4838 u93 93) u96 96),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1817,(R Z5806 u126 126),Z1817,Z1817⟩,⟨(R u49 Z2719 49),Z6828,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3765,Z7850,Z3765,Z3765⟩⟩,⟨⟨Z689,(R Z5009 u96 96),Z689,Z689⟩,⟨(R u104 (R u100 Z2063 100) 104),(R Z6054 u70 70),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R u63 Z3036 63),(R Z7010 u70 70),(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z4062⟩,⟨⟨Z973,(R Z5188 u78 78),Z973,Z973⟩,⟨Z2318,Z6282,Z2318,Z2318⟩,⟨(R u127 Z3263 127),(R Z7180 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩,Z4356⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4716,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1414,(R Z5649 u126 126),Z1414,Z1414⟩,⟨(R u49 Z2543 49),(R Z6723 u70 70),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3595,Z7648,Z3595,Z3595⟩⟩,⟨⟨(R u90 Z499 90),(R Z4875 u126 126),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1899,Z5858,Z1899,Z1899⟩,⟨(R u63 Z2824 63),Z6880,(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3829⟩,⟨⟨(R u79 Z748 79),Z5051,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z2130 u106 106),Z6131,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u44 Z3087 44),(R Z7043 u82 82),(R u44 Z3087 44),(R u44 Z3087 44)⟩,Z4112⟩,⟨⟨(R Z1045 u22 22),(R (R Z5246 u84 84) u126 126),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2348,(R Z6442 u118 118),Z2348,Z2348⟩,⟨Z3318,(R (R Z7236 u82 82) u118 118),Z3318,Z3318⟩,(R (R Z4472 u93 93) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4520 u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1142,(R (R Z5259 u84 84) u96 96),Z1142,Z1142⟩,⟨(R u42 Z2353 42),Z6480,(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨Z3325,(R Z7254 u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u1 Z200 1),(R Z4730 u126 126),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u90 Z1424 90),(R (R Z5659 u93 93) u96 96),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u49 Z2548 49),(R Z6730 u70 70),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3616,Z7663,Z3616,Z3616⟩⟩,⟨⟨(R u15 Z518 15),Z4890,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1911,(R Z5870 u126 126),Z1911,Z1911⟩,⟨(R u127 Z2850 127),(R Z6885 u70 70),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3854⟩,⟨⟨(R u79 Z753 79),(R Z5056 u126 126),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u44 (R u42 Z2137 42) 44),Z6148,(R u44 (R u42 Z2137 42) 44),(R u44 (R u42 Z2137 42) 44)⟩,⟨Z3108,(R (R Z7051 u82 82) u118 118),Z3108,Z3108⟩,(R (R Z4122 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4546 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1254,(R (R Z5291 u84 84) u126 126),Z1254,Z1254⟩,⟨Z2376,(R Z6562 u118 118),Z2376,Z2376⟩,⟨Z3397,(R Z7297 u85 85),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4756 u78 78) u93 93),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z5726 u96 96),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u113 Z2622 113),(R (R Z6762 u82 82) u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3661,Z7745,Z3661,Z3661⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z4920 u78 78) u126 126),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1942,Z5983,Z1942,Z1942⟩,⟨(R u49 Z2914 49),(R (R Z6916 u70 70) u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3885⟩,⟨⟨Z811,(R (R Z5134 u78 78) u93 93),Z811,Z811⟩,⟨(R u42 Z2155 42),(R Z6196 u82 82),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u127 Z3164 127),(R Z7116 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4174 u78 78)⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),(R Z4620 u126 126),(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R Z5462 u96 96),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R Z2478 u40 40),Z6616,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3491,Z7361,Z3491,Z3491⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4801 u93 93),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1763 u106 106),(R Z5750 u96 96),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2671 u36 36),(R Z6790 u85 85),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3733,(R Z7794 u118 118),Z3733,Z3733⟩⟩,⟨⟨(R u15 Z619 15),Z4987,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u104 Z2004 104),Z6019,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u42 Z2971 42),(R Z6981 u70 70),(R u42 Z2971 42),(R u42 Z2971 42)⟩,Z4028⟩,⟨⟨Z939,(R Z5166 u78 78),Z939,Z939⟩,⟨(R u44 Z2249 44),Z6242,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u63 Z3243 63),Z7162,(R u63 Z3243 63),(R u63 Z3243 63)⟩,(R Z4238 u84 84)⟩⟩,⟨⟨⟨Z141,Z4688,Z141,Z141⟩,⟨Z1393,(R Z5605 u96 96),Z1393,Z1393⟩,⟨(R u113 Z2530 113),(R Z6703 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3538,(R Z7483 u85 85),Z3538,Z3538⟩⟩,⟨⟨(R u65 Z447 65),(R Z4853 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z5813 u126 126),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨Z2756,(R Z6846 u118 118),Z2756,Z2756⟩,Z3774⟩,⟨⟨(R Z697 u30 30),Z5025,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u104 (R u100 Z2069 100) 104),(R Z6088 u70 70),(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨(R u127 Z3050 127),(R Z7023 u70 70),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4080 u96 96)⟩,⟨⟨Z984,(R Z5213 u84 84),Z984,Z984⟩,⟨Z2329,Z6292,Z2329,Z2329⟩,⟨(R u63 Z3268 63),(R (R Z7190 u82 82) u85 85),(R u63 Z3268 63),(R u63 Z3268 63)⟩,(R Z4422 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4532 u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 Z1162 88),(R (R Z5265 u84 84) u96 96),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2357,Z6535,Z2357,Z2357⟩,⟨Z3351,(R Z7269 u82 82),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z233 65),Z4736,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1464,(R Z5672 u93 93),Z1464,Z1464⟩,⟨(R u113 Z2569 113),Z6738,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3620,Z7674,Z3620,Z3620⟩⟩,⟨⟨(R u79 Z543 79),Z4899,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1919,Z5943,Z1919,Z1919⟩,⟨Z2860,(R Z6897 u70 70),Z2860,Z2860⟩,Z3864⟩,⟨⟨(R u15 Z760 15),(R (R Z5065 u78 78) u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u42 Z2141 42),Z6159,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z3119,Z7058,Z3119,Z3119⟩,(R (R Z4142 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4552 u96 96) u126 126),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u90 Z1264 90),(R (R Z5302 u84 84) u126 126),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R (R Z2398 u78 78) u126 126),Z6568,(R (R Z2398 u78 78) u126 126),(R (R Z2398 u78 78) u126 126)⟩,⟨Z3433,(R Z7330 u118 118),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z320 15),(R Z4764 u78 78),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5730 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2634 113),Z6769,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3670,(R Z7757 u118 118),Z3670,Z3670⟩⟩,⟨⟨Z593,(R Z4928 u84 84),Z593,Z593⟩,⟨(R Z1946 u40 40),Z5994,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u49 Z2930 49),(R Z6924 u70 70),(R u49 Z2930 49),(R u49 Z2930 49)⟩,(R Z3978 u78 78)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5143 u78 78) u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u44 Z2197 44),(R Z6202 u82 82),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3194,Z7133,Z3194,Z3194⟩,(R Z4182 u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4638,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1356,Z5478,Z1356,Z1356⟩,⟨(R Z2503 u108 108),Z6660,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3498,Z7392,Z3498,Z3498⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4811,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R Z1787 u36 36),Z5792,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u100 Z2687 100),Z6819,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3756,Z7816,Z3756,Z3756⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4991 u93 93) u96 96),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z2029,Z6027,Z2029,Z2029⟩,⟨(R u90 Z3006 90),(R Z6997 u70 70),(R u90 Z3006 90),(R u90 Z3006 90)⟩,Z4038⟩,⟨⟨Z961,(R (R Z5171 u78 78) u126 126),Z961,Z961⟩,⟨(R u44 (R u42 Z2258 42) 44),Z6256,(R u44 (R u42 Z2258 42) 44),(R u44 (R u42 Z2258 42) 44)⟩,⟨(R u127 Z3249 127),Z7171,(R u127 Z3249 127),(R u127 Z3249 127)⟩,Z4318⟩⟩,⟨⟨⟨Z158,Z4698,Z158,Z158⟩,⟨Z1401,Z5619,Z1401,Z1401⟩,⟨(R u113 Z2534 113),(R Z6711 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3555,Z7596,Z3555,Z3555⟩⟩,⟨⟨Z459,(R Z4857 u96 96),Z459,Z459⟩,⟨Z1871,Z5824,Z1871,Z1871⟩,⟨(R Z2776 u22 22),Z6860,(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3800⟩,⟨⟨(R u15 Z741 15),Z5030,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 (R u100 Z2075 100) 104),(R (R Z6095 u70 70) u118 118),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u127 Z3061 127),(R (R Z7032 u70 70) u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4092⟩,⟨⟨(R Z991 u24 24),(R (R Z5235 u84 84) u93 93),(R Z991 u24 24),(R Z991 u24 24)⟩,⟨Z2340,(R Z6336 u85 85),Z2340,Z2340⟩,⟨(R u63 Z3272 63),(R Z7215 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩,Z4436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4538 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z5279 u84 84),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u42 Z2361 42),Z6546,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨Z3372,(R Z7282 u82 82),Z3372,Z3372⟩⟩,⟨⟨Z258,Z4745,Z258,Z258⟩,⟨Z1553,(R Z5702 u93 93),Z1553,Z1553⟩,⟨Z2594,(R (R Z6749 u82 82) u85 85),Z2594,Z2594⟩,⟨Z3639,(R Z7683 u118 118),Z3639,Z3639⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4904 u78 78) u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1924,Z5959,Z1924,Z1924⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6901 u70 70) u82 82),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3874⟩,⟨⟨(R u15 Z764 15),(R (R (R Z5072 u78 78) u84 84) u126 126),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u44 (R u42 Z2147 42) 44),Z6168,(R u44 (R u42 Z2147 42) 44),(R u44 (R u42 Z2147 42) 44)⟩,⟨(R Z3123 u108 108),(R Z7079 u85 85),(R Z3123 u108 108),(R Z3123 u108 108)⟩,(R Z4154 u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4604,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u90 Z1317 90),(R Z5310 u84 84),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6587,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3456,Z7335,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z346 79),(R Z4771 u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5741 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2652,Z6775,Z2652,Z2652⟩,⟨Z3684,Z7765,Z3684,Z3684⟩⟩,⟨⟨Z608,(R Z4935 u84 84),Z608,Z608⟩,⟨Z1955,Z5999,Z1955,Z1955⟩,⟨(R u113 Z2946 113),(R (R Z6936 u70 70) u85 85),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3998⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R (R (R Z5147 u78 78) u96 96) u126 126),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R Z2237 u108 108),(R Z6219 u82 82),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3232 63),Z7142,(R u63 Z3232 63),(R u63 Z3232 63)⟩,(R Z4194 u84 84)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4646 u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1375,Z5503,Z1375,Z1375⟩,⟨(R u49 Z2515 49),Z6672,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3508,(R Z7397 u118 118),Z3508,Z3508⟩⟩,⟨⟨(R u1 Z408 1),Z4834,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u100 Z1796 100),Z5803,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2705 49),Z6825,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3762,Z7841,Z3762,Z3762⟩⟩,⟨⟨(R (R Z669 u78 78) u93 93),(R Z5004 u96 96),(R (R Z669 u78 78) u93 93),(R (R Z669 u78 78) u93 93)⟩,⟨(R u104 Z2060 104),(R (R Z6035 u70 70) u82 82),(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R u63 Z3025 63),(R Z7001 u70 70),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4048 u126 126)⟩,⟨⟨(R Z967 u84 84),(R Z5183 u78 78),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2303,Z6272,Z2303,Z2303⟩,⟨(R u127 Z3254 127),(R Z7176 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩,Z4336⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4710,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1411,Z5628,Z1411,Z1411⟩,⟨(R u113 Z2538 113),(R Z6715 u70 70),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3585,Z7643,Z3585,Z3585⟩⟩,⟨⟨(R u42 Z472 42),Z4872,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1893,(R Z5834 u126 126),Z1893,Z1893⟩,⟨(R u63 Z2811 63),Z6873,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3826⟩,⟨⟨(R u79 Z745 79),Z5044,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2109,(R Z6103 u82 82),Z2109,Z2109⟩,⟨Z3071,(R Z7037 u82 82),Z3071,Z3071⟩,Z4106⟩,⟨⟨(R Z996 u24 24),(R Z5243 u84 84),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z2344,Z6414,Z2344,Z2344⟩,⟨(R u127 Z3296 127),(R Z7232 u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩,Z4464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4542 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1235,(R (R Z5284 u84 84) u126 126),Z1235,Z1235⟩,⟨(R u42 Z2365 42),Z6556,(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨Z3392,(R (R Z7290 u82 82) u118 118),Z3392,Z3392⟩⟩,⟨⟨(R Z271 u22 22),(R Z4750 u126 126),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5721 u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2608 49),(R Z6755 u82 82),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3645,Z7738,Z3645,Z3645⟩⟩,⟨⟨Z562,(R Z4912 u78 78),Z562,Z562⟩,⟨Z1932,Z5968,Z1932,Z1932⟩,⟨(R u88 Z2903 88),(R (R Z6909 u70 70) u82 82),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3880⟩,⟨⟨(R u15 Z768 15),(R (R Z5116 u78 78) u96 96),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u44 (R u42 Z2151 42) 44),(R Z6182 u82 82),(R u44 (R u42 Z2151 42) 44),(R u44 (R u42 Z2151 42) 44)⟩,⟨(R u63 Z3136 63),Z7108,(R u63 Z3136 63),(R u63 Z3136 63)⟩,(R Z4160 u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4612,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R Z5455 u96 96),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6595 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3465,Z7342,Z3465,Z3465⟩⟩,⟨⟨Z364,(R Z4780 u84 84),Z364,Z364⟩,⟨Z1712,(R (R Z5746 u96 96) u126 126),Z1712,Z1712⟩,⟨Z2665,(R Z6781 u85 85),Z2665,Z2665⟩,⟨Z3727,Z7773,Z3727,Z3727⟩⟩,⟨⟨(R Z615 u108 108),(R Z4979 u93 93),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R Z1998 u40 40),Z6014,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u113 Z2958 113),(R Z6974 u70 70),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4016⟩,⟨⟨Z917,(R Z5161 u78 78),Z917,Z917⟩,⟨(R u44 (R u42 Z2243 42) 44),(R (R Z6227 u82 82) u118 118),(R u44 (R u42 Z2243 42) 44),(R u44 (R u42 Z2243 42) 44)⟩,⟨(R u63 Z3237 63),(R Z7150 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩,(R (R Z4211 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4680,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1388,(R Z5589 u93 93),Z1388,Z1388⟩,⟨(R u113 Z2526 113),(R Z6695 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3522,(R Z7450 u85 85),Z3522,Z3522⟩⟩,⟨⟨(R u1 Z426 1),(R Z4840 u93 93),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z5807,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u113 Z2738 113),Z6840,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3767,(R Z7851 u118 118),Z3767,Z3767⟩⟩,⟨⟨Z693,(R Z5010 u96 96),Z693,Z693⟩,⟨(R u104 Z2065 104),(R Z6062 u70 70),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u63 Z3037 63),(R Z7012 u70 70),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4070⟩,⟨⟨Z974,(R (R Z5189 u78 78) u126 126),Z974,Z974⟩,⟨Z2319,Z6283,Z2319,Z2319⟩,⟨Z3264,(R Z7184 u82 82),Z3264,Z3264⟩,Z4358⟩⟩,⟨⟨⟨(R u100 Z182 100),(R Z4720 u126 126),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R Z1415 u26 26),Z5650,(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u49 Z2544 49),(R Z6725 u70 70),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3596,Z7649,Z3596,Z3596⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),Z4877,(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨Z1900,(R Z5859 u126 126),Z1900,Z1900⟩,⟨(R u63 Z2826 63),(R Z6881 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3830⟩,⟨⟨(R u79 Z749 79),Z5052,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z2131 u106 106),Z6135,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u44 Z3091 44),(R Z7045 u82 82),(R u44 Z3091 44),(R u44 Z3091 44)⟩,Z4114⟩,⟨⟨(R Z1046 u22 22),(R (R (R Z5247 u84 84) u93 93) u96 96),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u42 Z2349 42),Z6448,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3319,(R Z7237 u82 82),Z3319,Z3319⟩,(R Z4480 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4522 u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1153 u24 24),(R (R Z5260 u84 84) u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u42 Z2354 42),Z6482,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3326,(R (R Z7255 u82 82) u118 118),Z3326,Z3326⟩⟩,⟨⟨(R u1 Z201 1),(R Z4732 u126 126),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1430,(R (R Z5660 u93 93) u96 96),Z1430,Z1430⟩,⟨(R u49 Z2549 49),(R Z6731 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3617,Z7664,Z3617,Z3617⟩⟩,⟨⟨(R u15 Z519 15),Z4892,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1913,(R Z5871 u126 126),Z1913,Z1913⟩,⟨(R u127 Z2852 127),(R Z6889 u70 70),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3855⟩,⟨⟨(R u79 Z757 79),(R (R Z5060 u78 78) u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u44 (R u42 Z2138 42) 44),Z6155,(R u44 (R u42 Z2138 42) 44),(R u44 (R u42 Z2138 42) 44)⟩,⟨Z3112,(R Z7052 u82 82),Z3112,Z3112⟩,(R (R Z4123 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4547 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1256 u26 26),(R Z5299 u84 84),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R (R Z2395 u106 106) u126 126),(R Z6563 u118 118),(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨Z3399,(R Z7304 u85 85),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4757 u78 78) u96 96),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1629 u30 30),(R Z5727 u96 96),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2624 113),(R Z6763 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3663,(R Z7746 u118 118),Z3663,Z3663⟩⟩,⟨⟨(R u44 Z581 44),(R Z4924 u84 84),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1943,Z5990,Z1943,Z1943⟩,⟨(R u49 Z2920 49),(R Z6919 u70 70),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3886⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5139 u78 78) u96 96),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u42 Z2156 42),(R Z6198 u82 82),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R (R Z3175 u93 93) u126 126),Z7117,(R (R Z3175 u93 93) u126 126),(R (R Z3175 u93 93) u126 126)⟩,(R Z4176 u78 78)⟩⟩,⟨⟨⟨Z88,Z4628,Z88,Z88⟩,⟨Z1341,(R (R Z5463 u96 96) u126 126),Z1341,Z1341⟩,⟨(R u104 Z2494 104),Z6619,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3493,Z7366,Z3493,Z3493⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4802 u96 96),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1765,(R (R Z5751 u96 96) u126 126),Z1765,Z1765⟩,⟨(R Z2672 u36 36),(R (R Z6791 u85 85) u118 118),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3735,(R Z7806 u118 118),Z3735,Z3735⟩⟩,⟨⟨(R u15 Z620 15),Z4988,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u104 Z2006 104),(R Z6022 u118 118),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u42 Z2977 42),(R Z6992 u70 70),(R u42 Z2977 42),(R u42 Z2977 42)⟩,Z4032⟩,⟨⟨Z940,(R Z5168 u78 78),Z940,Z940⟩,⟨(R u44 Z2252 44),Z6246,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u63 Z3244 63),(R Z7168 u118 118),(R u63 Z3244 63),(R u63 Z3244 63)⟩,(R Z4242 u84 84)⟩⟩,⟨⟨⟨Z146,(R Z4690 u126 126),Z146,Z146⟩,⟨Z1394,(R Z5606 u96 96),Z1394,Z1394⟩,⟨(R u113 Z2531 113),Z6706,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3539,(R Z7487 u85 85),Z3539,Z3539⟩⟩,⟨⟨(R u65 Z450 65),(R Z4854 u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u100 Z1860 100),Z5814,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2764,Z6847,Z2764,Z2764⟩,Z3793⟩,⟨⟨(R u15 Z726 15),Z5026,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u104 Z2071 104),(R Z6089 u70 70),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u127 Z3051 127),(R Z7024 u70 70),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4086⟩,⟨⟨Z985,(R Z5214 u84 84),Z985,Z985⟩,⟨Z2330,(R Z6310 u85 85),Z2330,Z2330⟩,⟨(R u63 Z3269 63),(R (R Z7192 u82 82) u85 85),(R u63 Z3269 63),(R u63 Z3269 63)⟩,(R Z4426 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4534 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1165 88),(R (R Z5266 u84 84) u96 96),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2358,Z6536,Z2358,Z2358⟩,⟨Z3352,(R (R Z7270 u82 82) u118 118),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z238 65),(R Z4739 u93 93),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1465,(R Z5676 u93 93),Z1465,Z1465⟩,⟨(R u113 Z2570 113),(R Z6746 u118 118),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3632,Z7675,Z3632,Z3632⟩⟩,⟨⟨(R u79 Z544 79),(R Z4900 u126 126),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1920,(R Z5954 u70 70),Z1920,Z1920⟩,⟨Z2870,(R Z6898 u70 70),Z2870,Z2870⟩,Z3866⟩,⟨⟨(R u15 Z761 15),(R (R Z5069 u78 78) u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u42 Z2144 42),Z6160,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R Z3120 u108 108),(R Z7066 u118 118),(R Z3120 u108 108),(R Z3120 u108 108)⟩,(R (R Z4146 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4590,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u90 Z1265 90),(R Z5307 u84 84),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u126 126),Z6571,(R (R (R Z2399 u78 78) u106 106) u126 126),(R (R (R Z2399 u78 78) u106 106) u126 126)⟩,⟨Z3434,Z7331,Z3434,Z3434⟩⟩,⟨⟨(R u79 Z340 79),(R Z4765 u78 78),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5731 u96 96) u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2635 113),Z6770,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3677,Z7758,Z3677,Z3677⟩⟩,⟨⟨Z599,(R Z4931 u84 84),Z599,Z599⟩,⟨(R Z1950 u40 40),Z5995,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u49 Z2932 49),(R Z6929 u70 70),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z3982 u84 84)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5144 u78 78) u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u44 Z2198 44),(R Z6203 u82 82),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3198,Z7134,Z3198,Z3198⟩,(R Z4184 u78 78)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4640,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1361,Z5479,Z1361,Z1361⟩,⟨(R u49 Z2509 49),Z6663,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3500,Z7394,Z3500,Z3500⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4812 u126 126),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R Z1788 u36 36),Z5793,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u100 Z2690 100),Z6820,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3758,(R Z7817 u118 118),Z3758,Z3758⟩⟩,⟨⟨(R u15 Z634 15),(R Z4993 u93 93),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u104 (R u100 Z2057 100) 104),(R Z6030 u70 70),(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,⟨(R (R Z3012 u106 106) u126 126),(R Z6998 u70 70),(R (R Z3012 u106 106) u126 126),(R (R Z3012 u106 106) u126 126)⟩,Z4040⟩,⟨⟨(R Z964 u84 84),(R Z5179 u78 78),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u44 Z2261 44),Z6258,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u127 Z3250 127),(R Z7172 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩,(R Z4322 u93 93)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4700,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1402,Z5621,Z1402,Z1402⟩,⟨(R u113 Z2535 113),(R Z6712 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3559,Z7609,Z3559,Z3559⟩⟩,⟨⟨Z460,(R (R Z4858 u96 96) u126 126),Z460,Z460⟩,⟨Z1873,Z5828,Z1873,Z1873⟩,⟨(R Z2778 u22 22),(R Z6861 u118 118),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3810⟩,⟨⟨(R u79 Z742 79),Z5032,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 Z2080 104),(R Z6098 u70 70),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u127 Z3062 127),(R (R Z7034 u70 70) u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4098⟩,⟨⟨(R Z992 u24 24),(R (R Z5236 u84 84) u96 96),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z2341,(R Z6338 u85 85),Z2341,Z2341⟩,⟨(R u63 Z3273 63),(R Z7224 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩,Z4454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4539 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z5281 u84 84),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2362,Z6547,Z2362,Z2362⟩,⟨Z3375,(R Z7287 u82 82),Z3375,Z3375⟩⟩,⟨⟨Z262,Z4747,Z262,Z262⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5717 u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2596 49),(R Z6751 u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3641,(R Z7685 u118 118),Z3641,Z3641⟩⟩,⟨⟨(R u79 Z555 79),(R Z4906 u78 78),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1929,(R Z5962 u82 82),Z1929,Z1929⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6904 u70 70) u82 82),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3875⟩,⟨⟨(R u15 Z765 15),(R (R Z5091 u78 78) u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u44 (R u42 Z2148 42) 44),(R Z6170 u82 82),(R u44 (R u42 Z2148 42) 44),(R u44 (R u42 Z2148 42) 44)⟩,⟨Z3124,(R Z7081 u85 85),Z3124,Z3124⟩,(R Z4155 u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4606,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R (R Z5311 u84 84) u126 126),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6588,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3458,Z7339,Z3458,Z3458⟩⟩,⟨⟨Z349,(R (R Z4773 u84 84) u96 96),Z349,Z349⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5742 u96 96) u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2654,Z6776,Z2654,Z2654⟩,⟨Z3686,(R Z7766 u118 118),Z3686,Z3686⟩⟩,⟨⟨Z612,(R (R Z4936 u84 84) u126 126),Z612,Z612⟩,⟨(R u104 Z1961 104),Z6006,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u113 Z2947 113),(R (R Z6943 u70 70) u85 85),(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z4006 u96 96)⟩,⟨⟨(R Z887 u22 22),(R Z5157 u78 78),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z2238 u108 108),(R Z6220 u82 82),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3233 63),Z7144,(R u63 Z3233 63),(R u63 Z3233 63)⟩,(R (R Z4206 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4648 u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1376,Z5504,Z1376,Z1376⟩,⟨(R u49 Z2521 49),Z6691,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3510,(R Z7420 u85 85),Z3510,Z3510⟩⟩,⟨⟨(R u1 Z414 1),Z4836,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u100 Z1799 100),Z5804,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2706 49),Z6826,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3763,(R Z7842 u118 118),Z3763,Z3763⟩⟩,⟨⟨Z676,(R Z5006 u96 96),Z676,Z676⟩,⟨(R u104 (R u100 Z2061 100) 104),(R Z6038 u70 70),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u63 Z3030 63),(R Z7006 u70 70),(R u63 Z3030 63),(R u63 Z3030 63)⟩,(R Z4050 u78 78)⟩,⟨⟨Z969,(R (R Z5186 u78 78) u126 126),Z969,Z969⟩,⟨Z2304,Z6278,Z2304,Z2304⟩,⟨(R u127 Z3257 127),(R Z7178 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩,Z4340⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4712,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1412,Z5630,Z1412,Z1412⟩,⟨(R u113 Z2540 113),(R Z6719 u70 70),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3589,Z7644,Z3589,Z3589⟩⟩,⟨⟨(R Z480 u26 26),Z4873,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1894,(R Z5837 u126 126),Z1894,Z1894⟩,⟨(R u63 Z2814 63),Z6878,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3827⟩,⟨⟨(R u79 Z746 79),Z5045,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2121,Z6106,Z2121,Z2121⟩,⟨(R u44 Z3085 44),(R (R Z7038 u82 82) u85 85),(R u44 Z3085 44),(R u44 Z3085 44)⟩,Z4108⟩,⟨⟨Z1037,(R Z5244 u84 84),Z1037,Z1037⟩,⟨Z2345,Z6436,Z2345,Z2345⟩,⟨(R (R Z3316 u96 96) u126 126),(R Z7234 u82 82),(R (R Z3316 u96 96) u126 126),(R (R Z3316 u96 96) u126 126)⟩,(R Z4466 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4543 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1247,(R Z5288 u84 84),Z1247,Z1247⟩,⟨(R u42 Z2366 42),Z6558,(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨Z3393,(R Z7291 u82 82),Z3393,Z3393⟩⟩,⟨⟨(R Z272 u22 22),(R (R Z4751 u78 78) u84 84),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5722 u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2609 49),(R Z6756 u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3647,(R Z7739 u118 118),Z3647,Z3647⟩⟩,⟨⟨Z565,(R Z4917 u78 78),Z565,Z565⟩,⟨Z1933,(R Z5970 u85 85),Z1933,Z1933⟩,⟨(R u104 (R u88 Z2904 88) 104),(R (R Z6913 u70 70) u82 82),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,Z3881⟩,⟨⟨(R u79 Z789 79),(R Z5118 u78 78),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u44 (R u42 Z2152 42) 44),(R Z6186 u82 82),(R u44 (R u42 Z2152 42) 44),(R u44 (R u42 Z2152 42) 44)⟩,⟨(R u63 Z3137 63),Z7109,(R u63 Z3137 63),(R u63 Z3137 63)⟩,(R Z4166 u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4614,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u94 (R u90 Z1327 90) 94),(R Z5456 u96 96),(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6599,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3467,Z7354,Z3467,Z3467⟩⟩,⟨⟨(R Z374 u24 24),(R Z4781 u84 84),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1735 u36 36),(R Z5747 u96 96),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2668 u36 36),(R Z6783 u85 85),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3729,(R Z7774 u118 118),Z3729,Z3729⟩⟩,⟨⟨(R Z616 u108 108),(R Z4980 u96 96),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R Z2001 u40 40),Z6015,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2961,(R Z6978 u70 70),Z2961,Z2961⟩,Z4018⟩,⟨⟨Z922,(R Z5162 u78 78),Z922,Z922⟩,⟨(R u44 (R u42 Z2245 42) 44),(R Z6230 u82 82),(R u44 (R u42 Z2245 42) 44),(R u44 (R u42 Z2245 42) 44)⟩,⟨(R u63 Z3238 63),Z7159,(R u63 Z3238 63),(R u63 Z3238 63)⟩,(R (R Z4212 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4682,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1389,(R Z5599 u96 96),Z1389,Z1389⟩,⟨(R u113 Z2527 113),(R Z6696 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3524,(R (R Z7451 u85 85) u118 118),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z434 65),(R Z4845 u93 93),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z5810 u126 126),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u113 Z2743 113),Z6842,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3769,(R Z7852 u118 118),Z3769,Z3769⟩⟩,⟨⟨(R Z694 u30 30),(R (R Z5011 u96 96) u126 126),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u104 Z2066 104),(R Z6063 u70 70),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z3042,(R Z7013 u70 70),Z3042,Z3042⟩,Z4072⟩,⟨⟨Z978,(R Z5190 u78 78),Z978,Z978⟩,⟨Z2326,(R Z6286 u118 118),Z2326,Z2326⟩,⟨(R u63 Z3265 63),(R Z7185 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩,Z4362⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4722,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R Z1416 u26 26),(R (R Z5654 u93 93) u96 96),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R u49 Z2545 49),(R Z6727 u70 70),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3613,(R Z7650 u118 118),Z3613,Z3613⟩⟩,⟨⟨Z512,Z4879,Z512,Z512⟩,⟨Z1901,(R Z5861 u126 126),Z1901,Z1901⟩,⟨(R u127 Z2834 127),Z6882,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3831⟩,⟨⟨(R u79 Z750 79),(R Z5053 u126 126),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2133 u106 106),Z6139,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3093,(R Z7047 u82 82),Z3093,Z3093⟩,Z4116⟩,⟨⟨(R Z1048 u22 22),(R (R Z5249 u84 84) u93 93),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2350,Z6454,Z2350,Z2350⟩,⟨Z3320,(R Z7249 u82 82),Z3320,Z3320⟩,(R Z4502 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23670 ok23670)
