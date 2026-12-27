import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s32045 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 57349) (lf 57349)) (node (lf 864779649611399312) (lf 1135012667535654952) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 51132458688525) (lf 120955675049996) (lf 51132458688525) (lf 51132458688525)) (node (lf 141303419314385) (lf 9003002001051137835064) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10403029131) (lf 9150269686876188377104) (lf 10403029131) (lf 10403029131)) (node (lf 16308986035) (lf 7822284280641524072506) (lf 16308986035) (lf 16308986035)) (node (lf 133605092909203) (lf 134150351650836) (lf 133605092909203) (lf 133605092909203)) (node (lf 13872496543863466164280) (lf 127557308317776) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14161191059) (lf 837753097467265048) (lf 14161191059) (lf 14161191059)) (node (lf 138001260109995) (lf 1080980466318344268) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725718605901) (lf 7231970447087142141994) (lf 68725718605901) (lf 68725718605901)) (lf 140754267586798)) (node (node (lf 6107144219) (lf 100066027552796) (lf 6107144219) (lf 6107144219)) (node (lf 98531217821735768226848834) (lf 101164197019656) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 136905372803273) (lf 120960238452816) (lf 136905372803273) (lf 136905372803273)) (lf 3260715))) (node (node (node (lf 1409392645) (lf 3408241) (lf 1409392645) (lf 1409392645)) (node (lf 1035927981531652230) (lf 1117009263874179112) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535523106831) (lf 8707709956493916209164) (lf 44535523106831) (lf 44535523106831)) (node (lf 16443662515) (lf 8707773033276978577468) (lf 16443662515) (lf 16443662515))) (node (node (lf 86321394720907) (lf 9664004112) (lf 86321394720907) (lf 86321394720907)) (node (lf 16443187349) (lf 138550948364346) (lf 16443187349) (lf 16443187349)) (node (lf 64327672045589) (lf 8707745989688981749780) (lf 64327672045589) (lf 64327672045589)) (lf 8255135803)) (node (node (lf 86321931657363) (lf 100065759117336) (lf 86321931657363) (lf 86321931657363)) (node (lf 1548475) (lf 9298140914424935563348) (lf 1548475) (lf 1548475)) (node (lf 138553297895580) (lf 115460666966066) (lf 138553297895580) (lf 138553297895580)) (lf 3187075)) (node (node (lf 33537319477269) (lf 7822320292945868685340) (lf 33537319477269) (lf 33537319477269)) (node (lf 40136939708425) (lf 8707691939896383438856) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846250187) (lf 134155988795496) (lf 16846250187) (lf 16846250187)) (lf 3506491))) (node (node (node (lf 13356032135) (lf 3539321) (lf 13356032135) (lf 13356032135)) (node (lf 12550758539) (lf 109962840309806) (lf 12550758539) (lf 12550758539)) (node (lf 44535523156041) (lf 8117504218126684389388) (lf 44535523156041) (lf 44535523156041)) (node (lf 13724936103172250566740) (lf 8560199085085080240196) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 11745222795) (lf 7822284257551779889168) (lf 11745222795) (lf 11745222795)) (node (lf 1107986675685277862) (lf 116561118134336) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1098999269653250196) (lf 103365233573926) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 68727329366077)) (node (node (lf 14429659287) (lf 8855337958876459368472) (lf 14429659287) (lf 14429659287)) (node (lf 1441222253865304120) (lf 6124949611188743929864) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 7852597349) (lf 134152767569976) (lf 7852597349) (lf 7852597349)) (lf 3490065)) (node (node (lf 121506572181645) (lf 131951865233436) (lf 121506572181645) (lf 121506572181645)) (node (lf 114912455598217) (lf 9002893888271801679880) (lf 114912455598217) (lf 114912455598217)) (node (lf 16980517101) (lf 7453331383668640809016) (lf 16980517101) (lf 16980517101)) (lf 3293509))) (node (node (node (lf 110511187370119) (lf 136352529055784) (lf 110511187370119) (lf 110511187370119)) (node (lf 1360147563759845390) (lf 9150449851752004452406) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 114912791167120) (lf 9002758786880050085908) (lf 114912791167120) (lf 114912791167120)) (node (lf 7986667575) (lf 9003074065242245660740) (lf 7986667575) (lf 7986667575))) (node (node (lf 114908697043081) (lf 9150539902853831098384) (lf 114908697043081) (lf 114908697043081)) (node (lf 12416639129) (lf 1135017065582264392) (lf 12416639129) (lf 12416639129)) (node (lf 138003542139091) (lf 127554489745446) (lf 138003542139091) (lf 138003542139091)) (lf 9445872513900345131196)) (node (node (lf 10330428900450345582600) (lf 9298275989428408090648) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1630403) (lf 7231790284410349322248) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 120959433146436) (lf 16040911047) (lf 16040911047)) (lf 3522845)) (node (node (lf 1269903) (lf 1116992771199516712) (lf 1269903) (lf 1269903)) (node (lf 120410416439435) (lf 8707854069482969071624) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040911023) (lf 8560181064089500958776) (lf 16040911023) (lf 16040911023)) (lf 3408207)))) (node (node (node (node (lf 155659) (lf 3260771) (lf 155659) (lf 155659)) (node (lf 1368103) (lf 1117002666804314152) (lf 1368103) (lf 1368103)) (node (lf 44535388872717) (lf 7231925394598193938444) (lf 44535388872717) (lf 44535388872717)) (node (lf 1153054011731837136) (lf 7453367414664683094076) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 13624270987) (lf 7379400270195359711248) (lf 13624270987) (lf 13624270987)) (node (lf 12685090995) (lf 9298023806540972556346) (lf 12685090995) (lf 12685090995)) (node (lf 8929188018558074372242) (lf 6936804515414115024916) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905775456441) (lf 120960372670546) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14161240211) (lf 927825091356852248) (lf 14161240211) (lf 14161240211)) (node (lf 1126003273486450842) (lf 14630469708) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 51132995575837) (lf 108863060230186) (lf 51132995575837) (lf 51132995575837)) (lf 8658067521)) (node (node (lf 10537361547) (lf 7822257242551085383708) (lf 10537361547) (lf 10537361547)) (node (lf 113812943986823) (lf 114358336749576) (lf 113812943986823) (lf 113812943986823)) (node (lf 136355549880520) (lf 1720402) (lf 136355549880520) (lf 136355549880520)) (lf 3440943))) (node (node (node (lf 2617319431) (lf 3506545) (lf 2617319431) (lf 2617319431)) (node (lf 57728185999369) (lf 16107044904) (lf 57728185999369) (lf 57728185999369)) (node (lf 131405666967755) (lf 8117450174931155845132) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846315699) (lf 8707800054874742849596) (lf 16846315699) (lf 16846315699))) (node (node (lf 85771571798154) (lf 783705505100316688) (lf 85771571798154) (lf 85771571798154)) (node (lf 1098981675520901268) (lf 7822320312737077985344) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 121510330785941) (lf 114359142055956) (lf 121510330785941) (lf 121510330785941)) (lf 16980598971)) (node (node (lf 14295408787) (lf 7379535382582227583000) (lf 14295408787) (lf 14295408787)) (node (lf 1581245) (lf 9150666041026793046100) (lf 1581245) (lf 1581245)) (node (lf 843811) (lf 129754318340146) (lf 843811) (lf 843811)) (lf 3293443)) (node (node (lf 51131384569869) (lf 954848888547278876) (lf 51131384569869) (lf 51131384569869)) (node (lf 57729796874309) (lf 7674692286165279014920) (lf 57729796874309) (lf 57729796874309)) (node (lf 1941613) (lf 7231970451485188653106) (lf 1941613) (lf 1941613)) (lf 3350935))) (node (node (node (lf 22541129293831) (lf 3391869) (lf 22541129293831) (lf 22541129293831)) (node (lf 1548459) (lf 113261375242286) (lf 1548459) (lf 1548459)) (node (lf 44535523123217) (lf 120955675049996) (lf 44535523123217) (lf 44535523123217)) (node (lf 139104664576213) (lf 8117504248913009967172) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 13892968591) (lf 9298023783451228373008) (lf 13892968591) (lf 13892968591)) (node (lf 1515577) (lf 119859653066816) (lf 1515577) (lf 1515577)) (node (lf 135804116164807) (lf 115459861659686) (lf 135804116164807) (lf 135804116164807)) (lf 114852675792889672121417788)) (node (node (lf 14429642887) (lf 10201169944) (lf 14429642887) (lf 14429642887)) (node (lf 141300197728441) (lf 6936606350433440595976) (lf 141300197728441) (lf 141300197728441)) (node (lf 7852564549) (lf 114361826410556) (lf 7852564549) (lf 7852564549)) (lf 3227925)) (node (node (lf 8117414155484147122316) (lf 9298275991627431346204) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 936859236700815496) (lf 8707773004689676255240) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7584211047) (lf 8707709980683172020280) (lf 7584211047) (lf 7584211047)) (lf 3260743))) (node (node (node (lf 109960827576454) (lf 1116999922857476160) (lf 109960827576454) (lf 109960827576454)) (node (lf 130853629149350) (lf 8855337975369133785142) (lf 130853629149350) (lf 130853629149350)) (node (lf 131955422724240) (lf 8707628896098669903892) (lf 131955422724240) (lf 131955422724240)) (node (lf 16712130743) (lf 8117504252211544850506) (lf 16712130743) (lf 16712130743))) (node (node (lf 7674566190327676371080) (lf 136349106503696) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12953526425) (lf 8855392028460266979400) (lf 12953526425) (lf 12953526425)) (node (lf 138003542139035) (lf 107763548586026) (lf 138003542139035) (lf 138003542139035)) (lf 9445872510601273245884)) (node (node (lf 101715631349909) (lf 900805692213231644) (lf 101715631349909) (lf 101715631349909)) (node (lf 46734412161093) (lf 91268592222216) (lf 46734412161093) (lf 46734412161093)) (node (lf 15503777959) (lf 114362497499206) (lf 15503777959) (lf 15503777959)) (lf 3490079)) (node (node (lf 2214830105) (lf 102259682132008) (lf 2214830105) (lf 2214830105)) (node (lf 981897982089117834) (lf 81373255860236) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129722695761) (lf 8707773031077955321912) (lf 62129722695761) (lf 62129722695761)) (lf 3211601)))) (node (node (node (node (lf 1204359) (lf 3260777) (lf 1204359) (lf 1204359)) (node (lf 100617059360903) (lf 622632) (lf 100617059360903) (lf 100617059360903)) (node (lf 59929625468997) (lf 101164465455116) (lf 59929625468997) (lf 59929625468997)) (node (lf 8255348851) (lf 8560172059089269456956) (lf 8255348851) (lf 8255348851))) (node (node (lf 7453250302387237781643) (lf 8855139796094808195088) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1466517) (lf 12482871354) (lf 1466517) (lf 1466517)) (node (lf 51132995625029) (lf 9002839851673342902292) (lf 51132995625029) (lf 51132995625029)) (node (lf 1153058410315284712) (lf 127558113624156) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 15944596496389) (lf 1080947480969150488) (lf 15944596496389) (lf 15944596496389)) (node (lf 35738222026781) (lf 1117024657037197388) (lf 35738222026781) (lf 35738222026781)) (node (lf 121510733455517) (lf 127554758180906) (lf 121510733455517) (lf 121510733455517)) (lf 17249050873)) (node (node (lf 14698111123) (lf 7379562406379015110684) (lf 14698111123) (lf 14698111123)) (node (lf 8486466157489772093634) (lf 129751499767816) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7315742763) (lf 1802332) (lf 7315742763) (lf 7315742763)) (lf 3277107))) (node (node (node (lf 9597689991) (lf 3277173) (lf 9597689991) (lf 9597689991)) (node (lf 10920940896786378440712) (lf 1135043453861691432) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 131405532717255) (lf 108861046964236) (lf 131405532717255) (lf 131405532717255)) (node (lf 66528306159701) (lf 129754989428796) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 5301723147) (lf 7084387473004291375120) (lf 5301723147) (lf 5301723147)) (node (lf 11437512781245968597014) (lf 9298059838636526469184) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 134705007206597) (lf 129752305074196) (lf 134705007206597) (lf 134705007206597)) (lf 16846250171)) (node (node (lf 14295474325) (lf 864774696439644184) (lf 14295474325) (lf 14295474325)) (node (lf 16980123837) (lf 138552827412566) (lf 16980123837) (lf 16980123837)) (node (lf 1925351) (lf 108863999754296) (lf 1925351) (lf 1925351)) (lf 3457291)) (node (node (lf 86322065875085) (lf 1116978477548535836) (lf 86322065875085) (lf 86322065875085)) (node (lf 12101532530700077023240) (lf 8560136001704948105224) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 68727060930637) (lf 107764085456946) (lf 68727060930637) (lf 68727060930637)) (lf 3473729))) (node (node (node (lf 40133852274697) (lf 3359103) (lf 40133852274697) (lf 40133852274697)) (node (lf 15906201741) (lf 136351119769646) (lf 15906201741) (lf 15906201741)) (node (lf 62127843418129) (lf 8560280119092047478796) (lf 62127843418129) (lf 62127843418129)) (node (lf 16980582645) (lf 120959433146436) (lf 16980582645) (lf 16980582645))) (node (node (lf 10035389073414974177288) (lf 8855337954478412857360) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 31339772715033) (lf 9150666030031676768320) (lf 31339772715033) (lf 31339772715033)) (node (lf 135254360342678) (lf 134151559610406) (lf 135254360342678) (lf 135254360342678)) (lf 139105067180253)) (node (node (lf 13745439023113) (lf 113259898847256) (lf 13745439023113) (lf 13745439023113)) (node (lf 1153027620096901280) (lf 7674476113383164837896) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 7449927751) (lf 127555966140476) (lf 7449927751) (lf 7449927751)) (lf 3375385)) (node (node (lf 221207) (lf 864791188308672552) (lf 221207) (lf 221207)) (node (lf 1044949476249731208) (lf 115457848393736) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7449731119) (lf 7674728341350577111096) (lf 7449731119) (lf 7449731119)) (lf 3539273))) (node (node (node (lf 1006739467) (lf 1117002671837872200) (lf 1006739467) (lf 1006739467)) (node (lf 1466419) (lf 1116992771199696950) (lf 1466419) (lf 1466419)) (node (lf 102158438020455122562727954) (lf 107762072190996) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577781943) (lf 129755928952906) (lf 16577781943) (lf 16577781943))) (node (node (lf 936836693155217544) (lf 7084252369413516525592) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1116998273120780440) (lf 136352864600136) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 990912328639266970) (lf 1392682) (lf 990912328639266970) (lf 990912328639266970)) (lf 974959)) (node (node (lf 720660063086346376) (lf 1080949679992406044) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 97926681115941660810297348) (lf 7231889363602151653384) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66528037642281) (lf 114362765934666) (lf 66528037642281) (lf 66528037642281)) (lf 3260711)) (node (node (lf 4362346521) (lf 1135009369000722472) (lf 4362346521) (lf 4362346521)) (node (lf 44535388921925) (lf 8560036924712169029644) (lf 44535388921925) (lf 44535388921925)) (node (lf 13577380161132323209296) (lf 8560226100085774745656) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3359063)))) (node (node (node (node (lf 106662426919046) (lf 3260781) (lf 106662426919046) (lf 106662426919046)) (node (lf 100067236438150) (lf 13825065000) (lf 100067236438150) (lf 100067236438150)) (node (lf 100344827939109294114947140) (lf 7231970430594467725324) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7718199347) (lf 108864268189756) (lf 7718199347) (lf 7718199347))) (node (node (lf 9887797105876965343236) (lf 864770297587630096) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12685090965) (lf 9298113878533520130106) (lf 12685090965) (lf 12685090965)) (node (lf 46734814781461) (lf 8707709960891962720276) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153058410315186360) (lf 134156257230956) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10182981046451145187346) (lf 7084369463003828371480) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1423205656064114716) (lf 136353267253326) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 121510666338460) (lf 103366038880306) (lf 121510666338460) (lf 121510666338460)) (lf 17249018049)) (node (node (lf 8043618171440365453450) (lf 105563585773596) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8486466157489704943750) (lf 7231952413996934955016) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726091) (lf 127558113624156) (lf 15906726091) (lf 15906726091)) (lf 3424567))) (node (node (node (lf 11208351879) (lf 3375481) (lf 11208351879) (lf 11208351879)) (node (lf 10994736881380117200906) (lf 105564793733166) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1071971074416656526) (lf 8560199054298754662412) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 13724936103172250681444) (lf 108864805060676) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 9731956875) (lf 9150422809263519252496) (lf 9731956875) (lf 9731956875)) (node (lf 135802102669479) (lf 12885524544) (lf 135802102669479) (lf 135802102669479)) (node (lf 990909030104334484) (lf 9003074038853966594068) (lf 990909030104334484) (lf 990909030104334484)) (lf 68727732084845)) (node (node (lf 5838921751) (lf 9298023787849274884120) (lf 5838921751) (lf 5838921751)) (node (lf 16980091037) (lf 136355548954736) (lf 16980091037) (lf 16980091037)) (node (lf 1925315) (lf 1507384) (lf 1925315) (lf 1925315)) (lf 3293453)) (node (node (lf 88521223348365) (lf 9150539909450900865052) (lf 88521223348365) (lf 88521223348365)) (node (lf 128107132035271) (lf 7748515291257270468616) (lf 128107132035271) (lf 128107132035271)) (node (lf 13429788191944845590604) (lf 127555295051826) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3178821))) (node (node (node (lf 79791760605864921497911300) (lf 107212584583192) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 15906349197) (lf 7379562420672666271798) (lf 15906349197) (lf 15906349197)) (node (lf 114912858284177) (lf 91269397528596) (lf 114912858284177) (lf 114912858284177)) (node (lf 8121147495) (lf 8560280149878373056580) (lf 8121147495) (lf 8121147495))) (node (node (lf 79724190736521) (lf 1080943082922934288) (lf 79724190736521) (lf 79724190736521)) (node (lf 66524816023593) (lf 954873077803089992) (lf 66524816023593) (lf 66524816023593)) (node (lf 51133398278219) (lf 7748515307749944885286) (lf 51133398278219) (lf 51133398278219)) (lf 139104664527069)) (node (node (lf 10330320810210796666888) (lf 136349643374616) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 581699) (lf 8559919828922833928200) (lf 581699) (lf 581699)) (node (lf 16040927463) (lf 111063828348996) (lf 16040927463) (lf 16040927463)) (lf 3522841)) (node (node (lf 1319067) (lf 954863182198259752) (lf 1319067) (lf 1319067)) (node (lf 50032947060747) (lf 127552476479496) (lf 50032947060747) (lf 50032947060747)) (node (lf 16175194287) (lf 8707746009480191049784) (lf 16175194287) (lf 16175194287)) (lf 3293515))) (node (node (node (lf 2885902347) (lf 684626310882066448) (lf 2885902347) (lf 2885902347)) (node (lf 12550856883) (lf 136351656640566) (lf 12550856883) (lf 12550856883)) (node (lf 133605361361107) (lf 1212436) (lf 133605361361107) (lf 133605361361107)) (node (lf 66528440393785) (lf 9003074068540780544074) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 5570453523) (lf 8855139800492854706200) (lf 5570453523) (lf 5570453523)) (node (lf 32439015923739) (lf 1080977167783411788) (lf 32439015923739) (lf 32439015923739)) (node (lf 1810525) (lf 134151828045866) (lf 1810525) (lf 1810525)) (lf 2105583)) (node (node (lf 828750302635262088) (lf 783712102170083356) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 14228693186) (lf 93467615510536) (lf 14228693186) (lf 14228693186)) (node (lf 108807751456828358694338600) (lf 129755928952906) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3506473)) (node (node (lf 12953329821) (lf 954868679756480552) (lf 12953329821) (lf 12953329821)) (node (lf 51132458688581) (lf 107761535320076) (lf 51132458688581) (lf 51132458688581)) (node (lf 132507192074449) (lf 127555697705016) (lf 132507192074449) (lf 132507192074449)) (lf 3391835))))) (node (node (node (node (node (lf 90117) (lf 3162467) (lf 90117) (lf 90117)) (node (lf 319523) (lf 109956263641128) (lf 319523) (lf 319523)) (node (lf 59928551710733) (lf 127552744914956) (lf 59928551710733) (lf 59928551710733)) (node (lf 9445818464107210014928) (lf 8707908139066776682552) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 11476770955) (lf 702640709391581200) (lf 11476770955) (lf 11476770955)) (node (lf 16308920467) (lf 105565599039546) (lf 16308920467) (lf 16308920467)) (node (lf 133605361344659) (lf 7231925398996240449556) (lf 133605361344659) (lf 133605361344659)) (node (lf 13872528070710259417144) (lf 129756331606096) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 12013723795) (lf 864774695634141208) (lf 12013723795) (lf 12013723795)) (node (lf 138001260044443) (lf 1117009263874179148) (lf 138001260044443) (lf 138001260044443)) (node (lf 51133398229021) (lf 103365502009386) (lf 51133398229021) (lf 51133398229021)) (lf 2105473)) (node (node (lf 3959644179) (lf 9150404801462079504412) (lf 3959644179) (lf 3959644179)) (node (lf 98531217785703672605851654) (lf 103363220307976) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136355549880550) (lf 127557308317776) (lf 136355549880550) (lf 136355549880550)) (lf 3309867))) (node (node (node (lf 4630618117) (lf 3441009) (lf 4630618117) (lf 4630618117)) (node (lf 31338833174537) (lf 1135023662652096552) (lf 31338833174537) (lf 31338833174537)) (node (lf 12322920481182758551566) (lf 7453367388276404027404) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16577880275) (lf 114361826410556) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731940491) (lf 1080943082922639376) (lf 9731940491) (lf 9731940491)) (node (lf 1548437) (lf 9298239979323086733370) (lf 1548437) (lf 1548437)) (node (lf 64327135043605) (lf 9002893894868871446548) (lf 64327135043605) (lf 64327135043605)) (lf 16980599027)) (node (node (lf 10268876947) (lf 9150404799263056248856) (lf 10268876947) (lf 10268876947)) (node (lf 16980091067) (lf 131955623329876) (lf 16980091067) (lf 16980091067)) (node (lf 876645) (lf 1458226) (lf 876645) (lf 876645)) (lf 3219847)) (node (node (lf 33537050976269) (lf 109961632350236) (lf 33537050976269) (lf 33537050976269)) (node (lf 57729796874311) (lf 7231970428395444469768) (lf 57729796874311) (lf 57729796874311)) (node (lf 16846250155) (lf 134156257230956) (lf 16846250155) (lf 16846250155)) (lf 3178813))) (node (node (node (lf 7305658333200028598407) (lf 3187075) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15772115115) (lf 9150485876150976970798) (lf 15772115115) (lf 15772115115)) (node (lf 62127843434573) (lf 8560226075896518934540) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104933028083) (lf 8707773037675025088580) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13892706443) (lf 105562780467216) (lf 13892706443) (lf 13892706443)) (node (lf 1107986675685277846) (lf 9150539929242110165056) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1761367) (lf 107763280150566) (lf 1761367) (lf 1761367)) (lf 68727329235005)) (node (node (lf 12282159251) (lf 9150485864056349065240) (lf 12282159251) (lf 12282159251)) (node (lf 11806492703664571351072) (lf 6272523563778688778248) (lf 11806492703664571351072) (lf 11806492703664571351072)) (node (lf 7047258181) (lf 107764756545596) (lf 7047258181) (lf 7047258181)) (lf 3522833)) (node (node (lf 6936696433977169445004) (lf 136349911810076) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 128106595131529) (lf 108860778528776) (lf 128106595131529) (lf 128106595131529)) (node (lf 138554573168874) (lf 7674692312553558081592) (lf 138554573168874) (lf 138554573168874)) (lf 3342661))) (node (node (node (lf 110511187435657) (lf 12885426211) (lf 110511187435657) (lf 110511187435657)) (node (lf 96218744414351) (lf 9298023804341949300790) (lf 96218744414351) (lf 96218744414351)) (node (lf 1080978823360086160) (lf 93468420816916) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 16712130803) (lf 114362497499206) (lf 16712130803) (lf 16712130803))) (node (node (lf 114909770817677) (lf 9298113855443775946768) (lf 114909770817677) (lf 114909770817677)) (node (lf 16711622839) (lf 113263120072776) (lf 16711622839) (lf 16711622839)) (node (lf 121510733439131) (lf 8707908129171172032550) (lf 121510733439131) (lf 121510733439131)) (lf 9445872513900345000124)) (node (node (lf 84122774184073) (lf 819740897712603164) (lf 84122774184073) (lf 84122774184073)) (node (lf 1663171) (lf 7748299118475156291592) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 127556503011396) (lf 16040911015) (lf 16040911015)) (lf 3408159)) (node (node (lf 1237135) (lf 1135007169977434152) (lf 1237135) (lf 1237135)) (node (lf 129206509461643) (lf 9003001974662858768392) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040714415) (lf 7674755362948341383224) (lf 16040714415) (lf 16040714415)) (lf 3440975)))) (node (node (node (node (lf 548875) (lf 3309923) (lf 548875) (lf 548875)) (node (lf 30239724216359) (lf 1135017065582231592) (lf 30239724216359) (lf 30239724216359)) (node (lf 59929625501773) (lf 7231952416195958210572) (lf 59929625501773) (lf 59929625501773)) (node (lf 1153054011731804368) (lf 7674728343549600366652) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 11476885643) (lf 702640711807500304) (lf 11476885643) (lf 11476885643)) (node (lf 1515699) (lf 9150485882748046737466) (lf 1515699) (lf 1515699)) (node (lf 8929206032956583854226) (lf 7231952420594004721684) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 141303956283625) (lf 127557442535506) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14161436819) (lf 954846689523728408) (lf 14161436819) (lf 14161436819)) (node (lf 1126003273486385306) (lf 16107044940) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 68725718556701) (lf 8707755008982864412714) (lf 68725718556701) (lf 68725718556701)) (lf 8658034801)) (node (node (lf 12550643867) (lf 102265050841116) (lf 12550643867) (lf 12550643867)) (node (lf 127008023060679) (lf 1114120) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925227) (lf 120960372670546) (lf 1925227) (lf 1925227)) (lf 3506479))) (node (node (node (lf 4764803079) (lf 3539313) (lf 4764803079) (lf 4764803079)) (node (lf 1333096278779019272) (lf 16643981352) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 114912858300559) (lf 8560172032700990390284) (lf 114912858300559) (lf 114912858300559)) (node (lf 16309182643) (lf 9002947960054632546364) (lf 16309182643) (lf 16309182643))) (node (node (lf 1140973575) (lf 95667175669776) (lf 1140973575) (lf 1140973575)) (node (lf 1499191) (lf 109964048269376) (lf 1499191) (lf 1499191)) (node (lf 134704470319301) (lf 9002947938064399990804) (lf 134704470319301) (lf 134704470319301)) (lf 16846315739)) (node (node (lf 10537345173) (lf 102264782405656) (lf 10537345173) (lf 10537345173)) (node (lf 12953559197) (lf 9298276022413756923988) (lf 12953559197) (lf 12953559197)) (node (lf 942187) (lf 134152364916786) (lf 942187) (lf 942187)) (lf 3318163)) (node (node (lf 85837127537679366701088780) (lf 981870486714155036) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 44535120437257) (lf 7748479262460251439112) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129722712141) (lf 7674692309255023198258) (lf 62129722712141) (lf 62129722712141)) (lf 3375425))) (node (node (node (lf 40133852209159) (lf 3416479) (lf 40133852209159) (lf 40133852209159)) (node (lf 1400973) (lf 9150539919346505515054) (lf 1400973) (lf 1400973)) (node (lf 62127843434513) (lf 127552744914956) (lf 62127843434513) (lf 62127843434513)) (node (lf 16980549875) (lf 8560226106682844512324) (lf 16980549875) (lf 16980549875))) (node (node (lf 7600842263877932630150) (lf 900799095412162576) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 35737953558569) (lf 131954281152576) (lf 35737953558569) (lf 35737953558569)) (node (lf 118211661586583) (lf 1359910) (lf 118211661586583) (lf 118211661586583)) (lf 139105067245805)) (node (node (lf 14429905047) (lf 1080947480969445400) (lf 14429905047) (lf 14429905047)) (node (lf 141300197695649) (lf 7231754255613330292744) (lf 141300197695649) (lf 141300197695649)) (node (lf 1892455) (lf 115461338054716) (lf 1892455) (lf 1892455)) (lf 3277077)) (node (node (lf 8117414157133615890572) (lf 95662612267048) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8560226109437932765320) (lf 114358336749576) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7584211023) (lf 9002857885863061717048) (lf 7584211023) (lf 7584211023)) (lf 3293511))) (node (node (node (lf 109961364447366) (lf 954873085252239432) (lf 109961364447366) (lf 109961364447366)) (node (lf 130853629149326) (lf 9150485880549023481910) (lf 130853629149326) (lf 130853629149326)) (node (lf 50033618231379) (lf 97866467393556) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880279) (lf 8707800062571324244042) (lf 16577880279) (lf 16577880279))) (node (node (lf 936828446616682632) (lf 138548129792016) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 16711688377) (lf 9150539933640156676168) (lf 16711688377) (lf 16711688377)) (node (lf 138003407855819) (lf 111062083518506) (lf 138003407855819) (lf 138003407855819)) (lf 1056887)) (node (node (lf 101715094446217) (lf 85767007567900) (lf 101715094446217) (lf 101715094446217)) (node (lf 97926681115943860034904130) (lf 8707610875103090622472) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 9076870068535266164902) (lf 1622086) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3522847)) (node (node (lf 2214830097) (lf 954865381221548072) (lf 2214830097) (lf 2214830097)) (node (lf 1053955576127045770) (lf 81373255860236) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 111225898279995991999184976) (lf 7748569360841078079544) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3162451)))) (node (node (node (node (lf 1597575) (lf 3309929) (lf 1597575) (lf 1597575)) (node (lf 127005875364007) (lf 131948912148520) (lf 127005875364007) (lf 127005875364007)) (node (lf 51132458639373) (lf 8117396131735627300876) (lf 51132458639373) (lf 51132458639373)) (node (lf 7852679251) (lf 8707746011679214305340) (lf 7852679251) (lf 7852679251))) (node (node (lf 1155085) (lf 9150287701274697891856) (lf 1155085) (lf 1155085)) (node (lf 2007219) (lf 1080966172667117626) (lf 2007219) (lf 2007219)) (node (lf 64327672045651) (lf 7231970434992514236436) (lf 64327672045651) (lf 64327672045651)) (node (lf 9445854497302812360888) (lf 129757136912476) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 46731190542357) (lf 1116976278524985368) (lf 46731190542357) (lf 46731190542357)) (node (lf 68723839311931) (lf 1135043453861691468) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103053766813) (lf 8707908131370195288106) (lf 139103053766813) (lf 139103053766813)) (lf 17249050865)) (node (node (lf 12550627467) (lf 864776895462899740) (lf 12550627467) (lf 12550627467)) (node (lf 7896134315035445444742) (lf 134149546344456) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7181262891) (lf 1900648) (lf 7181262891) (lf 7181262891)) (lf 3309875))) (node (node (node (lf 10134560903) (lf 3309941) (lf 10134560903) (lf 10134560903)) (node (lf 1333122668064743432) (lf 100067235512366) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 113813078204559) (lf 7674755338759085572108) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727597867093) (lf 134153036005436) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3154239495) (lf 7379535378184181071888) (lf 3154239495) (lf 3154239495)) (node (lf 101717107957927) (lf 927847081589702720) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510330671253) (lf 134150351650836) (lf 121510330671253) (lf 121510330671253)) (lf 16846119099)) (node (node (lf 954848893111279762) (lf 105563317338136) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 139101174472861) (lf 131956025983066) (lf 139101174472861) (lf 139101174472861)) (node (lf 1990887) (lf 111063023042616) (lf 1990887) (lf 1990887)) (lf 3178765)) (node (node (lf 103914386186389) (lf 1134992876326453276) (lf 103914386186389) (lf 103914386186389)) (node (lf 114912455614661) (lf 8707709954294892953608) (lf 114912455614661) (lf 114912455614661)) (node (lf 13429788193594314408036) (lf 8707746006181656166450) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3506497))) (node (node (node (lf 40134926016521) (lf 3383707) (lf 40134926016521) (lf 40134926016521)) (node (lf 1548429) (lf 138550143057966) (lf 1548429) (lf 1548429)) (node (lf 62127843385361) (lf 8707854071681992327180) (lf 62127843385361) (lf 62127843385361)) (node (lf 16712114389) (lf 127556503011396) (lf 16712114389) (lf 16712114389))) (node (node (lf 10035389081661512728588) (lf 9298059812248247402512) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 66524279136297) (lf 9298239982621621616704) (lf 66524279136297) (lf 66524279136297)) (node (lf 135254360244374) (lf 101166210285606) (lf 135254360244374) (lf 135254360244374)) (lf 141304224719085)) (node (node (lf 31337759301641) (lf 116558433779736) (lf 31337759301641) (lf 31337759301641)) (node (lf 140750441906336) (lf 7748263089678137262088) (lf 140750441906336) (lf 140750441906336)) (node (lf 7449927719) (lf 129754989428796) (lf 7449927719) (lf 7449927719)) (lf 3424537)) (node (node (lf 221199) (lf 900819985864507432) (lf 221199) (lf 221199)) (node (lf 1663051) (lf 8707809033486695284744) (lf 1663051) (lf 1663051)) (node (lf 16175194347) (lf 107764488110136) (lf 16175194347) (lf 16175194347)) (lf 3162443))) (node (node (node (lf 2885787659) (lf 1597516) (lf 2885787659) (lf 2885787659)) (node (lf 11289920815357227327522) (lf 9150539923744552026166) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 120410953392339) (lf 111060607123476) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577650871) (lf 134153975529546) (lf 16577650871) (lf 16577650871))) (node (node (lf 1204243) (lf 7379400274593406222360) (lf 1204243) (lf 1204243)) (node (lf 1531963) (lf 138551887888456) (lf 1531963) (lf 1531963)) (node (lf 1126020867820241050) (lf 120957688315946) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 1720445434587955310)) (node (node (lf 828750302635278484) (lf 1116978477548240924) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 97926681115943859833552900) (lf 7453250292487068925960) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 62129453998121) (lf 115462277578826) (lf 62129453998121) (lf 62129453998121)) (lf 3309863)) (node (node (lf 4362346513) (lf 900825483422728232) (lf 4362346513) (lf 4362346513)) (node (lf 51132727140427) (lf 93467883945996) (lf 51132727140427) (lf 51132727140427)) (node (lf 13577380161132188991568) (lf 8707800052675719594040) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 3424599)))) (node (node (node (node (lf 872488965) (lf 3342701) (lf 872488965) (lf 872488965)) (node (lf 126456052433063) (lf 1117005965339246632) (lf 126456052433063) (lf 126456052433063)) (node (lf 100344237589254090412032012) (lf 7674692288364302270476) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577896691) (lf 7674755365147364638780) (lf 16577896691) (lf 16577896691))) (node (node (lf 9887797112474236461066) (lf 79169937801232) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 16443220153) (lf 117660227125306) (lf 16443220153) (lf 16443220153)) (node (lf 64327135158293) (lf 9002857866071852417044) (lf 64327135158293) (lf 64327135158293)) (node (lf 1153058410180968632) (lf 9003056064037875679324) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10182981044251920580612) (lf 7379517368183718068248) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1423205656265465884) (lf 138552290541646) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1135028616763703452) (lf 107764085456946) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 17248952513)) (node (node (lf 1286173) (lf 8855301932278463594524) (lf 1286173) (lf 1286173)) (node (lf 1646665) (lf 7305739390291907379208) (lf 1646665) (lf 1646665)) (node (lf 15906726059) (lf 129757136912476) (lf 15906726059) (lf 15906726059)) (lf 3359035))) (node (node (node (lf 13355835527) (lf 3424633) (lf 13355835527) (lf 13355835527)) (node (lf 12550791339) (lf 9150449847353957941294) (lf 12550791339) (lf 12550791339)) (node (lf 1071971074416623758) (lf 8707773006888699510796) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 13724936103172250681428) (lf 9002902928456405270596) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 9731956871) (lf 9297996761853464100880) (lf 9731956871) (lf 9731956871)) (node (lf 135801968418983) (lf 1080969471202000960) (lf 135801968418983) (lf 135801968418983)) (node (lf 1098999269653364884) (lf 8707628905994274553894) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 70926889558125)) (node (node (lf 10268893331) (lf 900803493458673688) (lf 10268893331) (lf 10268893331)) (node (lf 16980091037) (lf 138554572243056) (lf 16980091037) (lf 16980091037)) (node (lf 1990851) (lf 120958627840056) (lf 1990851) (lf 1990851)) (lf 3326221)) (node (node (lf 103914654638229) (lf 9298113862040845713436) (lf 103914654638229) (lf 103914654638229)) (node (lf 114912455614601) (lf 107761266884616) (lf 114912455614601) (lf 114912455614601)) (node (lf 13429788193594314358860) (lf 129754318340146) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3195205))) (node (node (node (lf 79791760605869319544422404) (lf 878307490654584856) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 129754989936780) (lf 864791189114060854) (lf 129754989936780) (lf 129754989936780)) (node (lf 132505178595473) (lf 7231871355800711905300) (lf 132505178595473) (lf 132505178595473)) (node (lf 8121147479) (lf 8707854102468317904964) (lf 8121147479) (lf 8121147479))) (node (node (lf 114908697059469) (lf 1116971880478769168) (lf 114908697059469) (lf 114908697059469)) (node (lf 66524816023577) (lf 13422395464) (lf 66524816023577) (lf 66524816023577)) (node (lf 12765696388745191374874) (lf 9002893904764476096550) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 139104664395965)) (node (node (lf 10330428900450345598996) (lf 138548666662936) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 614467) (lf 8707493781512778776584) (lf 614467) (lf 614467)) (node (lf 16577798375) (lf 114362363281476) (lf 16577798375) (lf 16577798375)) (lf 3375389)) (node (node (lf 1319063) (lf 963870381587218472) (lf 1319063) (lf 1319063)) (node (lf 99740291179273090748661770) (lf 129751499767816) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943823) (lf 9002893914660080746552) (lf 16040943823) (lf 16040943823)) (lf 3375437))) (node (node (node (lf 5033517067) (lf 7084234350616960499728) (lf 5033517067) (lf 5033517067)) (node (lf 12282388627) (lf 138550679928886) (lf 12282388627) (lf 12282388627)) (node (lf 120410819158163) (lf 120956211920916) (lf 120410819158163) (lf 120410819158163)) (node (lf 70926621122617) (lf 115462680232016) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 10134659219) (lf 9150287705672744402968) (lf 10134659219) (lf 10134659219)) (node (lf 67623924949035) (lf 963886874261880908) (lf 67623924949035) (lf 67623924949035)) (node (lf 51133398294605) (lf 8707664936990316838954) (lf 51133398294605) (lf 51133398294605)) (lf 2056439)) (node (node (lf 1269787) (lf 95667980976156) (lf 1269787) (lf 1269787)) (node (lf 1630279) (lf 8117333079141820743688) (lf 1630279) (lf 1630279)) (node (lf 136905372803303) (lf 134153975529546) (lf 136905372803303) (lf 136905372803303)) (lf 3522857)) (node (node (lf 10805780625) (lf 12885426216) (lf 10805780625) (lf 10805780625)) (node (lf 59928551710789) (lf 111060070252556) (lf 59928551710789) (lf 59928551710789)) (node (lf 141303419347177) (lf 129754720993336) (lf 141303419347177) (lf 141303419347177)) (lf 3490139))))) (node (node (node (node (node (lf 155653) (lf 3195235) (lf 155653) (lf 155653)) (node (lf 352291) (lf 954873077803057192) (lf 352291) (lf 352291)) (node (lf 51132727140421) (lf 129751768203276) (lf 51132727140421) (lf 51132727140421)) (node (lf 1153054011731837160) (lf 9003074058645175894072) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 13624254603) (lf 6862891436130552741904) (lf 13624254603) (lf 13624254603)) (node (lf 133602945163411) (lf 8855301948771138011194) (lf 133602945163411) (lf 133602945163411)) (node (lf 8929206034056162730178) (lf 7674647256766074994708) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 13872528070710125199416) (lf 8707854109065387671632) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 14161207443) (lf 900803493189976088) (lf 14161207443) (lf 14161207443)) (node (lf 846779546229620890) (lf 1135023662652096588) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 68725718605853) (lf 107763548586026) (lf 68725718605853) (lf 68725718605853)) (lf 8658067577)) (node (node (lf 6107389979) (lf 7379535384781250838556) (lf 6107389979) (lf 6107389979)) (node (lf 118211393167559) (lf 107761266884616) (lf 118211393167559) (lf 118211393167559)) (node (lf 131957033582792) (lf 129756331606096) (lf 131957033582792) (lf 131957033582792)) (lf 3326251))) (node (node (node (lf 4630683653) (lf 3457393) (lf 4630683653) (lf 4630683653)) (node (lf 57728185999399) (lf 14362001448) (lf 57728185999399) (lf 57728185999399)) (node (lf 12322920481182758518798) (lf 7674728317161321299980) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16577880243) (lf 8117504244514963456060) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537246859) (lf 1116971880478474256) (lf 10537246859) (lf 10537246859)) (node (lf 2007229) (lf 9298276008120105762874) (lf 2007229) (lf 2007229)) (node (lf 121510330785989) (lf 8707754996888236507156) (lf 121510330785989) (lf 121510330785989)) (lf 16980599019)) (node (node (lf 117108257235091) (lf 9297978751853001097240) (lf 117108257235091) (lf 117108257235091)) (node (lf 16980091067) (lf 136353669906516) (lf 16980091067) (lf 16980091067)) (node (lf 942181) (lf 120958225186866) (lf 942181) (lf 942181)) (lf 3260675)) (node (node (lf 51129237020685) (lf 9150485866255372320796) (lf 51129237020685) (lf 51129237020685)) (node (lf 44535120453641) (lf 7305757404690416893960) (lf 44535120453641) (lf 44535120453641)) (node (lf 15772246187) (lf 7674674294856513683506) (lf 15772246187) (lf 15772246187)) (lf 3277117))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (node (lf 15771984011) (lf 954858784151928878) (lf 15771984011) (lf 15771984011)) (node (lf 44535523155985) (lf 8707800028486463782924) (lf 44535523155985) (lf 44535523155985)) (node (lf 136905641320661) (lf 9002920942854914785348) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 11745222791) (lf 8855301925681393827856) (lf 11745222791) (lf 11745222791)) (node (lf 1107986675685179542) (lf 9298113881832055013440) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1540295949585891350) (lf 108862791794726) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 68726792364093)) (node (node (lf 14429642899) (lf 9298059816646293913624) (lf 14429642899) (lf 14429642899)) (node (lf 1441222253865304096) (lf 76974940848136) (lf 1441222253865304096) (lf 1441222253865304096)) (node (lf 7852630117) (lf 108864268189756) (lf 7852630117) (lf 7852630117)) (lf 3178773)) (node (node (lf 8117414157133615939732) (lf 138548935098396) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 128107132035209) (lf 8560181037701221892104) (lf 128107132035209) (lf 128107132035209)) (node (lf 1957999) (lf 103366441533496) (lf 1957999) (lf 1957999)) (lf 3162439))) (node (node (node (lf 83572548509830) (lf 12885450816) (lf 83572548509830) (lf 83572548509830)) (node (lf 131403384971431) (lf 900819986133090358) (lf 131403384971431) (lf 131403384971431)) (node (lf 131955422773392) (lf 7231889370199221420052) (lf 131955422773392) (lf 131955422773392)) (node (lf 16712130791) (lf 127556637229126) (lf 16712130791) (lf 16712130791))) (node (node (lf 114909770817673) (lf 117657408552976) (lf 114909770817673) (lf 114909770817673)) (node (lf 106115288719513) (lf 9150512912042392404040) (lf 106115288719513) (lf 106115288719513)) (node (lf 138003542139083) (lf 101166478721066) (lf 138003542139083) (lf 138003542139083)) (lf 9445872513899808129212)) (node (node (lf 101715094462601) (lf 837755296490520604) (lf 101715094462601) (lf 101715094462601)) (node (lf 1728707) (lf 8117233999950018412552) (lf 1728707) (lf 1728707)) (node (lf 16577781959) (lf 129755526299716) (lf 16577781959) (lf 16577781959)) (lf 3440927)) (node (node (lf 87971266216078) (lf 864793387331960872) (lf 87971266216078) (lf 87971266216078)) (node (lf 129207314768011) (lf 8707908112678497615880) (lf 129207314768011) (lf 129207314768011)) (node (lf 8855513644349823500462) (lf 111063023042616) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3490127)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342691) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628540137479) (lf 113254932774952) (lf 56628540137479) (lf 56628540137479)) (node (lf 51132727140365) (lf 7453313345080875483148) (lf 51132727140365) (lf 51132727140365)) (node (lf 1153054011597586640) (lf 107764756545596) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 13624369291) (lf 7895909104260166680592) (lf 13624369291) (lf 13624369291)) (node (lf 1548467) (lf 9298059835337991585850) (lf 1548467) (lf 1548467)) (node (lf 8929206034056095482002) (lf 101165002326036) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905641238713) (lf 129756465823826) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 7748434236364146507923) (lf 981868287690604568) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1126002723126591642) (lf 16643981388) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 68725718491165) (lf 114360618450986) (lf 68725718491165) (lf 68725718491165)) (lf 8658034753)) (node (node (lf 14698127515) (lf 8855274910680699322396) (lf 14698127515) (lf 14698127515)) (node (lf 118210990497927) (lf 120955406614536) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449976939) (lf 127557442535506) (lf 7449976939) (lf 7449976939)) (lf 3162419))) (node (node (node (lf 4764852231) (lf 3178869) (lf 4764852231) (lf 4764852231)) (node (lf 1333122668064743462) (lf 16912449576) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 131405666967751) (lf 8707745985290935238668) (lf 131405666967751) (lf 131405666967751)) (node (lf 9224480056519836713138) (lf 120958896275516) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3154255887) (lf 7379517363785671557136) (lf 3154255887) (lf 3154255887)) (node (lf 31339772796967) (lf 8855337980866691924032) (lf 31339772796967) (lf 31339772796967)) (node (lf 117112149942421) (lf 115458653700116) (lf 117112149942421) (lf 117112149942421)) (lf 16846315707)) (node (node (lf 117108525703317) (lf 9297996766251510611992) (lf 117108525703317) (lf 117108525703317)) (node (lf 16980123837) (lf 131955757547606) (lf 16980123837) (lf 16980123837)) (node (lf 876611) (lf 103366441533496) (lf 876611) (lf 876611)) (lf 3211529)) (node (node (lf 85837127663781805736280084) (lf 10469605404) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 57729259970569) (lf 103363220307976) (lf 57729259970569) (lf 57729259970569)) (node (lf 68727060930661) (lf 103366038880306) (lf 68727060930661) (lf 68727060930661)) (lf 3408193))) (node (node (node (lf 22541129293829) (lf 3506557) (lf 22541129293829) (lf 22541129293829)) (node (lf 1941675) (lf 117659421818926) (lf 1941675) (lf 1941675)) (node (lf 62127843418185) (lf 129751768203276) (lf 62127843418185) (lf 62127843418185)) (node (lf 16443662549) (lf 8707800059272789360708) (lf 16443662549) (lf 16443662549))) (node (node (lf 1187857) (lf 7822320286348798918672) (lf 1187857) (lf 1187857)) (node (lf 35737953558553) (lf 136352327729216) (lf 35737953558553) (lf 35737953558553)) (node (lf 135254360342726) (lf 120957419880486) (lf 135254360342726) (lf 135254360342726)) (lf 139105067245789)) (node (node (lf 7896026202252887867526) (lf 1116976278525280280) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 106115490054304) (lf 7305541231908302716936) (lf 106115490054304) (lf 106115490054304)) (node (lf 7047274567) (lf 1540156) (lf 7047274567) (lf 7047274567)) (lf 3293461)) (node (node (lf 270359) (lf 11677319208) (lf 270359) (lf 270359)) (node (lf 1044945627757707400) (lf 8560226073697495678984) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7584210991) (lf 7305793459875714990136) (lf 7584210991) (lf 7584210991)) (lf 3375433))) (node (node (node (lf 109961364504713) (lf 13423370312) (lf 109961364504713) (lf 109961364504713)) (node (lf 130853629116558) (lf 954863182198439990) (lf 130853629116558) (lf 130853629116558)) (node (lf 63227757764691) (lf 101165002326036) (lf 63227757764691) (lf 63227757764691)) (node (lf 16577880247) (lf 115462277578826) (lf 16577880247) (lf 16577880247))) (node (node (lf 936836693155233932) (lf 702645107438092312) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 16711622809) (lf 9150566955237920948296) (lf 16711622809) (lf 16711622809)) (node (lf 120410684874907) (lf 114360618450986) (lf 120410684874907) (lf 120410684874907)) (lf 1056879)) (node (node (lf 101715631349897) (lf 927827290380107804) (lf 101715631349897) (lf 101715631349897)) (node (lf 97926090784102505085681668) (lf 93467615510536) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1908841) (lf 120959567364166) (lf 1908841) (lf 1908841)) (lf 3162407)) (node (node (lf 4362346525) (lf 12482723880) (lf 4362346525) (lf 4362346525)) (node (lf 1053962173196812426) (lf 6789149493632830849036) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13577312605488510992464) (lf 114361557975096) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3277139)))) (node (node (node (node (lf 1204363) (lf 3178861) (lf 1204363) (lf 1204363)) (node (lf 127005338427527) (lf 136347495530536) (lf 127005338427527) (lf 127005338427527)) (node (lf 59928551661581) (lf 8560117989505461846028) (lf 59928551661581) (lf 59928551661581)) (node (lf 7852679219) (lf 9002893916859104002108) (lf 7852679219) (lf 7852679219))) (node (node (lf 42333143965709) (lf 9297861653864642740240) (lf 42333143965709) (lf 42333143965709)) (node (lf 16443138197) (lf 1116994970222952506) (lf 16443138197) (lf 16443138197)) (node (lf 51132995624981) (lf 7674692292762348781588) (lf 51132995624981) (lf 51132995624981)) (node (lf 1153058410315284664) (lf 134155183489116) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10182728842672787832836) (lf 1134990677302902808) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 68723570860061) (lf 116562057658446) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103053717661) (lf 9003074050948594499626) (lf 139103053717661) (lf 139103053717661)) (lf 17249050817)) (node (node (lf 14698111115) (lf 7600923335263932383260) (lf 14698111115) (lf 14698111115)) (node (lf 8486430125394151096454) (lf 6936777487219280986120) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040960235) (lf 1933420) (lf 16040960235) (lf 16040960235)) (lf 3326259))) (node (node (node (lf 11208302727) (lf 3342709) (lf 11208302727) (lf 11208302727)) (node (lf 1400875) (lf 9150422825756193669166) (lf 1400875) (lf 1400875)) (node (lf 1071971074416656582) (lf 111060070252556) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 66528306045013) (lf 8707854098070271393852) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 5301723143) (lf 7822257235954015617040) (lf 5301723143) (lf 5301723143)) (node (lf 101717107957911) (lf 954868679756578880) (lf 101717107957911) (lf 101717107957911)) (node (lf 134704470204565) (lf 8560280123490093989908) (lf 134704470204565) (lf 134704470204565)) (lf 9298289549712696230074)) (node (node (lf 3691192343) (lf 8855301930079440338968) (lf 3691192343) (lf 3691192343)) (node (lf 1548445) (lf 136354072559706) (lf 1548445) (lf 1548445)) (node (lf 1892547) (lf 114361557975096) (lf 1892547) (lf 1892547)) (lf 3244301)) (node (node (lf 121506572230805) (lf 113260167282716) (lf 121506572230805) (lf 121506572230805)) (node (lf 128106595147973) (lf 9002857859474782650376) (lf 128106595147973) (lf 128106595147973)) (node (lf 13429734148749317144652) (lf 114361155321906) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3522881))) (node (node (node (lf 40134926082057) (lf 3408255) (lf 40134926082057) (lf 40134926082057)) (node (lf 1941693) (lf 7084387493895012302902) (lf 1941693) (lf 1941693)) (node (lf 101553901283135817486237712) (lf 8707908114877520871436) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16980549845) (lf 129755526299716) (lf 16980549845) (lf 16980549845))) (node (node (lf 10035389081661512728584) (lf 954842291477512208) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 66524279136281) (lf 9298276011418640646208) (lf 66524279136281) (lf 66524279136281)) (node (lf 1108003719927611542) (lf 7231970444888118886438) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 141304224719069)) (node (node (lf 31337759285257) (lf 9150539907251877609496) (lf 31337759285257) (lf 31337759285257)) (node (lf 140750441873568) (lf 76974940848136) (lf 140750441873568) (lf 140750441873568)) (node (lf 7986798663) (lf 134153036005436) (lf 7986798663) (lf 7986798663)) (lf 3473689)) (node (node (lf 188431) (lf 100060658843688) (lf 188431) (lf 188431)) (node (lf 50033081294923) (lf 9002956938666584981512) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175194343) (lf 8117450199120411656248) (lf 16175194343) (lf 16175194343)) (lf 3195211))) (node (node (node (lf 5033271307) (lf 16107724912) (lf 5033271307) (lf 5033271307)) (node (lf 11289920813158002606098) (lf 117659958689846) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 133605092925651) (lf 114359142055956) (lf 133605092925651) (lf 133605092925651)) (node (lf 9150697582724241866934) (lf 8560280153176907939914) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3422724115) (lf 702645109854011416) (lf 3422724115) (lf 3422724115)) (node (lf 33539064487979) (lf 9150666034429723279432) (lf 33539064487979) (lf 33539064487979)) (node (lf 1126020867820175514) (lf 127554758180906) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 2105595)) (node (node (lf 828746454143238280) (lf 1134992876326158364) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 116561655931074) (lf 7674611221371986198536) (lf 116561655931074) (lf 116561655931074)) (node (lf 66527500509225) (lf 1654858) (lf 66527500509225) (lf 66527500509225)) (lf 3424553)) (node (node (lf 10805813401) (lf 105558217064488) (lf 10805813401) (lf 10805813401)) (node (lf 59928820162635) (lf 101164465455116) (lf 59928820162635) (lf 59928820162635)) (node (lf 132507192107241) (lf 115461069619256) (lf 132507192107241) (lf 132507192107241)) (lf 3490135)))) (node (node (node (node (lf 1409359877) (lf 3285391) (lf 1409359877) (lf 1409359877)) (node (lf 126455515504774) (lf 14227767336) (lf 126455515504774) (lf 126455515504774)) (node (lf 1695823) (lf 103363488743436) (lf 1695823) (lf 1695823)) (node (lf 16846332147) (lf 111063291478076) (lf 16846332147) (lf 16846332147))) (node (node (lf 9887797112474035109892) (lf 927820693310341136) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1515669) (lf 131953878499386) (lf 1515669) (lf 1515669)) (node (lf 64327672045637) (lf 107762072190996) (lf 64327672045637) (lf 64327672045637)) (node (lf 8389615707) (lf 9003074085033454960744) (lf 8389615707) (lf 8389615707))) (node (node (lf 10182981046450943836164) (lf 819738700165857304) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12953559227) (lf 119860995244116) (lf 12953559227) (lf 12953559227)) (node (lf 138553297944732) (lf 111062620389426) (lf 138553297944732) (lf 138553297944732)) (lf 1157563659344281792)) (node (node (lf 15944730714125) (lf 9150449837458353291292) (lf 15944730714125) (lf 15944730714125)) (node (lf 44535120453701) (lf 101164197019656) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040943819) (lf 134155183489116) (lf 16040943819) (lf 16040943819)) (lf 3391803))) (node (node (node (lf 11208417415) (lf 3449251) (lf 11208417415) (lf 11208417415)) (node (lf 11745452171) (lf 900815588086579246) (lf 11745452171) (lf 11745452171)) (node (lf 1071970524325265550) (lf 9002920912068589207564) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 13724918087124272316500) (lf 7674755369545411149892) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 11745239183) (lf 7379562399781945344016) (lf 11745239183) (lf 11745239183)) (node (lf 135801968320663) (lf 1116998268757835840) (lf 135801968320663) (lf 135801968320663)) (node (lf 1098995421161226388) (lf 97867675353126) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 70926889558077)) (node (node (lf 10268893319) (lf 7822320290746845429784) (lf 10268893319) (lf 10268893319)) (node (lf 1581121) (lf 138555109113976) (lf 1581121) (lf 1581121)) (node (lf 133056612319426) (lf 127555697705016) (lf 133056612319426) (lf 133056612319426)) (lf 3375377)) (node (node (lf 121506840682645) (lf 117658213859356) (lf 121506840682645) (lf 121506840682645)) (node (lf 128106595147913) (lf 8117450172732132589576) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175177963) (lf 9003074055346641010738) (lf 16175177963) (lf 16175177963)) (lf 3227973))) (node (node (node (lf 84122371432583) (lf 1116999920173121560) (lf 84122371432583) (lf 84122371432583)) (node (lf 1433647) (lf 7822284278442500816950) (lf 1433647) (lf 1433647)) (node (lf 132505178546321) (lf 7748380189865518874644) (lf 132505178546321) (lf 132505178546321)) (node (lf 8121147447) (lf 8707908145663846449220) (lf 8121147447) (lf 8121147447))) (node (node (lf 114908697059465) (lf 113259361976336) (lf 114908697059465) (lf 114908697059465)) (node (lf 66524279021593) (lf 1080973869248512072) (lf 66524279021593) (lf 66524279021593)) (node (lf 12765696388745191309338) (lf 7674737338654227218470) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 139104127525053)) (node (node (lf 10330428896601853558792) (lf 9150666008041444212760) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 680003) (lf 81372987424776) (lf 680003) (lf 680003)) (node (lf 15638257863) (lf 115461874925636) (lf 15638257863) (lf 15638257863)) (lf 3440925)) (node (node (lf 1319055) (lf 12214255656) (lf 1319055) (lf 1319055)) (node (lf 99740291233316286277107722) (lf 134149546344456) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040943791) (lf 7674737348549831868472) (lf 16040943791) (lf 16040943791)) (lf 3539277))) (node (node (node (lf 80396297311661228071944203) (lf 7379382255796850196496) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 16308953267) (lf 9298276005921082507318) (lf 16308953267) (lf 16308953267)) (node (lf 133604958691475) (lf 127553281785876) (lf 133604958691475) (lf 133604958691475)) (node (lf 66528306077753) (lf 8117513262709334491216) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10403094675) (lf 9297861658262689251352) (lf 10403094675) (lf 10403094675)) (node (lf 11585104750433446281242) (lf 981901273039798348) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 68725718605909) (lf 7674674290458467172394) (lf 68725718605909) (lf 68725718605909)) (lf 2056431)) (node (node (lf 1946378251) (lf 7084369465202851627036) (lf 1946378251) (lf 1946378251)) (node (lf 47834058006599) (lf 8707628889501600137224) (lf 47834058006599) (lf 47834058006599)) (node (lf 132506789404873) (lf 115462680232016) (lf 132506789404873) (lf 132506789404873)) (lf 3162411)) (node (node (lf 12953329817) (lf 1080969471201902632) (lf 12953329817) (lf 12953329817)) (node (lf 42336231399437) (lf 114358605185036) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507057856721) (lf 134152767569976) (lf 132507057856721) (lf 132507057856721)) (lf 3539291))))) (node (node (node (node (node (lf 155655) (lf 3228003) (lf 155655) (lf 155655)) (node (lf 417827) (lf 13422362664) (lf 417827) (lf 417827)) (node (lf 59928820162629) (lf 134149814779916) (lf 59928820162629) (lf 59928820162629)) (node (lf 1085498367919587536) (lf 7305793462074738245692) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 11476787339) (lf 7084252365015470014480) (lf 11476787339) (lf 11476787339)) (node (lf 1089973376620322962) (lf 9150449853951027707962) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 8043744303020015894674) (lf 8707664924895688933396) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905775554793) (lf 8707908152260916215888) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12013756563) (lf 83567984312344) (lf 12013756563) (lf 12013756563)) (node (lf 1126003273486450858) (lf 14362001484) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 68725718556749) (lf 8707746001783609655338) (lf 68725718556749) (lf 68725718556749)) (lf 8658067569)) (node (node (lf 10537361555) (lf 837755297698627612) (lf 10537361555) (lf 10537361555)) (node (lf 127007486189767) (lf 111059801817096) (lf 127007486189767) (lf 127007486189767)) (node (lf 136355080093896) (lf 134154378182736) (lf 136355080093896) (lf 136355080093896)) (lf 3359023))) (node (node (node (lf 1105927) (lf 3482023) (lf 1105927) (lf 1105927)) (node (lf 57727112241161) (lf 14630469672) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912858300615) (lf 107761535320076) (lf 114912858300615) (lf 114912858300615)) (node (lf 16846315731) (lf 8560226102284798001212) (lf 16846315731) (lf 16846315731))) (node (node (lf 10537279629) (lf 1134986279256391696) (lf 10537279629) (lf 10537279629)) (node (lf 2007189) (lf 900825483691229248) (lf 2007189) (lf 2007189)) (node (lf 134705007206611) (lf 111060607123476) (lf 134705007206611) (lf 134705007206611)) (lf 16980599003)) (node (node (lf 10537312403) (lf 7084387477402337886232) (lf 10537312403) (lf 10537312403)) (node (lf 139100906021021) (lf 138552693194836) (lf 139100906021021) (lf 139100906021021)) (node (lf 876647) (lf 127555295051826) (lf 876647) (lf 876647)) (lf 3285391)) (node (node (lf 51131384569877) (lf 9298059818845317169180) (lf 51131384569877) (lf 51131384569877)) (node (lf 57729259986953) (lf 7453331357280361742344) (lf 57729259986953) (lf 57729259986953)) (node (lf 9224444023324234301610) (lf 101167015591986) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3326269))) (node (node (node (lf 13745036271623) (lf 3375485) (lf 13745036271623) (lf 13745036271623)) (node (lf 1053944579064422538) (lf 11677564974) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 62127843434569) (lf 115458116829196) (lf 62127843434569) (lf 62127843434569)) (node (lf 16712114419) (lf 114362363281476) (lf 16712114419) (lf 16712114419))) (node (node (lf 13892706439) (lf 9150449830861283524624) (lf 13892706439) (lf 13892706439)) (node (lf 1107986125593821334) (lf 117660629778496) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1540295949585793046) (lf 114360350015526) (lf 1540295949585793046) (lf 1540295949585793046)) (lf 114852675792889672658288700)) (node (node (lf 12282159239) (lf 954846689524023320) (lf 12282159239) (lf 12282159239)) (node (lf 1441222253865271328) (lf 6789032397843495747592) (lf 1441222253865271328) (lf 1441222253865271328)) (node (lf 7315693637) (lf 111063291478076) (lf 7315693637) (lf 7315693637)) (lf 3195157)) (node (node (lf 8117414157133615939724) (lf 9298239962830412316700) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1044949476249747652) (lf 111059801817096) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7584211051) (lf 8117414170323392626744) (lf 7584211051) (lf 7584211051)) (lf 3211591))) (node (node (node (lf 900803498022609030) (lf 13087801408) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 96218677297294) (lf 7822320307239519846454) (lf 96218677297294) (lf 96218677297294)) (node (lf 1080978823360086160) (lf 7674611227969055965204) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 16712130775) (lf 114362765934666) (lf 16712130775) (lf 16712130775))) (node (node (lf 720655664502898824) (lf 131951059927056) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 136901614297241) (lf 116561655005256) (lf 136901614297241) (lf 136901614297241)) (node (lf 121510733373595) (lf 103365502009386) (lf 121510733373595) (lf 121510733373595)) (lf 9335178535360133824700)) (node (node (lf 88520954912905) (lf 864776894657396764) (lf 88520954912905) (lf 88520954912905)) (node (lf 1613893) (lf 9002677715489687502856) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 134153572876356) (lf 16577781927) (lf 16577781927)) (lf 3473695)) (node (node (lf 1318945) (lf 900822184887795752) (lf 1318945) (lf 1318945)) (node (lf 1053962173398212802) (lf 9003074032256896827400) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1974385) (lf 8117477220718175928376) (lf 1974385) (lf 1974385)) (lf 3539279)))) (node (node (node (node (lf 1138823) (lf 3211625) (lf 1138823) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 116553870311464) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 59928820162573) (lf 7674674273965792755724) (lf 59928820162573) (lf 59928820162573)) (node (lf 1990771) (lf 8117450201319434911804) (lf 1990771) (lf 1990771))) (node (node (lf 13624500363) (lf 85771570872336) (lf 13624500363) (lf 13624500363)) (node (lf 12685041813) (lf 954865381221695546) (lf 12685041813) (lf 12685041813)) (node (lf 1744981) (lf 8117396136133673811988) (lf 1744981) (lf 1744981)) (node (lf 141303956185273) (lf 134154512400466) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1220629) (lf 10200875032) (lf 1220629) (lf 1220629)) (node (lf 1548349) (lf 16912449612) (lf 1548349) (lf 1548349)) (node (lf 139103053766869) (lf 8117504234619358806058) (lf 139103053766869) (lf 139103053766869)) (lf 8657969217)) (node (node (lf 12550627475) (lf 9150422815860589019164) (lf 12550627475) (lf 12550627475)) (node (lf 127007083520135) (lf 127552476479496) (lf 127007083520135) (lf 127007083520135)) (node (lf 7315742795) (lf 134154512400466) (lf 7315742795) (lf 7315742795)) (lf 3227955))) (node (node (node (lf 4765048839) (lf 3228021) (lf 4765048839) (lf 4765048839)) (node (lf 1333122667058085896) (lf 1117024657037197352) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 114912858267791) (lf 9002893890470824935436) (lf 114912858267791) (lf 114912858267791)) (node (lf 2007157) (lf 127555966140476) (lf 2007157) (lf 2007157))) (node (node (lf 5301739535) (lf 9150404794865009737744) (lf 5301739535) (lf 5301739535)) (node (lf 11437233557518980268054) (lf 9150485886046581620800) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 134704470319253) (lf 127553281785876) (lf 134704470319253) (lf 134704470319253)) (lf 16846250203)) (node (node (lf 14295441557) (lf 7379562404179991855128) (lf 14295441557) (lf 14295441557)) (node (lf 12953559197) (lf 136353804124246) (lf 12953559197) (lf 12953559197)) (node (lf 106994141370981130044981282) (lf 107764488110136) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293449)) (node (node (lf 85837127663781805736280076) (lf 1080949679992700956) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 57729796874249) (lf 8117414143935113560072) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129722662989) (lf 8707709977384637136946) (lf 62129722662989) (lf 62129722662989)) (lf 3440961))) (node (node (node (lf 22541666230281) (lf 3539325) (lf 22541666230281) (lf 22541666230281)) (node (lf 12684976269) (lf 131953073193006) (lf 12684976269) (lf 12684976269)) (node (lf 44535388905489) (lf 134149814779916) (lf 44535388905489) (lf 44535388905489)) (node (lf 139104933028053) (lf 115461874925636) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 44531361882121) (lf 109960827043856) (lf 44531361882121) (lf 44531361882121)) (node (lf 66524816023607) (lf 138551351017536) (lf 66524816023607) (lf 66524816023607)) (node (lf 118211594469526) (lf 127554489745446) (lf 118211594469526) (lf 118211594469526)) (lf 139105067245757)) (node (node (lf 1253401) (lf 1134990677303197720) (lf 1253401) (lf 1253401)) (node (lf 140750441906360) (lf 7453115184498247565320) (lf 140750441906360) (lf 140750441906360)) (node (lf 7047274535) (lf 120958896275516) (lf 7047274535) (lf 7047274535)) (lf 3326229)) (node (node (lf 270351) (lf 1116988373152940072) (lf 270351) (lf 270351)) (node (lf 1044949476249747592) (lf 8707800026287440527368) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7449960527) (lf 7453367412465659838520) (lf 7449960527) (lf 7449960527)) (lf 3424585))) (node (node (node (lf 1138699) (lf 1080973874818842696) (lf 1138699) (lf 1138699)) (node (lf 1071952929991475342) (lf 12214435894) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 102158438002440724053245970) (lf 103364025614356) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577781975) (lf 127556905664586) (lf 16577781975) (lf 16577781975))) (node (node (lf 936836693155233928) (lf 6862891440528599253016) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 136902151184537) (lf 131954818023496) (lf 136902151184537) (lf 136902151184537)) (node (lf 1126020867820241098) (lf 115460130095146) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 1007727)) (node (node (lf 6789122479188201341064) (lf 10469310492) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 97926681079912863791333380) (lf 6936741458422261956616) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642313) (lf 127556637229126) (lf 66528037642313) (lf 66528037642313)) (lf 3211559)) (node (node (lf 2214797329) (lf 1116994970222805032) (lf 2214797329) (lf 2214797329)) (node (lf 8634058124478159274122) (lf 91268860657676) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13577380161132323242064) (lf 8117504242315940200504) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3342675)))) (node (node (node (node (lf 1597579) (lf 3244397) (lf 1597579) (lf 1597579)) (node (lf 127005875298439) (lf 138546787221544) (lf 127005875298439) (lf 127005875298439)) (node (lf 59929625468941) (lf 8707691942095406694412) (lf 59929625468941) (lf 59929625468941)) (node (lf 7986896947) (lf 7674737350748855124028) (lf 7986896947) (lf 7986896947))) (node (node (lf 9887580933094851559428) (lf 819734300642836496) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1548473) (lf 1135009369000869946) (lf 1548473) (lf 1548473)) (node (lf 64327135158341) (lf 103364025614356) (lf 64327135158341) (lf 64327135158341)) (node (lf 1121531563521933496) (lf 134155988795496) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 83418980732527781374738436) (lf 95667712540696) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 68723839311901) (lf 131955220676686) (lf 68723839311901) (lf 68723839311901)) (node (lf 138553297944788) (lf 101167015591986) (lf 138553297944788) (lf 138553297944788)) (lf 17249018097)) (node (node (lf 14698373275) (lf 7822284264148849655836) (lf 14698373275) (lf 14698373275)) (node (lf 8486466154191170060422) (lf 7231925392399170682888) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16846266603) (lf 1998964) (lf 16846266603) (lf 16846266603)) (lf 3359031))) (node (node (node (lf 13355786375) (lf 3252619) (lf 13355786375) (lf 13355786375)) (node (lf 10994736874783047434250) (lf 864786791067549742) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 936862535504150670) (lf 8117477196528920117260) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 112434676557187077582389332) (lf 9003074060844199149628) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5301985295) (lf 102264245534736) (lf 5301985295) (lf 5301985295)) (node (lf 101717107859607) (lf 963875879145537600) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098999269653364932) (lf 9003056024455457079316) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2072701)) (node (node (lf 5838675991) (lf 9150449835259330035736) (lf 5838675991) (lf 5838675991)) (node (lf 2072765) (lf 138553095848026) (lf 2072765) (lf 2072765)) (node (lf 1990891) (lf 115461069619256) (lf 1990891) (lf 1990891)) (lf 3260685)) (node (node (lf 121506572230797) (lf 116558702215196) (lf 121506572230797) (lf 121506572230797)) (node (lf 110514274869385) (lf 7453367386077380771848) (lf 110514274869385) (lf 110514274869385)) (node (lf 13429788193594314408012) (lf 8117504239017405317170) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3547567))) (node (node (node (lf 79791760533807327459983364) (lf 3506559) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1941645) (lf 9150422830154240180278) (lf 1941645) (lf 1941645)) (node (lf 132505178595529) (lf 9003074034455920082956) (lf 132505178595529) (lf 132505178595529)) (node (lf 1135043461982863572) (lf 134153572876356) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 10035389081661512712200) (lf 9664299024) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 35737953443865) (lf 927851479636213832) (lf 35737953443865) (lf 35737953443865)) (node (lf 1794139) (lf 103365233573926) (lf 1794139) (lf 1794139)) (lf 141304224653533)) (node (node (lf 31338296188937) (lf 131951596797976) (lf 31338296188937) (lf 31338296188937)) (node (lf 565315) (lf 8117197971152999383048) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 108864805060676) (lf 6912794663) (lf 6912794663)) (lf 3490073)) (node (node (lf 1288047087359016974) (lf 927841584031383592) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 58829174317131) (lf 120955406614536) (lf 58829174317131) (lf 58829174317131)) (node (lf 16175194319) (lf 8560172056890246201400) (lf 16175194319) (lf 16175194319)) (lf 3244363))) (node (node (node (lf 2885804043) (lf 5756068777307456864272) (lf 2885804043) (lf 2885804043)) (node (lf 11289920815357025861650) (lf 131953610063926) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 118211795902611) (lf 115458653700116) (lf 118211795902611) (lf 118211795902611)) (node (lf 2039929) (lf 8707908148962381332554) (lf 2039929) (lf 2039929))) (node (node (lf 5570207763) (lf 85772107743256) (lf 5570207763) (lf 5570207763)) (node (lf 67624059232307) (lf 13825065036) (lf 67624059232307) (lf 67624059232307)) (node (lf 1126020317460381850) (lf 129753781469226) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 2105591)) (node (node (lf 828750302635278472) (lf 7084333436405832597532) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 13423386818) (lf 7748398197666958622728) (lf 13423386818) (lf 13423386818)) (node (lf 108807456308923179341512744) (lf 120959835799626) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3457321)) (node (node (lf 10805813393) (lf 927847081589604392) (lf 10805813393) (lf 10805813393)) (node (lf 44535388921869) (lf 103363488743436) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507192107217) (lf 120958627840056) (lf 132507192107217) (lf 132507192107217)) (lf 3359067)))) (node (node (node (node (lf 4630585349) (lf 3375473) (lf 4630585349) (lf 4630585349)) (node (lf 126456052375686) (lf 1080980466318344232) (lf 126456052375686) (lf 126456052375686)) (node (lf 44535523139655) (lf 8117414146134136815628) (lf 44535523139655) (lf 44535523139655)) (node (lf 16443662547) (lf 8117477222917199183932) (lf 16443662547) (lf 16443662547))) (node (node (lf 9887797112474236461060) (lf 981863889644093456) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 2007225) (lf 136351925076026) (lf 2007225) (lf 2007225)) (node (lf 51132995510293) (lf 8560172037099036901396) (lf 51132995510293) (lf 51132995510293)) (lf 8389615675)) (node (node (lf 10182981046451145187332) (lf 7822239225953552613400) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 139101174472891) (lf 9150566961834990714964) (lf 139101174472891) (lf 139101174472891)) (node (lf 1135028616763703452) (lf 114361155321906) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3162371)) (node (node (lf 33537051025429) (lf 900805692481929244) (lf 33537051025429) (lf 33537051025429)) (node (lf 57729259987013) (lf 8560117987306438590472) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943787) (lf 129757942218856) (lf 16040943787) (lf 16040943787)) (lf 3440955))) (node (node (node (lf 13355901063) (lf 3506553) (lf 13355901063) (lf 13355901063)) (node (lf 15772016811) (lf 7822320302841473335342) (lf 15772016811) (lf 15772016811)) (node (lf 1712209) (lf 114358605185036) (lf 1712209) (lf 1712209)) (node (lf 13724936101522781798484) (lf 111063828348996) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 13892722831) (lf 864770298393133072) (lf 13892722831) (lf 13892722831)) (node (lf 828762948696850582) (lf 113262583201856) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 9003002017000365523092) (lf 101166210285606) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 68727329366109)) (node (node (lf 12282175639) (lf 109961363914776) (lf 12282175639) (lf 12282175639)) (node (lf 1441187618913452064) (lf 5460866824533992112136) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 7315726437) (lf 129754720993336) (lf 7315726437) (lf 7315726437)) (lf 3457297)) (node (node (lf 121506840682637) (lf 119857237147676) (lf 121506840682637) (lf 121506840682637)) (node (lf 128107132035269) (lf 8707745983091911983112) (lf 128107132035269) (lf 128107132035269)) (node (lf 16980484331) (lf 7231970454783723536440) (lf 16980484331) (lf 16980484331)) (lf 3260741))) (node (node (node (lf 110510650499207) (lf 107215269134376) (lf 110510650499207) (lf 110510650499207)) (node (lf 1360147563759878158) (lf 105565330604086) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 131955422773448) (lf 8707610881700160389140) (lf 131955422773448) (lf 131955422773448)) (node (lf 7986798647) (lf 9003056050843736145988) (lf 7986798647) (lf 7986798647))) (node (node (lf 88520417976457) (lf 116557896908816) (lf 88520417976457) (lf 88520417976457)) (node (lf 12953526455) (lf 1117002666804346952) (lf 12953526455) (lf 12953526455)) (node (lf 121510733439179) (lf 9002956955159259398182) (lf 121510733439179) (lf 121510733439179)) (lf 9445872513900345131228)) (node (node (lf 10330428900450345598984) (lf 9298239960631389061144) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1614019) (lf 6936642379230459625480) (lf 1614019) (lf 1614019)) (node (lf 15638257831) (lf 1605700) (lf 15638257831) (lf 15638257831)) (lf 3490077)) (node (node (lf 1269911) (lf 1080963973643681832) (lf 1269911) (lf 1269911)) (node (lf 129207314800843) (lf 8560280116893024223240) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911055) (lf 108863999754296) (lf 16040911055) (lf 16040911055)) (lf 3359055))) (node (node (node (lf 9597722763) (lf 83572547584016) (lf 9597722763) (lf 9597722763)) (node (lf 12550824083) (lf 7379562422871689527354) (lf 12550824083) (lf 12550824083)) (node (lf 133605361377491) (lf 129752305074196) (lf 133605361377491) (lf 133605361377491)) (node (lf 13872528070710259515496) (lf 120960238452816) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 12013707411) (lf 819738698689347608) (lf 12013707411) (lf 12013707411)) (node (lf 11585104750433446215706) (lf 14227767372) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 51133398294557) (lf 101166478721066) (lf 51133398294557) (lf 51133398294557)) (lf 2023663)) (node (node (lf 3959660571) (lf 819740899189112860) (lf 3959660571) (lf 3959660571)) (node (lf 56630687899719) (lf 97865662087176) (lf 56630687899719) (lf 56630687899719)) (node (lf 136904835915977) (lf 1704016) (lf 136904835915977) (lf 136904835915977)) (lf 3244331)) (node (node (lf 12953329809) (lf 1116998268757737512) (lf 12953329809) (lf 12953329809)) (node (lf 59929625469003) (lf 1146892) (lf 59929625469003) (lf 59929625469003)) (node (lf 141303419347153) (lf 8707854095871248138296) (lf 141303419347153) (lf 141303419347153)) (lf 3318163))))))
set_option maxRecDepth 524288 in
private def p32045 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x317466c8905059a274a66cc2d71f2131764978a5905a227ca244c3650911316e62d8c5d0946336262dc49b092e316a7dfc0bd1dd13ef60a08fae9f77065405c81e48ec31edc3b0446b830a1a8423584da9f7307ec0b74bef8d520c1a5b2c55f0b0d27460d18bee9233394c657849f1d2123fe2ea85d30a79217e09f82be907720f441d485b90b6217c48182cf11fd217e16d82d513a1216e16e82d305b2246242cc85b10b20b6c42f485b85ba0b6442d4b5f814e072259fcb5f16ca069c0d48b3e96cb2d940d18b569f6f157c2c14b5f96be2d240d28bae987b0fec20a8c3c9f6b03c43dc493786ae009408d8f6106e112263158488924724dc4914fb3831202940e14fb18e2617043704faf8cde0e2c2694cdf8cde134a630cc6119be126466d48699ace320424c8d8e8913042c2444861879a0f44213839890bb218443482d710b93eb61b185a50a79004e29a8013043d3eae0ec81df02dd3ea601a80649f4f122c242814509a51e163d48784926f24dc16b82cd13c124de4ff82d114c1248e4918913059624da7d2c10109153e8e7ce8f9e9f4300440324f9f806a087a7cec5670ac61c0213ac20704e93e6e0fa816e9f330d9408084889f2f1aa41844a95957a26c41888a949f2b1c541a84f9386ca12227c8c91b059624ba7c7c5bf0a79204e409872f8ffe1cba7c6c2c5027e051c0354f8b8abe086a76bc1fd065a0d423c3ced70f0d3e2605682609f0f1aa41854f8583ee029c0764f8383f20d327c0c2691eff17842ee853c86db0d5c1b64f7d840a01cc11c4f7b87a20f3421683989eef3ddc72983a71c713dde1d683a11cc930de61b8f7718520fec6294f77986e3ddc1fc8c2c9ef30eb42a183709eef0ffc61bcc3b186e10446114f759702033c5fa4f738df61bd434c4f71828213423c1c35b0b261e0c7b44f6f88020ff472d4f6d80463d9a7b5c1d903be05c27b4c20500f608e27b3c54706e51f063ff87c09ecb07640ef81768e9b1ffc3a64f6385ba18f27b0c7c30e9f1ea43a74f5f8a6214cc35a4ebd8ad23af2137c6fd0df6084c16381e304dd097e2e680ad04bd3d7605e80ec9eb70ccc7acc71506a53d5e38483429eab07fc1a946e9814e0294374803900313d4e1ab84070a8e0dba7a8cbf904a6350a78bc5451e2d3d3e07887448f1b1a94388870082f31a24347870081e3210c3c640eb81e20774075417582ea076c0bc4f4d825e13027a5c10b09193d2639687ba9e8f007c1b74f4586c200ec06483989e870064763828505853d0604283e89cd706340c483e89c9b1eac71ec8530f0d1a9635286a30a79311604283ea986736141fd8d70984b30cc7268c251c7930ce61983fd07f63112619ce6b082a30ca79fc5a107ce1aac29e4f3d83a6034a79dc6a70a261b9279cc18109b9309620183fb18493cde2e685f09e6b173410582609dc303247704f33810a0fb2798c6ab08f213ca797c5131d0b0cec3734e499c9239342098c449c93104420b8c249883310474284151c913cb605e80ea9e5702f40e5c1ff01cd07260e481d903953c562978f150b713ca625180f502393c9e16b82d114b53c960fd81769e47022c29a8531048e063c00c472d908a1cb2790c0e1078a01a278fc5d90c113c762c78de49e370384054469b8d521c0234bc69b0dee1a5a3a8c7f110a61d4278cc6bf082e16e278bc6c10b713c5640a884310053c4e2c785b49e2330441fe8de49e1f16442da474b83ea05ca393c7bf0e4e1d2c08e4f0d86de3c2e2dc8f098f7a205e41b88169e0f1b0431f4f058e4e20c431f4f038ce6052c16147d38fa6210c3dc44638bce118a780c16702c6079277fc549004a128c1b94efd8bf617d43804efb893603dc08e4ef98ce6052c2684ef7903a1d2a77ac7d310861cca779c6870d161c02778c1a5082e027a777c1370cb6057c3418eed8eae200441f4eeb8bae1822774c5d904d9326e341879710a620e2648c6a709e518361b18c908b770adc2dbc03d043d148e2dd85230b6d181e30386f90c1932462d2808f07d532266488c9b053e3222648c2a5052e3242773c6b1060d3b9607e80fb03c93b8e3c6884310593b862f184389d43178c21e46e9836206e405281e501f63a82373c6e70dea1ba2750c0a9003206c40dc8ea09dbf00fc00c4edd827e0b840b74edb8ee61f2e3ff87ca9db31bcc2f888511daf214c40f47c590861f4a390c7210f891f661af87d88efb210c3be47c78f8e1f5276ac3ff1ac13b4e0a081e48fdb1c9c3f6480f8a9a0e0a391c723101d1e4639387908f8f1c8c3e3478387b61cac3c14ed18fa6210c40a476f908a1dba767cbf704aa3012766c35f077e0dda3ecc4b506f11cae39587d88edb210c3b64ecb8f1e1dfe41b877e8e7f209c39f4ec9828a052400c4ec7828e050c00c4ec5827a04ec00c4ec38d4e3b060c684f29d7f02b406a4ebd8082087a75dc1f906a5211e3cd8853108d3ae611e826a9d6f076c0ef81c69d6b3ad46ea83fd1bcd3ad620084131b9d3ace0c4818d07d93ac67588de9082a373a758c40307fa3762757c1b5037a0792610c1dd03c2071a60fcc1f1842104c71a4c1f882a104460f4ead873e0eb45e14eab8dea09041854ea99aa617a46a84ea79d4e3a8c56d8447888e2bda753cb0b15de3a96227844111b93a8e226844315c53a8601e81e49d3f3a7c62684131d253a7e20a84111891) (ReplayFast.packedGroup 6 0xd1a79ec1eb0e821d7c79e50b1818a08441364125824a0062857c47309a142b6014820e8fcf178c3f3405180a2057a855c9c30a1a2c32854c14b09a51fce7e1826c8fcf032413647e38fe61f8a398c7310fcd429e0c881e4909f05fc34f884f035d1ca63a98728a0af050442e472b884a108c2a6872b07b90c7618e90569f4f03247d350a58132428e39d87c2a1431c8c3dd509f9842071c074805f2105427635882430615426e79f8018a13338cc64b84a31c19425e79f8064a12b078407750938b821822848c389086d423e05c80ec986730cc6ad508d871210ea845c04f01a90d161a281af0ebe1eca844c0af01a541662d88ef0a0af416411d835303b2077482b508783ee00640c381210385421638d8f54a0ab05fc82a47878b9a3cd43c385eea107061c0c48018a10305042695055862a415283fc13502bd3d660ff8f588fc31fe43f0507d8ae6014c7b6507b83163e1a83cc1f5025a3dac0e150778dee1bec37250758e76206a5fdcc0117f20fe45fd507387fa3592838c66b0e0141be1ea906d8ba2108a312c6250e0141ae0fc90698e360d4a833c6f904d91cae3958766a0cb008c04e5063a0c6104c2008d58a0c735841fe8d76a0c31ac4185505f83ea05da778c0ad0b9a3bc282ec17f062206ba82dc3170e120d1282cc23b0dea1be418581e12069415e81a86fd0615415634f82fea0a71c2482750518e36182a827c345209b1b2440687aca097048400c47f38fe6131a824c05101a940ce3879032a08f1a841ea84dca08b0d0c801815ea0873b1c16250418146006281fc4f709ea11cc290503d83f6039a81dc0ad20730d1480880d2a06f02f481ac23b04d540ce80a9031a00a17ba426c5b10e0e14340c0869d07aa1b2442684dc909f1b243b0884ea05f02f47c2502d83ba078c0b8502b827e0b12814c0350439409e1de80ee9e7b3cf40d750258abe0872811c5d7017e182c656843aa043063427a501f8ad20e5a80ec1e101d1406e0c085050d3a1372426c7a9109940660cb86b309e9405e1c2843b0ffb1bfc26945f38eb21ff22f6c5f30dda17b280ac1ed20271c3c1a250118e821eca807c0bd04d5403605e8fd4a01704fc0b95009903a17c2803c40717f140163da882aa0071d5c3d9500186fa0ec27ffcf3f00d13ff62e585f09ff702f411d8fd58bb209aa7d3c5e304d53de63a787689edf157c7cf4cad8aba161a434ccad10d13db606a8ebf0be13d9e0f181768f0b1e143b44f4783f20d5279fc03100660792794c55d0b053c660fe83549e1b075c4044ef181a617bc75fc743105539262eb843a9883003c03249238a923f52430c5d70c0521761c284d290b7117430348598bb209a2363c6c70a8a1b2242bc36310c121561b28fa690a70d5c786485180423bc2425c5451e3121267248c40908b100c7b74843882a3db241ec01f1ef11e0e03d8782906f216442e483190b6248a413c3571ecd20961ab8f46901f1c6c304480186b2203a3ffc3631e7d1fee0128f288473081411c4237840a08da3dbc1f31d7d0e061ac8380841f080c10743db86b60f6a13bc20704ed09ce103827286df0d5c1b7436b86ae0daa1b9c35706e511be1ae846e87070d641c147318f6e1cc23dac7b70f691dee3db877a8eb31edc3ac47438f6e1d0a0ebc80103ad1d7e400875e8fcb20043f247a990021fea3a0c8010e811d5e40087568f4f1ea43d3473b8f521cea3cac7a90f2900363ff800c8e731ffc39c407d904e01f240ec82710491dde41387768fe720f43f947cf907a1f3a406c84b10911fe642587f88f3b212c3ce480790a6201a3fbc8530fed1fc642987f08fbf214c3ef479b90a61e6a3cbc8530f2d202e40e88308f4b20743d247d7906e1f5a39ac8370e691fa642287e88ed7210c3b5471f90861c7a3f5c8430fd51bce42a86f29013215c379480790a21bca297c8090a5d2016403852e90072014297476b900614ba3b4c80d0a5d1d9e405852e83af1da40eb47658ece075a398c76b03ad1ca63b281d680fb1cc403e400d8e520032392c72500191c7e38f800c9ff312cc7fa4447889a111a1eec35b07b911c61ae84709f4b0d947d24ed785d23b5a7b4c5931ed13fde0ff8f5c9cd70d8c7354f4186c63d027a5c62b1e953cce1b18f329dff0d5c77f4c4586c63112761c5131d850de61b1837886ef0d7c1bb4ff586be0de21bac35f06e90fbe1b183ee87d30d8c1f443e786c60f9a242c365090912361b2848c890f0d94243439786c20e5a1ccc36107310e561b0839487230d841c8439386c20e4a1f5c36307d50fb61b183ec89170d942454eb386c63aca7e3c3611f8d3f061738fc09eb707e47ad4ff38bb2182a3a9c83d0ea53fc610c821f0ac609aa7f7cebd043e157c1e64fed84ce031405e80649fd7138c0f247638ec6075a7f4c02506e13f9e08e8fe59ec20dc23bac83d0ee91fd640087f48f3320f43cc4fe3807207927f0cd3f0d8235027efc5d90c093f7611d83049fb7013c5c04fd983f603ba7ebc04f17053f5631e8fd386e23f463e0883298c303d449b4c5b98b631827e7c1fd06a53f363a688329f9700e47e1821c992306546484fc9806a01041e64fc7808215a41cc4fc58d521a8c1434fc3818a030400c437186ae0dc27e0c6691f2304fc1614eab98f6353c0d18c0099b3064c7554cad995a126c24b8c9c995b32b42518e4e98bb)) (q (ReplayFast.packedGroup 6 0x43f62eb917e8c5319ac31442fd862a0bf282dc1ed20b5210e1ab8842907b0d5c41e44af895e43f2724c0bf1c91423622b908c9daf1c5476b51df83b207840764cdd8a9a153c66e51dd80e608de2c88236a3b7137c1f651d98a763b2400c838d09a5427e0fb909ea15319cc85451d78ab2156c380432f83f20cba8eac23b2301474e041807f04d5474600a80e3037e02a285cc1f52171473e37f86fd0c5a23fa71cc03f07252f0e5e183ab074a38e25e1cbc3073a2eea8e6c5950a79472e2b08394a39300ec0f24ea59d4a235c2248af6889b4724473844d11ad4726229844f161539366bf8b8b019e2ffa19fc33f1c9a3e2265ac49d094632d28e3c2e30435471605f81e4a38707c40ad51c1a38210441fd8e1ea383383c1ff8e08a37f1694047851307d946f62ed853ca37702bc22585cb084946e604684e707d946de3888690a36b07ec7dd90a721b546ce3298696a0bb07b482e4af987ea107c57c51b1894a3fd28d7c61504e926ae26c840113550b961728172a35b187c24651ab8fe220e278dc44314311d1e0418f1a8e5b1cb43a34afd89220fe457e46378d7e18da8d4c7c3234f1cec89551a58c26125c31f51a3883e46728d0c3732147428c04e4731a1460dba394c731084505663948158a33f0bd47b447278e4e0db28cec02f0aae0e0a77dc61323223bea777c2dd1ddd3c1678287bea3370ff41b9519987820dda8c7c53709191d3e3a787c286bb023c2d283ee816b008407b835d0932463c42140b1816202d438f519790761a0a8cac41306e5464e08d91919f9a18fa8c7cf61022d46361a39009a0121ec28c5c101091946264058810a30f04042434f4b86ca3d2a8c2c59907cd460e01b8392a3031acc0cb830a924f0c5c18a8926a09f1c2434e904ea28f163c831c547228d2fee8318bfaa03f010480f517f88ae10ea8bec3231f2d45ee38b86988d371c4c34d50a181ea185408d8f4f9e9e09da2bbd0a10aed40760ec901ca2f315741ca5177823a45d677b873695fb136457e51738b320faa8b8c531043945be2d283ec88c7163c201915f22da118c2da516d80ea100c04c516b8a2e063429051698a2e14848b3c18d09ed457e03a858f22bd45962a683a700560e0a8b1cf07034620cc3a68efaa15b153c85651618a9a0e9c2bc515f88060f6a3f7c7ef0e9f1d3c08d515d882a0dba8adc08d011e0c2a869c67321a545661c88399006e0f428abc24103260c128aac4df1f49454e13b87fb062a18fa1a2c1ed0689454607c861908e120268908808a29f0fec2c785b8a29b002413b4819901620623b4c2770f2a1da28a5c0f10f451d9629b865680fb01f43b25149802a02a28a3c3731e1216d252ac31514a93c1e24d86131e0d18f624b863ca28b19f431e45f38be6057a883c2f5220d1f1e3e383daa287187c7c94f49803e0dc47a480588ecf1f2c3b35141853a05c23e4cf050f911e162c987851ed144fe29885c2a27b0cdc2e1513b8cae44e629b85c2a26f0b2c53951358b323112899c4df090944c62518c60a25f00ac02d512d8e66025a895c073013144a620e8800a24f0fec78951258b4a023c12351238b260f6a890c0b703ad118e20e80cd08c52b8e7528ae3088a233a88fc5690082088288ec5810d21446e2cc8f32a233123c7fa5117801e02a288ac4270c19444e26f8f32a22300dc1cb510f8c3e195a886c3c306e912c62588ff4a217042c3158286a21316642e151078006001411c8ecb04ed3d8e30a80f5220e09d43c980f10e9a20b47b1811aa20f0b44169811b1f9a18f2882c2f50b223df2881c55d072d11be30c80f908dd44061e18376a1ff185431e50fd8c3e3e9287dc12f02e543e601a82189c93116c72450398e1e07cc81c462989021352312c6290c4943de34f86c89d7300647e18eb8a1eb19247bf50f38e3e1d1408d506d816e41b2878c415193943be0a08170a1db11941e850eb8dee1bfc30250e98cb604dc26350e783fa0d32872c029003e016c871cf4906d93b7e0f281051dbd43860cb86b309e5437e05c80bb003143760c4818721b7017400c5011a0220d1a17ec17f0d3e0bf2192c3251f0d436633882c6865f0cbc1a94c378cc204e4158401383fe02f40098c3704d5435e2d88906a18707fc1a450c185d61c641aa484f862a213a7fbc32921093cae763801904f60b0a61bc6f921812cd613f83088027092c0094b199d92134a2f0c50509fe2c9a009c1ff00260d26194834c863b129c27b40139fee3cac86187190e36431405e86f904da00d437a81ff0bc23d641a482e905be43340098f9f0a62435c22c85c30c1a0c7411e8019053a0a7c08284bd21a214842778b35153e2cf44e1831516312cd659a8845986e211474f8e3ea1af0ba486ac03500d53ff62b88ffca1a7052c26a50d1830e070a082c109020a0792867c47b0a3941ce7389073189943361e0806aa19711cc26650c9887a117a863ce9f1ca10a3e7c8813f051e05ca862c3c50b11430e0ff90c186520d4a59acb0b14222bfc2b8891896332c6459c8b3d166a270c4268b0c8bc309ac13386f90bc20d5416f8f9e9eb30cb47ac50bf91d2111458c508d818e175c84650bd83160c2a85dc6ad0d6214f285cc12d02e142de59c88e908962c6285ac5e3019210ea17fc2ff20f71e743d64327864e41ea859c8e916721144586425f83e6097c3878e3d0f56) (ReplayFast.packedGroup 6 0x1be437f86510d2549fe93f8e90a60338cc33e8e2e9c3f076c0f180e89c13387c20283f31c11387e70f83f11c1d4bfe1b0835f07994bf60f881ed11ed262e97e8313062e262a97ecaa10622271297dc10b0979136e34e81810a0a136a97cc1010c594bde19b86fd0df21b843258f7ea15f42bc28e52af83224aba552caa506260c5c4c74aa593920c4455252f588f21482979c3fd1bc53cee19d8f3a9193221c46452f18742309a977c1df03c6024476252218b3a10a41f34e738b3e091c910808703c9313e62784031ce54bae017820e916304c40e44887a5d6221c18a88b0908f211c82a4dc18ac217926dfcdbf1b920fec6e052cb8e1a4b2a976cab90a1a2b3a590c50d0a06142459052eb86260c5c44252e9888a2c5a973c5950b854b96190830aa5c74a4405452e18dfa1be412b82530dc14b7e37e925511fd4b767628176a5b70e1485452d98216122a943c279250e0c2296bc65d059e465a96ac101096d4b4e1c48042a5a3164442952cf84fa18b2966c335024e070a965c705159d4b266ef8df9073e374a963cded1ba60e746ef4c3987f2104c61c52c5864209e48ab41038206489a961c241012148860459220a56f0d8495b52c193322a0c18a8acea15742ac59e52bf820204ca95ec6fd0df2143c32a86e2a577307470e83fd1c190abe09a82ae930b0c4c4c252b98ac20e62957d2af09ed4ade1b18539256b02fc21b52b38e1a2b2a958c4431369465e3869196a55f13d423d8520a55b02ec02152ab803e12648a352a9803600745f552a7957216c456752a59c5e38341d68baca443167c1234bcba38a117a5e1cbc324422f2a951cbcb1c8e0eb474052a183ee029c07352038ac20e42569c1db24052a1605d81470085266e569899b062a2a1292ac3370c963ec258cd255163149be0ed926ea53f24cc0f48998a50b1884942529d84ae03aa73fce671c8e39ec57e8e7e9ef73dec2b083cca537096c1848246a5332b2c55f844315714a5e3848b3ca52b14342828b088a7314d429c42218dfa1be411052938b3a0faa948c08100fe0792947c4ad1fe94a3601d839484433e74110416f9d8a05bc00c528b9fb2078c792509583b24252944c27922fa4a1e0ef82c2a50b494425e5283875a2d52940c015026549fe33e8e94a4db076c9364847908e43da760c5111d8149f6325862ca1a749f486983611efd49f61b28f7ea4f745641e352798df21bfc88e52778ab2161293ac399079105be091816ea4930b8492447f988fe18b2350c5330a6e17920c2c1850d421fe20adc1e902b60d0a7abc11303e20c5c2858f5702b71ebc3d987530ebe056a939c50f1e6148ce32a9232a297452c18c527185860b040a3821ca4df078c077526d83c603b2935c1d906a549a60958174a4cf194434a45398a7217920e8c2790611056e0e8815a8ff31fe43795265851a1b82931c5590b0546f62ef91bca4c30a041844ec188f23b0292fcdfb1ba61054608525d853e1b8292dc6fd0dfe11d4326862ca4b304bc0ba525789a213340a48394a4ab0d941b084cca4a7052c1638ef924a30d94315853ca49f0b847c8524d84fa0b0a925c2ed0d29492613e8f90a1e30e641e64f7188fe1462375c4751ee11a1665890f117d51a0634286eb0d01491e32d8682a48b11d426652438a7a48be23a8ef8a08f117403180ea98b7082c62d4e6389a648bc2664df19d02391c1cf8e628fc306143f0904686fb02dc09cc13906f9109609b87b486fb0df433084249bbb37c46ee839f1ba149062899020a47f291c2228a48a47b09e4781523b82960b1a91cc40317b548de195906aa46b0ba478c47e3806e10da212c7e308491d463a8815ea46714543715231859e026a776c13505aa3bb404d522f828a122a916c27922f948ae02a8bd89eef13d427781911f253ab67bb8eaca4533b940a65227820e0792776ceed02bd3ac67588c1718160fec60652258d8a1b047005223a4462f241fe8b5aa4470fec5e352219cc60e84723521f87f6209a90ec197031e122a64dc14b058930de64d8c36a43739dc62a83fd1cb948660f683171ead485e22f80eaa42b1fe43d64161820a122a0aec161039a05720e8c1d103593d167e38f4504cd484e90580410bc6472a49dc93b154e0b6c56f52118e1a1ed2907c2dd1269277e48889fd059a277a906cf7716f1482e020821c9d5b2f647568bba996f178c22f4c9f993e32d465b51978686465c3d752098df21bfc34c5207801e01aa902c65d026a3c32822c03500660b1a7dac3fb10a520e630a80f504ea3ed41b847b583e241123cbc83910821e5c3da82b1039a0d0a901c1e301cd48060ff8354a3ff1be437f8690813f471405e85e4813719743414003813e000c04d51fd877a00dc8bc51fb878a01b28fcc42d08bd47de05e82669cf307640f080e698af398473c83fd18ad47d60fb81c2a3e710a462251f1804a128c8f7c615124547b601b8394a3d7185407a82768aef15dc1b751e98046479e2c78852a3cb0474004809ca3c707dc07351e181ea46ba7a1c18702193bee24d8efa8f0b0d6c3c2453b8a763d0a429c54710a5476633591d8a28b15048a2433f83e60cfa31bc5450c6d458e2a29162a28f0fec8a3428f85c20a3a81dc1f32075466e2ac91cca32b008c8cd514f80464652837c547229d411e05b906e830b0614823517f8e360d52856c2272159))) (q (q (ReplayFast.packedGroup 6 0x127c6b3415b8c2a3ee200bc6fd06ca056c2e985d91eee39e419b92df24ca005c94d51cd8bf203aa7bbc5f701d5370619b8fb099230b644ac4bd5859e2762437cf7722e600547c98c908a730a2c163415b866e1bf437c815b0a721b844378a79854e05d2438d34105960b6453c486fa4ba14e61b2815b10de14e41b2935302b521be1b2815b03f62f2c1b2815b05da498c2ca81fb01ce370498681fb06ca3fe49a240e7817a039a433c3111521056e0ad83371eb21bf437c8867239a1b8493b86550ca24bfc1ba93110ac6484c7568bd5106e21c443785711bf12f5637e86f9066e1b8497b8bd4a6231bfc93282c11062389a5eacb6318ee00f45ea52ffa4ba4736433815b24ee4bfc8e6845f0dfe38447ac9311106e34e2988d2a30bc61bfc5b18c77237a00f492652ff9eb2219c93b82c90b5217148e6843f23f24cd48a0caef15564c442f74867866e0d9437e86f910ce4bfa79ac0b71e6931de2b1821a97ab1bfc14982c290eb297c168893290cf21d432886770b2a16a41cd8f5906ca171437f80eb087e116499382c91c222e2c5ff8d970ab20efc00d85e51abe02f407381e710ce466c3078923053a31da43acf5906ca2b4c43a81851a7121d61b28e7901d611645698595066e3d6414e930d23ea2f52433c8670bde21d20adc15b06ee4d420adc15b03f60d9456991410a71056e19b83650dfa1be40ad92ff8dc21954328926325fe4bdc7fa8dc12067167c12d415b82b60d94075932724c63d6437e824d1cf24c6c21f85950b5217149968dc11fea48cc819532d8dfa0cdc0ad836515a64c9c7ac8185049a39e498d80bd25424cb46e241858dfe20c441b924d058a158c7c7415b866e3d641b285c50dfe0b2492e829f05160a749868595049a2fbc27c80eb1cf22b4c22c91f517aa0b8c8db83b909a6056c95e89fb14520614508415b82b6243a5eac28b053e1bf437f926305e24bfc16385630bca14f4108862d17aa46c41e6415b93f625bc50e8a29265a056a9abc9f314120b3c4e9535593e6282416d8904a6a707ec5e5c0eb1cf22b4c5e55351a4ee0d9407591f91d5a281a29cc1fb01ce02e405d80bd0a7205ba2f7c5ef26154d3e4ea82cd120d198613c8bee830b28644f689dd144a289c38786610309056e387815aa0674cb48194b4196b208945a0534d920e27d416689d482b7044c0ad4ce3942a27d416789d496d7338c5f2822516d5338e114822319c5499637e86f90526499292ec6fd0df20a5c92e534b881e0fd461a530595a63c9219cc3390dfa1be498253498ac210b42f2534783f64d165698170a68717bc8095341959a0b4c52f533f93f627741678a2aa67b34f469783ad17014cee02a815ea06740cc51453398aea15cc59445efa00a17ba891c07b22454b3e6489172a06725bc81989faa55704147c951cd86ca03aa7dcc49d12450cb60ff832d1f292d9e0d18efa90db3b147dc436590da1bf437c8b670bce174c2eb845d1eb20cdc2e08fb10dca3114937865109620a7c15392df1f720d9441b8d37170234bc69f8d33255631b27f5c907142a0b6c4fa4b678dfe3d64970865116ce0a7c1538293058205d47bdc8311a712d9e37c83370dfa3dec37292e10ca2498c32a8ff5014e2d9c4364f7ba5c2194493186551fea21b42ca82511ef647dc6e04f7b8ca2498c325856325fe47326e0c3d1079a11646e04f718dfa1bfc2b1821f16c64b3c7bf4bd58dfa1bfc2f18f7f257218b492d8f7096cf158c97f83d11f923dec06d80e3043e2d8c7f590d3245e14625b1c56304392d865ea8b6116c6125c5b34bd5a672128c24c8bd4a6732f0424d8bb8a667357c63bcd97094631e2639c4a9257d2bf66398c7b18e22bf463b53298c2618fa436c86d2652156437e83371f624cc63288586a65349dc43653239ad6357c1d08b8a9f6b4ca46bf486d84ae3ed419b933106ee3ab443692de85430a840b84fb584ae3ed4999833708be21b49914fb584ae3ed499c80a325262be299cc2570bc64adc99b4fb586ee4ccc12b86b70dfa1be41b085612672472c0079293066e4bdc37085e5054e3ed299cc36104ae4cde19b9322a6674ccc8fc93359ad62e2c1d38d92a6670ddc1d752a39716364c1138cca875f4a8c99983a9075e2e12999cb8f0756358a998c361265f1bf437c86e10c9623fa990c31126413a8e7518adaa65b27ec4b7831113d94cae2ed8f332569389e6698df9044e2e72708c651236d2c462ba85731621316e5328ad918b628f25d8ce1117622e8c1d48ba89c2338441d783ad1c15384670883ab1c4d4ca65c583ab1abd4c9e37c86ff24cd4c9601284a312453316015802919894b6631592d895f336546b58d931afe35d42f48af8a5fb35ac6af839f1b2535be1fa84071ab1355e6f88d571ac60e746b74fb58b1636545c58d7518f2357c00e8fb4a53f4bf494f53238dfa1be4370864b237914e629c8459256d4026387900920294c860bf8344a63f195428c531d982e0fdc6f4531b86460c2a98ccddd07520e8c6e64feb9df2052c7f55317820a121a98ac56f0be14c4e37f856124ae480a988c1f1127d3a8e7518aeea61f07c40f688f2a61b1bf437c8297053e1b8a93ec6fd0dfe49f2985c70f068d17be38785eea4670ce437e86f924654c266c88d5f1aea2bf46c44d5787460ea46ab53079a72364c33e8d96a60b1b8c15081c8a607) (ReplayFast.packedGroup 6 0x178c901531980323f0c01a826ca35b13048d684b8a62b0cd409581c886831c2c98a42618ba241b41a08260a623187c24253038a664a321b2c3651ac236742518c7a9abb127c6ae52f780d200c401b843aa073112c81c403b872e00ec21c52c1806e01a250fca210ade287a95bcd8d1ac6126463e4d8b9ac2362c24c8c7aa56707740f080a7259a437a932c5a107cd47e628a86e6a2fb1bf437a8604a06315f43524df18dea1bec3484ddd866e1b9a671c6fd0dea182265bc57b0d490d063f2878a823f1c3c818834082331c5c3054005823e001408c4c238aba0ef42c24b678a62165c0bc858283a70f542e587070b62140434e85eb10521ea43f284dd03a6108a59ac31312c927968b591f50a41262e0d281a918dd21be1b08c22906f023c8928b3500310ce616b82cb12410a3e4b38a01062a27920c2c313138d027e4c592c0802f21bc04f833704b6499419c8ce303f61be437e86e1054e05cc0ef917d16ce061400b805d0b3e32dc216828f0caa0dd48fc9303065a1adc97e9159106d32de07691df017a02e494d486f8df21bf419b809f0dc21954372818523f2338c00b80d921a6029c05180e10a3221bc95b8ec5236921be0c28339013e338c0fd828f065a0cdc8fc93030d6e1be437e86e10caa005c1ba90d301c232dc4379159216a37c2437c2a71bba21ba65bc185013e005c1b093372621027e19b8017013e0614671805d085a0ddc19c91f926060cb437f8cb7205647a68e58d388a6b07ec09590dd0385027e2df85c119c607ec19c825724da027c29a91e89bbb377498c8dd7073a3782783c5451e0d458e01091629fa709047e94c73838231ca92ec70b256549563519254a49b19b492652458cd64912924c66d24913b063558ec0a4831a9c92046eb8cd61baa64dc6731935482e2b4920aa3e716748f94629828a18a276fc3611dbd1da61038768a0fb114c83e508780ba421a82cc45120b1338e19c8185066e47e4981832d002e1bfc671926500d648ce8228f7a99c7061400b8339065a338c2e0833723f24c0c37f845f0bc64bfc7c68f7a99c706141bb833723f20ce4981832d04ae338a8fcc6fd0df215648a093310dc147a60fd926d01da05cc09190dea3974bf48ac428f8dfa1be437f8f91027e0a3c0b982950dc1338e69c8d7f1abe2ffc2048fea94e3338c53891cb157929c616582d914e1472e1698a5a813f477c04f80eca35300948a35159a6ae29668ac82d305b229628acca6b05962aba65bc5f70ac632dc814442d885a472a8a0c5f524ed433632a8ff492ab0b5c16c8954984b103c1fa8c0c906f3ac469f8d2f17ea47a46994185830a005c19c932700c60cb437f91a9106220dc97b926525fe0b02611c5610a7921ae612886b080e103c1fa8c229fd73fac86691411579433616c82dd1261305e60b90cd080e103c60550cd981e10546e84c179be637642048c169ee33c241b54b6786c64bdc892486f9a7e34d469e8d2f18da17a420380250a463c247a94185802e061419c932700c60cb437f886f05260b047bd486f8df2005c0c286550db2192c2e08339264e498c02f86fd1f462d8c2f185c110dd06162e0801706724c9c931805f00c60e6c19686b70dfe2d9c8668185235220c4160829122b1061600b805f00c62d9c06e86f9049a1bf419b86e306724c9c1968fa32352095c37f8837030a3dc479581df0122137c91051a9867234e25b3c6f9049a095c37e83370dc6170400b8339264e498c031832d0d6e0334936818523523fd47fc84a51a8234f46968bf518da34dc2a0802116cd46a62e092630736350469e8d3519ca34bc5fa8541004610248d4836ea2b34c1c8ac514185ae2532869c0e10c0d390e008806a86730ce42e0925c86730ce492e47759abe35fc1ce8d6a846308c43ba87ae987730ec4b54a9395762a4c18889ae987727a418889f4962f16741f3486b90d60fdc2048e4290d730b41f88c3a8673434c93b837726a602fc98d833926ba3e1219cd31b014e0ce428986d9246607dc9a980bf21a6005c1bb83371eb21bfc93b8e110b2a16a458b816b00ba43447d98f8523f24204843848710d221aa58bc5e325fe177c16485c50dfe481c178914107da494c21f8b16a637005c9a990d306ee49dc9ad931b03f605948e2935926bb47e497e535ba6a6434c00b8377066e4c6c0b5935b01c210a46af8d4d18f22ffc6ba81a307fa267a9add353263607ec00b8165238a4d6612b91dea6a7434c00b837724ee4c4422f8df11d4635fa9a8c2f5214137c622f84471be14d060838198a6373d6437f90d324ee384400b931b05e1391e723932d882630fa98dc28b208a01aa988c03723954c360b281e4a1a73d641458017053a0a7c12b806307361adc37f90d30bc6116497f926d058e0bc433b91b7078645666cb8c791f72357a869c017049a0a7c03185950dfa1be437f90d31f460bc48fb91b70ab21792869c24d052e0a74145829f04ae03341558bff1a9a365c6918c7919e2008430a82f504e6068c03980970e6a1e3a437cff50b2a1bf486983c72152037407292ab10de0f9c98450d38ac20eec8ac90d30bc94ad67d28513257d2c5e2ef91112569111e2238b0b088e110458b52ff806a2d8a909c503163913b604684ed03313f4e0c992e49f73152401284a31fa6190278dca291e3628421b2c3651902127463843658942)) (q (ReplayFast.packedGroup 6 0x116c076549589c21ad2a49c03700d5524627584bea82f1c641949416a65b16542cb87009c8f4cb4723840d184d523e01b8064a91b0a2c91d5253871619cc929548b9efe14f42cd826aa9130cd40e45487849a403aa42ce091c4a382c2098c1aa9071b4c36b84c0a9031c4434c4aa38b2a166c807499b9dc24ffa0c2c99b030a263418b8aa2830b0c440c2547d8fce4a4ca3e547f83ba1be4135547d8c1a09a2a3dc8170a4551e60a29440906f449419088368c87190c29e5477824605caa3ac1dd02e551ce3f3860ca8e30a5c12d546fa3be4a6aa36c5650cce0e62a35c40900460dba725c2a50d2d310e7258c551c96310c7258407185551a6174945ea8cf1c5c9ed54658a421474a31c4df0979433e8678520a8c34abc28e543b888a2afa898c5492261490e29b943a86c30d841c59242a8bf0ca4873545d84f63c0aa2dc445143151661958f82a8af37b42038dfaa8ab02fc05c83eaa8a74614048544d86c20e2c0a284d1090214f261fcc3f28994cb6202932ca8a30294940544f8652505244bc899059e225a12ec25d241530fe1f883fd187d513673384091869512e37b86ff0c15453617a914d047151269058ebd1f4e3c0c7e34751826e1d4487454479d2e1b0471752d18d824b42a22c0bd04d9510e05f85d708b610e2a20c66709a1074e22181d2a87f04fc2db4fe59fca001291dc673247550f61c2845927690c3612186b1061950ee11f8f80a7ff4ffc7e354398546096a8b8c3ed286645c2a1bc5a109ca0fb2a1ac427272550ce8b78fa707d150c6044842b07d150be10f8f8b007209aa3f7c7ef08e150b61df837485cf19a41734ef183d60254778542b859a17baa14c17f062a06ba177c71905dd41fe166907ea84f12c40e2514f893a453a106c0f10406185407a876b0e3e08348d754258a66161aa11c45b0c1950863128286a83f112c9a151d58982476c25e41cf99ca345c17a8d2c81af0c848ea40d181a2073c06b53678e161ebc3d8883b103a4d9c341495192ae25242218950a83b077c184541b8e1206042828344a07302bc81c50158cda09f41634ed587f63b5217fc311202a05fc17f541986520d3aa0bc2eb069d505638d834ea4c31ab4930433186624e8a900c71b24013d260148543075a3d22a09d38d02c150463288696a81f13842424c5b98b6280a714ce09238238a2a06c40d081630b213ac0f904e9392e7258409082a3a1a725ce5d081e392aa05c6ff25fe0b12979c59907d948a691481e4981f4bcc6058c0f07e23032979d2f31ba20fdc6e752f388124bca629c40718a53a762a385430a923a72a04d4030b85501e2a185491d2d50166e98df509323232907c2d9241d4d2e4ae82d715a13a0e8b7825a989b31349a58e67080630fa626ce83189a0fdc73854038a62160aa00c33504b54ffe77c8ebca7fb42a49058c9aa44f050c91393fb8cd20b0a9fcc27b057d4fde2ae83b50b0d4fd684181c2a7e723fc30250f3840600a40aa90f2a7e3082c52d53ef8042068c04e4c5386ce2124204840518a53a366588e5509323a329f6c2e120550df62e8837ca7d73e3c370524b8ca2492a9f4c2cb27cf082c65f53298b2216e24c5c98b17d2069c5fb50a5840a01cc38f4825a14a20928cac497232a3f4499453e581ee126c238c61308e14f8e0c8810ca7c31c6c302435583b60d529efc6450a794f760fb80a7038d4f6e47f860a9f0b4acc7c253d98aba0e429ebc61f0956195a9eac14127a707d40b853d185260c229e7c6af0fd213d21c0c72107014f3638b87130cad4f2e0ff834ca7931abc29e83df09e94f1e0cb86b306110bbe17781fd06a14f162ae9110a787199c42e53c19fea0f1a9dfc8a108a228a23f4c3630fd14ef61768174a4971c4492553bb832a064400c53b988e6491486584cf0df619bc0ef8ec90a7a0f9427b504da09a0d0a357c6ab0d5e14f29dbc5d708714ed605f843aa76702341f653b18ab619ac29e53af810a02a23f4c5990a791f563f487d4a75b00dc1db806aa75700440995155895245529d4c08500314e9e03f808508714e96080801884eb186413a53a38e2a0d3a9d0c4e30916121c3359080a73f017479243dd8b1e0f729cec6c10a8a16ca130c0b704c12b8e01a8068845b2b8c56d409b8416026c116877b10814e6e3348700a73316f429e4eef83de013c777516f811e45ba9c9c04127254e5e2bd853ca72b309c618839f18954e4e2b4839491a7234c0278944a72314c42c3496992d2013c47949e793ce013c494538f8c1a03041f5538d8c4e188c38044d58cd61c0431384d4a71745cc30680c1818209aa946d1790aba4a340208ee8a713157c10f53878c3a186c38053858e2e3c7a9c1c6f10d054e062e08606a6ff1994331853ca6fb1c641758f46a02307cc808537b9bea37f424b8dd2a6f307cc057870f0b96112c7b6537785da1622173c2e720554dd6333838510ba078c21d53738b0245ea77ad16d1dea457a808d01101a94dc638c920080a307bc0285003a0064c2a9b7c57f0d494db632791b6a6d70f8421e46df8e221b7a9b4c3bb25814d9e37885f0a6cb190c8db5363817e392422d9026a6c3132c01f8396a6bf199c269535d862e0d129adc48309ed4d662a487fb0c2a4642056c5cd015a41f29abcb8b1b260eb46af4a1f943e28129a9c5650e014cde69d8d3f0d7e350298dd01f04da) (q (ReplayFast.packedGroup 6 0x48044185515a41642a2a89c6150a8a1b042c8863f105a54463be80f12299543e06180c7024954362a4849d08221afc7828826aa17105c6b255098cce1a52a83c5570ecd54162d885eea85307ac2869428aa0711cc26755018b9a46328e4cec502e100fe01f91c8a9ff15fc29e4f3d812a3cf20e8c1970d660c840e854fd832e1acc8708489061153ee88d83ed0b421b92a7cc1f51f56070aa7bc0c70031402e170900aa9eb090c29e54c5a4163b849c954b5889622823b3c767070552ce2af855d00860062808d4ed0d5e0662597c6a70dc11e5e4e18797130129d659792d714e91e5e3869011059e19743cb548b8c0a519e37f86f90d25507e2548f98a8370cec0e4540f8abe1a2c77993870b4614f29a9c55f078a16122b0c56126a50d7e1af9466906f0d7c41b53f986be522a321c35f0c854fd61af94b28fe70d7c3f9524386be490a9d2c35f27494f7e1af93dea79f0d7c9e753a986be4ea29f5c35f27d54f261af93c88d5f0d7c35753b986be4ee29d8c35f27614fce1af93f2a7770d7c9dd53db86be4fd29ccc35f27b54c661af9318a1070d7c84152b386be4aca9b7c35f26dd32de1af8cb6a6ff0d7c9bf504386be410a818c35f20614e5e1af9396a65f0d7c9cc52dd86be4b7229ac35f0a6921b61af886ca5df0d7c99752df86be4bba8e7c35f25bd05be1af816ea37b0d7c8de51b586be46d28cdc35f239d427e1af909ea1eb0d7c8cd50df86be43d286dc35f21b543761af90dc9d730d7c75c50bb86be437a795c35f1e55412e1af904a824b0d7c0924f7f86be3dfa84dc35f2175421e1af909aa0830d7c8204fcb86be421a7c7c35f1f9523fe1af88fe9f030d7c7c04ec986be3e3a374c35f0dd11e361af878c8d4b0d7c3524ec786be3b1a762c35f1d892c5e1af8ec880330d7c00c453d86be14f2428c60d28662c5c060484ba3be024239dc62709c2123239bc8510d7e1cdc39d880b103618fc295884a90a70094429433f8ba20cfa3b8c7170ee14e7e2b893668ed303d430a8768a6cb1bf430550598e0e41629adc1f3068d41ee2e6907a8fa7151c3e94ea5862e506a629c43f18a508b6752822ca6570b8ca5a52eb8c4e503a8a7c549229d4b4e38d8f1ea59b04f49cf52b582864fe20c8c19126b51986331936486470c8c3304fc386be3f0a942c53325093a8e2238ea2a46312a495a5213a6564ed2908c2db24211e1610287848a7719b429d51af8a12484a897c1872599423e06392d2a0231c349184f459f4e3d127c4c01d21411cf605f84388ddb07cc39e873f1c7a1ec47c486ed068d3f663d883469f0b1ecc3f2906c90c315c42f848038ca220c23e5c14126bd1dce0f9941e82bb013c0ae47718b0221821aac2c1057e1bdc1aa476f860a0764a6283068e5f123c7fa94048e531c3480845cf86be07ec1eb805d21b6410484743d786be03ac7ec80bb208109ce19d8b5e83070d7c7c241578bc64a4a0a9c6150742155c2a4801f06ae00a410182ad25d61dcc3b8876f0f961cbc3e0879110064674897805906de46bc13985cf07ae1114057815702a6060c3944f63804a15247b151ab86be193c37d936f236d43a692391ab21d153ce0e093aea9e317dc2ff9386a933407ca4c902aa9df19942b554ed86be1ab43589396a9d7007c4294eab89fe142c59b498b93163aaaa74c1ed03d6230a278c4f709e21a9c29051c382aa2e2a8c6c70f2319400e0f89003238544762a483709b9b0e9c6e64b9b8e2e44721cfcb9b073e2e7a6f0c3a1075a3782a73c7192831470637e86e29dab15b48d94e458cd20b12609ceb5182539066cd8ed51aed38d637d86e298af3e0c9e580a89857396461584011c8130f600b8608985f315c61e8e45080630ba710d1c11c42384c1fc8e34a9cb005c30248018bae18123e4c5410f922002a71c71b1e8d53862a08efa90131744404541f8b96507a7b4cd2f1a660fec69f46198c323da2a6fc1f5038653760ef8172a0f71c3c2f84ef188a23bc23cad07b05f918f62a4861504ea1e5441a863ca8d719a41604f6981f23b2e17a82771d963da23e9c39d083e51ac3e9915e8317062c18254db89323622a6cc2931a45515ea2b8dd2a0e71c647aa4c35a0e630d471f8403184d30d61fd8c34a9af005c8074c35882a30d2a0ec719069d449e2a3912690e709e416082bf0df650721b1c3fd17fd0d7e439835f06c6357c6ba94d707fa365412b8bfea9af0d7c1b194d59abe0fec6ba54d3a8b202a2a68c6fb0dea1a52933c71124cd533e04a8bfea5d7155c97554cd8df61b82a65c51529931954373508b83de422a7b6c70b015e112c2e585711ed90cae19582e91f05531e15c821e9f2b1bfc134433383f20ccc7ca54c58dea0d4a935c70b0ae23bba18fc715063e49ac7cb54c38476096aa14c0952851530618a90f6a97f19a48bd54bd83be076c0e24e899d12394424b8e94a977050426754b98bae10d2750c0c91d4152de0fa812b038952d613c93faa32b15248ca54b38a6615ec9f954b1830e049c0e254af83f20cac0e254ad86520b7ca0a54ab9d7a1f9aa54c50b1359529e16e82d9127127264e482dd11f948f6171923ca94b113450344eb8e0213aca4f54a38dae1b4438050afa15e1482a50c409119548d638d9234a93f4e342454cad995a182aa4ec279058d526e22d8606a93315943399110a587064c9615497817e) (ReplayFast.packedGroup 6 0x31a467d8d072262345298ec53d2b4a18949384c91992224ca612cc252639585e1719600a91b19a417186989c6f0f541304dafa64631720a5c673029652341624c999c6e384c64c91311b5d585625e84df1e99584e5978520ac2304bc1ba560f9aa22e0c1138cc0ac1b0a3414b82c28e771cec25e560b8ab619d2b04c1fb02dd23f647888fcac0f1c4c3705605a4c23eb2b01cd930752357ab00d0eb22f557fe5378b07148e0df457b4c3d8e2630f261fcc3f1abd3b8e63c8d931996365c7718d22a5db150c29f8d6495db4bb44cc4ae59516290c57687e115c9495e92b81e3087157f6ad282c2abf756947c8547583c651d2645c62519154ee626093b90a3957e6ad282c6962b128c58a55f78b4e14f2937c477099d476693781708c534764a268628a5eb4bd428e55f58d621ab4a7f55f396ca4362af8c9ed0d3e28b2af7c70b0d0557b63828b3aabd712f44348952abd3021421e55e7a70e4e3425e52f196aa4bc46184e7187f239c2af2c6ff0df21a52af1c55d19bd57860948018abbf374c6f683ab1739576637d95d8abbb036406f90dd0142568aaedd37f0d2157662d395a4abaf02149d48b17020a1342aeac7130c09574e9bf8b9aa4f3174c9ef9278aba34e347c9548b8e2e522aa72c71329c94d9637a9364ab9f00fc1cb55cd9dbe0f32ae5c7630431549ea938844ab93038c06d81e4ab8f569438055c58072087aabac00f2ae9570e0928170ab8300fc1c94289858a0a2416355bfaa3647faadecebd079956eea308018ab7319a41719480ab6f1c0413695a50ace087aadac5d90e2e4dfc38055b3859a278aad8cf9d043d56be10082f1056e079220dc503083556b60868018ab57412c0b850718b2e1ab429e466fa0e219bc29e4e01879a0f4422b8fc68ff31abc3fc4ddba71a4aaa647d1b30a41322e9c6810c99133224645849f0942376a645cdd509463802644cc891916127464755a98946128472855a78ac20e52ad2c6710cda14f2ad1cec503c95686357959fa77613d2acec5a10e01566e2cd853caac704347e144bf820a12fa1d2d563074a2e941ce8ba2874b0e941d58e06ab2b1bfc37c9594ab331a94abe5597a8420aa2acac5dd1309564e79181e4ab2307d40e15191a3220472688cb791a220eb4682558fa6fe1a4a941cc4b2506309a833c34d069e07748335301a6023712ac6c6f70ad5562e73c91f4ab1355f437d9480ab0f183461a55858e2640c437054c78ace531aac1c71325de1812ac0d1b31fe90aee31282bb265a14f2abfc4f10a3155960aa8c969c133824ab28e0aaafb1944abdc7110dc155e610f90832aef3b1c0f2557580224c62ab9c1e12ae307740e2556f8df61bd4349556d837e06dc0f2556b9f4e11927e7c71b1f9d55a60a681e4aacf07d476955659c1238941fc8e1aaac7385c5d483a11c1555869bf878caabf10f423245778a8615daaaec2b3223d556e0fd80eca137426c1855467aa36519aaacd37f22f5555e13f8018aaab03fc00c55538d7e1b146aa47e380621f8a53aca75158d1d2e762874aaaa3550c162554fa77613caaa6d37f2a97005c3c6554981220062aa3d37124021622aa2c6af09dd550e37b86ff0c114796010874d0e724792aa0d1631b1153b607a8732a1c343848925177a7be5492895c08d01123c02004cd6b1996155c004501185160a5c94d4733a2564294399400381ee068c010917700053cd6008800f0af64042733ca39157e3cd452f4db585ce161c2ad93ec9a1b39ec6da8d0d1c4618647335175825e0aa204ec075034a008404e91750009201635784f48fdb475c2c347d7a9da1c02101c9331242243c9f48916801336546c48d75199636446cb82030a8a163c1ad84d90c26201429787d70fda0022a9fc0ed23be043485d553d832654ee0c78018889322842248a18908f058c0b39291108e02a40d88f3e986730cc6b7cd6f1af20fc46b2553988b63baaa9bc143021930de10582d3186d03a685d80e8aa6b460496c553382463f0aa98c1fb017a07927f1d3b525ed39ae9d88b1882b304d40ac4923a7760792423d291209602a2150c2a102ed1d8e01e8fe28d9307847358eb30bb610ea016c549004618541ac80f509463bfc898952d0f721efc0f48923033a03c440591e104ee18fc09a869f0e0a1b24423880d214a00b43b15311894e4c42238c01f081211c202dc02b04520e9c0aa801d00b554be86c814309193fa62a48fe8aa5b128c3fd8f61223954ae06490fcaa53022c0f246818ae20b74340507d815e172c83e552787d60fa42d084f28e7b1cf41ca5525a6fe1a52a91c03f0729547e07091faa92317a478745f3826e17ca8a2c035204909861058260a17f42fc58651378a661612794cf2907913b8e30a82ad23c23b8c8a250e585b22a92849c0f50e4d409e31694fe816b068c05a4fe58abe1612396c5312051045e3968116904b00947f24727804a1c9a238c0cf10490f760b5806c80130f740048470924f249c4d34b159dfe00943a747f7844e43923efc2d9226d1f6ea8f8b1489bb003c0344423817e1164813843a883706041ea841b0fb61f7c3fb84230dde1372272c4e5292126463899092930b546c34a4927930a2642478c92711de0c4c4785521801e022c032930d82da4c32a8fc44b16454f4615293d0aa3b04bc9de551b8c8e14f2a8cc7130b82473c30455178592))))) (q (q (q (ReplayFast.packedGroup 6 0x4b5c8cb865b13b50a3e1478317062227c2150c975166a259a09cc9ad130226d4150897b137a110409c479795da1e5c0f6904714ea2c3c5378a11148e2c3432d8709186d1e5e4c0896f12f6082c3cb50478a1214345934e3784fe0c124d1caf315b62aac4d187090a1a4d7253dcfcb062e29ec5168b1b14a62c3c71b8b369f9726b44c0896f136a25ec71b89be85030a041834f57908a29864c589ac9257256c499892b0d3e2982791caf3127e2b9c5558f57134528965088a25140d3826aff8ada99172c3c4d68f5715fd2986384904c8ba31a7cb2342a192f602dc4da41398ba204e205fc0bf0e261704704959303f630f453080a7014603848e48ec5054204bc597c6e7165e1462530c0bf0b82322c7049677187a1174ac981fb156e096c7b7805d02ca03747df8a609c130cdc05f4c8bacea02fe70481fb017e296eb388ab6897f048c2e740bf897e38240fd8f6f00ba05ac0318fbf052e421452d8c8b014e028c070904106ee338c125829f05160c1c176809f272202fc84c83eb28c23d34b444c8ba10a018c0b5816500ba096c7e59101053e0bb49c894250b0e23fc79190470c020374645504799c6173c00a901094b7095c70484bf0bfa173c00a806306ee17ec2fa85bd052e42140b5816503f6525c7e591df14b60fac99791d7049a0a7c14583052a7e027c7af90cf2132521423d8afe897f38240fd84bf0146411c869966ea08f095c25fce0903f6411ca4b82971f964a84303825b06ee18349a281fb00ba05940b580dd053e07948da808b0a3a436c25f9442a54338240fd93451c120a5c7e5816b254217dc70482971f960594823837702d64a8406e85ff0b7a421414f8c8ba36a147402e81fb03ca58ac7a68c8b10d226dc5608b2715fe0c5c95d52a1a08e0ddc2de955b26ca173ca2a946113162fec4d64fcb83f64a847e5816b1f65510e42281052cfd4fd62908bfa9c1359b438b93f5014e028cb3e85810d121a341bb94432a725a0c842824b053a0a2cb3386fd0bf24a4c47f919b060e4bd404f84c11c12426457f56678af61c5c3eb809f21325a14b439666ad13388457f56878a42147425e966b25ea169c9cb56858ffe1c02b41c25327e95a06357862cacfb59b438b94432b7d51be30286910ba61754a8d544384ae4fd6b368717288654e49fa967d0b021a243468297210a096c14e946f256647341bb860d02f21f5c357809f0a3a4264b33ce2109822bfaa37d443052e0a2cb3e825b2cda1a242c08f6f240e3efcb3386fd0ba617e4a3756678e2e1f5cb33567f90d22bfab3ed66d2cd2510eb3687170b7a59f42c0857b0d121a342fe85f501d6510c1bb92070e020fac9cb81830d5e4e3428e84b72c7a21a45fd8afeacfb16f4b3687172c8513a6274851cac1714dc2d1960b0e015816b029124acf72c5c268494f91e2253a546c311151912fe9dd80190a3a12faafbc8ff2bed59e65b28fbeacef32dc3468fb0aceb1704a7255938b823d6417883370ca2539465b960694c3564c2c34a439486082c5354a3b9476082c53055c383f640f456980b90176570ab39c105208159c6051966f853a472225cc4b9020a46b2ad5c64d265d504e19a8534991707ec8da94128e771cec2604ab783f64d1252dd1df19150df652d8a37156e2a9c1be8ab2a54307ec05392a115a602e405d95aaacdb3fdc178566b8a42138425e56698e2e56fa959d2b32541599e12385a30e0156feadf8604ac874dfc14f869096bf27945af54438e2e510c72485d72a721664305857b0d123bf4b2192070d5e0fb217ec27105f9599635788ff0e01598e0468844acc309f447f565f81ca03740f2466f8cde1c02b2eccb702f1596e38b93f4a6db4dfc9b65531a87e07ec3b195310439596638986e4a68b0a749a255d78bb231da7d1c6fb2b4a3e8a8dbd37f236d408e9bf95db0d961c0205fc0bf2886392422d9497278a408c37b95d6acaf02341f456558ec60872723ce471b21594e2c0944b26e559460f68346ac9f482c1e5564d8d52581ab25c6a70e01592637e86e4ac8f05fc404564582460062b21c6af0b4214f41f68f330c4e003c70f9441072d56fe2e985d52b7d590631088feac7f04bc7fa4f718a8e3dc42da563d9c8604caa33c5d30baa519ab1dcf9d043558e671c920b21b20e42b0cc70109d64e342729618aa2b545491d5637a6022824557894305ae37128d1d1a3125e0b644a1563599ce350c6a48cc11a8a0fc46a356338a66064c2748019031e3d7ab18c1df01223b1a914d083245106562448868832706540c986b4ac5f3b1c00c81e5020e0b1ab16c01922e60642b15d3bb276558a650082d114c5589e1c38e48aad3243c4fd82cd13b927664fc82cd13b14c8679f9568961309e492744ff96122bfc27f89ac944b27744e68a25143211041be470d8e1a4c82b12d3870cad586e286896e947b280cb0d8a3c89ab135466f853ca4df051493756238bb24bfa1f9c3f31afd299651e8a0327d229921f9cd7507e636424b9c3bd1959258e4b98963059e259a29cc5390589588677281050979587e1838198883f0fd420f561d9d8e3b141785123859211548158fea8fab14cc32b4455a2b2018c418441f883e11543ea9122a3470b7416b8aae87e30fc43e3c59300f6107c3e391a2ac37082c53256198b421ad268ad37f272e4e1c34a4cfb9d8a0064772817298d3) (ReplayFast.packedGroup 6 0x3acaa18607058a44048a2900d0c1a3822485ca2113f20b6c4854e09819a16d661a8feb0b6937be12b8dee987b037c06c8035187a07926f7c0bf1bde07ec09f85bd2b4a170492482e104f609e499788ff2056173c10b85ff0e021ad47dd90db2c1137be05f85bd1bde3c74aac8e089e3b16f4ad285f50bf617f4312926d265e157c1624e099bde480405f85bd2b4a170412a827d04f24cbc704845d1e3a2b4c95982c50ad20ddc1498ead013e58da78ec45d017e43547c64e09817e09e412a8def240217040c18e091e27324469c4e09851e2c1c6e24c9199220b5c16e8acc960f27ec51582db121d10965838ab9084a25226f9cd3307ee2fd26f7c0bf05660ad42de8de7ab4a14e26f2c5210a3a138c25e4ddf950a4102627cc4f1d31374661a8ead15b5345627b941f100930f60839040966b36445ff84011ae92c8627b84a51009276678485b28f6b37cc6e884111bdd16d62da8f1d1bf51cce9c684d088ab1ed490892968273411c4e28507136d02fe09c85c1017e480459a8733187a20c40fd84550146276222ac1390b8202fc9008b350e66539453883370e2654e422a8b2104b52f565108bd513f1305e19b957c94f73efc22e8b649353262c4d447338e6604e438980bf0af632dc53d85f90e0204e43998cb70d0e370253dc5c10e262644aa185d30c861a52399d6750271064e125900c82732cd405f9201032620c40fd813901461ccc4ecc0e125b91cce05f9201032604e441880a303f64a2c06c92d689cb0fec6f344bf9bfe37542038dee840758ac0f24193832604e40538717040654e427285f901c61ccc25f89d9017e16041bb80a324024c8c96e8c5c93b315ec2c0871727b245e4a9186670fdb3cd438047338e2e080ca9c81930272029c05f920104a6092c27285f910da34b439985a70d62027a399cd2d1e82460404f44e583261c5c10180bf06f912fe38b8203032604e405f80e106fb18242e9886c8407064c2de80bf10d904e625f80eb08ba0ddc05f9201097e064c075813908aa1174b3c8193097e03ac22e81390bfa02fc9008f8b0b0e157492f8dd3173a377c1d08a64827312fc075845d017e480498284e5032617f48e686011a2a1e5c7c5857b08b610fc5698e79256604e412d960506ee09142d187010cce4f64956801928c221143998a1082730ddc1248c5d1f160a94151869529a2199c2d393d928ca4bc409c837d14220b5c10141398d0a431c0d2813889cb02fc0c984bf01d647343008d1509ca1e5e11f900c89cb02fc0c984bf01d617f48e686011a2a162c2bd845d1cf2179c06684e504b658141bb8a7b0b69139625f80eb08ba0ddc0c984bf01d617f495980bf239a1804124830f054a0a8c92f8c16897f1e5c0c984e5097e440412d80bf24021fb441881fb292e18344c2cc3514e11fb60c9879709ca12fc05f8f6f1f7e096c88089850b0e157453d920114ca1fb430092c68fdb02fc0c98f6f1f7e139425f825b22021e5c4c28a7b0b0e1574724855b284a23fc304843f01ca03743f690811c111fb69c8920700d61fb41238033060607924c2c45d00be0ef467191df106e1f4e6e98ddf182237ec6f687d31bc924c64ec890a8f2f064c27284bf04b602fc7b78fbf0af61e5c0728985240221b41228f1314223c9c49882029e27139425f825b03261c5ca9c8b218c1a440461a4a25a2da41d47894985817e440453d87172a7218342f380cd10da162c2da4931a1b63b14a3b45b59ba630446fd8de50a8e008c2da907522d921b62bd871710d91e5e38b95430c12174c4c244bf832616f42fa85fd0bf612fc59a47339e4e080a25fc0bf2402345425f883081f303e439944e5832602fc9008b35144a20c40fd949723fa018c12a91011ede3efc25f86010bf24e4419a8a7110620c3c2b68249054a0a8c2c38a7502e6156c96f870128ca0f9c2728797218d247649882cb1239289605f81930b023dbc7df8a2504aa1c5ca9c82a50d2a199caa1843f1c1128960c982a3054a092419a82550e2e54e42c08b3522023dbc7df80bf24021a54a6886ff0cce198c9bf95430b4e10fc07280dd28ca130451292d707ca431c5908fca944b13047218f9310d2289461bcac1123f0b5c165891e982f1a54a68937f0b4e51942608c8915fd2bb638b869494f7305ca118eb0930315ec2fd85bd10db4dfc4c24193817e48047928ffb0326029c0518c37254226048268607293645f421f824b23020c1c53d8831052221b253dc51d1a5a34ec53d8aeca68b1c5c34952d780ba33ea950c3211e4947b62de95589e4b3c940c980a3130202fc900904d0c0e038c8f692dd106125f64ce82d312f947b60c980a7017e48041299197813e34b2826c25703253c960c98c3784ae434a0c9c981017e48040c98b3508ab4c1441841938326181c06e80e5017e48044c08b351062017467d941308aa29c4875949b10b60ddc61b81411da642bcb314c37a3064bf2532ca65154d064e0c98ad3130202fc79295171a7127c666082251aa1064e4c089f106ee16f405f9201166a20c422a81fb259a525c25f85ff01ba33ec97e839323da569c7698533032512fe0fd926d097d2cd605f8d3894eb050426a44bf897e05ca4f8c981017e48041cd84551a710a8669a8d2f08122fd2147c28f0541260605f89812c01276eb148938936b56cc48a49818b7a02fcaac444183da)) (q (ReplayFast.packedGroup 6 0x181c0b781070b02550c671807700ca003c25f828b052e4114178871b1d76203c83485d303b202a494d48199ca2395c2508c9c8fdb38343efcd051cae3954a898db08f6b35342d9cd951a46365ca898cf0897f01dc30381072a860194019816f228a160416285b304a61552202c405097d1e5e25e82a9221646047a545b38c0e05bc8a2807700ca00ccaa182c5020e16042d9825b06523dea2d9c2490aab50547bd455184920aa4885824324a105be303810707860ef42be954300ee1764aba92d32a563ae40328015027614bc7b7924310b23ba429e824b049208ec0f081dd28ea0a0c868810d053e11f4241835d10d605ba297c2e11e5511763ef8a5d05a62b0a212c74b0151108e38d8f1886fb021ca904343aa6651d2127c4bd0982144424641078c0e01dc036834300ee181c083824f00da45146da91fd22020df220fc7771fb10df6036946906fa053c69c828b02d60a7c3ba8d231abe365c8988c7886fb1dd48ac43438e2e0bb41be424f80ee064e2eb92f6820f01dc2ec957500d102fe793891c80ef041c05f80770e2e5232083c0bf0326051c0a19041017e064c03b8581028e041c7e0806b15a5064e03b80bf020e01e617193fa80ef0d0c05f8077027e268c05f8077020e01e42de842480f301dc05f81072a86493a03bc34304ae093c1a180a7020e1e5c842842308ba425467183092a32027c1a18423049e02fc05187971d8e041c22e9543058e216c2be819324160f247fa848f043a4234013908509720e6c053929f055603342f38e231c322eb47188dad06b2081c125829f053a340c7198c970b22107c2a291e10c2a007407a8e1d0f261e3c3c892930e9a003440b852f0c12046c03c80770b6615542a8870302a21ae4786445b8946544a211c0bf0686028c763810708b6108ca72445b868602fc05187971d8e1ed4ae4845b049e041c0c995152c721fb40c79041150a092c1838b6522f91fb61a18797210a1fb4053809e8fdb1e5c6a6419383260d0a3dac0bf0686028c76381070846181a3cbc253068517465678ab90a0e2b0225ccec705850fbe6488b06849f0d0c12b80bf0686036406f80a3049e3b1c0f2908501c2029c083860719c6550c88090452c5e01ac00c93bb2c4640941de9363031e03f47a089910f2e39aca3084b9013e38a427f8e2c849f0d0c06f80e104b2181c08380bf2a86411406c80a3049e40348a2962e8687041c05f834315a60fbc2e885bd05c257f21f7c34301d6117422d8ad31cf20fbc08380bf0ba217042de8f770bfe57f4164829d06ee095412695a5210a562c18282c70e024e4c14f8ead1e46579c260966b0d6917461a180eb08ba0ddc22d80bf15a6041c1f790eb058e4e4c161829704b618346e8440d89ee13d4252852086870d0c20685bd017e041c212d5a5249d10361a180bf07de041c875924e868701141f78107017e174422e885b23be49b4a25938126ca16a412a824d05860b1c7fb81830612403416490292c4e3e743819515084a477c184809f183a388c20683428ba3041c05f920700d64354763904521b243ac336932e8b6b006485d884a884b027c21244558e3e1ee41b84343a53e24ac2da834308aa1eb409b880d166243dc54d45b5958e28e45668a83157e2664567865b026e17421f7c107017e0fbc0758ad308ba108eaf9858687df02fc1f7845d084616d48a28db48b6b29ec1f7442387de11749c88107017e01acad2904487df0fbc2de926d020e02fc3da84230b691ed61f785bd24da041c05f902f0b6b4514afc442387de17ec2fa89731c9216f42e09101017e42c49c58fbf017a084cadb853d0c3a189c357851d096e2fec27f8e8915fd0fbe93691df2202041c05f8ce32a860b1c82282c30abe54c4b119029101e26447fd900d0f2e40bc11e806b052e0a7414f853d077a3ae4316847d216a120c29083ef17f605be57f809f2131041e21185b51bde05bc05f8669014e036c0518ec701c6079408390412c2e1c5c2fc87ec8b6b02fc0b78def2c2e108c05f816f0cd21c5c6f785f90e0218949cb85a3051a096a211c16f0e2e37bc05f96610c110ad640c85b282df37bc05f82b508461ed4875827903f605bc07082911db905be0fd85b5207a02ec05c828b02dd16d609f85b5187b583412d49a3ab9203841708f648f6b108c22e82b5017e2d946da45b581ba597c8da808b21ba4d02211c0bf056a09ec2e742b58b6a392405f85d71bde526c22d9543056a108c9058fa7047a0104795470d8e1a30148038bfc8e1b1c346ad84151b091c3620784091ac9108e2ae82c51936076c0a38423072d0ad615982b50a7116d66f780bf0b6a028c763828b134630f413d90bb29661c3422e85868e1b16d405f828b04f2480405380932a323c4c5168a112c3628ac4b789fb0e1a27b2202c7b5080a102c6ec4e0989763fd261ec0a31d8e038461e955093470a2c90080bf0b6a028c76380a7012637bc30390d321d6216cae482c502f64e4ca7283771d5a268a2dac0bf0516382422e8f1d0b6a2b4c5b293911f77569416245b59c1211741458f1d272248046f780cd0bce440490383eb0b693c76704845d051648046f780bf1e3a539413c92b306ee0a3412d860d186a3fac8cb4f8d87ce0fa42988f25801e087278ece0908ba435405f8def0516382422e90eb240e410a704c28b240237bc05f85e724da) (ReplayFast.packedGroup 6 0xa2c14e81ff24da060c076953f1c2a42ea4c3c9871a91381e7038d509c2b433c5304dfba2160aa256ecdfb1afd0c7e03280370f0a0c7c1948fa90aaa0cc41a681dd00da093456e4e07980631f40d18d631a4e36846428c7c9bf728a4a5a8a189be746f421d4cff97f20084638431f849a0c7a4c3cbfd18ea068c67f431f80da1e142aa8fa904aa019414e828b006e00c456e8f5b063e2ffc6788d4d18f2348c0d182f5130d2b761cd92e7221210f423287c69407280c56f857115b937be37d86fd0ad53746551900f002e170a6dec2db145d36ce8d193549b5342c475c4da78ae615bc4ff4d079cbe128472c49b1935e15c44d84d038df65272680cfa91fd933fe6ad8d1f1b0e321463a4cdb9606283c2b88b00873b34d46978cbf1a6233941ce8d3299ab00d487c80bd1fe132e6109853c9957569482149739d8e0afa3c2ca5d0aaa1e1417885830abe16542ad90c512e649b429c4ca58ae2236a3c2c29f0f0924de2b8898e8f0b095417885550f0a16fcad2824d053a24dc19180172946506c6c98d4d15272a54549857118751e1612a82f10aaa1c74126828b0b86442499682b91996364c6cb8d4d19e2348c6ba854f0a820bd430a87849947482c2b48f449933163c7b84195891e06522aac07700da041c22b85550c1a0f0464c91fb2cd230d4651944f14ba328e03b810723f632648be855518820a2c651871b27c20ca47ef859f20d2076494d4ca380ee041c8fd8c9921d624da64cc24d0aa926460d190928aab01dc08391fb0aaa1c5cadf85550e2e01dc08391fb0b7a590caac455580ee041c8fd8c41193226442aa825b065201dc08391fb1882328c7bd4555994609542aa4ca3a08630f63368671265e43aa4c8c077193201b40838457078247ec620829f187a324c12d829d051645cc2c9cd751996357c6788d931b2e31e46918d4d06b6164ca03854f132130f603b80650066041c8fd8ca321d630f2651c0770b7a0b7c4b94ca1a6661ed21b1cd7506c6357a64cc0771f51324e19482f099233c446e94b3183b6070a3ebc7170fad11c61d5847087e307c4598439d873a0fc2644c6f71f45321e2ea9278990b0094a964c8389463d8a634c4a326b11ab629b928485031ab41404c678e1657b2632c3b72581317e1de93c483231aac0c84c0f803a43ca04dc2d301352d9e2cc91d496631734a154b0780ee485a54dc70b1ff92a1692990a894f704249d045958b2a2d9a52ecfeb1a710d7e0df8a5c820f041c12b835e94bb06dc84b4551a65e23fc2b5435f820e16f403b806d0aa216041af937f0c8e2e6a51bca3727e227d24d1c54113230bd43b44551820e16f403b806d073631041268fa900ca423401b83eb0aa21f1e6b58cf11afe35d43e38cca8aa3041c03b85bd0aa225cc91b871b188201b4032908d07d60a7c14e828b1322512c9b29399081218b48d883f2932317042fa857d07864cbcaf393f492e70bc4ad2893687ef2ffc6bf83f71ae910266af8bff081235fa49bc2f118823ea4b0e85389257411c28389c490ab411c4db455180ee01b462085512202019401a944f2896410cb298f7a906f37cc6f64551a89e01dc0369653020e16f41cd8c41049a3ea40328fed211a00dc1f583c70aa217ec2fa857d263a20c22a8cc0f1a6234d46998cbf0f8e3392243c2dd118d05be781821324a1041ea8c810702de0a8c243806102ce058c09180192522096c043808b1e0112fe6fd8dfd1b8a369ca898cfe890f181c083858102de0a7415194150522550c03b923300c905be30381070afa338c25f80610aa220dc125825302de0a2c0b68165090e4a4400c94b100ee4b8a243c521014a420c00c8517021a137c24195f682df20dc12985512a86181c0b79145097e4fb40839469077a420403083c30afa160403b874f0a4245249d495a1090e357c425872f1d1a39fc2038a70909730cc57f48378aa2550c303816f228a12fc9f6810728d20f0c2c0883704b60c3c14b8335054a14846af884b191229c4629884890971c3457f48378aa2550c303816f228a12fc9f6810728d20ef48408061078615f46718249125605b414f93db0a42212c43488372b42121c42a8015021214dc80848378b4a58ac41b492b8c0e15f42c0947521fa1d3c290860d10d65684538891d89fe37da425c70d13511d3e0fa8fb30e951546aa1860702de451425f93ed020e0ef48408061078615f41cd8ce300ee1544125884b053e1934afb808508490db6012874f06d9212e129824b0f2e0a2c25e8f4d109657dc23e92f510b7029400c484b897a3d34247814f0bce4ea404296152226519407983e90b16066c20e85578aae212c2a3893710b6101c7b8485b990a325463395131955212e1ab8c9918d208144258c5f190e32e465286150a9200bca83484b926e001429285490e8a54446de45579096155c42d80051906328ca898c6490b71d143a48721102e4e7466d919d1c75155e6808cd51926381c6d48e15040a00141ac85570c2a15147bc484b9c2632847308d071b66185488393508aa3181c25f810700c20f0c2be8ce30aa20a7c152864d04b614f47d6824500321d2ca308f568aa3550c303816f228a12fc9f6810700c20f0c2be8f4d097a212c12d855102da4f6c8678019048a4bd429e484b8c0e041c1e184bd097e3d342be8ce304920cd442592f52bed212ea328f4c897f))) (q (q (ReplayFast.packedGroup 6 0x35fa072c39b0606000c2aa80e5019a30141de87c3a76a1f0c4fb8d7e8f8734fc5fa8d2f0fa6008c2a3836f0c1a1f0c8d38ce4980b03944e3926d060646cc34b8651054e0a4c1528c3a93ef254494c82d71e35271e1818a5c81cb0c0c2aa8045138e34e40328fa9006e00cc01883c71c8a10ec2b680e493bf0a8c148859304b5039605f889b13be27d49bc80e493af42d430649c79fd62646620830300061554032803700620f1c3e9843b28060faa3cbcc0318fa36846938d6303461b04634452391ae2bdc2258b0a8607000c14b825b053a0a7c145852305c619dc2aa89c70d121a3c7b78c2322024ccc6a6879707361dd4036920700d649dc2c28033288a14c412387010606597a3cbc9910f2e151436089d7106619023cbcc051aca31fc3cb8d28938f000c14e89c70a4619dc1458297223227da61bcbff1b2e550463c49c78006148c33b828b052e0a744fb89c706ed2d7e2f48184938f148c33b800305160a7c14b829d186e27dc1e08b5f1be2305c2aa8cc91a9a364c5ff8d9718f217a40d186c1138d2d7e6a48bfd1b0631d46c38d1f03462d7a664c677186e066c6c98bff1a46365c63c8b5f8a7e2d7a61bcc051aa631fc0d18c3696bf47945af4c379b3e30146d18c7f1a5247942a08b5e93ef0a7c99989f70736524c97e49f79c22381c4c892ed13ed2d7e41990fe8b27164c89249d5a2de4f1c89245238a460ddc291881b852e0a2c0358037053a0a7c2aa858925fa2752291c297000627e488083c105160a7c14e8b5f067a35345ff8d951b2635fc6cb8c790bd21b040d1852306361e9c40d4b5f853e0f0488082f1055636546a68d931afe348c6cb8c790bd24784360947b0f1d27e614b828b053e0a741cd89d493ef275c419864121fe1b0469449d78f820dac5fc8c71034647924c8cc07190234ac4c88d6693ab35345ff8d5f1a46365c63c8797834632122c9d3c706b90c7e2998582859b124474740e59212275c16689f68133240418989148007039403680cd063e15542c994e7049a01ac86a8fed004e00dc0198e450006194432982a705260dd404c8797123f44fc2c2479798ba16a44fc8d5681332fd46988ce518da34bc68b802306b253b2001c0e506ee039486a8593063e01ac0198e45049a3fb403694e70cee155400182910f2e58f40c18099087e16a44ea4099819a350469780992cbe12740da8d3a8f2f000c14880e521aa164c18f806b00663914126806d29ce033433b848f0f0a02665fa8ce51a8234bc68b80730a92008c87f80990e6a20ba001c0e521aa164c18f806b00663914126825529ce01b40668e430aaa0aa43cb891f0b0a14cc143918125b221a40018931986e24c2001cbf518da34b40018d36923f1e5c2c982550552039486a831f00d600cc7228037049a3fb4a73806d14ca355c964891f10d2442c315921d2cbd288e6a08c6d094634ba3cbc59304aa039486a831f00d600cc7228037049a4d7c3cb49f9887e275605f8907939627d4509890707e227522c9c29f16be03947219207063e1554126806b1fda00dc0198377053a164c2c285310a66578c9998aff097a1304246850f0b85164e14e82e30b264ccc97e8a3f140a299c1058cca8b270934145829d04aa2d9c2c949eb93d627e41898a2296bf039486a4a7f862e29fa4ddd4051376089495b49bb98b2330c24c8cc88f0b02fc9a640e5863e0394a738785275a44048cc894fa3664f023c2c0e5063e15543c2894f0ca2194c2e18531154634e48148255054e0a4ca358b5f137530ee0c18d3927f626ee29080bf131625aa4a7c785063e03941cd85550d2e5344af28c23078a15fc9da91df24da095412681830616403c8a28e45129e14dcab085c2929f093412a8ec90a7a1664b1a839d129e30ea48fcab5123e283a3c2c31f0f0a191c4dd86870d164cb4a7f49bb863e1e1432380e50aaa4824a4783c71f520194a7780311375298675084648f0b0c7c07295e50d2e155461191fb14c2451403280330062391421d8d7f0f0a34e2680cd971abe12746c8494f8f0a3c9c4a78d4894c309346804661802e4b9a072c29f063e1984126828b053a095402f855501ca44048cc91ff23be49b40c18cdd221216d40868ff5094a2982072c31f0cc2093414e805f0aaa4ccc07283c50d121a3c99694ff15fe12f4af3847d002e44242da40e5853a4ccc18f82e30cc2093466a8fed04aa017c175839b0b52155470a843f0776039406e93db128e47fc26084bd19ba04146f293b9264138568ff825505160a7433b8e11049a0bac8ef8183060a337404f4e119a86355463791f11a3133762df8a6d8e22408a522ce110b85265e085910b04820062330c29f132e0f141dd831f0aaa47fc7d4806529de00c44dd85370cc2170a4ddc53d0b32557a4cbcc41063e0b8c2aa8997184615fc7b786890d1a1a3c12a8065051609347f68031137616fc9b78ec90dc618b48ed84370bca4e324ddd1390b2a53fa4cbc31f132e19442df91b6932f155489f8a44931326244dd8313132d2916126831f05c63e7c1cd855500ca00dc52249a399da35a46c38d1f18ea33746a483591345291688487c6928f29145808ab514da0fc44a347859e363c9c4a8431f8f0a0c7c8618785063e3d642aa94090f0a095418f8f59049a0a2c14e829f00260b7c70a919921f2155488485929c2b1e1412a831f1eb2) (ReplayFast.packedGroup 6 0x4104082810304ae390a724cd951abe101c6bf4e3b8006238406c80df00be03841cd8e3b20820414724883118da34f46978d35280a00942a183710f7a095c12588171a7e515ca488ce49c9341040518f2b256a1bfc33890290496403a71dc8e10006036406f805f05e20a5c820810504f638ec14f8e43849621a43da4e3b84ae000a470c00300ca38a44704ca185a229f2470c8e1000601946509459222d2386470800300ca38a688b8b29836206e484b48e199423dec650800300ca00d40198fa11882024c15f82c519361bdc37d86ff2aea095c146824b052643ac99993070dc257645888b0311c22b0c5258b29165607cc82c4ca180060a5c14f82570516304e1258ca0981b31bc6a18d55190a3462605c5d50ad52b4675a8c1318160fe460649fd95a227f2703ca4507cd379e6af8dbd98f2127c6c84d0799aa47da588c4bd0982475426f918e942b3b1c85381e5030e1472501ca031622284c2b78a1499ff138c2464cd18a3a46b265ace9f17f2542c6b04c9fa3aa12f429b83df09191a4e38886929913579493149e5993e27946834be98e2a592a56ed46309812a8e3509386948b1674ace4285850a0b1a506d1bd27691cde2508736934733fc012802317d126565068a130896226a367c6cf1be125de9cd95b0906f193c34b47fd81fe4bea3bcc437086a42d40ee81e31ce51dde97a84bc89ab15e490544098ffa1352001c4092332000a0c1cd951aea100c5ff40038006060c2dacd7f1b2a103c5ff435585be0d522aacd3504574c1c8594183881232d411590c300060ddc9d6919922024f048d981830aaa19849da91df00be093412a877719a216fc32a85b5230a143c35392730dc6563429e45b58b6a20dc95a88308eef37449368aa3191243e42e182c30caa28dc148930707ef262c4e1422b881209541269199196a477c145829d053e060c9d68555000619849da837700be44049e0822b1be2291466e94ef2212170c590858b0a3a268c4c592b1138108ae2049199196a1554001926d045633447ac85bf1bce0bc2115c29d059215540018409049a32d46e8919903064eb433093b506ee017c12a80450412531c8148aa321f2170c16f8a37253e262c1fb83d31f1a1a9c7ce87030eee08ac6de47778ef21ddc3f287b1068e4a644ca906d12ed27de4fb8d83198e089456e4da7886e369c21d4cb588124eb4880800306ee46640328031188209542aa93c1196a33424d1c9a31b0536f678d8d7e954714c455190289b4f442495e92f2948b0b8c87c94c715462912668d10907ed32d665a92bd25e60fda65ac43b22e60fda605ceb518152b462ba8da715a127f66d389fc93cb327c65a849f1d35102600184090f85206e37790528813155400189e50812206c66886971b7a0d8a668c9c919a2170a40dc9e500d600dc204806d0aaa430c2c492fd1b6634e2204ce070812279490385551c5216648b992f30852206c884937f0e22592a718c1a318d1206e4f2881a98770bc46498f5493f31c4437144098812000a4f2ce0713ca27e42aa833100060ca41a681dd27960d3c37c9109187e0eecaaf49e59c0e09544fc80030aaa30ec1e28e311c761a5c8d982a70ca244244f28bfa9c77155400183630b32442469c88312b4a28dc6af8bff08263642718cc3b07760f144fc80031f5238c434b920929de191c3f483629c633ea462089f91c5216646558f7a9c530d8c0014c3b93f2000c2aa8c3f05424424714866118760fba714c59918823ea40329173195600dc018843b264e20c270ac2d705962492703c7c3000536f6328910899a31944664c7112a4932f69bf9480997331fc28e4c83a8fa275263fd3bb09ea0244add4c3b987e16648848cdd0afe5582602d4ab21692d7e2df95a5146f005ca5149c7a8ca10f24dac70b1de1264628f8f4b09791f0e6af8bff082a36523ddc51303911db64c88d631b4231f46418d2686ab410c1aa86f7051a0d3a391c9b513b515e611f8cb88a9b0a3415193e286070cdcac4420f8cd23caa001c00306064404ac0820e86df34fc69a8d3d16be34b2107c9c700060c0c86191011b2634e403280351996089450840e581ca24446de89fc81cb483c9a540038aaa0c0c07287c3000643149b891fa80070c0c3e18c0501ca0eec1cd87c30606000c6c98bff1ad6357c97680230a9a0dbc3dc87bb0eda1c8c8618d931a723ea40328ccb004e08942bc820f260e0ab4a6c4991844a32f46618c59190633423e1c0e5060615544c887c3078a49da4e4c5310b09264607283030aaa26449038e431392431469c806b21aa4c640198ccb1c8a02fc9a78a3693932644903830314ba1a5c69c949325fa31743348293097126460728303078a264452e91b30d2e19446af82a7054a279463c8d91093e2bfa4c8c0e507760f141818fa11f52019401989c723661a5c323935f1c8a3e4c1538d391262357ca6d8c7881cb039437c8303283203944c885590606000c2aa92632bca0a94819951a9323039418187c3a4122972072c0e506061f0c4c8954700d9264607287c306060cc40018555077a0ca4a7394591f6e0d3c9e5834d2806264483386f5188207640ee929b08762b74148829317fe365463c8d971a9a068c36089c88f870c0c3e18c05a18601b23e1c303078e00dc861806481cb039403680cd0606000c2aa806b006e1dd43e147d3ac06)) (q (ReplayFast.packedGroup 6 0x33860ee8f66912f225c4524cdf9f8219a414a869499ab19a49434c939a72322e5c582231995314e69c91c318f1310621d8c29818e409260bcf751a692fc6185910a96d3475c29e4a6b9f7620c21c8cc9b072238e42b282c493a729ac4e98b6896832eb41118cd694d708941118bd893a708a41118ce0920b274c4824a0985a20b74535489990f2229416d889893a7274c16a8a08955b2ab45a0822904462fc260ac4bd098213248574bed8abe50ba48dc91b05a6250a5a3c7010ac219d23b1c00f03321d8a598d5a505812ca66b38c712142346a57cd2711f15015e00f805682b7008c0ad4ae18a86151c701436d81ea0db256ad20b079d2b16a7f8ab38b3e168c7794aad982a2d1c1138bec86930d241e74a99aafa1bec9334a87a4160f22540c04f03de3db2320c50f1e9518ee2db84d28a4b1904292863a94d31d8c81244cf9df23af426684cf0ace16da0a4d3fd0432482c10d814919bd29962ae8584929f46f421a4185851e06144a7857106dd2856afa830686df0dbc543831515a927de962953b0609267e6dd8e99190a32c24cec6511be2305a4cdcae1154e0c5c4cf4989955e15c455649239246262456283151501253e14781850ae22a920dcc5bf037122a664589489093212462988a892831144974492393120c5c1888a9891c740c419b960691c350ec46148bf95722a441898b0e9153503472d840f1851112e45f844b15651f1e91f88a8836b06f40da90968d172c945918571143915568d789b6888f4eecb2b44219cfa343c73486191b6d0e8e522853d070e381a1b7caa513390d7e2b890e883731b4c36595c683631c74996417ba78e146a0acc1df1661037e24e88188007000c02f806b006601b40dc829d21aa0a4415f80df05460d3415382571e7e06c4b1e848f021e05ec01b802701c201dc022815906de440412592771fda23847f1844706bd0dbe022805f00da01dc00180e100d6009c01b80df1e7e05ec0dc810f036200ccb1e848f04ae0a8c14e82a705220d3486a82bf0d2e05662c488311a6234d46a08d3d1a7e34b468b83a30bd21b0430a8aad128229a43e4930f084205620dcc05f06ee06e212cc4c119fe12f20dcc1b900be01b4001806b006600dc07090d50eea095c129824b20e63fb412c835f9c8a3174a2b8a6484b3000c12b805f00d600dc03680e10eea0a7c47141b980be0ddc02f800300da038403b85891b26280c083c2571c91017e0018259077a248c1af805f03720f0ca8f839b020e15fc345868d0d0e546c1078257148a3dbc1b741078006036412c89232a3e041c1de83c30736500c18f85831f6e37cc2ad83eb04ae094c125829f18664f2c891839c86bf000c032803506be09640dc83bd0d0e1a2c2bf83c32a3e0e6ca8d932d148a0dbe619824b0f8d0d7e12c80032a3e041c0328031077a0c7c6f98923280600d41e1825704960e6c1f5835e8373000c1b780df00ca253c0dc911686df000c491836f129e3b942aa8e290031253e00182592a3e0f0c1cd825704a6092c471492381463102471cd5f18f2365c7248d4d19e2365401292d08e334eec27b46458e163bba2aac05f20810dbe0f080d9212d0d7e61987c684b3000c12c835f01be430412c835f000603841b793ad129e0dbc9d6825906be000c07085551fea095c1298e8e86df0d7c00180a300be0964322820f01c2029c03b86971ee6194412b825304960a4c183836f1c921e12322c29d06be09641cd8003014e19dc12b825304960a7c1458e111be2305c183809e87e717a46cd435f800601941af82590e320cbc88b435f80063e8412c88e306be2ca48d9813286bf0964471869700ca00dc1af83c10aa90d7e0018c4101520964471835f00ca00cc1f98037241253bc7228f730d2e4d7c7d083c70c8a095c3238f931a721e144988e8d1b1610446af4645a35a4f7c322818d20420f7c9e7966908c9238e620800301522ca400189230782096433b839b052e0a7c12b824b0516384499985b2916b238c18988b49247000c0328037078e096462080a9066a15541258ff504ae39fa470cd491b0e347c67695131b090fce001803500ca037c06c904104b20fcc913892287e7000c01a806507e6248a2aac65327810fce17182588693266c90542598006155406f82590692000c2aa80df01b2238402f83f3192641040818d4d1fea0a7c12b824b091e16ca1f9c2df04b3000c2aa805f04b20fcc7bd92b520810fce12c80030aaa0fcc491c24b19a90fce001855501be036402f90410206028c03b88e107824eb429d8ec70972429c3389171242640a49fc8af884b3000c2aa80d901be017c03b88e107824eb41cd82f113ee028c12c83f3276a1bfcb1743f395f23d04b0e892284b3028c17880771fea094412c8da72c3a58bc00c9135202a19c47648a1507e61f1a4fbc00311c24eb42aa83c100be036417880df056e07949dd9291242645c403b89f68aab000c032911711c20f042aa81070006019401893ad03f20cbc84b86f90d9210ec4fbc25715f1155647083c11c76041c0328031006a00cc62093ad1ef60afc82186ff087627dc14985549d371bfcaec4e3b91c2000c71d8ff5053e095c747c24b1cff0a2c739c48f0f6938ee0328335222d238671d800311c2036406f805f1dca4102721c0251fcd38ee4708e3b21860a7c00188e100be38ec19480df01b2) (q (ReplayFast.packedGroup 6 0xc1c1829157031e2f5439d4a0fa00a17b2322cb0319b62c0446a8a0f0c8a2bea5eac4d32a061becb0f4b6b85da000a2cac5950b852c2618383052c6641c2556c6fb0dfe19ba52ac5992765258e17080028927124c72748e3aa6a442a101c5990856080a45cc5610a79225e1fe84151ced224e45c83111125219e13c8b090df60c1a19fcab9148e235c19f8af68a9f2ae443389ac8037153c698801a900301dc1d1c3a30c0d153e2a7801a81f31abc27b401b803649a407c44af8596258a22ec45d17a9108e8dc93b68747200423040f981f2170425740f9803603e452a8423155a29c41d18dd700ee238c44b8963012a4a0a471c0f90036108c52a8aad14e20e8c92c88e2955b0e8c07c933c94ab30f481543a3874634e4257801b084616f46f4933e874703e400d84231bae2ab47138cc316d609342de82551bd229c48ac8a551c0a0a048c086fb0dea14742a883a317f52dae21190eb16d640ac20a8a7092fb375450842cb92fa0b6416589829bff52a458740f981f217f42574c0f81ea303a6f0c3df0a312fde07a8b1494c71c4c9778608819f2fdc6a480cf170503e600d84231bae03e46ff951914c612bc12682551c224cbc1408a551bc138462be855d17864562531c33514c5383e762804294ab29545a04e05a5ca0c1c1488faa9bff40ac336855b265e550a6f4d5a52055378603b8e4d1141373e8ab830503c252ca531c12b29f129561b790e505a625f452a8a6297333b147cd4087810e54a21cfcb991bc20e7a44cd3d9072e003c06392f30871121e24388989b9b183412d457791fe182200dc577003634c68f684ae8b47489470286c31bfd0c0618085a29303199469849399aaa354c35f8d4e8aef006c2a7c981095d006e49c801a854301fcaf4401b85424cf400d82a11c4e281a150c4af0bfa03e6aef84af0bfa375c60b801b00ee0a84465401b895e0e6c07c8dd71b9a10fc22b85c11c4e01dc2f38d2f170232fc69e8bf50036153c12a824d0aee505442c83fd1b9d37367138077182e228207cc4af0bfa17d42fd857d1b9a375c07c932e9baf095c2574dcd849a12ba641c08f19052e666eb8dcd173137662c890629bab113c45044498892281a4efc6551b82277c4814dcf914228ac4e68a1913f64b2c7c2935a9b77078cb184c1f8112079260cc625270e0aa2485cf872302595a272cc1f1832384c20b8e0e87f30fe4485841109c9277e37d856a87f337646ff83f91bd1274e6dd8a1081f334bc5c08cbf054234d45fa8ce506ae4e34312801f00523dd469b80f91a2d25567e99557060d09fe7e9830704fe0c2c00c81df03c2010a257cdcf084633840ba8f65095e43ac8bd860722fa274c4aa8dd51fbe3f54389823d1a72277c80f8ead1c2245626ead20b1d5a34e46c98b8b0452281a6e7c4af21d645ec4e989551b9e3f7c38d8d391c2220c26e7d20b1d5a337e69c944f1b65277e26790812ace010475e9435024a3e4481f92d893a7255425783cd1c023f249058ebd0bb2517475c495592aa12bc875902b084645ec69c89d3267d255625790eb22f634e44aa82c503b645fc1f74955a89e20c2324c6490a79132e25e84cb182924760529042921737541ff8dce92071a946e040998132240a471ccc306d21172399d5e30a7a4ec4399487b921625544a982dd1585121e43d82d7090d21ee43d82d9110118ee1b782dd11e112be714817519c212bc2af863b19be39fc10d85f91faa36dc70a463b9c5205d40978ff50c7518f62ec8da88c7738a40ba812f024612bc2af943f02ee07d42118ce11eca2d9431d82a70522238c31e8edd24923e447cc8e992a863ad422b89df0a4213c442284ff1b2118f67148175054e238c14884af0abe18ec097943f02ee07d46708f65123a49247c88f991d32550c75a845713be148431e4edd8abe01dc75e938904360f2487e800f0bb23f5430095d10c1a29c40548dfb2a4d3a662bc8fd4923b38a40ba812f024612bc2af943f02ee07d46708f6500ee3af49c4821b079243f400785d91faa1804ae8860d015237ec31ec4f11d622472257ce990b020ddc69c8e992cb638a425781750cee048c436812f0a6e3e4c15382911996365c6918d5f1b120ab431e4ebb84864b9275ac6ff0df601dcad28e9f9c7602a274ccd39192638a40ba8423267e0a4442f4e7d86424984a7a909a9c5338a4b2d8e7d1cfe17e470a8db70d0e2fb41498e1124e13a3e2c083769cfb34e46498e290e2e505c73e956899872e141118cc29cff596c38b93852a8618247c592712c821a5270ac71729a21a549cd937f1c2a086a73ec66928d60a4c34a4e69824e1ba272dd4d51b2939261f78d389c77021412285a69c5334e449cd44f07dd23864708ab88c77052426785d90c761bdc26489388c77052431d8ebd1c2317648588e1093b3151c4ec8370927324e485481491c2b08fc5f6463ba15218ea708cf2b002a3ae23f9c5d90fe5381e3268e0388ea12f201dc03b27b124760ba812f123937ee28c95d109e136eea2d88a0954b1b0477d49398a7a4ec49c684cc91fb37ec25e48f191e223f449c831112590dbe552836e93b71c3c778476380221d8a391c9db1c2a1c8a2d1c5a30d690e469c983909b6f2acca8d4cdf8e2e337a257c71702ea050433394412a12187cb3284ae9b4f01dc2304d318df6198cafb4d0fa77e284267fc3b92abd) (ReplayFast.packedGroup 6 0x5940b58395282630521cacef1005a3c4ca34803711ea3a647aa80dd01c205b489f8395084e3c9c0b5933304aa14d43fb4f55a27e444239ed13f22121cf279bd281257e59ea778cf1305da3bc414f8f13005a05ac1cd816d029e00dc47a946904ae093412a828b27b6353479481851dce170a794cd6318fa36848988d269e4f4b0ca9d8ed295d32ba42b88aea9e27000c0164ef1a58200b274cc063000523d619b88f494cb192c76448f584ae00b4001816b1de100b6016932311ea4d5c01649afa38a570247ac02d073629921f8c97f132623d44d783f112f138c67d38b069a0707ec569817102463c72473c8e7223d26f613c8d03060d1d8e3b1821c872712dc4de848c818b4c6c06280c90725383e58c848c992b129c8874b378d4e475a441d149110500b6448802c961f2c3c2818b36911b223464a402d8b2a00b2633c24d1b7614e2546c0db219126f696a84c08d9310ec3649570914f10e4291489f9c1e006244ec1e108792246145829f04ae0a7419b8e3091074ebc76d484da8e64492274c50b05990536441889d114e228c44d884d113d00b6016832902990d7e4e18c6706be23dc0f789bd09d225ba1afc35f110522367c0847d10ef3f0c133475183f24f6a113ccc71b06089c5c444e9809e1d421afc88d10ee0d7c448414d853e00b40a68f591eaa1bd412b829d0396562c88490bb28c24abc26084fb1b21138e126832487fb3a645778451119d0d2e473920a829b053423482571e25053601682e9053e0f4401682df079a11941c48427070a0ff45469139005a053419781f90dea48a46fd81f92556459c28b9083295d0536546913f08ca0f341c29139005a505c33a8ebd0fce0e2421383fd053a3c9c26084bd0a3a433c271966b029a07941a584e89e4f44e489f852104ae2fecad08aff1e1b12144344dfbac42093a546c3d108ca3c34016871506a607647ad8a8d1bf60f324dac9b5142137ee01687150b7e4d241c38ec9053a579a546c715079a064623285bf26920e142138387151a3b246fd81910a313c3601682df21da56f43f34a3d947a280c6674e2b843e00e49fc4e1ba486170a70bc4931a9935768a4813295fb3e9c8b78ea0892b2bf46c584951ab9382e2998f4b2a5d12466c58d890922357a4edd33313b500b6126802c955b28dc36b8aac98b33abc9d547e9a27244fc3f492e7087900b612b802c89ff1b2c369864b1c5113ee27d84fe93a3274462c4dd5886e10d40638b62941f328c5074dab922e013c4e64d459aaa35445c18d191a8a185401587c891cf3e9c9c98f812606099a291c8e70a45283e7c085331e8927ae76486a50c5920e66aa8c6f1aa2350c68c8541107123068ab8a0e916b1454a0d47f792463532016c02d04aa0a74ac58e791e1a170c830868b813e3532016c29f0fee09540168f0d053a1a2c33b8df11b56066c85e9333051630344a989eb1baa013c45a88c09bab2d745c28b7f190a2e4a6d5c28b060e268c99989231aaa350c8f78d188d170a743fb868a917f013c5c5468ba6661a2c6c947f7853e1fdc0cd82551e1a0a7488485c30b2e42f41458c0d06c622fa3fbc29f1e1a0a7425e84c11bca37543fb4c9584ce07840f19562983707840ee81c2850b3e5414247f788d23c4a1fec3d1085e0f32016cf0d053a3dac12a9591005a3dac14f828b05c20c143fb83cd1d7a4ccc49183fc8fef124c84c8ae687fb583c50e402d891e0a747b582552b2240b481e814f1e1a16a414f828b1e9a12f418284f9221237542498469005a53146a88b831a86330461f87f6805b10dc7538e1b183636ac70b8c951c1638ac1fe802c9bab0f441e68dd508c913a627483d081ff09a47c082670dfe1bf47e180ff25f13c8e7e1826a9e3b42ec81e4f19811245ca718c6b71c610a167c0826703c60a147e14f139c9a2ffc6af94a11afd3c463fe82c69e1b0a7412a8ef18d6e0a7c1458e319a9a31e46918bff1b2e38c46af4eef9f4e29fc0fd846489d313a41e64a7f81ce55aa493d18122ae0fb2249c927092629fc1798315124d3b961bd91ba98ef482c10c8c77007210f276ec2191f163f221b0cebd06c23f1a76dceb50879373e1c4801892830c140ef8dce91cf250446e844311cd11c62a484709bab433c6ea4eb5818653da274d32d26921c020b4d0b90a3a13a4b35816903c93a662268ada9d133edcb274afb95f611a273fc6f9238126d64da896e9cef42b476d9164936b228451489cd136a28aa73ac6f90ad538d637b8e349cb343641784e4fa59e4612714cf9d1d91047e2e6811e95b32ab426846278da2189ca4a4a7d9e520f424c1c98314fa0c5452b49db93422aa45748ad9147e276c4664e1581222c5a708d13f1c0b442407c4dd788ca37561c4842f084e5522698d27d1efd2c168eb8582956b44e423293c31f312ac66988e2c951b2bec50bc6a50dc5283e76382c688e301cc238450ba71a3e62284ca0f0a16142450b4a0f92ea141c4b542cd859a3a22249ca8d15610b36166849d09250b361668e568aab283c98544ff8aaa13fa547cb05156a0c4c5474d319c6612747064cc38dee2ab2628cebd09a61bdc2044c3da3024b6418383050c4e48725eac5710bd92c0e72c8c5107fa39d2580c5711e6d13ee27f84fb0a1226fa27ec9c509fa26fa42ac85515fd2bee1e883cd070e1192276c10909d9034604a80d0831f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9340178257072a0d340ec946928120404154805f150a042c62995ea820300bc89f9139072a0d340ee93f9069e1bdc0ec946900be170c2cb9109049a095ca048a8507a20044094810128c23cdc16681910c8900be1ca802f066114962848854872b093412b809d11260e54a0485c32212165c375805f18a61492375d2df260e05d40b9806103ba255463f89710a3a42ac6a74641a272158c13d8856872b224c12b809d072a017c62988f713161b5c3688b050a4b4c1c4ac43958d6e027444982a904ae053c0ba8395260e42cc3208ff52332123c63a8d8717fa14946a44641a6662c947a686eb0c8212f21cac1750b06498c880831f0ab6157486283951afd14960d180051f9a1492449c291049a224c2e18ee7281202744da40ff81fe29fc7db94490795054e1118152912709341488bef04ae02745f4805f110a4c1c1f78d2d17ea073c4498a95012a263a442cbef0b063edc931855b0582528c4188d3b1a5a2fd40e78b8103522594442804f11dd2fa6126829117de16fc04e812f2bf63fd45f48d311a7202749838ff504ae12bc538845d1a024cfc36b86d12c7627c4a6788929a63160c931831f0ab63ef47cc8c05183b117469c4c05a9460b325f4c0ff2a663edc587cfc91fe1215e7bf8da883233fd442b8bfb079a148436b81908dd73ef43758ec8950b0f346eb83d0936b35344b8d30706dd25b65388d2c92cf442496f495f8e1617aa0b7c14b02de3be249ac3c11ff205d2322c64512a523e6434887a91932a14854955d2a2900be04e829d005a00bc1458ff51cfe1c541a981dd03b6076450b85331c6a2fa42df84bb1f5e12341f68dee805f00b48d8809d0e2a1b4458282df05d200b4126828b06a60774464963b005e10fc60e402f9fea123c36886b72c7635fc1cd83b3005e1192464cd3104d522ee94a8b0e912b148c68648879192221c45d8311112922364af88f9062e24d2225c44b1575177e1c385df08691a3e0c480908b37442c70443f18a42145c4719166856f06c460d888c813b0adc2ca8337005a027415b85950d1e0fc450b857f06ed0fc604e82b70d1200b42df86d105160ddc8d89026856f095404e91ff19ba44fc01682e30ac6170c2cd9109053a16a412b91c716d60b8c176828b07e20ada3b9d4610406148a1f8c43f136a52244c58b3507e10536147814d12e2259c3b9896c936b46c44ed488d86ee1f26a308eda8ac7170c89f91391c56490a23dcc791b2e12846c8409d84aa02720d8ce1b08d10276016809d03620ddc1e1919918ca0e6c7fa828b08f623d46bf447b891e1adc6bf8523005f107401743ed802a043423d83ec805f332c6b5802f0f9106c604e81b1029e0a74016824d05163fd4247902d0ac6223415b8523063e4fdc6f9488d9a3e33b463a8d871a922e2417a8f888ac73b341268f6b04ae3fd444685a9254656444da409d805a3edc7b6848f0362053c14e82e104ae093414583771a8a466401a8f9f21f2531c2988563227e3014a518523271e35c45fe8c75013a36026a2c39b1d7a40b41e78ff1004e3bbc232821b083a44fc35b87c99b2635ac6cb8d230c2a1f2263bcebd1d4231da4fbc28113ee085c29e44019dc2482c6ea42039d6a46f421c41b1853a00b40d882f10b12500c2c18fb724c64fdca0495a5077e528c5428ff50976382c23d8f271b1d06c601683770802080c17881b100060f3c9058c1d80060ada0d8c5c30b364b9c13482b90361100601682f10406000c2004ad5894a276a200c2ab03620ae473b4285983a38742008e2c840700b41bb800304060a1415bd2a3056d0a167b6820300060bc41428ad4856f343c6bf4203853a3db400182f1050a00b41cd833705560ecc12b824d05160c8c73b82b7116a16fcad286b7091e1194100841d1a8a3dd476491bd042e528c1018b350a9d3dd629986a30c5a11e43b142859eea16fc12682851f4e0d841e74f75849a55aa73bc3b308ca107473b41b18362170a04ec40101390ff622683fc9db70ecc76d84649ee3543c21c4f6d9fea00b27b3c28f1c593c4ea87843a9cef2e2c6c98ccb1cee35aa6f7cdef1c370eccaaf4def8872363e2918d7e93d738d44f54b679a56363c67c86191af5276e6788d4d1aea348c30c8d889127224c46349ab9a9a35d45ff8d911b1206a44d548f5a27244244a78522805b00b40c78b6b0b0623d4a0486cb0da6475a47ac18f005a2dac2c1855b063e498c0019377078a3a641cd816b1846095c14b828b130e50241cad3330a4637cc4a780c329462d9c7238afe831f00b40019469053e09540168003031e01740b6816b1e260e5447a8257049a0a2c2e18ee727b64bf470b418f84aa00b400182e116d605b4789839511ea44fc7cf818f13b6355c12b824d225e442443b8c3f1479276e7898468831f00b400182e111ea44fc7cf8e1b005a3c4c26e80a900060b8447a913f1f3e2dac0b2816b072a16a497e8a3d13b62d9c95d824d0516063c24941bb9bde14f20d9c1bb03663cfa7b1c0a71eaf0cd49ed4f55a8d2000a789c02d16d63c4a793ceb508753c4e47a802d07360a7c12b824d04aa170c14e80030b2e51a4145814f02da01844aa93db1e5206146a64395872a23d49734ef1a77603e260ac1d924c11cf611e88768a6b00dc1dd842c872b23d40168ef1072a3a6401b873c872b0a7c778802d1d3223d47aa80e11e26) (ReplayFast.packedGroup 6 0x3e410d838e842f02fc2de8257049a4cbc2be821719860e2c7d783cf219606a422b9184842f02fc997857d11fe0a2c14e8257049a009c10b944b26ca0f3c828830719460bc4163815904df39344438d4c842f02fc2de932f0afa23fc145829d0592095c12680270b5210fc2ff8457064e0ecc1af95a5295a571c2a8826f041227dc10b86b514aa4eecad78f1915aa027c142833e86bf0a2c14e82f120d241ac30c81e703b2076c0ee8fd506be05361e98a11029a36421e9c27f131622fc47b435f86ce13e4252810d06be3fc400c8091071f0f4c95188a1142210643ee89ed145a25bc3b0942886bf003c1f589da864f130425e83cd0ac20e3c584862684ff239447488ab111e22dc43f88eb11ba196c09b817f0d3e1c1440442238a420d9450e408d89e6553c277808d211a0faa100c8550ba224ac45441c78e0215ac357415b8a3a13845a3414dac3628b2080c51d25ea5a0207fc1210dd102fe013802e81332d9c6aa40278202071c01385bf0e22056c4f84027820211ec2ca809d01fe170c2cb857f2272566c88492e70b52095c05f83c3076a23d40a681750552009c5f6827f1a6a35245c48c53198e088c04c402782ea123c13c89b504f63c8c10e8c751ae235245c48ced18a62ff401381a3000a0d6c00e88f10e8a22c485284a501ee35f20a6c3b5086a0f0c2bf84ad09660a44097813102521084aa2835f142a080479188bb029a1d8c04f8b40817f11ec12b8595013a170c2cb857f2272566c8848101017e000c030812f29be3d34a3a8cb8817f11ec12b8595013a03fc2bf91392b36442497381010b520f2405f84bd02ea0aa4238920b064e30fc4da8784817f15fc148812f026204a450a84391e46080c2918327187e02fc3ed45958b2a507207fc47b02020efc01680fe8fb70a3c95d890681ff0efc2bf91392b3644242e180ff08ca27a40f081dd03c6031c0618a6920c23914af088fc88f7056c34b41018202071e2de95d2820304040add4170139040608085bf199104063ed810104ae072423d41018fb6507433b85a90d2e57942bf824d04ae0a4450a80c11fea0e6c68081011262071c4918ecf1a8635546a7815b1a3103063349271018212e23edc7db0b7a16049bf93448fb744fc89c851722d6148453f959b1c22095c60d93f90fb60aa253fd16b0a2e44fc89c91090d2e43d470888a714fe4dd46c74a7fa27203fc0f18ab494c323c4027888694ab144445848758b7e558219cc33910e927c69bf86990afe45da0e3c1f51d6e071c030817693d30ee45304439abca1a5c78193fb28d6078c0a38fa919fe10e493a49dd9bee30442098dd28d1f306c34749b59b7639124c7c5bf0dae563a485c60d1215198603b8660841f0b8c1074913818e4242313c5970c4d23be3588eba91c71a9cb3548a78d5e34523b3c3590ecd22563578b208b3f167cb054893810a53ea438c9f11a59215e438933e8843108471244fd89fa26da0c4c1c321a253e40c48190906b171c2e4876a8507253c21b82831d691f6e24493fd11c511ee23d898b136d1f263ed88de8f4f0ee402147738df23c8a375cd6118f63214692464587123c9a320c34f28fe0d3230cc76f05160d3c1a686f503b24b920aec2dd02b906a60ef81e31c2904066968bf51a7606a40804471821618ac1f8439597ea34dc6a08d2f232a34ca1afccfd1bc6370c6f586191b490d266408d2b01ea32043938d66838f420c0e343279a5e2fd46728b811a8211c469a42b79b760b0a0d8ca2b13ba0b5448740ffa1ea33fa02fca55183e4bca017c257005e017c04e81f9053a00b489781c32912063452a824d051646c41978f5b0dea1be489c82b70406225202fc02f00be07d4934812b00c2095c9ed405f805e06c409881271fea0d2412b824d0522017c1938fc301fe09ac0de8e7e864f0d7c18f8533069200bc126832700be06c41488257066604c47fa8127072a166c418821b039e324471389e88b3714cc3369270872b0c7c02f85bf1d662a121afc05f03620a441268257005e0d2419986b702623fd4093819b1d920fc41af8395106249046998bf51a8234bc7d291951a6d0fc67e18f7f04d50e5602f835f1062073c0808d2d1a8234bc18c91550a921e9c69b883523490d7e33882c11f6e2bec7444349805e516489c913f036200bc0988ff5024e095c12682912812017c88483491f864fe21a4c3491e0620c410d8c911c4e28421a4cf9313b5089e85882110dfe410a0d8c02f03360aa412b94891f0606c435b88b50f761b5c3688ff525b22c144d1886910f631b46a08d3d29c234da0d8c02f00be3e0c12b8c1b2912093415494090b86442497386410b2e1a3c0d8835f07e245ac13d8a848363017c8d881b1260e314c1a490b3044e244a1afc05f06be30fc7448a111fd6389a1afc465087a1ff46e7435580c24f6a0c8c0610031040669d8ce517ea3504697914f00e6104c01190a2805f00bc2e185972212095c89c839528d20404164802d053a0b7c2b18191087e148c3b988f5070a0dec4c5835e832344fc2e1859725ce4424a048d7f0436017c3e492a3166a2842080c02f25ce44241ca834d03ba040421f88a682030934017910904ae0e541a681d903ba024489f913927f2170c2cb830b28d2017c9739409020210340d8851d03220aa41e7859b24160d520c8cff522120a442568d0c8203)) (q (ReplayFast.packedGroup 6 0x2b7425e84c1010a3d0405483850866327c0df810486c3115c3068f4128e100fe1c5857d1206160414e84bd09820a2c1b1800309aa338c1e48361049657dc23e8595014a06fc0db803f003116562be856386c6338cafb9543020113be5b68b831726544c5bf436180060f24aa18297053a096c277923718364edc1b044ef92060a7425e84c10446433c47f8203101e0d8226ac38b0afa240c2c0829d097a130414b828b0bce123c1b1839b0bf218041dc84d5049613fc0cd92370a220bc485495e7091a03cc27787ed133e0fec2a38e43194d13fe111851d11c657da26ac0030bce123c61a88d7142235d46af8d95171601348a3438b86c60e2c30344cb9f7a11cc481851c87170a74260829705160d8cac1917d09960e2c26a824b0a02379427f4501a0f207d41aa44ff86121a2a26ac2970516123c26a44ef8fda1c9c6588c99194d13a665883fb194d13561b187b487170d8c14e84c1052e560c26590eb1736115c145800305e20f341c5824b06c209bc86c88c102b21a2a1b0c2f1053a0d8426a853d0a720914b0e438b80060f341b1829d09820a5cac184cb21d62e6c178917d08ae12f41459471060e0e2c1b088ff0a7a57dc71d8add07d10d8629b8e0706c20e640a385388717000c1e6826f0716382c288868a899748dc9f0822311fd12eeac3825a88f72f9c2088be288e32efc5db8403169510e6380873b02863c42210d32d117109a67ea95c504d110660b5800287d71bac6ce43d3825e04ac290415b899613040ad84bc871f0044322436384aa009a142c01900c247220a6c5d916c5023623283c6804f02342df8027029a0d8c013808d050a05341c786d30d9616fcafd8de90c4238a21c7c08d050a3b5c0a680270db2095c15381c9131612bc69d8c6d0caa3fd44db849f1a5d0d8e321937f0afe5202142c08d004e0a9c36c82571316170414f93a30392000c12685bf0ca213fc1498b3117de22144188e27039e25920f3cd3319ca073c3c1418983b205ca060c923030a4ada046c1e7004e3fd415381e7011a009c89d9417227244fcacd910925ce053414982570182158c10d81892912262c5fd899312d625fc9f4897883130a140c4852086bf2d046964285a21234e41b1878483cf079c013814d011a093412b82930ca644242e194091dce0a14255910913b50a1653e83c700063d54a24818910be027c61f896c83cf009c04685c30b2e193489f959b22121194142825705260a9c0f388b12b3e0cfe0178d9083cf129c0f34285818e0e243f441e79de214740ac868f03cd09fe37b8e74811b009c142808d0b0217ec2fa9624811b009c1538027050a05342de95590faa195c7fa827f00064924030821f221e1874a0a874f0a4209340468281005e3d9c4388d8b12450a16013835f004e19340a6833f0fb20e3c0ba83c118ca0184a2585510b7a093414982852bf608621c7c14d0b7a5564a0a8e48867f009c19f835f8afa56aa19fc027029a09fc00185bd2ab2505414995fb064f215c69c427f803609bc997861b0c3a53c477e83d084df15f42b483cc83cf420cad6414d853e009a05fcc95021902463ea910f01f100be45d89ad138a14044df4027804e02442e0802e8123053400180bf049a079c1428091050209fc2be932e81230534001825703ce062405f824d050a3f3c2de8027012215f488085fb077a17d453a931d04de04bc29083271562117442a8d3a864f13a4491426f85524944137418983ea04ac0c4427f80060184140886712aa4cbc47f90f90df64d941dd856a812302fc0a68003049a079c1428fcf0b7a009c048829102c604bcafe8ff50a4243e44b89301156221c45104091817e0534001824d03ce0a1412b80611f9e16f401382a904fe569480593ed027e502c795827b03b2077490590fd01220c9c4b89301217e3522193c0031f9e17fc1e0961904dd0a161a18fd484ff000c7e790f912e24c044388a2a84df21a425e87f683cf09340a6800300c20a2c10b81e684471ddc2904217860a455ca9d41e7829a000c12b816b02da02fc001806127b6079a0a6c0bf0b7a09340a6821704fe009c137822284ff0a440978ce12bf63fd47ea801b1f162c3a137d41507dd088e0a68d38842f02fc013814d282a05d4724414d817e093414e814d04ae3dacac8828b060a079e7e7868a829b0a2c05f85bd04ae0934013814d1986079c83482f121522324a26863c83cf16f466181d903b607747d7885d265e1fe4a298628829b02fc0a68ff5053a095c01381e7042e15f42fe85fb0bea4cbc726938d10d2237a10bc5bd05e256947fa828b053a0b2412b8e01058e319c0ac9465040236420f3c14d017e3fd414e825720d61c6c290822303ce15f42fe85f5265e3934723938d10d223520f3ce0125450536145829d017e009c10b8285029a380c922922f24b64fdc82882f0829b0a141268217050214cc145829d017e16f412b8027029a17ec2fa81e72b4a571caf3938d0d560ed425d810102b2306c29c8fd521fa3e344ed41e797da0bc442c906920d6579c0f381dd076a43f4726827e829b0a04a259365079e0f443168a0f094a22c40a694ad04dd0536178906920a2079c2eb814c850b093410b82810a660a2c14e80bf0b7a009c2d4843f0bfe17dc2fe8457271a579c25d8367050a571c3ff89da850b13e4178906920d607640ee851d1faa) (ReplayFast.packedGroup 6 0x3d5a05acd03014e018a045c6f90dfa1b82031c08b03f6018c2e780a1827651da031c0dd00c601dc05a406380c6037402e81fb014233ec04580150b9d02860fd81e302e6048c85d406381ba018c050837501ba05ac031805d011602840fd814f00ee038406c82ed2082040c3e9829f0731038604587d301ba07ec0458f5d00ee018c17090f905da00b430c40dd8116037409183d681bb022c0fd91d8816b018c9bb408b8b2a03740fd80b5259a01dc031808b19f627248629277184616149bf926701c20a941498ef322ae3d7c9b5845e81c302840fd859500c601dc045913701ba431461187cb255602d44e4937f24ce4b3467d9547221a53447e980e102c60a8c8da851b06d30b343fb40e180ee1654045935300c602d44e48de901ba07ec9668cfb002a44dc86294d11fa60a1c9bf80a118461f2c9559267221a038443482a904aa14840b0ccb515fd022e0508ff50b2a0da405a81fb028205cc06e8ed301fa4b340b085351d724ff405090c301c2018c03b82a3054e33ec8da869701161a7c12d8d010a3e16fc556436982c216540319183084e03740fd80b5259a444467d80e12586028429992ab06ea159480f94990a6a01dc3828f5506d20a9c0b981df09e214644d543698d2e4c1c220869f152a0dbc6028c3482c3165406e836902824204a5d866b02c10da62ca80dd03f602d49668cfb002a02847fa806321860da40b18f01054e0a448da808b262e1c9c92483f10aad1c9e34b80770d3e472c9bd4369816a165407080dd01423fd438290c303f64b3467d801500c601dc0b9900b0e4e43e4396914306d2482432394ef0a7a091496f859904b50da603b8368888321c442b844086d31a7c3979159095e29c41b493951c1a068c64e472d8d2e0aa40ca869e8e4f08f46834705a18607ec03180a100ee0a8c152900b0d2e4ccc34f47039c6638645d68dad1b8a38340a98cd68b2b02d496681fb02ee04ec8208f1c816b02d40508ff487333ca49998594872f15841cb41e5a47643641cc40b580ee1c0c9bb870501ba07ec03b802d01c205940f294710116436c08282ed02d61c0c050814f052e0a7c434859501691c160fd8a5a8bcb1b9c2f2470383f6018cb388063156d11c691184708dd70acc10896730c591ba669a8d83044a331a35acb03187230aa073c0e71cf2572a34fc5890b2a117469e468f8db2263a2f2c18513ca248a22dc58906ca165467a8da11a4e358c6cf845b18f9167e6378d4b0932350a2caca1f26722ba20b0c0a103f646d40b042cf9552299c1678aea838f010400c412d8bca1e32076c4f70dfa071a050c1fb01da04b4050805d1ec50e2e0628afc814307ec076812d2b8602848e4413d8716364a076c0ed0b3e01740fd813d014616522dccec502e504f609e80ed0b3e036402e81fb20820a7cb1044ef89de2e422bace9d0aea397c2a28e5c8aeb14fc2ba459f81da028c0fd812f239115d62a08e6085033b9c14044778a8a16e47848efe80af007c87180568213104473840ed83f6042407681e3017202ec2ba40ed821207ec23b810901da04f40fd8077025e05cc09d81411d8a167c32a868f049a259a347c077207a018c08480ed21ce04f409781fb02e604ec0a08ec50b3e194c2c486550526455c12d808f130a033434792c91c72107469f8bf513463bd4699468f892634b22cfc73b05523f4c356828688ef04fc87d40b598fa358c6018d9f1b1a02d46a840ed8212570c076805d03f6078c05c857481db570c031807703f603b402e8477021204f4b2f8f011da633ec09d83370b3e092496f4645940e11f4578447783be04240fd90fa8213570c0b28109052e0a7c031816b027a07ec03b828b26ee12f403b81e52cbe471485d8477135e355c75189868213570c0b5813d053e12f408490db011601dc09e806326ee063ca384643986a280c0b446198e1a28f2273c4e72cad17462a48f048b3f117c1f08cd08b2f01dc5e545959d8a15d609281728ac73a6c927455790be1cb4afe413d825e04f2280cb0d15362bda219c96f139a27ec2198a2889ff15bc9b34281850214f2220c441140d132e4fe8988871711f41c58b3888fb15d42b88aee888328ac4b789fb145215bc2204325a0822b4a130cabf14be098451c430d8a8a1cda0b8d261064a23bc89f853c827b07ec1868171027a04ec8209347061b018c1bb41bb86120c340dd44338b9a40221c5c57315e10d864cf8d6486bb28a450885b114590a160f1810d1d69093e6a78d9d1b363494a898cf282d3367c3cb8d5082b74514543410186c6181a04dd5e702b500fe1c5857d053a12f4127803f15ba3eb4047835d08fa423400c403f853a0a5c01f824f049614041b1838b02d2338caa182e10afa240c2c0856d09820a2c1cd886b28c2040447f82030a7a1824508823f14de1c0c4c390bf01361f1a127c363071600fc0b4954305c2053c14e84bd09820a5c14585e7091e0e6ca38824f15ba021488984331e822c64a1980a91622162c1e4841d21f2066c0798556849f0d8ca38838b007e05a4671857d12060a7425e84c1051657dc23e856303ea0294142416985c215f44818581053a12f42608297078a17e430095e70a7a093c0b4824b0b3e1404265424f95ba0d820b4d02d0982169c27f816927aa04ec12744d594c20a3a01fc29d007e2b7414b836300060d841e48e830867))) (q (q (ReplayFast.packedGroup 6 0xaa444886431cb2160a321c2a90d1255f431286a308d214d45e18ae68c4f1b5436686511609165616482a9057e200a1cac0cb06760a742ca8395153216221cac2a70676032c142829d052204ac2b385950a260ccc35b862528063edc18f8b31246220c412d916f072918969b7957c8b2b04ac14e80cb000616542e9d2b306c516562c285890cca499a2b3c33306763a146108eb71cfe16a42df824d04d657f400191e3004e11a41fe8d811c8e251c6ad849d1b0d0a162b382851fe9159e19d825729963fd2142c515067622d425a91010dce0ddc142836288c31b54366938716d10a161df909f1ff2070a065c33b0e26170414290310dca14547fa82850afa032c92a853c81971c4c2e082850ba6032c1e2860881970cec14290311f621c4c2e086e50a2a160414f85370ace11842be8f3b003649a4065823f10a257da065d23701963e340a48485186a3fac2ca45678e26170414284571dd5118619d828520620a9c7d8428580ee0a1423085c10676298a29ace631e190a1629a85c100ee0cec2b3851506ea18940f081dd03c603240638a6900d2006c2fb829f0516161cb0382852bc64baa312c33b0a6a175c2b385f70b821c4c79d85872722157421e91bf1e66096a2fbc5c10bcb15ecacc4595a80a2bfa2b3c5d70b821c4c79d833b0dca506c35288930aba55cc21e4535854e170419d86e72c0e3fe465b829d025614d229cc1e1030e52ca065c077037e06dc05296550036425c06595a28a6b01dc5b2806d0035142665b917c81f703ecae444eb80ea0b1a273c48f1f260b32266c0250a923bea264d3c106e9120e1c2926f1d6912063f3928c807f01dc01f445f9b4e117a22dc5b11b29110e2d88bd48873026c30244098c2a03d48c843eb85ae0d1a09bc13726750e2e2e584432a090da602e800301d503be02e800301dd0d4e02e807712a20b5c94c432f90e61e1216fd36f2af508e62c88238858f008c398906485731e5482d42b380ba000a10cc5890b0a156c38887010d961a52100c6f92c91072e38991cf0c0906ae03b88a08353445461a416982821cca0a2cbc3130d026e1b1809b0bfa165204dc257053e026a076c01100d1026e04d91991122026c8cc802d0bee17fc1b18963087e0b24076832f02d207d40b58145262903b614b809b035205ac0b682e9233200b42de85f70bfe0d8c2308963087e0b24126828b028a01a496084c1002204f407695d106d106a604d816986c601b2065c031019505162de804515c6093403492c11ffe21640088a75028a29ec43492fd140a28fc4668a671552082c37687b6828b579c12c413d924e2274182409b853e095c04d409d83c20a1204dc29701360ba404e829d0b820d8c7b59591049a0a2c1bb83051a9a4d5c24940d9897a037406c870081370a5c04d40ed9986102426681a9028a13aa06ec4c10c4e12f204dc0df0bfe16f4aed85f70b820d8c14e80e7049a0a2c076834b08c23e9c04d82ab295a571c4fb84812912189c25e80dc81370bc463b8219043648dc2159465001e004429985670136262c58c8f931d5a21a44d040ed8516576c23080ed02965694163843903b6078c9518535143903b6178923720d2077404d8521254628742848d908137130404d89c681cf0d8c1bb40df86c611a205dc1eb012a06aa009c013014e0cd4ac540b993da28644e687e1144d004e14b80130736037c07680b905be0aac22c8077051639e40b484bb142226c44c5862515260e2a05cc05d18760bc437a871503fe072c073828b28e202e405d8c8300324abca30802f13160faa076c0df00260a5c1d980ed05be0a2c6ca813d0dce46c461b8d4c827b39e409e8625278e0cfa09ec0771a9a06146c940ed80ba30ec17886f50e2a07fc073828b28e239e47fa8c83081a03b419f40df80260a5c06d80e30146037c7ac813d0516092c15985211a020802159c4c11bca1322100c855049d07960f28cf71af2467c69441e587f635ec68e951319d504f614b828b0279037e145805d05e20ae4a8a829704960174178801301465874ae480df057211641648077079a482c0f28539137a19ac80a90d900221bdc37d84e727d62c442f282011a9d037e02e82f10766037c09ec24b1ce63fd206fc27b0566377a009c0df052e0ddc009828b00ee51c44ea864281bf0a5c1bb80e3014604f47ac83530dea1be4145824b00ee117c07180db08b6109c6cb84831dbe37942608d9101be2152241c4bd10d245a442a8d9088b701dc54694650982116c6a6413d81460ddc009805d05e25874145824b00ee117c09e8ead2416109c335413d827a281a240cead09260e2e84c88391a860094637401380ba004c17882b9051638c473c8b070fce178c2bc8da92a6e1204241838a857302f4071824b23ee403c15c86fd0dd63dfa02cc05910264582239c473005d19ae74d82c68c4b3e5c9e3851c8c47356c6b88d8718ea361461986198b1e11da2e7c3ff1c7d070e0fb81c28b2b0ddc01641c3a03a070a29acddb10d11326ae684bc894b1304ab68b171bf5110603b802c87af1b0caa98da28733366c3608d9c860336445ff84171b2907ee31283010e0103b628e84a5112a103413f86fb01d9038622c90f081bb4ccc9ab8ae681b313242b286230ce902d6b09851880c716244e49141123e4dfca51405d80c602d4aee8063025602d402e806303f6) (ReplayFast.packedGroup 6 0x3fbc4738847275e445c6708fd5044210f422f4515897e092c09581230a2a157c7c78fd5222e409228ac4bf025e0a747fa8847003512fe25f829d000604c47348ff5003512fe14e824b04ae0a9c25f93af0e2e260434a44bf854e094c14e82910496095c0549281091e50541f784be89a712d41ba44b78b46372c6e386bf1b911086298836300ee170a209c02323410dce0d3849f01df009408e8f6106e502f605e80ee87270bb41c9418783ea07140e48f6b0102061c0c8439383ea05cc76283351f65094684392dc83ff1c540ff412d84ae3a6403b812d005a0efc075412d83f23d6405c8e99025a0cdc71a82510dea03ac5698e79077211641df9483096e134c1c992730c5646141848ad108410e4e74c80eb077e116473c81f91eb2462c27a890b17ea34b469d8d2f0826153a128c0b9066e39fc2df8a170dc614cc3538e9901d62b4c1df8733072504b62df8f591d3209444f8812c84a316fc7ac8e990e2204b6569805d00ee3edc53540d98a9218fa05cc6d10dae02e47ce824d16be535c10d40b981b21b5c3688e990b7e04b44f88251079e10fc36886d7025a1b742df89f104a201747ac850f09f23a6422c8257049a2b4c73c91f71f763e1c4188e2701722842128c077160904b606c86d70a1e1b4474c8077005a144c1df85bf00ee03ac9098251160a475c8fb86890259144e2df8f590dae0174aed8b5f05e103662898e990a2a20dc29a86dd04ae005c28a88370dae3a645af824d01d639e47c383b301b114d636e86d703fe123c02e80cd1ff22d7c4188e27173a37e46698f491ba5145603b855d06a3322443a858283ff07fc1a845139d3211041d9929c89c3482453644cd80e6008407a81a3214a44b2242d53d1f0d120613e859a86a70d4c78d443580ba122c2428fa501da43ba210c54f1a590e261b1865105be5622118c05503e21c3c2b9823107d5088e38886510b82473c6e08cb70c0905a67b9920912ed037623f84e10841031603b8362807701dc1b1803a80bf42fc47082d913a500ee2fe85fb0bea0ddc2e085bd07121bec0b4805f0aba32b499790710d5e03149c693871132482c01d8ef929a21ccc88d92f303b6095414e8fb301ba088c7238c5a80bf017c19485fd0bea01dc83481dd087610d202fc2570b7a0e240b482550b8217f403b805f086b08b46bf405f8bfa17d421d843503ba078c044805f286e1acc6108e16880b30fc465899b019d05a62de83770bfa17ec2fa80771f6a1dd4036816918bd0e262fd8efd23ae4dfc2c34333887608b201dc55d0076495c39940c5890203149c684ce8633128c7f4430381f21472163c58916ca006a142c2b3077a4b02035c03500d301a402e806a84e70ddc00d4219847a14ec2bc41c3868609b20dec4df22dd06d6a5b800281d3441417a87810f4a0c62065c333031e070c013833b0606032c07485150a2606d41548d391fd620c443d8f032622357c7468415080e0fec10c84991952329c0de8684843339ec6238e6d037b02940db81bf286255da0dac0e90a26145496c81b50526032c0e186b7033613320dac0e90a26145496c80cb004e063c1818333038621ec149886881d3063c19d80272b060cec06594bd04e6063c83b8e85004e0c0c19981c3033603a4234839b05260b0c4188d171a5e31b469d80f515c2127c72140e98196063c742833b297a532483b802706060ccc0e18293058620c46978d3d18da34ec202849f19b5032e0c780cb054e3a12065c18f0382009c0e183330606049c0de80cb2702000c07483d1075e0ff4386893b1bd9032e013818f0676560c06582b30369032e01381c3031e07040de82190736049c0cd92b308ca0f342138389003230d403780ca843311a41598596831f000c12b85c10386009c0c7821928360a9c14881310acd08660fc85c1043211a41fe81c3004e063c199868f1bda0ebc6d9421983f207dc053859683f30d8c74c85d283870cec0e1837706c6029c0fc8ff9213e4f748cc8e7883f3070c1bb8363014e07e20e1d0cd038507e645a8ff483870cec8fc8ff48243022caea40cb97fe36546af8547058d010e0908f42804f032c19d82850086029c0e18891004e49dc10c41c383f20a9c0e141f98386194419d80cb050a010c05381c3014a500c2c492630b063edc230855d297a14d41e2846527a614e484781c5003207740fc843d1e663b0c085829f0b2a34e229ac0a70676188c2ef85230a69188e3648c448a6b0e6c35b8d5b1866361463a8d71004a479a1cac6f72999070e021833b0dce070479791f9014e0a1406586b70386272423483fd1e66188a0e1c62528060c7c2c18f330ab6157429a80639cb62bfa021c043067614544584043850a032c19d839503921eec60d80430566018c313808b03861c44335957d0c4a1bec354806d01da4ddc9f695968387308ca018583063e43142ad85351be60f9c4358afe80870cec1ca815927a60e54065833b008615742c285832b320ee40e1802680870cec1ca81590f760a1406586b70336190c14992d905160ccc02194031f6e3eec41884cd9bfa374c6fa84cd1919010e19d815918360724065866b0086420c8fa8a9900c7009c031466b8e22157c7f295990d4a4fac0138663146d190e14280cb0676190c7db855f0ca2566444882a88c870cec0e4815918361eec14280cb00861d4484191f50c4e)) (q (ReplayFast.packedGroup 6 0x38ba006c28b001a095c0238db8801b169407a82f504ee1e4c3c7877f001a095c62580479d9a16ea006c7390e9a081400e81a300e63df404b81150a5a011c0064513826a400a24ec36313ce22ca1d3c59926fe0ddc7fa936d1736442202cc3a700560162210c5410d8612742d1430380ee144c8d8910908420c0a304c965126e26322f1c257233216ee1b480e68b4b0a7463c43ed8a8a18fc7e88842860b16947fa8377052e0a2c14e808f0c1a45bc4ea8c83060a178c1c790b52776071c2dd83ec8beb1df4078861522990ad62a282b50c7d177601b83b700d1174e3b5854b0b09168e31f8fd110790f2e90590250795165e28e85192356193c05c957a8b2b1c2c430456985c639122b3c33704b50e362b386ff0bba42041c6886f289a14e410f873c8acf07740ed826d04d63ebc11f8c51249214f2294d57500d1087e2999249043d04ce30390b681f703ec09943d59cde0ffc1ea8e9087eb03d430a919287ab39bc1fd83d51ca50f6607a86151d950f5673783f51d020f548cc8bd887ab3fe47378caf06ee0ecc73284b123620ddc1cd8ff5091e3a2c015801d06b603dc74b85670e421fac9f283d907aa1c7c29483828acf03dc00e8745105a046c78381551c5e0a5c6fc40fd8daa148207dc0fd01f6452229dc32112a9135603b84d48a7314dc31445358076556205cc6d901710fae0f883ea8a2b115c3b840438276010a1eec2b307b9138e159806c89ab09346e844bf8d5658b225bcee7124d065e0cb86b325c912be30584978076182221cc4390c15122e2eb845e87af175c03b836304590d7e8ff95e5285a00b2188c83115a104b62e08adb06c60c44016835f1fea1954096435f86222b6c1af836300ba063c7ac8e990b7e095c73c833726da0bc491683998a9e35321afc5c11eda0c421a2cfeb2b721e12188cadb0b7e0c4465e83631eb20cdc02e818f1fd60d1469684e30a9d0d161b18e99065f095c73c431195b60d8c02e818f1eb217042df83370cc20c442af88751f6d0c4602e832f0a9e34b41888fea865f198402e86a9065e0c4458286d70da634ec09684fb23024064a7e943d0c190c462bf954c860b1f9c2b490b4820b444c26f85372862122c8e88104855b3cc49e442818806289213ac59909be476c9108015293e1b5c2ff9108807b100c6534039a22e00e401e956c8443078c16195c4838324e41eb83988363051c15f40ff9a9e349417a8cf2813303fc129824b053a0a4404c8281038208840d88003054e095c6968b811a8234fc36082ad09a903fe129824b053a0a4404c8281038208840d88003054e03fc12b830504ea0ab4478828f14c20b5c5bf8b6d05ea2a22156c25304ae092c07f82a704420a741488099036209d414081c1000637741ca92e109f23fe4a7982c1058612e48e9944903be076c0f1928114d210f42a7850f0d2e3ab498383cd216e2b9213ac28103820aac68c8d531aaa18542a282ad091e0c4431f8ddd105a31cc07882751a950ab6001809328a204cc9d592b5041e3edc15643119aaa354c2a28d190c2a339c247863f105a20bc078881704ea4ca46a58c73095a0d12182c25304960a7414880990502070411081b1054e095c35b83050cd212e4940848f1a9a000c18843058d6e094c125829d0522026414081c1044206c400180ff05a20c14147818514c22e3a182c0ff053a0a4404c82d104a6092c11081b100060a9c12b809305590b467db940316610a0677389f710e507060528e6912e506c6182834d0a62076cafe409985220a741108003054e092c12b825301325164a0b83310ede07040d8828105ba0b4c490428192b20b4445789831fad093e127891513c60b54518424f849e32844b0424f85ba0b4c49241c19a5a350469f81cf0d822a8204cc1c105220a7411082a701fe092c12b8253049e37747fc94f318e602641af82811a590d7e12b82a704a6092c07f8221053a0a440e0824f153220c2140cce51a7e345c6978d37092e544a127c003049e1c8c6968b811a82339469f8d172a26123c09980fd1c6e1352127c0030126093c10b8281060e00444a0956f10623f84156424f849e53cc63989da849f093c2478d5c849f000c277824f2aa613546a94345800602a49d792811c42123c188c28f14c213ba0e0c291053a0884153824b04ae094c0e0818b02623a147fa8311096e24c43c285070732353a188c7231a7e34bc0e78d3b08222a5a182c34f0c820a4437b927084430a7414880ff044204ac09783050b120c7c2c18fbd1f3202a41258253010a276a182d63f04a603fc4238221025604bc873824b054e048c1888fc11f16095c54c8f65060a0d1425783b91afe343c04f835e895f094c07f8847044204ac097824b054e048c1888fc11f16095c54c8f65060a0d146448ce107924ebc67f4345a1ce0a9c1ba85850aba4c8c2498702862332247914221854e1a5c11042ad970634b46a88d55045219f451789ff114a3aa4387903b2072273c7d38a1a8443211c07f824b04a60a9c049963f260e3d941828ce121ce4d5c095812f055a0f34a24885f04ce08845c5831113fe28ec7138229199d0c461a281cf062212ba1a2ca3513de4fa452b42ad95d62a2c57a89a5155e34040bf83110e1e13e41a2422190e234646968cc1055a278207fc29d052212fc12b851521d63e44303824b108e58fc00d80ff222e) (q (ReplayFast.packedGroup 6 0x41bb813d000a169430a85450d82055c416863f09462eea0abc14500020ddc09e8005001a16943f5824b02ae2d2c8b181e51771055e3608615094603641f6882f102e41bc5a7916f037a135c9f28b52828b00041bb813d000a00342d28297053e2f9c5d98bbf02ae2df40a28c690ff61b0c3a28ef717c21fac3df8eff049611c48b781bd09ae4f945e94157853e00340028be70b4a00041bb8bbf0946152409e829717660a7417a80dd23d62d6c3c980f10e9a1f0441687fb063243fc0cd867707b22f2404280a900ee16245f2801307522f3a0a2c1a304962d6a000c00d000a2f6c0028297175a0e6c09e8005001a169414b829f053a05140ab86150a8a1b04039816500022d2c0d1802101d212845b88bbd03cb06f42388075176d000636085450c2a0e6c7fa91b1091e1b9c59f81c92a2618fc0108409136620b45a18b570002102c1ff872116a22d3c1df83b30c1a2d648948b4c82cb16941cd8157027a18543608073028a00140b2819b034e092c0f28ff52362123ca898b7a83cb07945de4073804a128c03941e584962dc4a8983d9091e2edc0dac4df0a3105960ab86c1073604f400285a5190a05941258b7102e30bd408e416d827a00142d28bbd0942544c1258b7082cb0014006829705160a7c7fa824b091e13ba0abc005053e2f720a2c13d000a169414f8bdd17a2126c8b1951316aa092c5bc40218042068c2044105837e021426f9113020a50c429b84a4827b0a2c691411da29647aa08cc0f123d501d62c780751e2e41d49f740cf8946033a08ac6c10c2a18fca3d882e81cf128407386bf0812269c6048b97061a014c4ba40f381ee1fba073c021003a00945a540c98a8a1524709403f903256a424f8e94800b0a5c14e800506ee00fc064800302da0d52064c0052332003401f829704b60c141bb800300c205947aa8e9905160a7c14e8c4d06fa006406481e1021a46c4373898b038226ca064d30d2a7a0e6201fc00506ee3a6414b828b053a000c0b2816d00c24b8c7d98187003246c40214005801a169414b828b053e0a7400280c901ce0acc9d78b6b0006066c0a79333007e06dc8418eb3030e00dc9c8857525fa20943f6403f85664ebc001933303ea2dac4b181b5007e010c79f93a8807f000c15993af03ea066c04291db09be14c429b8f41022a046401f92c101da383a01fc0030736018401f8019280603cc3f685751c85046633a8fff09064c3208ac4df086a44cc82b83950a2d039e00280c9001a51c2064c2970516000c8b7860d011e27540b2816d02ae0324853931881bb068c01080f50c2a0bd47a7811c819f152407a861522a5025e6d88e571c7e0f646824005800605b40b2814f056600342d2829705160a7c14e9333012e30d412587ed004a4b8c0cd80050e8a3bdc3be87bf03ca354c90f8d46812f0a7c14e9333000605b40a78f55012e00342d282970516033c4d180dd01ce0bcc2a7819b27b6001403087450e923bdc3e28735102e1efc08a8d671aca2fe46ac854508c504564138eff1b45039e4d18b2901ce301c6bd8da3034601d42a3841281cf42846948d1d0d82186206ecd551a322fdc6a140cf801a0a5c145829f053a304a04bc00d0b4a0a5c145829f053a0b245b58003029e01740b2816d019e0e6c9998c33012e51c4971819b069230341b08545104a1f7a04bc00d1866000c164829d053e2dac0678061073605b402e814f1eaa01142d28297051608d4125898727b6037408a80e711b2226c44580970e1e07b420f8232822b0e6c4fa8abb157a112c2b885df0b063ca2073c39b130e30cc0738a13132a097c77089ca81cf30cc1cd898701ce26c46a681a317fd039e1cd8f290b06177c29140dda666546401f85211351033e001805d1eaa011403492c10fc630cc02e8775154e232c56b8adf015e1ca402e822c812f2364652889a80cb3a640324047976a2e8c6428b94801b0034023809b05662e2a023c25706d2039c016803b053a0a7c1458297001a095c12680470fa6261a023c02d06d2011c1eb80970e3612ba04bc02d0b7a22441b180cf045a4bdc09e8097013e0e92067d2c1095e1bd42fd8307013e2ec404bc4931705011e01685bd06d20d8c60d92371faa0f5c0ac8c1b06d2045402395f924160cca023c1c918360da406e400d852e0a2c14f829d008a00340238257049a00b444885bd183607240ac958b246e0d8c04d80cf069657e404b83d7022a03761789591084608b204bc0dd0bae025a06ec0452b160d8c0e480970dfe1be48cd88ff2406037423a8516812f12bc2fd8097130d045601d8118819f0114ac5809b028a0114ac5809b06c6306c11683d70875011e006804708820d8a023c00d008e00b403b809b0076025e02283ae808f0034016807701360a5c1268257001a01141458891012e011c06788ce812f1dbc25b8404808f124c1748047093a0c544698a0a80e7174488e404792d22222006c29f001a15b412b804501ce0ddc73c8297053a562c1818077008e08d40b8828b131601cc3048d2305ea3532039c29f001a15b412b804501ce0da41bb8e79052e0a74ac583030cc213541d98077019a011c2d2828b074e33746f8913f081a471c0178d6d1a4a353c6628c0106b21332023c24d19e100360068257049a011c67a400d84ae011c006828b053e368430a8d26801b003412b8297008e) (ReplayFast.packedGroup 6 0x345c57092fd18c103769518003246a472a067d2a3000648d400080dd10be03a40778105054a21c407880f5019e472cb00946729de191c99740cfa546000c42f923500ba01841b180cf22fa181cb00958304b60b2c22b845d1316164c28e84a70e3103d6001805d26d2040496040f18006017469e8d2f17ea31b468b8543034603d40788e42820b4a8c001805d029e1db46a08d2f18da345c89880f187364b0497e40ef8006217c91a82a7260e1a5c097804a81d3000424780e9054e340415392a300061a5c9839235054604ac438807102f60dba074c0ef01d2187c4dd40e9a546123c001805d01d24f341b193f281df1db451140e9891e4a8c001805d25824ccc9e693f30b824cbc2a886650cad037614892a30526000c000805d01ba4b04983869725fa2bc206ed2a3000601841499235000201749838697051a0d8c438958304b6033c1b782412aad033e0fa93da8193000415440b38a6e21b4a1240b18bae42d4620409780021d2a03ec05d00ee0b4441840758aba0ed42c240718b820482025c45d144229cc9f38a4a807f0f143d3402b891611a2014c0770036160403640218abe2be2009c8ff0bb2166caeb400d8e1e5942005c67d04524582002ceb5086d00060828005027a032430a8071040e16942a286c10002179c009882d10661f04005800d06ae01cc77f839b0b56174a005c5a5027a01c406480050002179c005803f0b4a04f408e80c8801b169409e8071001a0322009c13d00e203242a286c10c2a18fc2478ff501921694251813d00e2003600280010bce004c005c6c10a8a185417a859123d617d43c7882d0efe18e411c86770016160c2a5876880030324038813d000216442fa81568003169409e80010192151403886c10c2a00340158029094601cc010811507560e846bf803f17e606a4618403f849633c2015c5a5027a0004064854500e21b040028615003a03d410383771fea0ed41cd848f004210241fa863f056a06840cf8151105a149c296858f005630c41258d0880571c8401583830e3e02c403e40298b4a04f4064807100270a7c14e8d050496151401f8c26800b00a42d28001019204f430a807100261b040028165003a033c03a828b053e0a74728804b012e066c12581711a09025e434824b0166025a025d51304963412002c02900e2032400986c100ea04f430a80050b4a012c25180732a26092c68840cf8d82151425081a70811012e0148d628027004c014cff5091e0a7c03a824b00e2003414585b2802701d40648001027a001400685a5053e0a742ba80dd094600a4037804b23d61e4c078874d0f8220b43fd8319107a43fc0cd83ab0cee02a40098e86809701d409e80c90c2a01c4000800d0b4a0bd41258d13075a059418a8c84805303242d284a300e2000400e813d01ea081c00680e9019e00a402580f123c247ac15582f50496342c75e8cba8097128c00e87450f72046c0258318819f0d5c07a82070e3e1c943a2882d0f22033a074c35700560e8422a40dd801a395203ac00d00ea1694002813d000201c40648145053e15d472a80e9034603d42518e4301de037475683ad1886225c88a8d1281d3185400e80f518aa30b425183ad0842390c1b8816503421ee435e884f023101d6006829f028a15d409e80c90c2a01c400285a5053a1b0401f928300e6309a01fc6c103460084074807518d200fc4348e3f037a34120b2c3ad00e501d6201807482af20549ce41458b4a04f40648105023b15147fa848f00e21b040108bfe820b00346ca40e7a78e2fbc28e40d98356228a064c29f1b2d02ce24781b480e30a5c6a64047884e3112000c5a5027a00140068297053e0b240008377028a03645da80c91746011c11a807104962d22038c4a3004a0d5c30a80f5082a0fb44218b1501de1aec35c87b90f7e07a40ce80f1101647848f590ff026a415432e879f0f421e743cc81d70de60ac4038858d0419011e002800106ee0a5c06c8ba3028a0a7c5da85a5004a04f430a950d09460d5c00680c901ea081c1648b6f0b22011c77f8b1501de1ee43df87bd03d21df4078876b1016205c8f091eb0c7e43fc09a82fb05f21aec07381af214a3c3c8ee80b3106a4812073c65f0eba1d6c3cc88070aa60ac2023c145052e03640028b6f0b2200041bb8ba3053e2ed42d28025027a1854a868baf001a0324145829d080e10541fd8ba916922e9c8f98085286e0c1c0738bab023a011c08280a8808f2ed45d184a306ae1854103819b037e06dc02387fb0e8a1fac3b5846f0a96130c1bf95cf1749047633b8179254a4c92082c0770b12004a073c085000a036414b800106ee2e8c0a2829f176a1694012813d0c2a54345d7800d053a137c88981050a6213b4054851d2b9256647ac961c81b3001414f82c9053a169409e8001028a039c5ee83770c2a1514360811d004a128ca86807318d2544c01083f501b2066c0d08b7b168620b441980f10fd61f048f58eff243e0bcc17b840716e62dd404280a900ee036c071815716ee454423785f31e71055e04284ed22263b7c4e4920c823b1b045b8951305ea0f6424784a116c204745db8bbd09be066c28c40e7828a00041bb85a5027a03d4002800d052e0a2c14f829d02ae1b9c0b285450d820794634816d177a072407341e584962cfa0b2cbc117c611ec2a3837282af001414f8bdd028a))))) (q (q (q (ReplayFast.packedGroup 6 0x46f2025c43f0095025e04b80010195025e19d81f502563ecc04b41b589d231c20d7c3fd1afd019eaaa84b8806700cc03341ab84c655e2084c5092735026e0848e4080e300ec8f6809b00e21c5c3468647273106a62de8534813701dc2de809b0a69069eab6851c8347017442341a18da617fc2e1419fa2be3b4489340238046151c8ae419d88b20d8a084c1090b9e39520c6c3c508d106261648feb0f0a19a49b9417b88e208a40b8417380ba000c959417187aa486a0b6c2eb0661059689b866315d9055e328924b29a23704332858482a33fd41e64145a2564e9209ec56d006104ce19094c2824332cc33e8c7c823b435474c8fa882371c4c59b411582561d2a083c4fd0bc23aac58e40ff8d424e32071c1ef2091036e0f8907e814f04aca6f407580ee0d4a01fc11b0566029c05182530002430c02e811d007e19a4763932b09720a4462988f11a9900fe08e811b0566029c125825704a60004861805d0f0a1c8c01f807503820a9c14986531fea24c42838d8b171a31ec6cc80ff187a0554114890080eb0004647403f80ba0004861825304ae046c08e872300ea092c01f8bed1f16157caca40758f0a070415386531fea24c42838dbd1ac100fe02e800121861e141598075007e0ddc6d7403f84a60acc08d811d00ba0004861878500ea029c12580770b2e14848c086532bca00fc7fc8ecd18a64ed447889511a9100fe08d8001014e047429086532bca15fc12985970d5e430c02e82b30f0a01d412591f70ada095c03b83c9087e036c07184592c42410401f81df020e04545a08432820f169c27b92f529fd01d603b80750aba16141dc8106823b046c12b825300022a6208dc0012186046602e83ee820f041c0754115988a23bc04f4105899627f44f94101818a442207acea300ee08b2078c64b0a7903a632995e481bf0efc5b240dd9fe600ec78f40cf85260882046c001066101c62de87170076576a021c5d7095d00c600080310fce4a8c001805d008603b43f980dc808700c49518003008648240e1404b8c0e148a021c0712546000c02e8363054a21c47aa82930062018402583430086099c12580f080e300c43f392a30006017403883c106c64c1c09986e880e34a8c001803100c21f9c02e807103ba0e341368ee925720232038d2a3000600c403880a110ed01c6951800300620184025823d0b71012e0b18167024659140438876806301c401892a3233200c4025832125461774000800300ba1ba406780612a7a4274930853d037609fc149958f0455033e018804b06424a8c2ee80010006017426e80ed06ea03747628eb5025e37cc60a81728097000402582a5260e000406786e900e24a8c001804b054a1a5c06f40cfa54646640184071a54600c403880ce809701c495180310096033e8cc8606809700c4951919900e2012c8928001254600c42ee80030dd21de402e852280e300c42f192a2809700c412d9119254600c48cc860700021ba4001805d013221c47aa85dd00961d3c9d7809f0caa192c4a787c880974a8c001805d0132000443880311eaa1a5c983874f06de01c48cc90b30dd100c602582a30002012c018828d0209012e000804b0dd24a8c0018031019e1a5c98380df80ba42ca025c0e92546000c02e93690002439c018869725fa4c1c025829110be455cb2280611486296465f404b80620004983869701ea03a4951800300ba439c0678105266609e402584bd01be265c030846881bf017406f825a81eb03a4951800300ba4da400090e700620264125810523021a5c983874f266602a488b827901023f4c66c84850096427437e8a7513221302074d2a30006017406780df01d103be095874e81d34a8c001805d000221c401880cf08d2000c02e936921ce018434b930708ca010c2a7836f0116220c060c25b224a30d2021c05d03ea1d3c04c81632096021c12d4031a546000c00082a7054a51a4060803110e24a8c001874f013d00c606080432546000c0008293054a21c4a3482a7019e0174328803106c603bc9b486e90e9e03c48a4852301d2080a077c001019e010c01883c72546000c02e8001019e0a9ca3480430062030415288710e9e03bc23240f1a546000c42f8d39059627441128d9281df0d8c8de854f01d2220c61a40e9909a4ebc2b34031a546000c02e92c100d200c406e84691be50376951800300ba119c75386e8818303049518043019e0004001805d0df61bf4358853d0ad64da496083870a461ba2060d2a300060a4c15291571d8a0a9c000818927a1010e951800300020a4c42f82a510e251a415380cf0a6e187430f86470c9a192c02180c124c254f403089bb0d3d0306001946929be0302021c00304960c1c06081f51f66010c762801900c200c479f869f2ada3acc0c68494819f0004951800300ba48d4067809904ae092c8be90eb0c0e40ac9b480dd00c24dcc22b80ef054a0a4cac1853b10e203a407885370c3e1934622845d151e45a41fc40f180ba23fc2b5853d1c761d2c74f40ef819e095c30380dd2546000c875805d26d242040009373205645f41258099246a0414999930700961ff425e86ad04b2094c5f840dd8002033c12b80dd29164a8c001805d0c0e4da4875902b246a472c65f92fd260e290a06ed2a30006017406782570c0e4da400090eb205602640a782932c0203a406e8d2f18da) (ReplayFast.packedGroup 6 0x116400080070dae1b4405c85bf1fea015c07f8275226a45cc569800f15b20d4407040ff800e0d8c74c86d70da2093405c8ff500ae3b240fc851908b2095c73c957f01fe4e3423f91f71e8a0d7c7db83cc80af475c2b083cc800f0d8c74c81f90a3a44fc290800702020cbc44a400783f214742908363049a09548c0800102a6519412b848f1d3203341cd809f192e015c0038d551a86314c95d8b1480af350c6298b832576015a0a9c2552795043e087871702a600ec323857682a7043c38b80012bca125a087c153021e017493b92f703d1054e08793bd000201742c2855d24ee048c1489611054e3c9c7538d5b1a6a2e246b48cc702a6361a087c3770b0a157493b89c90002043c1b493b5007e092c622839c821f16142ae837713924dfc000810f000616142ae8bc318a624fa087c00317860004087809905460a44a0e82c118ba305c43e88d1117a144c456415382a6347a002c001000a00fc69c41c39d8e442a002c377078600147fa8177825e00040ba40059fea00140bb852304a635346cb83770afa00ec0028d950386162c2c78c451ae9070e360803b0bce123c76682b50c1e14f447f800119c634e40098e9e82ef3b346bf4005838605dc1bb83b51d9a0cd49d791490009070e0bb8ecd06ee0ed41e18001013203240ba828306f24ebc04294d3038616741ef8f27071e45c495a822d1a71071e0098d3883873ccc2888ec1237a188a0bbcecd06ee0ed49da855900ee160c37c86ff00021a520b2c001016b34e42ec80b502ca070c1a181d71edd02d60b280b50e261c6c30080cf0bb201dc67081751dd23f5481a855f287e08f40bb81f5013239344438249038e08cc71141c782ea0b1c09181c7079108ce9fb90b500bd05962ec823323a602d438d86f7019e059469c4233800602d438d8601019e01dc72684871a71059641890b11e5502d62ec803b1e3e08cc11c83bf0036115c2be80cf289e0594099824119c205d4a1f905f025e3f5415182a7016a183442283988483033c01d8f1f0472176411983bf003609040b2c5d900ee474c12580a902ca2fb2120c23900763c7ca27824108ae0efc06785d924be30d465a883110a24e3c30683e509be18f4763854d04b509060c48d388473176401d8f1f0466033c76682c684670f1429440cf800208cc2bd82390cd22bb46db8fd5019e216211cc2330af617641348db729a208fcada42338e2e3f7c2ec85bd00ee1c5c21c85348437245486b891083f72c447c941ab8b0256020d4c3771aad056632688fe80270b2400981592c02056416481a882b30b240ac4165812e0cd410885d9043218f4841826b0286049c13d80bf2ae1004e164801302b3538c1f740dfa94e245416d8a008027059400182c901be006c2af809702b2004c0fd8211043608f40d5421b8e2e4e6c334855f04d6088415d821b19c507ee33481fb0041004e0ac82c90006037c00d88ff04fa004a0b2c58100060b2406f801b012e076c0ac93fb03f623fc310816483f719a438b855f27360aec3578ce303f6086e014940082b31c5c0ac82c90006037c00d855f0436575c5f6823f066a306429e415984720b24a71800301be006c119813110f6157c0938f8f0c7a05642408673057a3abc15384e68473000c16480df0036157c38b8f470262049c7c782390436575c9c485b717da24c462c8db7047e14f49c682cc8473000c16480df003619a40acc1270c7a0a4401040df9d1e01dc9fb923702b2037c058805f1afd05661648233066a00ec766954305820b1448e829102b108ce1649459106108b619c9568844b1b3436a8700841b115c2eb807706c6203a103c1d521150816ac083d083fb04bc39d41e99d4e35fa0f2c1d929b9077e00080ef866a03ba0ebc001228a00d410c826a834f07f409f82e4806f3fc40184029800200dc038871700ee596cb008ecd0bf216040d382a110da02cc0eb801b0052211c21241d7838229142d0842b1f5a19a4135963a838310f47508c28834f000403896010b02117a0bcc211041d0526334963a808f000422b83b30776006c7e3804700fe020c7ea8148808f01dc054845707660eec00d83b91f923f1c42d945d1d7900de03b8099006e01c438b80470772321c302404780e2596c01b871700ee00ac22f83a3085e3b3496080470d1a59740bc84c1097a1abc9b081a6808f1c5c00d81c100821bec4bb403780ee00dc8a4801103d201c419a96690772440c0ef94790216032201bc0370e2e08140f281d7008e1a4414d917a808f00dc38b820503ca10b4380804703d215ec65b86af293e145c98441d7806e1c5c10281e5085a07a410387d71e4207040eb94210d1a0322103c717006e081421680710c09081601b80710e2e0ee422b946d28dd00de0f480370082080e000801a83d30ecc1ba4047948a011a0efc71703be1a34343828511fe07020f2c6fb0cce0e5a0efd3870c3e175c98941d78cd20b8c0e0c71700361a54a07834a833302bc20d40bf817e032208dc19900764bbc2f2811a833300ec977812b025e048c15383950e2601dc34d87010d4e40c41ba801b02ce13740cc8250823700ec53181c12202075c03b83c501da4e44198871303be4cc42308db50236527c2488c1c83bf0aa41ca960727da3f120ebc655025e45d425e83952c9a4fb488541c1803605d41df961083773e7410e40cb8c96)) (q (ReplayFast.packedGroup 6 0x47c4e642b78ae6540207bc24301ed0ad602e894883af48d416e89488353000430382430352075c035803083af01dc0eb8d7e8353181c12183770352181c2de824300360adc0b78ce108760ad215bc01b11fe4924aeb41a9a89600048bd82b70002181c12181a919bd0ade00080030c0e090c13986070486482c75e834b203e531411e8579286611fc26742b581ea35fa09dc13b0219011e02383d082df482c75e816f203d0ab60ec80908143000405042ab83be000a0ddc521037651920fac1f51be506360f081dd28ea425a011c18d1afe063415991010a460ff4226841d077a42d40ad83bd22020acc6658d5f1ad6467439083630f7236547a98023004a2ffc04c8c7884db0f1413642a98e2e2002140c0a5041d044608886c705010a765338aeb059e0b54a34893c849b198c29986930f1a0cdcaa59599049a450214dc6630c590846007821120850a5e00090c28517482c0584243830e0d8a0b4cf6f02d108e611590f8832710fca5281930891067634b8a2a830f08e40ce41398272090a098c131030d0a0e8d98a2a84ff0d8c6ee427da0b6485480d41cd8fea1d0426281d5039a034a13cc83105e234e213bd0e122dd061e19a818684eb3af4018426d8b1202ce1e280b2831b0acc0c6426980025602133c12b0725098e3858b0080171504005423185ae08c20d9c6b10365029e2c080a684b30acc9b442518e1e0faa0a1c0010285093619b8388845704fc2ab42058c760a3a0ebc97d140d072637a84ae81e7126c07941a590f20254476418990364d0a094d289064619c433694f4822f000419b8a990ca21c442df9525018a224207bc651066e0b7c4ce405b81ee35fc766805a81ef0ddc07b83b500ad03de02b910101d234e4a2780770312017c075cce121f9015e07480c500b635fc303805701d60ff429190b3260e1f64a3a8175076e343c85a843b25fe00c2075c00300ae031402d86071afe03a4075822b0fb212c407b40eb80ae026405ccc531291015e062805b0c0e35fc02e81d701d642541bb8ff5079e045c98387d909620a9462980571a9a4f2c4a8894b135a092c2a78387055a02e47c388ba822f016c0eb80eb00ba0314074894d18a61f647fc820504a1016e1bb83c1076604a47fa848f049a1f6425884ab00b503de15281c880b7314c69c8d891b22364c5c58c79255235ac5ff80f700b6069408b424d878203a4983825902ea093212cd30707823fd424783b3018a12b42598d391b1236446c98b8b1b2e36546b5853f0016184c8c48636825303a406281290fb23fe49838099040a0174128cfeb1bba4cdc589420581320a8c9e5412987660f04074817518a6253498382a502520d3ca0a93cb18ae1be41508464825303a40ba8a5c81d303a4766958081d33fd41bb82050b020ed488086532a3a03a400283691afe25242918c5302523c9a102c377236613241db8204848737fc42a40c58486001e1bb80c5000d0936629894c8393262c0e489ac8487095c2dd4241800234e20f4c46703d103fe07f801a847301dc00341fb9a7e2e046978d330b1e53aa083c53104262cc2060cff104cd02ce05382b308d1029e159806d05da00ec05382b300da1374076910103ca030414282a5066a21b405981570f960924a6895e50b4e2c440fd852109e6041c6c840c1814e0acc03681e5007603b4035886d01664274173828705522acc12d40a7856601b4880871707ba00ec05394d12a4a04ac15182ef052206cc12d823f1a9a03042a741b384860c1a053c069056601b40b38f3f00760f742bd87170d0e21b429b8ab3148a57dc79a81b3014d00ce0b1803284670e3c03281bb1ee108662ec85d50bae3c9494941ff9d7a36a49054153a4ce1c4432883370df6156c9f5402d80ee00b40a941f9800601840b38163010e59120fbce9b056d07d6a87947483af3a641bb406580ca01a20e2c48f06ca3e9416641bba25604920d0d50f276d067612b8368831f17b475f80d082a734e436e81ff0dae1b642df9525146e0174ad2883082a353a44cc4147897a3d2c064414384220862023c047079904b62b48147256a410470f41019f6e03fe05a902481f3351c6a183fb1aa503860dd803081730fcc6cc4057a12a07dc12981c4800f015c1b1913f1d32001c12b92b31cf24424402833e8147050c1924057800216fc89e80070172038405183bf00ae0d941b18e9900ba314c4a9405781460efc2df836300ae2992051c0e101f2028c2df83630342093474c819d15a63fd41e680571d92187c551861b09a23d12051c5bf06c606841268e99033a028c7fa815100ae3b24551861b0a723d1207cc25706c6001c2df84e1017201740c78e9901f1038605c85bf06c601740c78e99000e03841df84e10caa095c07cc98b18a64c1c47d40e18982015c32440b9873604b40ce800704ae02e49478e4f166902e61b18e9904ae2b4c2df805d052257f47ac839b025a067400380b91d9203842bf84e081c3095c41889dc80af3a640d086cb00ad02e612b8ad30b7e017414895fd1cf23d6415386a30a66063c14882570b7e27e44f592bf1e620f9c188400786c6017474c845903f2001c7fc80e10dae1b4405c80570a324a049d584bf1d9103861b18e99000e07e429084a90a3a44fc12b8e791c09001e0fc83631d32001c36c91090a3a44fc29084a7065e03e2003c3631d32) (q (ReplayFast.packedGroup 6 0x1ac6f4407d800201f42cc803f1afe115c2fe802d0a6a3ab466f817505220a9c1e9812f2bf634e4680829c80fb00fc6bf845706ed01e66808afe80ab117c6bf403f9afe090c22f402d805a096412185bd000205bc139402d807606a200ec6fd0391005e0058d7e801b3ac46a08d331a5e34fc5fa854509d5002e02e800d002e0074328802d001606e413c400b8002002a016cf590019002e006832d005a007432586510caa002c159805d00ee0a4c01f85891a7209e40728db310f63c0c1028ead203e24640d882e6807f003419b8459003a19440058d39007e12ec160402d854e00760068337000234e4006802d030e1b9c22c801d00ba0cb40058831007e0b0402a83b900fa42a4148819510f6143c0a3405580160acc02a8dcd185e05ec02cc67d145501560058dcd02e100b600e800d065a002c159805d00ee162469c80e5106200fc6d98ead040a0e44213834502e200b435a401d801a09340a99411001b0a5c0b982b300ba01dc066800d003a27ec4cc8acf1266016422c8ab9155616c4286857300aa01e416480a3123e323c5ef40a392662aac02a8bda80f30acc03b807900022e8203cc001123e2e7a02cc0cd003a2b3c383805d126605cc4cc89fb001a0acc21f8abf0b9601642d48001030e2aac2b980550bd6208c40f87cf1c7a1e6c8008ac700f208b47338b9f2282521a03cd23d1e060bf45414059819a007455f85cb159e1c1c432805d1266218c0b9899913f6003494f843f00b228e405b807901460b8c52f8e6704c204d43c3820b0f121e2c71e858f224216c42d687990fca207c0be8181055e0ac415e85f08147028c69f4079801a01741168669059200744998173056600fc569932b0586583404f82912aca2e0a02cc00d0566017402c82c9045a19a403c405980b2033400e92a6814716c455c401d819a007451680a301ae01744ad84590fce2bcc104823081af0074516805d12b60b5c066800d02e64a7c21f80db1635028e00e8a2d019a01744ad82510f6220740b9929f05ae003421f8a53056e41ec579845901ad00760668173087e01dc088896f062e04dc00e835d023d00760b9811112de04dc18b801d06420004696401d826e0174088817312de0334af889ed05fe08d47d3801d142101e610880a300f2493413d820f047a0fc209bc05d059205cc088896f062e0034066929f00ee416c3d8881d06ba05cc21f81890bda3b542924111819a05cc02e929f087e044409b82d711ee0ad418b82de826f10fc2f785550b8a172c2e68573026e292422c8a40826f521c02c4111819a05cc02e929f087e16c415a82d70222116456d8231056e08243f38a46822303340b985b1056a0b5c006805d253e10fc57b80db8b96463406bc56d08be05cc00582b3027a0f347e48ebd1f8e51b49ff80a305c642bc10b8d3a801b03340b9805d253e10fc1f7800d01ae243c49989590ae215542d8894881af03340b9800d0e0e10fc06d89fb13322b342b8811108b22afc55c85cb03a616c42868ac912be207c4108e3d101a530454181d101ae399a088c9fb159a15c415980770b1248ac55540db82e60334006805d07de4a7c21f807726161ec440e80db231a17bc10285b10c8a1164280835c81b7017494f83ef26161bbc2e285cb0b9a036c5289037201e2a7c11a82ff1385036e3d8881d001a01741f7843f01b6044427f8a06822310fc9cf40db887e116450c844315ed003602e83ef087e28b44e28acf167a4e7c00640cd80ee2b2c0b9805d253e01dc0b989c1167601744ab8a2905ae48643d6880d0f561e6c3d987a90ebe1ebc3a980cd02222ccc0cb8aef0476015409b8b2d01b629dc0e882e31e060bf454e419780ee033402e895702e6270459d92190f661ea43d6880d0ebe0444599800b030e11640008b0b0a1a48643d9875f062e065c54e905d0126497a0cbc321032e18346df423b80ba01dc4ab8a2915de015416b82b31672162423e8001173d07c6a3582d080b3000469f401d921e07c450c400b86ee08ec0008ff50766061c76682b3019a34e42478d951b2e364c5c58d6b260e1514114800b00b2204400e880b18f212cc2568d911b12184c31b423b80023fd402e90c30ca6392210bc473027108162b78573145507c60f8838a83eb0b0cafe807920ee1d920d9c6790cf619f476c4159888a4222025c003220200040ac8ff500ba0ddc1db824300c235fc0c2821f03ea012a0c2c69705c905667fa82ab1eaa177432682a50526000488082e90df61bf40ac9157036612e429e856b006a43e411d821682b3440417486f502b217741528d4d0caa19343298001030a081402e81f50a463a02102c2051a710ba625a800105d2079400142e9a7a21954152868a82b3178c0ac860285cf195c36a86cd072d0b7e286818882af05ac16f82e705be05ac0ab869685cf01a401a858905cb00c49838a2a85bf01a401a805d258205ac26982950362194476b858923d10b5667f8468859f008c0ba42b98572251213bc9d704ed0b2e8189658858b02746f942c180ba0cb47f541a580ee445c07f41098cd23e2a067c5fd0bf21c4c0148109019e59740598f8b1d9a006a0ccc0cd034a23b4486819912110af630b872a835b5914a3a41118d3a1c240f88181062e141413e8ea5057a04440d642bd84fa136c26c904e857324bc15c8928857710fc0d4411f93f6) (ReplayFast.packedGroup 6 0x760e380fb00da0564054808300fe3f5400e80d901c20264129871b19b2314c478801681b303ec00e81a9087e04bc054808102ca016c1b385e71456036498380690fb20ddc629804303310076054808302ca0ddc766857d003a065c326800481f73fd40f1806d0a42074c0e881e301f600b40c981e902ca026a0f4d44f1fd5064e6978d3f191a34ec24f819283c707440e341d3803606a42af80b502b6161a0e8c09902e900f65f5803d1961038e32880e2839724cc0ef8998839352b400541c5978e48e45aa41b98bb6169a0b0c2cd02c106be02d801a835b0bb48d940e38486058c36f936f0d9d01462b7870b00a220ac4209383068101463a1875901c6075402841ab8b0206a20b1c6510e2206b42fb8163035506b6000941083572724000952483430004167419d9b56052200bc0171a59065e01695f68223140c088403f83d600fa0b5c1f90065059e00081aa82c7090c312400f801e089a0a8c02d2cb1050601693e0827300b4302412f805a45f2095d1cf13bd049e0588b2e824b151455240e78316039a080c12b173103ae0bc805d1afd02ce0b580b302a102de93f8df6816300b4121800a8087115c02140a1847e4dfa021c0eb008602840588141205a405a058c1010352028405b80eb0bae0e3c1e580b12712328c10f85788203028405b8202814303ac0d483bd21fa175c79381dd014102de05b80eb008600b428a902d025e43f2075c001005a14541068e488187574447c8d38810f040400d4043824e010c38980870a4204e409280eb005a175c1c78d7f18923a4c207894900ca28445eb804f0231021e04385d7071e5782043c0430e36049c04387130dea030c9db915b07c2027c017851d1c59049e00080cc824b175c1c793a70032049c05440eb8bae03ac0168515024a3c4c097d3f7035104967fa80eb80861c4c09585d7071e049407593a7015104960958521024a1472075c02d00861c4c38d808702561bd42eb838f109226b409780eb1a9e027c14a953d061103ae2eb838f00861c4c095802d109226b4097871b010e1bdc82b80eb1a9d04be09581391176049609283e1034103ae095809f025e53f457f91870599021e0cb85d7071e591406193b70bae0e3c0218197010e591400a87731e4e482c14c912b003603ac0d44087805a175c1c780430e26065c09582990c0e03ac07f81630466059c1de808729724e942908276832f0a642eb838f005a01940cb80430e361bdc28a860727ee040487e81e3051209e20cbc02d0bae0e3c00d83cb016a181a075c02d0a2a44049fb80ea80cf3ae400a8066832b48d4001419388222bfa059c1f3016504d604d8afe8017002c09a418d80160b520c4c00b0319061e005827e82a3002c0a8402b801600aa02fc00b00bd036600580d88073002c01c4099801602620c0c00b217d05f600589d282f7002c44341798016148a0b9c00b1a1d05c600584dc82df002c1be416b801653a20b2c00b275d0566005911682af002c8a440a9801602a20a4c00b115504b600588c48233002c46b410f8016236a07ac00b114103b6005887e817b002c44040b38016223a03ac00b118501ae00588c680bb1194005c0010015005e71782291759002e8618d390566002c08c801700ba01ac09680f5080210c49058f2d23a605e200bc075002d01ae0058481249a076c05e405d80ba08b2034c31d09e900ce27180ed03be00cc034806b0566043c88b80b280670004076806b1b6a00cc873832681db01ac01882b3032635fc9608a0723324bf2019c03300d62dac1528697021e094c0594033800201ac146885f054a00cc159804b2666046c14285892722137407682531eaa092412a85e71cd6268c0a4845d162226120a4cd2f19ca497c6ec8d3e823734e49998ee280670a8c01982b325820a9c04c814924ee09b47f181e8806705ac03582b300660a4415f84dd025e0dd409182a70236439c0958099005a05243f9825b014e4e44a1282471a724f1c22e851b0389046e0b5806b05660a9c9608157120600b408d839518150526035803108324c1c0ce404ba332012a084cfb700430424010413d89620012067c293000901de38b802d22f63dcc7ef814880db01b409e80cf0db600040b28077228a046c0014077827a033c00084b1012e0692036c13d012e01dc016911704a60004ac28005044601b20a9cf6903f50386016917d01c104f601681ca819f025c0168337040201dc88b95d5000200b419b9659059632dc1bb806d80d20b1a01dd4ad15560004036833d0cee00ea036c017119e03340a98d7f002e04f403680cf1456036c4a140cf82a60cf46bf8017019d036e16b8fda819f1c5c03680cf0d322bb42bd85f9016a1f5c153927118a609c406d413d95e200a438b8699016604f20a9c33d0cd200ee01d8d38819f033ca5f413d94f22bb209bc02d21d504d623481ae823f002c234411183da3a9413e83170806413a07ac00b1419036e15c88f281af2414504891a819b03bc0e340c7805a522a02ac0f500a902de88081a8814700b412d407d801e0192038c8ff095d00fe04a815880772bc455582d9140d00b601d82bb0b8200fc2eb802d00fa10f406380c3000206b46bf8001007e00b422b85fd00e2000c99a8cde80fb000469c8d7f005a00fc22b83770bfa4bf401f85991afe01f422b807700da48d4000853522b2)))) (q (q (ReplayFast.packedGroup 6 0x6dc0df805d024a002c6b9810b1e96006458b8f3f0072423a01ec085286e059485e8511037e50c479981032ada14dc7638286807733ac042943702ca42f40cd8511024a50c467781c32ad900de008852b00e60e6c005402f81321302015cf0b104d00a6011825301320322011c029003a0a4c14f848f0496094c12b8099015205640b2806f00fe02048ab80231eaa0d341a781db0dee1bd416180691fe200bc28e8d7718f6349469d8b8d199a0d6c60740238022194c015856324b2008c6a68037051d00ae6ca800318a623c44a4803d1a5900a600e865305260a7c125825304ae0264052945903163654014802b007604046298949007a34b469d81cf0d8a24b201ec01101ca16c406f8960807700cc0988002805755b408a8ec704f100a600881e103ba55cca1384a70312002c04e805d14f90076008824b04a6095c04c8d9500521adc04b801d192e339c2c881651fea002c6a180f90736214a00ec029012e059412b825304960074014802b00020cc401d80971fea35bc2a7402b80020cc401d80971afe3fd40b280430136153a014c01d0496094c01e8029005a00ac28d9181013e0004a0b82ad069900ae008803d003a00a42588257008230cc6bf82930496094c0db800b0a2e05e40488267083a244c9be8001050200aa020c01d005212c401e824b04ae026402181b70a2e024413380010006314c72d894880571e140f3402980520264015403d803a0a4c01482571b2a092c129809906f2379c28b80e709be167c01e804700820bd402a403d807a33a202ac0111539011e0238d1a8083357c01e804105ea011e690849918d5010654885b1154100f6677849918c500a601e82570052365201ec03d012e059201ec04104ae00f46ca404180823fd412b801d0496010c09a404598e2318c2a3836b1e124ca2021c0110a42146407e86cd00ba055c0ac87190372450c30f91bd0cdd01067fa8257109500f604b802880770a4c5f7402d84a63532015cff51bcd00a6008802a803b004412b8d950052025c00e802b96462bfc2d88b268053095c00e8ff502ca018a00ecff501324cca00dcb6b0d2d004e01180118002513c01580130052016c00e801b002234e401d802d0b0217e43008feb215203340ba8f6524b2142cabf84f1261100ee009801d005206bc538858100ed00b6014805b002600741e6802b8026007401481af00b6006c1dc804124163af409b814d00ce028c05c401380220074014805b00aa00ac20e8013005a179c5c28b91170e067c5a2402b8036004400e8029035e015463b802b00b600ec0e0806c807700a4021801d035e00f4008805518ee072455c801b087e00ec01682a91422014c16c810e8087007401481af0082016c07f403d803610fc008801d005206bc02a8c77007600ac02d803d008203fc99e403d83820e7a014cd390022011400e8011008e15b4014822900861f640ba802d002600f40aa890e808f006c008802d008a3b341ea8d9e808b004c0168c348087004c0168c4f0d2e0162014c011003a004c01681c4803b006c0088013005a00cc1e08c350066006c1e2813726e606540218045087e2ae457b8119161a284405782d90051006e0088013005a313400d80431afe00740be8d39008e075c0c0401d8352006c021805f003a34e202fc05f00b6006c0d783d1016a056a02fc01b008635fc0088013005a309402f8047aca6006e008801b0802015200dc0330022004c0168c4d035d004600d80010022010c01980b5008e0a2c7c5920b087e3b34991803a808f00040088043006609ca00dc01100860ddc00885d7027206a438d8717002200040218013005a10fc00d803b22b2011a00dc011008600cc00d8eac80db10fc041401b8022109c0d4401595722aac227807480230004306801107ce49941f4965725ca00540448fd51f1a006c025807d225634e4066944f002600b400e806d0d2e50448d98521054a00bc7168cb50a9d01b6a27801d019a017c036851909f601c419b815080e31d9405b8365163e2cac57f8ac3022226e2036c0331afe0eec066944f0256334485488568037004430683e901123f547c6801b289e3fd41bb816724b23922008c06d01260a8c19481750c1a01b40388d390126006c10c80a700aa16045f682a3054a017c6bf828d0c023c0c0438add0022030a053c1410272015438b83ef014704dc00d826f1f9205d47f780670439024e69c807100da00cc15280cd000648d40308447003a04bc0d48137018e0eec840833700c206ec42b84f31f2205142608488803b00cc00983c5014e0072038cd39289e0ddc0b38ff5009649641f7406d8c1a004c051406583620192023d25f15b500a658687290231008605580d48027004c01081710152004c01081df09c5008601080290355008600980030496004c0218001019a00841e29101077a35fc91a80b502b6059402f839c8043094c0098003246a004c00080cd00da008402381e5035205943a3812f061613d4017809f1a9d011e0d18012804306a491a8013000203340368093005a179c1e081650a421d1c0d1851d091e460404f8c971ea2354c8d48d468027000400980290042006cb29837680431c5c06e80771f16008433486950c4201c200ec05f1afd004e07d9259003a011c69c80130349020e756803a808f06a421f801d008e4d5c01d80d71a71) (ReplayFast.packedGroup 6 0x171c5ea865b1266066c021857110ca218c0588035248e19fc52f82c90c5e18cc31a8631159e3c5419b8187072a1464815821100820f541f0852e8093196c021857100ea208c414883b0ebe1d043d48035248e19fc52f82c90c5e18cc5678129030e2a0c27c817f08d62ae404a80d10176073402680f2807f01d455f803f157100965668075005e00544fd8025104620a441d87e5006a297c96d90a91dca2afa012c015006624cc0cd8acd13f600dc017802b01622a6c5ea8263157e28e482b83851d422ae437b86fb0b622b3c19b8127004a1b92019c03715822b3403a89fb0056013c089815d00661d5201bc02f13f600dc5668049009701d44998a81157d01265668037005e00544fd807507de24cc9358d39158e4b6c1784037802205da019c73f01a22ae2015c02f00ea114455c4015802a00cc271805d007627ec0248037005601b2024c03309c6017401d89fb009201ac557802b80a600aa024c03300ea0fbc5558051126500ae0158bcc80672b3455581df016601d402e89fb00660dec02482e1005e114c02983b10f9a1f443e787f10ef61d0c41180d50682075437884c7158e326c104822e809300ec13a89fa806727ec0ef80b300ea010c017907d157e02b40198a38808f16c40c7403f807e3afc54d40218092008201ac65d05a615c4af74033805642d2014c175002300440194023800a096a00dc767098d004600d829f1a72001400d829f0096090c1cd80110cee00d415282a7008e017c7818061029e03bc0f281a70456217c09f8f912bf63f7410981431d36008c0c8813b00c607d483b848f013e325c272802880c7009464a4061823a0192023c0110cee3d5442b40358526006a008c01b05263d5400d82a5054e001414f804b0486000c07781e5002208ac7e0813f10be492402f85792bfa3c0c0838f9103ee008c0c88035004a41da01ac0bf07ed008e1f1802324f50046008885700360a9c14f800303ca0a940258edd1fba01840778653022e05a43fb801b009603f46f340299b5a0db470640118036000c14f82a5000a090c0088647008e00c4562825a8023006c00182a714560044018401b806a012c9998029000a000400d80631afe0f149838b2480c7090c21f85b515fd006e009801a807321142a78ab115fd00d60b58072805300d40b5803504920324001804b0ffa12f42608035049201840c8899702de091411e81a7027e4ff4a0581fd0052051cae3850f007100d6031828d04860154000807b023a00d403b947500e101ee0258013023501de11c811c80e7090c02a407184d6030437f8f9080c70014121825a80af007402b400f801e0a04a00823f047a050c655403d99160b240ba82a7030a090c02a8005024649646709469008e00f42ae889f011e0b24121804714e23fd461a4055800a50e2023c0ef00aa011c03180b301ea27ec4b78a2d01c6058c27c830f20261ecc79e8a1080ab2844031824308b500a6a8e801303590096325802909be009415382931afe015406583df044a03c42b282c4802300440d0406f80220422036c01115dd01a600881f080cf00440c64063802228a202fc01105a10176008810480b700441ae40598022223202ac01102f1011e0088172808b0044a01404380224972020c0111f6d00f60088582807700442c4403980221c7201bc011025900be0088aca805b0044527402b8022047a014c097263d009604b86db0db205946e6809702ca1b6c36c80250a6246e412d802b0d9a4f444264025812e1b5401293870db61b6429e8fad005100ae36a86cd1f3a19540788097005500a61f18028805700446f0805c805302a412d4025802210a402e401f8172007600e80c51b29007600e80250962007a012c01d1d9a35fc207813d17fd0076002801d17fd007e00080078096001c6bf8d93018a36542f48697260e009400f8ff4804b00440ba8c5312b9001e7fa80071b2a4c1c0028bff00ae0074008837700ae1a5c00280071b2a012c259893518a6257405e85b10056025ca6788fa803f026425980c50602000402b401d882e3642005c01100150016008801f04a6095c00e86550116092c04b94c902b2121405481570052143c0b18001000a14cc18f821d0309001604c80c9050e001490582a10049001600080990296123425e8005030900a600f801d04963c8c86f92e0804b004407540238022017200fc0110052095c6ca8023003a0264016801f009600040678025005e2e4c6a08da102aa08a40ba821a805f1b04015cc5302ea4c1c34b8960804b2d746468c7d024208a4141401f804600a401682571b2a0074247824b04a602640128cb318e21b0400f81b50822101c01c8c7a803f318c2c88c710056011400f839b00662d72012c023005200b412b8d95003a123c1258253005e00dc67c8d670b22009401d802b00220094247803b104e1ee43e28cf90b2200f46bd807b07b61074075403d810a50dc0b290bd15220c4c0009459157100ee1fd84071af600e601e8d7e8057151c01540379abe004412b8d95004600a401686c10a8a094c125801d005e123c012803708ee0fec2038d7f007600f401c8511001602a41cd806f06e227640398fb90f7218443be8237000217340d98f688073094c125801d0052095c011802d005e3654360803708ee101c6bf803d07f6009401c80a50a3900e600880a90336)) (q (ReplayFast.packedGroup 5 0x44001832928d2006c00b802d005e00cc19891b30486365469c824f0d82511c1148b92800700840028003003e00e2001c035001a0044014801b002e008400e800504863f241e68f7318a63fbc12e800f000500d60028021003f007c5b582e32b7a00c2006c0210002392a002c2690041000e0768003000a00441218023046a045c0068059006a3354116825e80530084014803700730a9c34b4029805200de176802184820fbc00ac241059200440ba82a7048601540918007030a0f3412e802103fd003e0078014806b04cc00a403382860052017c641002900b683380148057085400a4027847e0052012c23d002900861328014803f0bb400d401d8062006e058801b00b6365200dc08d066e000c487816314560b6c1204015939a007400a816d14a6291c058845b005900565288015033a51a400e4015805a00542b88a47003a0cac0a4897b00363b5c52940158cee00b42b88015004200b43858571122e05249358a4d25b6007c48b4021805a245c0a48a81149100562718014803f052451981ef1dd9007601680b11b2a00742d88a46803b294c5238003029207cc228801d02c60c3c80987b302c60c3c04b800b029225ec79e84f901c50076001814903e61c3c4e6801d068e11449cf8a50803b0b64528401580762e3a004c01300110036478828f01b605ea004c57f04860024002801d054e00349348f6524b203dc02a80150cc6199c7cc8fad114e147c0b040158afe00740068f651cfa0a8c121805528d203dc92c9269054e0a440028009002a320c1e98038803b00140ba80b9048600243e1400d800a090c1cd8291054e505c02a82a3001a01bc0508014801b000c0048c8300d2060c3c28d2d001a0c5c0a94015854e5794a68824300aa0a44002857f001201bc110823f028653fc75e829b0792019c8b781bd08f20c0403c40098002440400e800902ea02e2004c2a30012000400a400980020ddc12183b5077e440401180411fea496400f848f04860a9c25984ad04ee00740044015803a03a2001c02f000602c408b8015159d006e2288046802b116c55c400380ea000c0f581ef0395000e01b8ac1159a01d4017802b002a0e6c4fd801b039626640a7804f24d60b740258ac7070a000c19a8bad004220fc3ab8741040e057a010c1cb00ea013c16e926b1502266402185710d021a0c3198659159e0c6c01387a307022f1200dc033005e27ec56680371582218c03a802b002a0e6c0128ac70cb600fc20e80490b2a2f542e385c9006a20fc3fa874100422ae42d78095039a034c23681d5003500d64fd802f159a00ac00a8037158200cc0128ac70092098c51c85950b92) (q (ReplayFast.packedGroup 2 0xc12e80070799000e0018001065200bc003800c800b0044001832928d200741218023000a00367e483cd1fde097401940059fea0044001800128be0074002825d00ae0f32002c0012366000c1948331005a00bc1a68025004e07640ed801100663af400282930c9a14f40158019021a4f5c1e640058002) (ReplayFast.packedGroup 1 0x580030026001400d8003000200240208c92800b00040018009008201146f4803d1a71000e0088005054e005400d80310002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32045 : (runProg 6 (evenMask 217) (s32045,get4 s32045 0) p32045).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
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
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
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
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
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
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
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
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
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
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h44 h48 h82 h86 h88 h90 h102 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u84 := (R u90 (R u86 (R u82 Z901 82) 86) 90)
  have u66 := (R u90 (R u86 (R u82 Z907 82) 86) 90)
  have u114 := (R u90 (R u86 (R u82 Z908 82) 86) 90)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6381 u24 24) u44 44) u88 88) u108 108)
  have u95 := (R (R (R (R Z6382 u24 24) u44 44) u88 88) u108 108)
  have u47 := (R (R (R (R Z6383 u24 24) u44 44) u88 88) u108 108)
  have u111 := (R (R (R (R Z6384 u24 24) u44 44) u88 88) u108 108)
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s32045 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3763,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z810 u112 112),(R Z5267 u84 84),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z1933,(R (R Z6955 u24 24) u88 88),Z1933,Z1933⟩,⟨Z2902,Z7684,Z2902,Z2902⟩⟩,⟨⟨(R u65 Z225 65),Z4749,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1268 90),Z5656,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2125,(R (R Z7094 u24 24) u88 88),Z2125,Z2125⟩,⟨(R Z3095 u44 44),(R (R Z7824 u44 44) u108 108),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4925 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1491,(R Z5799 u102 102),Z1491,Z1491⟩,⟨Z2356,Z7434,Z2356,Z2356⟩,(R u127 (R (R Z3263 u95 95) u111 111) 127)⟩,⟨⟨(R u15 Z622 15),(R (R Z5123 u48 48) u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1786,(R (R Z6794 u24 24) u88 88),Z1786,Z1786⟩,⟨Z2690,(R (R Z7548 u24 24) u88 88),Z2690,Z2690⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3827,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z969 u81 81),(R Z5296 u84 84),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z1984,Z6990,Z1984,Z1984⟩,⟨(R u113 Z2947 113),Z7710,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z275,(R (R (R Z4780 u48 48) u84 84) u112 112),Z275,Z275⟩,⟨(R u90 Z1330 90),(R (R Z5704 u48 48) u112 112),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2155,Z7135,Z2155,Z2155⟩,(R u63 Z3140 63)⟩,⟨⟨Z486,(R (R Z4987 u48 48) u112 112),Z486,Z486⟩,⟨(R u90 (R u86 Z1531 86) 90),Z5846,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R (R Z2400 u102 102) u112 112),(R (R Z7495 u24 24) u88 88),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,Z3318⟩,⟨⟨Z683,Z5150,Z683,Z683⟩,⟨Z1822,Z6827,Z1822,Z1822⟩,⟨(R u113 Z2743 113),(R (R Z7565 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3864,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u86 Z1057 86),(R (R Z5469 u48 48) u112 112),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2031,Z7018,Z2031,Z2031⟩,⟨(R Z2991 u26 26),Z7745,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z340 79),Z4852,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1389 u95 95),(R (R Z5734 u48 48) u112 112),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R Z2188 u108 108),(R (R Z7309 u24 24) u88 88),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3195⟩,⟨⟨(R u79 Z545 79),Z5018,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R (R Z1628 u24 24) u31 31),Z6715,(R (R Z1628 u24 24) u31 31),(R (R Z1628 u24 24) u31 31)⟩,⟨(R u49 Z2543 49),(R (R Z7511 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3397⟩,⟨⟨Z715,(R (R Z5187 u48 48) u112 112),Z715,Z715⟩,⟨Z1857,Z6847,Z1857,Z1857⟩,⟨(R u86 Z2794 86),Z7635,(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3639⟩⟩,⟨⟨⟨Z176,(R Z4248 u84 84),Z176,Z176⟩,⟨(R (R Z1154 u24 24) u31 31),Z5606,(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨(R (R Z2078 u102 102) u112 112),Z7067,(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨(R u63 Z3037 63),Z7768,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z392,Z4887,Z392,Z392⟩,⟨(R u90 Z1423 90),(R Z5760 u102 102),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2327,(R (R Z7389 u44 44) u108 108),Z2327,Z2327⟩,Z3225⟩,⟨⟨(R Z591 u44 44),Z5056,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6738,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2632 113),(R (R Z7527 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3458⟩,⟨⟨(R u79 Z748 79),(R Z5245 u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1912,Z6879,Z1912,Z1912⟩,⟨(R u127 Z2850 127),Z7657,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3771,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z917,(R Z5275 u84 84),Z917,Z917⟩,⟨Z1937,Z6961,Z1937,Z1937⟩,⟨(R Z2909 u88 88),Z7689,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u65 Z233 65),Z4758,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 Z1315 90),Z5662,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2133,Z7107,Z2133,Z2133⟩,⟨Z3106,(R (R Z7833 u44 44) u108 108),Z3106,Z3106⟩⟩,⟨⟨(R u65 Z450 65),(R Z4929 u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1496 u95 95),(R (R (R Z5807 u48 48) u102 102) u112 112),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2366,(R (R Z7456 u44 44) u108 108),Z2366,Z2366⟩,(R u63 Z3268 63)⟩,⟨⟨(R u79 Z646 79),Z5131,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1798,(R (R Z6799 u24 24) u88 88),Z1798,Z1798⟩,⟨(R (R Z2699 u84 84) u114 114),(R (R (R (R Z7552 u24 24) u44 44) u88 88) u108 108),(R (R Z2699 u84 84) u114 114),(R (R Z2699 u84 84) u114 114)⟩,Z3539⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3831,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z990,(R (R (R Z5307 u48 48) u84 84) u112 112),Z990,Z990⟩,⟨Z2006,Z6997,Z2006,Z2006⟩,⟨(R u113 Z2956 113),Z7716,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z295 u66 66) u102 102),(R Z4804 u102 102),(R (R Z295 u66 66) u102 102),(R (R Z295 u66 66) u102 102)⟩,⟨(R u90 Z1337 90),Z5710,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2169,(R (R Z7153 u44 44) u108 108),Z2169,Z2169⟩,(R u127 Z3154 127)⟩,⟨⟨(R u90 Z495 90),Z4992,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u90 (R u86 Z1537 86) 90),Z5850,(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u49 Z2517 49),(R (R Z7499 u24 24) u88 88),(R u49 Z2517 49),(R u49 Z2517 49)⟩,Z3325⟩,⟨⟨Z691,(R Z5158 u102 102),Z691,Z691⟩,⟨Z1830,Z6832,Z1830,Z1830⟩,⟨Z2753,Z7578,Z2753,Z2753⟩,Z3613⟩⟩,⟨⟨⟨Z147,Z3874,Z147,Z147⟩,⟨(R u86 (R u82 Z1107 82) 86),(R (R Z5484 u48 48) u112 112),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z2037,(R (R Z7027 u44 44) u108 108),Z2037,Z2037⟩,⟨Z2997,Z7750,Z2997,Z2997⟩⟩,⟨⟨(R u79 Z346 79),Z4858,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1394,(R (R Z5743 u48 48) u112 112),Z1394,Z1394⟩,⟨Z2229,(R (R Z7314 u24 24) u88 88),Z2229,Z2229⟩,Z3201⟩,⟨⟨(R u79 Z556 79),(R (R (R Z5025 u48 48) u102 102) u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1645,Z6720,Z1645,Z1645⟩,⟨(R u49 Z2549 49),(R (R Z7515 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3415⟩,⟨⟨Z722,Z5192,Z722,Z722⟩,⟨(R Z1866 u108 108),Z6861,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u63 Z2811 63),Z7641,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3647⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4548,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨(R (R Z1177 u88 88) u95 95),Z5614,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R (R Z2082 u102 102) u112 112),Z7080,(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,⟨(R u127 Z3051 127),Z7799,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z401,(R (R Z4899 u48 48) u112 112),Z401,Z401⟩,⟨(R u90 Z1432 90),Z5771,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2331,(R (R Z7401 u24 24) u88 88),Z2331,Z2331⟩,Z3229⟩,⟨⟨Z603,(R Z5063 u84 84),Z603,Z603⟩,⟨Z1723,(R (R Z6774 u44 44) u108 108),Z1723,Z1723⟩,⟨(R u113 Z2636 113),(R (R Z7532 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3465⟩,⟨⟨(R u15 Z759 15),(R (R Z5249 u84 84) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1919 u102 102),(R (R Z6887 u24 24) u88 88),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2871,Z7665,Z2871,Z2871⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3797,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z960,(R (R (R (R Z5281 u48 48) u84 84) u102 102) u112 112),Z960,Z960⟩,⟨Z1941,(R (R Z6977 u44 44) u108 108),Z1941,Z1941⟩,⟨(R u49 Z2917 49),Z7694,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z244,Z4765,Z244,Z244⟩,⟨(R u90 (R u82 Z1322 82) 90),(R (R (R Z5676 u48 48) u102 102) u112 112),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2141,Z7117,Z2141,Z2141⟩,⟨(R Z3118 u108 108),(R (R Z7843 u44 44) u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z470,(R Z4934 u84 84),Z470,Z470⟩,⟨Z1503,(R Z5814 u102 102),Z1503,Z1503⟩,⟨Z2381,(R (R Z7480 u44 44) u108 108),Z2381,Z2381⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z657 79),Z5138,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1812,(R (R Z6804 u24 24) u88 88),Z1812,Z1812⟩,⟨(R u49 Z2707 49),(R (R (R (R Z7557 u24 24) u44 44) u88 88) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3847,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z995 u24 24),(R Z5312 u84 84),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2015,(R (R Z7004 u44 44) u108 108),Z2015,Z2015⟩,⟨Z2968,(R (R Z7725 u44 44) u108 108),Z2968,Z2968⟩⟩,⟨⟨(R u15 Z315 15),Z4838,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1366 u31 31),Z5716,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2179,(R (R Z7165 u44 44) u108 108),Z2179,Z2179⟩,(R u127 Z3165 127)⟩,⟨⟨(R u90 Z504 90),(R Z5003 u102 102),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u86 Z1541 86),(R (R Z5859 u48 48) u112 112),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2530 113),(R (R Z7503 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3366⟩,⟨⟨Z702,(R Z5163 u102 102),Z702,Z702⟩,⟨(R Z1843 u44 44),Z6836,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2767,(R (R Z7592 u44 44) u108 108),Z2767,Z2767⟩,Z3617⟩⟩,⟨⟨⟨Z159,Z3880,Z159,Z159⟩,⟨(R u86 Z1112 86),(R (R Z5504 u48 48) u112 112),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2046,Z7031,Z2046,Z2046⟩,⟨(R u90 Z3004 90),(R (R Z7759 u44 44) u108 108),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R Z376 u24 24),Z4865,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1402,Z5750,Z1402,Z1402⟩,⟨(R (R Z2238 u108 108) u111 111),(R (R Z7319 u24 24) u88 88),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,Z3211⟩,⟨⟨Z567,(R (R Z5032 u48 48) u112 112),Z567,Z567⟩,⟨(R Z1655 u95 95),Z6724,(R Z1655 u95 95),(R Z1655 u95 95)⟩,⟨(R u49 Z2606 49),(R (R Z7519 u24 24) u88 88),(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3432⟩,⟨⟨(R u15 Z731 15),(R Z5236 u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1870 u108 108),(R (R Z6869 u44 44) u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u63 Z2826 63),Z7645,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3660⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4584,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1235,(R Z5623 u102 102),Z1235,Z1235⟩,⟨Z2108,(R (R Z7085 u24 24) u88 88),Z2108,Z2108⟩,⟨(R u127 Z3062 127),(R (R Z7810 u44 44) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z405 u88 88),Z4910,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R Z1445 u84 84),(R (R Z5784 u48 48) u112 112),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R Z2343 u111 111),(R (R (R (R Z7406 u24 24) u44 44) u88 88) u108 108),(R Z2343 u111 111),(R Z2343 u111 111)⟩,(R u63 Z3241 63)⟩,⟨⟨(R Z613 u108 108),(R Z5070 u84 84),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1736,Z6783,Z1736,Z1736⟩,⟨Z2665,(R (R Z7539 u24 24) u88 88),Z2665,Z2665⟩,Z3503⟩,⟨⟨(R u15 Z764 15),(R Z5257 u84 84),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1925,Z6929,Z1925,Z1925⟩,⟨(R Z2884 u24 24),Z7670,(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3814,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R (R Z964 u81 81) u84 84),(R (R (R Z5288 u48 48) u84 84) u112 112),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z1945,Z6982,Z1945,Z1945⟩,⟨(R u49 Z2932 49),(R (R Z7700 u44 44) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z270 u22 22),(R Z4773 u84 84),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u90 Z1326 90),Z5692,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2145,Z7126,Z2145,Z2145⟩,⟨(R Z3122 u108 108),(R (R Z7848 u44 44) u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R Z482 u26 26),Z4980,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R Z5833 u48 48) u112 112),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R (R Z2396 u102 102) u112 112),(R (R Z7490 u24 24) u88 88),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,(R u127 Z3297 127)⟩,⟨⟨Z669,(R (R Z5144 u48 48) u112 112),Z669,Z669⟩,⟨Z1817,Z6819,Z1817,Z1817⟩,⟨(R u113 Z2732 113),(R (R Z7561 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3858,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1048 u22 22),(R (R Z5460 u48 48) u112 112),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2027 u111 111),Z7013,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R Z2987 u26 26),(R (R Z7736 u44 44) u108 108),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z328 79),Z4847,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1376,(R (R (R Z5721 u48 48) u102 102) u112 112),Z1376,Z1376⟩,⟨(R Z2184 u108 108),Z7172,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3182⟩,⟨⟨(R u15 Z531 15),Z5011,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u90 Z1545 90),(R (R Z5869 u48 48) u112 112),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2535 113),(R (R (R (R Z7507 u24 24) u44 44) u88 88) u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3378⟩,⟨⟨Z708,Z5176,Z708,Z708⟩,⟨Z1850,Z6842,Z1850,Z1850⟩,⟨(R Z2778 u22 22),(R (R Z7624 u44 44) u108 108),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3632⟩⟩,⟨⟨⟨Z164,(R Z4056 u84 84),Z164,Z164⟩,⟨(R u86 Z1122 86),Z5598,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2063,(R (R Z7054 u24 24) u88 88),Z2063,Z2063⟩,⟨(R u63 Z3023 63),Z7763,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z380,(R Z4873 u102 102),Z380,Z380⟩,⟨Z1412,(R Z5754 u102 102),Z1412,Z1412⟩,⟨Z2300,Z7356,Z2300,Z2300⟩,Z3220⟩,⟨⟨(R Z587 u44 44),(R (R Z5052 u48 48) u112 112),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6728,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2621 113),(R (R Z7523 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3439⟩,⟨⟨(R u79 Z742 79),(R Z5240 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1880,(R (R Z6875 u44 44) u108 108),Z1880,Z1880⟩,⟨(R u127 Z2841 127),Z7650,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4734 u84 84),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u90 Z1262 90),(R (R Z5648 u48 48) u112 112),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2115,(R (R (R (R Z7090 u24 24) u44 44) u88 88) u108 108),Z2115,Z2115⟩,⟨Z3075,Z7817,Z3075,Z3075⟩⟩,⟨⟨(R u1 Z426 1),Z4918,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1464,(R Z5793 u102 102),Z1464,Z1464⟩,⟨Z2348,(R (R Z7410 u24 24) u88 88),Z2348,Z2348⟩,(R u127 Z3250 127)⟩,⟨⟨(R Z617 u108 108),(R Z5093 u102 102),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R (R (R Z1763 u66 66) u102 102) u114 114),(R (R Z6788 u44 44) u108 108),(R (R (R Z1763 u66 66) u102 102) u114 114),(R (R (R Z1763 u66 66) u102 102) u114 114)⟩,⟨Z2671,(R (R Z7544 u24 24) u88 88),Z2671,Z2671⟩,Z3514⟩,⟨⟨(R u79 Z787 79),(R Z5261 u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1929,(R (R Z6949 u24 24) u88 88),Z1929,Z1929⟩,⟨Z2891,(R (R Z7679 u44 44) u108 108),Z2891,Z2891⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3765,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5268 u84 84) u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1934,(R (R Z6956 u24 24) u88 88),Z1934,Z1934⟩,⟨Z2906,Z7685,Z2906,Z2906⟩⟩,⟨⟨(R u65 Z226 65),(R Z4751 u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1271 90),(R (R Z5659 u48 48) u112 112),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2128,Z7097,Z2128,Z2128⟩,⟨(R Z3096 u44 44),(R (R Z7825 u44 44) u108 108),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4926 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1493,(R Z5800 u102 102),Z1493,Z1493⟩,⟨Z2357,(R (R Z7439 u44 44) u108 108),Z2357,Z2357⟩,Z3264⟩,⟨⟨(R u15 Z630 15),Z5125,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1788,(R (R Z6795 u24 24) u88 88),Z1788,Z1788⟩,⟨(R (R Z2695 u84 84) u114 114),(R (R Z7549 u24 24) u88 88),(R (R Z2695 u84 84) u114 114),(R (R Z2695 u84 84) u114 114)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3828,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z978,(R Z5297 u84 84),Z978,Z978⟩,⟨(R Z2001 u47 47),Z6993,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u113 Z2952 113),(R (R Z7713 u44 44) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u86 Z276 86),(R Z4781 u84 84),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u90 (R u82 Z1331 82) 90),Z5706,(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨Z2156,Z7136,Z2156,Z2156⟩,(R u127 Z3151 127)⟩,⟨⟨(R u90 Z488 90),Z4989,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1533 90),(R (R Z5847 u48 48) u112 112),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2510 49),(R (R (R (R Z7496 u24 24) u44 44) u88 88) u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3320⟩,⟨⟨Z688,(R (R Z5153 u48 48) u112 112),Z688,Z688⟩,⟨Z1824,Z6829,Z1824,Z1824⟩,⟨(R u113 Z2744 113),(R (R Z7566 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3598⟩⟩,⟨⟨⟨Z139,Z3866,Z139,Z139⟩,⟨(R u86 Z1058 86),Z5471,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2033,Z7019,Z2033,Z2033⟩,⟨Z2992,Z7746,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4855 u48 48) u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1390 u95 95),Z5736,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2189,(R (R Z7310 u24 24) u88 88),Z2189,Z2189⟩,Z3196⟩,⟨⟨(R u79 Z550 79),Z5019,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1629 u31 31),Z6716,(R Z1629 u31 31),(R Z1629 u31 31)⟩,⟨(R u49 Z2544 49),(R (R Z7512 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3399⟩,⟨⟨Z718,(R (R Z5188 u48 48) u112 112),Z718,Z718⟩,⟨Z1860,(R (R Z6851 u44 44) u108 108),Z1860,Z1860⟩,⟨(R (R Z2800 u102 102) u114 114),Z7636,(R (R Z2800 u102 102) u114 114),(R (R Z2800 u102 102) u114 114)⟩,Z3641⟩⟩,⟨⟨⟨Z185,(R (R Z4537 u48 48) u112 112),Z185,Z185⟩,⟨Z1167,Z5607,Z1167,Z1167⟩,⟨(R Z2079 u102 102),(R (R Z7068 u24 24) u88 88),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u127 Z3045 127),(R (R Z7777 u44 44) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z394,Z4888,Z394,Z394⟩,⟨(R u90 Z1424 90),(R (R Z5764 u48 48) u112 112),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2328,Z7395,Z2328,Z2328⟩,Z3226⟩,⟨⟨Z593,(R Z5060 u84 84),Z593,Z593⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6742,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2633 113),(R (R Z7528 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3462⟩,⟨⟨(R u79 Z751 79),(R Z5246 u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1913,Z6880,Z1913,Z1913⟩,⟨(R u127 Z2852 127),Z7660,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3773,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z922,(R Z5276 u84 84),Z922,Z922⟩,⟨Z1938,Z6972,Z1938,Z1938⟩,⟨(R Z2910 u88 88),Z7690,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4759 u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 (R u82 Z1316 82) 90),Z5670,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2134,Z7108,Z2134,Z2134⟩,⟨Z3108,(R (R Z7834 u44 44) u108 108),Z3108,Z3108⟩⟩,⟨⟨(R u65 Z452 65),(R Z4930 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1497 u95 95),(R (R (R Z5811 u48 48) u102 102) u112 112),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2367,Z7459,Z2367,Z2367⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z647 79),(R (R Z5134 u48 48) u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1799,(R (R (R (R Z6801 u24 24) u44 44) u88 88) u108 108),Z1799,Z1799⟩,⟨Z2700,(R (R Z7553 u24 24) u88 88),Z2700,Z2700⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3832,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z991 u18 18) u24 24),(R (R (R Z5308 u48 48) u84 84) u112 112),(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨Z2007,Z6998,Z2007,Z2007⟩,⟨(R u113 Z2958 113),Z7717,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4809 u48 48) u112 112),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1341,(R (R Z5713 u48 48) u112 112),Z1341,Z1341⟩,⟨Z2170,Z7157,Z2170,Z2170⟩,(R u127 Z3162 127)⟩,⟨⟨(R u90 Z497 90),(R (R Z4998 u48 48) u112 112),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u90 Z1538 90),Z5852,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2518 49),(R (R Z7500 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3326⟩,⟨⟨Z693,(R Z5160 u102 102),Z693,Z693⟩,⟨Z1831,Z6833,Z1831,Z1831⟩,⟨Z2756,Z7581,Z2756,Z2756⟩,Z3614⟩⟩,⟨⟨⟨Z150,Z3875,Z150,Z150⟩,⟨(R u86 (R u82 Z1108 82) 86),Z5492,(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2040,(R (R Z7028 u44 44) u108 108),Z2040,Z2040⟩,⟨(R u90 Z2998 90),Z7751,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z349,(R Z4859 u102 102),Z349,Z349⟩,⟨Z1399,(R (R Z5747 u48 48) u112 112),Z1399,Z1399⟩,⟨Z2230,(R (R (R (R Z7315 u24 24) u44 44) u88 88) u108 108),Z2230,Z2230⟩,Z3208⟩,⟨⟨(R u79 Z557 79),(R Z5026 u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1651,Z6721,Z1651,Z1651⟩,⟨Z2594,(R (R Z7516 u24 24) u88 88),Z2594,Z2594⟩,Z3417⟩,⟨⟨Z723,(R (R Z5213 u84 84) u102 102),Z723,Z723⟩,⟨Z1867,(R (R Z6864 u44 44) u108 108),Z1867,Z1867⟩,⟨(R u63 Z2814 63),Z7642,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3649⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z4564,(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,⟨(R (R Z1179 u88 88) u95 95),Z5615,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2084,(R (R Z7082 u24 24) u88 88),Z2084,Z2084⟩,⟨(R u127 Z3056 127),Z7801,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4900 u48 48) u112 112),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u90 Z1433 90),Z5772,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2338,(R (R Z7403 u24 24) u88 88),Z2338,Z2338⟩,(R u63 Z3233 63)⟩,⟨⟨Z605,(R (R Z5064 u84 84) u102 102),Z605,Z605⟩,⟨Z1733,Z6777,Z1733,Z1733⟩,⟨Z2645,(R (R (R (R Z7534 u24 24) u44 44) u88 88) u108 108),Z2645,Z2645⟩,Z3467⟩,⟨⟨(R u15 Z760 15),(R Z5251 u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1920 u102 102),(R (R Z6896 u44 44) u108 108),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2880,Z7667,Z2880,Z2880⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3799,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z961,(R (R Z5282 u84 84) u102 102),Z961,Z961⟩,⟨Z1942,Z6978,Z1942,Z1942⟩,⟨(R u49 Z2920 49),Z7695,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z247,Z4766,Z247,Z247⟩,⟨(R u90 (R u82 Z1323 82) 90),(R Z5677 u102 102),(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨Z2142,Z7118,Z2142,Z2142⟩,⟨Z3119,(R (R Z7844 u44 44) u108 108),Z3119,Z3119⟩⟩,⟨⟨Z472,(R Z4935 u84 84),Z472,Z472⟩,⟨Z1504,(R Z5816 u102 102),Z1504,Z1504⟩,⟨Z2384,Z7486,Z2384,Z2384⟩,(R u127 Z3292 127)⟩,⟨⟨(R u79 Z658 79),(R Z5139 u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1813,(R (R Z6805 u24 24) u88 88),Z1813,Z1813⟩,⟨(R u49 Z2719 49),(R (R (R (R Z7558 u24 24) u44 44) u88 88) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3848,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z996 u18 18) u24 24),(R (R Z5439 u48 48) u112 112),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨Z2016,Z7009,Z2016,Z2016⟩,⟨Z2977,(R (R Z7726 u44 44) u108 108),Z2977,Z2977⟩⟩,⟨⟨(R u15 Z317 15),Z4839,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1369,(R Z5717 u102 102),Z1369,Z1369⟩,⟨Z2180,(R (R Z7166 u44 44) u108 108),Z2180,Z2180⟩,(R u127 Z3166 127)⟩,⟨⟨(R Z507 u66 66),(R (R Z5008 u48 48) u112 112),(R Z507 u66 66),(R Z507 u66 66)⟩,⟨Z1542,(R (R Z5863 u48 48) u112 112),Z1542,Z1542⟩,⟨(R u113 Z2531 113),(R (R Z7504 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3372⟩,⟨⟨Z703,(R Z5164 u102 102),Z703,Z703⟩,⟨Z1845,Z6837,Z1845,Z1845⟩,⟨(R Z2775 u22 22),Z7595,(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3618⟩⟩,⟨⟨⟨Z160,Z3881,Z160,Z160⟩,⟨(R u86 (R u82 Z1119 82) 86),(R (R Z5505 u48 48) u112 112),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z2049,Z7032,Z2049,Z2049⟩,⟨(R u90 Z3007 90),(R (R Z7760 u44 44) u108 108),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R Z377 u24 24),Z4867,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1403,Z5751,Z1403,Z1403⟩,⟨(R (R Z2240 u108 108) u111 111),(R (R Z7338 u44 44) u108 108),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,Z3214⟩,⟨⟨Z573,(R (R Z5038 u48 48) u112 112),Z573,Z573⟩,⟨(R (R Z1656 u88 88) u95 95),Z6725,(R (R Z1656 u88 88) u95 95),(R (R Z1656 u88 88) u95 95)⟩,⟨(R u49 Z2607 49),(R (R Z7520 u24 24) u88 88),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3434⟩,⟨⟨(R u15 Z732 15),(R Z5237 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1871,Z6872,Z1871,Z1871⟩,⟨(R u127 Z2834 127),(R (R Z7647 u44 44) u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z4608 u48 48) u102 102) u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1257 u26 26),Z5636,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2110,(R (R Z7087 u24 24) u88 88),Z2110,Z2110⟩,⟨(R u127 Z3063 127),(R (R Z7811 u44 44) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z406,Z4911,Z406,Z406⟩,⟨Z1447,(R (R Z5785 u48 48) u112 112),Z1447,Z1447⟩,⟨(R Z2344 u111 111),(R (R Z7407 u24 24) u88 88),(R Z2344 u111 111),(R Z2344 u111 111)⟩,(R u63 (R (R Z3247 u31 31) u47 47) 63)⟩,⟨⟨(R Z614 u108 108),(R Z5071 u84 84),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1737,Z6785,Z1737,Z1737⟩,⟨Z2666,(R (R Z7540 u24 24) u88 88),Z2666,Z2666⟩,Z3505⟩,⟨⟨(R u15 Z766 15),(R Z5258 u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1926,(R (R Z6941 u44 44) u108 108),Z1926,Z1926⟩,⟨(R Z2885 u24 24),Z7671,(R Z2885 u24 24),(R Z2885 u24 24)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3817,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z965 u81 81) u84 84),(R Z5290 u84 84),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z1946,Z6985,Z1946,Z1946⟩,⟨(R u113 Z2940 113),Z7705,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z271 u22 22),(R (R Z4775 u84 84) u102 102),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R u90 Z1327 90),(R (R Z5694 u48 48) u112 112),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2146,Z7127,Z2146,Z2146⟩,⟨(R Z3123 u108 108),Z7850,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R Z483 u26 26),Z4981,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R (R Z1526 u22 22) u26 26),(R (R Z5834 u48 48) u112 112),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R Z2397 u112 112),(R (R Z7491 u24 24) u88 88),(R Z2397 u112 112),(R Z2397 u112 112)⟩,(R u127 Z3299 127)⟩,⟨⟨Z671,Z5145,Z671,Z671⟩,⟨Z1818,Z6820,Z1818,Z1818⟩,⟨(R u113 Z2733 113),(R (R Z7562 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3860,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u86 Z1051 86),Z5462,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R Z2028 u111 111),Z7014,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R Z2988 u26 26),Z7740,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u79 Z331 79),Z4848,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1382,(R Z5722 u102 102),Z1382,Z1382⟩,⟨(R Z2185 u108 108),Z7305,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3188⟩,⟨⟨(R u79 Z539 79),(R Z5012 u102 102),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u86 Z1546 86),(R (R Z5870 u48 48) u112 112),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2537 113),(R (R Z7508 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3380⟩,⟨⟨Z709,Z5177,Z709,Z709⟩,⟨Z1851,(R (R Z6843 u44 44) u108 108),Z1851,Z1851⟩,⟨(R Z2779 u22 22),(R (R Z7625 u44 44) u108 108),(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3633⟩⟩,⟨⟨⟨Z165,Z4080,Z165,Z165⟩,⟨(R (R u86 Z1126 86) u88 88),(R Z5599 u102 102),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2066,Z7058,Z2066,Z2066⟩,⟨(R u63 Z3024 63),Z7764,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z383,(R Z4874 u102 102),Z383,Z383⟩,⟨Z1413,(R (R (R Z5757 u48 48) u102 102) u112 112),Z1413,Z1413⟩,⟨(R Z2318 u47 47),Z7361,(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3222⟩,⟨⟨(R Z588 u44 44),(R (R Z5053 u48 48) u112 112),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6729,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2622 113),(R (R Z7524 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3451⟩,⟨⟨(R u79 Z743 79),(R Z5241 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1894,(R (R Z6876 u44 44) u108 108),Z1894,Z1894⟩,⟨(R u127 Z2846 127),Z7651,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4740,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u90 Z1264 90),(R (R Z5649 u48 48) u112 112),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2116,(R (R Z7091 u24 24) u88 88),Z2116,Z2116⟩,⟨Z3084,(R (R Z7818 u44 44) u108 108),Z3084,Z3084⟩⟩,⟨⟨(R u65 Z434 65),Z4919,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1465,(R Z5796 u102 102),Z1465,Z1465⟩,⟨Z2353,Z7421,Z2353,Z2353⟩,(R u127 Z3253 127)⟩,⟨⟨Z618,(R (R Z5098 u48 48) u112 112),Z618,Z618⟩,⟨Z1765,Z6789,Z1765,Z1765⟩,⟨Z2678,(R (R Z7545 u24 24) u88 88),Z2678,Z2678⟩,Z3515⟩,⟨⟨(R u79 Z789 79),(R (R (R Z5264 u48 48) u84 84) u112 112),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1930,(R (R Z6951 u24 24) u88 88),Z1930,Z1930⟩,⟨Z2896,(R (R Z7680 u44 44) u108 108),Z2896,Z2896⟩,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3767,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5270 u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1935,(R (R Z6957 u24 24) u88 88),Z1935,Z1935⟩,⟨(R Z2907 u88 88),Z7687,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u65 Z227 65),Z4756,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1277,Z5660,Z1277,Z1277⟩,⟨Z2130,Z7100,Z2130,Z2130⟩,⟨(R Z3097 u44 44),Z7828,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4927 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1494 u95 95),(R Z5801 u102 102),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2358,(R (R Z7448 u44 44) u108 108),Z2358,Z2358⟩,(R u63 Z3265 63)⟩,⟨⟨(R u15 Z634 15),Z5128,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1796,(R (R Z6796 u24 24) u88 88),Z1796,Z1796⟩,⟨(R (R Z2696 u84 84) u114 114),(R (R Z7550 u24 24) u88 88),(R (R Z2696 u84 84) u114 114),(R (R Z2696 u84 84) u114 114)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3829,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z979,(R (R (R Z5299 u48 48) u84 84) u112 112),Z979,Z979⟩,⟨(R Z2002 u47 47),Z6994,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u113 Z2953 113),Z7714,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4782 u84 84),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u90 (R u82 Z1332 82) 90),Z5707,(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨Z2167,Z7143,Z2167,Z2167⟩,(R u127 Z3152 127)⟩,⟨⟨Z489,Z4990,Z489,Z489⟩,⟨(R u86 Z1535 86),(R (R Z5848 u48 48) u112 112),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2511 49),(R (R Z7497 u24 24) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3323⟩,⟨⟨Z689,Z5155,Z689,Z689⟩,⟨Z1825,Z6830,Z1825,Z1825⟩,⟨(R u113 Z2745 113),Z7571,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3602⟩⟩,⟨⟨⟨Z141,Z3868,Z141,Z141⟩,⟨(R u86 Z1059 86),(R Z5474 u102 102),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2034,Z7020,Z2034,Z2034⟩,⟨Z2994,Z7747,Z2994,Z2994⟩⟩,⟨⟨(R u79 Z343 79),Z4856,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1392 u95 95),Z5737,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R (R Z2212 u44 44) u47 47),(R (R Z7311 u24 24) u88 88),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,Z3197⟩,⟨⟨(R u79 Z551 79),Z5020,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1630 u24 24) u31 31),(R (R Z6717 u24 24) u88 88),(R (R Z1630 u24 24) u31 31),(R (R Z1630 u24 24) u31 31)⟩,⟨(R u49 Z2546 49),(R (R Z7513 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3412⟩,⟨⟨Z720,(R (R Z5189 u48 48) u112 112),Z720,Z720⟩,⟨Z1863,Z6853,Z1863,Z1863⟩,⟨Z2806,(R (R Z7638 u44 44) u108 108),Z2806,Z2806⟩,Z3642⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),(R (R Z4539 u48 48) u112 112),(R (R Z188 u66 66) u84 84),(R (R Z188 u66 66) u84 84)⟩,⟨Z1168,(R Z5608 u102 102),Z1168,Z1168⟩,⟨(R (R Z2080 u102 102) u112 112),Z7072,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u127 Z3049 127),(R (R Z7788 u44 44) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z397,(R (R Z4890 u48 48) u112 112),Z397,Z397⟩,⟨Z1426,Z5766,Z1426,Z1426⟩,⟨Z2329,(R (R Z7399 u24 24) u88 88),Z2329,Z2329⟩,Z3227⟩,⟨⟨Z599,(R Z5061 u84 84),Z599,Z599⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6744,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2634 113),(R (R Z7529 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3463⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R Z5247 u84 84),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨Z1917,Z6881,Z1917,Z1917⟩,⟨Z2855,(R (R Z7662 u44 44) u108 108),Z2855,Z2855⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3774,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z937,(R (R Z5277 u84 84) u102 102),Z937,Z937⟩,⟨Z1939,Z6974,Z1939,Z1939⟩,⟨(R Z2911 u88 88),(R (R Z7692 u44 44) u108 108),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u65 Z238 65),Z4762,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u90 (R u82 Z1319 82) 90),Z5671,(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨Z2135,(R (R Z7113 u44 44) u108 108),Z2135,Z2135⟩,⟨Z3112,(R (R Z7835 u44 44) u108 108),Z3112,Z3112⟩⟩,⟨⟨Z455,(R Z4932 u84 84),Z455,Z455⟩,⟨(R Z1499 u95 95),(R (R (R Z5812 u48 48) u102 102) u112 112),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2368,(R (R Z7469 u44 44) u108 108),Z2368,Z2368⟩,(R u63 Z3271 63)⟩,⟨⟨(R u79 Z648 79),Z5135,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1800,(R (R Z6802 u24 24) u88 88),Z1800,Z1800⟩,⟨(R u49 Z2701 49),(R (R Z7554 u24 24) u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3842,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z992 u18 18) u24 24),(R (R (R Z5309 u48 48) u84 84) u112 112),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨Z2009,Z6999,Z2009,Z2009⟩,⟨Z2961,(R (R Z7723 u44 44) u108 108),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z308 15),Z4828,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1343,Z5714,Z1343,Z1343⟩,⟨Z2171,(R (R Z7158 u44 44) u108 108),Z2171,Z2171⟩,(R u127 Z3163 127)⟩,⟨⟨Z498,Z5001,Z498,Z498⟩,⟨(R u90 Z1539 90),(R (R Z5857 u48 48) u112 112),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2519 49),(R (R Z7501 u24 24) u88 88),(R u49 Z2519 49),(R u49 Z2519 49)⟩,Z3352⟩,⟨⟨Z694,(R (R (R Z5161 u48 48) u102 102) u112 112),Z694,Z694⟩,⟨Z1834,(R (R Z6834 u44 44) u108 108),Z1834,Z1834⟩,⟨Z2764,(R (R Z7583 u44 44) u108 108),Z2764,Z2764⟩,Z3615⟩⟩,⟨⟨⟨Z153,Z3878,Z153,Z153⟩,⟨(R u86 (R u82 Z1109 82) 86),(R (R Z5495 u48 48) u112 112),(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨Z2042,(R (R Z7029 u44 44) u108 108),Z2042,Z2042⟩,⟨(R u90 Z3001 90),Z7752,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z353,Z4861,Z353,Z353⟩,⟨Z1400,(R (R Z5748 u48 48) u112 112),Z1400,Z1400⟩,⟨(R (R Z2236 u108 108) u111 111),(R (R Z7316 u24 24) u88 88),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,Z3209⟩,⟨⟨Z562,(R Z5027 u102 102),Z562,Z562⟩,⟨(R (R Z1653 u88 88) u95 95),Z6722,(R (R Z1653 u88 88) u95 95),(R (R Z1653 u88 88) u95 95)⟩,⟨(R u49 Z2597 49),(R (R (R (R Z7517 u24 24) u44 44) u88 88) u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3418⟩,⟨⟨(R u15 Z727 15),(R (R (R Z5218 u48 48) u84 84) u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1868 u108 108),Z6866,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u63 Z2815 63),Z7643,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3652⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u84 84),(R (R Z4576 u48 48) u112 112),(R (R Z193 u66 66) u84 84),(R (R Z193 u66 66) u84 84)⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z5618 u102 102),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2086,(R (R Z7083 u24 24) u88 88),Z2086,Z2086⟩,⟨(R u127 Z3057 127),(R (R Z7803 u44 44) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4904 u84 84),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u90 Z1436 90),Z5781,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2339,(R (R Z7404 u24 24) u88 88),Z2339,Z2339⟩,(R u63 Z3234 63)⟩,⟨⟨Z608,(R Z5065 u84 84),Z608,Z608⟩,⟨Z1734,(R (R Z6779 u24 24) u88 88),Z1734,Z1734⟩,⟨Z2647,(R (R Z7535 u24 24) u88 88),Z2647,Z2647⟩,Z3498⟩,⟨⟨(R u15 Z761 15),(R (R (R Z5254 u48 48) u84 84) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1922 u102 102),Z6920,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2882 u24 24),(R (R Z7668 u44 44) u108 108),(R Z2882 u24 24),(R Z2882 u24 24)⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3810,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z962,(R (R Z5283 u84 84) u102 102),Z962,Z962⟩,⟨Z1943,Z6979,Z1943,Z1943⟩,⟨(R u49 Z2921 49),Z7696,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z262,Z4767,Z262,Z262⟩,⟨(R u90 Z1324 90),(R Z5678 u102 102),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2143,Z7121,Z2143,Z2143⟩,⟨(R Z3120 u108 108),(R (R Z7845 u44 44) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4936 u84 84),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1510,(R (R Z5819 u48 48) u112 112),Z1510,Z1510⟩,⟨Z2393,Z7488,Z2393,Z2393⟩,(R u127 Z3294 127)⟩,⟨⟨(R u79 Z659 79),Z5140,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1814,Z6807,Z1814,Z1814⟩,⟨(R u113 Z2727 113),(R (R (R (R Z7559 u24 24) u44 44) u88 88) u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3561⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3849,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1023,Z5452,Z1023,Z1023⟩,⟨(R Z2024 u111 111),(R (R Z7011 u44 44) u108 108),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2979,Z7728,Z2979,Z2979⟩⟩,⟨⟨(R u15 Z318 15),Z4842,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1370,(R Z5718 u102 102),Z1370,Z1370⟩,⟨Z2182,Z7167,Z2182,Z2182⟩,Z3175⟩,⟨⟨(R u15 Z518 15),Z5009,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u90 (R u86 Z1543 86) 90),(R (R Z5864 u48 48) u112 112),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u113 Z2532 113),(R (R Z7505 u24 24) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3375⟩,⟨⟨Z704,(R (R Z5168 u48 48) u112 112),Z704,Z704⟩,⟨Z1847,Z6838,Z1847,Z1847⟩,⟨(R Z2776 u22 22),(R (R Z7613 u44 44) u108 108),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3619⟩⟩,⟨⟨⟨Z161,Z3882,Z161,Z161⟩,⟨(R u86 (R u82 Z1120 82) 86),Z5587,(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨Z2053,Z7034,Z2053,Z2053⟩,⟨(R u90 Z3010 90),(R (R Z7761 u44 44) u108 108),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4869 u102 102),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1404,Z5752,Z1404,Z1404⟩,⟨(R Z2241 u111 111),Z7343,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3215⟩,⟨⟨Z579,Z5040,Z579,Z579⟩,⟨(R (R Z1657 u88 88) u95 95),(R (R Z6726 u44 44) u108 108),(R (R Z1657 u88 88) u95 95),(R (R Z1657 u88 88) u95 95)⟩,⟨(R u49 Z2608 49),(R (R Z7521 u24 24) u88 88),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3436⟩,⟨⟨(R u15 Z735 15),(R (R Z5238 u84 84) u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1873,Z6873,Z1873,Z1873⟩,⟨(R u127 Z2837 127),Z7648,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4712 u48 48) u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1259 u26 26),(R (R Z5639 u48 48) u112 112),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2112,(R (R Z7088 u24 24) u88 88),Z2112,Z2112⟩,⟨Z3068,Z7812,Z3068,Z3068⟩⟩,⟨⟨(R u1 Z414 1),(R Z4912 u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1452,Z5786,Z1452,Z1452⟩,⟨(R Z2345 u111 111),(R (R Z7408 u24 24) u88 88),(R Z2345 u111 111),(R Z2345 u111 111)⟩,(R u127 Z3248 127)⟩,⟨⟨(R Z615 u108 108),(R Z5072 u84 84),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R (R Z1759 u102 102) u114 114),Z6786,(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,⟨Z2667,(R (R (R (R Z7541 u24 24) u44 44) u88 88) u108 108),Z2667,Z2667⟩,Z3510⟩,⟨⟨(R u79 Z785 79),(R (R Z5259 u84 84) u102 102),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1927,(R (R Z6947 u24 24) u88 88),Z1927,Z1927⟩,⟨Z2886,(R (R Z7673 u44 44) u108 108),Z2886,Z2886⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3823,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z966 u81 81) u84 84),(R (R (R Z5294 u48 48) u84 84) u112 112),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z1977,(R (R Z6987 u44 44) u108 108),Z1977,Z1977⟩,⟨(R u113 Z2943 113),(R (R Z7707 u44 44) u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z272 u22 22),(R Z4776 u84 84),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R (R Z5702 u48 48) u112 112),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2153,(R (R Z7132 u44 44) u108 108),Z2153,Z2153⟩,⟨(R u63 Z3127 63),Z7852,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4982 u102 102),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u86 Z1528 86),(R (R Z5843 u48 48) u112 112),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R (R Z2398 u102 102) u112 112),(R (R Z7493 u24 24) u88 88),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,(R Z3316 u112 112)⟩,⟨⟨Z676,Z5146,Z676,Z676⟩,⟨Z1819,(R (R Z6824 u44 44) u108 108),Z1819,Z1819⟩,⟨(R u113 Z2738 113),(R (R Z7563 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3861,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u86 Z1052 86),(R Z5464 u102 102),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z2029 u111 111),Z7015,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R Z2989 u26 26),Z7741,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z334 79),Z4849,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1387,(R Z5723 u102 102),Z1387,Z1387⟩,⟨(R Z2186 u108 108),(R (R Z7307 u24 24) u88 88),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3190⟩,⟨⟨(R u79 Z543 79),Z5014,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1606,(R (R Z5871 u48 48) u112 112),Z1606,Z1606⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R Z7509 u24 24) u88 88),(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,Z3392⟩,⟨⟨Z710,(R (R Z5179 u48 48) u112 112),Z710,Z710⟩,⟨Z1854,Z6844,Z1854,Z1854⟩,⟨(R u86 Z2783 86),Z7632,(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3635⟩⟩,⟨⟨⟨Z172,Z4116,Z172,Z172⟩,⟨Z1129,Z5601,Z1129,Z1129⟩,⟨Z2075,Z7062,Z2075,Z2075⟩,⟨(R u63 Z3025 63),Z7766,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z386,(R (R Z4879 u48 48) u112 112),Z386,Z386⟩,⟨Z1414,(R Z5758 u102 102),Z1414,Z1414⟩,⟨(R Z2319 u47 47),Z7363,(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3223⟩,⟨⟨(R Z589 u44 44),Z5054,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6734 u24 24) u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2623 113),(R (R Z7525 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3454⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5243 u48 48) u84 84) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1896,(R (R Z6877 u44 44) u108 108),Z1896,Z1896⟩,⟨(R u127 Z2847 127),Z7653,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3679⟩⟩,⟨⟨⟨Z218,Z4741,Z218,Z218⟩,⟨(R u90 Z1265 90),Z5652,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2119,(R (R Z7092 u24 24) u88 88),Z2119,Z2119⟩,⟨Z3086,Z7819,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z437 65),Z4920,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1470 u31 31),(R Z5797 u102 102),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2354,Z7427,Z2354,Z2354⟩,(R u127 Z3254 127)⟩,⟨⟨(R u15 Z620 15),Z5116,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1770,Z6791,Z1770,Z1770⟩,⟨Z2679,(R (R Z7546 u24 24) u88 88),Z2679,Z2679⟩,Z3517⟩,⟨⟨(R u79 Z790 79),(R Z5265 u84 84),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1931,(R (R Z6952 u24 24) u88 88),Z1931,Z1931⟩,⟨Z2897,(R (R Z7681 u44 44) u108 108),Z2897,Z2897⟩,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3769,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5273 u48 48) u84 84) u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1936,(R (R Z6958 u24 24) u88 88),Z1936,Z1936⟩,⟨(R Z2908 u88 88),Z7688,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u65 Z232 65),Z4757,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1287 u81 81),Z5661,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2131,Z7105,Z2131,Z2131⟩,⟨Z3099,Z7830,Z3099,Z3099⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4928 u84 84) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1495 u95 95),(R (R (R Z5803 u48 48) u102 102) u112 112),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2365,Z7451,Z2365,Z2365⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z645 79),(R Z5129 u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1797,(R (R Z6798 u24 24) u88 88),Z1797,Z1797⟩,⟨(R (R Z2697 u84 84) u114 114),(R (R Z7551 u24 24) u88 88),(R (R Z2697 u84 84) u114 114),(R (R Z2697 u84 84) u114 114)⟩,Z3536⟩⟩,⟨⟨⟨Z88,Z3830,Z88,Z88⟩,⟨Z980,(R (R (R Z5303 u48 48) u84 84) u112 112),Z980,Z980⟩,⟨Z2004,(R (R Z6996 u44 44) u108 108),Z2004,Z2004⟩,⟨(R u113 Z2955 113),Z7715,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u86 Z287 86),(R Z4783 u84 84),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u90 (R u82 Z1334 82) 90),(R Z5708 u102 102),(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨Z2168,(R (R Z7147 u44 44) u108 108),Z2168,Z2168⟩,(R u127 Z3153 127)⟩,⟨⟨(R u90 Z491 90),Z4991,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1536,(R (R Z5849 u48 48) u112 112),Z1536,Z1536⟩,⟨(R u49 Z2514 49),(R (R Z7498 u24 24) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3324⟩,⟨⟨Z690,Z5156,Z690,Z690⟩,⟨Z1828,Z6831,Z1828,Z1828⟩,⟨Z2750,(R (R Z7573 u44 44) u108 108),Z2750,Z2750⟩,Z3604⟩⟩,⟨⟨⟨Z146,Z3873,Z146,Z146⟩,⟨(R Z1075 u81 81),(R (R (R Z5477 u48 48) u102 102) u112 112),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2036,(R (R Z7022 u44 44) u108 108),Z2036,Z2036⟩,⟨(R u90 Z2995 90),(R (R Z7749 u44 44) u108 108),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u79 Z344 79),Z4857,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1393 u95 95),(R (R Z5739 u48 48) u112 112),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R (R Z2214 u44 44) u47 47),(R (R Z7313 u24 24) u88 88),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,Z3200⟩,⟨⟨(R u79 Z555 79),(R Z5022 u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1631 u24 24) u31 31),Z6719,(R (R Z1631 u24 24) u31 31),(R (R Z1631 u24 24) u31 31)⟩,⟨(R u49 Z2547 49),(R (R Z7514 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3413⟩,⟨⟨Z721,Z5191,Z721,Z721⟩,⟨(R Z1865 u108 108),(R (R Z6858 u44 44) u108 108),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u63 Z2808 63),Z7639,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3644⟩⟩,⟨⟨⟨(R Z189 u66 66),(R (R Z4540 u48 48) u112 112),(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R (R Z1176 u88 88) u95 95),Z5610,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R Z2081 u112 112),Z7075,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u127 Z3050 127),(R (R Z7798 u44 44) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4898 u48 48) u112 112),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1430,(R (R Z5770 u48 48) u112 112),Z1430,Z1430⟩,⟨Z2330,(R (R Z7400 u24 24) u88 88),Z2330,Z2330⟩,Z3228⟩,⟨⟨Z602,(R Z5062 u84 84),Z602,Z602⟩,⟨Z1712,Z6747,Z1712,Z1712⟩,⟨(R u113 Z2635 113),(R (R Z7530 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3464⟩,⟨⟨Z758,(R Z5248 u84 84),Z758,Z758⟩,⟨(R Z1918 u102 102),Z6883,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2859,Z7663,Z2859,Z2859⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3794,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z941,(R (R Z5278 u84 84) u102 102),Z941,Z941⟩,⟨Z1940,Z6975,Z1940,Z1940⟩,⟨Z2912,Z7693,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4764 u48 48) u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1320 90),(R Z5673 u102 102),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2136,Z7114,Z2136,Z2136⟩,⟨Z3115,(R (R Z7836 u44 44) u108 108),Z3115,Z3115⟩⟩,⟨⟨Z459,(R (R (R Z4933 u48 48) u84 84) u112 112),Z459,Z459⟩,⟨Z1500,(R (R (R Z5813 u48 48) u102 102) u112 112),Z1500,Z1500⟩,⟨Z2380,Z7470,Z2380,Z2380⟩,(R u63 Z3273 63)⟩,⟨⟨(R u79 Z656 79),Z5136,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1801,(R (R Z6803 u24 24) u88 88),Z1801,Z1801⟩,⟨(R u49 Z2706 49),(R (R Z7556 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3557⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3845,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z993 u18 18) u24 24),(R Z5310 u84 84),(R (R Z993 u18 18) u24 24),(R (R Z993 u18 18) u24 24)⟩,⟨Z2010,Z7000,Z2010,Z2010⟩,⟨Z2965,(R (R Z7724 u44 44) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z309 15),Z4836,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1362 u31 31),Z5715,(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨Z2172,(R (R Z7164 u44 44) u108 108),Z2172,Z2172⟩,(R u127 Z3164 127)⟩,⟨⟨(R u90 Z501 90),Z5002,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u86 Z1540 86),(R (R Z5858 u48 48) u112 112),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u49 Z2524 49),(R (R Z7502 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3357⟩,⟨⟨Z695,(R Z5162 u102 102),Z695,Z695⟩,⟨Z1837,Z6835,Z1837,Z1837⟩,⟨Z2765,Z7586,Z2765,Z2765⟩,Z3616⟩⟩,⟨⟨⟨Z158,Z3879,Z158,Z158⟩,⟨(R u86 Z1110 86),(R (R Z5503 u48 48) u112 112),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2043,(R (R Z7030 u44 44) u108 108),Z2043,Z2043⟩,⟨Z3003,(R (R Z7754 u44 44) u108 108),Z3003,Z3003⟩⟩,⟨⟨Z366,(R (R Z4864 u48 48) u112 112),Z366,Z366⟩,⟨Z1401,(R (R Z5749 u48 48) u112 112),Z1401,Z1401⟩,⟨(R (R Z2237 u108 108) u111 111),(R (R Z7317 u24 24) u88 88),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,Z3210⟩,⟨⟨Z565,(R Z5028 u102 102),Z565,Z565⟩,⟨(R (R Z1654 u88 88) u95 95),Z6723,(R (R Z1654 u88 88) u95 95),(R (R Z1654 u88 88) u95 95)⟩,⟨(R u49 Z2598 49),(R (R Z7518 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3420⟩,⟨⟨(R u15 Z728 15),(R Z5220 u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1869 u108 108),Z6867,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u63 Z2820 63),Z7644,(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3654⟩⟩,⟨⟨⟨Z194,Z4580,Z194,Z194⟩,⟨(R Z1181 u95 95),(R (R (R Z5621 u48 48) u102 102) u112 112),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2107,(R (R Z7084 u24 24) u88 88),Z2107,Z2107⟩,⟨(R u127 Z3061 127),(R (R Z7809 u44 44) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z404 u88 88),Z4909,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1439,(R (R Z5783 u48 48) u112 112),Z1439,Z1439⟩,⟨(R Z2342 u111 111),(R (R Z7405 u24 24) u88 88),(R Z2342 u111 111),(R Z2342 u111 111)⟩,(R u63 Z3238 63)⟩,⟨⟨Z612,(R (R (R Z5069 u48 48) u84 84) u112 112),Z612,Z612⟩,⟨Z1735,Z6782,Z1735,Z1735⟩,⟨Z2664,(R (R Z7536 u24 24) u88 88),Z2664,Z2664⟩,Z3500⟩,⟨⟨(R u15 Z763 15),(R Z5256 u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1923,(R (R Z6927 u44 44) u108 108),Z1923,Z1923⟩,⟨(R Z2883 u24 24),Z7669,(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3813,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z963,(R (R Z5284 u84 84) u102 102),Z963,Z963⟩,⟨Z1944,Z6980,Z1944,Z1944⟩,⟨(R u49 Z2927 49),Z7698,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4771 u84 84),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u90 (R u82 Z1325 82) 90),(R Z5679 u102 102),(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,⟨Z2144,(R (R Z7123 u44 44) u108 108),Z2144,Z2144⟩,⟨(R Z3121 u108 108),(R (R Z7847 u44 44) u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z481,(R (R Z4962 u48 48) u112 112),Z481,Z481⟩,⟨Z1516,(R (R Z5832 u48 48) u112 112),Z1516,Z1516⟩,⟨(R (R Z2395 u102 102) u112 112),(R (R Z7489 u24 24) u88 88),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 Z660 79),Z5141,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1815,Z6808,Z1815,Z1815⟩,⟨(R u113 Z2731 113),(R (R (R (R Z7560 u24 24) u44 44) u88 88) u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3854,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1046 u22 22),(R Z5455 u102 102),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2025 u111 111),Z7012,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2986,Z7732,Z2986,Z2986⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4845 u48 48) u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1375,(R Z5719 u102 102),Z1375,Z1375⟩,⟨(R Z2183 u108 108),Z7171,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3177⟩,⟨⟨(R u15 Z519 15),Z5010,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u90 (R u86 Z1544 86) 90),(R (R Z5865 u48 48) u112 112),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u113 Z2534 113),(R (R Z7506 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3376⟩,⟨⟨Z706,(R (R Z5174 u48 48) u112 112),Z706,Z706⟩,⟨Z1848,Z6840,Z1848,Z1848⟩,⟨(R Z2777 u22 22),Z7614,(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3620⟩⟩,⟨⟨⟨Z163,Z3885,Z163,Z163⟩,⟨(R u86 (R u82 Z1121 82) 86),Z5596,(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨Z2062,Z7036,Z2062,Z2062⟩,⟨(R Z3012 u114 114),(R (R Z7762 u44 44) u108 108),(R Z3012 u114 114),(R Z3012 u114 114)⟩⟩,⟨⟨(R Z379 u24 24),(R (R (R Z4872 u48 48) u102 102) u112 112),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1411,(R Z5753 u102 102),Z1411,Z1411⟩,⟨Z2295,(R (R Z7348 u44 44) u108 108),Z2295,Z2295⟩,Z3217⟩,⟨⟨Z582,(R (R Z5051 u48 48) u112 112),Z582,Z582⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6727,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2610 49),(R (R Z7522 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3437⟩,⟨⟨(R (R (R u15 Z741 15) u31 31) u47 47),(R Z5239 u84 84),(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,⟨Z1874,(R (R Z6874 u44 44) u108 108),Z1874,Z1874⟩,⟨(R u127 Z2840 127),Z7649,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4733,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1260 u26 26),(R (R Z5647 u48 48) u112 112),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2113,(R (R Z7089 u24 24) u88 88),Z2113,Z2113⟩,⟨Z3071,Z7815,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4917 u48 48) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1454,(R (R (R Z5792 u48 48) u102 102) u112 112),Z1454,Z1454⟩,⟨(R Z2347 u111 111),(R (R Z7409 u24 24) u88 88),(R Z2347 u111 111),(R Z2347 u111 111)⟩,(R u127 Z3249 127)⟩,⟨⟨(R Z616 u108 108),Z5091,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R (R (R Z1761 u66 66) u102 102) u114 114),Z6787,(R (R (R Z1761 u66 66) u102 102) u114 114),(R (R (R Z1761 u66 66) u102 102) u114 114)⟩,⟨Z2670,(R (R Z7542 u24 24) u88 88),Z2670,Z2670⟩,Z3512⟩,⟨⟨(R u79 Z786 79),(R Z5260 u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1928,(R (R Z6948 u24 24) u88 88),Z1928,Z1928⟩,⟨Z2888,(R (R Z7678 u44 44) u108 108),Z2888,Z2888⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3826,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z967 u81 81) u84 84),(R Z5295 u84 84),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z1978,Z6988,Z1978,Z1978⟩,⟨(R u113 Z2946 113),Z7708,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z273 u22 22),(R Z4779 u84 84),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R u90 (R u82 Z1329 82) 90),(R (R Z5703 u48 48) u112 112),(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,⟨Z2154,Z7134,Z2154,Z2154⟩,(R u63 Z3128 63)⟩,⟨⟨(R Z485 u26 26),Z4984,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1530,Z5845,Z1530,Z1530⟩,⟨(R Z2399 u102 102),(R (R Z7494 u24 24) u88 88),(R Z2399 u102 102),(R Z2399 u102 102)⟩,Z3317⟩,⟨⟨Z677,(R Z5148 u102 102),Z677,Z677⟩,⟨Z1821,Z6826,Z1821,Z1821⟩,⟨(R u113 Z2739 113),(R (R Z7564 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3863,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u86 Z1053 86),Z5466,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2030,(R (R Z7017 u44 44) u108 108),Z2030,Z2030⟩,⟨(R Z2990 u26 26),(R (R Z7743 u44 44) u108 108),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4850 u102 102),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1388 u95 95),(R (R Z5728 u48 48) u112 112),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2187,(R (R Z7308 u24 24) u88 88),Z2187,Z2187⟩,Z3194⟩,⟨⟨(R u79 Z544 79),(R (R Z5017 u48 48) u112 112),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R (R Z1627 u24 24) u31 31),Z6713,(R (R Z1627 u24 24) u31 31),(R (R Z1627 u24 24) u31 31)⟩,⟨(R u49 Z2542 49),(R (R Z7510 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3395⟩,⟨⟨Z712,(R (R Z5183 u48 48) u112 112),Z712,Z712⟩,⟨Z1856,Z6846,Z1856,Z1856⟩,⟨(R u86 Z2788 86),Z7633,(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3637⟩⟩,⟨⟨⟨Z174,(R Z4212 u84 84),Z174,Z174⟩,⟨(R (R Z1153 u24 24) u31 31),(R (R Z5604 u48 48) u112 112),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨(R (R Z2077 u102 102) u112 112),Z7066,(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,⟨(R u63 Z3036 63),Z7767,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z390,(R (R Z4885 u48 48) u112 112),Z390,Z390⟩,⟨(R u90 Z1421 90),(R Z5759 u102 102),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2326,Z7387,Z2326,Z2326⟩,Z3224⟩,⟨⟨(R Z590 u44 44),Z5055,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6737,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2624 113),(R (R (R (R Z7526 u24 24) u44 44) u88 88) u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3456⟩,⟨⟨(R u79 Z747 79),(R Z5244 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1911,Z6878,Z1911,Z1911⟩,⟨(R u127 Z2849 127),(R (R Z7655 u44 44) u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4747 u48 48) u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1267 90),Z5653,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2121,(R (R Z7093 u24 24) u88 88),Z2121,Z2121⟩,⟨(R Z3092 u44 44),(R (R Z7823 u44 44) u108 108),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4924 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1471 u31 31),(R (R (R Z5798 u48 48) u102 102) u112 112),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2355,(R (R Z7429 u44 44) u108 108),Z2355,Z2355⟩,(R u127 Z3257 127)⟩,⟨⟨(R u15 Z621 15),(R Z5118 u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1773,(R (R Z6793 u24 24) u88 88),Z1773,Z1773⟩,⟨Z2681,(R (R (R (R Z7547 u24 24) u44 44) u88 88) u108 108),Z2681,Z2681⟩,Z3521⟩,⟨⟨(R u79 Z792 79),(R Z5266 u84 84),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1932,(R (R (R (R Z6954 u24 24) u44 44) u88 88) u108 108),Z1932,Z1932⟩,⟨Z2899,Z7683,Z2899,Z2899⟩,Z3756⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32045 ok32045)
