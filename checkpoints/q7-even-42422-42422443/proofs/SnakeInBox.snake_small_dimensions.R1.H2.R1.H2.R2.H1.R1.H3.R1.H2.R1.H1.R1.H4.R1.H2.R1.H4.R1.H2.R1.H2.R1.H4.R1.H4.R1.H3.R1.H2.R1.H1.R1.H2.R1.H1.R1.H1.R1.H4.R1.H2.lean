import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s27387 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277107) (lf 57349) (lf 57349)) (node (lf 6936696433977169445004) (lf 1008889885857513496) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 118211393151111) (lf 927847083871420480) (lf 118211393151111) (lf 118211393151111)) (node (lf 128108474212521) (lf 8707755008982864412714) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 79791760605864921497911300) (lf 3408241) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 100617059377319) (lf 8265006121918684200988) (lf 100617059377319) (lf 100617059377319)) (node (lf 794703) (lf 7305541231908302716936) (lf 794703) (lf 794703)) (node (lf 16846315699) (lf 111063828348996) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892722831) (lf 107213658357800) (lf 13892722831) (lf 13892722831)) (node (lf 1071952929991475342) (lf 8265069178910537269288) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 118211661586583) (lf 81373255860236) (lf 118211661586583) (lf 118211661586583)) (lf 16980599027)) (node (node (lf 5838921751) (lf 123156241973344) (lf 5838921751) (lf 5838921751)) (node (lf 138001394393259) (lf 7822239238048180518958) (lf 138001394393259) (lf 138001394393259)) (node (lf 1892581) (lf 6936723459416915230756) (lf 1892581) (lf 1892581)) (lf 8658034785))) (node (node (node (lf 1204363) (lf 3408193) (lf 1204363) (lf 1204363)) (node (lf 1269911) (lf 927825093638864920) (lf 1269911) (lf 1269911)) (node (lf 110514274869385) (lf 8043708267617806041160) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943819) (lf 120958896275516) (lf 16040943819) (lf 16040943819))) (node (node (lf 110512261177481) (lf 3219847) (lf 110512261177481) (lf 110512261177481)) (node (lf 11342766217) (lf 8043735265026314502172) (lf 11342766217) (lf 11342766217)) (node (lf 7583899665) (lf 8707601867903835865096) (lf 7583899665) (lf 7583899665)) (node (lf 139104933028053) (lf 129756465823826) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 79724123619464) (lf 113260637044780) (lf 79724123619464) (lf 79724123619464)) (node (lf 2007219) (lf 9298167911833444024360) (lf 2007219) (lf 2007219)) (node (lf 1126020867820241050) (lf 1146892) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 68727329235005)) (node (node (lf 1261025489527685128) (lf 756683909751963664) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 68723839311901) (lf 9150593962542034059310) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876069) (lf 134151425392676) (lf 1876069) (lf 1876069)) (lf 3260675))) (node (node (node (lf 11074084997) (lf 3490125) (lf 11074084997) (lf 11074084997)) (node (lf 10805813393) (lf 8043537106642709839900) (lf 10805813393) (lf 10805813393)) (node (lf 1053955576127045770) (lf 1135017065582559304) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 138554371817700) (lf 120959835799626) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 13624254603) (lf 102265520676922) (lf 13624254603) (lf 13624254603)) (node (lf 1053937981793255562) (lf 864783491727196200) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8929188018558074372242) (lf 120955406614536) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 7986667575)) (node (node (lf 12013756563) (lf 900819985864507427) (lf 12013756563) (lf 12013756563)) (node (lf 1396180759362191382) (lf 900825483422728236) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 8389402717) (lf 129751768203276) (lf 8389402717) (lf 8389402717)) (lf 141304224653501)) (node (node (lf 14698127515) (lf 9150449830861283524624) (lf 14698127515) (lf 14698127515)) (node (lf 1441222253865304096) (lf 7822284280641524072506) (lf 1441222253865304096) (lf 1441222253865304096)) (node (lf 15906676933) (lf 9003074047650059616292) (lf 15906676933) (lf 15906676933)) (lf 3375389))) (node (node (node (lf 11208351879) (lf 3408225) (lf 11208351879) (lf 11208351879)) (node (lf 1400995) (lf 7379481341585722294300) (lf 1400995) (lf 1400995)) (node (lf 892941) (lf 8265123247394833252438) (lf 892941) (lf 892941)) (node (lf 1076488969238724782) (lf 134155988795496) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 702640716170477700) (lf 756694357796782104) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 25841409253391) (lf 8264979106917989695528) (lf 25841409253391) (lf 25841409253391)) (node (lf 121510330785941) (lf 108860778528776) (lf 121510330785941) (lf 121510330785941)) (lf 1693423836756623464)) (node (node (lf 117108525670547) (lf 109958679560227) (lf 117108525670547) (lf 117108525670547)) (node (lf 1581225) (lf 1008919572671741996) (lf 1581225) (lf 1581225)) (node (lf 139103053717661) (lf 1212436) (lf 139103053717661) (lf 139103053717661)) (lf 1007727)) (node (node (lf 85837127537679366701088780) (lf 1134986279256981520) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 125907571875973) (lf 8265123232001670463546) (lf 125907571875973) (lf 125907571875973)) (node (lf 16577781959) (lf 108862791794726) (lf 16577781959) (lf 16577781959)) (lf 3211559)))) (node (node (node (node (lf 155655) (lf 3424567) (lf 155655) (lf 155655)) (node (lf 8117414155484147122316) (lf 7379535382582227583000) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8486466157489704943750) (lf 954868681635692608) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1049465172316979368) (lf 8707908131370195288106) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 84122371432583) (lf 3539313) (lf 84122371432583) (lf 84122371432583)) (node (lf 6715398561535624495238) (lf 7600959364060951412764) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7583948873) (lf 8117197971152999383048) (lf 7583948873) (lf 7583948873)) (node (lf 68727597867123) (lf 120959433146436) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13892706439) (lf 954855490918711336) (lf 13892706439) (lf 13892706439)) (node (lf 11289920813158002606098) (lf 8265096200508301541416) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 135254360244374) (lf 90169349013516) (lf 135254360244374) (lf 135254360244374)) (lf 16846315739)) (node (node (lf 14429659287) (lf 684626311150501904) (lf 14429659287) (lf 14429659287)) (node (lf 1126003273486450842) (lf 8265006131814288850990) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1876131) (lf 93469494558756) (lf 1876131) (lf 1876131)) (lf 8657838145))) (node (node (node (lf 7158066364012550996100) (lf 3522881) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1318945) (lf 954846691403137048) (lf 1318945) (lf 1318945)) (node (lf 110514207752328) (lf 9298086864632337252424) (lf 110514207752328) (lf 110514207752328)) (node (lf 15772246187) (lf 108864805060676) (lf 15772246187) (lf 15772246187))) (node (node (lf 7379454313395251101828) (lf 3441021) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 15637749897) (lf 9298113862040845713436) (lf 15637749897) (lf 15637749897)) (node (lf 63228026216531) (lf 7231889363602151653384) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712114389) (lf 134155183489116) (lf 16712114389) (lf 16712114389))) (node (node (lf 1204243) (lf 7516553251) (lf 1204243) (lf 1204243)) (node (lf 2007229) (lf 864791188308672556) (lf 2007229) (lf 2007229)) (node (lf 6510321755) (lf 134149814779916) (lf 6510321755) (lf 6510321755)) (lf 114852675792889672658288700)) (node (node (lf 10805780617) (lf 864770297587662864) (lf 10805780617) (lf 10805780617)) (node (lf 106115557187741) (lf 7822284278442500816950) (lf 106115557187741) (lf 106115557187741)) (node (lf 7047258149) (lf 8117450188125295378468) (lf 7047258149) (lf 7047258149)) (lf 3293449))) (node (node (node (lf 13221601413) (lf 3293523) (lf 13221601413) (lf 13221601413)) (node (lf 12953329817) (lf 9297915703657241051164) (lf 12953329817) (lf 12953329817)) (node (lf 893003) (lf 9150593980134220103758) (lf 893003) (lf 893003)) (node (lf 16913375460) (lf 120960372670546) (lf 16913375460) (lf 16913375460))) (node (node (lf 13624369291) (lf 734170311808974864) (lf 13624369291) (lf 13624369291)) (node (lf 59926403964965) (lf 92366493286440) (lf 59926403964965) (lf 59926403964965)) (node (lf 51132995625029) (lf 7231970428395444469768) (lf 51132995625029) (lf 51132995625029)) (lf 16712130743)) (node (node (lf 1220629) (lf 100066497790006) (lf 1220629) (lf 1220629)) (node (lf 12282290327) (lf 105560632983596) (lf 12282290327) (lf 12282290327)) (node (lf 6241820701) (lf 7231862348601457147924) (lf 6241820701) (lf 6241820701)) (lf 139104664395965)) (node (node (lf 14698111115) (lf 900799097828081680) (lf 14698111115) (lf 14698111115)) (node (lf 565315) (lf 9298023806540972556346) (lf 565315) (lf 565315)) (node (lf 15369543845) (lf 97867675353126) (lf 15369543845) (lf 15369543845)) (lf 3522845))) (node (node (node (lf 13356032135) (lf 3539297) (lf 13356032135) (lf 13356032135)) (node (lf 55528357437477) (lf 9150404801462079504412) (lf 55528357437477) (lf 55528357437477)) (node (lf 7315628045) (lf 9150593986731289870426) (lf 7315628045) (lf 7315628045)) (node (lf 13577380161132323242088) (lf 107764085456946) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 85771571798148) (lf 89620399128600) (lf 85771571798148) (lf 85771571798148)) (node (lf 1360112928808026126) (lf 7822284270745919422504) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 121510330671253) (lf 115457848393736) (lf 121510330671253) (lf 121510330671253)) (lf 16712130793)) (node (node (lf 117108525703317) (lf 1135017068199903304) (lf 117108525703317) (lf 117108525703317)) (node (lf 2039977) (lf 116555749425196) (lf 2039977) (lf 2039977)) (node (lf 1135030266232520860) (lf 134150351650836) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 2105591)) (node (node (lf 85837127663781805736230924) (lf 7379400274593406222360) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1026930679425286276) (lf 1135009369001164858) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1908841) (lf 97867943788586) (lf 1908841) (lf 1908841)) (lf 3244331)))) (node (node (node (node (lf 1138821) (lf 3359035) (lf 1138821) (lf 1138821)) (node (lf 270351) (lf 7822284261949826400280) (lf 270351) (lf 270351)) (node (lf 7047028807) (lf 8265123235300205346880) (lf 7047028807) (lf 7047028807)) (node (lf 7449976939) (lf 1458226) (lf 7449976939) (lf 7449976939))) (node (node (lf 110512261111943) (lf 3252619) (lf 110512261111943) (lf 110512261111943)) (node (lf 8486322024707295297670) (lf 9150485866255372320796) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 794697) (lf 6936642379230459625480) (lf 794697) (lf 794697)) (node (lf 13724936101522781798484) (lf 8707908145663846449220) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1140973581) (lf 92369916395560) (lf 1140973581) (lf 1140973581)) (node (lf 16308953267) (lf 8265105207707556298792) (lf 16308953267) (lf 16308953267)) (node (lf 12765696388745191374874) (lf 6567806579146423091212) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 16846119099)) (node (node (lf 14429642887) (lf 6198808649475800924176) (lf 14429642887) (lf 14429642887)) (node (lf 35738222026797) (lf 900815590502498350) (lf 35738222026797) (lf 35738222026797)) (node (lf 1892515) (lf 107763145932836) (lf 1892515) (lf 1892515)) (lf 17249018081))) (node (node (node (lf 4630585349) (lf 3260741) (lf 4630585349) (lf 4630585349)) (node (lf 6509830173) (lf 1008889886931681304) (lf 6509830173) (lf 6509830173)) (node (lf 127556839309448) (lf 9150539933640156676168) (lf 127556839309448) (lf 127556839309448)) (node (lf 68726792478765) (lf 127556503011396) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1138699) (lf 3383707) (lf 1138699) (lf 1138699)) (node (lf 25841543503883) (lf 9298140883638609985564) (lf 25841543503883) (lf 25841543503883)) (node (lf 133605092925651) (lf 8707628889501600137224) (lf 133605092925651) (lf 133605092925651)) (node (lf 9298276040563618513108) (lf 9003074085033454960744) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 5570207763) (lf 136352529055788) (lf 5570207763) (lf 5570207763)) (node (lf 16443220133) (lf 864793387331960876) (lf 16443220133) (lf 16443220133)) (node (lf 68725718605909) (lf 8707709956493916209164) (lf 68725718605909) (lf 68725718605909)) (lf 139105067245805)) (node (node (lf 3959660571) (lf 1008885487811002384) (lf 3959660571) (lf 3959660571)) (node (lf 12953559197) (lf 9150485880549023481910) (lf 12953559197) (lf 12953559197)) (node (lf 7852564549) (lf 115459727441956) (lf 7852564549) (lf 7852564549)) (lf 3178773))) (node (node (node (lf 1006706695) (lf 3424599) (lf 1006706695) (lf 1006706695)) (node (lf 15101075617) (lf 900805692213264412) (lf 15101075617) (lf 15101075617)) (node (lf 5033730061) (lf 963886876006727764) (lf 5033730061) (lf 5033730061)) (node (lf 7449960527) (lf 1802332) (lf 7449960527) (lf 7449960527))) (node (node (lf 24740957921293) (lf 819744752043212816) (lf 24740957921293) (lf 24740957921293)) (node (lf 33538124849165) (lf 7822203205952626606120) (lf 33538124849165) (lf 33538124849165)) (node (lf 46734814781461) (lf 7305793433487435923464) (lf 46734814781461) (lf 46734814781461)) (lf 16577781943)) (node (node (lf 10182728842672787832836) (lf 963872585778118714) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1581239) (lf 954873077803057196) (lf 1581239) (lf 1581239)) (node (lf 139103322218715) (lf 91269397528596) (lf 139103322218715) (lf 139103322218715)) (lf 9445872513900345000124)) (node (node (lf 15944730714125) (lf 9150512881256066826256) (lf 15944730714125) (lf 15944730714125)) (node (lf 1630403) (lf 8265042167208377647162) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 1359910) (lf 7047274535) (lf 7047274535)) (lf 3490079))) (node (node (node (lf 40133852209159) (lf 3309923) (lf 40133852209159) (lf 40133852209159)) (node (lf 11342749829) (lf 7822257242551085383708) (lf 11342749829) (lf 11342749829)) (node (lf 131405532717255) (lf 9298276029010826690656) (lf 131405532717255) (lf 131405532717255)) (node (lf 7718199347) (lf 107764756545596) (lf 7718199347) (lf 7718199347))) (node (node (lf 3154239499) (lf 85766403620892) (lf 3154239499) (lf 3154239499)) (node (lf 96218744414351) (lf 9298023796645367906344) (lf 96218744414351) (lf 96218744414351)) (node (lf 1098995421161226388) (lf 127552476479496) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 17249018089)) (node (node (lf 14295474325) (lf 963886874261880899) (lf 14295474325) (lf 14295474325)) (node (lf 1531963) (lf 1008926169741606956) (lf 1531963) (lf 1531963)) (node (lf 1585337444088905760) (lf 115458653700116) (lf 1585337444088905760) (lf 1585337444088905760)) (lf 2023663)) (node (node (lf 121506572230797) (lf 702645112269930520) (lf 121506572230797) (lf 121506572230797)) (node (lf 47834058006599) (lf 8043681241621995257920) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642281) (lf 115460130095146) (lf 66528037642281) (lf 66528037642281)) (lf 3457325)))) (node (node (node (node (lf 1138823) (lf 3178813) (lf 1138823) (lf 1138823)) (node (lf 1288047087359016974) (lf 7822320290746845429784) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 4899512329) (lf 1116998268758130752) (lf 4899512329) (lf 4899512329)) (node (lf 16040960235) (lf 107764756545596) (lf 16040960235) (lf 16040960235))) (node (node (lf 110511187370117) (lf 3449251) (lf 110511187370117) (lf 110511187370117)) (node (lf 57727112241161) (lf 8265069172313467502620) (lf 57727112241161) (lf 57727112241161)) (node (lf 794641) (lf 9002677715489687502856) (lf 794641) (lf 794641)) (node (lf 139104664576213) (lf 129755660517446) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 79724190736521) (lf 102265520603180) (lf 79724190736521) (lf 79724190736521)) (node (lf 8929061901273685835922) (lf 981877085260431400) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510733439131) (lf 97865930522636) (lf 121510733439131) (lf 121510733439131)) (lf 70926889558125)) (node (node (lf 13745439023113) (lf 7822122127965194256400) (lf 13745439023113) (lf 13745439023113)) (node (lf 68723570860077) (lf 954858786031042606) (lf 68723570860077) (lf 68723570860077)) (node (lf 1990851) (lf 1343524) (lf 1990851) (lf 1990851)) (lf 3162371))) (node (node (node (lf 4630683653) (lf 3211591) (lf 4630683653) (lf 4630683653)) (node (lf 4362346513) (lf 7084306414808068325404) (lf 4362346513) (lf 4362346513)) (node (lf 129207314800843) (lf 981894677446475848) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584194605) (lf 1622086) (lf 7584194605) (lf 7584194605))) (node (node (lf 5033517067) (lf 3539327) (lf 5033517067) (lf 5033517067)) (node (lf 102816082649227) (lf 1116978477548830748) (lf 102816082649227) (lf 102816082649227)) (node (lf 133605361377491) (lf 108860778528776) (lf 133605361377491) (lf 133605361377491)) (lf 8121147479)) (node (node (lf 12013707411) (lf 95668451278894) (lf 12013707411) (lf 12013707411)) (node (lf 65424633258023) (lf 1008908577555300396) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725718605853) (lf 111060070252556) (lf 68725718605853) (lf 68725718605853)) (lf 139105067049149)) (node (node (lf 6107389979) (lf 7084369458605781860368) (lf 6107389979) (lf 6107389979)) (node (lf 1135012671898730652) (lf 1008906379606097974) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16443580645) (lf 129753378816036) (lf 16443580645) (lf 16443580645)) (lf 3326229))) (node (node (node (lf 9597689991) (lf 3490139) (lf 9597689991) (lf 9597689991)) (node (lf 352291) (lf 1008892084880769052) (lf 352291) (lf 352291)) (node (lf 892997) (lf 9150593983432754987092) (lf 892997) (lf 892997)) (node (lf 16040943791) (lf 127558113624156) (lf 16040943791) (lf 16040943791))) (node (node (lf 3020136461) (lf 1008895936393117712) (lf 3020136461) (lf 3020136461)) (node (lf 11068532865973856059428) (lf 9297978760649094119464) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 64327672045589) (lf 8117450172732132589576) (lf 64327672045589) (lf 64327672045589)) (lf 13872528070710259515496)) (node (node (lf 10182981046451145187332) (lf 954868685058244672) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 12953510057) (lf 109958679560236) (lf 12953510057) (lf 12953510057)) (node (lf 139103053766813) (lf 93468420816916) (lf 139103053766813) (lf 139103053766813)) (lf 1056891)) (node (node (lf 51129237020685) (lf 1008885488885170192) (lf 51129237020685) (lf 51129237020685)) (node (lf 6778691653) (lf 954865383100809274) (lf 6778691653) (lf 6778691653)) (node (lf 15638257863) (lf 7231970444888118886438) (lf 15638257863) (lf 15638257863)) (lf 3260709))) (node (node (node (lf 22541666230281) (lf 3309929) (lf 22541666230281) (lf 22541666230281)) (node (lf 30239724216359) (lf 9297996768450533867548) (lf 30239724216359) (lf 30239724216359)) (node (lf 130855776895118) (lf 6272523563778688778248) (lf 130855776895118) (lf 130855776895118)) (node (lf 16443662515) (lf 129754989428796) (lf 16443662515) (lf 16443662515))) (node (node (lf 5301985295) (lf 89620667564060) (lf 5301985295) (lf 5301985295)) (node (lf 96218677297294) (lf 900812291967615016) (lf 96218677297294) (lf 96218677297294)) (node (lf 1540295949585891398) (lf 9003001974662858768392) (lf 1540295949585891398) (lf 1540295949585891398)) (lf 8389615723)) (node (node (lf 1677910035) (lf 116555749425219) (lf 1677910035) (lf 1677910035)) (node (lf 67623924949035) (lf 1135030259721961516) (lf 67623924949035) (lf 67623924949035)) (node (lf 140752589652128) (lf 134150351650836) (lf 140752589652128) (lf 140752589652128)) (lf 8658067569)) (node (node (lf 121506840682637) (lf 756688307798474776) (lf 121506840682637) (lf 121506840682637)) (node (lf 113812943986823) (lf 9298059838636526469184) (lf 113812943986823) (lf 113812943986823)) (node (lf 108807751456828358694338600) (lf 129753781469226) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3457327))))) (node (node (node (node (node (lf 90117) (lf 3309875) (lf 90117) (lf 90117)) (node (lf 8117288054694580748428) (lf 83570400264216) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 7896134315035445444742) (lf 9298086860234290741312) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136904835670185) (lf 111062083518506) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 79791760605869319544422404) (lf 3441009) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 96218610196615) (lf 864776897878818844) (lf 96218610196615) (lf 96218610196615)) (node (lf 925775) (lf 7453115184498247565320) (lf 925775) (lf 925775)) (node (lf 16309182643) (lf 8117477227315245695044) (lf 16309182643) (lf 16309182643))) (node (node (lf 11745222795) (lf 819747502097350696) (lf 11745222795) (lf 11745222795)) (node (lf 1466419) (lf 927833889731887144) (lf 1466419) (lf 1466419)) (node (lf 135254360342726) (lf 6272631652368769122316) (lf 135254360342726) (lf 135254360342726)) (lf 16980599019)) (node (node (lf 10268893331) (lf 123152819290179) (lf 10268893331) (lf 10268893331)) (node (lf 138001260109979) (lf 7379535394676855488558) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925349) (lf 8707610890496253411364) (lf 1925349) (lf 1925349)) (lf 8658034753))) (node (node (node (lf 1335435) (lf 3440961) (lf 1335435) (lf 1335435)) (node (lf 1269903) (lf 9298086838244058185752) (lf 1269903) (lf 1269903)) (node (lf 128106595147913) (lf 8265069196502723313736) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943787) (lf 127555966140476) (lf 16040943787) (lf 16040943787))) (node (node (lf 110512261243017) (lf 3375485) (lf 110512261243017) (lf 110512261243017)) (node (lf 15637749927) (lf 8265096193911231774748) (lf 15637749927) (lf 15637749927)) (node (lf 7584096273) (lf 91268592222216) (lf 7584096273) (lf 7584096273)) (node (lf 16980582645) (lf 134154512400466) (lf 16980582645) (lf 16980582645))) (node (node (lf 87970662170764) (lf 117658683621420) (lf 87970662170764) (lf 87970662170764)) (node (lf 16443138197) (lf 1116985074618597416) (lf 16443138197) (lf 16443138197)) (node (lf 1126020867820175514) (lf 120955675049996) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 68726792364093)) (node (node (lf 1261025489527668744) (lf 9150341744470226436112) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 68723570745373) (lf 7379535399074901999670) (lf 68723570745373) (lf 68723570745373)) (node (lf 7315726437) (lf 7231970443788607258660) (lf 7315726437) (lf 7315726437)) (lf 3285391))) (node (node (node (lf 13221568645) (lf 3162451) (lf 13221568645) (lf 13221568645)) (node (lf 12953329821) (lf 8264898035527627112476) (lf 12953329821) (lf 12953329821)) (node (lf 1053962173196812426) (lf 8265096221399022469198) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 15906717924) (lf 127556905664586) (lf 15906717924) (lf 15906717924))) (node (node (lf 11476787339) (lf 105564055560256) (lf 11476787339) (lf 11476787339)) (node (lf 1053944578863022218) (lf 900812289283031080) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8929206032956583854226) (lf 127552476479496) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 16712130803)) (node (node (lf 14161240211) (lf 900819985864613942) (lf 14161240211) (lf 14161240211)) (node (lf 12282388647) (lf 927847081589604396) (lf 12282388647) (lf 12282388647)) (node (lf 6510321693) (lf 134149814779916) (lf 6510321693) (lf 6510321693)) (lf 141304224522429)) (node (node (lf 12550627475) (lf 9298023783451228373008) (lf 12550627475) (lf 12550627475)) (node (lf 1441222253865304096) (lf 8265006138411358617658) (lf 1441222253865304096) (lf 1441222253865304096)) (node (lf 15906676901) (lf 93469628776486) (lf 15906676901) (lf 15906676901)) (lf 3391773))) (node (node (node (lf 13355835527) (lf 3440993) (lf 13355835527) (lf 13355835527)) (node (lf 1466531) (lf 8264925057125391384604) (lf 1466531) (lf 1466531)) (node (lf 7315628101) (lf 9298167937122211463254) (lf 7315628101) (lf 7315628101)) (node (lf 62129856946281) (lf 134156257230956) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 79174300680324) (lf 89620398571544) (lf 79174300680324) (lf 79174300680324)) (node (lf 61026049810471) (lf 837761897184313384) (lf 61026049810471) (lf 61026049810471)) (node (lf 134704470319301) (lf 8560181037701221892104) (lf 134704470319301) (lf 134704470319301)) (lf 1693423836756607080)) (node (node (lf 14295408787) (lf 109962102440008) (lf 14295408787) (lf 14295408787)) (node (lf 1581209) (lf 113257214492716) (lf 1581209) (lf 1581209)) (node (lf 1135030266232520916) (lf 120956211920916) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 974959)) (node (node (lf 85837127663781805736280084) (lf 6198808653873847435288) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 125908377182341) (lf 9298140900131284402234) (lf 125908377182341) (lf 125908377182341)) (node (lf 16577781927) (lf 9002956955159259398182) (lf 16577781927) (lf 16577781927)) (lf 3309863)))) (node (node (node (node (lf 155659) (lf 3473719) (lf 155659) (lf 155659)) (node (lf 8117414157133615890572) (lf 7822257240352062128152) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1646665) (lf 9150539929242110165056) (lf 1646665) (lf 1646665)) (node (lf 9150634525732254580904) (lf 103366038880306) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 92918464454791) (lf 3178869) (lf 92918464454791) (lf 92918464454791)) (node (lf 8486322024707362447522) (lf 7822320292945868685340) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 7584096335) (lf 8559919828922833928200) (lf 7584096335) (lf 7584096335)) (node (lf 68727597867109) (lf 127556503011396) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 13892968591) (lf 963862690173468712) (lf 13892968591) (lf 13892968591)) (node (lf 11289920815357025861650) (lf 954855487496159272) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1794139) (lf 6272640659568023879692) (lf 1794139) (lf 1794139)) (lf 16846315707)) (node (node (lf 12282159251) (lf 7379382255796850196496) (lf 12282159251) (lf 12282159251)) (node (lf 1126003273486385306) (lf 7600959373956556062766) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1925351) (lf 8707628904894762926116) (lf 1925351) (lf 1925351)) (lf 17249050873))) (node (node (node (lf 1089541) (lf 3547567) (lf 1089541) (lf 1089541)) (node (lf 2214830105) (lf 9150539907251877609496) (lf 2214830105) (lf 2214830105)) (node (lf 1044945627757707400) (lf 8043735289215570313288) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9224444023324234301610) (lf 111063828348996) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7379454317793297612932) (lf 3473789) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1044928033423917192) (lf 963856089681149980) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 102158438002440724053245970) (lf 7453250292487068925960) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16980549861) (lf 129757942218856) (lf 16980549861) (lf 16980549861))) (node (node (lf 1543675923) (lf 10939662380) (lf 1543675923) (lf 1543675923)) (node (lf 1351829) (lf 900819985864507436) (lf 1351829) (lf 1351829)) (node (lf 68725987057755) (lf 7231970430594467725324) (lf 68725987057755) (lf 68725987057755)) (lf 114852675792889672121417788)) (node (node (lf 720660063086346376) (lf 900799095143497744) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12685107357) (lf 7822320307239519846454) (lf 12685107357) (lf 12685107357)) (node (lf 7852630117) (lf 8560172045895129923620) (lf 7852630117) (lf 7852630117)) (lf 3326217))) (node (node (node (lf 13221666949) (lf 3342675) (lf 13221666949) (lf 13221666949)) (node (lf 15100813465) (lf 783712100156801052) (lf 15100813465) (lf 15100813465)) (node (lf 614413) (lf 1117005965339525198) (lf 614413) (lf 614413)) (node (lf 1957999) (lf 127557442535506) (lf 1957999) (lf 1957999))) (node (node (lf 13624500363) (lf 734172510832263184) (lf 13624500363) (lf 13624500363)) (node (lf 33538124898317) (lf 1116985074618040360) (lf 33538124898317) (lf 33538124898317)) (node (lf 64327672045651) (lf 103363220307976) (lf 64327672045651) (lf 64327672045651)) (lf 16577880279)) (node (node (lf 15944596496403) (lf 1135007172595253302) (lf 15944596496403) (lf 15944596496403)) (node (lf 16577388711) (lf 1116998268757737516) (lf 16577388711) (lf 16577388711)) (node (lf 68725718556701) (lf 7748371182666264117268) (lf 68725718556701) (lf 68725718556701)) (lf 139104127525053)) (node (node (lf 14698373275) (lf 7822347307946563190800) (lf 14698373275) (lf 14698373275)) (node (lf 581699) (lf 7600959380553625829434) (lf 581699) (lf 581699)) (node (lf 9003074085041038983332) (lf 103365233573926) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3359007))) (node (node (node (lf 7305658333200028598407) (lf 3162467) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 88255274378863047984037892) (lf 7084387479601361141788) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12249124504285399777292) (lf 9298167939321234718810) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 7852679251) (lf 115460666966066) (lf 7852679251) (lf 7852679251))) (node (node (lf 1171471) (lf 756694358065217564) (lf 1171471) (lf 1171471)) (node (lf 1360147563759878182) (lf 8265006128515753967656) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 134704470204565) (lf 8707809033486695284744) (lf 134704470204565) (lf 134704470204565)) (lf 141303956283625)) (node (node (lf 14295441557) (lf 1008919577168183374) (lf 14295441557) (lf 14295441557)) (node (lf 2039961) (lf 1135023662652096556) (lf 2039961) (lf 2039961)) (node (lf 1135028616763703452) (lf 103364025614356) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 2105583)) (node (node (lf 86322065875085) (lf 7600761203478323494936) (lf 86322065875085) (lf 86322065875085)) (node (lf 8412670170696942895236) (lf 7600959383852160712768) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66528037642343) (lf 103365502009386) (lf 66528037642343) (lf 66528037642343)) (lf 3260715)))) (node (node (node (node (lf 1204357) (lf 3391803) (lf 1204357) (lf 1204357)) (node (lf 221207) (lf 8265006119719660945432) (lf 221207) (lf 221207)) (node (lf 4899528713) (lf 1008911877164236864) (lf 4899528713) (lf 4899528713)) (node (lf 7315742795) (lf 120958225186866) (lf 7315742795) (lf 7315742795))) (node (node (lf 84122371432581) (lf 3375481) (lf 84122371432581) (lf 84122371432581)) (node (lf 1384489) (lf 9298059818845317169180) (lf 1384489) (lf 1384489)) (node (lf 925769) (lf 7231790284410349322248) (lf 925769) (lf 925769)) (node (lf 13724936103172250566740) (lf 9003056050843736145988) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1140973577) (lf 1134999476013858856) (lf 1140973577) (lf 1140973577)) (node (lf 12550824083) (lf 963862686750916648) (lf 12550824083) (lf 12550824083)) (node (lf 12765696388745191309338) (lf 6936741460621285212172) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 9298289549712696230074)) (node (node (lf 14429905047) (lf 702640709660016656) (lf 14429905047) (lf 14429905047)) (node (lf 35738222026781) (lf 7822347324439237607470) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990891) (lf 108862657576996) (lf 1990891) (lf 1990891)) (lf 17249018049))) (node (node (node (lf 1409392645) (lf 3293509) (lf 1409392645) (lf 1409392645)) (node (lf 2214797329) (lf 1116976278525575192) (lf 2214797329) (lf 2214797329)) (node (lf 1663051) (lf 9298113886230101524552) (lf 1663051) (lf 1663051)) (node (lf 62129722662957) (lf 129755526299716) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 2885787659) (lf 3408255) (lf 2885787659) (lf 2885787659)) (node (lf 58827026571307) (lf 1008892085954936860) (lf 58827026571307) (lf 58827026571307)) (node (lf 118211795902611) (lf 97865662087176) (lf 118211795902611) (lf 118211795902611)) (lf 2023543)) (node (node (lf 5570453523) (lf 138549404860460) (lf 5570453523) (lf 5570453523)) (node (lf 1098981675118133396) (lf 900822184887795756) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 51133398294557) (lf 7453367388276404027404) (lf 51133398294557) (lf 51133398294557)) (lf 139105067245789)) (node (node (lf 6107144219) (lf 79172353753104) (lf 6107144219) (lf 6107144219)) (node (lf 16980123837) (lf 8265096208204882935862) (lf 16980123837) (lf 16980123837)) (node (lf 7852564517) (lf 8117513238520078680100) (lf 7852564517) (lf 7852564517)) (lf 3195157))) (node (node (node (lf 2617319431) (lf 3490135) (lf 2617319431) (lf 2617319431)) (node (lf 1335331) (lf 927827290380140572) (lf 1335331) (lf 1335331)) (node (lf 7315628107) (lf 8265123246295321624660) (lf 7315628107) (lf 7315628107)) (node (lf 7449731119) (lf 1900648) (lf 7449731119) (lf 7449731119))) (node (node (lf 1946296333) (lf 837759150552727568) (lf 1946296333) (lf 1946296333)) (node (lf 59927477723173) (lf 8264925063722461151272) (lf 59927477723173) (lf 59927477723173)) (node (lf 64327135158293) (lf 7453367386077380771848) (lf 64327135158293) (lf 64327135158293)) (lf 16577650871)) (node (node (lf 10182981046451145187346) (lf 981886984287633466) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1499305) (lf 963880277192015916) (lf 1499305) (lf 1499305)) (node (lf 123709890977949) (lf 7231871355800711905300) (lf 123709890977949) (lf 123709890977949)) (lf 9445872513899808129212)) (node (node (lf 51129237069845) (lf 8265096187314162008080) (lf 51129237069845) (lf 51129237069845)) (node (lf 1663171) (lf 900822187572265018) (lf 1663171) (lf 1663171)) (node (lf 6912794663) (lf 127554489745446) (lf 6912794663) (lf 6912794663)) (lf 3522847))) (node (node (node (lf 13745036271621) (lf 3342691) (lf 13745036271621) (lf 13745036271621)) (node (lf 15369314469) (lf 8264979100320919928860) (lf 15369314469) (lf 15369314469)) (node (lf 113813078204559) (lf 1135043453861691504) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577896691) (lf 8707746011679214305340) (lf 16577896691) (lf 16577896691))) (node (node (lf 5301723147) (lf 819744752848519196) (lf 5301723147) (lf 5301723147)) (node (lf 131403384971431) (lf 7600959370658021179432) (lf 131403384971431) (lf 131403384971431)) (node (lf 9003002017000365523092) (lf 129751499767816) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1153058410315284712)) (node (node (lf 14295408773) (lf 1008922875703066708) (lf 14295408773) (lf 14295408773)) (node (lf 33539064487979) (lf 119854284357676) (lf 33539064487979) (lf 33539064487979)) (node (lf 17181712604) (lf 120956211920916) (lf 17181712604) (lf 17181712604)) (lf 140754267586798)) (node (node (lf 88521223348365) (lf 756688303235072024) (lf 88521223348365) (lf 88521223348365)) (node (lf 98531217785703672605851654) (lf 8265042170506912530496) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129453998121) (lf 1392682) (lf 62129453998121) (lf 62129453998121)) (lf 3359023)))) (node (node (node (node (lf 1204359) (lf 3277117) (lf 1204359) (lf 1204359)) (node (lf 1319067) (lf 8265042148516679974936) (lf 1319067) (lf 1319067)) (node (lf 57729259970569) (lf 1135012667536048192) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846266603) (lf 111063291478076) (lf 16846266603) (lf 16846266603))) (node (node (lf 110512261111941) (lf 3506553) (lf 110512261111941) (lf 110512261111941)) (node (lf 57727112224777) (lf 927827292662120476) (lf 57727112224777) (lf 57727112224777)) (node (lf 925713) (lf 6272631650169745866760) (lf 925713) (lf 925713)) (node (lf 16980549875) (lf 120959835799626) (lf 16980549875) (lf 16980549875))) (node (node (lf 88520417976457) (lf 105564055535660) (lf 88520417976457) (lf 88520417976457)) (node (lf 1548467) (lf 9298140890235679752232) (lf 1548467) (lf 1548467)) (node (lf 138003542139083) (lf 103363488743436) (lf 138003542139083) (lf 138003542139083)) (lf 70926889558077)) (node (node (lf 10330320810210796666888) (lf 756683905188560912) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 68723570860061) (lf 9150539919346505515054) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990819) (lf 120957285662756) (lf 1990819) (lf 1990819)) (lf 3187075))) (node (node (node (lf 4630814725) (lf 3260743) (lf 4630814725) (lf 4630814725)) (node (lf 6509830161) (lf 7379454319987958022172) (lf 6509830161) (lf 6509830161)) (node (lf 120410416439435) (lf 1008916275210747976) (lf 120410416439435) (lf 120410416439435)) (node (lf 68726792429613) (lf 127556637229126) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 9597722763) (lf 89619861889040) (lf 9597722763) (lf 9597722763)) (node (lf 129205167055019) (lf 1134992876326748188) (lf 129205167055019) (lf 129205167055019)) (node (lf 133605361344659) (lf 111059801817096) (lf 133605361344659) (lf 133605361344659)) (lf 8121147447)) (node (node (lf 14161191059) (lf 1135002774548742190) (lf 14161191059) (lf 14161191059)) (node (lf 65424633159703) (lf 102262098051116) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510321749) (lf 115458116829196) (lf 6510321749) (lf 6510321749)) (lf 141304224719085)) (node (node (lf 10537361555) (lf 7379535378184181071888) (lf 10537361555) (lf 10537361555)) (node (lf 1581121) (lf 1116992771199991862) (lf 1581121) (lf 1581121)) (node (lf 15638241477) (lf 134151425392676) (lf 15638241477) (lf 15638241477)) (lf 3375385))) (node (node (node (lf 10134560903) (lf 3539291) (lf 10134560903) (lf 10134560903)) (node (lf 417827) (lf 85769423519772) (lf 417827) (lf 417827)) (node (lf 565261) (lf 9298167936022699835476) (lf 565261) (lf 565261)) (node (lf 16040911055) (lf 129757136912476) (lf 16040911055) (lf 16040911055))) (node (node (lf 86321394720907) (lf 89619862257680) (lf 86321394720907) (lf 86321394720907)) (node (lf 11068532865973856059404) (lf 7084387486198430908456) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 64327135043605) (lf 8560172030501967134728) (lf 64327135043605) (lf 64327135043605)) (lf 13872528070710259515496)) (node (node (lf 86321931657363) (lf 1135012670153392192) (lf 86321931657363) (lf 86321931657363)) (node (lf 16711688375) (lf 1117002666804314156) (lf 16711688375) (lf 16711688375)) (node (lf 139103322218709) (lf 97866467393556) (lf 139103322218709) (lf 139103322218709)) (lf 1056887)) (node (node (lf 51131384569877) (lf 9150593946049359642640) (lf 51131384569877) (lf 51131384569877)) (node (lf 97926681115941660810297348) (lf 9150539925943575281722) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257831) (lf 8707709970787567370278) (lf 15638257831) (lf 15638257831)) (lf 3309861))) (node (node (node (lf 40133852274697) (lf 3211631) (lf 40133852274697) (lf 40133852274697)) (node (lf 56628003282983) (lf 7379562406379015110684) (lf 56628003282983) (lf 56628003282983)) (node (lf 130855776862350) (lf 76974940848136) (lf 130855776862350) (lf 130855776862350)) (node (lf 16577880275) (lf 134153036005436) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731956875) (lf 1116982328255512604) (lf 9731956875) (lf 9731956875)) (node (lf 130853629149350) (lf 9150485872852442087464) (lf 130853629149350) (lf 130853629149350)) (node (lf 1540295949585891350) (lf 8707908112678497615880) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 8389615707)) (node (node (lf 1677910023) (lf 117658683834454) (lf 1677910023) (lf 1677910023)) (node (lf 11585104750433446281242) (lf 136347495825452) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 17181712544) (lf 8560280123490093989908) (lf 17181712544) (lf 17181712544)) (lf 8658067553)) (node (node (lf 103914386137229) (lf 9297915701458217795608) (lf 103914386137229) (lf 103914386137229)) (node (lf 127008023060679) (lf 7822347334334842257472) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835915977) (lf 134151828045866) (lf 136904835915977) (lf 136904835915977)) (lf 3506479))))) (node (node (node (node (node (lf 155653) (lf 3326259) (lf 155653) (lf 155653)) (node (lf 8117414157133615939732) (lf 7822203197156533583896) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8486430125394151096454) (lf 7896161332227578953792) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1117020816129425608) (lf 127554758180906) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 79791760605869320014209030) (lf 3457393) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 127005338443943) (lf 9150449837458353291292) (lf 127005338443943) (lf 127005338443943)) (node (lf 647185) (lf 7748263089678137262088) (lf 647185) (lf 647185)) (node (lf 9224480056519836713138) (lf 115461874925636) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13892706443) (lf 837761900606865448) (lf 13892706443) (lf 13892706443)) (node (lf 32439284424723) (lf 9150512894450206359592) (lf 32439284424723) (lf 32439284424723)) (node (lf 118211594469526) (lf 90169349013516) (lf 118211594469526) (lf 118211594469526)) (lf 16980599003)) (node (node (lf 10268893319) (lf 136350381572208) (lf 10268893319) (lf 10268893319)) (node (lf 846779546229620890) (lf 7822257252446690033710) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1990885) (lf 93469494558756) (lf 1990885) (lf 1990885)) (lf 8657969249))) (node (node (node (lf 1597579) (lf 3473729) (lf 1597579) (lf 1597579)) (node (lf 1237135) (lf 8043735262827291246616) (lf 1237135) (lf 1237135)) (node (lf 128106595131529) (lf 927851481917931592) (lf 128106595131529) (lf 128106595131529)) (node (lf 16846250187) (lf 129754989428796) (lf 16846250187) (lf 16846250187))) (node (node (lf 6198790635083801870468) (lf 3391869) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11342749833) (lf 954848890426392604) (lf 11342749833) (lf 11342749833)) (node (lf 1728595) (lf 8707610875103090622472) (lf 1728595) (lf 1728595)) (node (lf 136905641205973) (lf 127558113624156) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 87970662170760) (lf 119857706909740) (lf 87970662170760) (lf 87970662170760)) (node (lf 1548453) (lf 1134999473396514856) (lf 1548453) (lf 1548453)) (node (lf 1126020317460381850) (lf 127552744914956) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 114852675792889672658419804)) (node (node (lf 10268893321) (lf 9297915697060171284496) (lf 10268893321) (lf 10268893321)) (node (lf 11658900734477227884572) (lf 8264979114614571089974) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 7852597349) (lf 8707709969688055742500) (lf 7852597349) (lf 7852597349)) (lf 3293443))) (node (node (node (lf 10000375941) (lf 3195219) (lf 10000375941) (lf 10000375941)) (node (lf 15100813469) (lf 756690506821730332) (lf 15100813469) (lf 15100813469)) (node (lf 614469) (lf 954876378217087054) (lf 614469) (lf 614469)) (node (lf 16913375466) (lf 129755928952906) (lf 16913375466) (lf 16913375466))) (node (node (lf 13624270987) (lf 119857706909763) (lf 13624270987) (lf 13624270987)) (node (lf 33538124898341) (lf 927833887449907240) (lf 33538124898341) (lf 33538124898341)) (node (lf 8929206034056095482002) (lf 129751499767816) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16712130791)) (node (node (lf 14161436819) (lf 954863187500105782) (lf 14161436819) (lf 14161436819)) (node (lf 12282388631) (lf 954868679756480556) (lf 12282388631) (lf 12282388631)) (node (lf 68725987057693) (lf 8707908114877520871436) (lf 68725987057693) (lf 68725987057693)) (lf 139104664527069)) (node (node (lf 14698111123) (lf 7822320286348798918672) (lf 14698111123) (lf 14698111123)) (node (lf 175930450911264) (lf 864793390553235514) (lf 175930450911264) (lf 175930450911264)) (node (lf 16443547845) (lf 6936741474914936373286) (lf 16443547845) (lf 16443547845)) (lf 3473693))) (node (node (node (lf 11208417415) (lf 3490145) (lf 11208417415) (lf 11208417415)) (node (lf 1351717) (lf 7822239228152575868956) (lf 1351717) (lf 1351717)) (node (lf 6241689613) (lf 1117010363386036310) (lf 6241689613) (lf 6241689613)) (node (lf 7584194665) (lf 7748479285549995622450) (lf 7584194665) (lf 7584194665))) (node (node (lf 85771571798154) (lf 107212584615960) (lf 85771571798154) (lf 85771571798154)) (node (lf 61026049810447) (lf 9297996775047603634216) (lf 61026049810447) (lf 61026049810447)) (node (lf 117112149942421) (lf 111059801817096) (lf 117112149942421) (lf 117112149942421)) (lf 136905775554793)) (node (node (lf 86321931657349) (lf 109958679560259) (lf 86321931657349) (lf 86321931657349)) (node (lf 2040001) (lf 1135020364117164076) (lf 2040001) (lf 2040001)) (node (lf 1008927827197329564) (lf 127553281785876) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 1720445434587955310)) (node (node (lf 85837127663781805736280076) (lf 702645107706527768) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1026937276696404162) (lf 1008908578629353530) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15503777959) (lf 120957419880486) (lf 15503777959) (lf 15503777959)) (lf 3424553)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506487) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 270363) (lf 8264979098121896673304) (lf 270363) (lf 270363)) (node (lf 4899528773) (lf 9298113881832055013440) (lf 4899528773) (lf 4899528773)) (node (lf 1117020816129196200) (lf 107764085456946) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 110510650499207) (lf 3277173) (lf 110510650499207) (lf 110510650499207)) (node (lf 8486285992611741450374) (lf 8265042150715703230492) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6510206993) (lf 8707493781512778776584) (lf 6510206993) (lf 6510206993)) (node (lf 68727597867093) (lf 129755526299716) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7600842263877932630150) (lf 981877088682983464) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12550856883) (lf 9150539916047970631720) (lf 12550856883) (lf 12550856883)) (node (lf 51133398278219) (lf 91268860657676) (lf 51133398278219) (lf 51133398278219)) (lf 16846250203)) (node (node (lf 14429642899) (lf 7822104113566684741648) (lf 14429642899) (lf 14429642899)) (node (lf 1126002723126591642) (lf 7822320302841473335342) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1990887) (lf 97867541135396) (lf 1990887) (lf 1990887)) (lf 17249050849))) (node (node (node (lf 1409359877) (lf 3178821) (lf 1409359877) (lf 1409359877)) (node (lf 2214830097) (lf 9298113859841822457880) (lf 2214830097) (lf 2214830097)) (node (lf 1044945627757707400) (lf 8265096218100487585864) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1941613) (lf 1605700) (lf 1941613) (lf 1941613))) (node (node (lf 7379454317793767399558) (lf 3539325) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1400875) (lf 9150548916650155622428) (lf 1400875) (lf 1400875)) (node (lf 102158438020455122562727954) (lf 93467615510536) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16980549845) (lf 134155988795496) (lf 16980549845) (lf 16980549845))) (node (node (lf 1812111379) (lf 13087146028) (lf 1812111379) (lf 1812111379)) (node (lf 2007205) (lf 1008906378532012076) (lf 2007205) (lf 2007205)) (node (lf 53332555816989) (lf 7453331359479384997900) (lf 53332555816989) (lf 53332555816989)) (lf 114852565098911132447113276)) (node (node (lf 1269787) (lf 954842291477250064) (lf 1269787) (lf 1269787)) (node (lf 16980091067) (lf 8265042165009354391606) (lf 16980091067) (lf 16980091067)) (node (lf 7315693637) (lf 8707745998485074772004) (lf 7315693637) (lf 7315693637)) (lf 3457297))) (node (node (node (lf 13221798021) (lf 3359063) (lf 13221798021) (lf 13221798021)) (node (lf 12953329809) (lf 819740897712635932) (lf 12953329809) (lf 12953329809)) (node (lf 6241738821) (lf 1135020364117442638) (lf 6241738821) (lf 6241738821)) (node (lf 7584211023) (lf 129756465823826) (lf 7584211023) (lf 7584211023))) (node (node (lf 1155085) (lf 756694357259911184) (lf 1155085) (lf 1155085)) (node (lf 59927477723179) (lf 1134999473395957800) (lf 59927477723179) (lf 59927477723179)) (node (lf 51132995624981) (lf 8117414143935113560072) (lf 51132995624981) (lf 51132995624981)) (lf 16577880247)) (node (node (lf 15944596496389) (lf 864793393975787578) (lf 15944596496389) (lf 15944596496389)) (node (lf 16577388695) (lf 1135012667535654956) (lf 16577388695) (lf 16577388695)) (node (lf 8389369885) (lf 90169885884436) (lf 8389369885) (lf 8389369885)) (lf 9445872513900345131228)) (node (node (lf 8043618171440365453450) (lf 8265069165716397735952) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 680003) (lf 7822320309438543102010) (lf 680003) (lf 680003)) (node (lf 7449944167) (lf 107763280150566) (lf 7449944167) (lf 7449944167)) (lf 3408159))) (node (node (node (lf 1122313) (lf 3195235) (lf 1122313) (lf 1122313)) (node (lf 10773348921001831055364) (lf 7379535384781250838556) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1695823) (lf 1117015860944175200) (lf 1695823) (lf 1695823)) (node (lf 7852679219) (lf 120958225186866) (lf 7852679219) (lf 7852679219))) (node (node (lf 3154255887) (lf 85764860043292) (lf 3154255887) (lf 3154255887)) (node (lf 1360147563759878158) (lf 864783494948585512) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 990909030104334484) (lf 9002956938666584981512) (lf 990909030104334484) (lf 990909030104334484)) (lf 17249018101)) (node (node (lf 10537312389) (lf 113260637323342) (lf 10537312389) (lf 10537312389)) (node (lf 12953395353) (lf 1008923970718318636) (lf 12953395353) (lf 12953395353)) (node (lf 1135030266232471708) (lf 107762072190996) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 2056439)) (node (node (lf 121506572230805) (lf 7822122132363240767512) (lf 121506572230805) (lf 121506572230805)) (node (lf 1026937276495052932) (lf 7822320312737077985344) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66527500754985) (lf 107763548586026) (lf 66527500754985) (lf 66527500754985)) (lf 3375405)))) (node (node (node (node (lf 1335429) (lf 3440955) (lf 1335429) (lf 1335429)) (node (lf 221199) (lf 864774698855563288) (lf 221199) (lf 221199)) (node (lf 57729259986953) (lf 9150593972437638709312) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742763) (lf 127555295051826) (lf 7315742763) (lf 7315742763))) (node (node (lf 92918464454789) (lf 3408249) (lf 92918464454789) (lf 92918464454789)) (node (lf 22542605918217) (lf 7822347314543632957468) (lf 22542605918217) (lf 22542605918217)) (node (lf 598033) (lf 7748299118475156291592) (lf 598033) (lf 598033)) (node (lf 139104933028083) (lf 9003074065242245660740) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1140957193) (lf 95668450738220) (lf 1140957193) (lf 1140957193)) (node (lf 16308986035) (lf 9298122875837170237480) (lf 16308986035) (lf 16308986035)) (node (lf 121510733439179) (lf 8707628891700623392780) (lf 121510733439179) (lf 121510733439179)) (lf 2072701)) (node (node (lf 7896026202252887867526) (lf 7084252365015470014480) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 68723839311931) (lf 7896161322331974303790) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925315) (lf 111061680865316) (lf 1925315) (lf 1925315)) (lf 17248821441))) (node (node (node (lf 2483134469) (lf 3342661) (lf 2483134469) (lf 2483134469)) (node (lf 4362346521) (lf 1134990677303492632) (lf 4362346521) (lf 4362346521)) (node (lf 6107553867) (lf 963880278936961096) (lf 6107553867) (lf 6107553867)) (node (lf 8389533805) (lf 134153572876356) (lf 8389533805) (lf 8389533805))) (node (node (lf 2885804043) (lf 3441023) (lf 2885804043) (lf 2885804043)) (node (lf 90068884478223274941366282) (lf 9150593952646429409308) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 133605361361107) (lf 103363220307976) (lf 133605361361107) (lf 133605361361107)) (lf 8121147507)) (node (node (lf 10134659219) (lf 954858789453594670) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 927843783054671916) (lf 1499191) (lf 1499191)) (node (lf 8389369947) (lf 107761535320076) (lf 8389369947) (lf 8389369947)) (lf 139105067180253)) (node (node (lf 3959644179) (lf 1116971880478507024) (lf 3959644179) (lf 3959644179)) (node (lf 139101174472861) (lf 954863184077553718) (lf 139101174472861) (lf 139101174472861)) (node (lf 6778560549) (lf 120957285662756) (lf 6778560549) (lf 6778560549)) (lf 3277077))) (node (node (node (lf 4764803079) (lf 3359067) (lf 4764803079) (lf 4764803079)) (node (lf 303139) (lf 954848888547016732) (lf 303139) (lf 303139)) (node (lf 7315480589) (lf 981901274516242516) (lf 7315480589) (lf 7315480589)) (node (lf 110620845065368920025317422) (lf 1933420) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 3020038157) (lf 864780748316999696) (lf 3020038157) (lf 3020038157)) (node (lf 59926403915789) (lf 8264961092519480180776) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327672045637) (lf 7748515291257270468616) (lf 64327672045637) (lf 64327672045637)) (lf 9150697582724241866934)) (node (node (lf 10182981044251920580612) (lf 1008908582051905594) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1499289) (lf 981894675969933356) (lf 1499289) (lf 1499289)) (node (lf 139103053766869) (lf 7748380189865518874644) (lf 139103053766869) (lf 139103053766869)) (lf 9335178535360133824700)) (node (node (lf 33537319477269) (lf 954842293356625936) (lf 33537319477269) (lf 33537319477269)) (node (lf 1728707) (lf 9298086856935755857978) (lf 1728707) (lf 1728707)) (node (lf 16040927463) (lf 129753513033766) (lf 16040927463) (lf 16040927463)) (lf 3178789))) (node (node (node (lf 22541129293829) (lf 3178857) (lf 22541129293829) (lf 22541129293829)) (node (lf 1026913085091496068) (lf 837755300114546716) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 130855776895174) (lf 5460866824533992112136) (lf 130855776895174) (lf 130855776895174)) (node (lf 16846332147) (lf 115461338054716) (lf 16846332147) (lf 16846332147))) (node (node (lf 3154239495) (lf 837759151358033948) (lf 3154239495) (lf 3154239495)) (node (lf 131403384971407) (lf 7822320299542938452008) (lf 131403384971407) (lf 131403384971407)) (node (lf 1098999269653250196) (lf 134149546344456) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 2056315)) (node (node (lf 7822122132367603810436) (lf 116555749425187) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 67624059232299) (lf 123152819290156) (lf 67624059232299) (lf 67624059232299)) (node (lf 15101296800) (lf 127553281785876) (lf 15101296800) (lf 15101296800)) (lf 2105473)) (node (node (lf 121506840682645) (lf 7822176175558769311768) (lf 121506840682645) (lf 121506840682645)) (node (lf 118211393167559) (lf 900825486107148352) (lf 118211393167559) (lf 118211393167559)) (node (lf 66527500509225) (lf 120957688315946) (lf 66527500509225) (lf 66527500509225)) (lf 3408175)))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 1335431) (lf 1335431)) (node (lf 1319063) (lf 900803495874592792) (lf 1319063) (lf 1319063)) (node (lf 7047028745) (lf 7822347338732888768584) (lf 7047028745) (lf 7047028745)) (node (lf 15906726091) (lf 115461338054716) (lf 15906726091) (lf 15906726091))) (node (node (lf 92919001391241) (lf 3539321) (lf 92919001391241) (lf 92919001391241)) (node (lf 1333122667058085896) (lf 9150512887853136592924) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 7584096329) (lf 90169080578056) (lf 7584096329) (lf 7584096329)) (node (lf 16443662549) (lf 129755928952906) (lf 16443662549) (lf 16443662549))) (node (node (lf 720655664502898824) (lf 109962102112300) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1466533) (lf 1008898683024703528) (lf 1466533) (lf 1466533)) (node (lf 120410684874907) (lf 107761535320076) (lf 120410684874907) (lf 120410684874907)) (lf 68727329366109)) (node (node (lf 1261025489527685140) (lf 7822176171160722800656) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 35738221912093) (lf 9298113871936450363438) (lf 35738221912093) (lf 35738221912093)) (node (lf 1597603) (lf 127554355527716) (lf 1597603) (lf 1597603)) (lf 3195139))) (node (node (node (lf 9463472261) (lf 3293511) (lf 9463472261) (lf 9463472261)) (node (lf 6510092321) (lf 7822176177757792567324) (lf 6510092321) (lf 6510092321)) (node (lf 1053962173398212802) (lf 9150593976835685220424) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8389500973) (lf 129755660517446) (lf 8389500973) (lf 8389500973))) (node (node (lf 10403029131) (lf 89620667195420) (lf 10403029131) (lf 10403029131)) (node (lf 837765199679471754) (lf 9298275991627431346204) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8929206034056162730178) (lf 115457848393736) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 7986896983)) (node (node (lf 12013723795) (lf 837769597188259894) (lf 12013723795) (lf 12013723795)) (node (lf 1396180759362289702) (lf 1116994970222805036) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 68725987057749) (lf 120955675049996) (lf 68725987057749) (lf 68725987057749)) (lf 141304224719069)) (node (node (lf 10537361547) (lf 8264979093723850162192) (lf 10537361547) (lf 10537361547)) (node (lf 175926223011872) (lf 7379562422871689527354) (lf 175926223011872) (lf 175926223011872)) (node (lf 15638241445) (lf 8707908128071660404772) (lf 15638241445) (lf 15638241445)) (lf 3424537))) (node (node (node (lf 11208302727) (lf 3318163) (lf 11208302727) (lf 11208302727)) (node (lf 1351843) (lf 1116978477548273692) (lf 1351843) (lf 1351843)) (node (lf 893021) (lf 1117009263874408532) (lf 893021) (lf 893021)) (node (lf 16040911023) (lf 134155183489116) (lf 16040911023) (lf 16040911023))) (node (node (lf 86321394720901) (lf 1134996725959720976) (lf 86321394720901) (lf 86321394720901)) (node (lf 11068532865973856010252) (lf 7379535391378320605224) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 121510330785989) (lf 8707745983091911983112) (lf 121510330785989) (lf 121510330785989)) (lf 1693423836756623476)) (node (node (lf 10268876947) (lf 954873083104755784) (lf 10268876947) (lf 10268876947)) (node (lf 16711606441) (lf 1135017065582231596) (lf 16711606441) (lf 16711606441)) (node (lf 123709890928797) (lf 103364025614356) (lf 123709890928797) (lf 123709890928797)) (lf 1056879)) (node (node (lf 51131384569869) (lf 9298167898639304491024) (lf 51131384569869) (lf 51131384569869)) (node (lf 125908377215173) (lf 9298113878533520130106) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040911047) (lf 7748515307749944885286) (lf 16040911047) (lf 16040911047)) (lf 3326245))) (node (node (node (lf 40134926016521) (lf 3285391) (lf 40134926016521) (lf 40134926016521)) (node (lf 88859811084653856798556166) (lf 7600923335263932383260) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1071970524325265550) (lf 6936606350433440595976) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16577880243) (lf 8707854098070271393852) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731956871) (lf 1134996726765027356) (lf 9731956871) (lf 9731956871)) (node (lf 130853629149326) (lf 9298059825442386935848) (lf 130853629149326) (lf 130853629149326)) (node (lf 1540295949585793046) (lf 9003074032256896827400) (lf 1540295949585793046) (lf 1540295949585793046)) (lf 8389615675)) (node (node (lf 3691192343) (lf 119857707090010) (lf 3691192343) (lf 3691192343)) (node (lf 11585104750433446215706) (lf 138546787516460) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 942181) (lf 9003056024455457079316) (lf 942181) (lf 942181)) (lf 8658067521)) (node (node (lf 121506572181645) (lf 900803493190008856) (lf 121506572181645) (lf 121506572181645)) (node (lf 118210990497927) (lf 8043708263219759530048) (lf 118210990497927) (lf 118210990497927)) (node (lf 128108608430249) (lf 8707709972986590625834) (lf 128108608430249) (lf 128108608430249)) (lf 3162419))))) (node (node (node (node (node (lf 286725) (lf 3359031) (lf 286725) (lf 286725)) (node (lf 8117414157133615939724) (lf 7822239225953552613400) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8486466154191170060422) (lf 8265096213702441074752) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1117020816129425576) (lf 129753781469226) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 79791760605869320014209028) (lf 3482023) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 100617059360903) (lf 9298023790048298139676) (lf 100617059360903) (lf 100617059360903)) (node (lf 6510207049) (lf 76974940848136) (lf 6510207049) (lf 6510207049)) (node (lf 2007157) (lf 8560235113882099269700) (lf 2007157) (lf 2007157))) (node (node (lf 11745222791) (lf 864783498371137576) (lf 11745222791) (lf 11745222791)) (node (lf 63225878470707) (lf 7896161319033439420456) (lf 63225878470707) (lf 63225878470707)) (node (lf 135254360342678) (lf 6936714439023520940044) (lf 135254360342678) (lf 135254360342678)) (lf 16980598971)) (node (node (lf 12282175639) (lf 138549404860528) (lf 12282175639) (lf 12282175639)) (node (lf 1126003273486450858) (lf 7822284274044454305838) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1876163) (lf 6936741473815424745508) (lf 1876163) (lf 1876163)) (lf 8657969217))) (node (node (node (lf 1335443) (lf 3506497) (lf 1335443) (lf 1335443)) (node (lf 87971266216078) (lf 8265096191712208519192) (lf 87971266216078) (lf 87971266216078)) (node (lf 127556839325892) (lf 9150512912042392404040) (lf 127556839325892) (lf 127556839325892)) (node (lf 16846250155) (lf 134153036005436) (lf 16846250155) (lf 16846250155))) (node (node (lf 7379382255801213173892) (lf 3416479) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15637749925) (lf 9150539909450900865052) (lf 15637749925) (lf 15637749925)) (node (lf 50033618231379) (lf 93467615510536) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712114405) (lf 129757136912476) (lf 16712114405) (lf 16712114405))) (node (node (lf 87970662154376) (lf 123156241842220) (lf 87970662154376) (lf 87970662154376)) (node (lf 1548437) (lf 954858784151683116) (lf 1548437) (lf 1548437)) (node (lf 1810525) (lf 129751768203276) (lf 1810525) (lf 1810525)) (lf 114852675792889672658419772)) (node (node (lf 10268876937) (lf 819734300642869264) (lf 10268876937) (lf 10268876937)) (node (lf 12953559227) (lf 7379562420672666271798) (lf 12953559227) (lf 12953559227)) (node (lf 7047258181) (lf 7748515306650433257508) (lf 7047258181) (lf 7047258181)) (lf 3211529))) (node (node (node (lf 11074117765) (lf 3277139) (lf 11074117765) (lf 11074117765)) (node (lf 10805780625) (lf 9150341751067296202780) (lf 10805780625) (lf 10805780625)) (node (lf 761931) (lf 1008919573745631310) (lf 761931) (lf 761931)) (node (lf 138554371817700) (lf 1720402) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 11476885643) (lf 138549404860483) (lf 11476885643) (lf 11476885643)) (node (lf 24741897609229) (lf 1008898681950535720) (lf 24741897609229) (lf 24741897609229)) (node (lf 1744981) (lf 134149546344456) (lf 1744981) (lf 1744981)) (lf 16712130775)) (node (node (lf 7748434236364146507923) (lf 981884785264377910) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16577388723) (lf 1008911876090232876) (lf 16577388723) (lf 16577388723)) (node (lf 8389369941) (lf 90169885884436) (lf 8389369941) (lf 8389369941)) (lf 139104664527037)) (node (node (lf 12550627467) (lf 8265042144118633463824) (lf 12550627467) (lf 12550627467)) (node (lf 140750441906336) (lf 9150449853951027707962) (lf 140750441906336) (lf 140750441906336)) (node (lf 16443547813) (lf 8707628905994274553894) (lf 16443547813) (lf 16443547813)) (lf 3490077))) (node (node (node (lf 13355901063) (lf 3514795) (lf 13355901063) (lf 13355901063)) (node (lf 24741763391493) (lf 8264961085922410414108) (lf 24741763391493) (lf 24741763391493)) (node (lf 7315431437) (lf 1135024762163953750) (lf 7315431437) (lf 7315431437)) (node (lf 8657969257) (lf 8117414167024857743410) (lf 8657969257) (lf 8657969257))) (node (node (lf 85771370446980) (lf 837759151089598488) (lf 85771370446980) (lf 85771370446980)) (node (lf 61026049777679) (lf 7379562412976084877352) (lf 61026049777679) (lf 61026049777679)) (node (lf 134705007206597) (lf 8707773004689676255240) (lf 134705007206597) (lf 134705007206597)) (lf 16712130805)) (node (node (lf 10537345173) (lf 109964249923656) (lf 10537345173) (lf 10537345173)) (node (lf 1384601) (lf 1008922871206674476) (lf 1384601) (lf 1384601)) (node (lf 9298167940976811344028) (lf 129752305074196) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 2105595)) (node (node (lf 85837127663780156267462668) (lf 7084252369413516525592) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 954873085387358340) (lf 9150593969139103825978) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 9076870068535266164902) (lf 8707908129171172032550) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162411)))) (node (node (node (node (lf 1106053) (lf 3522871) (lf 1106053) (lf 1106053)) (node (lf 270359) (lf 7600923333064909127704) (lf 270359) (lf 270359)) (node (lf 40136939708425) (lf 8265105220901695832128) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117020815994978472) (lf 115460666966066) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 110511187370119) (lf 3309941) (lf 110511187370119) (lf 110511187370119)) (node (lf 8486322021408760414342) (lf 900805694897848348) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7583948817) (lf 81372987424776) (lf 7583948817) (lf 7583948817)) (node (lf 13724918087124272316500) (lf 134153572876356) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1187857) (lf 1008898686447255592) (lf 1187857) (lf 1187857)) (node (lf 12282388627) (lf 9298113868637915480104) (lf 12282388627) (lf 12282388627)) (node (lf 67626206978131) (lf 93467883945996) (lf 67626206978131) (lf 67626206978131)) (lf 16846250171)) (node (node (lf 12282159239) (lf 8264825971336519286800) (lf 12282159239) (lf 12282159239)) (node (lf 1548349) (lf 8265042160611307880494) (lf 1548349) (lf 1548349)) (node (lf 1892547) (lf 103365099356196) (lf 1892547) (lf 1892547)) (lf 17249050817))) (node (node (node (lf 2483101701) (lf 3195205) (lf 2483101701) (lf 2483101701)) (node (lf 4362346525) (lf 963853890657894424) (lf 4362346525) (lf 4362346525)) (node (lf 127556839325832) (lf 954873079682203720) (lf 127556839325832) (lf 127556839325832)) (node (lf 62129722712109) (lf 120959433146436) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 7379454317793767399556) (lf 3359103) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 32438747504683) (lf 8265123215508996046876) (lf 32438747504683) (lf 32438747504683)) (node (lf 120410953392339) (lf 8117333079141820743688) (lf 120410953392339) (lf 120410953392339)) (node (lf 16443547861) (lf 134156257230956) (lf 16443547861) (lf 16443547861))) (node (node (lf 3422724115) (lf 136350381572140) (lf 3422724115) (lf 3422724115)) (node (lf 2007189) (lf 100063074762796) (lf 2007189) (lf 2007189)) (node (lf 6241869909) (lf 8117414146134136815628) (lf 6241869909) (lf 6241869909)) (lf 114852675792886373586534460)) (node (node (lf 1946378251) (lf 963849490866208784) (lf 1946378251) (lf 1946378251)) (node (lf 139100906021021) (lf 900819988549009462) (lf 139100906021021) (lf 139100906021021)) (node (lf 7315693605) (lf 9002893903664964468772) (lf 7315693605) (lf 7315693605)) (lf 3490065))) (node (node (node (lf 7231862348606289805445) (lf 3408215) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15100813457) (lf 864776894657429532) (lf 15100813457) (lf 15100813457)) (node (lf 7315480645) (lf 8265105231896812109908) (lf 7315480645) (lf 7315480645)) (node (lf 7584210991) (lf 134154512400466) (lf 7584210991) (lf 7584210991))) (node (node (lf 1946263563) (lf 89619861700624) (lf 1946263563) (lf 1946263563)) (node (lf 59926403964941) (lf 7379481348182792060968) (lf 59926403964941) (lf 59926403964941)) (node (lf 64327135158341) (lf 8707709954294892953608) (lf 64327135158341) (lf 64327135158341)) (lf 16577781975)) (node (node (lf 46731190542357) (lf 900822190994817082) (lf 46731190542357) (lf 46731190542357)) (node (lf 1107986125593821334) (lf 927851479636181036) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123709890978005) (lf 8117306064141126238228) (lf 123709890978005) (lf 123709890978005)) (lf 9445872513900345131196)) (node (node (lf 1286173) (lf 927820695592353808) (lf 1286173) (lf 1286173)) (node (lf 1614019) (lf 8043681238323460374586) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 111061815083046) (lf 7047274567) (lf 7047274567)) (lf 3440927))) (node (node (node (lf 13745036271623) (lf 3260771) (lf 13745036271623) (lf 13745036271623)) (node (lf 10773348923200854310916) (lf 7600896313666168111132) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5302214727) (lf 1135030259722092640) (lf 5302214727) (lf 5302214727)) (node (lf 7986896947) (lf 134152364916786) (lf 7986896947) (lf 7986896947))) (node (node (lf 5301739535) (lf 89620667007004) (lf 5301739535) (lf 5301739535)) (node (lf 1360147563759845390) (lf 9150449844055423057960) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 1098999269653364884) (lf 120955406614536) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16712114409)) (node (node (lf 117108525670533) (lf 963886874261880867) (lf 117108525670533) (lf 117108525670533)) (node (lf 1116998272919339160) (lf 117655261069356) (lf 1116998272919339160) (lf 1116998272919339160)) (node (lf 1843297) (lf 8560172037099036901396) (lf 1843297) (lf 1843297)) (lf 2056431)) (node (node (lf 103914386186381) (lf 8264843990133075312664) (lf 103914386186381) (lf 103914386186381)) (node (lf 1630279) (lf 7896107289032050409536) (lf 1630279) (lf 1630279)) (node (lf 66528037642313) (lf 108863060230186) (lf 66528037642313) (lf 66528037642313)) (lf 3391789)))) (node (node (node (node (lf 1597573) (lf 3506491) (lf 1597573) (lf 1597573)) (node (lf 188431) (lf 7600959361861928157208) (lf 188431) (lf 188431)) (node (lf 7047028805) (lf 9298167925027583557696) (lf 7047028805) (lf 7047028805)) (node (lf 7181262891) (lf 129754318340146) (lf 7181262891) (lf 7181262891))) (node (node (lf 110510650499205) (lf 3424633) (lf 110510650499205) (lf 110510650499205)) (node (lf 57727112241189) (lf 8043708243428550230044) (lf 57727112241189) (lf 57727112241189)) (node (lf 925793) (lf 8117233999950018412552) (lf 925793) (lf 925793)) (node (lf 136905641320661) (lf 127556637229126) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10035172900632860393480) (lf 100066497314860) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 16308920467) (lf 8265123222106065813544) (lf 16308920467) (lf 16308920467)) (node (lf 138003542139091) (lf 9002776796880513089548) (lf 138003542139091) (lf 138003542139091)) (lf 68727732084845)) (node (node (lf 1253401) (lf 7379400270195359711248) (lf 1253401) (lf 1253401)) (node (lf 33539064438813) (lf 8265096203806836424750) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925283) (lf 115459727441956) (lf 1925283) (lf 1925283)) (lf 1157563659344150720))) (node (node (node (lf 2483200005) (lf 3162439) (lf 2483200005) (lf 2483200005)) (node (lf 6509830169) (lf 756690502258327580) (lf 6509830169) (lf 6509830169)) (node (lf 7181393995) (lf 8265123239698251857992) (lf 7181393995) (lf 7181393995)) (node (lf 68727060930605) (lf 115462009143366) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 2885902347) (lf 3506559) (lf 2885902347) (lf 2885902347)) (node (lf 90068884532266470469812234) (lf 9298167905236374257692) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 120410819158163) (lf 107761266884616) (lf 120410819158163) (lf 120410819158163)) (lf 8121147495)) (node (node (lf 10403094675) (lf 1008901984982138926) (lf 10403094675) (lf 10403094675)) (node (lf 30239992635415) (lf 954865381221548076) (lf 30239992635415) (lf 30239992635415)) (node (lf 6241869853) (lf 8707745985290935238668) (lf 6241869853) (lf 6241869853)) (lf 139105067180221)) (node (node (lf 3959644171) (lf 7822203192758487072784) (lf 3959644171) (lf 3959644171)) (node (lf 16980091037) (lf 963870383332311094) (lf 16980091037) (lf 16980091037)) (node (lf 15906709733) (lf 127554355527716) (lf 15906709733) (lf 15906709733)) (lf 3293461))) (node (node (node (lf 4765048839) (lf 3391835) (lf 4765048839) (lf 4765048839)) (node (lf 319523) (lf 963856087935975452) (lf 319523) (lf 319523)) (node (lf 761925) (lf 1008922872280514644) (lf 761925) (lf 761925)) (node (lf 16040943823) (lf 1998964) (lf 16040943823) (lf 16040943823))) (node (node (lf 24740957888517) (lf 927831143100301328) (lf 24740957888517) (lf 24740957888517)) (node (lf 59927477723149) (lf 819747498674798632) (lf 59927477723149) (lf 59927477723149)) (node (lf 51132995510293) (lf 107761266884616) (lf 51132995510293) (lf 51132995510293)) (lf 2039929)) (node (node (lf 10182981046450943836164) (lf 102265521045562) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 2039991) (lf 1008916274136809516) (lf 2039991) (lf 2039991)) (node (lf 121510733455517) (lf 9002758786880050085908) (lf 121510733455517) (lf 121510733455517)) (lf 9445872510601273245884)) (node (node (lf 33537050976269) (lf 9298113855443775946768) (lf 33537050976269) (lf 33537050976269)) (node (lf 1613893) (lf 8265096210403906191418) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 134151559610406) (lf 16577798375) (lf 16577798375)) (lf 3195173))) (node (node (node (lf 22541666164741) (lf 3211625) (lf 22541666164741) (lf 22541666164741)) (node (lf 1368103) (lf 9150422815860589019164) (lf 1368103) (lf 1368103)) (node (lf 113813011087502) (lf 6051162634893771505672) (lf 113813011087502) (lf 113813011087502)) (node (lf 16443662547) (lf 127555966140476) (lf 16443662547) (lf 16443662547))) (node (node (lf 5301723143) (lf 864780749122306076) (lf 5301723143) (lf 5301723143)) (node (lf 131403384938639) (lf 8265042157312772997160) (lf 131403384938639) (lf 131403384938639)) (node (lf 1761367) (lf 8707854069482969071624) (lf 1761367) (lf 1761367)) (lf 8389615731)) (node (node (lf 1237015) (lf 116559172206676) (lf 1237015) (lf 1237015)) (node (lf 32439015923739) (lf 1117015860944044076) (lf 32439015923739) (lf 32439015923739)) (node (lf 140752589652128) (lf 129752305074196) (lf 140752589652128) (lf 140752589652128)) (lf 8658067577)) (node (node (lf 103914654638221) (lf 8264898033328603856920) (lf 103914654638221) (lf 103914654638221)) (node (lf 127007486189767) (lf 9150485886046581620800) (lf 127007486189767) (lf 127007486189767)) (node (lf 108807456308923179341512744) (lf 127554758180906) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3440943)))) (node (node (node (node (lf 1597575) (lf 3375425) (lf 1597575) (lf 1597575)) (node (lf 1319055) (lf 8265069170114444247064) (lf 1319055) (lf 1319055)) (node (lf 128106595147973) (lf 7896134315027861192776) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726059) (lf 1540156) (lf 15906726059) (lf 15906726059))) (node (node (lf 110511187435657) (lf 3187075) (lf 110511187435657) (lf 110511187435657)) (node (lf 11342766245) (lf 9298086840443081441308) (lf 11342766245) (lf 11342766245)) (node (lf 6510157841) (lf 90169080578056) (lf 6510157841) (lf 6510157841)) (node (lf 139104933028069) (lf 120960372670546) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 720655664502898824) (lf 109964249595948) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1466517) (lf 9150593959243499175976) (lf 1466517) (lf 1466517)) (node (lf 990912328639266970) (lf 111060070252556) (lf 990912328639266970) (lf 990912328639266970)) (lf 68727329366077)) (node (node (lf 1261021641035644936) (lf 8264898028930557345808) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 68723839311917) (lf 1008901981559586862) (lf 68723839311917) (lf 68723839311917)) (node (lf 8929278100447367282850) (lf 129753378816036) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3219847))) (node (node (node (lf 10000343173) (lf 3342663) (lf 10000343173) (lf 10000343173)) (node (lf 10805813401) (lf 7895963154052764991516) (lf 10805813401) (lf 10805813401)) (node (lf 981897982089117834) (lf 1117002666804641864) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 138554371817700) (lf 1654858) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 11476770955) (lf 92369916026920) (lf 11476770955) (lf 11476770955)) (node (lf 1053944579064422562) (lf 837761893560320040) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8043744303020015894674) (lf 1114120) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 7986798679)) (node (node (lf 14161207443) (lf 864791194952532022) (lf 14161207443) (lf 14161207443)) (node (lf 1396180759362289686) (lf 1135009369000722476) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 53332555767837) (lf 127552744914956) (lf 53332555767837) (lf 53332555767837)) (lf 141304224653533)) (node (node (lf 12550643867) (lf 7822284257551779889168) (lf 12550643867) (lf 12550643867)) (node (lf 175930450911292) (lf 7600923351756606799930) (lf 175930450911292) (lf 175930450911292)) (node (lf 16443613413) (lf 9003056033251550101540) (lf 16443613413) (lf 16443613413)) (lf 3490073))) (node (node (node (lf 13355786375) (lf 3375457) (lf 13355786375) (lf 13355786375)) (node (lf 1368227) (lf 1134992876326191132) (lf 1368227) (lf 1368227)) (node (lf 761869) (lf 1135023662652325972) (lf 761869) (lf 761869)) (node (lf 16040714415) (lf 129757942218856) (lf 16040714415) (lf 16040714415))) (node (node (lf 702640716170477700) (lf 734172511369134104) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1433647) (lf 7822257249148155150376) (lf 1433647) (lf 1433647)) (node (lf 134705007206611) (lf 9002893888271801679880) (lf 134705007206611) (lf 134705007206611)) (lf 1693419988264583272)) (node (node (lf 10537312403) (lf 1008916278633300040) (lf 10537312403) (lf 10537312403)) (node (lf 16711606425) (lf 954876376337989676) (lf 16711606425) (lf 16711606425)) (node (lf 139103322218653) (lf 107762072190996) (lf 139103322218653) (lf 139103322218653)) (lf 1007735)) (node (node (lf 85835946946058649289785356) (lf 1116971880479064080) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 117111478853765) (lf 8265105217603160948794) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911015) (lf 9002893904764476096550) (lf 16040911015) (lf 16040911015)) (lf 3162407))) (node (node (node (lf 40134926082057) (lf 3375473) (lf 40134926082057) (lf 40134926082057)) (node (lf 88859811120682653817520134) (lf 7822284264148849655836) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 647241) (lf 7231754255613330292744) (lf 647241) (lf 647241)) (node (lf 16846315731) (lf 108864805060676) (lf 16846315731) (lf 16846315731))) (node (node (lf 11745239183) (lf 92369915838504) (lf 11745239183) (lf 11745239183)) (node (lf 130853629116558) (lf 7822347321140702724136) (lf 130853629116558) (lf 130853629116558)) (node (lf 135804116164807) (lf 81373255860236) (lf 135804116164807) (lf 135804116164807)) (lf 8255135803)) (node (node (lf 5838675991) (lf 1135026963804553306) (lf 5838675991) (lf 5838675991)) (node (lf 103916399583387) (lf 7379517380278345973806) (lf 103916399583387) (lf 103916399583387)) (node (lf 106994141370981130044981282) (lf 91270471270436) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 8658034801)) (node (node (lf 121508719730829) (lf 954846689523761176) (lf 121508719730829) (lf 121508719730829)) (node (lf 127008023109831) (lf 8265069192104676802624) (lf 127008023109831) (lf 127008023109831)) (node (lf 136904835899593) (lf 107763548586026) (lf 136904835899593) (lf 136904835899593)) (lf 3227955))))))
set_option maxRecDepth 524288 in
private def p27387 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa42161c261058513161ea84c4897f0f5425f428984be0a22203c3d1080d0c66131831888130f44204440587a21012201c3d1080511061e9844088870f4c22144c387aa130a761c3d31d853ea61e88fa89eff170c7a0459d84c23dfa00fc59d003d3d7e1218f5e9dcb097c7724891809622427e3c12500c20a327e2c19d1f87218c3dec8990f793f061578d849f7f0a2414785df05f93ef6767828f0bb610b228cc519044d1f363e682189f7700e41ed4fb982ae3ede7b583da8fcb22643f2485390ce214a404c89910113ed603082269f67091c0924fb18d1e3ebe1ed88339066223a6abc12f1679354e6a98d56849309241e34fad8f6e223a7d5c5c107d90bde3b982f7044d3ea603485e508113e9e13187070e020c627d2c107020600a21edc3c907b53e8e3c485709bbb156c2bb4d719ac638840eb8d229aab355426984cf1ad935566b884db1d0913061ea84c09aa7354c6aa84db1bb9354e26984cf1aa53e861ce853f178d3e7e11783930362078a743c4db09a63a1a6d4c1c901f6089a6d3c7810a7e31f4118886903c61f2641587c8978f08f45e3451183721bfc25385109a971c1c1c34d499a96369c6a484cd1b513e7602183ea999b176c30546d98f0215c436c8c9790c6225e44c889698fb08c429f857098eb31f464b81db03ba31d264bcc9703ae3222648c5db0c0d31f66488c7d03b233327b4c03f0149378e2e48f68967b0f2401c81551ed60f6a260c68309812a1659e8a8514ee0e4452e4ddf8d9e14226abcd571bc613446ef4e4f9c6a35a42688e4e898305142604bc78f1215c478f83c296970f4c314859e967b2f1c5a583931679007e2c7801f051d3e6e125878d0aed3e6626184bd031a14227cbc24b0aed3e5602683ec9f2704ec2614f919f163e327c7c31900520ae40e3838a9f1b01741474f8b8bc6177c3b9430984b60c225e3c397073a2f1a7c4c2d71a0936ce1ea813b0981353e38383889a9736cc6a584c91a9d36ce26b84d11b653e1e1ea84c090f3170c074483790f21ea642e87a88fe720dc3f94f8581da0bba7c1c70707153e060df82069eff18a406582c29efb0bec7bdc65d0cb2167a059c25901660ada7bccf791d16105473f4f798836103c74b4f778836169c1ed4e8388be116c2258e829eeb06242834f73843608840d54f7184b202e415b483390ba20ca7b7c131006e134c7798f6d8f6a05523dbc85d0f6d3dae41a87b9903a1ee27b4c04d01d11c4e2c5858d0e253b3e2f28ece9ecf040423c4f658f2a09441e34f638c9e03b41764881914a229c4404f6181fe048a7afc3b51ebb1e3c1e34f5b873e0f0a7acc77d07813d5e3f387d49eab1ff43d84f538e061e2c3b94f31849e3cc27a7c7951e9d3d4637486f10ee50ad605c82b48ffb227c3fe41278c7218d45bc4121824e087c0904f4f84a215ea7a6c101023d36b66d685b30b5e3a526d6cdad0b5636ba6e6cd91052a37327a5c14509893d263d3882e9e8f0f44031810b08113d161a18ece9e8716f47a0c04701d13cfe060843e9e7b07040de843e9e77192401481bb044d3c9e3c28f1b1e4e207c79cc8b10fe53cde6a382951aa13cd643087c3914e1f0a381c7030e02167a799c24d1e6303fc09242758c421982074c25d04e90396072801101d10a3612f828c9e5f03042204ecf84be3b3a796c5b90dde181a795c7050ab21d4a794c1b30a253c9e327827905dd3b660858ed89e4b03042214f238b6e3c8630e86429e3f209c432c86710c93c7612681249e3708f41e24f19808a04dc0144f178dfe06e41bd4f158aba15da789c6a10ea1082e07f824d02390826104821b04153c4626d812f02ad09b62d4826c9e1f0a541358f0d81023c2e3eb87a791421e9a784c1cf0ad53c1e12787950af53c1612a87d504d93c0e12a826c8f77213445887ba9e031d2c3224eff8e3a13643484ef784aa00d477b4efd84aa0b141374efb83ee046c06f4ef98e3e1a423d1c7a3111a1a4277bc2d504dd16662cc858507d93bd6269813102ad3bce2d9826e9de31b4c0c985069ddf055c3dac7d90dd721f43da46e58dca1bac3b94eed80920fa2775c1a10dc23ba63df886711353b9e0be86bb06821b8440388b1112502be3828520815b02bc00780ac9dc70f4c7714ee58bb60a8c1a48065051d3b8e31480cb08813b7e3878386826f04dc09a82268fbf3b7c3ef4ed98cbe11e23abc65f08f91d563aa87670ead21fe0338028907b217441e4837916221fa3cdc79b106d001e00380051db13b8641b8edf913e21d2448c3cf11211f9e44f87e69dbb114c7174edb8312089a423c7a3108d21de2e783f28f3f1e7c43b4ed986e619b418548018f46200241cc79f10711f8645087e09123171427583ec8fff1e0c1e147c58fe2221c3e247e98ffe22443f447ad910e1eb276bc24101ba080a324c18d032200a2322c6490b0619120c7c18f031600a276ac185030600a2769c7051da307042904ecf80d20a3a766c243078d228e40888b111453b2e045809500513b2606881169d8f343c16a8df89d8b087411082069d8706f40e0844283eb07b40fa822684d709541354ec18ece3afe0df83889d7b38943328e229d73308c75c8ebb987612644e44eb98922125423f89cc9847124c24b848318453ade0308065044d3ad602483ec9d670b341698d8488cb3acc6a084651d4d3ace23384631a79) (q (ReplayFast.packedGroup 6 0xe22876cd991caa0b5469050eb8c6e1cba874c2370341439e35c86dca1cb06ec100413f828604fc11350599d3a41646a04ab18a82150c2948ab0a1c712bc281489991323952870c6351cf1437e0a088b8a1bb04dc01f8174a1b715042a1853b155143661d98f5ca1af0d4445a90d5801e006407350d3837e0eac10050d1848a15742ba50cf837e089a866c1bf0715432e29e8bc6a19305a40d5507f8582195c83f50bfa17e31b2863c65f021611ea84ecd8f1a360b1c6f5501b830242727f3c391055e406a0dcc2af07221bfc0dc8fe706fa431640988209f0702fc3f647f1814204923f6c61f058108463278391055e0b6c3f687f11e72209417682111fe90ebe1d78f82a18708f47f350c1892e42fe2408c4aa17b06fc6a7509381a23412307c37d21260792306c60d0b02183a85dc03d01bd42e62578506a16f014c12b50a18cbe428285ac07b034142ce31382c2a163084c1be50af8df61caa856c5410a9a2ad2855c03f014d42a6181834ea14f05fc10c50a5832614227c7c5711f1e1ca2851c80f0ec9428608582fea13f06fc102509d8d820cfa84dced90b3a3ef284cc1c5044d425e3ca8578a12b1f240f250938f8e205a456c1b10dfa22b40f25091895e3bc27dec10b1f79423e81683c4a11b01247d5508b807e01640144e719cf635ac26d8e70a1130164052508784460492842c04307cd420e1ce9070a1031ef441183c4a0ff18a423c507d87f211da83dcccf1bb60a546d25079827a00a283bc0fb024541d6127878d0af507860a781e0a0e7160c7925071878641be0f2906d8f8e209a835d03307b541a610f857a9fdb1e347f65067837606f4765506581ba3cea0bcc17b02f20c2440087a0a0c706ec0de8028a0c30624284505f82fa06827aec24d1eb941760e082069f0706fc7c1505b837605841024d238ed21db43a94d1f9a4634742268d1ea0b3114471950578d961dca82ac70b071219f633e8772a0a7194c1764f8184863e02828c5f90faf1e7c3eb504f8faa19b4435504d8e1e0e2a825c7050aa21d4a824c1b107260792823c3a11eb140861cd9020a08b1dbc1c5504383621bf41be50418c3e0afa81fc77d207b0f0c395903b911a208281cc2af06f940de02483e6a06b0be417f8659058540ce3ee8834a06315442bb502f878240b67e981a0a057028409050298e221492813c14f033940962928523095e15b2811c6c1030213f2810c1b10a8a08c443087c301a6079280fc0fd024922b639587c98f9222b280ec1010249406e0dc86ff06f9406614a8116a02f087c11281aaa02b0174146501388460492808c5db0519403e2e083e4a01b3fc41e1500b82fe0682804c2450af5401e0e08522a00b088c08f5003836614e4800c6fb0a253ffe3a384f49ffb0fd423b4ffb87ea11ec7fcc7710a113fde1178ff58f0e0f0a7f9c10102453fc63d788269fdf03fc17e4fed8abe3f427f5c3c305ba3fa63f888249fcf1e241e14fe5836207927f1c03d1fc303040734fdf88b234727eec7050a453f6e3ac83c2911320a44444fd9849615ea7ebc24f0aed3f56127857a9fa71efc4134fd1848a15da7dfc05901513ef632f82fc9c9f35547274fb18b760f927ccc87d0f413e462b8872b1f1f22344304f898532367202cc05900b6089a7bbc5d91edf16dc3034873843221ca794c01901493c4e2d88fb09e2321f42bf4f0f87ea142277fc6fb1e513bf66c885b11b413bee3bd8ef38a8a15c2764c81106f522e61318f8e916f0f547cc48b584be3efa459c25f1f7922c612f8f90915f00bc78748a78f0215c2452c5ab1dfd22861168ec8913f00c47bb43ed87a60fb244cc2d31f11221e12a8f6e856b185c15a4877879621da433c0371de521762d98efc84db09541364859807a3bea415c0391e210ade3c58f1284ff096415b425784ae09fa13ec25704f909be12a826e8617096c18544ab879a12aa1f9c3cb07e51f3e41587ce905320ac414480f9056203a10cc86704311f1e43387c69083219c420481d90ce21623d7c8670f5d1efe43387be8fbb20743ee47ab903a1eaa402c81d1009003642e800c909321744244885910e22123fcc8870ff11fc644387f090a32264428488d914e229242bc8a710ad204e45388128fdf229c3f7486f916221ba3d2c8b10f4921564588854909b22c4426481191622042403c8b1100d21f643e888c903721f440d465591421952435c89f10d51e6644f87989087227c421476591721d9243dc8b30ec921ce45b876490e322d43b2486f915e1d9232ac87b0ca915fe437857e90db21b42bf486b90d615fa3e9c8730afd1f46438857e84331f4410c47cf8fa608623e5c7cf04311e963e58218801b1e9400647a18f4200323cec79d00191e663cc800c9f9f012c2748fc8895b0f342564fab879e3eaa7d1c23d1f453e761e78f9c9f1b097c7c64eb5879e3ad27cac3cf1f292d2e1308b4a9f270f547c94f458bca3d1278dc7891e353dc630b8f709f9b09347b04f3d87a63cf279fc3d31e7d3d2e3418f4a9e4b0f4c7924ef78b5e3bda78ac2451e293cbe1e98f2e8b3301242cc4eed879e3bb2769c5591da50af613082bc8583098416042bf84c20afa7e5c3d31d690fae1e783ea87d30f3c1f443e7879e0f9a7e4c3cf07d90f961e783e4887f0f4c21f443d87a610f225ec3d509790a3e12f828e8517097c145429184be) (ReplayFast.packedGroup 6 0x338a8d6c31f063608127dacf8b051e06147da51ab8202089a8d4c2350339469e2968570a34b18a406585590885468e32b859ea10708c43c49082a34302fc161519f8f161bca84cc2471b524264880519d84620792824c22f209120c641884be9deb00dc77a519b8cda0c228ccc67709893bbe01b8eef1e05465e8739195909a224a15ac25510ce3d5c15a519389062c0259ec5c51d691ece01c83db105a1ff4097830921e22cf23d3c7a70f6545d601b81549e0b09548ba886b000a3c128c8c2a11f19463e2c985850c8d453601d914c907f02fc16047ab8f5620fa785c0531e1546362e08eeca31705c407248af80a622ba7cac5c91f29174e23785d284fb1744029829904f9461e30f82c2a2c708f48adc7891e3f0f1478f8fa2a297012c7d545d380ae174c1f94ef58cd63d5477a50f3846e1e042b88c970dc1414e0bf82370ef63f142b848318b0a452a3d1c7a3106140f62c0915aa00b17047e74a21876e1d3a07bc497144103ce07980f70f313eb644b86e08e4f40ec3934f559f5a1a427a5c75306521d3207cc0f920a53c2681d87289def04ec25f47b98cda04bc1ed882d106a20c43fe87b9230d3a6e1ea8f4a9d0720bc3cf88350f5620b43cd91629aeb017c2014d3d8d7205fc3c183c510461ef44288897034213f420a86e09a3f1c440e5838a993f1df4640c6fb207921f67418d1e90931504424484b8a7a1a34424c8a7192e1b72423c3ad1a9d121e24390f315111f86097866d02aa1bae7aa830a8d1f086c802461386e20b0a2f6c2c7196115fe18587e9016514362ec840489ef212440144ab8c3e190a1f1c61d08810f86160858b05190f36314844280570124021804d009617142e083e107c616ec01583cd09a6395a015cd7500560f3667f84611aed00ae2c185a10b0200ac008800f0fc234f464f866b02620f3412a8e9b191a17b425584ad09ee142c20384431902320c2e786130a1a15fc644887d0dd61a4477a87151e1117b612a884b108e210c3ee888b04da219c348868f0bda18c42bf4e9b99e619ac0988ef70faa1f6c3ec88430f6e21f42568ef50d22229428581cf0e2a15ac6774d3d8cd604c42c185a11a7a462c14d8f030faa1f6c3ec88430f6e21f42568ef50d22142c0e781d90e2a110c2b58ea708aa3a6a8c5c4611b713abe2e7841500aa0fca447cef903ae223c3db8ef48167185416780b29a7b19ac0988d0905363c0c3ea87db0fb2210c3db887d095a3bd4348850b039e1c5429c856b1a791f866a184611d5d1e763f0879c9d5b18d46174d759aea3ab409885a1005619ac7558db71a7e095416a918b10ce12b43ed87d90a161edc43e8ef50d2222940e787150ad63a928c5c2551096210c3ee888b10ce18f43484f6d9eda3bda8c4c6ab0e9d4606099830b230209ba2bec03706e604bc13f87eb0fce20043ea830b0afa09ba8c3c87d230b0c2c415839b0d21460e2d9866d1e060c248c0c7fd0fa945fe3d2881ea0e308bc838517b826645ea8bec5b5007609ba8bdc6710959002e005830aa2f31e0c36e83c522ef20a444e5175861645ce40287d2a2e31ff440c516f8f060f1259fc3a1167d45b62c185930d6145ae010801301c545a600c80e2a2cf008407351658b6e181277cc4d30cd63be28b1c41d0b9e01542fb8081091e0fca41bc081106e17da899c373226545862e785f6a2bf07ec0734f498b6e190a41ec03107b63d2404047d1907a1f4241dc7a31075457640487caa2b7162c31f51598d5a19128abc5bf0d62164c31f51558b02454e2c58642a2a33ba40ce514f89b6355a8a6d06b1e051f5e3eb85f6a297004c7e450518b524144136514981f20862895c12f2255451e2f280690521451630e8f24a28716ec7e751418a2a3c9289fc05f080d44ee2e2913aa27b19dc358513b89ce3ad289cc1450d060c6289bc04307d144d62dd8eb4a267000c002827f0fd20c2a898c3730c2a02ca897c5c1224144b605f82bca25705543da826ca25317147ce5127806e05543da8f02a24b19c409984aaa247010c21283e8a243010c7e4511f80ba0a22819c6fd10dd201e403881e84d740cc135511d84c2097c17d467d8d0219f2395c6fd0e55446e069822d03c944662e28eeca22f1da428451158ed615ea889c57b043e11e2888c1890355443e3c086dca21b1ae40bf84fc9e17020c7858f0290ff089c09f887ea217072c38885209f1f1dec7c7510981f603f401451078aba44163c88fd0a20706f40dd9101812602240144ff19fe20f12067c0cf035e079284bc1b10dfa0dea128c251212d43fe368834ea1af1e442bd50438d8206041a04fcd87460abc821401f849a03fc7e6801f05fa0be43b583c707620d8486b50fd8a8a079287dc17f0d7213ea87cc809102943de2a688aca0f30c0c3438332915b0e6c456401f849a03fc7e680bf21f20d8487b80dd07620f1c1a88767003e3cca407c80f10d1007e00f826100ba3e34014858b03760b0c83c8226a1ef0d4487b50f985fe1dac1e383a7206943de1b08fcd017e098407f824d21ee0f1c3b3876b05fe007c799803d00ba3e34014858b0586070c1898388a1ef0d847e680bf01fe0e9c81a82c30b160a3c00780e69e3302fc1308f18a1eb02fc07350ef8d761b6a093d0ef024e2dd2243c49d090e2a6a879c48b151d43c60be86bb068143be093863d18dd41e613082b920f2))) (q (q (ReplayFast.packedGroup 6 0x110294dc22f25354c0e05e80bb044d4c060318404a50f02f494352ff8c460b02903d1dd240d4bf60638226a5f73e2c14852f98e9a0cc43a952f783d6039a97ac59b0985421e10d9086a5e7435414852f1a51613c2977c41b190d4bb602280e725d700840ba52e988de2faa973c7770a8215c2972c543178d4b8e3c192dea57b087495e50fd82ee0d3a3f8c1010fe1218643085708f5715143d590fca5c3188c15f52df873a053c2a49224a5bb214c41352db873a053c2999224a5b3154412852d787663d9296ac7770456053c8a8c68d22a14b4e2f78eaaa5a3156c1284da79f8a084c6d3529d8aae4a726d3c14f1b4d4b3e2f482aa923b247c48e859ea59b175430452cb803a1012964c22f07423d648bb92a0a58f157c1db8752a44b08ac91283c0a58b053c11a83a10a963d64912c823104e1ef43e39224a2a305f435d9150a29306c48a452538d5a494a8b8d17107494b0e7a080e90082048295ac1bf25694b060e382c0a57f089409252bd844a048a95dc4b10a0d4ae611080aea56f165433052b58ede0eac86692ad04011a6634c874ca567129487d52b18c321902957c1bf07560c341c452ad8c4620fa912d225033928863b7876b14414aae2ea8606a553175430252a78c32190a8d1c65b23454a9618a8388a547296c1d08b7ca5431ddc34686dc804b005c01280e6a53f04dc0ba529d896a3b4294dc5490efe1a3431a83a10e5e40ec1e0529981423cc294bc1bf108d4a56196874ea5271dbc3b884b10d3a1a12948c5ef23e94a3e193874ea3ab0c948ea528d808a05d21eac3d507a2140a945c26307aa1a0c2cf4ff9843a3fe2472c8e311ca167a944c92f1262167a943c1f101cd4a1601e80aaa50717c493e4fc5846e053c7e28c7ca50317bc2fa8ac8a4ff098412f91ec8dc712e42b246df8dc61d6c36f527d8d721b8293dc4b10a0549e60e08202a4ef0e5437e92758d1a1ca2086c10d044d26561188994a49b142492685029fcb030c1604b8f971e12045c5486190c203643e18fe49f9b05fc81747cd9f9a06c440987cca4e70e7c7ac520d8d7648348fa5271a4da124423f8b60a4df0e8452c526d96ae12045a75015814210c27e3d0151f8d48166689205055549063bb868d248148be3b58771245d49ae0a781e6a4d315648035151a2a21b723e4c63d0a9a079c3e4872ea4cf034c528526583260d3a931c18109f549862fb9034a4bf069c2184f3580da0aaa3d5cf350ae102063d58080a4bb4364322525b8ef614f42b852598436148292bc241235549562a283a1178d494e2b08750a4a3156c27a524f9fda1912926c18d0985492e1868846a4930c34423924784420d3a8ddc17d23752afe51b8393157d3f9611883971fc949160be819ca44f0e5c9134f119e221a42773c5ef1dcd490e09b8194a483151c397523f87ba1abc2e5523d87ea198291dc141044d3bae35d817d1dd533966728ce708a23232672c44f19c948e63c08ee983423ba436e5237893a26c2773c77f1dcd48d635585caa467225c36d5231843a15ea745ceab1a7e119c745522f8d4a1bca916c857104148ae09f84c2a12b06cc84a90aea45333cc746840f1d314626127876b0aed07a6127911483cf079c10681e8841f1dbc3b5918883473d945ba419f8346083c0cf52278362369a912c21303c5488e3b5922187623b327a3cfa91e8e0be2083c405020e0be28fcc5830b023d848fc521f8f0640ba581cb0309022c728fcd1f9024548762a78250a41f02f4907521b8182038a90cd20300b1485e60984811801482e0e5838ca3ff18f462049d980d20a32032c06524151f7e02480e68bef040c8ff427d8ba209f43ef85f6900f1e0c11a8806939f273c24089d89afb08d47d64d6f8d76212a1bfc22306fe0be266dcd6f19b635f27d6c3c11f5a208a78acf1516d1485600880190155484e35d817d10e5484602e805b069d483e0f780dea41b40cc449520b86920a3a904c63516b9481e0d28508a40b01a42025203817a07bc073520180aa20f2403d0f1100e0f02817c235205d0dfe1bf80c7206947fe05f82f8a3fb07fc27a43f187e213f28fdc225023947e60808660a3ef1dac3b886f2a3eb1aec37051f3863e08028f8c42300be14328f7c6351599220e44b8882a3db03fc17c51eb85e619828f4cac1159a0e5455f51e781fe47961208124a3c702fc07151e1848208028efcac90c7a2c9256dcaf107322b6a8eec05f0809476e592839f15d94766336812f0615473e2c18581239d475e57883a31471475618e8388a3a7090408e519b825e466a8e8cacd146e0e8456051cf85e60a3400c82c0a39b06ec0a351818ce246027b6c0351ed9212e3bb884a911f16ac447512b806e44aa875c77921d543f611890fca34f08c48d351cb806e3c0a898c2cd226147261ce8ff6a12f0e6c84b5047845e411a8e3c78d1bb9227e1e4889e90cf095443351c58436088c09151c380923f8277ac4d31de9470681a82bca14b1b4c85251bf8baa175c3b951238b76448a8dec5bb1dd946ee35d833ea37302fc05d82fca36f09142ba50c9847e432273fd1b70832104c73f51b799c2103466b51b5855202b28d9c5dd080946c603182269ef3124424a849313b135ee65f81151a41338e12080fd044d336e26a84db1af533467bc8cd119c6104466d4cd19ef2338c66851af825e3bba671c417081a) (ReplayFast.packedGroup 6 0x2e2612e827100512dc63b7876b075a347c3a787530d5a159259ccbd109262f92509d07103ca1d643c387c11d922f924f7ca8d09262aca4c1cc191826260c9134861875a0e2a3e2c1b303622f3a0f0c86113ce2f0c5408b89168e284c6098c070362036431c82af03c21f1416d460f871e0eb41db89e70c1e21869ad849710c1183e6088bc315022e245a381b30dfe0364157860e83a32eb440f8811104e20743e3934f01ae2f1c96089ef17c2074406c8b711672112c37f851297c341240f281b317c137f611a88b8941b4ad419190bc93cf279c987486198264c5c74b88608c9734c46fe82c71b49146677881930a31035e3258a0d150a207c4108825178e3ce43f7888516ee31b431c80d68dbf1e0c36f83c4897f04fc25f52e38c72084259dcb3b14b60e4453a52c7802a008c073515ba306456a5dccbb91879253e5f9849717e9247632d86570ede1dac3a7820f0d364d7c48e859f12be253c1c88bc6a40b1dbc3b592c6a3cb18e482c5183847a08d450d4f1fa3064c2477692ad019a43545ff930b236633443b7876b1e3e0ca43a95015984630ea78fd34f0d5a149c3a485651a3e405454287831e3e2ee28c1d3091dda4c2c066876f0ed628843a7874d21aa0e3c1d68527236633445ff9015975a209c3e38bc71d072a348248bd0977330b45468b5725c6286a5d6d34f0ffe28324f4c235045e27a24c1ca15262a2a0a018c3670c32260c5d680310c860edc12080ff24fe1dbc3b585870d561d448f28f610116025406d81fd264200a25d6c2730c8522e63c383c488a3348471684511c7d00c6018902b0c32260c32183690cbe00c409088b906c201b41a9862d173e4d3c9ac8bb90b821aac5d648b9930600c407f8121012a022c30c864306a61aac2c385850ed6093c992876f26364a7c199923b117100c601886190c8617042db90149aab04bc8c145f79c5a38e472b8cbf00aa355441e4031930600c404a80e7054217da018c6191306043c321865f0cba0a4c2d082730d5617042db920505564c449aa84c71ca638b471c8cbf00623a0c44f5355a5da38b471c8cbf1cae358402a84db1079494e1db876f0ed6494a8fcce511c5a113471f508f8822105c714498386ce18644c18643076e090495b876f0ed6162413993090d5647e4080875101b607c40fe8125044e3b2c09e833293070da44c183610c32190c13985b726c202840f48b9e9773308c6368bb914623a5c0be908e9307186432182730b6e4d8405086190c8609cc2db936100da170435585a106c218b40f49359269e0a4c325835313062eb69a7876f0ed6192c5d685270ea20c9c9a78bad0a4e1e0c1e28825110a208c44b84f526a92eb63c18f1e93071e0c1e28825110a20843f78823112e20243de898305b217bc50d905f17594d86155812106a64354983522796922a0c5e2922718114d7e1d68ba526ba098c8d1535d875a0c545d247f986821fe4175486196922a0c9ae886117894d762a18a82a6b7306424b8c14973f2e7c782c493092e2fca5cfcbf50922304a441c8830cd1260e3c18bb915662dd45188b9f1306036435d839d05b6201c8dd82b305ba35f436e82af0ba219b47825359955a28325d0c8850cd12ad69ab8a730722296216cc7870cd1035e5d08b7718da2ad45f387870cd20abc10882eb05b2035c2e8905096770e741c98b3aa6af0e741c98b38a6a31d7c1be52c194e62abc52c8fe714c52e966a592c11a9d27be3c1922513dd2ab65d28aad092e150c55c4a0da69e28325d2c82710ca3e8c556cc6d092630f2506c3bd078a1e1c9a849ef90ca1f1c2b88a0d1f3e27ba533c8270f8e219441188970f062e942b88aad01b2299a27cc6b909f14d563c193550a864d5c33485ef0a9230b29abc54918ad4d5653384910a762a2a5d2c7830ae2299c8248ba517a24a445f24a678f06299c546929115654d4e98180e6955b1e0c5968b5725222dd2534ca6920362ab29a8cab9073a2dea9a7c9e7046a08bc4f7534d828a13c29a5d23b06314d2618c8332a68f1a6c7bd53458ede1dac98692a90e9d4d0e85c8568896b12d42b6523d8bba48f2109c21306f545de2aa874c9f1f1a3429e8f8e9fa3154c7e846998aaa1a6236fd1770dbd086e10d857aa68305c41044d2f81a614dc6974ef38eee3bca99fc55b0ea14cf634d8332a64f1e0c99347f98ff2202a99dc34905554ce62428c46a66f45dc873531b8ede1dac2ad931aa66b1d7c4468724a66748ec0145331828a130a997c5510e994cb635d8de088031004035532b802a008c070532986221a1234cc76f0ed61a62967c277259d4c9e3bb8c16a64b1d2c7eb51f3837e47cc1c453238b7e18fa990c333247704f491d4ff3849e3fca91cc23724714c7e01d80371ad94ade1e892b6a63b04ec0ba531b8d5a1d4298cc5dd08114ade1e992b71f5b040423b4e978f021e0c6094a9989062a626f0c7831f5935f63c18d7c99c301540298de08827104c20e841119c1104e67884131d2d2ede35c86bb176d279e11e8231046e279a954c5b925514c5e6098237142947ee10e91faa61316049845315829e3022989cc1b15060e6c5e2531180d246ca95fc21d257d4c3e509822b15014bc633c92f0a42f1e0c3c38c3e97ff485c24b848317fd4c362db92a8a6171dbc3b591bf25524c262c18660a56f163c95b53078ede1dac97d53058c42)) (q (ReplayFast.packedGroup 6 0xeb486a869913de16ec2c19309020204945e58fb308ee093c2aa914125da393c6168497185d27be29385d50062183486c850d262e197c114824f06ae27bc5cf8a61077a209c3e38e83233a412410a8bd317063c9c5d149efa5fe27ba5c7ccbf1ba20a546cc4a63a3da0d5c1474699890e00c42ea86090b763caa2bcc5f10dbd121e95a8a630d3217dc018848704820edc9028125264203fc7a092ad09f249c2243d2b514c61a6499285f721b20334018876f0ed600949638bb91e822f3c1d685791e623dec5cf9271202a308c34d848703621d3429390828af300c42fb9325256a298c34c8bb91e822f3c1d692ad0af249c46118b8f258228341578d850536329a2bcc76b049e15e42a88be0979f4b1c0128e3b255a13e45e88b5897734cc41074699a57e421c2fb810123563ecc1208fad0182197c95b8bcb21b21dbc3b58771258e039c023923523461a6c34c874d0a4e467c5dc4a638bba4c5c1208a6321aa46ca531c5dd262e090412783d1256a17dc3b7876b258e435453184072666468c34d874d179e0c6c94953338bba4c5c12085f707a24b1c53192b526631aac19285caa64b284c95ac5f7223228848c4d1c317cd27be5678ae715f22b0c1088adc8bef00c491785f7076e0e3c86c92a70b8246244f78a13202a2e7c972848693df00c491785f7076e4a9c3a3865f0202160486a828d21b200c43b892bf1f66467c3b8831b13dd4626018922f0bee1d2c8c4522f8baa16dc30450a995c60e4c5224a6785363c32509ca13082e107465b4a139986106471849ef869e0dba2fbc76f0ed617dc35687510a4e494c95f908703d2436495390d50b824c84114824713de46cc5f292b493df4a9c2c0925321aa0334018876f0ee2197c7c1828d10c248bc5cf935922de1e0c413886514ce42a42b88a1326ae27ba2fbd08d257e07a40188f7f021e1dbc3b58771254e16042d086ab0ea22f3c9908241048e4bb419985f70a121302990d2bf210e04948d580ff26112f3e29390d90ee24c5c1208247233e394c5e78e2ca62f4afc843812523564c0298ac4451b292bce57c848315e517de66892ed0bee4c4665f8d990536394a539c39314e5308e6118bd292bf4c2c4af930f892e258a985c4910926260297fcaf90c722b0a97ccb1d178e2bb2971c36f063649925e5c6571e4a3eb25c5cbcb169e0abc5c552c195f22bcc2458af6a56b1dbc3b586ad0ea2149c8adc94f22b64052913c4811849479657c849715ed42f6351919e98ef31e41648c768bdb32342f68ca0a11f014c786504f8c460afc9ae859e9d8f0b247634f1f80a63c7a6dbc5a31b6d3d2e17992fe9e5732fc20c8e2c9e3f16bc786c02f1e1a3c0a13ac47104e93b261319332982700e426d8f1294db0c843a746838d064cc24b3c5af1e05247e2d68dac84b329b454040d79caa37cc72b8e531a4238e48768d991ac238442d182590c2a00cc1e585cf209e09ba018c36706d2035c32f865900621dac48f83b71e56259a48fc0d70062247c32c865f0ed61dbc356874d0aaa259e21e8be6923f304c05080d70cbe19748ee809524fe00c41f38ec90d561a6c9548f7b17ca0f4c012891f23ca259a764cc1305521dac3b780310e9a149c609809501420f9c06b865f0cba47741b08bb98ed63f545f28bb9129d3ace1a981949c771dbc3b5874f041e4d1a27ccb7109f137be16482b49827035c32f8659006204847978be79caa112471f4a0d9b3a37dc1648e5e81af0da406b491d9bda0b246c8460f9b260b246f740d781ae028404a83610062183c12083b724a628849028a0d268a0f9c9708e531c5a395470f8df3059a1dac3b787530a4e4adc5cf8417123a49c2307c0d701420d8401881e90c1e1aac89b8e2d1caa2f9c2318e5097cf1ab435591371c5a4aa47298527179f2e7c20b8bb9a2b62ee2307c1d10ede1dac3a7874d075a183a5decbcf14f62d041cb8bbc97cb423c718840d1c75035e1b4803101ae0edc51089e70ed61dbc3a98f2b024244ec5f0cf3f04e12dc67598df9058a367a4f3c24120391986311866084e339540f0ce3f089e38b20e8d34f13cd035e3b58fd502420d84018827103c22f7c984840b255a2dc4149852701ae07442aa8eb516733954556c4591c59035e293840b255a1dbc3b5874f227610c42f4876f0ed61d3c3438b7101ad13e66f58e250592363a06bc0d717fd078609092c7256e00c43b7876b167200c495b8121258e298c138840b0ed63f549568b7106c20a4c293874903a215540f08527071e1dc495f8f0f02424b1c066876b1faa4adc3b7832506364d8430091a31d6a1a1421484a507de13e2138c121258e1dac7ea92b706c200c43b78f1f04e208a45318aad0e9a2f849549360955b4ab45b8860f8a4e0e3c1a98be50aaa2ab43074be5871e0784556cbad14ce2ab2531c76f0ed61d3c1078a6297c31dbc3b592f883a30e3c0e8860e83c30e3c0f04b3996721d325efc76f0ed63d2a06bd34f0dbe035a59cc6ab14c71a6c8d14271a57e421c8d5812126064c2c073827126c1284e9a78bc714c62ce40d88a1297a3120c5a74bc3892611fc54d4a6d97860e5c5a34a6194c22a3c52892e314d92f3e5e7839d07262cca5e7ca51072229b227ccbc714c62f1c5e787871fee41c441181b110a22f7c27c8be6979f31b45f2878314e706c48384a6394c62acc53992e314b1) (ReplayFast.packedGroup 6 0xf8c12083b71fda1d44293894f0cbe04045e18cdb220632660d28226929f311c8be894e87c74a9c2e186ab0b0e161428c802500621dac1f1865f020232647ea8dbd048e024c0d381a506aa022411383332696071c7644dbd8ede1dac95386ab0ea2149c5e185c3245e336e90a87ed1971326601883e30cbe00945e18101254e170c2e085810ee2146491790bd0ed61d2c7eb8c99048e024c0d282272406471264cc77125c644fc6e88d991ca62f9414b91e487c74a9c2e186ab0b0e1614012876f261203fc1f18cdb048e024c0d381a506aa022464c822699b71dbc3b592a70d560f8c3a88527261203fc28c80250b0247742e185c10ee200c491790bd06de336c127931b21ba0ccc5f28e1f061a2ef266dcc4722b50f8e953930901fe146401285810b86170435585890b0e16143b88031245e1dbc3b5874b064e3f5c27a83e3048e481c0d2909906aa325445884f515122c0c7d78cdb0a390f8e28c874b0062009490a83e323f1146686c8025012e00c443c851884eb137413a46939cae35843498e2c8a3318647a48f471b7a009404f80310ee242f41b780310ed63f54293874b0ee2146492492e1197336647298df31c3e3744162829719711466649874b004a023432f80ff2326090492992a70b0a146477891cfa632109a8c9c0ff0ee249240189261157f36647298d211c3e37441688297157d3d1e3b586190ede3d1c8c94faf9f5e3a928cecd991ca60a5c6e84f47804a027c30c80310ee21d1c7a3836f1e92467a7a3c31b1b7a3d1a7d7cde5052e36d27a3c771069e0edc0128097254e170495e8fe123f136f6012808d0ed61864018876f1162177c0328c23068636f41ab8f6f1f5e1d2c3a28c9306663d1c8ce86429e8f197c3b884e11e8d46762c2865f004a025c04f8771233a3d1e2838f47084d46767c985592639464e3a886ab0c853ebe95385c11d0f394422b8e2c9aa7124c58e4c478926124423f8c469a93170489b4c5383423f4c1de44718bba11c48ee4bc380ba308a560c2210a41147629b854318a50736064851d03992a265e18a88957f2afc5604cdb9aa6352414b8cdb1d0e135c74946938b6200e426d8faf0d252c0e5818497232535a68ce8d6909aa357a8cec4d909ae38d28bed163202932866528ca0a2cf1dbc3b5832f251d45061b783570ede1dac3b88ec7069e0c6c3a74a899512120c54750df849e3d32763cec706dd42a62ef828a85b30b6445c508389ba3e52835c30d1a95413e3c38de69f1342a45764f6d8bbe47aa793c2f314d934561688d149e3f16a420a80551e193b1e190834e9bcf053c9124dbd84c200c42ef91cf05e64adc8274d099a12397a6c3c76f0ed60c9494a4a6d8ede1dac5364d39859e0b5c6c34a6d8c464b841d68a6d17493426662829b1b3d326e0978f6c98ef326c63b4ca59d8e36241678d0899370b3c16a8c9a9943381c6a082c71b71312623084491a712ad62418c4884ab09546f38dbd052a33ea12ac25519420a5c65242558536095212ccab504b1222612391fb03550b6644482d89dfb2bac521839d158d37be5738ac3073a28ea6dfc07f0341364e2fa85f318b934f611a8d3c9b072cec5a44ced968a29541c98b3699732b048b18ac69933437c1994c95827e3e1a012c0250241324e2e092a696bf2da45b3848b16bd2ee68be85b5007641aa531c05706dd121e2d88dbe84ab360c14c8dbc841f091c0d5405786860cca012c76f0ed62ee401280570e9e44ec3a94057865200941db8049079e2ee410780311e82121c2058715021e1dbc3b587710e9a3ad486a92c701ce3f3c26384dd016209d453186d7233e107c18d8d9904aa324c6638cb91946323c65985b30d260f2c02b8037025e3e62649cdd1056a17dc5f0c5b31cc5298e018820f004a0f3c1db876b0ede2ee43a690d5258e3ad426e82750092298488483b31f662f8213ac76f0ee2177c1478c2326523dea012c4870ed62ee410780310ede00943a786a3255610c2012c329076e083c5dc84870ed63f543b7874d14c6175418d92c721aa009421486e304ea09c2371c76f0ee2197c7bd93190d0a4a4c3714c238bbe0a325f0c31b0ee20dbc95f834e9773083c9534b83852e414241acefd0b6616d471a4519827e130c28c8f868b4316846498c95099e32622d0c5a109b6134467645a199be134c66a42b5852a423a107c4870b4216ec21786ab1706288424385a114c20f742c2876f041e012490191c30ed61d347ea85650a4a3e1c2c4858722123e542c183ad234248f47d982df25da0ad22d0c4870b4216f421845a18b4210a424342b5856a36622d0cb830b424c243eec47104e116862438b832642091c95f8583041e0eb48d0876b0ede1aac3a68a210b02102c3b882df0cbe3d1c7978507177216846628c9d198e32ec6538def191d16862d08d98856b38fc72b8df31ac22f4415a45a1805e160c10783ad234238b435585a1179e0f6c41a87dd04de2f466f982c91ca92f3e7168e5709b635825dcc04509c24c724f7cbb9198627bc64e4bb997723e246bf4bb985360a546e94ba39b2648046c84b838b6e1704531c431090d2986009916693df0a6c14b8ca28d33331464e82c9194d17de14a8f1e890f17dc24385d5006218242c1820f075a468430686a31442435453180cd090e17dc2ea80310c1218343518a210ed61dbc3a6820f071e)))) (q (q (q (ReplayFast.packedGroup 6 0x166c358499f933e126c58e52b58b721ac21ffc65b07fe11ea956c5c507c949c61e985bf24e140363b5876920193ab67568c32838b071401452ab84823d321e0d06d07813b1e763859ea09f1e34827529da26e0482814c1cb20511c36384870d0b3d4a56080847a819303242215293802a009c0ba528f80224baa93dc7910ae549c630e859ea4d341d432250358f2240d2055c05f084202aa933c553236d494e02f8426a47b13847c95235818200a2917c0bf005148960088fc8a42317241f452078176030423c52058086109415480a8a40319c41844f978f223e5a8f5c24d0fe11b263648772879b032c1e650b380d242ca8e7c24b0ae946661db8754a327005401180e2a3133adc148517d81aa499a859c5e508093d5e7ab826e87030e048595167a2ce0bea504c079141119fe33f867b0ee5459e08182c29147228c1be46758cea19cc3b94ccd854633328adc23922831e0c99b83c48e1f3c94387862907153d6e11c8f5aa1bb057c0b68fa4a16b08e41c883c28f77053c0ce87bb09f5078e0f187c38f8620841de46c38d8a1b0c2cf505986d60d9c306504f8ab615ca81ac6c70de540361fa8f0f044a11ea7d7c07921d23f4c78d4f6d82fe1ae43c183c510461ef44288897235243ec26986dc9e8f0fd42174f27846642d2781cfd311713bd62fd8ef49df31c14380876d233e1a8434f924d07f61c0a77ac5ff0e053b261fa90c69d8f008c22140878a02019c20340858d8e1422000c0870002021274bc5b1105619b47aa4b0d961a2bd271dc5e10ee537768df86049b7b3dcc1014d878b820faa6b4c5c907d5358e3c885769a73097c18044ed89ea46642764d3384720f0a689c0371e061ed63da81509a0f08e48068116997316343024c498b224b2a5efc58d26012f0e6b48e2f1cba136c6b14bad8daa1dca586cb0d0bde2c2a55fce2f1c9213446b14a6d80960f9a109c823103e20244088213067d28862b0875482b31d9c3b686f282a7092c86b400582b200140a941dd8b6e162c30d8f510c0d07660ec81dd1ab927661ca8aba930734941638df6929f16cc77a49318b563be2447c033111d06e611e81b8925b188c7b6491f8c5a247a43fc781264d2186383886090931b2c95d47dd8efe3a5a371c6cb24f51a4e1258ddc8c971e447ea45df8e124a72238c70524d110362f289d887db0f4443f43e38eee21220bcc17d02f109d661d8c390a5a2a3a06bd05908b211842248d328063010443c402599b6192a00bc27507c62f7c2938d87004a00c43b580d70cbe2f0c536801706c60dac7ea860d07da0ca465c43ed802e035c1238025034a46ac3b583e30ede1d3c04982470202480c091401784ea0f8c0128031002e1dac06b8fd50062009413a83e30cbe2f0c5ef852722ce361c38a876f0ee21d3c1d985df0dae467c1f684710d2638b42068e3888e3017c23880ab007a19666248e548bbf0e3c30685df0a33394c1bfc6651ca9035e13a83e31b0e0094018876f0ed6035c35586ad0d464aa432c835511623f547ce851917ca0dfa32cc0d704ea00941f18031002f436435192a906420ca45ef85271b0e1dc41b792110156005400b803d1c762f0c5369249157e481465c40d7804a09d41f180310ede1dac3a783ad01ae196412383551162009489b930901fe344a32cc03104ea0fb401280430ede1dac1f1874f07661dc4055805d00b6467c8a043ed8baa16ec30440d78ed60f8c01282750a32361c01880d717864c249668be51faa0dfe8ce92c081af009413a851901fe1dbc3b583e30e9e009401880d7048e06941aa822711620dfa06bc031004a09d43b7876b07c61d3c1d680ff07da196418d91671b0e4854161903511620d5c30680d687db1dbc3b5803d24c222c402e8355015509d6012809704ea1b8c2108fad0fba1aac35683ec8fbb1dc401283e304ea197c3718425217a10847d680311786025c04f876f0ed61d3c51083b31fc24af48a046e38062009413a865f1786196c04b809f08160f8c8b387150ede1dac3718f2d08461d3c5108fad07663f8495e91410dae1a4a371c27507c61f7421345dfa33a4be213ac025013e0f8c5ef80310ee209d42ef8425217a1b8c89d90d9257a3b1a371c771004a177c21290bd04ea1dac04f83e300621dbc3a78a21076645048c492bc8bbf1b8c36b83e30062177c2ea8f2d0816459c38a86928dc71dbc3b583e30062177c2ea8f2d0e9e0ecc1d6802504ea027c9559141261208741128d128bbf0f8c3b890bd04ea0094046809f006243648a0836f0326473a13ac76b1faa0094046809f07c62f7c2938d8700621dbc12f88b11e4e308c1a883570bbe0f3c2128e3b071e0eb41db832904ea394c6cc8e550cca260c5e38bd1129d09d61e7825f247e09d22efc3e3004a027c3b58fd500621dbc45883570bbe1b8c796874f071e28842f4835104ee01b45ff8b03175a240614e87e58fca208a371c0310ede00943b588b106ae023461183e31e4e097c6c386e309f238ec7298931125a17c448046e387c6361c018876f004a1dac458834317be0edc1949235006200940468c230ed6097c7ea842707a21b8a66dcd0719b5344e09180ff24c1341e16b82cd05a6340a66dccdb1a0e0b246894cdb85aa34e24a7ca0116ea29645a3904f16cd146602f91b287c7436495385c30d5616242c380310a3248bc012876f0ed6) (ReplayFast.packedGroup 6 0x21b2720c6bb0db9202e72d880b1c8149063b68750940f4aec92048a3836614dc1ce8a06841b08344514de78f06379a9afc4a724c54b9e3c6855b1fad1a4e3c68692a34f1e048d34fc39f86229a41dc5a5107621da84fc3a90f553d8611b92e69dff0eac84f4a118d7646ec50886dc826719c40994ecd848e3d823c9c7931d9910d621a8efea6bb0a5465950c5a18a425a9adc0d120e136261658d8897a32f446cc522fa45e34d2099c1330fd30dcc18587e91ee11eae0df83848b2b1dec3d54587802e3fba1e9c32d1cad0f3e2c38595079e190c72a43cf879e0f4c0f04ca58c5a32929acc5610d5a1d529abc0df19414d561a5828e945b034c516534f8442087410244cf9d3e3a242678ea8a68f0624282475782161d5a9a2c23f02ce08129a1c1bb02be0812536d03714da080a99bc24307620812993c2371de6203c8dd53239d9e428298ec23f219d49e611f9278a6373de48f251b3a14246cc17f53138e7e1cd43b95305a68615b297ec67f09854b36186834e8e570e543954aa18a52150c29d8aa0a56f189c16052a58c32186c3b9445f88ae117c69a50e982fa43a25f4c677066509ae2da826a94eb418c12082270246036c0c749d9a626276453a83a117d127661c989d8a4cb07f48db42fba1424c1477182fa8d3f1e4480446958d2a1a7c2cf426b807609ac1ed524da1423b8a84ac1430386426c84a522f9a76133c6a143d184c2017c1e8803d245d030e30f80c2a37316c48a75187820203ec2204a118cda0c2a175d1b901cd0afe1758a1080170dcc005827e8187461c15f80c305fd45362da914ca4871d1499152218c96054c052520181fe0bfa015c3e700560f928bec61f2341220644086689f6f3edc00249f3a2fa27cc4cd807f131127ce03e807b13e545f656189ab00f227f28aec6d324c942c628a8682a12b4b347d445c7a2fa26aa074c5c701d1146e312851b08853b762c685850c092e862748a6c946305f48ae91ba945b06c41cd81e4945714e484a4a25840a44ec100463f8b6e18fa50fc82b039e039a305c58d0b0a182a505c5bf0c85281e06c907093ff17147e449ed848208123e7c17d0f9d03de07b8a310906287a07bc48101ed22ae3be81b30a7241c2188c6cd06220d3a405c44f1db90dee3af837a8fe70a6437042eb85d626347a78499144d0cf638592a485d727fc00f836514560bac15690b113da28141578a0b2402347c5148a250efe193c19e8a2d0fe60e8c31b8361215e27d445585f117410cf6514864f06ca28ac3bf82eb055a1e3c83587071a960d845038303064227d413c86bb0e9e17c419e862d1742202a900c2eb140a0abc1d38a0a85bb036431e82dca3e70fd47d642eb86a20bac86c8a2c85d70bac4ff47f3a16215344f642eb940e28a41b089f50c6e1de41b2801f145628142f882790c9e0bac3f98668a1f3014c866c5a7083620f23fac2790fe942c68588365145542c67af8a2d13fe42c4505839907621b5c1b08a2913ea18dc71285f1207a3dbc71150b186c227d41d889ff0dae3d7c5168243145218dc2f892211eca1d9c51390cd23e6128c4c6801f0c8a20fc83b8e5e8feb0e6437e82af0fea085410b837d21f20d02840c67f24551fde15e80c325f91fd61cc82af0dfa0ba43fb87f51012204c85883409edb067c758c235210135060999200955b18742214403846a3db21ead243044d025e8db83d503fa0914933857b0ed2025c556840287ab499c8db855d048a15ec3b4809708060f5486b8fed249a350495e81ff1d62098c95b83329a83191421e83d50a0e142402f8d41044e46ac07d811925eb10fc06b524d9fda09148db855d012e100c933857b0ed210f41ea825d1d62191499380d69d63046406d81f100b241926a0c14325ea418a556c1ed257a141c2d6859b247916b61ea8507044e04ec884458f8b5a169c2d88eb0890f169c243443da10a3f2421085852499100e7f6864508063d3c8db824521ae499c04b843d08420f445568e8d088a116c74e8d41013e028408c80db03e23c941138597263910f6122857b0ed646dc93390d70aba100c7f68f4f012e4a542c791210b0610f498d53218c7218f462f50778b16160c303458f8b1e036c83b458f81424ccc2c79295087e4c822c7c58f0b0e181a999c5910b12181a990c425011a418c99082270232035a990c09f01424c760c7836e880709142bd876b236e499c7f6932101b607c402c8403252a4c72998c5970b1218fa994c581080d4c86122926726424c9e7f99077087d4c962c585830c094c868db8fed0c8a157484280d69a73098469c52cd9de23b3a04bc0dd1fe6091493391b70aba15ec3b480dd012e4c84992801323ba163426192cca64b4af42845321848a025c008800f0af61dac9338fed08064a54008931d887e4c6e3228be68807100c2038f670b16110a98bd063040135de6bb8e8d09a23a824c7c2350472263a0ecc1d919fe076c68d5211809a48425b0c49716c1457e022915e8cd704c4269866b09594c260e082450aa6081242bc6c70a05213e42b884ea5ff1a9434b859e8cbb19743b941c98f1a15442b941c58392071291ac03d24694be60c492eb847e06aa971c24f0ae94b86394903b0ffd4b3695e850688731c342cf84390a454aee4548897254140a60e5902909824aea965c1cb25771c441c45121884e448421752b78b12)) (q (ReplayFast.packedGroup 6 0x352c4ab8949130a25f40d887830aa215dc125835e804b001c05c878d004a126c4be87050aa21a8c3a84025804a043c99582e31a5e142c171810f0172001c00a855b1f5619c499580d31a561114696402585c6043c12e826106b24cac012892a86b30b941bd81b106b10dee00380b906ea098c1308d4b12ae254c0d9835886eb1e348254359845a0b8c2468ff5104e1f1c1bd80ed04320d641ba437b85c602e41258d6306f3149c88d4375891a193c11682e31fea207c79c80ed05da098c13080071a96166c2c485970b22239c15788e486b3123432780ed103e3ce4176826304c2001c6a5817d127a0abc48b42e5821e098c13080071a962534011801501be185c48d42e385c20b8c1c9839712350b8e1318261000e352c170893912990b867b280b885970de41bd4249929a06c447b40b98a26098c13080071a96123412f82cb123223bc49381b104620b941bd8dcb06f20b8c1708375122e02e448d878f1eba0d6412488fe86eb123417082e304f20ce447f87890af90b96477823104c609840038d4b123206c4246825d12720dcc1ba891b06c60d94471892f0f020d4448b86bb20f228c417288708173098c12f87892186209c40f8219017221ba165c51304c609840038d4b091a0abc47a825d004600543fc839d058a0b2c4a690d901be34123fcd2c726e915f61b0891a8a27001c01180150afa144c7ae88cf01be23bc13080d31a1d144e2be826304c2001c6a58513123515f61318261000e352c3fc885b0afa253242dc26304c2001c6a58023002a216c06f88d91a1d1fe613087f9072e37aa42dcf5d000d1fe624688f90c9e216c1c888f706c60d941b0835111be23ec47588f304f205f435d87f890b709846f547d584ba098468a8d8a8c2f0e5c9ba457d84c609840038d4b0a2724e46f5400792d6001a106c6fd0efa1cac106903e86bf123407683c5104e23a41adc17d04310cee40f8f39104e03b411c8f8506760862003c35b04c609841af8933000e15f41d08385037e23ba003c93306be001c2cd85890b2e1644289836711c9144e1a982351eb2208c1b4892f0efa097483c891686bf0d6c48d400786b6246c24688ff000e0d6c2cd82630b12165c12f859104c224cc48c857d0efa372c6f5827905c6245c1df915d104e207c4918513206608d435c88e506be4a222bec93b1235144e246826304be09846e58deb1c1609e417182e106ee245c819821901731acc87e4035847e05a4102400786b6098c1308759070e0e1437a81ad037e00d44ad897f11fa08bc00380b90a6e144a05cc85b105222e44c34007806a244c4b6894b06e2123413c826304ba097c1308dcb1afe370c6e48f710c2e02e42be87eb0fce354440087d5065e001c6eb403584c609841c281bf006a23ba003c00710b900d61ad80350742246a338c3cf0b3616242cb85911d8d02ce3389133230100d624680b3006a09e447f40b392da245a01ac25f04ba360413182611b8a0e140df83870dea1d641b8835b123624944778539045e22ac6b88c9f006a16cc7ab80b286b7098c130836113020d6c4b589330ef224d41c386f5110124d64c0896b12661de41ad836112321bf4440c48d11fe09e4327836506c624bc47186bb214643c21adc48d1302193c1b085890b2e1904131825d04be09841ad8759213e25b44a388f31206252c48b853907461de431b8ddb1b4a0a5c440435b8b12165c3208935091a2604327836104c6097c8ae896b11fe24cc48c89230ef21bf41ad892f0d7221c444b928292d716242cb864112d526062c485970c82097413084f9125525b6131825f04c20e1c1c2876d248d25ae12e826109f124d612e826109f2245a440c881215d2456121905c91b323d406888d28bdb464c99885ec8493007412e825f002a09246c78dcb014a235e14a8cb490e7037c9ba484f84ba008c130801526ad0ce61bc8337067221ca247c77d1eb5123648a884f24fe235c24788db091a25b246bc91524fe24d44c0848f926a2454427848f11ae2362247c935122a213c251848f12d5445646a88d30726232a46bc48b11ad34e626284ee92770e5448c4939927223bc1c9891892730e441ce88f48bdb097413085ec926f0e54699484f8216197c69c4511909e144249ac915223a097c13082f9043e445248ac5890b2e24549bb89390c8618e49bd893726f24b1c0ff937f1276396c2a390d112694de648a85970b12190c9bc537fa6ee0edc963537d8b2e1624321825d04c2464c650537b892e24e29bcc25d04c232829bbc91526e70974130937309f14dd612e826121394dce2c485970c85067e03c819ea6d31c143a8437b84c6382a0cdc23300f2066a19fc37b067d1d660e593688e5f098c13083ad1a9510f6021843c8e5b1cbc3ac872c9f4f1a842b09199076e05c49a0835706d23dfc15b8fa706654dc61e7868f01ba418a9b7c78123e941e635d817d0f7a202444b819d23761b740a49078a6db0f3c350876d1dea467a9b5c389070a189c41f5195a4fa465488645f98ba216a414b85f88b4f16d42d38d9ca257244431a89129e130a5c895486790ce00dc3da4d718efa3c241df41d983b235c29b4c26304c21c441c65367845e08b446a4f03846a3c0c8d453658b620f6a9b1c82507794d7e360935ea6c3034463bc2af1a1d17b663b85eca5771dbc3a8486d8ef615c237cc6f90dee) (ReplayFast.packedGroup 6 0xcfc3f78305060e1f3468181e503be345c16d80371f3222923e6c337036a237400388cf076e0364465435b866e001c0da88dd0766233c1db88cb0e5e234c0d888d5045e0454170836706a623241ad88d0866f06d42468115000e0e3c01180150f9a0ecc39783b701be0cdc42788ef11ea0abc3fd8d33103e3ce47b188f88ff7001c1db878711f11d7615780ed0ff6209c3ae484f909e126c495484f822a06d400387cd07661cbc1db8023002a037c19b884f117a233441388bf0366254c24c81c912a92336003838f1fea255a45fc0d1091a03b4003838f0f8e1ebc0ef88a1043206641b388e6917b034400387cd076e008c00a80df091a098463b4337909e1234076826304be09840db824911ee253406882af05c234446858219066e0d4c49f484f847208b447b47cd836a1f323aec2ed0eba42d23e6d37d12650b8624682af000e0e3c3fd881705da1d8481c41b7800e22f448d4025804a001a0dac1b511b61c5424680070b12165c13088cf0c8218dc4278df907560abc46941b589363b1a08ac1b7036a045448941b791fe1234003826304ba09840cb81b711d60eac0b38905055e35646c28de9025e344c2d983291bf506de0da891311fe23340688363121906d647f88cd091a001c0118261002a1cbc1db890501be4d844754115919a238411982e1003a005405288ff091a03b445f8007071e097412982610f9a23ac1d883ab120e241424782af104e20846538d8504321fbc08a806f00e606dc0da82db001a1f6c4b347cd919a08cc17088ff091a03b400380d1121a0e9c3e68904921b073c38a8007120e0ee442e875912193b2e24688cd04f22342234c4691c65238e471807911fd3b1e9be892a9ccf1e448894a2d845a15345164e65a6fa233a492c9190eb22492384c8fb035512ee38484bb1da138ee03391b09bd71e3c35683b30ea1371649382029b4f25fc10140cb819618a41604d8b821200a26c0c3b7038215649a24d7184763e3a6b4cf8b051d34be11f82210402036c06e88fa806b155c0e0803499031df431e839f190134b625790b90aaa4ae268ac5c11e411f463e883f2895b04c42564cdb99e610647464c538b22176c2ec806b00512e260228b8897971c143a74b89817a4bda53ac4e11b6528c62a78577043a42e22eec5dd1c751446288935e879f0f3c53a4695879e1a524c7c3cf25fd261e1e7923488730f3c21c470d879e1c320e2c3cf038926161e7931693030f3c832497f879e418a4bec3cf1de925ee1e78ef88d870f3c361496d879e43724b5c3cf1711256e1e7906692a30f3c8d14949879e426249dc3cf220124e61e79102926f0f3c8844935879e3c62497c3cf1ef5249e1e7908a92430f3c7be4903879e3d4a47ec3cf1e751c0e1e78702831f0f3c0c748fb879e3b52324c3cf0c9123961e78eca80530f3c014459f879e167a46fc3a1208e40ec39648c58aa6094219fc823103e2024408833e9187097412f919c852f097c1308df7052e370a45ec3b3126519be2cd85890b2e164448b835511c905e63378178859f001c1c7848d055e24f445e83ab0eb20e9c4798947059e24fa45ec007127a0eb44a548ab917a230c42e88c4859f08bc29c885d059e327a440c23518a521ce04f91368c2f161430b4595846216522bec3a30af921c611c83c490df1df449b44358a6a10d2395c77d0e5521761d088aa90b71c148bb44878b6a121a3fcc23d131d1f5611c88b88f930eb48354381817e0e0237fc04d1ad119c61e782df091a3e9230bc58d25e115f606c87c887c708dc1f1417984b605e228ecc472029144e5e592948a1f1e0c948437b8f02369a1bcc77d24ed0d7e2a4851c86b30a6c78f433b84563bca19cc23524e50b963c191f485c70ca400340258762246a003d373004a001c7f68927092e24aa170c26304be05f40bf890322ba242a165cd0f058a3412109c079022d02e683c8862804b02e401287f911dd02e61318261000e352c01288f5091a09742c4859711de4b1c3218cdb055e1f52012c02504c609840038d4b0046005417080b9119e445443940b981724b1c1098ff31242120c4954213800e4b1c170826304c2352c30b894d12724dd2012c0b91eca123417282e3045a03b400380b904c609846a5802504260b2c4ab81b106721e9440f83bc8673098c12f915d12f605fc1aa88e88597098c246822d01da001c1308d4b0f0e3fd440f8f391ec60b2c3d281b10392254a165c48d0c9e098c12f915d02ee0d3c359886f0596098c13080071a96254c4a8855102fe3e6c473421384c6097c012915d091a0b94171822d01da001c05c878d04c2352c0d982130c9e1e1c7fa8827103e08640bb834f0d6621bc37f895102fe3f644734213877a098c13080071a96255c246881f10223f9c4954025891a0b94171822d01da02e41318261000e352c12f802506b206cc19c89571292261437f87830d7634cc413821304320cdc6e543398366142c246822d01da098c13080071a96166c013864f0f0e3fd4413881f0f8e086479c8f8506be0ce449e833b02fa0cdc43788e71cce143c34984c31cc90ce6246864f1fea207c79c8f851ec620443c380ed1fce3c5c19c891686bf06cc1bc4359804a0b9405c8359091a08b41718ff5103e3ce47b1800704c609846a5835f12a60abc492435f800e072405c4359845a001c3c6826304c2))) (q (q (ReplayFast.packedGroup 6 0x18943b94cb98932273a652c5832341328e37386ed0ee5326630f859e98ef00840ca4bc58e6e1d043b94b83802e4ac25b0ca83072e2f1255ac23f04012aa67aa81568e0332b4702841b1bfd191e32387010b3d265e06c80d5132d2a4e69f92ef1a6929ee0af8936948f1a3c8f04967817e4dac15e49578bc64d524aad2a50b3d254e351894d8f161d3a4a5c1c3044d251e02390f4927f0a3c4bf818f044d24f6111821f0409240e49e890314f524f61cf839d152524ce0fc81f1044d2496492839f073a2aa2492cc0d074629fa491c2a31921246e8eb839d073e292233ec6750cfa0cca094c1291ddd24660ca8226922f3bbc0048f0c92270124071490d8cea167a482c8f7085d240e1d18bf8920306a40d2930291ff0d0c8a348f786a6451a41bc0530ba220da47ad1530c0923ce98180e291df104497448eb92fe089a473c71d0e46389a471c7030e99237618993030051236e36188d9802e240a09ec13d0329235670f8d211cae39544478e468c1f183c71e48d38b66472a468c017077109e613c877d119f24041e2429d84f20a72466c70d0a45232e09191c51193051c49b48c7a1b221845de48c18aea15cc10e9116917f338c86a48bda31a170494e418b8316051a45dc187044d22ae68f8682914b091c07f82268fcb01e4119902d0fa90a7614e87e51e350ae615c81c7208a0bf2437c78d20611af62a586bc8caf088c79e8ec30cae11ea270c4e11ded219e2da8d5681d30104074484f89062d82402c5b11f751fee26d882b1ed64d923e9c7cd24122d623e6c63923fd1e9e97180e4887f110421f86250a411d763b885e11ece1012397ccb90d611af63bb9274878308bc1c983c11f3d19de71d84048cdf0a9443c44fb83fa0392254c4a90d7a13ea2f6d0c115690dde2c685850c110d6e21485d90c0d0cfe2c28606866f00bc828430b805e0a54785430799220d3a182c4e722510b8e3d3917485c3176420440b386e602ca167c0391f6d0ace2f785f3148d0a5e01b8b8284f703bc247823922fd02a600c80a884d3164c2c2864284cf003c8b442538202404c23d4249898619dc3808750841b08d4403932d02fa09dc2f48f35243d06de2a88fd6836b1b0493141518022006406380a5022b06a464c40f5807a4222078c40d2149002e33685ab0e3e1854348888b0fce1ff400540df854e378a012c4e52295005618c831b1a3d00160128007036e005400283a706c6239a00ac1b7022a03c4149800704c6007412e825f04c200546e18d851bd20a5414b8269194e02a490282e3064e102c6f68dfb229e3562002c1151cca035408a81b5091a0acc0db802501ea08340a8800501bd06d6078848d0526098c00e825d04be00546e48d8d04f24d740da82ce81bf06dc08a802501e21234003802304be005412480df03f60eac6a888e704f20d541674249864e33fa0a8c1b7004a03c40038023002a05441d580df065234a20a8c48d04be239c1aa893d04f20b8c6eb4005825e03c4246800704ba008c129825f002a19b41858803100a1edc12480df03fe073c0a8800504ce13646cd42499a0a3434134827b0fa5083600388c1118e1d641d588aa836f04540788e6501ea0a4c00e8015032e01e405285ec822b009473280f5000e24cc48c892507560e9c477891b01a62172012c0f1091a399407a8293000e008c130801506e200940e783b901be4d8408a836311c5045624680f1004a00540e7800701ea0dc41dc8293003a097c08a827919460d8c052411584c212347328025004600540e780df26c2001c07a837107720d4448b402581e212347328293003a097c1308015036e045401282af1b86329c13c80a506aa0d8c49f4025804a23ba08ac0f11cca06dc24680ed0472083406681170f5a1ebc412875d10de04520dbc48d04ba098403c81b704f20a547e0866e836f001c246826304ba097c1308dc31b9235fc15782e3064e06dc337420d800e03d41b883bb077203c4246829304c6007412e825f04c200541068dc31b9235fc65182af014a065c0b3866f1aa20c1417188671bad0836078848d04f2399411c80f50526001c1c78263003a098400a83bd104e207c408820d014a329c65982af06ee0b82106c00706e20eec1dc838f091a0974130819706aa059c337894b055e32947f3820d128e149c93c41b79bae3544182886681eb03d40788293000e123400e825d04be098400a872f076e23bc47a82af1b86361413c8295036e23ca0dac355014903d6003838f039e0ecc397936701ea06c412488d3036a1eb49b140f581e20a4c246801d04ba097c13080150e5e03d446788d3055e370c6c28ecb052a06de1aa80a5194d03d638a800707661cbc07a87af0046073c00a80df01e2123412e825f01da034c0db42e1891a03b4131825f04f219bc48b915d214e248a0dbcd05203234320dac48d01da008c0e7801501be03c412e825f1232236484988a1052a343207ac007071e123441380f501da045417083bd12990456003838f077a06da07ac827102e001c1c7848d119e235407a88d281e3001c1c7848d036a0cdc46e83b30e5e0edc46a88d31196233c11781b101e2205c41380f59fb640e2078c7c7091a0d6c07880f5042e0cdc00381b511ba0ecc46783b711961cbc46981b1055e23541178023002a037c45d8115071e0974129826106520d4c1de88d11042) (ReplayFast.packedGroup 6 0x191476a83329f9b0dbc225803d023623845309353258e261c1a6911d04e1242e88b8644920f097c1a4904491c3112c08c803d00da073c1b783cf04be098c003915d071e0ca486188c31222238448589070cce3f328a8cd611c5a39446cc84d71771444e6ae8e191c4e1fec7054ee1889600f48894e39a0ce112a101c1c104052bbe57791508407155c1014e2f95862d6c2f88b588c8316fc95287310c8118967168d6109ae3942234d0a523d911962328d1d08d238ba310c6210c4a3d4483b4d698932315a67fc62119fd267e5848b0b0946267232ec99f0932125c4d042f78cba019417b45f98d9235a22e9ce3f1ba2394c6cc8e390822174c77085f8827304e49a65177a33a2c0a25ac4b509e1328e3138623194545d683b8f488de719143c58ed50de5112e2258e5522d31184690444ba0da1704321861d0895454e2ae934095df17d45778c18a2a32bbc5765013a0262d028a7c1d7124144ce3c58750a24b4b2c1e6511da13e191288dd323218d445e00b9312a22b162c2c1860889a338b42688d60a227494c05251098ede440e00b8d3e852f397c6b38d9f052e3752880c6bb02fa48e219fc58d067d3a8e2648ea295bf2b7c5748395161d43f672b8e2d09aa394286ec5b70c12162c7a442b385662ae42fa8a44a18738c470a8e610ff63592860c95108f542d649782fe95df17cc2f78aeea15f0c341c4876d25993b562df873b1da9429e3fd8d8ca14b017488f80ff1169428e0ee8f4885a3366469082d11c3d35568ce8d991cae38446aa8d60a13f005c5e24efb843a080219bc29b066d320629a8c809d2f1ddc8a84985800e26123ddc22b0f7535c61788d708ff700e43fd4e418f063902697c0071a5d0b761d182dc92f725f44bd492189b63a5a30bc5930c2d1c2e84e8920862b1c2c18a42b984623bea081c103057106de3c681b68d031e0463e41418d02050284ed27f00091eee0bf87baa1330e749ad4dbd847e36f20eec61903b909f614c827c852f174414b509383f207c407a508b83e607ac07a444b9a42112c71f506d9c5a116c6904387870e151c55b506ba1b60e1c5514f2980223ca2169c2d31c3d419e01e9169014935b67448e8f09b235b2832ce551c22395c0058df28a4b117474444c589e213d42ab84c489a3134472340a9802202a227bd17b09ee3502291c5250a4613742b650638f3220b41ed4fdfa0c63f7c693506388c2116c719505d89de3f2282bc77725c1414e29284dd11990e1e2a4854d18b50c5618a8386a0a341b40f34bcb8eaa2f2c2b2504b8c92141a543c5410a862a1a80fc38f0419143628691f1203d212e4258772920b0a8c1508904a08b048c81dc3cf26a5235e6c788d71b952de65bc8b46a0733adc146503181b60374014445f88be3942816c19113012cc61cd8b30a04f071c76d4b3f87262cfa3a9c76f0ea54066115902696f349bc5bc501582be05b4014501396ba0e845284e779996107473b47278e4e0f0a7f3c783077d3f6e02492869a5711642308d2a87ab070c49d413d844204f41ea833292331b1c48c4fc1801e10227ddcb4122c62d5a078c0f122b92f062d2883694ff2f041cb8a7e9c37212498c494b807a4a144a5802895ef38642228e1a8a8b2bf457b8545147507160e2851e9f6f25fc1ea4fa58a52150c52046e3800e4dc410243838a821b8a0a0c38302820c62064c1c501913e6619990d306313e46461890891974af44654bd78ef63e423facc4f18b62f5c5d98b970d821fd248cc05912313e3e3c18a729efb2c5c29b8a428dc7153452140ab808602aa367c6e30b3e0fee36783fa9aab00dc6aa4f7b82fe487a6e6cf0d1b21111e71f84471ca10c3e6e68cb683170c3c0c542c79a3a36441638dec8d2b001c34a874e9ee304dc09f84f091f7063c47d836e906f0a6441b4f6b8b0216343584f6387722f2618d87ec94f3016411381a5250929ae5e48a7914d60e645434f5b800e00a27abc6270ee53d565e5856c9b7333cc7558db91ea70d6474c4f3b9c4632d414c8dca923b24747194f359b1e388c14d8cb49e3f366465f8e5306b238e26c4c1930da64b3253cc391073e29e25e4c39d07460e5c5e442d39caa0b4c6cc42cba13a0b2c1688d889e33394c20b8e2c913322646c78d1b05aa389278bc0391a8d22060be888097c316bc5f0491f8236247a702c03d1e5221647024d298cea34a2785c62b0b3d34fe69f83b8818f031c1614ef9a57e06aa25ac4b50ad13bd69528f489de746fc7964eef811a407a6e0c9371f651b863bf86e0923f046409b88e48b6b16c42da891f1b8119fe33a867f09e13b5695286429d9716dc8b2903d0e821cdc6ee48f58b6e23d2763c44d1d39377e2ec8dde9d870ca427a4e6582c600a2681c4f72249252e47d894a9273046408d803d1272036c68146c38d861bca71ed2a50c81260606d89808fdb1c4490541518fda187c7f281509c0b00f490780f498ef006463b4dfb9c76101a6f4c3ed0859080e12082029aff1aec9644d118e7234426b8c21f1fca162c8c4493f81ba24fa6abc78b0d9135462a290529a7f0c6c1c6484ba0ae1b3c2cf43fb87f6179a342c23b1ae21d7c42544b18d0a04fc25881949a5319fc2794d17808e478a689c67f192934463a187729a1b136c26c8e889a17177420246d18b8612aa366c6d10d9a167a681c8fb044d32e624b8cb899ff)) (q (ReplayFast.packedGroup 6 0x1b0463241f583ea06aa2cbc5b70b2d3a162188f770851175e2eb931291071dfc44186e091570ccc4558e4e9cd71c0c3a84e65890e16cc2d48e928d9b4b7488644cf8a92151c52444cb8996133a183c6cd060d132e73284d5099539967518e8e852f2a8414b4e3d94322bd403c89c49097062428387691095379614a829b19233a946488de48a5f14bc2a48aae839b2c2424b8b0a8287050c0e64e3986d60162702c1dd0c7d212e3b68771109536ee8638ecf0fb92fa61aa80588997132c74248ab915644e2261c68317d2130a6d8cb6516860e5459a4b7981ca05b40f988f295fb2b0c31e8afc95032de46d88c1707462a026d8c39f073a2ada6c1c7030e9d19de71d82270cee041401449978a7e458a481c9032025171e4cb85c6866f174419b4d55873e432a393c77d0e4d354e96585628e3b389c712871d1c4110060c88109080135367ab91a0993b0e641cf8bbe98ef05840f58e3b005131b625b8ed097cf2ba48b18b0896971d2c7ff4adf89e2140437949cb8e8a19124ccc5f316f525ee8f78ac892e72d2c82a859c92b3036406a8998928b3e2c81c49258f1a191248cd1bf1edd242e1628d9887fb0ff403549098bb237ea483c16b22952386428910d07de10ba46cd0210571215e5648497158d110e22180d68feb46fc2cf47dd8cbe042c18046f389e213d427f93048d9f453464e462b8ee6177436a4621874e007c8964137826e4a320b9c1731cc9174e4a88f668b2f1764304452381fe3f9228dc63923bd13964a88474897722e41e287dd18d911a622d8e7287db0fb4616444b825e04c4735443f8b3a3b6221ecbf70be22fd21fdc4970a8231021f6d16317d90f3e24d9338878f120c24d89ca86bf4a9431f42fb8d8e005c3c5897b0ee50a5e1af8aa28387120c62141758c7202920a0cdb11a9a134c6dd413d924a2dac5a283a114a902ae1e68ed8814b036416d408d84423bea02ec4911aa5016601180ad08964a1408d805900be00f490a928701ce195c8fc918d17cd008e055844b084a17a401e806d0386008c02e801d244202943778bcf06ca0d5c04640a5800e07ec949408d891a25644848973053a251202ec44b052e02ac0e186ef03860174046844b02ea02ac86b80230bf617fc212803d014a29849a98987044204f44be801711b2355c48c413d8ada47e2052c1c300ba02342258175015617ec2ff8f43084a00f44bf898120620f3c113813d03fe428c052862104e1029606d859f0976110c138405d889605d401e8f29014a42ec844805b00ba433c8e080ab0386112c79490bb2126422c7a184251c0a17fc205833307f61ba437883571c7a05043a8402388960a5c0e186a90156112c212803d05f6008c00380e722be47f217dc44b1c72046404681c30156109401e8f71130e40c42fd85ff05f61b1c46c834d8c8a09c217dc35708d1070e22581c3052f046c83342539e5e09c20e1c44b20ce02340558175084a00f483b8f492666070c1b7827101821104073922304a5070e1e7904482eb088c08c80f481570d341b282fb0156112c71c8119023602341a6803d03860d5c1938007026e40c40ba84e510ae11a20e1c2fb069a0d5c0558e390c96112c08c811b011a070c01e83c723ee056414b93532386039c9638469044202fc36386f3217a18ac291843d07ba1b3a14bcde30dae102c1f685970b12009c3218fc91f4e0a5c461912a87db036c1e391f7252a378c36b903112fe48ec09f833303fe10fc2e942fb88960d341ab82fb1c72046c01e83ed08d3039c63b935287db00f436380e70de6360a17dc34d1c72192c2258119023602340e1803d01b61fd412e80e9206209744bf8f7f11c2073c2058357064a0c741f691132686149c47e813f1c9e09c417d851b26d6254c56f8469092e458c60447f5889600f471c808d01b61fd4470d15f02be3d6a3fac44b007a0d3471c811b0232023406d83ed0fea1b9c3798b388feb2f3c7c8903124760ccc1db90c287db1aa40b884f5084e13c40f881ff000e0fb2353cbcf20c90f1e35383c6896307dc0f7822688d31fd45b343fb89f245421e3c6a92241070e225803d00ba02941e384271bc6046408d825f120e447c8528f8d07f602fc2c58029058648ec0e180e7075612c21e3c1190236017401e8ecf0692103412f9303044e4254014434d88d20f1c1a6844b1c72046408d808d015600f4470800707624b1a470cde31e9e23848e1847722ed238681883b112fe057c91d84b1944a0cca234c34d089638e408c811b011a00f4234801f223d11a612f8468869b12c41e3844b1c72046c046803d1bc623848e1836f26a60d345f391c31216111a470c36f066a112c08c803d079e098c0038329064e3552258c44b1c7200f4046825f02320dbc08d8469869240ea1fdc119023624d423443c791c2112c77081190236023401e832b064e0c7c197800722f60dbc00f90d9078e24d409b911f0ed21d9c3b590310052261c0ba930318ee12c432283fb0b963c2a8bdc8e1064e001c2258ee10232046c046803d026e00a44c39303069a09c448591f89f7300e47dc511d89022d8a832d0651caa0b346f948e19dc2238486c90c38c8a2ce2822c0e71b0703041384b6196762d846c14fcd9daa19122f1c5e3178a40f2470c40b1dc20234470844b02363f34003836f089600f45309353130e0d141a682711efe) (ReplayFast.packedGroup 6 0xb2a33ec0e503f223ca30cc35f06d219141af83530cfa1a6c30c467d86be19140b082a50526102c5f489168c33455436a8ed482db338441e41618c8a32643a2873b0ae600141af8c4b193216fc322873b0e621a6c0b6861902c249c4197832906d20d4c33e83cf07ea13920b6c16d0b3e3e2c1554c9998960d7c1b48023064e31c61498c6d881631ae5e7887c98d3426c1e74c4b86be0da4196832500452e9683c8822956f31c46408c6892fb0e7c81f4917a1fa21f6716914d1b311bc66c889171abd1b3e3678cb688bf117c6c88d5f235e383222fd14d156e36821afc45f10fa001437486f106be25f42db92a71ea121f622f836b1b5d117e22f86450e8a3a1443e805888bf3a1402c864500461d2c5d2845e92ab069c02c467d8cfa1b544aa487d84d200148aa8ba524e221f25f4c74b00452e960d48fe88c572b7c27a862b09e12ade8a690a71a8d0546007801b02a12ac604787088bcf1da42f348bf8eee1c921c1c383117e2922557c4df028d24fe49f8ab1156e14d45574abd84723fc408b44b5896a15b21c3d06b21b60e1a556d0ad157a150c638462b8ad2145c31548bf8a862c823ebce7b1cea134c6b547a98efe1de455e426d87ee4302041c26d0b521f5a004c7a90012020a162c8bf04cd02ce16280b293bf1e0c96d451d988e147249fc54318d51d5e3ab89de920f1e3499f48dda13a42d2005c2cd00150426084907c919b0ea47c047d18aae31b2397c2231ae10bd631182f48e070d4c5f4426184c23262371c241127d0f2e1e587d083c708bc0f146cb8e1a414a34ac2410dc5179613188dc885716e439743178f161a52168c4e508ee0c5c6c542078d963e4a0b6c5b70bfa167a0b1c8cd0b0a36ca0b0c5fd08561794155415187f23e9a061c39114e1012e4bf8206806305bc0b0802880471914134802306ce00c42e08de30956241c6d5833306aa4082018c02306ce45d4218925f006219146d5826906660d5481083cf22360542011d15504d219140028023018645d46a185c10096452c321870302c5030e011832b0c8a05b47ff80230186413c9478aad0f1a00148aa8e6b01ca11420b1c1630c3a312c1e7416d8186039416840c3804619147f6816d02e2452c5d28ee11f6e0c7c809929701860b2c90d80e301763ca25d2c0230c8a3fb40fe82d185a23eda1a3c0d31359026e30f8ba52081008e0118f65004619143c6809b22ea0dbc02c84310b82378c32183470665008e04d864500460c746f18f7f0e2a3bea6d7c0590861008e199809b22ea008c2178f451b5d086e8728f988137455432280050136086c2e182a7054a1c0c7ca84308437191404d878d06a6455413480051f9e170425587031f923bdc10d88609f9f0ccc322809b1fda03947ff92510d063f3c1e6845081370f3c81d82a5054e191404d85c1254e190c30e8269085e0d4c8aa83f50daa4c4c223503b8136170425583530c8a09a481083328137026c15382a50861026e809809b21420f3a04dc64504d20d4c1999021095616dc218809b23c6032c2285021875e0b2c7db501385460a8421843afa2d603941d783189f9f03941658e4f135a126c5b440ab81561f72735c5c11f9e39aa7ffc78d0aa24da27fcd24d01950bd617a8fe49fd3069404c88f29fb33fa416d4fb79f6e125c24c89b29f6f26c424d8b7491ff23fc15546718ce224bc17e4f7981323da604780289a87109c218805f1ed12656430831886b70d6c218423b8476265269dc31902060a42680cd011a86134c69d48838be2220a635c54d18d528d651a89f107422852626c49b090a313277bc01300964d22633cc6707422aaa1a3c3472549399623c84770cb6101a723cd611cae13647284e3f8446032423b447d9d9e1d5c23e4bdf9db210345ef4c4b9b16254423c49df88ea11dc030930693a3274424d8485189527464ef848313a136be4f7865c91831ae40bf919709f9140e28184dd1181140e28185050ed248c2381c78d0e064cfa4e3cf79138d221e6cc8d611cae221c723494f9b32395c4a78e46919b3bdc0e088cc826737cc70f8e3f1c2204cc7234dab8f1a3f62243ce65090e36bc2d28daa9c730da471c4c6f98de125c24c89e09f4f362c23d48ab898e22aa774c6bb02fa3ba27d2ce311aca39848dc8e149f2330bc2f88c30930f362c4c384769efb028404f80589eef1e347eb470ba28e041e7de870b2166160408344df89be44f27b8cda11bae0a5466343c7878e27542428c4498ef07cc63b4c6b8a6e31aa7b7c3f5079d3d6e1b0860c9eaf2e3c5744ef38e621cec7794ddd8e621cec6ee48af8b6622ba794c479079d3aee8c482aa938f3aec24d8497138d32e60b68fb6957f157427a4aa1863e4b2a2bdcff90af523de55f84c99c8e1324716451d8a3a125c913426b9c5a09ac6cc452f91ee103214bcaa10a5e0a5a5efc47708ea042461148cd9b663bdc2c688cc821b3adc1a4810c8e173ef4859870b17be0be21e7ccb9079d0d76148835d05193c2e6478cb719661fec6634cc180f232fa14dcd9b1cb20a6c6604efb9c3e35847088d211cae453c71649cf874231ca4e6cbf518820e8454745978b2e39fa23ec40d051242a4030847c879f0f3c4e68483139d31be4ee849b18dd362e0828d8a9dc31dac95d4617863e185a751cfa51ef9179e3b585e698cb1da49204bbb8d7645e25dbcbb71776))))) (q (q (q (ReplayFast.packedGroup 6 0xc049a588d1066509e61b580e902ba06940d3809f013a024c0448001048e3c6437f8f9d1b0e16242e28279023229e414a912d1fb6212c9718873141a221a13cc0010dfe091c091820f87d6235a074c15d034a0d5407482df01fe229424681c509d63b34074c15d01d2083c8e240e9832e00040ae809d013e069c1b5836301d20d540d282472356089c13c83210652118c70f42798232027404f809300da000414e907504f242145e7429d853a49b41f58bce81d303a46f1831d119513ae275926090972f3c7ed8e4685c7027c8ee8581013e35d48ee8c490b161634433884a853b2bd45f68b8d10e630b414e8baa84f32bd45f68b8d151621cc6198bab045e09e20aec911000e0484171804502ba3702488c247064e3be2487c09f20b124362e286ed1946243246bc1391ca5232e7d28bcf10e51c263848c2e9187457487f84088cc317ec3308f5086bf33941af45ed8bda42fa458c2b314762a442f88a8e911337dc7308e151c62397c6b284db001521ce4398b0c910f2d445b3849d16d10fae6c383eb1942160c7f248739b263e4221fc43f1b75219e0008247129248aa189c00709f224dc4b38313225914462888c068e13120c60e45b58b6a36b2034c25f00d200a2288cbfb09163022262cb4314a60e4c59a414396a218e461740d796662d445958b530a222d52000c001034a035c0a18169823212c40038938828700040d2809f01ae091c86891c50285000612380d702d221cc06e80db0e1243240c18001222234bc2cd832909891d0e2418c1a8e732a6455940f181e2102230cca8f092e2a32107c1a50126083a30bc6191989163e2c786171d2616ac74846178b46169474a45dd996a372c0298e19196a433471143159dbe0c52259cd8f1c32235c8a64463977a353c481444b9aba363c70c88671c15083e123935282d7118c76340d782d6035c2258119044a083a225c0d7048e3ecc0d2809326a50f5615590a1264a20fa09cc4b31c5e4a044cc40d78002091c43981a7034a024c04e8139065a13d406b83d50a9e21e411391ab01f64bd21eac873034a035c04f8247028746ac28e40d790e604e412e81a700020cb427881c502860004049809d10f2035a09cc3630272091c8e3864500023f7a09cc873013e41641aa8873089604e4356809f00023c644818e1e8273001c04981a5034e0004123833309e2185c09c831907aa24dc0e28eda889721cc04f905906aa21cc0d3800108962d2c322444b90e606940d38001065213d427885dd0ad2112c1dc45dd834e000419484f109ea0c6c1b5809f013a02240d28247032e005c1d687430e7222c468892010fee32844438be50bba13fc20348879c5e3e92439c16b11111e8e2d887a2909f3d3428e46418eda1d9c32040018002213c04f88731dda162449c4873909e024c044800102d2091c4c2831b109e024c123800102d2022404f91370b12369c26e88ca909f00040b482e2800305ac000457197c236dc6cf40b38c2a02ca02ec05d23c915165468bf3114630da18ac3150b3d10f6577843c8a3f191413484ab132912ce56592811585000600082e3a02e3eca064c84f223a2dd2000c09f2422032404f82e309ba00046a48093034a091c9a981971132221a064c09f05c613740498089034a091c2598f75268e1da43b68d0b235644dc2c1858901921d72259c35506d6027c17184b30e86005c39c91370b0216145d644b389660c6c1b182e309ba06941dc809f013a024c0448247052a232a259c58910e50b8e04f8093034a000412384ef06aa0b8c0038545096624dc49d851f204e44e22a2c00109de027c1ea851fa4220cca171c31b064a027c82c8355034a473c17183ad098e065c275851f1ca513ae04e84ea8a3f37446cc8e111e123582275d11f1f1a4294452858b018d0b8e04f9059013a394417188c31222243c24e854485c7069400084ef1ca20b8c49f444b8eb20b8a1eac2631d360b8e12384b71b5224ea14ac1192606252a0e2c1c707a9000600084eb0b8a3bb489b88888003139c275809f1ee6071427384eb048e027c0d58f7307be138c000851f0652001c38480c123f5000627391cf0d5a000449f832906c619140938a811cf9071619489ec800307142b784eb013e3dcc190840b09ce138c2e284c7032e1ab4354832906ce0cb49a28aad021e33bc6da8de500010716275809f07be102c27384e30b8a1ab41b187810dae405c1238f731176444434381c5176e443c44d886506524d1414a85410a862aea14acfa30ae208c454141c58ade091c7b981ab0642061434384c7032e0ca41b3832d268a001c3848295127e2a1c0e2823d087615e458142958dae043c6778db500020a542f88c90800335cc6778db508960b8c0004d319c66398c70b87fb1acd34ae719914d1b3d33e631a8b20994f38d46f68e0d001638ca64cc225028e362a625cdc91baa375c0058dc2831f12d42cf410d800a063c086834e965b3cdc6474ae587220e7c5724b2988ae38ca33fcb2922c62cb2234cd2b08d118ae33f862a88d311a46984619994e32d4663800b1965109e67e846319f10d7e66e8cd308aa31fa0b0cc9906be0584154861906d245648ab842718963dba6cec293081621f22d3c5a71b2216a47184d71a29a4c524c1c9831b39008601084b32095350e6ce914d1c61312e3c6857317d31d145f4483d8136) (q (ReplayFast.packedGroup 6 0x421c95f82c5210e1914255840b0526043c1a983330a3e29840e786950ac2423441a88ab0d9e35c4378408984a6027400a85fd0c02024c00382a3054e0d4c1b080890eaa0a746c1852724021dd484392bf027a05b412080dd062624ca0b6c00103a2131427c80cb04e104f6024841f1f924a542b080e7017e18fa044c09d054e024c1b0835304a6005430082a30526043c3cb9087257e0b1418c813d0112090406e8666811316d420580070112131c0b686f30c5612d44a882e0827b421c5e1828313da13d409e4319a57e421c19985fd0c02001c024831907aa0904333c93323ce0c4e3f8831301910f560248fc90ad2470c3654319809241744f691392516039c05f904c84a749a404e8093002a093c777860f0c02094c06e93090d2a157479f8fc904e1094e04e8015049e4afc9a98049054e31c20e2ce571b3232fc4578dd0802b027412981c501260a8c1539087257e0f54153833306a63b7433381011266298418c801510c215a2333d3251e920a9c31fc4f9019114363c28b7a84a702748de93251e92183c12941c58126027497182a3054e0d4c0e283d587aa14720e2d08713da298476e833306324c947a492e309f200541c58f250ede3d9c0644143a2c62e7a049c121013a0a8c0e28017076e0da41a982a7052643542868c6d20ea0a4c0878ecb0b6a2f3c795816d1a5617642038093028514361db91bd238618fc3a5844682db1b3c670816d1b99071604e850d08160a8c153810f0c8a071231fc40b021e0712307c24f20391436090809d06d24c9431f831b06c20a8c1538293237a16d4286860f107e0f54798851c8a1b4afc84381cf048207fc8d5850d178639fc22f460fa37a18fc7b18f2504e117de249847f16c5178e2638e7f10f9114e2298e8087db190c30e85d287d7000450e8229892e286a0c7d32907d105a60c78da2828f02fc83f409d828e0d4c1b0809d063605a41148241148e178c2b085590d06149c7f683eb142610c41f643eb8ac2090475a858123ce0faa2f1d3431dfe1d541348318845308a409043ed9c9e0fb2114c169028e005c149810f055608a417580490bed172e1ce8bfe8abf2fcc1ce8a8c898b19fc2628497052913160008b4716ee28045d284ba88af2d6424b8b568507386422b8e20831f376415a8cc882d3051c1a9836906c2027418d8169055614bc482818e82d3191479882ab0242421c8f38797050a0a0c26281690ada391c835813d1c4105a68f3812114c24afc0b4842f08620f7c0348409109234ea0b4d0b302d113ae2418b64898b3b647de865f2386172c4b944878ebe4a821cbcbf5151e30e442e8c40852312442498b74831f191408784130fa636e2033c0670329027604e814706660aac29792bf210e04841a982c5260e0a442f192950b163cbc41f818f021e28343078699072e0d64132c4491b29063e09082ab06a60a44297858104ee0e3c1b08369000224147768cd10989027604e814705560a0c14291e70242427419983610526043c53084eb0092121c0c783ad2136404c202855e831f3cc4090826523ce421c84e8645077234fc2e582bb031d02760a383330242199c04e467b976a31741068a28872f0e5c6cf409d828e0aac141828523ce048484e833306c20da453084eb0092172c04e83ad002e426c7f78ee323f1027609082651e62479c843909d077234fc3cb82bb05e6167c694809c8ccf199c32245e3a60e178c1484667875a005c8be8fee81272b7c278809309e917de5e78a1310f9157e5e78cd11a861b3c5d1914d06b238a2275d203206200a417580bf221113165ad8b2b1682201c4fe44639c6e105472543979ea63312132c76f07023fba123d2a3169108a62978f1e8127024c6884169821e3c7a0a3c29304ca0a7c09080cd008e051c31685c306c20c9418e8b832402421c95f936b02d20e1c7f082471ece4634205864526a6413c11485f7072d10fe24b8258872f043c6e58cb51c4e388c6ae80c917fe00b45e086671fd50e1e4f685610c89091e900908726d6091a139c48b098a09cc537839114f909ce1cb839d177d091e263810f1426091c2ee41698242051c192831d053e170c5c18361210e4afc149908d02d209044f691ab0c8a157c2314169a11a4804843936b142605a4123c4311779051e0908047053e0974149832506c209cc18e9087257e13ac9b5843f070e051c95f810f26a60fa4127840b048e17de12c849716c1051e4f68ce309ba051c8184387898e421c4b3810f14260e1c123443f82420c9418e908709d6259c21f44eb853e03fc90092610ede4752231c4310a3910fe192831d1f2a0a4c14f86a702d339c40b44387994e222462590f90c2d091e6e58cb51c4e388c6ae8ebd041f00b45e04169821e17720aec72111ce398a063ce5b0e3e397204fcb31169902761c38e50812713fc2f0867b0da902267aa85648003022482c80008113027c0ae400182ba031c0d2816902ba069c0498089018e091c4c2836b06520c9418d809f013a024c0008247032e048c07f820f1e32232a1f5d0871d750b8e94b8d52853b1dac3b7874e852b458c5a44279968a458c5b340c7818e243c0ae41c5997e36646e885f71ca903a6622848118ad031e0ae809f013a000412381a7034a03a41aa836304f20b7c07f88a5091a071421f82e317ca1bfc7ce85810b0616142e28f8d018e) (ReplayFast.packedGroup 6 0x29a0c1c1830eb51b8e25591e28977146c8da423b847a15bc0e880010475097e12f86e285a33c6c25d426384c60b42452c03d130d22260228c76910f09044c0404b800e012a436c49b090a30923a7c24f0a9e358a39fc705265d1ce611b886c81d303a424b81c28bf31ce424b8481153512ae93484ab1efa0004322805905423fe400b8f670a3912ae30f8f490956170450985c30e7e19144438001210e048495f81c51f0645f41628f330e0e1d3c444878b23ee17e2444d0a113de2bca443c5bf095517862fd88da8a0b247420b8a0c880b141c28285e10809220e1b080588c570004315480f901e1e043c18bf2901f30f43c48bf68baf434493390731f9117462db930d0c0a175c81e40838ba2020a38ec80f114d14ae37d852b17ad057656680c78e3a0574063487d83fa1d52438d08d02c120d62df8ddc816f093c05b8fd689ff03fc313445f847e00040028ab521ca3de47b9442d847e0004002820504123dcc05e81bb007a3da209bc835026e117a204c04924350bd623a82f508ed0fb63338025804a0c9c0128871076e2984216826907be480c68a8fdd002a427c69c8f7d09de13fc21740259efa07147bf92bf210e413c7ae842d18ca00540009155058a0fb443e84090862141c8cf802506de015c4f78b0290fb3df421743ed9efa09a4003801507da1cfe2e08430802b3df4851860300291cd62d88690885b10b443e87350e7e0a8c48c86e9222d21f621687350ac23df40e2887d23ee355c767842e90fb445c105c0010696255c145836f21aa082a216c867214621f47be810f085a378c78f487d802e219c2aa855b1efa21c420f81211efe45144f78f67160521c64338f7d214610c2433cf7d0389212e65c929e901b141c204480784564522402cae523d10a2e3b687691f160a2a3fcc07f046a1e1c2f988ce8fef08945bc88f3007a405a323cdf31216387a30dc61b0c8d1fd626d88048fd70a8402c40a780be108405347e5a31642323eac51507991e7615281c48f0b44c41b987eb10360e923bacd8b1ff91d6e0ad91cc8eaf1fe41e2474fa4960dba379c73d0e661a8c8df86068de31cf439986750fe91b5611c81168d9f088c0dd8c5280370014009801b22d6369a365c007205a3b12088c2150222079235fc2cb03b11a662638f87099515ee50c8c2f1e062fb228bc28f2141076610481d900e509f620e827c89fb15ec37843f19b1a4d746e44137861e20d478582cf1e6d04b60fe8136816f145c840407394b601cc4f280010d950286336812f155101ce34c8f4f01421a1c3678a57149e1a9c52e864b13261b5452786cf14ae028434386a714ba192c4c987750d9e295c0508687149e1a9c52e80730c96264c11a817f10461ef4428900b09fa01b403c83ef146e180c217407387e2292c3678a5701421a1c3538a5d0c96264c076823502fe23c4476875b0ec61afc36088711046209c40f87bd04323ce47c282ed016e08d40bf91a9201604b4037807900e61e7485b46a7846a4502050c7850e9e29740508a550d9e295c3538a5b0efe100c5278361146e17c48ca83ef252a1bca3a7c74f06d2065c51b807900b232fa36ac49514a1028636a83f114961b3c52b80a1146e1d5c4c9824f0c96296c8e38a5d0c9e297c35c86351105028605087858eae264a050c64b014200523abc49b14b50fc63678a5702fe3d3c527823507e21d5c3c18a5b1bfa208c3de8851112e0684886927d00da0fbc2f4842e8eaf1d5c1b48a5c87e31b3c52b8a5107e2264c7a78a4f02fe3c9c3de88230eeb1f5452d475787e2264c51b8f4f149e1b3c52b817f0fca296a1f8cf4f149e1b3c52b8a5b0f0e0fc451b8dfd1046225c325928314b91d4e0bf8dbe87e33d3c52782350d9e295c0bf86a7253248041408a5104ee29343609043101a214c3df83f10342294c036860e8e9f192c4c946cf94b61a9c3678a510de21bce2418a528de30fd4806906908f51b5652886cf8926296a353c6990ed6296c24d86a68d97126c4c946a79faa264a2bdc3f50ed615ea34cca59092e296a34acc3b22c62fd233fc61d141519c6000808b00b1199e000902b0c5701640904627800201640924601846e3f0c0ce40b98172229a2fec00100b115de86290468a3f3df428e451b800214361548058898b1d2c7bb41e983d2480225ac76b0ea5128e2a784af146215dc3b6925888c70c9c55043138626271a223cb591356128c5ab43138c8a3fb478c831287ab0d8c1b080ac8633088c64c43138b8e3482145c34b05150b864f9813919850b0675b895685232bb48b18b1c823b47ec08e80ff0fed09ce28d897a84a7118c65e41c586d200520b6c7810a1902765b0827304b1024e16082bd0c4e3afa044c77306964bea00ac1210112001c00a829300020cac04e816d22aa024c8b2824108164bb4263887d1e46450c223416d813a0a8c00a832b0112001c022810f0126093c12080e7017e13e414881c4827b0a4422b409d802a0224003809d0482024a04ec015008a0d4c04e8645002e0cac8aa82ab05d64bca04ec09d002a2e24195831f0112001c0228001257e0aac04982c504824bb40738a61017e03041c2813d247e24142178fef0ce2426c70d413d89f20aac1a9870b0eae032204ec0150112001c1278093808a4afc0928a7b26a50226193801586d20484049809d054e005430080891e46))) (q (q (ReplayFast.packedGroup 6 0x134192831d065a0cac744800b098e393c05081cf03e206a468b82e705c63b049b591d501fe1dbc05b41a99bfe0b3430840a1928e232c16681a880171c7c2d5800b014237fc0e7894682ab02c412e83d300e21c7c0ea80f30cda0104457815509b600e4490800b039e251c38041578e3e16ac26c81db0141055671880b184ba0754026831d065a17244688f95098e4192038c1d504ba03cc026832d00e2172446880b106e6381a058c0711f2a131c19681d50b92234407983d30cda097445780b5005a04bc02691d910061ff43db888b02ae073c75585a50d220e8c703875b23863a72038c1d5008e0f4c079804d115e0cb42c782d700e202c40aa91d910061edc50f415583aa03cc1e9866d04ba02d402688af06e20dcc1738e0908360f341cd87fa80e30f4c45784db04ba02d401680f3025e096c026837d062a014c03887fd2336476419a837302aa0dc417341559c021a3c6e3407189b600b43d8882d02aa01c43fa4315879204bc12d87990f421ec4445880106290df61e48055081e418a16bc04d1d19075602682d7115e03cc05a825d07a60df4196858f1d1a07540eb812f09b63ee420d8e8a83ab19b4016812f1a8a34dc26d841b09aa3ee41ed83cd03aa20b438d88ad0da10b5e026832d06fa163c07983d30cda097402088af06561c7c0198a93007234d2019c71f03ae0b5c019878508aa248426b8e4f1d021f546ff43cd883600e21bec8af01e60f4c1be85ab1f2a131c12e871f006634821bec04d1ca90d7e892859c84bb0c9470f40518b5619b401687a30fea304c38c8717105a014441740b586be0c9405a804104ba484422c8cc8816b0104196832b064a22bc079825d06be0df467a92110b561c7c05a84db1242002c01981cf18f2011c2278fe1195502d638f866d025e32a4455800b06e61d6c26384d90b4215fc3758cd319b2145463f81cf016a15921bec35f04ba484445780f300820134192832d06560df41e6871f07d224842ee43e9839e251c63a43cd884e337a1bec041065a33d41af825d242203cc02088af0cda16ac38f837d11161a4426d8cd686fb0d7c12e921101e6010402688af0ffa210c8ec837105ce0df463f888f0c2633521bec467089e320c1e687d50a1619ac642435f84ba48440798041009a22bc192832d19fa333c66e83e919620df4490882b0e421ec467b87fd108647641b882e706be0f343ea850b0cd633aa1f4c32d009a010467e88af04ba484466e84db01e619b41928ccf06e60fa48ec8c8d10061ff402387b7111620ac39a81cf07461d6c7f08ce686fb073c0eb894719190976026804119e601041928ccb081603cc020804d115e0df4269866d0b561c7c01c825d0b9a31fc0eb82d700661e1426c8ca919b2184e3ea835e8b9b1c7c2d58f952106131c019845d19110976457840b09a603cc336871f00720df4020832504ba073c0ed89470b9a3e5484184c7001632ba01cc03909b61e8a2e6c947195222ac3ad88cb19a50976269871f06fa102c0798041115e0c943fd85cd0bba097465488ab0c230dcc375425d808e0104196825d11a6234405f8d17128e160c94381f90a4637a22eec71f0b5603cc02088af19b2136433745cd80820134192831d065a17247ca88d1098e185a269c041065a33d2173c32d05cd0df60798041115e0cb467a8ce909a6223c498800b190e222c65687fd11a202fc8ec85830c2500ce01981d701410b9e65288d081e70c7470840b5808e3cfc060860f01c101463fd91b904561ff48ec81b1233619b4097825b09b600e41e480f306fa185443580510bba1734909405180a202d43cc40f38d7605f4097825b00720f2440a88171026202444b821910f61ecc8fa80f30b9a198c30882e70ca91bae8b891d88da31ff48ec468f853e3b3a18ac4db062919be49080a1005a32da2eec7cf113a47d22e1c22f22dd135e6b68d0d09ae3aa21f4c1d7006604bc33683730dd6055a18ac5b1025e19b48c241a99cd23a3c740875b1bfd010615280590352069415280411bc6013400088f31fbd0b3674682cd1bfd01363378325065a0c540268de2862b0fa42e188af064a0c74196825d0bba0d8415386d10f3a058418a8cb7198e32d46598a130ff6073c5de45dd87d2170c4578325063a0cb41958f7f258605842cb8c7b196a075c78543e98bba493c34783e902c2271a347c32d0d1e1e747bf468f8bba01b4192832b148d17761f485c311ce23c42ee92c302c1177647388f10bba0fa403685968bbb239c1f4806d0b860c94196832b0da24a9c322915521ba21e40078833021e1a3c7f788c7051a39c479d85dc90670c9436888e70b860c7412e83150b8e346c68788331a311e8e3d193648b2f165c50948f187d20cb4153879d11db058418948e79efe0cb43ce80e487d3378c192832d009b0da43ce804d0b86008c1f444d58b4a1352419c37310650c566a5903d062920ce4dd8bbd15ba0d8c50444d58e421354419466f808219ba46dd1550c0d234e1538f4291a3345c3ce8f409197011c7f0489f8202093c31348338d2220cc44f48af86563582455ccc9059a32a23f4d13b08611f6e1568d1e85df193c17740b38b5e02ca220cf7d255503160628d8b0881002601b88d3224e00243ed46838ac21564341475b825e19b43f4473f89fe3f1a010c01300411ce63c6873e814f14f439c40438086) (ReplayFast.packedGroup 6 0x2a8c62780ff1bfa0e74411882110121fbc00b83571766410c13b8301055a05d2179c497023d0b36140848d05f6055a15dc2810f1608340ab811f04ca3df409080db0482041c246849701d22e5c080865f218e054476483f71a26097c76980aa85031c5400082bf041a055c08f8265050a0eec1688823104a225c44282bb0502125c0748ec9172d0aee24b8c58850317c414287870af21b843b186b90d6a1adc334896f12e218cc3178f1084cb41d47be824f024219140dbc02f0249047e0ab820d057e2e6413281b718be0e7c0008a29046a0a0441087ef104e1f1c411880901fe3df4127811f019a192c62e932119020b6c62a82ad0576499c55242bb873e08d42a681e51f1e25f40d68bd90dea0e3414fc303061a46ec5da41b78c9631743c18fed036e0df44518c5484cb2e6415f815704ca2ed414f8ec901d10a7e62b8f1b10462144628902307de431c074426598ae3c6c411885101d200045148ec9218e31441f7910d06ae31720abc26502ae315c2488c2e82af000415f826502ae0a1611e8235144d055e132800102ae289c24e8a1882af09940ab84971859055e15f81071172208c44b87bd04ca0834000807f0ff21274244875304ee2e5c6218c4f0fba03fc255828518b601640ab42858fba0ffc76c859d0c52362438383ad07ae0c5c62c41578be618dc67d90c702ae336a132c107000209945cc8b8d00b2183c2448b9285030ef4939839d18be3fb4552420d820e2c9c1068265849e13fa106cb67092e2da2083c2bf091a0e6c132810705e6083414f8d9c841b0bcc14f8281050a09dc083929907b603fc00085c507be0b34497859f055a243415d8eb523a6030c10643df8b8a0bcc14f8285020e4a641dd867907be3fbc48686750f2e0ca4197933c87bf0bcc14f81072532197c4968329170613e45af42f387b603fc900876f06420484843926106520e22083c3db07be041c179920125520f8600582aa85e70a8c9568a12820f1bbc2098a13020e1bfc155828505e624321efc3db0d0e00046178a190f0e37f44118809112e0d4c1b48bab143230c400590f1259e43ba1edc0ff00021fac0458f7d236642841ed8f7d2252146c5f243db9efa1c22132c1c5073607a413290a10a3d099600087ea83d3000479887eb03d1030e1dd8ced073a030a106c3bb03a219ec7fa820d092e289a106c20d14ca4b945d9420d82fa08345ed8265154d0f5e616850f17650e6e1cd83df0c962e5a1cdc3db07ae102c0008a05057e2e6c5cc8787046a0a4c08783df172e120c1e2839b104605fc3de885123520684040d10d005a02021efc49717310f6e5cc83db092e2e5a1edc3d717360a4c0008a05057e2e643c38235078a208c44b927d09060e6a1ebcb8d09262e621e9c77921ed0f366478d671e6e09ca1d2c51b038a183215fc2bf074a192c15f83a506ca301c24b8c08857f0afc00f836115a22e642f8877f049a000402c90d9173a0f345cb8f650c1e0d441d38b9317022e14326920c879b2e642458b930202189a15fc6d700020afc5c38c09079a2fb42f783d306a62ea47738277214212245fd43d397da000415f8ae90c1a01fc02c8cf0879b3df41e68c0507a62ba41eb8f31180d0f5e00082bf18121dfc2f8919507de15bc863851087a7302494c8497180d0f366048ec917f60f242458c0687933df479843a59816007c5cd439b873613f457f929917250e6e583929917290206757805501010df67be837d0c1e2a521bec483154908ee11d86d885cf0a1417343718a5e0aaa1a3d0b9095e2b0219ac1eb202a07cc71d4333993a2f541c88c02863b182c95a431586061a1c185c14903510bd65ac80d1151d0b9e8b388dc813f29ac04f42e3846a417a16bc40d18464a5204fc073167e027a166c92f1fdd0af621e8aef15cd0a9e48f85fc84ff08ac92242658362208c40f880910224d441a0404f87be013a12ec23f11d5096e0a78d6a83b322640ec41db801646720eac23f1309000e1b985af0e4618541d2881910361f9c3ec827f000609ba0d4c00b0665032e86380cb05e9055e2dd85d9083e18220aac51b024103ee2239237136503ce7be842102c1037e52280d1159102de4ac834700e502d660686351811014e4eb863513a900be0058119020203fc07d8bd10a464adc0178053038a0c840178bd10a4603fc08c810101f64adc02981c5057a088c194936a81630ca40e240538b06162c88a86610c0d00be5e880ff019600bc1328d9e805f2f44291858b02320404017840b2602104a017c05301fe04645e880cb005e33142248cba80a716bc2d48e5e805f2f44291858b043e02d401780b100a6037c6ea40b1816202d2017c02f021e199441b80ff019602dc2248dce816f148c2c5821f01bd02d607d80ff023203f45e880b70a46162c10f80b500a6374c06fc73f06a61cba05bc29307c227ba05ac10f1e1902c60878a6681433ac48d440098b660022026c5af0615010635683ec8067362c23b400b8016037c020803305ad0106019800b0b7a0a9c1e9825d115e02d401680f3008201341eb80a109b616c43dc40a1881618242ec9228806722bc07980b507a6097438f866d014200cc20c80388143037c0054033915e03cc1e9825d00160cb419588d30b5600cc69a4071800227e2005c0b1115e02d41e980f30cda0974038871f02aa0f34016815703aa)) (q (ReplayFast.packedGroup 6 0x61410482cb0646016c02385bf0e8e1cc439d8165000a4a5c04d81870ee61a6c49741878c3e16fc3b8867305ce09820c2c047030a016c0b28fed008a486c5bc8fcd044a1dc47944185808e016c2df87470e8a05947f6893d254e19fc794405b839a016c1db8047030a05947f6832100160cbc94b84f9127a1674794405b808e1d240c1805b008e06140b2916b04ce44ec3a48fed240e25ac0d28186830b011c0b2800500b61a6c355895082d74c7c78b8d9081f703ec5948e5a81f71164292405b82ca3fb41e74047876e011a02bc0fb088e127c2508b74808f011c02b820903521a0c02d88d51ac1016e0238057041215840ea8165004617448078312808f015c1db81a9008e0d4c0b2816b0092016c0c2935882d7011c0058057052631ac79582a91e31016e02491e30b320eba02bc05b076e0cac0b28fed02d6015a02dc04706d207b40e1800b02ca058402388f50556069c0b281c302c2002c02381ed11ea0aac0c4805b215507b60e1800b02ca0584023829305420a8c18984fb1426245a0eac369008d070e0b8914a83130da40b08b7911ea0c4a023c3b70016070c0c48165008e0c7c94b8fed1f6e31a441e41cd82ca3fb47db41c3876e06a40238209001605947f6818921460f3c32e8fb703b60b2c1a191a508f906261db80470307002c0b28fed00af22647db4047876e05947f680570306003c01e8049008a011c0d4818923321a0c7af8e4f0a4e28847f6827909f206968d28270831345540b090a314260a3c0ed91e483070edc0c181a90016015c0b28fed030a478c0c3c4f91f6d06163718269075d060e02b83b702ca3d7c0fe815f02e205ac0b38955243642340b0836f08e21e2c12485970996043671e8cbe80af015c0c180bb043e088c1db8165000a06140fe815f063e25b46328d8b0219061602b8183044a087c11183b702ca19f410240578306087c11183b71ebe3fb401e8049008a011c0d48057040a1a0c2938561171e393c5f3418383060edc0b280051fda06140fe816b0fca40547708161240e14720c2c357076e06a41a28933233205947f68023138d060e0b2826682d707ec43e416584823fb40ad81650202189c09287f112be060c0f781ff0116040406d80dd0482239447e813f1cca02bc0b541838116040406d80dd0482001c48f895b11fa27b4732855902d73c94289858b227d05967f6824102b6037428f80c9024a421c01783b7000e24dc0af9343070e1d147d580e903521a0c727415b8242048c080851e823f047c405415789620ee20a8c5b9254e455432086e522c9050625187690ece0d1a09bc101110e4aaa08fc16b08a63a3208bc2d721520542062c831097902d60df83a9040902a60078019156100de01b87b504dd00ae0b3802b0152031419480b4818b02a4110802b06d63fb411f8367065206942168a250aba3dac796843081530d540158fed0c8a0d9c05480c5085a02d42ae8185011a3ad42c085bb051e076c06b40c581520d9c1aa800b1fda0eac18d80c521a20614112811700ca22d42c0858b244a0b0a08bc1a50c8a2e3c06bc2731ca903160548001005608fc7f68645000a4bac04780992246108412e88f32012434493391210ed2160c2c288b70306031432c40a986ce00ac1aa800b1fda19140e785b5179e035c05a8abf0151035e322840b032e06140d288b3079a0b3c719830f04e502d611f800125d6023c04c88f303a902a6000836700560d8c5e7835500163fb4322840b039e00141c7831b1a6202d40298239077a209c3d780a925d601b4047809904ba03ac230811681532f3c2058197030a0694459813680c72ad40de845e8057035c927800b000208fc7f6802b00c615742a981a702820d8c1aa836b06ce047c0548329179e43b44d6849516a102a6054800b1132055c10d85930885055e7b5831d2322076c8f48468828300ac0d281a7047e000498e87f721a5047e01e81f11f7d035e01590d1210900ae0158063847e15d2015c55d0aa600ac0c480630a124d1c10392f880570dac0b392eb030e056c11f855d0aa6047c0ab85271fda002c1b38165038640dc80792ad0056434c68081411d420b5406b41c39c9e3dac8b6831d00ca490c4f78afd1aed05960008c33138a30ac5a882390df61f344be415b82ce08fc2ae8553023e3dcc0b2815b1ee6059473f415b9ee608fc4848a1282af154c2ae8fed047e0d8c0b392f925d63dcc08f818702ae056c0b2c3e51f6200ac2c08dfb04a5056e7f6855d0aa60d8c0b392f925d6061c0ab823f023e0dac7b9815b1c9e302c0b28dfb121202d4604903d25a505966688ee500160d9c7ab415b9ed610ac6fd8cd082af2fb45f78bf917e22e9c9af86c1109a224c1b592a117ed047e2709017097d018e0c48001000a08fc97581f502b605940f680631b1619dc202858d2479041e03b89b709362e6203bc10700ee073408380771616047c2498af4823f041c03b83c915a101de10682bf020e055c08f826505020bcc5cb81c30002289c6fe88210fde208c4288c5b0c6e0e7c07f8f7d08163b248638ed90cbe313c1f783f707f210cc886807715464aac06680db04be0b6c156830080ef00045138dfd10422234413884118b618dc1cf8285039e1914835856d19ee40fc87580d900ee1bdc789846a85030aec14082bf041a055c08f826500020b341798b97144e) (ReplayFast.packedGroup 6 0x3b5c2038909031e1f4425b8381207a13cc09e83310a09032e23c876f200d011e14782850ade147429382b10382090400180cb252a3d9c21d804705764c2c4b4854712b90aee1208e3b0a4e29b4080818d080e3254484903d0992395478c8eac827f40c409f418da4ae04040c68887027d011e2c685850b36011c6fd40cb8ade149c142828f0562000c0e0824114da14743b7865b1da2401c21d80cb231e03ea09fc2411b8a4aaa065c2410a3a040409f9257010e32540c882410a3a040409e86450196189c4b58bd0856315bc2a184910c310a3e2b789c6850b124424b85291871099e5918267163e0a1457d84a10912268c44f8b04850b099c58f8b230936120c4d18b051efa183a140c78918fa21a4414856f0ead09e638285551bd509be75b901484cf125c59141e193f2268403d8af8836f04047be83f51ffa3fec21491c323f506167be817b836e0482070c0e51a4d030e3638d2c810745ac452405f8a3a4a544e3404380160dc2020cbdf03b500f62e08645117a3df409080411d6900ee31a83d2804300f47f080e50042146c72940218bd2008478c80e50042010c01d8f7d007a047402f84ab0c8a039c05e801710c23d9c5de817b098a2bda02fc4451c6500ee021826500420a8413281191efa0a4c01e8e451b9e38ac255864500760be470180e7002e02f40418f6710c2120c5c5404383c2008602184490041010e0218421231a3952021c02101ca3df47d6918d1d32104401e8f7d07ce04747be800100da05ec2378a8911de192c83a8503142e309c6148185183d008601080e51efa463474e4021807a099c21080c307ce3bb42c4802100be42ec480804280bf1084776858123ba380c7b382c90ed63f5409e402180be00f405f83d101c21d740104267807a43d40728f7d1c063eb416486650bee2d62132c5fd01c9004e1a482f1044d003e009800f06ce3aca130c6ef0c19097e26389ff1c8d095e00c800f10b24862124c7830efe2d22114c9a909362d220d0d0d11f91047600583651eb60d8446b81a109560b4c0d0862100020d8402c81a10956093444c83a70239068692e8bd083131034854847a82f7147c75c4089811233b20b5c97f0482478406d824882731cc40c4412b91063df43818e3900da04e409584ab0c723952095c51b1efa1c0c71c806d027204ac729413997ea287409c8bae82571fac8f68f7d04523df43818e3900da04ac5fb8bb10273460c1688fd305c504ae02c82931efa002c71c870300da17ac5cf880f23063db416881491046207c0b587bd1e720684171821702f604ac5bf894112860bbc327825705da1f8c158800c81371c0c71c806d04be026c7be89fd16ae2cac5ad823702da3bac87481390f7a0d844118f1b1681097e20584bb1e31097606980d500e5094e2788e9b0351092647281192475088e0e683ce843731540d99098841b3cf412293091e7e08020a0c54f0281081e38991be83eb1e2c42d41ed8f061df463941cd9a2a324c23a408190a202020abc2731cb5014e63780530c6a35a2061d1370b0244fa044c0c314fd008e1ae80890e761d04011402f805e24942b9402fa4d2058468a85c1000a055c0e68f01085e19144e5802f22aa324c30d8907206a399c7e08fc883ab000c32241cda25e413c32241958f1a1d142b94157924a15cc4928fd51dea1ba4017cbe90c89009e48d91d0803b16ec75a800b004e012401791bd084a4afc9a9824f0fbe02fc00e815721462f440644157804e46f421281c4805f009c00e91bd21a2000c32284250482049401780c8804f16ec75a801d079e4344072401d803a00148de841f009210248b58032803b46f420f92950baa16ec2128fad0a263f2c3b890e3003a0714303401d802e0404000836506ae073400e8027000e1d640ca8156839b3f2c4a885df2385070e4028adb23d105763aa815c834f340c6a041a59c66357c7068d9119363472086c0590219062639d8772816b090c05a416f8a9a4144823404b8482416c0039031041205bc02540258f161a849b680250e9906161d08f7a8307183c544416589563fba098c8b503b502ce55781a880b724cc7f040478e1a148425c8438806f0b7c246892e8007061402d804702ca0edc35186ad0306000c01b908d01660c840b0929722fa016432382e081671cc439d8918806f011c1db805b0d46000c02c81830d5a1aac0c28165197e3ad402c82d306b627ca001cd8102ce08fc0cb8183008e1ab435183b7030a05947af8321252e000c3a2908d02c24d0c41a84c31e3223dc5e6844b17da0e445a84003808e0c8494b83551b02059c11f819703061ab41db818500b6073c01b873d269e24f49a193030986000c8d091c10b163e349754037808e0c8494b8d8102ce08fc0cb81830d5a0edc0c281cf031212d4691893d21023534001c4f9016600dc6cb8e1d1c9a383c0018df0806f13e40d280371a8e363c6c281311b1906966b38e251c2e37e4098c4cd06e62cda01bc5af006e356c6b580031ab100de09880368167366c7248e5b1bea38840598e128313060c0b2835500b608fc7f68f5f030a0edc02386ad02ce0c8494b8527227607c43998fb51b0245ac26187f724c244b427c84d104f1060e02383b703061d14197820883070edc0c141878516076a0c2c32d008d016e005805b0399026e0b0805680b7011c02d87470e8a)))) (q (q (q (ReplayFast.packedGroup 6 0x202444b901906822da48278b7522c643a49b7910f0142074c01685a5083a09f410c80ed178102e63698b2f0d8e1db403983b303460ecc5bd817d045605b47e28b691bd6149c00580b882c742445b9415f9f6e3df421783f5019105760018b7c82b31c7480d413586a22d22098c2990681044e9908b69264218d45b540f58a4e3ddc14b8d1f0a760962040c0810006036632280d6815f090c0e0891500660812052c149071e4c22040c527014a0e0c05782510002043c0ac8273004e02045788a49164a27ec566822f0a6e1e1c8e480d9163603d44118feb0e9e2144133910d0d723dec1ac8de0810302942938383015e09440138001021e056429a854d148204c452289e300e61d3c3d4817f04ce1ae451c83391a7a08d481784831bc2208c04080a0815f04d40ac80a50706149c2a68537134a03d4069927b134a149c1338251239e2bc401389fb0f0605fc08980a103a602ba0acc0a5099e28f42a68b0e826b264424d8a448227044c7bd40af82fe08b410c87a50f96209c3e088510576077c13381490d520d5c2778ad9094a06d2052c15d026a05642938ea30a922c2432e8279000227dc1158b1d15d62b1c77e8ff701b218e42418823104e2084580885110121f1c3f780a5055a02bc0d681cb03be2b840a482af15a61ab400b87dd04ee058c133815f09dd058e382878b01861b24588904315a902be58e8ff71046214400089f70e0a02bc0af826703ea0adc0de805c82bf129425790fb1621057609a8a4302b31e342938572826b150c24b8a44826328fc0a08a4081eb2c6c0a08b14819748b480140a9852604c2031c16700c502162a69047074241ba033d077060d0196217851c806705c4019806503f61e4a032c03303f6001c022832f00ca019c042864901820074001834c80cf019419781f303d6059c0b180f5006607f40a480a902ee04d41ab801d00ce10a473f83770d3215ea054c32f02c607cc98181eb044e059c07a926503f6001c022815f066a362c49b80511d7101961978033008a059c0fd800703d607cc03285810b161b0c05480cb26060cd40f981eb03f6001c13785e68197089409a83571096019c75b85e681531b1493281fb03fa07ac0f980450196021411283ff079d02160fd800703e602a404240cb800e032c2d6406583d607ec0b3831f00660cbc0ac81fd226607cc0b180650016191427f80f52072259c4f784f902b901960f981eb02ce058c07a80330dae499419580652072076c98d8d991ba232fc729840b066d0196197803323ee07cc0f5816303f6001c4b6822700ca0bfa0b1c3690067011493281fb000e07f40f981c3027606ac06d80c12606058c2808033079d06ae0e1832f001604ec93281fb000e07ac0f99015066a249c75b8051047e0d840d5860d040108fe0f981eb02ce01140e181fb000e405475b831f047e0dbc47d831122ba36ca11fd26503e6070c09d81fb000e07ac493832f066a014480a8eb7038a08fc2008eb8847f07cc0e1813b03f6001c0f58927065e0cd402890151d6e002c6d98edd0555070e0e181fb000e07ac022832f02be08fc06d82a7038a40c447d82c4847f057c19781fb000e07ac0f9823f04a60cd4493805084a7002c11f8871063e07ec06080bf17a204ca11fd265138d070e0d592650386271a100c9ef2635070e0d581f303d6059c1b080f506a20cbc022926503f6001c02883351c7602ec060884b1ffa0f3a0d5c1f303d6059c1b080f5065e07ec00380db023a0cd402840a9a6060cd2028c429003a10ba027c23f01520d5401581cf0816000404c92f903563dcc005800f009e36f421691ad00920e3c194816111662f0c27a899f1e1634c47b8830f07e2014479b404f8132070c6bd804e838702641b192f9047e06ac007800b01520d5401581ff009222cc10080030ac6094c70f8b8f0385094e68f8ff92051080611f835501324be40d5800f01520124459800102c2013c0ff836300160dac01585570ac2094c3438201093208e412a915b156e2dda12acb6d18c2320463142018a4e080424c8c1515d6303c60b8c1110fe1ae431e86fb117e095445485e924650afe8738c97114d080624c8b46809f02641b1823f00160dac7b9835500020afc4d489b913821aec164804f040226fc1c783b7138618f450342bf8a4e026411f800b06d63dcc01580010586458c4ed87830592434c0278201137a0afc4e983b7104227744468378859307fc024816105a502a6000800501510b0e1b3835506d600ac00089b11e36208c44b89b5134e266c17285f113650b062f2936a857f3c6c1df83911379063e160818e832306441fe4221892a21b210ed0051ac104fe110813e8197087406540878b02021a07ac5fd01e907b63c381ec83eb1a840fa42bb846a1ffa158c11d07a90a3e002800111d10a1602c82e084db17fc2f042038092175a0dec74707d9063e17b8944831b16e4378413f837a1b3a088c22d0221032e11286ca810f16341364047866636c2018c56f092200c42a1861880630a3c04380470ade147408082850a4e070412080cb087600c494a876f0fa204fc3388124810f15bc985930e80630a142b7851d0a4e0a3c08080cb0876070492b8241008e38ec01887051da61f440438591027d00c62b7851d0a4e0a1414781010196011c12081c11c76012c21d83fb261600c40c6813f0406) (ReplayFast.packedGroup 6 0x2c2c1aa8d7f15ad057e1b5815d049621bc58c8f4f15da099c3c188a3159105761b18aed01b22c2c0acc15f1639036606c815780e2197206cc08102ae29147f680d882af413c7a78aed00e22684116864504e6058c72d407182ae01c4576811d002a035a0abc07121b22bb2038c07125c60562038c157148a05745858071046a0eec293829102c7156c2a78b2516320e840cf415781020eec0ae8b0b02ae157414841578102000c0ab416195c61bf40b041578c8a055a0b0cb25010209cc81f415d82ce2b5c0b08b1d02c63fb45928071046a057457192af0e222c646408ac882bb058458e815d04ce058c7f68b250d1a01c411a86fd072a020482b416782c22c740ae826702c63fb4592868d00e208d45dd416380e205741338783148a4b7c564416182c2057c522416180062c946aa8ac882bf3e84564415d8c96056658e808122c5054611a86cd22dd032e06590468273160c2c9861d09c9045e4e5811701ea054433f8e591c62113472141179ca605443778117002a00bc1114117883e045a07ac01502c102261499077030d00f60008a150906283a00ac0151efa00f4218401581120ca400a40898b6e3df40038089038a077407a826d11b503d67be8089038a3812044c645065e0c843778687001617a47be840b0956043c00b80030e8a3bcc3568d4b02720d847bb82a30d66022435f8d8f196a372c84682b509660f6470c4089950a022412c80f5047504d606485cb0bf1045e2ec9164803f00940e78117003e192c061c025018615245ba829506ca007e01280c30172280c00f8b6f02fe04d45ba816d1f8904d65bd80b91406030c00f8b6f08062d2435c8025029e08ac0bf87bb033a129c3df8b7311364a8496c8b7c81872da409a904f004a073c08b8b7d018600940ac8f0725c62d242a78b7310ba0334333415996f602e4501801f16de2d6469e811d1691030e5be80c30172280c012822b003e2dbc80587bd1046411c7a78b4881871e4406183691591030e05c80c3140504d605c8a03004a007c5b7892916ea150c14a813516fa04dc1b28b7a826f08ac15c88630f7a402c42f8855112e21446a8877b0d720f8c344868b21f6443493e8055082a173c09b84ad108a20e424083f2826f400c21a8437079504d65b48b75004a150c14a801f16de02e4501822b02fe1c5413c8b73026a2dec0b686b9057e05dc87987bd10a2402c88684a900aa1054240883a826b2dd4012854306ca0a52012c13516f6058c012813716f9009609a8b7b00e624ac7f68b7522c6149c29d80311f6e03245b48025088104de05c8a03046a04d45bd8073003e2dbc3be83c5104621440ac8b75220e04dc5b4855316e64d7c1ab8b2e82b315048b14137826a2dec8828072826b01cc00f8b6f0172280c0bf813516ea3fb45be8777026e2d2411a84030d4e45bc0508b690d0e208c0a4855d10a24acc277413780e604d45ba88c5026d02be1d880ae826f01cc09a8b751fda2df45b981370d1a2da42ae8250826f01cc09a8b750f2a0d445978fed16fa1ddc00f8b6f21ce226c429935f1e2904d60ae87810172280c11b801f16de05fc7b0854110d220a478d8b49076204d459781590c020c5415f41358172280c09a8f60817302e45ba802b0002045e4d980e504ba348200fc01f140600044d9811716ea00ac039813716d21a4c0a08b7d16e6057c5a4825d10b9057e08b8f4f16e904de08b8b75003e280c1b1801f140604dc0a98b7a826f007c5018b49049204dc015807316fa411c410888d000226cc116854b048e1a34394875f22f104de00f8dab1405045e00f8a03017315bc0008fb6803f059c7db815f169204740af8b49017224ac7be81ab003e06f408091eb026e045c0c841bd82ce03220d5c0b902ce064c06491f307ea195c92b415f821e059c0af8b7b16ea3c6c41187bd1012225c0d5840b036a2cbc36981931e1e03220dac17d05ca390417190f1041e46a20d5c1670279057e0b3813d02be059c5ba83650356180c2fd85ff12562d248b1852721461bbc2a088e316f906ae3b3876b1ea1057e0af81679e9e02e47f68b7d02ce15740a08b73034714d47284167969208d405c8fed16fa2da40b38b7b0d1a1b7c8bc85e90d762cbc1a9870300164c4456441678d3e02e2061c0791faa26ca05cc073045602e45be80c31692091c0b392c516d1059e92a8b7502ce067e8238827103a217429c8c9f08aa400a0b3c14116e5030e7a780b916fa01cc5ba877b06ca2dec19d88630f7a202444b835106c22cbc56490f10d761fcc87440b980e602e4061816386ca2d22061c16316ea265c5b480c316e614b48b1416386d238e43258ac9198226ca05cc16316ea02e48278b688173058c5ba8b7b00e6053c05c8b2f04fe1ef441185c325ae2d2205cc16316ea1e345bd80b900e608ac0cf8351169209245b081a3078614cc4118b730f7a059a0d1cb3b1bcd067e383924b24921f243b981c71e95059e039814f02c62dd43c680b90e0a1dcc00b89b3033e0d4c564416396f602e4039816d02c6053c340886310d21ef44148f1b169209fc1a88b2e82c72da40b38b2f02c604d643488291e3604d20b1d1a702c505de41188631e36469c5a4827916e5059e1158d2d16e6002c29691a722c6218c5a483b320f102e6039822b0d661b4c3638b2f16f605f405c8b490492170c41188270f7a)) (q (ReplayFast.packedGroup 6 0x1c54068829303ce0444683932105ba1254004872c8147317400f8c5f01460d8c6048783015a033c7cd40a386c2028c60440cf811e2a9400a89d50a4e154410d408f802a27546b4800318be02dc604801513aa25d44bc802b145201f4047840b0d3e31740678c5101be3dec1cf8b6881bf1df411c806f078a208c4148851112e010206cc7bd10a2225c02ac15120160154020408f802a023c4ea40d59452317400a89d518ae236419d8bd910c60d441d387bd176a4c9c13f83030615033e27e83c681473174514801513aa08e48b7882300fa01c41a98015145201f40388c5d0f06275411c8bb50016028a05bcf4f015b00546b489d48137005424c89d4802b2da40568241013600540c240ad815a3024783809b019e02dc62840cf815a3024067836518b9033e0008a29154a315c2a180ad181208ac04d801512ea1e0409b82bf18be1a1c3c783b3179502b655280ad18a2033c62b854322c5033e04d8f7d000228a4325907518ba317c35c9047074235f441185e911c102b6056809b016f06dc07440ad954a026c971864b09fa41d4293856b188a317c1d08001145208ac82388270f8e033c40f8f391046202403b865303da25e407c82ad015a2f641e08577100e40cc0a68178815b31740008a29053e1fb204dc09b003e19149908e54813730bc83a849118ad00fe080824f000204b494f803f21bd021e0bd801e80fb27546b4807d154a275411c8fed18be1df41e28827103a12146228087042a03b40838fed18be091493385751db2315429384332001021e4ea807d154a3fb462f877d00f2021c55e407d93aa034c03e408793aa035400f407d93aa08e404387ad104a01f41de408793aa021c047c495185d021e4ea8239011e041c03c86d501de311486383ef01d6026c149897709fa021c1fc8c5102a231741ab8516813701e462b8789157a085c7d7409181a60212047c0ed042501f61ce8b6880bb28b455240418efa49f488686a70d7216948b085cf0d1221d43cf879b10d61be443b86510ec900be4da8989080626ba011c07d01ea01740058d150b8200140178041079e19148aa8c930c3607340848ed9083e03cc01182aa80fb00bc4e3805d80ba01040e2808f002a002c15585bf095600bc1a98b830e16017a02ec05d005e010404a81d51fc2147c7b380170c8901760208121054a055400a84ab000200bc45e809b0256260c20b82c6805f00bc3228fed24d203942e085b711d900be9348645032a190c30e864500ba3fb4072800722aa186c483802f201e114202ec6450f1a1d2c2b9404180fa017402080d90c8a038c827900f1fda039413490dd015a06540e48a13206a12f42e3922f021901f60208645209e0364071805d21ba037c14280410c8a3fb4072900f00fa3c6404885c71a4a0af4458921725bd01f607280ad00fa21cc05b8c8a81c701046d5864481bf3d3c02040d9805e010685180d901ea170402e8f21079e010432e40d9938e017602e800b002a04740008059095618b43159087019a46340ea80d90b2e037c3b7838b177a3cd40388ae715862b741088acf1e623ef496040df802a047400080590c5646342cb800b01b2169c0ea805d021e037c4f78def196a363c8478dca81bf059400080590c564afc8439155058a0a3202ec6450c563c0400a918d01be000402c8f770e821cdc5e2805d210e002c00a800100b2063c06c8597257e27bc8d592c080bb00548c6800b00020164255821f01b20bf414589ef00b9037e0ea800100b2421c00a811d0ede12ac88140d981ea4372051d01f20f1003600688031421026608f8f2f08c901f671e809900fe01f44c64099933a01ec4fa4061851201840c440919316126c50e408f8bd2045a041c2a900b2020c047802b04c9023e04882a9010600bc86e40838a360f3c4e38423011e020c048d1231fbd023e00281391e91020e047851b079e271c211800500b20244041408f8a36271c89180f51fbe146c00283cf138e02640478423014638e483b8e3f022a041404c80e280e301c400f80df02761c541a891db1c3d01c60ac826706ca0564133815713f2007c09d871501b22c2c57691db258a01c4522415995ae037c09d871502ae27e406c8b0b0eee1a3496a86bb148a1b740ac88951632223429886fb04e61c92038c13b02ae27e406c8b0b00e226841198f59104e2194053869f1639056609d80711342055c4fc823301b22c2c74b8d6f02924c2458e40df871e04ec03889a102b20ec41d38a4501be2b8c7a781b10b2a2c720acc01f071e04ec38a80711342055c4fc823301b22c2c576848f104e1f1c0ac8a45075605820acc54b01a249aa09dc0711342055c4fc823301b22c2c5928003148a053c0ae8aed02760e3c1d68ae301be06c43e181de827705745768b250006291406c8b0b02b22c9409d86a30006291406c8b0b1ffe2c64299815700b21e2c4fc814f02be1c1c4a98751005e08742cb8af882bf0574576815713f203645858b25000629140a78071134208cc5718f890f863e7a09dc15d02ae0dbc59289f900e203645858aed000629141338281163a1e343c1814f1eda100c0f08b131ac23bc4017832f02760dd414e92fc82bb0d941338b250006291406c8b0b1e9e2c7429f815713f2053c300817d06a22b5a0abc15d148a00ac0ab415d82ba054c133815d1e9e2bb40af8b2501b2) (ReplayFast.packedGroup 6 0x450e8055048207042ab8171040a0e3c933803480cb30ec08e806380621a5201ac0351875017e5478b590eee1a340a7857c80ab08d43be8715077627341e188270f8e2194547805f00c2002402a82b9187501862a5926a80ab2a3c02f885d07761c541cb82350efa27341e1881f1022208c44b880910a21ef4414896112ca131c0a0854f186a49ec61f8f7b00aa43ec03c84a5036a442c27b909717a5017e0668a8f01a6012c4e4405780ae2a3a02cc02100c9012e09080219efa008c005802100d6016419481d9060a012a02ccf7d004244647be80630a3e000402c82a1214204040a3800b0046146c02f85050279017e7be80630a3e000402c82a1214204040a3806100420474005802300da1c0c71c832909f2017a031c06f00c6012e03080211efa047428d8f1900ce240c194804a80df00847be830525c5018e0108f7d012e4464011806280d70cbc010406180c2008c59c40619efa00843569128804301847be800b004644dc2c1802100d6093c876813c80d7008c09191870cb1019e120809702b5008628d8f7d0046002c03090851b3244dc2c484c70ae2000402c808b0526046c08c80671ac200840e781292061019e01184e9064e24d497184f9027901860118e8700c241b40fe80639fc609c2030c0230016000402c8061011602540318007035205ac0108fde80c7008c00580611d0e3f7c0ff802080c3367c22c8d9080bf203c4fe8b4116b62d5c5ae8b2b046e458c774872111010176007801c80af00044e380011392088402b836700e1015e125921707760a4c02b810b00ba06b486388bb2645017600089c901a608bc0428c410d2600242a490990171015e61f8bf5045e45bc4118809052618340ed8277081a0a2c8308c3520860d545d7404f809e04744e4404f839e1c5408782f50c8a1f4c070404d8002271a025ce1908b6346a020d0c700c100d60188bc6805f003c0e240159fce208c44b8e408023121c35e400f802216e4377800f06ce1bcc19f86b109ce131c3038363065e0c84194801500160004011802f01ca00ac027803503e21e5c10391e3070900be0cb840b0896018c44c81a500e62ee46a381d71a09005682c800e8023003c82c832f0016003c00080230652076421680e4801f0054008800f004603947ef40158046395423080411a41004600a92e3002244ec0aa40118022005428d86ef0b7210a42ec802e80830054007913b0f4d00be83a860f1faa4b8c1278429257e1da426f8eef10190056377800f0652008c008800b05a616e449180150a1a01cc5c7802305a6102c1978d611caa366465f8dd104d6053c02640158652003c011800b0022107c89182d3002a04848e18fad019100561698fb680230cbc0058329004600447d8911909ce0762008c6ef00224c94011809909761bbc19485b90c0a0984149800b0baa17649928007031a178c7b540118dde16e430285d50bb24a5400a86ef0b723334850800b264a0ca40118011107e13e402b40158976183c00780e500230cbc00586ef0b7218142ea93250652001c01181d9031a3dac2738fde801f1bbc0078003085618342dc86050baa176425d832f065200448de805f048a4c242ae9343269e377c276401186c20cbc00583290046082444c91530a4e139c73f8fba801f0cbc00583290dde008c2dc800f0412023400882a906c2291c001889909be3edc11490d120121da46bd8507005e26b2008c329065e003c10486ef0b72020c19f86f306b6139c358400f802a0a8c190800b0652008c020801101ba012400791b7079e42847db828301262dc2007c01505520104024842901ba004400182a30642002c19486ef004616e426f804b07ea42840078093126613e4239813280970cbc1948023079e08341384041802a000c1548329000e0cbc19086ef004616e4020842901f607c40fc8e3b00964afc05990308097486c138404185460aa41948007065e16e420f9135034244ec34e934f127a4304035804b079d0056197832106521bbc2dc80830c0e0d6c024913b027e001c9a7933700ce0dba006c627257e421c4644009801201c40478aa5002a27540208c5d00ba317c3bb807b0d7602446288181016e302403e83a1208e208c413806f1012225c3e3901b16d203440068a7303ce01d409887e10db5024605680911452010462e805d18be1ddc0478aa5002a27541258f4f181201bc1d09047104e1f1c069907103ce08540a48d0700da4442048c091002a0024038807d1812275403c819700f6017462f804118ba023c5528c5701aa1a1c880409180120054038807d1e9e302203dc00900e200545da807b145201f41a88c0880f70d545da406f811e1534552405d80ba026c6d58c5680bb00240388015145201f405b8c08808302b40a9800900e20054514807d06ca3022004c369002a27546b4808f154a007c05183a3002a2754068836118120034004816e801b00544ea8c09091e209c3d7808f154a08b44508215012100260048a29011e2a940a5814d003e028c1b0805d002a2754604848f1046225c4048851105231743bb829312ea25e403d806f033230bc0208c5109fa311413d8353035e00345da405d802a2754604848f104e1f1c047805c801300241b68c088013028c0478aa50a9a028c00a89d5003e123c410888d0fde209c3e38c5d032e023c55283a30eee))) (q (q (ReplayFast.packedGroup 6 0x3f543b39087071100ee00a8021081600f401f803b00c20714325805e80c30084090913b1425017e0008a35046a07b41e288230f7a2764038836f00fe1d4c1868c6722ba09dc46782b30bea273a01dc01508fe00843078c00802b00ec24980148077124c01d403f804239da01ec00f0c960e9201dc52700460084000810f0032192c01f805f208e0e840058121104e332c06687c703ce052431a88df1b4a1a1c2d982b510ce298c6ed40158032017c01f80150c6a120c3bc80210242033401e8b4304560e8c01d8a2b177e2ff42a7846304b62fea02fc05f0042183c2418a7c80bf000402f80210906183c4f5405f807e192c00582350906017c2a78015152e3204039405f8c6a149c11a88b9104222343958823101215ac02f8a9d14ee13f49658303061a29a202fc23511722084446872b10461de402f90790d1a2994538830d2595017e3bc88b922f24cd4410403f807e0084241860f153d00fe01f8743002a300a01fc03f00020084241860f144500fe01f839d002a13aa01fc02102420334117852700463fd4413881f0f8e3ce4824926b03ca08540d681b3007e153c73c8ebd17c6112422c800f003a1c3c740403f8ad601dc5ee864f0fb60bb200cc05f00321f4c01f401980be0064010860f00cd00fe00c864b00ca0064011800125c63f54933854f0ed6018c7f9803f1ece40dc03085151aee2862031c01900ca4b8c2a792670906018c6138a8925363072030c00100c60064032926713d24b8c2a785270042033403083a10305018645c8821111a209c3e38021207e1cb43b0868705b20714458806110e5019602f806500ce018c0008483142e308411a8c81169d019e2418c2880cb005400c40638032047401084830c1e2faa02fd075003314740108121019a0474011849707d63c146fe8787104e20843e387ef0032017c02480dd08ae18642af85450c7205d41568b291d062f2468f40198202047400c80bd0182036c90384571cca15143b780172049017e073802113cd016e67f85d280af4afc843817b2356032202ac5db0e7d013e8d086231a99013608080211e3900d60808b02803f016c7b340158042183a009d13b003900460088c3b002a2fd478d823d104e21940098c3f0062229a009c01f151e004461d801517ea3c6c4138865002600d4004836b076e28740538c40803f004461d8015006a002429f8694802b004461d8013071e00d40048015151e0d941b18c3f06f6287200ac11d1392004c0088c3b071e00d4004800318820d943428c3e802300443c88b5906ca2fd400a802b1fda287462082351fa2320461c4015802600441b28bf5071e00d40048a8f045e0ef441187bd06d20dac1ab8071143a2ebc0a7817d0336192c4e44011987e004c011803500120ca400f8bf5242e00441db83ad0e722a3c61c87c516b214cc4ef9099143a00044e4401180260ca418d8c3f006a0024620868d1cde0c9c6bc812f071e007c5fa8fe71046225c4b0896516b200441d5802b17a6287437e823525421c9c00a86b70d6a18c431d9173061100460098c3f006a0024620838f003e2fd47f38821111a208c44b8011151d007e009803500120d8c1d983b1143a017c6204013809a004c7b28bf4802700d40278a1d00aa30fc0098c41009a3fb4547802306ea30e400489df003d01560098c41009a3fb4547802306ea30e40d98035001214cc0278a1d029e0d94351894d17ea1c1c0f1839317a501360098c41004601541b286a30099015661d806300160ac41b080710c1a4c42009c04f143a00d40048013187608dc92d853d10c61a543de811d06c20d444e48071175e01e487440138026015c5fa4013806a00242a3804f143a002c11a877d078a208c40f88211e72223402a824500ca30fc201907906f230d45d78bd3061a064c0df8d890f56433c13b82ad002603ac1748b9080cb013c50e869f00a9015e0278a1d006a00241b2811d06c20d4461f89c900e22ebc3bb868d046601e4774404f86c60dac5fa8c3f00ae00044e4823922de209c4328035001200ac61d925b00d101363aa85270d2900d60328035009e09d461d806b00d900d6027804d006a019c0378bd3119a00cc05a406f8006019c03780651872013c61d85291882007c3e683990c8a39f2037c04f1876287411b803500ca30e41c783b518821f4c29540698006310201ac04f138e01940278bf5006a2a3c61d878900de30e201ac021009e30ec0328c3904821474427851301ba036c5ac8035037606fc0348bd3015606e45c84035809e00841208963109e036c032851d0a26222403389ed071e00d2036c04f138d019e02780671392149c0358c3a80cf013c033406ba2c604745fa404f80d6013c5fa921700ca30e40368a8f00df228c00f406d9fda31042ae8065034630e2027c0651872013c2ae8fed188219143e985351cb5013e547804f25a23102035c0651872441c547927b0a4e156c620806b009e2fd2035c22f10ba032c1d08455193d01960358065209e3102032c07500d6050461a854f00ca01bc883806d015e2fd2036ca1d187e1ddc0bf83bb00da0294050406f80ea2874037805517e901d6035854f1f2e4874015805717e901be90e806a80db30fc3bb8a1d046625844b28bf51a663dec411882900f20362035c06500cf126461d4065939204745fa806718824b9c03240679392) (ReplayFast.packedGroup 6 0x1242cc8027001a42c400d8145000900363eb871f1cad002e0058015001e07c40108049003a3d9434f90d109fa4c24804802b02123b64062876b240e11e423a800d004a108447f802e803f00040058021002a003c0e78003003e434427e93091ac203144a74011804600440634001809200041f390d1001d00ce011837e8063008c28c402f83160dba010c033001d007610191c28037130453a81a8802b004400781ff00663b0c011800f03fe0044019862500060052008c05d064a003c0ff803303ee00bc0088257084215d400c801b0041004600781ff0066012412f80030046004400ac1131ca9004600790d1002a003c0fb8049003a4cec00882ab005e10bc8a38fbd0031005600780030046035c00781ef03ee076c75b81db00920054008801d01760d24054402f8002003c0fb81ff0ae9000600089c6805b00044e8402980021022013c00100a5006e000801a800b00143ba4025800a0c62010c0051149007e0008c6e803b0004479401980020f3a00bc0010cb900560008912802300048f1400f80020392006c0050051001e00089e0800b0014000c0010482008c0108007002a021a003c00700963c1c00680011fda09040e780230042037495f90870c1e3cc4777817b05820094241804721c22d92006c0010cce07fc97140078002090401e4001802e0044007800123d60472000c011098e0004010800f005e0714149804b001a008c00580b10d5e1ab434e80070ba62a0409391c3007e36948a68e728023003c1a98021257e003c017804b001a016428e81c500223ea48a3843100921714424803705d50046010800f005e0f82000c021001e0714343802f001a000400b80190022125c24883eb051e27c421791eb07ee00b41188543142a28bc3c482bf003a28ca008c00d0022047401881428023004400c80170042003c01781c5085e0fdc01391eb092e007c60c92550d5a31ca013c019002e008400781c5092e23e455c801d931e1b9c37686a50d2e016a008c0190042003c0e28687005e009c24b8491002210bc01683ef003a2aaa013c781046e0064010800f038a1a1c0068543114e218c44b86dd004e00b408e8142805b00840178f46804f1b5c007849706a62eda00cc0350042003c0e28687001a000407b802f009601641f7801f0bda007400b801909c6224489d85f90456311c2638023021e35cc7528ea719de3a7c453802d0cca168c4318837101243c419081a71cd9007e1b4800e803b1e0446040178042003c01781c500962cf400c400f8016009c0109311008241dc00780010076012c00e804d0072002c1b7800d004620fc27c80c3009e005c186843e802f01340109087257e00e401d804b00464dac0d48045013e014400b87550202007a027c0231c4a116470c404d8042421c01c8007000200ec020800b06de012c00682df009a0d0c143804f108e4b2c19e810300aa003c00e8a6302e63e4c2b384cb00ed015601c8001007601041b7804d0686013c0109087070a002c0138057007200ec006835f1db204d2027c001007601041b7804d050e002c013804b0042013c02a9310809f000401d804106de01341a580390016012c00680230f2e426c027863e80af008479a404d81fe008484392bf0072000401d804106de012c85792608073000401d804100160dbc013804b004600840268715002e0eb486a80390696344402a8d0908ba0a6a02ad077202246842c3403986520c9c18d802103b63dc41f8860d003a19b4205830f00722cb2026c329001a01542b4804d1d0d015601d83b9001a01043cb800106de012c0108f630e2202fc95f8055259a3d2c3b940558082009c02580210ee2082c9008089107d013600580270096008400e93108083009c025802100160d5c020800f003a01347678b8e80a3003404e404d804239fc21480108083009c1ab800d03b63b3c0208058807b008c010805680770084126802302f6013400680c8806b00342a185f8804f020401d8035004e01c402580cd001a125c5758a4316421e1c53983ad15c100ee0068b0308da00ec126803c8077003442b80710046125c31c8efd1c49009e38a800d0706009c01ac00d004200d2013c001001a074401d82ad0e2a01c402580cd004e125c38a8aeb158e33e47ec8f5880770034010803b006b00d478e403d8046008495f908702f646ac562403b8e2a012c066800d0002074401d8aeb14860e847ac88270f8e41240f28ae1035a06cc58b87111a7e347a01dc49700e10066010843114260042006d0751e9e003497140118032004200ac4930031003600a800d0c960ca401d803d00020084058836f0636093c7ea80510ed2176401092bf0e7e0d3a01ec001001a192c010801501620dbc18d800b049e008c2178055247e0d6c26e8ef100790156010800d00aa10ba01ec03d0249015601d8001001a192c010801501620dbc18d824f08623ad40f485810c1e3bbc078403d844a040407e8fa9118500ee333800d8042048401e803b003200541278021142644ec0248eed174240dc0e2858909ba0c6c006403b849e008c0108086802b005401d805f13b20184038800b004204841278023021e018c007801d0b6a01540b4845920f5018e010800b1e690186010800b00224a640178371085d017e00a803b00220084090805f038a00bc3f4405f8c960084000836f061a)) (q (ReplayFast.packedGroup 2 0x6001800522d244ec0004005800611840098d208007117472840018046395400080150032003c34f90d10006001400380331d7a1c7c7304007805a00243468e56800b313401880068003007c008801f000201240118e550042005400581a9000a0f740148ed904c61084297804303b6005a002c1a90e2a) (ReplayFast.packedGroup 0 0x118e5508b238b400080231ca9))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27387 : (runProg 6 (evenMask 217) (s27387,get4 s27387 0) p27387).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4431 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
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
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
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
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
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
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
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
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h38 h40 h44 h86 h88 h90 h92 h102 h108 h120
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u104 := (R u40 Z2030 40)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6381 u24 24) u44 44) u88 88) u108 108)
  have u95 := (R (R (R (R Z6382 u24 24) u44 44) u88 88) u108 108)
  have u47 := (R (R (R (R Z6383 u24 24) u44 44) u88 88) u108 108)
  have u111 := (R (R (R (R Z6384 u24 24) u44 44) u88 88) u108 108)
  have good : Claims4 f s27387 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3559,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z718,(R Z4948 u86 86),Z718,Z718⟩,⟨Z1809,(R Z5729 u120 120),Z1809,Z1809⟩,⟨Z2689,Z7459,Z2689,Z2689⟩⟩,⟨⟨Z164,Z3827,Z164,Z164⟩,⟨Z948,Z5144,Z948,Z948⟩,⟨(R u40 (R u38 Z2032 38) 40),Z6722,(R u40 (R u38 Z2032 38) 40),(R u40 (R u38 Z2032 38) 40)⟩,⟨(R u113 Z2956 113),(R (R Z7743 u44 44) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4192 u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1181 u95 95),Z5288,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2230,(R (R Z6896 u44 44) u108 108),Z2230,Z2230⟩,(R u127 Z3151 127)⟩,⟨⟨(R u15 Z531 15),(R Z4710 u120 120),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1482,Z5436,Z1482,Z1482⟩,⟨(R u113 Z2525 113),Z7177,(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u63 Z3270 63)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3615,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z747 79),(R Z5033 u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1848,Z5763,Z1848,Z1848⟩,⟨(R u113 Z2738 113),(R (R Z7518 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z186,Z3868,Z186,Z186⟩,⟨(R u92 Z1004 92),Z5173,(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨(R u40 Z2049 40),Z6762,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z3003,(R (R Z7835 u44 44) u108 108),Z3003,Z3003⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4282 u86 86),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u92 (R u90 Z1318 90) 92),Z5309,(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨(R Z2344 u111 111),(R (R (R (R Z6954 u24 24) u44 44) u88 88) u108 108),(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3196⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z4781 u120 120),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨Z1516,Z5504,Z1516,Z1516⟩,⟨Z2541,(R (R Z7214 u24 24) u88 88),Z2541,Z2541⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3677,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u79 Z786 79),Z5068,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1920 u102 102),(R Z5787 u120 120),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2801 u86 86) u120 120),(R (R Z7542 u24 24) u88 88),(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩,⟨⟨(R u65 Z227 65),Z3927,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1072 u86 86),(R Z5197 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2133,(R (R Z6802 u24 24) u88 88),Z2133,Z2133⟩,(R u63 Z3037 63)⟩,⟨⟨(R u65 Z449 65),Z4429,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5363 u86 86),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R u38 Z2362 38),(R (R Z7029 u44 44) u108 108),(R u38 Z2362 38),(R u38 Z2362 38)⟩,Z3218⟩,⟨⟨(R u79 Z648 79),Z4857,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1629 u28 28) u31 31),Z5656,(R (R Z1629 u28 28) u31 31),(R (R Z1629 u28 28) u31 31)⟩,⟨(R u113 Z2573 113),Z7292,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3759,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5092,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u40 (R u38 Z1940 38) 40),Z5853,(R u40 (R u38 Z1940 38) 40),(R u40 (R u38 Z1940 38) 40)⟩,⟨(R Z2855 u120 120),(R (R Z7565 u24 24) u88 88),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R Z295 u102 102),Z4054,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1141,Z5254,Z1141,Z1141⟩,⟨Z2169,(R (R Z6851 u44 44) u108 108),Z2169,Z2169⟩,(R (R Z3096 u28 28) u44 44)⟩,⟨⟨Z492,(R Z4577 u120 120),Z492,Z492⟩,⟨(R u92 (R u90 Z1431 90) 92),(R Z5393 u86 86),(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨Z2393,(R (R (R (R Z7090 u24 24) u44 44) u88 88) u108 108),Z2393,Z2393⟩,(R u63 Z3238 63)⟩,⟨⟨Z693,(R Z4902 u120 120),Z693,Z693⟩,⟨Z1754,Z5698,Z1754,Z1754⟩,⟨(R u113 Z2634 113),(R (R Z7365 u44 44) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3575,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z722,Z4992,Z722,Z722⟩,⟨Z1817,(R Z5735 u120 120),Z1817,Z1817⟩,⟨(R Z2696 u120 120),Z7486,(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z172,Z3832,Z172,Z172⟩,⟨Z964,Z5149,Z964,Z964⟩,⟨(R u40 Z2036 40),Z6727,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z2966,(R (R Z7759 u44 44) u108 108),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z344 79),Z4226,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1259 u26 26),Z5294,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R (R Z2240 u108 108) u111 111),(R (R Z6912 u44 44) u108 108),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,(R u127 Z3162 127)⟩,⟨⟨(R u79 Z545 79),(R Z4735 u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1496 u95 95),Z5460,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u113 Z2529 113),(R (R Z7197 u44 44) u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,(R u63 Z3274 63)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3619,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z758,(R Z5039 u120 120),Z758,Z758⟩,⟨(R (R Z1866 u104 104) u108 108),Z5767,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u113 Z2745 113),(R (R Z7522 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z190,Z3876,Z190,Z190⟩,⟨(R u92 Z1016 92),Z5177,(R u92 Z1016 92),(R u92 Z1016 92)⟩,⟨Z2095,Z6783,Z2095,Z2095⟩,⟨(R u90 Z3007 90),(R (R Z7845 u44 44) u108 108),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z406,(R (R Z4301 u86 86) u120 120),Z406,Z406⟩,⟨(R u92 (R u90 Z1327 90) 92),(R Z5341 u86 86),(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,⟨(R u38 Z2350 38),(R (R Z6958 u24 24) u88 88),(R u38 Z2350 38),(R u38 Z2350 38)⟩,Z3200⟩,⟨⟨(R u92 Z608 92),(R Z4788 u86 86),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1529,Z5601,Z1529,Z1529⟩,⟨(R u49 Z2545 49),Z7253,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3704,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u79 Z790 79),Z5072,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u40 (R u38 Z1927 38) 40),Z5833,(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,⟨(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R Z7553 u24 24) u88 88),(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R Z2805 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u65 Z238 65),Z3974,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1083,(R (R Z5205 u86 86) u120 120),Z1083,Z1083⟩,⟨Z2141,Z6829,Z2141,Z2141⟩,(R u127 Z3051 127)⟩,⟨⟨Z459,(R Z4458 u120 120),Z459,Z459⟩,⟨(R u92 Z1375 92),(R (R Z5370 u86 86) u120 120),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u38 Z2366 38),Z7043,(R u38 Z2366 38),(R u38 Z2366 38)⟩,Z3222⟩,⟨⟨(R u79 Z659 79),(R Z4865 u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5662,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2577 113),(R (R Z7307 u24 24) u88 88),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3764,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z877,Z5125,Z877,Z877⟩,⟨(R u38 Z1944 38),Z5864,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R Z2881 u24 24),(R (R Z7592 u44 44) u108 108),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4110 u120 120),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R (R Z1150 u24 24) u31 31),Z5261,(R (R Z1150 u24 24) u31 31),(R (R Z1150 u24 24) u31 31)⟩,⟨Z2180,(R (R Z6869 u44 44) u108 108),Z2180,Z2180⟩,(R u92 Z3106 92)⟩,⟨⟨Z498,Z4586,Z498,Z498⟩,⟨(R u92 (R u90 Z1435 90) 92),(R (R Z5400 u86 86) u120 120),(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨(R Z2398 u102 102),(R (R Z7094 u24 24) u88 88),(R Z2398 u102 102),(R Z2398 u102 102)⟩,(R u127 Z3249 127)⟩,⟨⟨Z697,Z4911,Z697,Z697⟩,⟨(R Z1761 u102 102),(R Z5706 u120 120),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2647,(R (R Z7398 u24 24) u88 88),Z2647,Z2647⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3589,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z728 15),Z5005,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u40 Z1824 40),Z5743,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u49 Z2701 49),(R (R (R (R Z7496 u24 24) u44 44) u88 88) u108 108),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z177,Z3854,Z177,Z177⟩,⟨Z969,Z5155,Z969,Z969⟩,⟨(R u40 (R u38 Z2041 38) 40),Z6737,(R u40 (R u38 Z2041 38) 40),(R u40 (R u38 Z2041 38) 40)⟩,⟨(R Z2990 u26 26),Z7766,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u40 Z357 40),(R Z4242 u120 120),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R u90 Z1265 90),Z5299,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2318 u47 47),Z6933,(R Z2318 u47 47),(R Z2318 u47 47)⟩,(R u127 Z3166 127)⟩,⟨⟨(R u79 Z556 79),Z4751,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1502,(R Z5470 u120 120),Z1502,Z1502⟩,⟨(R u113 Z2533 113),(R (R Z7205 u24 24) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,(R u127 Z3296 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3637,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u15 Z762 15),(R Z5051 u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1870 u104 104) u108 108),Z5772,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2762,(R (R Z7528 u24 24) u88 88),Z2762,Z2762⟩⟩,⟨⟨Z194,Z3881,Z194,Z194⟩,⟨Z1026,Z5186,Z1026,Z1026⟩,⟨Z2112,Z6791,Z2112,Z2112⟩,⟨Z3012,Z7852,Z3012,Z3012⟩⟩,⟨⟨(R u1 Z415 1),(R Z4308 u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1332 90),(R Z5352 u86 86),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2354,Z6990,Z2354,Z2354⟩,Z3208⟩,⟨⟨(R u15 Z621 15),(R Z4795 u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u90 Z1538 90),Z5615,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2549 49),(R (R Z7278 u44 44) u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3719,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u79 Z794 79),(R Z5078 u86 86),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u38 Z1931 38),(R Z5840 u120 120),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u63 Z2820 63),(R (R (R (R Z7557 u24 24) u44 44) u88 88) u108 108),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z261,Z3998,Z261,Z261⟩,⟨Z1093,Z5215,Z1093,Z1093⟩,⟨Z2145,Z6839,Z2145,Z2145⟩,(R u127 Z3062 127)⟩,⟨⟨(R Z480 u26 26),Z4490,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u92 (R u90 Z1421 90) 92),(R Z5375 u86 86),(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨Z2377,(R (R Z7054 u24 24) u88 88),Z2377,Z2377⟩,Z3226⟩,⟨⟨Z676,Z4881,Z676,Z676⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5668,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2598 49),(R (R (R (R Z7315 u24 24) u44 44) u88 88) u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3465⟩⟩,⟨⟨⟨Z150,Z3773,Z150,Z150⟩,⟨(R u90 Z904 90),Z5131,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z2015,Z5871,Z2015,Z2015⟩,⟨(R u49 Z2932 49),(R (R Z7692 u44 44) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4127 u86 86),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1167,Z5267,Z1167,Z1167⟩,⟨(R Z2186 u108 108),(R (R Z6875 u44 44) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u92 Z3115 92)⟩,⟨⟨(R u90 Z504 90),Z4651,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1447,(R Z5408 u86 86),Z1447,Z1447⟩,⟨(R (R Z2477 u44 44) u47 47),(R (R Z7158 u44 44) u108 108),(R (R Z2477 u44 44) u47 47),(R (R Z2477 u44 44) u47 47)⟩,(R u127 Z3257 127)⟩,⟨⟨Z706,(R Z4918 u120 120),Z706,Z706⟩,⟨Z1770,Z5712,Z1770,Z1770⟩,⟨Z2665,(R (R Z7405 u24 24) u88 88),Z2665,Z2665⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3598,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R u15 Z741 15) u31 31) u47 47),Z5014,(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,⟨(R u40 Z1831 40),(R Z5750 u120 120),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u113 Z2727 113),(R (R Z7512 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z182,Z3861,Z182,Z182⟩,⟨Z980,Z5168,Z980,Z980⟩,⟨(R u40 (R u38 Z2045 38) 40),Z6747,(R u40 (R u38 Z2045 38) 40),(R u40 (R u38 Z2045 38) 40)⟩,⟨Z2997,(R (R Z7789 u44 44) u108 108),Z2997,Z2997⟩⟩,⟨⟨Z380,(R Z4266 u86 86),Z380,Z380⟩,⟨Z1287,(R Z5304 u120 120),Z1287,Z1287⟩,⟨Z2328,(R (R Z6946 u24 24) u88 88),Z2328,Z2328⟩,Z3188⟩,⟨⟨Z567,Z4761,Z567,Z567⟩,⟨Z1509,(R Z5491 u120 120),Z1509,Z1509⟩,⟨(R u113 Z2537 113),(R (R (R (R Z7210 u24 24) u44 44) u88 88) u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3644,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u15 Z766 15),Z5062,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1911,(R Z5780 u120 120),Z1911,Z1911⟩,⟨(R u38 Z2769 38),(R (R (R (R Z7534 u24 24) u44 44) u88 88) u108 108),(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u1 Z213 1),Z3886,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1063,(R Z5190 u120 120),Z1063,Z1063⟩,⟨Z2121,(R (R Z6797 u24 24) u88 88),Z2121,Z2121⟩,(R u63 Z3024 63)⟩,⟨⟨(R u65 Z440 65),(R Z4358 u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1356,(R Z5359 u86 86),Z1356,Z1356⟩,⟨Z2358,(R (R Z7011 u44 44) u108 108),Z2358,Z2358⟩,Z3213⟩,⟨⟨(R u15 Z634 15),Z4827,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1550 u86 86),(R Z5647 u120 120),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2569 113),(R (R Z7285 u44 44) u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3739,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5084 u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u40 (R u38 Z1936 38) 40),Z5848,(R u40 (R u38 Z1936 38) 40),(R u40 (R u38 Z1936 38) 40)⟩,⟨(R u127 Z2847 127),(R (R Z7561 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u38 Z267 38),Z4034,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R Z1098 u24 24),Z5246,(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z2155,Z6844,Z2155,Z2155⟩,(R Z3092 u44 44)⟩,⟨⟨(R Z485 u26 26),Z4526,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u92 Z1425 92),(R (R Z5379 u86 86) u120 120),(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨Z2384,(R (R Z7068 u24 24) u88 88),Z2384,Z2384⟩,(R u63 Z3232 63)⟩,⟨⟨Z689,(R Z4898 u120 120),Z689,Z689⟩,⟨(R u38 Z1729 38),(R Z5690 u120 120),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u113 Z2623 113),Z7343,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3493⟩⟩,⟨⟨⟨Z158,Z3799,Z158,Z158⟩,⟨Z922,Z5137,Z922,Z922⟩,⟨(R (R Z2027 u104 104) u111 111),Z6716,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u113 Z2947 113),(R (R Z7725 u44 44) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4178 u120 120),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z5274 u120 120),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R (R Z2210 u44 44) u47 47),Z6880,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,(R u63 Z3126 63)⟩,⟨⟨(R u15 Z513 15),(R Z4663 u120 120),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1465,(R Z5414 u86 86),Z1465,Z1465⟩,⟨(R (R Z2504 u104 104) u111 111),(R (R Z7166 u44 44) u108 108),(R (R Z2504 u104 104) u111 111),(R (R Z2504 u104 104) u111 111)⟩,(R u63 Z3266 63)⟩,⟨⟨Z712,(R Z4934 u120 120),Z712,Z712⟩,⟨Z1798,Z5716,Z1798,Z1798⟩,⟨Z2671,(R (R Z7409 u24 24) u88 88),Z2671,Z2671⟩,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3560,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z719,(R (R Z4949 u86 86) u120 120),Z719,Z719⟩,⟨Z1813,Z5731,Z1813,Z1813⟩,⟨Z2693,(R (R Z7463 u44 44) u108 108),Z2693,Z2693⟩⟩,⟨⟨Z165,Z3828,Z165,Z165⟩,⟨Z949,(R Z5145 u120 120),Z949,Z949⟩,⟨(R u40 (R u38 Z2033 38) 40),Z6723,(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,⟨(R u113 Z2958 113),Z7744,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4202,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1235,(R Z5289 u120 120),Z1235,Z1235⟩,⟨(R (R Z2236 u108 108) u111 111),Z6902,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,(R u127 Z3152 127)⟩,⟨⟨(R u79 Z539 79),(R Z4711 u120 120),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1492,Z5444,Z1492,Z1492⟩,⟨(R u113 Z2526 113),Z7186,(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u63 Z3271 63)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3616,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u79 Z748 79),Z5035,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1854,Z5764,Z1854,Z1854⟩,⟨(R u113 Z2739 113),(R (R Z7519 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z187,Z3873,Z187,Z187⟩,⟨(R u92 Z1005 92),Z5174,(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨(R u40 Z2050 40),(R (R Z6765 u24 24) u88 88),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u90 Z3004 90),(R (R Z7836 u44 44) u108 108),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4290 u86 86),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u90 Z1324 90),(R Z5310 u120 120),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R Z2345 u111 111),(R (R Z6955 u24 24) u88 88),(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3197⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4782,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨Z1520,Z5588,Z1520,Z1520⟩,⟨(R u49 Z2542 49),Z7238,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3324⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3697,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u79 Z787 79),Z5069,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1922 u102 102),Z5819,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R Z7543 u24 24) u88 88),(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u65 Z232 65),Z3931,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1074 u86 86),(R Z5198 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2134,(R (R Z6803 u24 24) u88 88),Z2134,Z2134⟩,(R u127 Z3045 127)⟩,⟨⟨(R u65 Z450 65),Z4431,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u92 Z1369 92),(R Z5365 u86 86),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R u38 Z2363 38),(R (R Z7030 u44 44) u108 108),(R u38 Z2363 38),(R u38 Z2363 38)⟩,Z3219⟩,⟨⟨(R u79 Z656 79),Z4858,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1630 u24 24) u31 31),Z5659,(R (R Z1630 u24 24) u31 31),(R (R Z1630 u24 24) u31 31)⟩,⟨(R u113 Z2574 113),(R (R Z7293 u24 24) u88 88),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3760,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5098,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1941 38),Z5859,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2860,(R (R Z7566 u24 24) u88 88),Z2860,Z2860⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4058 u86 86),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1142,(R Z5255 u120 120),Z1142,Z1142⟩,⟨Z2170,Z6853,Z2170,Z2170⟩,(R (R Z3097 u28 28) u44 44)⟩,⟨⟨(R u90 Z495 90),(R Z4578 u120 120),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u92 (R u90 Z1432 90) 92),(R (R Z5394 u86 86) u120 120),(R u92 (R u90 Z1432 90) 92),(R u92 (R u90 Z1432 90) 92)⟩,⟨(R Z2395 u102 102),(R (R Z7091 u24 24) u88 88),(R Z2395 u102 102),(R Z2395 u102 102)⟩,(R u63 Z3241 63)⟩,⟨⟨Z694,Z4904,Z694,Z694⟩,⟨Z1758,Z5701,Z1758,Z1758⟩,⟨(R u113 Z2635 113),Z7387,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3577,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z723,Z4995,Z723,Z723⟩,⟨Z1818,Z5736,Z1818,Z1818⟩,⟨Z2697,(R (R Z7490 u24 24) u88 88),Z2697,Z2697⟩⟩,⟨⟨Z173,Z3842,Z173,Z173⟩,⟨Z965,Z5150,Z965,Z965⟩,⟨(R u40 Z2038 40),Z6728,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z2976,(R (R Z7760 u44 44) u108 108),Z2976,Z2976⟩⟩,⟨⟨(R u79 Z346 79),Z4230,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1260 u26 26),(R Z5295 u120 120),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2295,Z6917,Z2295,Z2295⟩,(R u127 Z3163 127)⟩,⟨⟨(R u79 Z550 79),Z4741,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1497 u95 95),Z5465,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u113 Z2530 113),Z7200,(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u127 Z3291 127)⟩⟩,⟨⟨⟨Z35,Z3620,Z35,Z35⟩,⟨(R u15 Z759 15),Z5040,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1867 u104 104),Z5769,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2750,(R (R Z7523 u24 24) u88 88),Z2750,Z2750⟩⟩,⟨⟨Z191,Z3877,Z191,Z191⟩,⟨(R Z1019 u88 88),(R Z5180 u120 120),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2107,Z6785,Z2107,Z2107⟩,⟨(R u90 Z3009 90),(R (R Z7846 u44 44) u108 108),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4302 u86 86) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u92 (R u90 Z1328 90) 92),(R Z5342 u86 86),(R u92 (R u90 Z1328 90) 92),(R u92 (R u90 Z1328 90) 92)⟩,⟨Z2351,Z6982,Z2351,Z2351⟩,Z3201⟩,⟨⟨(R Z613 u108 108),(R Z4789 u86 86),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u90 Z1532 90),Z5610,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2546 49),Z7254,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3706,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u79 Z791 79),(R Z5073 u86 86),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u40 (R u38 Z1928 38) 40),(R Z5835 u120 120),(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,⟨Z2806,(R (R Z7554 u24 24) u88 88),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z239 65),Z3978,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1084,(R Z5206 u86 86),Z1084,Z1084⟩,⟨Z2142,(R (R Z6834 u44 44) u108 108),Z2142,Z2142⟩,(R u127 Z3056 127)⟩,⟨⟨Z460,Z4466,Z460,Z460⟩,⟨(R u92 Z1376 92),(R Z5371 u86 86),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2367,Z7047,Z2367,Z2367⟩,Z3223⟩,⟨⟨(R u79 Z660 79),Z4876,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5664,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2593,(R (R Z7309 u24 24) u88 88),Z2593,Z2593⟩,Z3460⟩⟩,⟨⟨⟨Z139,Z3765,Z139,Z139⟩,⟨Z887,Z5127,Z887,Z887⟩,⟨(R u38 Z1949 38),Z5865,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u49 Z2920 49),(R (R Z7618 u44 44) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z300,Z4122,Z300,Z300⟩,⟨(R (R Z1151 u24 24) u31 31),Z5264,(R (R Z1151 u24 24) u31 31),(R (R Z1151 u24 24) u31 31)⟩,⟨Z2182,Z6872,Z2182,Z2182⟩,Z3108⟩,⟨⟨(R u90 Z501 90),Z4634,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u92 (R u90 Z1436 90) 92),(R Z5402 u86 86),(R u92 (R u90 Z1436 90) 92),(R u92 (R u90 Z1436 90) 92)⟩,⟨(R Z2399 u102 102),(R (R Z7123 u44 44) u108 108),(R Z2399 u102 102),(R Z2399 u102 102)⟩,(R u127 Z3250 127)⟩,⟨⟨Z702,Z4913,Z702,Z702⟩,⟨Z1762,Z5709,Z1762,Z1762⟩,⟨Z2652,(R (R Z7400 u24 24) u88 88),Z2652,Z2652⟩,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3591,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 Z731 15),Z5008,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u40 Z1825 40),(R Z5747 u120 120),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u49 Z2706 49),(R (R Z7497 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z178,Z3858,Z178,Z178⟩,⟨Z970,Z5156,Z970,Z970⟩,⟨(R u40 (R u38 Z2042 38) 40),Z6738,(R u40 (R u38 Z2042 38) 40),(R u40 (R u38 Z2042 38) 40)⟩,⟨(R Z2991 u26 26),Z7767,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u40 Z360 40),Z4250,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R u90 Z1267 90),(R Z5300 u120 120),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2319 u47 47),Z6935,(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3175⟩,⟨⟨(R u79 Z557 79),(R Z4752 u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1503,Z5481,Z1503,Z1503⟩,⟨(R u113 Z2534 113),(R (R Z7206 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u127 Z3297 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3639,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u15 Z763 15),(R Z5054 u120 120),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1871,Z5773,Z1871,Z1871⟩,⟨Z2766,(R (R Z7529 u24 24) u88 88),Z2766,Z2766⟩⟩,⟨⟨(R u1 Z200 1),Z3882,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1027,(R Z5187 u120 120),Z1027,Z1027⟩,⟨Z2113,(R (R Z6793 u24 24) u88 88),Z2113,Z2113⟩,Z3018⟩,⟨⟨(R u1 Z426 1),(R Z4310 u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1339 90),(R Z5353 u86 86),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2355,Z6993,Z2355,Z2355⟩,Z3209⟩,⟨⟨(R u15 Z622 15),(R (R Z4796 u86 86) u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u90 Z1539 90),Z5634,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2550 49),Z7279,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3722,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z811,(R Z5080 u86 86),Z811,Z811⟩,⟨(R u38 Z1932 38),Z5843,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u63 Z2826 63),(R (R (R (R Z7558 u24 24) u44 44) u88 88) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u38 Z262 38),Z4002,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1094,Z5218,Z1094,Z1094⟩,⟨Z2146,Z6840,Z2146,Z2146⟩,(R u127 Z3063 127)⟩,⟨⟨(R Z482 u26 26),Z4494,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u92 (R u90 Z1422 90) 92),(R Z5376 u86 86),(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨Z2378,Z7058,Z2378,Z2378⟩,Z3227⟩,⟨⟨Z678,Z4885,Z678,Z678⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5669 u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2610 49),(R (R Z7317 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3467⟩⟩,⟨⟨⟨Z152,Z3774,Z152,Z152⟩,⟨(R u90 Z905 90),Z5134,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z2016,(R Z5872 u120 120),Z2016,Z2016⟩,⟨(R u113 Z2940 113),Z7695,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z315 15),Z4138,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1168,Z5269,Z1168,Z1168⟩,⟨Z2187,(R (R Z6876 u44 44) u108 108),Z2187,Z2187⟩,(R Z3118 u108 108)⟩,⟨⟨(R u90 Z505 90),Z4658,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1452,(R (R Z5409 u86 86) u120 120),Z1452,Z1452⟩,⟨(R (R (R Z2501 u104 104) u108 108) u111 111),(R (R Z7163 u44 44) u108 108),(R (R (R Z2501 u104 104) u108 108) u111 111),(R (R (R Z2501 u104 104) u108 108) u111 111)⟩,(R u127 (R (R Z3263 u95 95) u111 111) 127)⟩,⟨⟨Z708,(R Z4921 u86 86),Z708,Z708⟩,⟨Z1788,Z5713,Z1788,Z1788⟩,⟨Z2666,(R (R (R (R Z7406 u24 24) u44 44) u88 88) u108 108),Z2666,Z2666⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3602,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z742 79),Z5017,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1834,(R Z5751 u120 120),Z1834,Z1834⟩,⟨(R u113 Z2731 113),(R (R Z7514 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z183,Z3863,Z183,Z183⟩,⟨Z986,(R Z5169 u120 120),Z986,Z986⟩,⟨(R u40 (R u38 Z2046 38) 40),Z6749,(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,⟨(R u90 Z2998 90),(R (R Z7808 u44 44) u108 108),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z390,(R Z4270 u86 86),Z390,Z390⟩,⟨(R u92 (R u90 Z1315 90) 92),Z5306,(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,⟨Z2329,(R (R Z6948 u24 24) u88 88),Z2329,Z2329⟩,Z3190⟩,⟨⟨(R Z586 u28 28),(R Z4768 u86 86),(R Z586 u28 28),(R Z586 u28 28)⟩,⟨Z1510,Z5492,Z1510,Z1510⟩,⟨(R u113 Z2538 113),(R (R Z7211 u24 24) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3647,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u15 Z767 15),Z5063,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1912,(R Z5783 u120 120),Z1912,Z1912⟩,⟨Z2771,(R (R Z7536 u24 24) u88 88),Z2771,Z2771⟩⟩,⟨⟨(R u65 Z221 65),Z3895,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1064,(R Z5191 u120 120),Z1064,Z1064⟩,⟨Z2128,(R (R Z6798 u24 24) u88 88),Z2128,Z2128⟩,(R u63 Z3025 63)⟩,⟨⟨(R u65 Z441 65),Z4366,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1361,(R (R Z5360 u86 86) u120 120),Z1361,Z1361⟩,⟨(R u38 Z2359 38),(R (R Z7022 u44 44) u108 108),(R u38 Z2359 38),(R u38 Z2359 38)⟩,Z3214⟩,⟨⟨(R u79 Z645 79),Z4839,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1606,(R Z5650 u120 120),Z1606,Z1606⟩,⟨(R u113 Z2570 113),(R (R Z7286 u44 44) u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3741,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5085 u86 86) u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u40 (R u38 Z1937 38) 40),Z5849,(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,⟨(R u127 Z2849 127),(R (R Z7562 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z275,(R Z4038 u120 120),Z275,Z275⟩,⟨(R Z1100 u24 24),Z5247,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2156,Z6845,Z2156,Z2156⟩,(R Z3093 u28 28)⟩,⟨⟨Z486,Z4550,Z486,Z486⟩,⟨(R u92 Z1427 92),(R Z5380 u86 86),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2386,(R (R Z7082 u24 24) u88 88),Z2386,Z2386⟩,(R u63 Z3233 63)⟩,⟨⟨Z690,Z4899,Z690,Z690⟩,⟨Z1736,Z5691,Z1736,Z1736⟩,⟨(R u113 Z2624 113),Z7351,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3495⟩⟩,⟨⟨⟨Z159,Z3820,Z159,Z159⟩,⟨Z924,Z5138,Z924,Z924⟩,⟨(R (R Z2028 u104 104) u111 111),(R (R Z6717 u24 24) u88 88),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u113 Z2952 113),(R (R Z7726 u44 44) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4182,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1177 u88 88) u95 95),Z5275,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R (R Z2212 u44 44) u47 47),Z6881,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,(R u63 Z3127 63)⟩,⟨⟨(R u15 Z517 15),(R Z4682 u120 120),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1470 u31 31),(R (R Z5415 u86 86) u120 120),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R (R (R Z2505 u104 104) u108 108) u111 111),Z7167,(R (R (R Z2505 u104 104) u108 108) u111 111),(R (R (R Z2505 u104 104) u108 108) u111 111)⟩,(R u63 Z3267 63)⟩,⟨⟨Z714,Z4936,Z714,Z714⟩,⟨Z1799,Z5725,Z1799,Z1799⟩,⟨Z2681,(R (R Z7410 u24 24) u88 88),Z2681,Z2681⟩,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3561,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z720,Z4959,Z720,Z720⟩,⟨Z1814,Z5732,Z1814,Z1814⟩,⟨(R Z2694 u120 120),(R (R Z7480 u44 44) u108 108),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨Z166,Z3829,Z166,Z166⟩,⟨Z950,Z5146,Z950,Z950⟩,⟨(R u40 (R u38 Z2034 38) 40),Z6725,(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,⟨Z2961,(R (R Z7754 u44 44) u108 108),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z341 79),Z4206,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1247,Z5290,Z1247,Z1247⟩,⟨(R (R Z2237 u108 108) u111 111),(R (R Z6903 u24 24) u88 88),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,(R u127 Z3153 127)⟩,⟨⟨(R u79 Z543 79),(R Z4722 u120 120),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1494 u95 95),Z5447,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u113 Z2527 113),(R (R Z7188 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u63 Z3272 63)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3617,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u79 Z751 79),Z5037,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1860,(R Z5765 u120 120),Z1860,Z1860⟩,⟨(R u113 Z2743 113),(R (R Z7520 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z188,Z3874,Z188,Z188⟩,⟨(R u92 Z1010 92),(R Z5175 u120 120),(R u92 Z1010 92),(R u92 Z1010 92)⟩,⟨Z2083,Z6777,Z2083,Z2083⟩,⟨Z3005,(R (R Z7843 u44 44) u108 108),Z3005,Z3005⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4294 u86 86),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u92 (R u90 Z1325 90) 92),(R Z5311 u120 120),(R u92 (R u90 Z1325 90) 92),(R u92 (R u90 Z1325 90) 92)⟩,⟨(R Z2347 u111 111),(R (R Z6956 u24 24) u88 88),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3198⟩,⟨⟨(R u92 Z599 92),Z4783,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R Z1525 u26 26),Z5594,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u49 Z2543 49),Z7246,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3699,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u79 Z788 79),(R Z5070 u120 120),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u40 (R u38 Z1925 38) 40),(R Z5820 u120 120),(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R Z7544 u24 24) u88 88),(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z2803 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u65 Z233 65),Z3955,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1081,(R Z5200 u86 86),Z1081,Z1081⟩,⟨Z2135,(R (R Z6804 u24 24) u88 88),Z2135,Z2135⟩,(R u127 Z3049 127)⟩,⟨⟨(R u65 Z452 65),Z4442,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u92 Z1370 92),(R Z5366 u86 86),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2364,Z7034,Z2364,Z2364⟩,Z3220⟩,⟨⟨(R u79 Z657 79),Z4861,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R (R Z1631 u24 24) u28 28) u31 31),(R Z5660 u120 120),(R (R (R Z1631 u24 24) u28 28) u31 31),(R (R (R Z1631 u24 24) u28 28) u31 31)⟩,⟨(R u113 Z2575 113),Z7296,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3762,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z864,Z5120,Z864,Z864⟩,⟨(R u38 Z1942 38),(R Z5860 u120 120),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u40 Z2871 40),Z7582,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4060 u86 86),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1145,Z5257,Z1145,Z1145⟩,⟨Z2171,(R (R Z6858 u44 44) u108 108),Z2171,Z2171⟩,Z3099⟩,⟨⟨Z496,(R Z4579 u120 120),Z496,Z496⟩,⟨(R u92 (R u90 Z1433 90) 92),(R Z5396 u86 86),(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨(R Z2396 u102 102),(R (R Z7092 u24 24) u88 88),(R Z2396 u102 102),(R Z2396 u102 102)⟩,(R u63 (R (R Z3247 u31 31) u47 47) 63)⟩,⟨⟨Z695,(R Z4905 u86 86),Z695,Z695⟩,⟨(R Z1759 u102 102),(R Z5702 u120 120),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2636 113),(R (R Z7388 u44 44) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3578,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u15 Z726 15),Z4998,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u40 Z1819 40),Z5737,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R Z2698 u120 120),(R (R Z7491 u24 24) u88 88),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨Z174,Z3847,Z174,Z174⟩,⟨Z966,Z5153,Z966,Z966⟩,⟨(R u40 Z2039 40),Z6729,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨Z2977,(R (R Z7761 u44 44) u108 108),Z2977,Z2977⟩⟩,⟨⟨Z349,Z4234,Z349,Z349⟩,⟨(R u90 Z1262 90),Z5296,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2300,(R (R Z6918 u24 24) u88 88),Z2300,Z2300⟩,(R u127 Z3164 127)⟩,⟨⟨(R u79 Z551 79),Z4744,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1499 u95 95),Z5466,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2531 113),(R (R Z7202 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u127 Z3293 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3632,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u15 Z760 15),Z5041,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1868 u108 108),Z5770,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2753,(R (R (R (R Z7526 u24 24) u44 44) u88 88) u108 108),Z2753,Z2753⟩⟩,⟨⟨Z192,Z3879,Z192,Z192⟩,⟨Z1023,Z5181,Z1023,Z1023⟩,⟨Z2108,(R (R Z6788 u44 44) u108 108),Z2108,Z2108⟩,⟨(R u90 Z3010 90),(R (R Z7847 u44 44) u108 108),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4304 u86 86) u120 120),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u92 (R u90 Z1329 90) 92),(R Z5348 u86 86),(R u92 (R u90 Z1329 90) 92),(R u92 (R u90 Z1329 90) 92)⟩,⟨Z2352,Z6984,Z2352,Z2352⟩,Z3202⟩,⟨⟨Z618,(R Z4792 u86 86),Z618,Z618⟩,⟨(R u90 Z1533 90),Z5613,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2547 49),Z7255,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3716,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u79 Z792 79),(R Z5075 u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u38 Z1929 38),(R Z5836 u120 120),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u63 Z2814 63),(R (R Z7555 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z247,Z3982,Z247,Z247⟩,⟨Z1085,(R Z5207 u86 86),Z1085,Z1085⟩,⟨Z2143,Z6835,Z2143,Z2143⟩,(R u127 Z3057 127)⟩,⟨⟨Z470,Z4470,Z470,Z470⟩,⟨(R u92 Z1377 92),(R Z5372 u86 86),(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨(R u38 Z2368 38),(R (R Z7048 u44 44) u108 108),(R u38 Z2368 38),(R u38 Z2368 38)⟩,Z3224⟩,⟨⟨Z669,Z4879,Z669,Z669⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5665,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2595 49),(R (R Z7310 u24 24) u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3462⟩⟩,⟨⟨⟨Z141,Z3767,Z141,Z141⟩,⟨(R Z888 u26 26),Z5128,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1977,(R Z5869 u120 120),Z1977,Z1977⟩,⟨(R u49 Z2921 49),(R (R Z7623 u44 44) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4125 u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1153 u24 24) u31 31),(R Z5265 u120 120),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨(R Z2184 u108 108),Z6873,(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u92 Z3110 92)⟩,⟨⟨(R u90 Z502 90),(R Z4638 u120 120),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u92 Z1437 92),(R Z5404 u86 86),(R u92 Z1437 92),(R u92 Z1437 92)⟩,⟨(R Z2400 u102 102),(R (R Z7132 u44 44) u108 108),(R Z2400 u102 102),(R Z2400 u102 102)⟩,(R u127 Z3253 127)⟩,⟨⟨Z704,Z4914,Z704,Z704⟩,⟨(R Z1763 u102 102),Z5710,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2656,(R (R Z7401 u24 24) u88 88),Z2656,Z2656⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3593,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u15 Z732 15),(R Z5009 u120 120),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1828,Z5748,Z1828,Z1828⟩,⟨(R u49 Z2707 49),(R (R Z7498 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z179,Z3859,Z179,Z179⟩,⟨Z973,Z5165,Z973,Z973⟩,⟨(R u40 (R u38 Z2043 38) 40),Z6742,(R u40 (R u38 Z2043 38) 40),(R u40 (R u38 Z2043 38) 40)⟩,⟨Z2992,Z7768,Z2992,Z2992⟩⟩,⟨⟨(R u40 Z366 40),(R Z4254 u86 86),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u90 Z1268 90),Z5302,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2326,Z6944,Z2326,Z2326⟩,Z3177⟩,⟨⟨Z562,Z4757,Z562,Z562⟩,⟨Z1504,Z5488,Z1504,Z1504⟩,⟨(R u113 Z2535 113),(R (R Z7207 u24 24) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,(R u127 Z3300 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3641,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u15 Z764 15),(R Z5055 u120 120),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u38 Z1873 38),(R Z5776 u120 120),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u38 Z2767 38),(R (R Z7530 u24 24) u88 88),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u1 Z206 1),Z3883,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1046,Z5188,Z1046,Z1046⟩,⟨Z2115,(R (R Z6795 u24 24) u88 88),Z2115,Z2115⟩,(R u63 Z3019 63)⟩,⟨⟨(R u65 Z434 65),Z4342,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1341,(R Z5355 u86 86),Z1341,Z1341⟩,⟨(R u38 Z2356 38),(R (R Z6996 u44 44) u108 108),(R u38 Z2356 38),(R u38 Z2356 38)⟩,Z3211⟩,⟨⟨(R u15 Z630 15),(R Z4797 u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1542,(R Z5635 u120 120),Z1542,Z1542⟩,⟨(R u49 Z2551 49),(R (R Z7283 u44 44) u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3733,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5081 u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1934 38),(R Z5844 u120 120),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2829,(R (R (R (R Z7559 u24 24) u44 44) u88 88) u108 108),Z2829,Z2829⟩⟩,⟨⟨(R u38 Z263 38),Z4006,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1095,Z5243,Z1095,Z1095⟩,⟨Z2153,Z6842,Z2153,Z2153⟩,Z3068⟩,⟨⟨(R Z483 u26 26),Z4498,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u92 (R u90 Z1423 90) 92),(R Z5377 u86 86),(R u92 (R u90 Z1423 90) 92),(R u92 (R u90 Z1423 90) 92)⟩,⟨Z2380,Z7062,Z2380,Z2380⟩,Z3228⟩,⟨⟨Z683,(R Z4886 u120 120),Z683,Z683⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5686,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2621 113),(R (R Z7318 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3488⟩⟩,⟨⟨⟨Z153,Z3793,Z153,Z153⟩,⟨(R Z913 u86 86),(R Z5135 u120 120),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R (R Z2024 u104 104) u111 111),Z6713,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u113 Z2943 113),(R (R Z7718 u44 44) u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z317 15),Z4142,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1171,Z5270,Z1171,Z1171⟩,⟨(R Z2188 u108 108),(R (R Z6877 u44 44) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3124⟩,⟨⟨Z507,(R Z4661 u120 120),Z507,Z507⟩,⟨Z1456,(R (R Z5412 u86 86) u120 120),Z1456,Z1456⟩,⟨(R (R (R Z2502 u104 104) u108 108) u111 111),(R (R Z7164 u44 44) u108 108),(R (R (R Z2502 u104 104) u108 108) u111 111),(R (R (R Z2502 u104 104) u108 108) u111 111)⟩,Z3264⟩,⟨⟨Z710,Z4930,Z710,Z710⟩,⟨Z1796,(R Z5714 u120 120),Z1796,Z1796⟩,⟨Z2667,(R (R Z7407 u24 24) u88 88),Z2667,Z2667⟩,Z3538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3613,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u79 Z743 79),(R Z5018 u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u40 Z1837 40),Z5761,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u113 Z2732 113),(R (R Z7516 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z184,Z3864,Z184,Z184⟩,⟨(R (R Z995 u24 24) u28 28),Z5170,(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨(R u40 Z2047 40),(R (R Z6750 u24 24) u88 88),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u90 Z3001 90),(R (R Z7810 u44 44) u108 108),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4274 u86 86),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u92 (R u90 Z1316 90) 92),(R Z5307 u120 120),(R u92 (R u90 Z1316 90) 92),(R u92 (R u90 Z1316 90) 92)⟩,⟨Z2339,(R (R Z6949 u24 24) u88 88),Z2339,Z2339⟩,Z3194⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4777,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨Z1514,Z5493,Z1514,Z1514⟩,⟨(R u113 Z2539 113),(R (R Z7212 u24 24) u88 88),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3649,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u15 Z768 15),Z5066,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1918 u102 102),Z5784,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u38 Z2773 38),(R (R Z7537 u24 24) u88 88),(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u65 Z225 65),Z3903,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1070 u86 86),Z5192,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2130,(R (R Z6800 u24 24) u88 88),Z2130,Z2130⟩,(R u63 Z3030 63)⟩,⟨⟨(R u65 Z446 65),Z4422,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5361 u86 86),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2360,(R (R Z7027 u44 44) u108 108),Z2360,Z2360⟩,Z3215⟩,⟨⟨(R u79 Z646 79),Z4845,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R (R Z1627 u24 24) u28 28) u31 31),Z5653,(R (R (R Z1627 u24 24) u28 28) u31 31),(R (R (R Z1627 u24 24) u28 28) u31 31)⟩,⟨(R u113 Z2571 113),Z7290,(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3756,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z5086 u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u40 (R u38 Z1938 38) 40),(R Z5850 u120 120),(R u40 (R u38 Z1938 38) 40),(R u40 (R u38 Z1938 38) 40)⟩,⟨(R u127 Z2850 127),(R (R Z7563 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z284,Z4046,Z284,Z284⟩,⟨(R Z1102 u24 24),Z5248,(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2167,Z6846,Z2167,Z2167⟩,(R (R Z3094 u28 28) u44 44)⟩,⟨⟨(R u90 Z488 90),Z4562,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u92 Z1429 92),(R Z5381 u86 86),(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨Z2387,(R (R Z7084 u24 24) u88 88),Z2387,Z2387⟩,(R u63 Z3234 63)⟩,⟨⟨Z691,Z4900,Z691,Z691⟩,⟨Z1752,Z5692,Z1752,Z1752⟩,⟨(R u113 Z2632 113),Z7356,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3496⟩⟩,⟨⟨⟨Z160,Z3823,Z160,Z160⟩,⟨Z940,Z5140,Z940,Z940⟩,⟨(R Z2029 u111 111),Z6720,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u113 Z2953 113),Z7728,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z331 79),Z4186,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1179 u88 88) u95 95),Z5276,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R (R Z2214 u44 44) u47 47),Z6883,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,(R u63 Z3128 63)⟩,⟨⟨(R u15 Z518 15),(R Z4698 u120 120),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1471 u31 31),(R (R Z5416 u86 86) u120 120),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u49 Z2511 49),Z7171,(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u63 Z3268 63)⟩,⟨⟨Z715,(R Z4942 u86 86),Z715,Z715⟩,⟨Z1800,Z5727,Z1800,Z1800⟩,⟨Z2683,Z7442,Z2683,Z2683⟩,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3572,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z721,Z4984,Z721,Z721⟩,⟨Z1815,Z5734,Z1815,Z1815⟩,⟨(R Z2695 u120 120),(R (R Z7481 u44 44) u108 108),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z167,Z3830,Z167,Z167⟩,⟨Z960,Z5147,Z960,Z960⟩,⟨(R u40 Z2035 40),(R (R Z6726 u44 44) u108 108),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z2965,Z7756,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z343 79),Z4210,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1248,Z5292,Z1248,Z1248⟩,⟨(R (R Z2238 u108 108) u111 111),Z6906,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,(R u127 Z3154 127)⟩,⟨⟨(R u79 Z544 79),(R Z4726 u120 120),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1495 u95 95),Z5457,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u113 Z2528 113),Z7191,(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u63 Z3273 63)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3618,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z5038,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨(R (R Z1865 u104 104) u108 108),Z5766,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u113 Z2744 113),(R (R Z7521 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z189,Z3875,Z189,Z189⟩,⟨(R u92 Z1011 92),Z5176,(R u92 Z1011 92),(R u92 Z1011 92)⟩,⟨Z2084,(R (R Z6779 u24 24) u88 88),Z2084,Z2084⟩,⟨(R u90 Z3006 90),(R (R Z7844 u44 44) u108 108),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z4298 u86 86),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u92 (R u90 Z1326 90) 92),(R Z5320 u86 86),(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,⟨Z2348,(R (R Z6957 u24 24) u88 88),Z2348,Z2348⟩,Z3199⟩,⟨⟨(R u92 Z605 92),(R Z4786 u86 86),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u90 Z1527 90),Z5598,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2544 49),Z7251,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3703,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u79 Z789 79),Z5071,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u40 (R u38 Z1926 38) 40),(R Z5832 u120 120),(R u40 (R u38 Z1926 38) 40),(R u40 (R u38 Z1926 38) 40)⟩,⟨(R (R Z2804 u86 86) u102 102),(R (R (R (R Z7552 u24 24) u44 44) u88 88) u108 108),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z237 65),Z3971,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1082,(R Z5204 u86 86),Z1082,Z1082⟩,⟨Z2136,(R (R Z6805 u24 24) u88 88),Z2136,Z2136⟩,(R u127 Z3050 127)⟩,⟨⟨Z455,Z4450,Z455,Z455⟩,⟨(R u92 Z1371 92),(R Z5369 u86 86),(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨(R u38 Z2365 38),(R (R Z7039 u24 24) u88 88),(R u38 Z2365 38),(R u38 Z2365 38)⟩,Z3221⟩,⟨⟨(R u79 Z658 79),Z4864,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1656 u88 88) u95 95),Z5661,(R (R Z1656 u88 88) u95 95),(R (R Z1656 u88 88) u95 95)⟩,⟨(R u113 Z2576 113),Z7305,(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3763,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z876,Z5123,Z876,Z876⟩,⟨(R u38 Z1943 38),(R Z5861 u120 120),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u40 Z2876 40),Z7584,(R u40 Z2876 40),(R u40 Z2876 40)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4074,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1148,Z5258,Z1148,Z1148⟩,⟨Z2179,Z6861,Z2179,Z2179⟩,(R u92 Z3101 92)⟩,⟨⟨(R u90 Z497 90),(R Z4580 u120 120),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u92 (R u90 Z1434 90) 92),(R Z5399 u86 86),(R u92 (R u90 Z1434 90) 92),(R u92 (R u90 Z1434 90) 92)⟩,⟨Z2397,(R (R Z7093 u24 24) u88 88),Z2397,Z2397⟩,(R u127 Z3248 127)⟩,⟨⟨Z696,Z4910,Z696,Z696⟩,⟨(R Z1760 u102 102),Z5703,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2645,Z7395,Z2645,Z2645⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3579,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z727 15),Z5004,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1822,Z5739,Z1822,Z1822⟩,⟨(R Z2699 u120 120),(R (R Z7495 u24 24) u88 88),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨Z176,Z3848,Z176,Z176⟩,⟨Z967,(R Z5154 u120 120),Z967,Z967⟩,⟨(R u40 Z2040 40),(R (R Z6734 u24 24) u88 88),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R Z2989 u26 26),(R (R Z7762 u44 44) u108 108),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z353,Z4238,Z353,Z353⟩,⟨(R u90 Z1264 90),Z5297,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2301,(R (R Z6932 u24 24) u88 88),Z2301,Z2301⟩,(R u127 Z3165 127)⟩,⟨⟨(R u79 Z555 79),Z4747,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1500,Z5469,Z1500,Z1500⟩,⟨(R u113 Z2532 113),(R (R Z7204 u24 24) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,(R u127 Z3294 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3633,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u15 Z761 15),(R Z5044 u120 120),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5771 u120 120),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2757,(R (R Z7527 u24 24) u88 88),Z2757,Z2757⟩⟩,⟨⟨Z193,Z3880,Z193,Z193⟩,⟨Z1025,Z5183,Z1025,Z1025⟩,⟨Z2110,Z6789,Z2110,Z2110⟩,⟨(R u90 Z3011 90),(R (R Z7848 u44 44) u108 108),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4306 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u92 (R u90 Z1330 90) 92),(R (R Z5349 u86 86) u120 120),(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨(R u38 Z2353 38),Z6988,(R u38 Z2353 38),(R u38 Z2353 38)⟩,Z3203⟩,⟨⟨(R u15 Z620 15),(R Z4793 u86 86),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1536,(R Z5614 u120 120),Z1536,Z1536⟩,⟨(R u49 Z2548 49),Z7256,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3397⟩⟩,⟨⟨⟨Z87,Z3718,Z87,Z87⟩,⟨(R u79 Z793 79),(R Z5077 u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u38 Z1930 38),Z5839,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u63 Z2815 63),(R (R Z7556 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u38 Z256 38),(R Z3986 u86 86),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1086,Z5212,Z1086,Z1086⟩,⟨Z2144,Z6837,Z2144,Z2144⟩,(R u127 Z3061 127)⟩,⟨⟨Z472,Z4474,Z472,Z472⟩,⟨(R Z1393 u95 95),(R Z5374 u86 86),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2375,Z7049,Z2375,Z2375⟩,Z3225⟩,⟨⟨Z671,(R Z4880 u120 120),Z671,Z671⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5667,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2597 49),(R (R Z7312 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3463⟩⟩,⟨⟨⟨Z146,Z3771,Z146,Z146⟩,⟨(R Z889 u26 26),Z5130,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u40 Z1978 40),(R Z5870 u120 120),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u49 Z2927 49),(R (R Z7626 u44 44) u108 108),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4126 u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1154 u24 24) u31 31),Z5266,(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨(R Z2185 u108 108),(R (R Z6874 u44 44) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u92 Z3112 92)⟩,⟨⟨Z503,Z4649,Z503,Z503⟩,⟨(R u92 Z1445 92),(R (R Z5405 u86 86) u120 120),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨Z2454,Z7134,Z2454,Z2454⟩,(R u127 Z3254 127)⟩,⟨⟨Z705,Z4917,Z705,Z705⟩,⟨Z1765,Z5711,Z1765,Z1765⟩,⟨Z2664,(R (R Z7402 u24 24) u88 88),Z2664,Z2664⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3595,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u15 Z735 15),Z5013,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u40 Z1830 40),Z5749,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u49 Z2719 49),(R (R Z7499 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z180,Z3860,Z180,Z180⟩,⟨Z974,Z5167,Z974,Z974⟩,⟨(R u40 (R u38 Z2044 38) 40),Z6744,(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,⟨Z2994,(R (R Z7788 u44 44) u108 108),Z2994,Z2994⟩⟩,⟨⟨(R Z374 u24 24),(R Z4262 u86 86),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u90 Z1271 90),Z5303,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2327,Z6945,Z2327,Z2327⟩,Z3182⟩,⟨⟨Z565,Z4758,Z565,Z565⟩,⟨Z1508,Z5490,Z1508,Z1508⟩,⟨(R u113 Z2536 113),(R (R Z7209 u24 24) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,(R Z3316 u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3642,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u15 Z765 15),(R Z5057 u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u38 Z1879 38),Z5779,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2768,(R (R Z7533 u24 24) u88 88),Z2768,Z2768⟩⟩,⟨⟨(R u1 Z211 1),Z3885,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1048,Z5189,Z1048,Z1048⟩,⟨Z2116,(R (R Z6796 u24 24) u88 88),Z2116,Z2116⟩,(R u63 Z3023 63)⟩,⟨⟨(R u65 Z437 65),Z4354,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1355,(R Z5356 u86 86),Z1355,Z1355⟩,⟨(R u38 Z2357 38),Z6999,(R u38 Z2357 38),(R u38 Z2357 38)⟩,Z3212⟩,⟨⟨(R u15 Z632 15),Z4806,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u90 Z1545 90),(R Z5640 u120 120),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2568 113),(R (R Z7284 u44 44) u108 108),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3735,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5082 u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u40 (R u38 Z1935 38) 40),(R Z5847 u120 120),(R u40 (R u38 Z1935 38) 40),(R u40 (R u38 Z1935 38) 40)⟩,⟨(R u127 Z2846 127),(R (R (R (R Z7560 u24 24) u44 44) u88 88) u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z264,Z4018,Z264,Z264⟩,⟨Z1096,(R Z5244 u120 120),Z1096,Z1096⟩,⟨Z2154,(R (R Z6843 u44 44) u108 108),Z2154,Z2154⟩,Z3071⟩,⟨⟨(R Z484 u26 26),(R Z4502 u120 120),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u92 (R u90 Z1424 90) 92),(R Z5378 u86 86),(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨Z2381,Z7067,Z2381,Z2381⟩,Z3229⟩,⟨⟨Z688,Z4888,Z688,Z688⟩,⟨Z1712,Z5689,Z1712,Z1712⟩,⟨(R u113 Z2622 113),(R (R Z7319 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3489⟩⟩,⟨⟨⟨Z155,Z3794,Z155,Z155⟩,⟨Z917,Z5136,Z917,Z917⟩,⟨(R (R Z2025 u104 104) u111 111),Z6714,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u113 Z2946 113),(R (R Z7724 u44 44) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z318 15),Z4146,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1174,Z5273,Z1174,Z1174⟩,⟨Z2189,Z6879,Z2189,Z2189⟩,(R u63 Z3125 63)⟩,⟨⟨Z512,(R Z4662 u120 120),Z512,Z512⟩,⟨Z1464,(R Z5413 u86 86),Z1464,Z1464⟩,⟨(R (R Z2503 u108 108) u111 111),(R (R Z7165 u44 44) u108 108),(R (R Z2503 u108 108) u111 111),(R (R Z2503 u108 108) u111 111)⟩,(R u63 Z3265 63)⟩,⟨⟨Z711,Z4933,Z711,Z711⟩,⟨Z1797,Z5715,Z1797,Z1797⟩,⟨Z2670,(R (R Z7408 u24 24) u88 88),Z2670,Z2670⟩,Z3539⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3614,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u79 Z744 79),Z5032,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1847,Z5762,Z1847,Z1847⟩,⟨(R u113 Z2733 113),(R (R (R (R Z7517 u24 24) u44 44) u88 88) u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z185,Z3866,Z185,Z185⟩,⟨(R u92 Z998 92),Z5171,(R u92 Z998 92),(R u92 Z998 92)⟩,⟨(R u40 Z2048 40),(R (R Z6759 u44 44) u108 108),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨Z3002,(R (R Z7833 u44 44) u108 108),Z3002,Z3002⟩⟩,⟨⟨(R Z401 u104 104),(R Z4276 u86 86),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u92 (R u90 Z1317 90) 92),Z5308,(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨(R Z2343 u111 111),(R (R Z6951 u24 24) u88 88),(R Z2343 u111 111),(R Z2343 u111 111)⟩,Z3195⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4780,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨Z1515,(R Z5503 u120 120),Z1515,Z1515⟩,⟨(R u113 Z2540 113),(R (R Z7213 u24 24) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3651,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u79 Z785 79),Z5067,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1919 u102 102),(R Z5786 u120 120),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2800 u102 102) u120 120),(R (R (R (R Z7541 u24 24) u44 44) u88 88) u108 108),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R u65 Z226 65),Z3907,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1071 u86 86),(R Z5196 u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2131,(R (R (R (R Z6801 u24 24) u44 44) u88 88) u108 108),Z2131,Z2131⟩,(R u63 Z3035 63)⟩,⟨⟨(R u65 Z447 65),Z4426,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5362 u86 86),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2361,(R (R Z7028 u44 44) u108 108),Z2361,Z2361⟩,Z3217⟩,⟨⟨(R u79 Z647 79),Z4852,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u31 31),Z5655,(R (R (R Z1628 u24 24) u28 28) u31 31),(R (R (R Z1628 u24 24) u28 28) u31 31)⟩,⟨(R u113 Z2572 113),Z7291,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3758,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5087 u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u40 (R u38 Z1939 38) 40),(R Z5851 u120 120),(R u40 (R u38 Z1939 38) 40),(R u40 (R u38 Z1939 38) 40)⟩,⟨(R u127 Z2852 127),(R (R Z7564 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z294 u86 86),Z4050,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1129,Z5251,Z1129,Z1129⟩,⟨Z2168,Z6847,Z2168,Z2168⟩,(R (R Z3095 u28 28) u44 44)⟩,⟨⟨(R u90 Z491 90),Z4574,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u92 Z1430 92),(R Z5390 u86 86),(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨Z2390,(R (R Z7085 u24 24) u88 88),Z2390,Z2390⟩,(R u63 Z3237 63)⟩,⟨⟨Z692,(R Z4901 u120 120),Z692,Z692⟩,⟨Z1753,Z5694,Z1753,Z1753⟩,⟨(R u113 Z2633 113),Z7361,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3498⟩⟩,⟨⟨⟨Z161,Z3826,Z161,Z161⟩,⟨Z941,Z5141,Z941,Z941⟩,⟨(R u40 (R u38 Z2031 38) 40),Z6721,(R u40 (R u38 Z2031 38) 40),(R u40 (R u38 Z2031 38) 40)⟩,⟨(R u113 Z2955 113),(R (R Z7736 u44 44) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4190 u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R Z1180 u88 88) u95 95),Z5285,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2229,(R (R Z6887 u24 24) u88 88),Z2229,Z2229⟩,(R u63 Z3140 63)⟩,⟨⟨(R u15 Z519 15),Z4706,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1481,Z5433,Z1481,Z1481⟩,⟨(R u49 Z2524 49),(R (R Z7174 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u63 Z3269 63)⟩,⟨⟨Z717,(R Z4945 u86 86),Z717,Z717⟩,⟨Z1808,Z5728,Z1808,Z1808⟩,⟨Z2687,(R (R Z7448 u44 44) u108 108),Z2687,Z2687⟩,Z3557⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27387 ok27387)
