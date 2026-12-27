import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1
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
private def s28327 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136352529449080) (lf 57349) (lf 57349)) (node (lf 1237135) (lf 1008906383364194358) (lf 1237135) (lf 1237135)) (node (lf 1663117) (lf 127558314950704) (lf 1663117) (lf 1663117)) (node (lf 1153058410315186360) (lf 127550328864816) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10268778629) (lf 7084252365015470014480) (lf 10268778629) (lf 10268778629)) (node (lf 1044928033423917192) (lf 95665834033198) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 48934106587159) (lf 7674584199774221926408) (lf 48934106587159) (lf 48934106587159)) (node (lf 3318163) (lf 1098989367538155594) (lf 3318163) (lf 3318163))) (node (node (lf 82209907429036952849072140) (lf 1116971880747565072) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16577405111) (lf 1008923971792142422) (lf 16577405111) (lf 16577405111)) (node (lf 53332287299617) (lf 846758097833033748) (lf 53332287299617) (lf 53332287299617)) (lf 3547567)) (node (node (lf 101715631349909) (lf 1116976278525575192) (lf 101715631349909) (lf 101715631349909)) (node (lf 1581247) (lf 1004406080929234964) (lf 1581247) (lf 1581247)) (node (lf 13577380161132323209296) (lf 7748569349845961801764) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3408249))) (node (node (node (lf 1597579) (lf 107214866874426) (lf 1597579) (lf 1597579)) (node (lf 6510092321) (lf 105564391473216) (lf 6510092321) (lf 6510092321)) (node (lf 114912858267791) (lf 1004411581171810364) (lf 114912858267791) (lf 114912858267791)) (node (lf 14020088513050675216444) (lf 9002902921859335503928) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 13624270987) (lf 92368641327120) (lf 13624270987) (lf 13624270987)) (node (lf 1400973) (lf 7600923351756606799930) (lf 1400973) (lf 1400973)) (node (lf 66526963769369) (lf 990866690986770440) (lf 66526963769369) (lf 66526963769369)) (lf 3375385)) (node (node (lf 1220755) (lf 963862689435271192) (lf 1220755) (lf 1220755)) (node (lf 106115288719529) (lf 122606687084582) (lf 106115288719529) (lf 106115288719529)) (node (lf 876579) (lf 936830091722784788) (lf 876579) (lf 876579)) (lf 3359055)) (node (node (lf 12550643867) (lf 7084333436405832597532) (lf 12550643867) (lf 12550643867)) (node (lf 1153027620231151776) (lf 1004403882979688484) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 2056435) (lf 8560118003799113007142) (lf 2056435) (lf 2056435)) (lf 3441023))) (node (node (node (lf 11074084997) (lf 113262784905294) (lf 11074084997) (lf 11074084997)) (node (lf 1315106069256880132) (lf 123156577517664) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1712335) (lf 122610311200836) (lf 1712335) (lf 1712335)) (node (lf 2105535) (lf 7453376421863937851452) (lf 2105535) (lf 2105535))) (node (node (lf 9731940485) (lf 819734304535265296) (lf 9731940485) (lf 9731940485)) (node (lf 8781505959233624260750) (lf 1116994970223247418) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9224371956933029675210) (lf 936825693676109836) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3309861)) (node (node (lf 10537312389) (lf 8264961083723387158552) (lf 10537312389) (lf 10537312389)) (node (lf 1531963) (lf 1004423672310235144) (lf 1531963) (lf 1531963)) (node (lf 7449927719) (lf 828752495148138532) (lf 7449927719) (lf 7449927719)) (lf 3359067)) (node (node (lf 85837127663781805736280076) (lf 8043645193033766928412) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 47834057990151) (lf 1004403883113906214) (lf 47834057990151) (lf 47834057990151)) (node (lf 16712130775) (lf 936842186350690346) (lf 16712130775) (lf 16712130775)) (lf 1116999919636250640))) (node (node (node (lf 13355835527) (lf 5756068777307456864272) (lf 13355835527) (lf 13355835527)) (node (lf 1035927981531660455) (lf 7896071250339426730030) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 16309248211) (lf 1004423677276291154) (lf 16309248211) (lf 16309248211)) (node (lf 8658034801) (lf 936857579513495620) (lf 8658034801) (lf 8658034801))) (node (node (lf 11745239183) (lf 9150512881256066826256) (lf 11745239183) (lf 11745239183)) (node (lf 7852236857) (lf 1008911877969543232) (lf 7852236857) (lf 7852236857)) (node (lf 1843421) (lf 9002956940865608237068) (lf 1843421) (lf 1843421)) (lf 3359031)) (node (node (lf 1253401) (lf 7896134288639582126104) (lf 1253401) (lf 1253401)) (node (lf 4094124061) (lf 105012756250636) (lf 4094124061) (lf 4094124061)) (node (lf 16712016103) (lf 7305757420083579682852) (lf 16712016103) (lf 16712016103)) (lf 3342691)) (node (node (lf 270359) (lf 9150593952646429409308) (lf 270359) (lf 270359)) (node (lf 13960265864) (lf 1004406082405629994) (lf 13960265864) (lf 13960265864)) (node (lf 113643749955258445950943288) (lf 936852081955274800) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 107213659275292)))) (node (node (node (node (lf 90119) (lf 963877534318641198) (lf 90119) (lf 90119)) (node (lf 1826959) (lf 864793394311331898) (lf 1826959) (lf 1826959)) (node (lf 1810573) (lf 1004411580903374904) (lf 1810573) (lf 1810573)) (node (lf 8389615723) (lf 7674692312553558081592) (lf 8389615723) (lf 8389615723))) (node (node (lf 11342585993) (lf 8264843985735028801552) (lf 11342585993) (lf 11342585993)) (node (lf 32438747488267) (lf 7896071254737473241142) (lf 32438747488267) (lf 32438747488267)) (node (lf 47834326425623) (lf 846751500763267080) (lf 47834326425623) (lf 47834326425623)) (lf 3326217)) (node (node (lf 88520417976457) (lf 7084252369413516525592) (lf 88520417976457) (lf 88520417976457)) (node (lf 9076653869361651826838) (lf 117656066588758) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 106390194929471083827036192) (lf 1098959680723877908) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3260741)) (node (node (lf 828750302635278484) (lf 819747501627588636) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1581121) (lf 1004413777510744084) (lf 1581121) (lf 1581121)) (node (lf 13577380161131920359472) (lf 9002947946860493013028) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3539321))) (node (node (node (lf 872488965) (lf 107214866972730) (lf 872488965) (lf 872488965)) (node (lf 15100813469) (lf 1008919577503727694) (lf 15100813469) (lf 15100813469)) (node (lf 8781650092566125297862) (lf 122608163684412) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1056879) (lf 8117504242315940200504) (lf 1056879) (lf 1056879))) (node (node (lf 7453250302387237781643) (lf 6862972500923845558288) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1548429) (lf 864793391358541882) (lf 1548429) (lf 1548429)) (node (lf 1549304248956297240) (lf 7305577262904345001996) (lf 1549304248956297240) (lf 1549304248956297240)) (lf 3375389)) (node (node (lf 1269907) (lf 1116985076766146584) (lf 1269907) (lf 1269907)) (node (lf 136901614297257) (lf 1004384089891045384) (lf 136901614297257) (lf 136901614297257)) (node (lf 1990851) (lf 7748542319452104507412) (lf 1990851) (lf 1990851)) (lf 3211601)) (node (node (lf 12550627467) (lf 9150368772665060474908) (lf 12550627467) (lf 12550627467)) (node (lf 581699) (lf 122606552907812) (lf 581699) (lf 581699)) (node (lf 8389599349) (lf 936839987327434790) (lf 8389599349) (lf 8389599349)) (lf 123158389325859))) (node (node (node (lf 738671712145571973) (lf 1117010368419266646) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 10847144912193109418018) (lf 11275305072) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1712273) (lf 134155384815684) (lf 1712273) (lf 1712273)) (node (lf 2023663) (lf 9002902924058358759484) (lf 2023663) (lf 2023663))) (node (node (lf 10537246853) (lf 7896044212248988041232) (lf 10537246853) (lf 10537246853)) (node (lf 62126769446929) (lf 927847083871420480) (lf 62126769446929) (lf 62126769446929)) (node (lf 9224371956382669815962) (lf 7748461250260765179916) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3309863)) (node (node (lf 5838675991) (lf 7896044216647034552344) (lf 5838675991) (lf 5838675991)) (node (lf 94905178124558541550600218) (lf 1004384090159480844) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16577798375) (lf 936838887815643172) (lf 16577798375) (lf 16577798375)) (lf 3318163)) (node (node (lf 121506572230805) (lf 864776898684125212) (lf 121506572230805) (lf 121506572230805)) (node (lf 14430101703) (lf 1004411579695415334) (lf 14430101703) (lf 14430101703)) (node (lf 16577781975) (lf 9002956957358282653738) (lf 16577781975) (lf 16577781975)) (lf 878297595049787416))) (node (node (node (lf 7305658333200028598407) (lf 6862873421732043227152) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101716168335525) (lf 9150449847353957941294) (lf 101716168335525) (lf 101716168335525)) (node (lf 16443482323) (lf 127558314950744) (lf 16443482323) (lf 16443482323)) (node (lf 8657969217) (lf 114355115524164) (lf 8657969217) (lf 8657969217))) (node (node (lf 11745222791) (lf 963849492611383312) (lf 11745222791) (lf 11745222791)) (node (lf 4093943829) (lf 8265105228598277226574) (lf 4093943829) (lf 4093943829)) (node (lf 1826911) (lf 6789140490831622602772) (lf 1826911) (lf 1826911)) (lf 3522871)) (node (node (lf 48930482233353) (lf 927825094444171288) (lf 48930482233353) (lf 48930482233353)) (node (lf 8389140541) (lf 1004423672578670604) (lf 8389140541) (lf 8389140541)) (node (lf 7449960523) (lf 9002857874867945439268) (lf 7449960523) (lf 7449960523)) (lf 3342697)) (node (node (lf 188431) (lf 1116978477817331740) (lf 188431) (lf 188431)) (node (lf 1663051) (lf 1004418177033715754) (lf 1663051) (lf 1663051)) (node (lf 113643749955257345633878072) (lf 108856349327408) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 1008913529384468508)))) (node (node (node (node (lf 1106053) (lf 107214061666350) (lf 1106053) (lf 1106053)) (node (lf 2214830097) (lf 1008908582387449914) (lf 2214830097) (lf 2214830097)) (node (lf 61028331806795) (lf 101160975851576) (lf 61028331806795) (lf 61028331806795)) (node (lf 16846315739) (lf 891813885987291192) (lf 16846315739) (lf 16846315739))) (node (node (lf 2885787659) (lf 783718703803252752) (lf 2885787659) (lf 2885787659)) (node (lf 11745452171) (lf 963870383332311094) (lf 11745452171) (lf 11745452171)) (node (lf 1108007568553951430) (lf 7674674271766769500168) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3293453)) (node (node (lf 936836693155233932) (lf 702645112269930520) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 8120639543) (lf 1008926171620704346) (lf 8120639543) (lf 8120639543)) (node (lf 9445746397716005126304) (lf 7748461254658811691028) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3211591)) (node (node (lf 1269787) (lf 963862689703706652) (lf 1269787) (lf 1269787)) (node (lf 96718788228421268288176160) (lf 1004423673115541524) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 8255332435) (lf 1044925280483475492) (lf 8255332435) (lf 8255332435)) (lf 3391869))) (node (node (node (lf 1409392645) (lf 1008913531800387648) (lf 1409392645) (lf 1409392645)) (node (lf 12953329809) (lf 1008923975550238806) (lf 12953329809) (lf 12953329809)) (node (lf 8781650092016033906830) (lf 1099000917242314812) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1007679) (lf 1098979471933505592) (lf 1007679) (lf 1007679))) (node (node (lf 1206973497100812292) (lf 8264925050528321617936) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 91277957943850287122169870) (lf 8265105217603160948794) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 67626072694859) (lf 7305649320498383061004) (lf 67626072694859) (lf 67626072694859)) (lf 3522845)) (node (node (lf 1946361877) (lf 7084333434206809341976) (lf 1946361877) (lf 1946361877)) (node (lf 136902151184537) (lf 1004403881100640264) (lf 136902151184537) (lf 136902151184537)) (node (lf 7047258149) (lf 7674593222366639472676) (lf 7047258149) (lf 7047258149)) (lf 3277139)) (node (node (lf 1286173) (lf 819740901605031964) (lf 1286173) (lf 1286173)) (node (lf 1663171) (lf 1004418176631062564) (lf 1663171) (lf 1663171)) (node (lf 16645005554) (lf 828755793683021866) (lf 16645005554) (lf 16645005554)) (lf 878297594512916496))) (node (node (node (lf 2617368583) (lf 1117012567442522202) (lf 2617368583) (lf 2617368583)) (node (lf 96218610196615) (lf 8264961095818015064110) (lf 96218610196615) (lf 96218610196615)) (node (lf 50033618214931) (lf 1044957722384859206) (lf 50033618214931) (lf 50033618214931)) (node (lf 1958079) (lf 7748569363040101335100) (lf 1958079) (lf 1958079))) (node (node (lf 3154255887) (lf 7600923328666862616592) (lf 3154255887) (lf 3154255887)) (node (lf 16308986003) (lf 8265105220901695832128) (lf 16308986003) (lf 16308986003)) (node (lf 68725718605853) (lf 7305757406889440149516) (lf 68725718605853) (lf 68725718605853)) (lf 3309867)) (node (node (lf 12282175639) (lf 9150422813661565763608) (lf 12282175639) (lf 12282175639)) (node (lf 16845873339) (lf 860280996711710732) (lf 16845873339) (lf 16845873339)) (node (lf 16040911015) (lf 1098968476816900132) (lf 16040911015) (lf 16040911015)) (lf 3473761)) (node (node (lf 121506572181645) (lf 9150512887853136592924) (lf 121506572181645) (lf 121506572181645)) (node (lf 14430036103) (lf 122606687289382) (lf 14430036103) (lf 14430036103)) (node (lf 2039929) (lf 891813885987192880) (lf 2039929) (lf 2039929)) (lf 963877532842246168))) (node (node (node (lf 1188963496369373188) (lf 8264825971336519286800) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 128105521160359) (lf 963865985285799982) (lf 128105521160359) (lf 128105521160359)) (node (lf 16376365266) (lf 1099005867393450088) (lf 16376365266) (lf 16376365266)) (node (lf 17248821441) (lf 115454627168324) (lf 17248821441) (lf 17248821441))) (node (node (lf 1187857) (lf 981863891120898064) (lf 1187857) (lf 1187857)) (node (lf 1387172460931514388) (lf 9150593980134220103758) (lf 1387172460931514388) (lf 1387172460931514388)) (node (lf 778319) (lf 7748371182666264117268) (lf 778319) (lf 778319)) (lf 3506491)) (node (node (lf 84628054252200188107210772) (lf 9150548914451132366872) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 106115557187741) (lf 1099000914021089292) (lf 106115557187741) (lf 106115557187741)) (node (lf 7584211023) (lf 90165859614756) (lf 7584211023) (lf 7584211023)) (lf 3457393)) (node (node (lf 1319063) (lf 927837192024866862) (lf 1319063) (lf 1319063)) (node (lf 14698537163) (lf 122607894986800) (lf 14698537163) (lf 14698537163)) (node (lf 141303956283625) (lf 120952453627952) (lf 141303956283625) (lf 141303956283625)) (lf 1116999920441557020)))) (node (node (node (node (lf 1138823) (lf 107214598438966) (lf 1138823) (lf 1138823)) (node (lf 4362346521) (lf 927847087629516864) (lf 4362346521) (lf 4362346521)) (node (lf 61028197556239) (lf 1099000916973879352) (lf 61028197556239) (lf 61028197556239)) (node (lf 14020102025499227619420) (lf 1044936275599589432) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10403029131) (lf 927833891879370768) (lf 10403029131) (lf 10403029131)) (node (lf 12684976293) (lf 9150593966940080570422) (lf 12684976293) (lf 12684976293)) (node (lf 9076798001593970114710) (lf 7674692286165279014920) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3391763)) (node (node (lf 5570256915) (lf 819747501359153176) (lf 5570256915) (lf 5570256915)) (node (lf 4362543129) (lf 123153624727648) (lf 4362543129) (lf 4362543129)) (node (lf 827459) (lf 7748479269057321205780) (lf 827459) (lf 827459)) (lf 3162443)) (node (node (lf 3959644171) (lf 1116985077034582044) (lf 3959644171) (lf 3959644171)) (node (lf 141300197695649) (lf 1004393987374891044) (lf 141300197695649) (lf 141300197695649)) (node (lf 2007283) (lf 91264028901414) (lf 2007283) (lf 2007283)) (lf 3539325))) (node (node (node (lf 4630683653) (lf 963883583041880142) (lf 4630683653) (lf 4630683653)) (node (lf 303139) (lf 1008926174573494362) (lf 303139) (lf 303139)) (node (lf 62127843434513) (lf 122609103093828) (lf 62127843434513) (lf 62127843434513)) (node (lf 2105595) (lf 103359999148092) (lf 2105595) (lf 2105595))) (node (node (lf 86321394720907) (lf 7084369458605781860368) (lf 86321394720907) (lf 86321394720907)) (node (lf 855780147877691534) (lf 9150566947541339553850) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 121510733439131) (lf 8117306059743079727116) (lf 121510733439131) (lf 121510733439131)) (lf 3490079)) (node (node (lf 10537312403) (lf 783709905562746904) (lf 10537312403) (lf 10537312403)) (node (lf 1116998273120780440) (lf 122604673859592) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1892455) (lf 7305676355290286866468) (lf 1892455) (lf 1892455)) (lf 3539287)) (node (node (lf 51129237020685) (lf 837755300114546716) (lf 51129237020685) (lf 51129237020685)) (node (lf 1459221259480481796) (lf 1098983323445657636) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7986667575) (lf 7305739408983605051434) (lf 7986667575) (lf 7986667575)) (lf 963877532305375248))) (node (node (node (lf 10134560903) (lf 123158389555296) (lf 10134560903) (lf 10134560903)) (node (lf 100617059360903) (lf 7084387489496965791790) (lf 100617059360903) (lf 100617059360903)) (node (lf 12470512453668770955282) (lf 1099000918181838922) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8658067577) (lf 990895278289256508) (lf 8658067577) (lf 8658067577))) (node (node (lf 5301723143) (lf 864770300809052176) (lf 5301723143) (lf 5301723143)) (node (lf 16241868946) (lf 981890279399964736) (lf 16241868946) (lf 16241868946)) (node (lf 15101305051) (lf 76971720081420) (lf 15101305051) (lf 15101305051)) (lf 3375413)) (node (node (lf 12282159239) (lf 8265006119719660945432) (lf 12282159239) (lf 12282159239)) (node (lf 1548349) (lf 860288693293219852) (lf 1548349) (lf 1548349)) (node (lf 9076870068535266164902) (lf 828752497295687716) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162467)) (node (node (lf 8117414157133615939732) (lf 981870488190664732) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14027382921) (lf 1099000915765919782) (lf 14027382921) (lf 14027382921)) (node (lf 66528306077753) (lf 990893079265738800) (lf 66528306077753) (lf 66528306077753)) (lf 1116999920173121560))) (node (node (node (lf 10268778631) (lf 756690508969115664) (lf 10268778631) (lf 10268778631)) (node (lf 128104447385737) (lf 1008901981559586862) (lf 128104447385737) (lf 128104447385737)) (node (lf 16376365204) (lf 630578719186059272) (lf 16376365204) (lf 16376365204)) (node (lf 3219847) (lf 9002920943954426413126) (lf 3219847) (lf 3219847))) (node (node (lf 44531361882121) (lf 9150593946049359642640) (lf 44531361882121) (lf 44531361882121)) (node (lf 11437512784544570728470) (lf 1117005965608026190) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 1827023) (lf 7305676346494193844244) (lf 1827023) (lf 1827023)) (lf 3440961)) (node (node (lf 84122774184073) (lf 981868289972715544) (lf 84122774184073) (lf 84122774184073)) (node (lf 532543) (lf 1004393986301149204) (lf 532543) (lf 532543)) (node (lf 16040911023) (lf 891802892078989348) (lf 16040911023) (lf 16040911023)) (lf 3277173)) (node (node (lf 1269911) (lf 1116988376374771758) (lf 1269911) (lf 1269911)) (node (lf 14832771275) (lf 14965833776) (lf 14832771275) (lf 14832771275)) (node (lf 1153058410315284712) (lf 936859778536783920) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 113262785265742))))) (node (node (node (node (node (lf 90117) (lf 13087604860) (lf 90117) (lf 90117)) (node (lf 1564823) (lf 100066833334326) (lf 1564823) (lf 1564823)) (node (lf 1810641) (lf 134155384815664) (lf 1810641) (lf 1810641)) (node (lf 1153058410180968632) (lf 134148203937840) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 11342520453) (lf 7600761199080276983824) (lf 11342520453) (lf 11342520453)) (node (lf 1044936279962468488) (lf 1116988373421981742) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 48934106488855) (lf 738665111585325064) (lf 48934106488855) (lf 48934106488855)) (node (lf 3178761) (lf 1044949469739286608) (lf 3178761) (lf 3178761))) (node (node (lf 82209907429036952849072136) (lf 756690509505986584) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 101717107859607) (lf 9150593984532266614870) (lf 101717107859607) (lf 101717107859607)) (node (lf 106390194929471084095537232) (lf 81368424251412) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3178821)) (node (node (lf 101715094446217) (lf 83571206127640) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564859) (lf 105013293121556) (lf 1564859) (lf 1564859)) (node (lf 13577312605488242360368) (lf 936838888352776228) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 3424633))) (node (node (node (lf 1597587) (lf 1116994970222805027) (lf 1597587) (lf 1597587)) (node (lf 10805813401) (lf 1116998271979421760) (lf 10805813401) (lf 10805813401)) (node (lf 131405532717255) (lf 1004413780195098684) (lf 131405532717255) (lf 131405532717255)) (node (lf 14020102025498824769596) (lf 7748542339243313807416) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 11476885643) (lf 1116985076229275664) (lf 11476885643) (lf 11476885643)) (node (lf 12684927117) (lf 7896071256936496496698) (lf 12684927117) (lf 12684927117)) (node (lf 1549304248956297302) (lf 936823495189987336) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 3408153)) (node (node (lf 14161191059) (lf 981877087944785944) (lf 14161191059) (lf 14161191059)) (node (lf 106115288719513) (lf 127558314950719) (lf 106115288719513) (lf 106115288719513)) (node (lf 106994141370981130044981282) (lf 945837291111743508) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3457359)) (node (node (lf 14698127515) (lf 8043564128240474112028) (lf 14698127515) (lf 14698127515)) (node (lf 1153027620231119008) (lf 860290893927120932) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1990867) (lf 846767993974652966) (lf 1990867) (lf 1990867)) (lf 3473791))) (node (node (node (lf 10000375941) (lf 981902379597906006) (lf 10000375941) (lf 10000375941)) (node (lf 11342749829) (lf 1117015864165466208) (lf 11342749829) (lf 11342749829)) (node (lf 15101206735) (lf 127556167467076) (lf 15101206735) (lf 15101206735)) (node (lf 2056439) (lf 7748524327043827548220) (lf 2056439) (lf 2056439))) (node (node (lf 10537279629) (lf 9150404794865009737744) (lf 10537279629) (lf 10537279629)) (node (lf 35737416622097) (lf 102262903799866) (lf 35737416622097) (lf 35737416622097)) (node (lf 8191345281055680184474) (lf 76971719917580) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3326245)) (node (node (lf 702645114753925252) (lf 819738702581776408) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 11584834534455803985946) (lf 1044957718224109576) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 7986798663) (lf 846766893926055972) (lf 7986798663) (lf 7986798663)) (lf 3391835)) (node (node (lf 85837127663781805736230924) (lf 8265006121918684200988) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12027664488512300269574) (lf 860290894061338662) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16712130743) (lf 93464394498090) (lf 16712130743) (lf 16712130743)) (lf 107212048400400))) (node (node (node (lf 11208417415) (lf 756688309945827344) (lf 11208417415) (lf 11208417415)) (node (lf 1035923583082487942) (lf 8043645202929371578414) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14698569875) (lf 1044957723190165586) (lf 14698569875) (lf 14698569875)) (node (lf 8658034785) (lf 108857557303364) (lf 8658034785) (lf 8658034785))) (node (node (lf 13892722831) (lf 927820696397660176) (lf 13892722831) (lf 13892722831)) (node (lf 3825508373) (lf 1116998268758130752) (lf 3825508373) (lf 3825508373)) (node (lf 15101304989) (lf 1044912086343942156) (lf 15101304989) (lf 15101304989)) (lf 3408183)) (node (node (lf 31337759285257) (lf 8265069170114444247064) (lf 31337759285257) (lf 31337759285257)) (node (lf 8389107771) (lf 122604942295052) (lf 8389107771) (lf 8389107771)) (node (lf 15638257833) (lf 7674692301558441803812) (lf 15638257833) (lf 15638257833)) (lf 3211625)) (node (node (lf 221207) (lf 1008892086760243228) (lf 221207) (lf 221207)) (node (lf 127557309087880) (lf 105014769516586) (lf 127557309087880) (lf 127557309087880)) (node (lf 113643749955258445950812216) (lf 990895278289027120) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 878307490923020316)))) (node (node (node (node (lf 155655) (lf 1008913530592428078) (lf 155655) (lf 155655)) (node (lf 8191210140627507527822) (lf 927843789094633530) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 120960239353996) (lf 1004413779926663224) (lf 120960239353996) (lf 120960239353996)) (node (lf 8389615707) (lf 846777890921480248) (lf 8389615707) (lf 8389615707))) (node (node (lf 11342651529) (lf 702640714223419408) (lf 11342651529) (lf 11342651529)) (node (lf 10994736874783047434250) (lf 864791191529979958) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 65426781003799) (lf 74771354484744) (lf 65426781003799) (lf 65426781003799)) (lf 3178765)) (node (node (lf 720655664502898824) (lf 7895909108658213191704) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1515577) (lf 1117010363654537302) (lf 1515577) (lf 1515577)) (node (lf 1153045214564942032) (lf 6936804515414115024916) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3293509)) (node (node (lf 828746454143238280) (lf 837761900137103388) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 35738222010417) (lf 1004417076045676564) (lf 35738222010417) (lf 35738222010417)) (node (lf 1990771) (lf 945846087607533604) (lf 1990771) (lf 1990771)) (lf 3187075))) (node (node (node (lf 1409359877) (lf 927848738507571264) (lf 1409359877) (lf 1409359877)) (node (lf 10805780625) (lf 113260972867662) (lf 10805780625) (lf 10805780625)) (node (lf 8191291231262545068174) (lf 1004423675799896124) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1007735) (lf 8560226100085774745656) (lf 1007735) (lf 1007735))) (node (node (lf 1155085) (lf 7084333429808762830864) (lf 1155085) (lf 1155085)) (node (lf 103365502861452) (lf 8265069188806141919290) (lf 103365502861452) (lf 103365502861452)) (node (lf 1794139) (lf 7748299120674179547148) (lf 1794139) (lf 1794139)) (lf 3391773)) (node (node (lf 14161240211) (lf 92369178296344) (lf 14161240211) (lf 14161240211)) (node (lf 136901614297241) (lf 1004392885984198664) (lf 136901614297241) (lf 136901614297241)) (node (lf 16242229442) (lf 909808494495481876) (lf 16242229442) (lf 16242229442)) (lf 3244369)) (node (node (lf 14698111115) (lf 783712105391308828) (lf 14698111115) (lf 14698111115)) (node (lf 614467) (lf 1004411579561197604) (lf 614467) (lf 614467)) (node (lf 8389566565) (lf 91265371242534) (lf 8389566565) (lf 8389566565)) (lf 878285499884830736))) (node (node (node (lf 1105927) (lf 117660831416406) (lf 1105927) (lf 1105927)) (node (lf 10847144907794593103878) (lf 136350717149304) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15101206673) (lf 1004418178912763974) (lf 15101206673) (lf 15101206673)) (node (lf 2023647) (lf 7748542341442337062972) (lf 2023647) (lf 2023647))) (node (node (lf 1155205) (lf 8264979093723850162192) (lf 1155205) (lf 1155205)) (node (lf 12550856851) (lf 9150512907644345892928) (lf 12550856851) (lf 12550856851)) (node (lf 1810525) (lf 828739303156154380) (lf 1810525) (lf 1810525)) (lf 3162411)) (node (node (lf 5838921751) (lf 8043618169236979400728) (lf 5838921751) (lf 5838921751)) (node (lf 11585104751532957843482) (lf 860277698176778252) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15638257863) (lf 90165859450916) (lf 15638257863) (lf 15638257863)) (lf 3375457)) (node (node (lf 88521223348365) (lf 7896134290838605381660) (lf 88521223348365) (lf 88521223348365)) (node (lf 15503843527) (lf 1004413778718703654) (lf 15503843527) (lf 15503843527)) (node (lf 16577781943) (lf 1098971775352111146) (lf 16577781943) (lf 16577781943)) (lf 878301993096364056))) (node (node (node (lf 1122313) (lf 7084234350616960499728) (lf 1122313) (lf 1122313)) (node (lf 92919941079177) (lf 864786794288775214) (lf 92919941079177) (lf 92919941079177)) (node (lf 14832787605) (lf 134155384815704) (lf 14832787605) (lf 14832787605)) (node (lf 8657838145) (lf 990906273405468740) (lf 8657838145) (lf 8657838145))) (node (node (lf 13892706439) (lf 9150548910053085855760) (lf 13892706439) (lf 13892706439)) (node (lf 7852236837) (lf 963883577471844430) (lf 7852236837) (lf 7852236837)) (node (lf 794719) (lf 6936714443421567451156) (lf 794719) (lf 794719)) (lf 3359035)) (node (node (lf 48932092846089) (lf 8043744270026546003992) (lf 48932092846089) (lf 48932092846089)) (node (lf 68723839311901) (lf 1044940126306500620) (lf 68723839311901) (lf 68723839311901)) (node (lf 8255266891) (lf 891802890871013412) (lf 8255266891) (lf 8255266891)) (lf 3285391)) (node (node (lf 778263) (lf 819750800967778350) (lf 778263) (lf 778263)) (node (lf 12175256455500754599946) (lf 1004423674591936554) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 136905775554793) (lf 114354578554928) (lf 136905775554793) (lf 136905775554793)) (lf 107212853608476)))) (node (node (node (node (lf 1138821) (lf 878307492667850806) (lf 1138821) (lf 1138821)) (node (lf 4362346525) (lf 102265856589882) (lf 4362346525) (lf 4362346525)) (node (lf 44535523139599) (lf 105015709204536) (lf 44535523139599) (lf 44535523139599)) (node (lf 16846315707) (lf 936849882932084792) (lf 16846315707) (lf 16846315707))) (node (node (lf 5033271307) (lf 819747500822282256) (lf 5033271307) (lf 5033271307)) (node (lf 12550758539) (lf 8265123229802647207990) (lf 12550758539) (lf 12550758539)) (node (lf 999917328870719638) (lf 828737104132898824) (lf 999917328870719638) (lf 999917328870719638)) (lf 3326221)) (node (node (lf 936836693155217544) (lf 9150287705672744402968) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 35737953558553) (lf 1117012562409291866) (lf 35737953558553) (lf 35737953558553)) (node (lf 1153045214564843680) (lf 9002839851673342902292) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3260743)) (node (node (lf 3959660571) (lf 981877088213221404) (lf 3959660571) (lf 3959660571)) (node (lf 96718788228421268019740704) (lf 1044957719029415956) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16577896691) (lf 1098968476817227812) (lf 16577896691) (lf 16577896691)) (lf 3416479))) (node (node (node (lf 2483134469) (lf 107215269527616) (lf 2483134469) (lf 2483134469)) (node (lf 15100813457) (lf 117659019378774) (lf 15100813457) (lf 15100813457)) (node (lf 1712209) (lf 108864469516356) (lf 1712209) (lf 1712209)) (node (lf 974959) (lf 891816085010546748) (lf 974959) (lf 974959))) (node (node (lf 1206980094371930122) (lf 783705507516235792) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 91277957943850287122137102) (lf 963872582355566650) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 104576584825608357357961242) (lf 7674584201973245181964) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3359007)) (node (node (lf 10182728842672787832836) (lf 7895990173451506008088) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 136901614182553) (lf 860290892048072712) (lf 136901614182553) (lf 136901614182553)) (node (lf 7852564549) (lf 747687704002871332) (lf 7852564549) (lf 7852564549)) (lf 3359063)) (node (node (lf 15944730714125) (lf 9150404801462079504412) (lf 15944730714125) (lf 15944730714125)) (node (lf 1728707) (lf 122606553071652) (lf 1728707) (lf 1728707)) (node (lf 2023543) (lf 93463052156970) (lf 2023543) (lf 2023543)) (lf 878301992559493136))) (node (node (node (lf 4764917767) (lf 119859854671962) (lf 4764917767) (lf 4764917767)) (node (lf 127005338443943) (lf 819750797209681966) (lf 127005338443943) (lf 127005338443943)) (node (lf 12470512453668972421186) (lf 1099000917913403462) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 1827007) (lf 9002947960054632546364) (lf 1827007) (lf 1827007))) (node (node (lf 5301739535) (lf 7896071233846752313360) (lf 5301739535) (lf 5301739535)) (node (lf 12483739794) (lf 963875880890449984) (lf 12483739794) (lf 12483739794)) (node (lf 68725987057693) (lf 7748479264659274694668) (lf 68725987057693) (lf 68725987057693)) (lf 3326251)) (node (node (lf 14429659287) (lf 837753101896597528) (lf 14429659287) (lf 14429659287)) (node (lf 12550758555) (lf 1004396184787566604) (lf 12550758555) (lf 12550758555)) (node (lf 16577781959) (lf 6936804524210208047140) (lf 16577781959) (lf 16577781959)) (lf 3490145)) (node (node (lf 121508719730837) (lf 963856089681149980) (lf 121508719730837) (lf 121508719730837)) (node (lf 15503777927) (lf 1004423674323501094) (lf 15503777927) (lf 15503777927)) (node (lf 66528440164409) (lf 909828284765110320) (lf 66528440164409) (lf 66528440164409)) (lf 981891931351760920))) (node (node (node (lf 1188963496839159812) (lf 684626315713904656) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 128104447402121) (lf 9150548926545760272430) (lf 128104447402121) (lf 128104447402121)) (node (lf 14765670548) (lf 6051162634893771505672) (lf 14765670548) (lf 14765670548)) (node (lf 141303889002688) (lf 1098993765584617540) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 26939175854093) (lf 9150566924451595370512) (lf 26939175854093) (lf 26939175854093)) (node (lf 1499191) (lf 1008919574550937678) (lf 1499191) (lf 1499191)) (node (lf 1843423) (lf 738671708655091732) (lf 1843423) (lf 1843423)) (lf 3350935)) (node (node (lf 84628054252196339615170568) (lf 963853891463200792) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12685107357) (lf 860277698713649172) (lf 12685107357) (lf 12685107357)) (node (lf 7584210991) (lf 7453376408669798318116) (lf 7584210991) (lf 7584210991)) (lf 3482023)) (node (node (lf 1319055) (lf 963865989043896366) (lf 1319055) (lf 1319055)) (node (lf 13893197963) (lf 105015977410608) (lf 13893197963) (lf 13893197963)) (node (lf 141303956283577) (lf 127550328700976) (lf 141303956283577) (lf 141303956283577)) (lf 107212853706780)))) (node (node (node (node (lf 1204359) (lf 1116999922186387510) (lf 1204359) (lf 1204359)) (node (lf 6509830169) (lf 963875884648546368) (lf 6509830169) (lf 6509830169)) (node (lf 100949364644900102929465358) (lf 105015977476156) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 14020102025499227619388) (lf 1098979471933341752) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 11476770955) (lf 963862688898400272) (lf 11476770955) (lf 11476770955)) (node (lf 11476967565) (lf 1116992771199991862) (lf 11476967565) (lf 11476967565)) (node (lf 66526963769431) (lf 846751502642413576) (lf 66526963769431) (lf 66526963769431)) (lf 3195157)) (node (node (lf 10109185061857406386195) (lf 837761899868667928) (lf 10109185061857406386195) (lf 10109185061857406386195)) (node (lf 8120705081) (lf 1117015861212676192) (lf 8120705081) (lf 8120705081)) (node (lf 876647) (lf 846758099712180244) (lf 876647) (lf 876647)) (lf 3195211)) (node (node (lf 6107389979) (lf 92369446731804) (lf 6107389979) (lf 6107389979)) (node (lf 869299194305118368) (lf 1004396186398179364) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16577880275) (lf 91265371078694) (lf 16577880275) (lf 16577880275)) (lf 3359103))) (node (node (node (lf 4630814725) (lf 1008919579315667022) (lf 4630814725) (lf 4630814725)) (node (lf 319523) (lf 119858042634330) (lf 319523) (lf 319523)) (node (lf 62128917192721) (lf 122609505796164) (lf 62128917192721) (lf 62128917192721)) (node (lf 2105591) (lf 990895278289092668) (lf 2105591) (lf 2105591))) (node (node (lf 9731940491) (lf 7896026197850478526480) (lf 9731940491) (lf 9731940491)) (node (lf 1071961176664260774) (lf 1008908578629353530) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 138003542139035) (lf 747674509863337996) (lf 138003542139035) (lf 138003542139035)) (lf 3522847)) (node (node (lf 86321931657349) (lf 9150368770466037219352) (lf 86321931657349) (lf 86321931657349)) (node (lf 1116994424628641944) (lf 1004411577682149384) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 7047274567) (lf 7674611236765148987428) (lf 7047274567) (lf 7047274567)) (lf 3211609)) (node (node (lf 51131384569869) (lf 9150422815860589019164) (lf 51131384569869) (lf 51131384569869)) (node (lf 1459221259480481796) (lf 1099000915631702052) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 113038991888536552793096246) (lf 7748461266753439596586) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (lf 981891930814890000))) (node (node (node (lf 11208302727) (lf 136352529055856) (lf 11208302727) (lf 11208302727)) (node (lf 127005875364007) (lf 8264979110216524578862) (lf 127005875364007) (lf 127005875364007)) (node (lf 14698602707) (lf 1004423677142073424) (lf 14698602707) (lf 14698602707)) (node (lf 8658067569) (lf 1044938474623008828) (lf 8658067569) (lf 8658067569))) (node (node (lf 5301985295) (lf 9150449830861283524624) (lf 5301985295) (lf 5301985295)) (node (lf 133053390700690) (lf 9150566950839874437184) (lf 133053390700690) (lf 133053390700690)) (node (lf 1810651) (lf 990868890010025996) (lf 1810651) (lf 1810651)) (lf 3391797)) (node (node (lf 14429642887) (lf 864774698855563288) (lf 14429642887) (lf 14429642887)) (node (lf 4362575931) (lf 1004403881369075724) (lf 4362575931) (lf 4362575931)) (node (lf 1908841) (lf 8560118002699601379364) (lf 1908841) (lf 1908841)) (lf 3228003)) (node (node (lf 8117414157133615939724) (lf 9150566931048665137180) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15637995657) (lf 122606955397162) (lf 15637995657) (lf 15637995657)) (node (lf 66528305946681) (lf 1044936275599491120) (lf 66528305946681) (lf 66528305946681)) (lf 83571205496856))) (node (node (node (lf 11342520455) (lf 6420169578360718196752) (lf 11342520455) (lf 11342520455)) (node (lf 128105521160329) (lf 9150593962542034059310) (lf 128105521160329) (lf 128105521160329)) (node (lf 1761367) (lf 630578720528236552) (lf 1761367) (lf 1761367)) (node (lf 3227907) (lf 9002956972751445442630) (lf 3227907) (lf 3227907))) (node (node (lf 44533509398541) (lf 1008885489690476560) (lf 44533509398541) (lf 44533509398541)) (node (lf 93696104730989123407757334) (lf 8265123247394833252438) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1843297) (lf 7748398204264028389396) (lf 1843297) (lf 1843297)) (lf 3473729)) (node (node (lf 101715094462613) (lf 1008889886931681304) (lf 101715094462613) (lf 101715094462613)) (node (lf 516155) (lf 1004396185324437524) (lf 516155) (lf 516155)) (node (lf 16040714415) (lf 9002902910864219226148) (lf 16040714415) (lf 16040714415)) (lf 3252619)) (node (node (lf 1269903) (lf 95668786921518) (lf 1269903) (lf 1269903)) (node (lf 1712331) (lf 122609103093808) (lf 1712331) (lf 1712331)) (node (lf 9445854497302812360888) (lf 111056580591664) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 117660831776854))))) (node (node (node (node (node (lf 286725) (lf 878307492130979886) (lf 286725) (lf 286725)) (node (lf 1826967) (lf 1116992774421282870) (lf 1826967) (lf 1826967)) (node (lf 14832771213) (lf 1004406083345154104) (lf 14832771213) (lf 14832771213)) (node (lf 2056315) (lf 1099005860212703280) (lf 2056315) (lf 2056315))) (node (node (lf 92919001391241) (lf 7895909104260166680592) (lf 92919001391241) (lf 92919001391241)) (node (lf 1044936279962452104) (lf 837769593765707830) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 65426915254295) (lf 8117306057544056471560) (lf 65426915254295) (lf 65426915254295)) (node (lf 3211529) (lf 990907372917162066) (lf 3211529) (lf 3211529))) (node (node (lf 82209907429036952849055752) (lf 6420169582758764707864) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 135802102669479) (lf 1008923972597448790) (lf 135802102669479) (lf 135802102669479)) (node (lf 106390194929471084095537184) (lf 936830091722620948) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3195205)) (node (node (lf 6789122479188201341064) (lf 1116976278794076184) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1564855) (lf 122605479165972) (lf 1564855) (lf 1564855)) (node (lf 13577380161132323012656) (lf 8117504231320823922724) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3449251))) (node (node (node (lf 873778601320824964) (lf 1116994970222878778) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 10805813393) (lf 105564391571520) (lf 10805813393) (lf 10805813393)) (node (lf 113813078204559) (lf 1004417078730031164) (lf 113813078204559) (lf 113813078204559)) (node (lf 1056891) (lf 909828285704781880) (lf 1056891) (lf 1056891))) (node (node (lf 13624369291) (lf 92368641425424) (lf 13624369291) (lf 13624369291)) (node (lf 1548453) (lf 864793390553235514) (lf 1548453) (lf 1548453)) (node (lf 1549291054346977304) (lf 9002947931467330224136) (lf 1549291054346977304) (lf 1549291054346977304)) (lf 3424537)) (node (node (lf 1237139) (lf 1008898685709058072) (lf 1237139) (lf 1237139)) (node (lf 136902151184567) (lf 860264503768612872) (lf 136902151184567) (lf 136902151184567)) (node (lf 1990887) (lf 81369766592532) (lf 1990887) (lf 1990887)) (lf 3490127)) (node (node (lf 12550627475) (lf 8264925057125391384604) (lf 12550627475) (lf 12550627475)) (node (lf 1597507) (lf 1004406082002976804) (lf 1597507) (lf 1597507)) (node (lf 2007157) (lf 846767995316830246) (lf 2007157) (lf 2007157)) (lf 3506559))) (node (node (node (lf 11074117765) (lf 1008923977362178134) (lf 11074117765) (lf 11074117765)) (node (lf 11275640964) (lf 123156577615968) (lf 11275640964) (lf 11275640964)) (node (lf 14027448465) (lf 127558314950724) (lf 14027448465) (lf 14027448465)) (node (lf 2056431) (lf 891816086218522684) (lf 2056431) (lf 2056431))) (node (node (lf 10537279629) (lf 819734305340571664) (lf 10537279629) (lf 10537279629)) (node (lf 62126769446959) (lf 1116994970491748410) (lf 62126769446959) (lf 62126769446959)) (node (lf 9224371956933029675162) (lf 7305739392490930634764) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3162407)) (node (node (lf 1237015) (lf 9150404799263056248856) (lf 1237015) (lf 1237015)) (node (lf 11585104751533025091626) (lf 1099000913752653832) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 6912794663) (lf 90164517273636) (lf 6912794663) (lf 6912794663)) (lf 3490139)) (node (node (lf 86322065875085) (lf 864776897878818844) (lf 86322065875085) (lf 86322065875085)) (node (lf 12027736546106338197510) (lf 1004406082137194534) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16577880279) (lf 9002902914162754109482) (lf 16577880279) (lf 16577880279)) (lf 878287699444989976))) (node (node (node (lf 13355901063) (lf 6420151563962208682000) (lf 13355901063) (lf 13355901063)) (node (lf 1035927981128999046) (lf 8265006131814288850990) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 133605092909203) (lf 1098993765584617535) (lf 133605092909203) (lf 133605092909203)) (node (lf 8658034753) (lf 1098987168514752580) (lf 8658034753) (lf 8658034753))) (node (node (lf 11745222795) (lf 8043744265628499492880) (lf 11745222795) (lf 11745222795)) (node (lf 7852204069) (lf 105561438683200) (lf 7852204069) (lf 7852204069)) (node (lf 15101304989) (lf 8560280119092047478796) (lf 15101304989) (lf 15101304989)) (lf 3424567)) (node (node (lf 48929945329673) (lf 927825093638864920) (lf 48929945329673) (lf 48929945329673)) (node (lf 68723570860061) (lf 1004411577950584844) (lf 68723570860061) (lf 68723570860061)) (node (lf 16712016041) (lf 846766895805202468) (lf 16712016041) (lf 16712016041)) (lf 3260777)) (node (node (lf 221199) (lf 1116978477548830748) (lf 221199) (lf 221199)) (node (lf 15570878600) (lf 122606955561002) (lf 15570878600) (lf 15570878600)) (node (lf 113643491687329514818043960) (lf 1044938474622779440) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (lf 963877533110681628)))) (node (node (node (node (lf 155659) (lf 107214061568046) (lf 155659) (lf 155659)) (node (lf 1318945) (lf 963872586113663034) (lf 1318945) (lf 1318945)) (node (lf 1695823) (lf 1004417078461595704) (lf 1695823) (lf 1695823)) (node (lf 8389615675) (lf 8560136028093227171896) (lf 8389615675) (lf 8389615675))) (node (node (lf 6198790635083801870468) (lf 9150287701274697891856) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10994736881380117200906) (lf 9150449851752004452406) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 103367511432038939215151126) (lf 74772696662024) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3195149)) (node (node (lf 7674566190327676371080) (lf 8043483061248158040088) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 4362543159) (lf 1008926170815397978) (lf 4362543159) (lf 4362543159)) (node (lf 1013431976714698912) (lf 7305739396888977145876) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3342661)) (node (node (lf 828750302635278472) (lf 864783497901375516) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 96718788228421268288241712) (lf 1004418175557320724) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7852679251) (lf 9002956954059747770404) (lf 7852679251) (lf 7852679251)) (lf 3219847))) (node (node (node (lf 2483101701) (lf 963877535526600768) (lf 2483101701) (lf 2483101701)) (node (lf 12953329817) (lf 113260972965966) (lf 12953329817) (lf 12953329817)) (node (lf 8781650092566125297806) (lf 1044940129527726140) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1007727) (lf 9002947957855609290808) (lf 1007727) (lf 1007727))) (node (node (lf 15944059559947) (lf 7895990169053459496976) (lf 15944059559947) (lf 15944059559947)) (node (lf 1433647) (lf 9150512904345811009594) (lf 1433647) (lf 1433647)) (node (lf 51133398278219) (lf 738667307924226060) (lf 51133398278219) (lf 51133398278219)) (lf 3440925)) (node (node (lf 1728659) (lf 6715398552731947221016) (lf 1728659) (lf 1728659)) (node (lf 106115288604825) (lf 1004393985495842824) (lf 106115288604825) (lf 106115288604825)) (node (lf 7852597349) (lf 9002947938064399990804) (lf 7852597349) (lf 7852597349)) (lf 3162451)) (node (node (lf 14698373275) (lf 7084369465202851627036) (lf 14698373275) (lf 14698373275)) (node (lf 680003) (lf 1004413778584485924) (lf 680003) (lf 680003)) (node (lf 13724936103172250681444) (lf 1044926379994939430) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 878287698908119056))) (node (node (node (lf 2617319431) (lf 1008926176385433690) (lf 2617319431) (lf 2617319431)) (node (lf 10847144912192639614982) (lf 7084369475098456277038) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15101206673) (lf 122608834773062) (lf 15101206673) (lf 15101206673)) (node (lf 2023615) (lf 909830484728037436) (lf 2023615) (lf 2023615))) (node (node (lf 1286285) (lf 837748703044780048) (lf 1286285) (lf 1286285)) (node (lf 16308986039) (lf 927847084676726848) (lf 16308986039) (lf 16308986039)) (node (lf 68725987057755) (lf 9002839847275296391180) (lf 68725987057755) (lf 68725987057755)) (lf 3195179)) (node (node (lf 10268893331) (lf 8264979098121896673304) (lf 10268893331) (lf 10268893331)) (node (lf 12685107371) (lf 1004392886252634124) (lf 12685107371) (lf 12685107371)) (node (lf 15638257831) (lf 990882084149395492) (lf 15638257831) (lf 15638257831)) (lf 3408225)) (node (node (lf 103914654638229) (lf 8265069172313467502620) (lf 103914654638229) (lf 103914654638229)) (node (lf 13893165191) (lf 1004417077253636134) (lf 13893165191) (lf 13893165191)) (node (lf 16577650871) (lf 846777889042399280) (lf 16577650871) (lf 16577650871)) (lf 878307490654584856))) (node (node (node (lf 9739988966106397196292) (lf 7600743184681767469072) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 128104447402149) (lf 927837189072076846) (lf 128104447402149) (lf 128104447402149)) (node (lf 16443400341) (lf 1044957723861254236) (lf 16443400341) (lf 16443400341)) (node (lf 17249018081) (lf 1044949469739221060) (lf 17249018081) (lf 17249018081))) (node (node (lf 13892968591) (lf 963849493416689680) (lf 13892968591) (lf 13892968591)) (node (lf 7852236821) (lf 8265123242996786741326) (lf 7852236821) (lf 7852236821)) (node (lf 778331) (lf 7305649324896429572116) (lf 778331) (lf 778331)) (lf 3391803)) (node (node (lf 84626873552489231146975240) (lf 8265105198911463276568) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8389107741) (lf 1044957718492545036) (lf 8389107741) (lf 8389107741)) (node (lf 7181262891) (lf 936838887815807012) (lf 7181262891) (lf 7181262891)) (lf 3375473)) (node (node (lf 86441664369572614215221262) (lf 837765199477293102) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12175328513094792527882) (lf 1044957720505810986) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 136905775554745) (lf 115454224400432) (lf 136905775554745) (lf 136905775554745)) (lf 1116978477548199964)))) (node (node (node (node (lf 1204357) (lf 981891933365026870) (lf 1204357) (lf 1204357)) (node (lf 6509830173) (lf 1116994973444538426) (lf 6509830173) (lf 6509830173)) (node (lf 61028197556295) (lf 122607895248952) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846119099) (lf 945857082321043512) (lf 16846119099) (lf 16846119099))) (node (node (lf 5033517067) (lf 837761899331797008) (lf 5033517067) (lf 5033517067)) (node (lf 102816082649227) (lf 981884781841825846) (lf 102816082649227) (lf 102816082649227)) (node (lf 1108007568553951382) (lf 9002839845076273135624) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3375377)) (node (node (lf 5570207763) (lf 702645113075236888) (lf 5570207763) (lf 5570207763)) (node (lf 66524816023607) (lf 119855089844314) (lf 66524816023607) (lf 66524816023607)) (node (lf 843877) (lf 7305757411287486660628) (lf 843877) (lf 843877)) (lf 3293511)) (node (node (lf 6107144219) (lf 1008898685977493532) (lf 6107144219) (lf 6107144219)) (node (lf 106115557171361) (lf 1099000914557960212) (lf 106115557171361) (lf 106115557171361)) (node (lf 16846332147) (lf 828753594659766310) (lf 16846332147) (lf 16846332147)) (lf 3441021))) (node (node (node (lf 4630618117) (lf 1116999922857476160) (lf 4630618117) (lf 4630618117)) (node (lf 15101075617) (lf 1117010366607327318) (lf 15101075617) (lf 15101075617)) (node (lf 62128917192783) (lf 122608834625604) (lf 62128917192783) (lf 62128917192783)) (node (lf 974943) (lf 936852081955340348) (lf 974943) (lf 974943))) (node (node (lf 1206980094170578948) (lf 9150368766067990708240) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 91277957943849737030778894) (lf 8265123232001670463546) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 104576584825608357357895706) (lf 7748371178268217606156) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3408159)) (node (node (lf 86321931657363) (lf 8043564126041450856472) (lf 86321931657363) (lf 86321931657363)) (node (lf 864792845495894168) (lf 1004406080123928584) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 7852564517) (lf 8560036937906308562980) (lf 7852564517) (lf 7852564517)) (lf 3424599)) (node (node (lf 33537051025421) (lf 7084387479601361141788) (lf 33537051025421) (lf 33537051025421)) (node (lf 178127595151426) (lf 1004423674189283364) (lf 178127595151426) (lf 178127595151426)) (node (lf 8121147479) (lf 936842186350526506) (lf 8121147479) (lf 8121147479)) (lf 878307490117713936))) (node (node (node (lf 4765048839) (lf 123158389456992) (lf 4765048839) (lf 4765048839)) (node (lf 100616656707719) (lf 9150404811357684154414) (lf 100616656707719) (lf 100616656707719)) (node (lf 12470404365078690807826) (lf 1004423676739420234) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 9445859000902036996286) (lf 945859281747066940) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 3154239499) (lf 8043645186436697161744) (lf 3154239499) (lf 3154239499)) (node (lf 16241868982) (lf 9150548936441364922432) (lf 16241868982) (lf 16241868982)) (node (lf 1567305453124927516) (lf 846753701665669132) (lf 1567305453124927516) (lf 1567305453124927516)) (lf 3359023)) (node (node (lf 12282159251) (lf 7896071238244798824472) (lf 12282159251) (lf 12282159251)) (node (lf 138001260044443) (lf 105012756086796) (lf 138001260044443) (lf 138001260044443)) (node (lf 16577781927) (lf 7674674287159932289060) (lf 16577781927) (lf 16577781927)) (lf 3514795)) (node (node (lf 6936696433977169445004) (lf 9150548916650155622428) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8486466157489704943750) (lf 1044957720237375526) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 70926621122649) (lf 936849882931986480) (lf 70926621122649) (lf 70926621122649)) (lf 1008913529116033048))) (node (node (node (lf 9731907719) (lf 9150269686876188377104) (lf 9731907719) (lf 9731907719)) (node (lf 101716168319113) (lf 8265123225404600696878) (lf 101716168319113) (lf 101716168319113)) (node (lf 16376283284) (lf 6789032397843495747592) (lf 16376283284) (lf 16376283284)) (node (lf 3162371) (lf 120952453791812) (lf 3162371) (lf 3162371))) (node (node (lf 26939175854089) (lf 981863891926204432) (lf 26939175854089) (lf 26939175854089)) (node (lf 11437260579666835849238) (lf 1117005965339525198) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 1827035) (lf 9002749779680795328532) (lf 1827035) (lf 1827035)) (lf 3375425)) (node (node (lf 84628054252200188107210760) (lf 8265123213309972791320) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12953559197) (lf 1004392886789505044) (lf 12953559197) (lf 12953559197)) (node (lf 7449731119) (lf 7674737337554715590692) (lf 7449731119) (lf 7449731119)) (lf 3506545)) (node (node (lf 1564833) (lf 1008901985317683246) (lf 1564833) (lf 1564833)) (node (lf 14698504331) (lf 122608163455024) (lf 14698504331) (lf 14698504331)) (node (lf 136905641238713) (lf 134148203774000) (lf 136905641238713) (lf 136905641238713)) (lf 107214062026798)))) (node (node (node (node (lf 1597575) (lf 878307492936286266) (lf 1597575) (lf 1597575)) (node (lf 4362346513) (lf 981890283158061120) (lf 4362346513) (lf 4362346513)) (node (lf 100949364644900102929432590) (lf 122608163520572) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 114852675792889672658288700) (lf 7453376419664914595896) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 13624254603) (lf 981877087407915024) (lf 13624254603) (lf 13624254603)) (node (lf 1400997) (lf 100063880544310) (lf 1400997) (lf 1400997)) (node (lf 53332287348761) (lf 8117414143935113560072) (lf 53332287348761) (lf 53332287348761)) (lf 3277077)) (node (node (lf 10134659219) (lf 864783497632940056) (lf 10134659219) (lf 10134659219)) (node (lf 8120639513) (lf 136347764326512) (lf 8120639513) (lf 8120639513)) (node (lf 843843) (lf 9002857866071852417044) (lf 843843) (lf 843843)) (lf 3293515)) (node (node (lf 10537361555) (lf 6715398554930970476572) (lf 10537361555) (lf 10537361555)) (node (lf 1153027620231151800) (lf 105014366699556) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 2023667) (lf 6936804525309719674918) (lf 2023667) (lf 2023667)) (lf 3383707))) (node (node (node (lf 9463472261) (lf 113262784806990) (lf 9463472261) (lf 9463472261)) (node (lf 352291) (lf 1117012565630582874) (lf 352291) (lf 352291)) (node (lf 1513262256791076880) (lf 122609640030276) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 2105583) (lf 1044938474622844988) (lf 2105583) (lf 2105583))) (node (node (lf 10537246859) (lf 8043600150440423374864) (lf 10537246859) (lf 10537246859)) (node (lf 1071961176664260750) (lf 9150593969139103825978) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 138003407855819) (lf 828739301008605196) (lf 138003407855819) (lf 138003407855819)) (lf 3178789)) (node (node (lf 10537345173) (lf 783709906368053272) (lf 10537345173) (lf 10537345173)) (node (lf 9150449853405433495704) (lf 1004418174752014344) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 7047274535) (lf 7748398213060121411620) (lf 7047274535) (lf 7047274535)) (lf 3277145)) (node (node (lf 85835946946058649289785356) (lf 837755300919853084) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1459221259480481796) (lf 1004396186532397094) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16712130803) (lf 828755795830571050) (lf 16712130803) (lf 16712130803)) (lf 1008913528579162128))) (node (node (node (lf 13355786375) (lf 13087244400) (lf 13355786375) (lf 13355786375)) (node (lf 127005338427527) (lf 9150422825756193669166) (lf 127005338427527) (lf 127005338427527)) (node (lf 16309215443) (lf 1044957723055947856) (lf 16309215443) (lf 16309215443)) (node (lf 8658067553) (lf 1098981670956761148) (lf 8658067553) (lf 8658067553))) (node (node (lf 9731956875) (lf 864770301614358544) (lf 9731956875) (lf 9731956875)) (node (lf 4094107685) (lf 1008911877164236864) (lf 4094107685) (lf 4094107685)) (node (lf 14832853149) (lf 9002902897670079692812) (lf 14832853149) (lf 14832853149)) (lf 3424565)) (node (node (lf 14429905047) (lf 9150449835259330035736) (lf 14429905047) (lf 14429905047)) (node (lf 35738222026781) (lf 860290892316508172) (lf 35738222026781) (lf 35738222026781)) (node (lf 1621357445551800420) (lf 9002839860469435924516) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3260771)) (node (node (lf 8117414155484147122316) (lf 981870488995971100) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15638077577) (lf 1004403883382341674) (lf 15638077577) (lf 15638077577)) (node (lf 66527500640313) (lf 1098979471933243440) (lf 66527500640313) (lf 66527500640313)) (lf 83571205759000))) (node (node (node (lf 9731907717) (lf 6715317483540607893520) (lf 9731907717) (lf 9731907717)) (node (lf 828755251310133384) (lf 1008901982364893230) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 48934106587207) (lf 738665108900970504) (lf 48934106587207) (lf 48934106587207)) (node (lf 3285391) (lf 9002956974950468698186) (lf 3285391) (lf 3285391))) (node (node (lf 44533509398537) (lf 1116971880479064080) (lf 44533509398537) (lf 44533509398537)) (node (lf 12416639143) (lf 981902374027870294) (lf 12416639143) (lf 12416639143)) (node (lf 53332555800657) (lf 765693306419363860) (lf 53332555800657) (lf 53332555800657)) (lf 3506497)) (node (node (lf 101715094462601) (lf 9150593950447406153752) (lf 101715094462601) (lf 101715094462601)) (node (lf 516151) (lf 122605479002132) (lf 516151) (lf 516151)) (node (lf 131407076245678) (lf 7748542328248197529636) (lf 131407076245678) (lf 131407076245678)) (lf 3277175)) (node (node (lf 1564827) (lf 864791195288076342) (lf 1564827) (lf 1564827)) (node (lf 14027415693) (lf 14965997616) (lf 14027415693) (lf 14027415693)) (node (lf 1153058410315284664) (lf 114355115524144) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 123158389915744))))) (node (node (node (node (node (lf 548869) (lf 927848737299611694) (lf 548869) (lf 548869)) (node (lf 1564815) (lf 100066833432630) (lf 1564815) (lf 1564815)) (node (lf 1712269) (lf 122607895085112) (lf 1712269) (lf 1712269)) (node (lf 8389615731) (lf 846777889579302968) (lf 8389615731) (lf 8389615731))) (node (node (lf 10268844169) (lf 8043483056850111528976) (lf 10268844169) (lf 10268844169)) (node (lf 1400875) (lf 9150422830154240180278) (lf 1400875) (lf 1400875)) (node (lf 65426781003847) (lf 828737101985349640) (lf 65426781003847) (lf 65426781003847)) (node (lf 3293449) (lf 1099005860212703320) (lf 3293449) (lf 3293449))) (node (node (lf 79724190736521) (lf 6862891440528599253016) (lf 79724190736521) (lf 79724190736521)) (node (lf 12282290327) (lf 1117010363386036310) (lf 12282290327) (lf 12282290327)) (node (lf 106390194929471084095471648) (lf 81369766428692) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3227973)) (node (node (lf 720660063086346376) (lf 783718704608559132) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1564847) (lf 1004411578487455764) (lf 1564847) (lf 1564847)) (node (lf 111225898279995991730552880) (lf 8560226089090658467876) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3506553))) (node (node (node (lf 1089541) (lf 1116999922454822970) (lf 1089541) (lf 1089541)) (node (lf 12953329821) (lf 963883581229940814) (lf 12953329821) (lf 12953329821)) (node (lf 131405532684431) (lf 1004418178241675324) (lf 131405532684431) (lf 131405532684431)) (node (lf 1056887) (lf 936849883469054008) (lf 1056887) (lf 1056887))) (node (node (lf 13624500363) (lf 6715398548333900709904) (lf 13624500363) (lf 13624500363)) (node (lf 1351821) (lf 9150449853951027707962) (lf 1351821) (lf 1351821)) (node (lf 1549304248486510616) (lf 666609713886167052) (lf 1549304248486510616) (lf 1549304248486510616)) (lf 3490073)) (node (node (lf 14161207443) (lf 92369178198040) (lf 14161207443) (lf 14161207443)) (node (lf 101717107875993) (lf 1004379691844468744) (lf 101717107875993) (lf 101717107875993)) (node (lf 1892547) (lf 7453376399873705295892) (lf 1892547) (lf 1892547)) (lf 3539279)) (node (node (lf 14698111123) (lf 783712104586002460) (lf 14698111123) (lf 14698111123)) (node (lf 565315) (lf 105014366863396) (lf 565315) (lf 565315)) (node (lf 8389566579) (lf 8117414160427787976742) (lf 8389566579) (lf 8389566579)) (lf 3539327))) (node (node (node (lf 11074183301) (lf 117660831318102) (lf 11074183301) (lf 11074183301)) (node (lf 1368103) (lf 136350717116528) (lf 1368103) (lf 1368103)) (node (lf 1843409) (lf 134153237332036) (lf 1843409) (lf 1843409)) (node (lf 2056415) (lf 8117459208518689669180) (lf 2056415) (lf 2056415))) (node (node (lf 1187981) (lf 7084387473004291375120) (lf 1187981) (lf 1187981)) (node (lf 62125695688721) (lf 7896134310629814681664) (lf 62125695688721) (lf 62125695688721)) (node (lf 9224371956933029609626) (lf 7674674273965792755724) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3211559)) (node (node (lf 3691192343) (lf 7084387477402337886232) (lf 3691192343) (lf 3691192343)) (node (lf 11585104751533025091610) (lf 860268902083624972) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 16040927463) (lf 891802890870849572) (lf 16040927463) (lf 16040927463)) (lf 3277149)) (node (node (lf 103914386186389) (lf 9150449837458353291292) (lf 103914386186389) (lf 103914386186389)) (node (lf 12027736550504384708614) (lf 122606687125542) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577880247) (lf 936842186887659562) (lf 16577880247) (lf 16577880247)) (lf 107213659242520))) (node (node (node (lf 13356032135) (lf 6715299469142098378768) (lf 13356032135) (lf 13356032135)) (node (lf 1035927981531652230) (lf 864786793483468846) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8929206034056095482002) (lf 1099000918718709842) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8657969249) (lf 111056580591684) (lf 8657969249) (lf 8657969249))) (node (node (lf 13892706443) (lf 8265105194513416765456) (lf 13892706443) (lf 13892706443)) (node (lf 7852204053) (lf 1116998269026631744) (lf 7852204053) (lf 7852204053)) (node (lf 1810589) (lf 738671705970737172) (lf 1810589) (lf 1810589)) (lf 3506487)) (node (node (lf 48932092846101) (lf 9150512885654113337368) (lf 48932092846101) (lf 48932092846101)) (node (lf 4362575901) (lf 122604942458892) (lf 4362575901) (lf 4362575901)) (node (lf 136355080093864) (lf 8560136017098110894116) (lf 136355080093864) (lf 136355080093864)) (lf 3309929)) (node (node (lf 778267) (lf 85770229383196) (lf 778267) (lf 778267)) (node (lf 15570960520) (lf 1004413778987139114) (lf 15570960520) (lf 15570960520)) (node (lf 113643749955258445145505848) (lf 1098981670956531760) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 981891931620196380)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116999921649516590) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2214830105) (lf 981886984623177786) (lf 2214830105) (lf 2214830105)) (node (lf 44535523139655) (lf 1004418177973239864) (lf 44535523139655) (lf 44535523139655)) (node (lf 8255135803) (lf 9002857885863061717048) (lf 8255135803) (lf 8255135803))) (node (node (lf 1138699) (lf 702640715028725776) (lf 1138699) (lf 1138699)) (node (lf 12550791339) (lf 8265105215404137693238) (lf 12550791339) (lf 12550791339)) (node (lf 103367511432038939215052822) (lf 6936804508817045258248) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3244301)) (node (node (lf 936828446616682632) (lf 8264843990133075312664) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 3825655833) (lf 9150593986731289870426) (lf 3825655833) (lf 3825655833)) (node (lf 1153045214564941984) (lf 7674674278363839266836) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3162439)) (node (node (lf 828750302635262088) (lf 927833892684677148) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 96718788228421268288241696) (lf 122605479329812) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7986896979) (lf 990882084149723172) (lf 7986896979) (lf 7986896979)) (lf 3375485))) (node (node (node (lf 4630585349) (lf 981891934036115520) (lf 4630585349) (lf 4630585349)) (node (lf 15100813465) (lf 981902377785966678) (lf 15100813465) (lf 15100813465)) (node (lf 8781650092566125265038) (lf 1044957721713770556) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1007711) (lf 1044936275599753272) (lf 1007711) (lf 1007711))) (node (node (lf 9887580933094851559428) (lf 8043564121643404345360) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 26941189349415) (lf 927843786141843514) (lf 26941189349415) (lf 26941189349415)) (node (lf 67626206978131) (lf 6936714439023520940044) (lf 67626206978131) (lf 67626206978131)) (lf 3490077)) (node (node (lf 1220629) (lf 6862972505321892069400) (lf 1220629) (lf 1220629)) (node (lf 136902151184553) (lf 122604673695752) (lf 136902151184553) (lf 136902151184553)) (node (lf 7047258181) (lf 747687701318516772) (lf 7047258181) (lf 7047258181)) (lf 3195219)) (node (node (lf 8043618171440365453450) (lf 8264961085922410414108) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1630403) (lf 1004417077119418404) (lf 1630403) (lf 1630403)) (node (lf 16712114419) (lf 936839987864404006) (lf 16712114419) (lf 16712114419)) (lf 107213659176976))) (node (node (node (lf 4764803079) (lf 119859854573658) (lf 4764803079) (lf 4764803079)) (node (lf 100617059377319) (lf 8043600166933097791534) (lf 100617059377319) (lf 100617059377319)) (node (lf 1728595) (lf 1004423676470984774) (lf 1728595) (lf 1728595)) (node (lf 1958111) (lf 8117477222917199183932) (lf 1958111) (lf 1958111))) (node (node (lf 1171471) (lf 9150422809263519252496) (lf 1171471) (lf 1171471)) (node (lf 16308953235) (lf 8043744292016778559552) (lf 16308953235) (lf 16308953235)) (node (lf 53332555816989) (lf 846753700323491852) (lf 53332555816989) (lf 53332555816989)) (lf 3244331)) (node (node (lf 10268893319) (lf 837753101091291160) (lf 10268893319) (lf 10268893319)) (node (lf 12685107355) (lf 1004393985764278284) (lf 12685107355) (lf 12685107355)) (node (lf 16040911047) (lf 1044925280483147812) (lf 16040911047) (lf 16040911047)) (lf 3440993)) (node (node (lf 103914386137229) (lf 927827292662120476) (lf 103914386137229) (lf 103914386137229)) (node (lf 15503909063) (lf 1004418176765280294) (lf 15503909063) (lf 15503909063)) (node (lf 9150697582724241866934) (lf 101159633616944) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 927848735823216664))) (node (node (node (lf 1188959098322862084) (lf 7895891089861657165840) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 101716168335497) (lf 8265105211006091182126) (lf 101716168335497) (lf 101716168335497)) (node (lf 16443482261) (lf 1099000919389798492) (lf 16443482261) (lf 16443482261)) (node (lf 17249018049) (lf 1098992666072973380) (lf 17249018049) (lf 17249018049))) (node (node (lf 7600842263877932630150) (lf 8265123208911926280208) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7852040213) (lf 9150566958536455831630) (lf 7852040213) (lf 7852040213)) (node (lf 778327) (lf 7674584206371291693076) (lf 778327) (lf 778327)) (lf 3440955)) (node (node (lf 84628054144109948558278664) (lf 963853890657894424) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 12953559227) (lf 1098983321835044876) (lf 12953559227) (lf 12953559227)) (node (lf 1957999) (lf 945846087204765732) (lf 1957999) (lf 1957999)) (lf 3441009)) (node (node (lf 1319067) (lf 864786797241565230) (lf 1319067) (lf 1319067)) (node (lf 12175328519691862294538) (lf 1099000916034355242) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 136905775456441) (lf 5906137136) (lf 136905775456441) (lf 136905775456441)) (lf 1116978477548462108)))) (node (node (node (node (lf 1597573) (lf 1008913531129298998) (lf 1597573) (lf 1597573)) (node (lf 2214797329) (lf 102265856688186) (lf 2214797329) (lf 2214797329)) (node (lf 43435743043599) (lf 1044957721445335096) (lf 43435743043599) (lf 43435743043599)) (node (lf 138004951417018) (lf 101160975892536) (lf 138004951417018) (lf 138004951417018))) (node (node (lf 9597722763) (lf 864783497096069136) (lf 9597722763) (lf 9597722763)) (node (lf 102266259726474) (lf 1008906379606097974) (lf 102266259726474) (lf 102266259726474)) (node (lf 1108007568553853078) (lf 846751501300236296) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3457297)) (node (node (lf 5570224147) (lf 783718704340123672) (lf 5570224147) (lf 5570224147)) (node (lf 66524279136281) (lf 1117015860944175200) (lf 66524279136281) (lf 66524279136281)) (node (lf 876645) (lf 7674692292762348781588) (lf 876645) (lf 876645)) (lf 3342663)) (node (node (lf 3959644179) (lf 92369446633500) (lf 3959644179) (lf 3959644179)) (node (lf 141300197728441) (lf 860278799299035172) (lf 141300197728441) (lf 141300197728441)) (node (lf 16443662547) (lf 846767993437683750) (lf 16443662547) (lf 16443662547)) (lf 3506557))) (node (node (node (lf 2483200005) (lf 107215269625920) (lf 2483200005) (lf 2483200005)) (node (lf 8265006124671490523280) (lf 117659019477078) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 53331750412305) (lf 111063492804676) (lf 53331750412305) (lf 53331750412305)) (node (lf 115457138689183988937637950) (lf 945859281344299068) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1206980094371930116) (lf 783705508321542160) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 131403384971431) (lf 981886980865081402) (lf 131403384971431) (lf 131403384971431)) (node (lf 138003542139091) (lf 738667310608580620) (lf 138003542139091) (lf 138003542139091)) (lf 3440927)) (node (node (lf 10268876947) (lf 8264925054926368129048) (lf 10268876947) (lf 10268876947)) (node (lf 1116998273120780456) (lf 105012487815176) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 6778560549) (lf 765702099828031524) (lf 6778560549) (lf 6778560549)) (lf 3490135)) (node (node (lf 33537050976269) (lf 8264979100320919928860) (lf 33537050976269) (lf 33537050976269)) (node (lf 178125514752004) (lf 1044957720103157796) (lf 178125514752004) (lf 178125514752004)) (node (lf 8121147447) (lf 93464394334250) (lf 8121147447) (lf 8121147447)) (lf 927848735286345744))) (node (node (node (lf 9597689991) (lf 1117015865977405536) (lf 9597689991) (lf 9597689991)) (node (lf 127005875314855) (lf 819750798014988334) (lf 127005875314855) (lf 127005875314855)) (node (lf 12470512451469747699730) (lf 1044957722653294666) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 2105473) (lf 9002956967253887303740) (lf 2105473) (lf 2105473))) (node (node (lf 5301723147) (lf 8265006115321614434320) (lf 5301723147) (lf 5301723147)) (node (lf 16241836178) (lf 8265123235300205346880) (lf 16241836178) (lf 16241836178)) (node (lf 15101305051) (lf 936825693676273676) (lf 15101305051) (lf 15101305051)) (lf 3457327)) (node (node (lf 14429642899) (lf 8043645190834743672856) (lf 14429642899) (lf 14429642899)) (node (lf 9224227824150619963546) (lf 122604942131212) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15503777959) (lf 7748461263454904713252) (lf 15503777959) (lf 15503777959)) (lf 3539297)) (node (node (lf 8117288054694580748428) (lf 8265123215508996046876) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15638077639) (lf 1098983323579875366) (lf 15638077639) (lf 15638077639)) (node (lf 66528306077785) (lf 101160975794224) (lf 66528306077785) (lf 66528306077785)) (lf 107212585173016))) (node (node (node (lf 92919001325703) (lf 684626316519211024) (lf 92919001325703) (lf 92919001325703)) (node (lf 128105521160357) (lf 981880383795314734) (lf 128105521160357) (lf 128105521160357)) (node (lf 134155184259220) (lf 6936606350433440595976) (lf 134155184259220) (lf 134155184259220)) (node (lf 3187075) (lf 134148203937860) (lf 3187075) (lf 3187075))) (node (node (lf 26939175837705) (lf 1008885488885170192) (lf 26939175837705) (lf 26939175837705)) (node (lf 11437512784544570728486) (lf 113258020077646) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 1827031) (lf 747678907909849108) (lf 1827031) (lf 1827031)) (lf 3408193)) (node (node (lf 84628054252200188107194376) (lf 9150566928849641881624) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 105565801365660) (lf 860278798225293332) (lf 105565801365660) (lf 105565801365660)) (node (lf 16040911055) (lf 7748524313849688014884) (lf 16040911055) (lf 16040911055)) (lf 3539313)) (node (node (lf 1826977) (lf 95668786823214) (lf 1826977) (lf 1826977)) (node (lf 981897982089117834) (lf 12818350128) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 141303956185273) (lf 108857557303344) (lf 141303956185273) (lf 141303956185273)) (lf 107214598897718)))) (node (node (node (node (lf 1204363) (lf 963877535123947578) (lf 1204363) (lf 1204363)) (node (lf 6509830161) (lf 1008911880922333248) (lf 6509830161) (lf 6509830161)) (node (lf 131405666967751) (lf 891816085010505788) (lf 131405666967751) (lf 131405666967751)) (node (lf 14020102025499227422780) (lf 891813887195267128) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 11476787339) (lf 1008898685172187152) (lf 11476787339) (lf 11476787339)) (node (lf 1548459) (lf 1116992771468492854) (lf 1548459) (lf 1548459)) (node (lf 66526426882073) (lf 74772696825864) (lf 66526426882073) (lf 66526426882073)) (lf 3326229)) (node (node (lf 10403094675) (lf 927833892416241688) (lf 10403094675) (lf 10403094675)) (node (lf 66524816023577) (lf 122606552866852) (lf 66524816023577) (lf 66524816023577)) (node (lf 942187) (lf 891794094777991188) (lf 942187) (lf 942187)) (lf 3342667)) (node (node (lf 10537361547) (lf 6862972507520915324956) (lf 10537361547) (lf 10537361547)) (node (lf 9445602264933595545760) (lf 122606552743972) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16846315731) (lf 828753596807315494) (lf 16846315731) (lf 16846315731)) (lf 3408255))) (node (node (node (lf 10000343173) (lf 1117005970372755534) (lf 10000343173) (lf 10000343173)) (node (lf 1351717) (lf 119858042732634) (lf 1351717) (lf 1351717)) (node (lf 1513271052884099088) (lf 14965997636) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 2105567) (lf 1098981670956597308) (lf 2105567) (lf 2105567))) (node (node (lf 1155211) (lf 8264961079325340647440) (lf 1155211) (lf 1155211)) (node (lf 1071961176664227982) (lf 1008908579434659898) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 138003407855771) (lf 76970377740300) (lf 138003407855771) (lf 138003407855771)) (lf 3195173)) (node (node (lf 10268876933) (lf 7084369463003828371480) (lf 10268876933) (lf 10268876933)) (node (lf 1116998273120665752) (lf 122604674023432) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 7449927751) (lf 765702102512386084) (lf 7449927751) (lf 7449927751)) (lf 3342681)) (node (node (lf 85837127663781805736280084) (lf 7600923335263932383260) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1630279) (lf 122606686961702) (lf 1630279) (lf 1630279)) (node (lf 16712130791) (lf 846770194340085802) (lf 16712130791) (lf 16712130791)) (lf 107212048302096))) (node (node (node (lf 11208351879) (lf 136352529088632) (lf 11208351879) (lf 11208351879)) (node (lf 819750800968704134) (lf 837765196524503086) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 14430134419) (lf 1099000918584492112) (lf 14430134419) (lf 14430134419)) (node (lf 8658067521) (lf 9003056046445689634876) (lf 8658067521) (lf 8658067521))) (node (node (lf 9731956871) (lf 7896134284241535614992) (lf 9731956871) (lf 9731956871)) (node (lf 4094107669) (lf 9150593972437638709312) (lf 4094107669) (lf 4094107669)) (node (lf 14832853149) (lf 936825694213242892) (lf 14832853149) (lf 14832853149)) (lf 3506485)) (node (node (lf 7896026202252887867526) (lf 864774699660869656) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 68723839311931) (lf 1004406080392364044) (lf 68723839311931) (lf 68723839311931)) (node (lf 1621361843598311524) (lf 846766894463025188) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3309923)) (node (node (lf 8117414157133615890572) (lf 1008892085954936860) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 15570960582) (lf 860290894329774122) (lf 15570960582) (lf 15570960582)) (node (lf 113643749955258445950943320) (lf 103358656905264) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 107212585271320))) (node (node (node (lf 92919001325701) (lf 6862891436130552741904) (lf 92919001325701) (lf 92919001325701)) (node (lf 1044936279962468516) (lf 1116988373153480750) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 65426915254355) (lf 6936714436824497684488) (lf 65426915254355) (lf 65426915254355)) (node (lf 3293443) (lf 990902974870650954) (lf 3293443) (lf 3293443))) (node (node (lf 82209907356971112272592904) (lf 79173159616528) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12416639127) (lf 9150566962934502342742) (lf 12416639127) (lf 12416639127)) (node (lf 70925010280529) (lf 828743699055116308) (lf 70925010280529) (lf 70925010280529)) (lf 3522881)) (node (node (lf 88520954912905) (lf 1008889887736987672) (lf 88520954912905) (lf 88520954912905)) (node (lf 516143) (lf 1004403881905946644) (lf 516143) (lf 516143)) (node (lf 62129454063665) (lf 909817290588504100) (lf 62129454063665) (lf 62129454063665)) (lf 3375481)) (node (node (lf 1826971) (lf 927841590071377974) (lf 1826971) (lf 1826971)) (node (lf 1810635) (lf 122610311200816) (lf 1810635) (lf 1810635)) (node (lf 1121531563521933496) (lf 1098992666072973360) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 13087604848))))))
set_option maxRecDepth 524288 in
private def p28327 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19d63c586748e5b1e2c39646378f4618da3bec7a70c6d1d863cf86368ebf1e9431b475d8f4218da3adc79b0c6d16ee3be85ba8a471d7429147598eb6148a35dc7590a451ae63b085228d6f1d7c29141ed8d7207b2359c6bb03d91a6635b81ec8cff1acc0f6411b8d32046a007c67f001d19ee33d800e8ceb19d40074f89842a13ac28381930c1a1d2c7c3c79d0dd60d1a1a5c37b06950d0e1bd8342868f0dec1a3434986f60d22259c4ed09651236277848c891f13bc247441d89e210721f5c3ab07d50fbe1d583ee88b30eb422c450589d61412281c4eb0a053da61108f689eaf09ac7ab43a3846a0e8a7aac4f31ea93cbe27b8f2e9e33087c78c4f2b8ada3caa7c2c2311e393c462d18f109deb08a477a4ef786f63bda778c3a91de13bf627a8efc85770e1c15d42c1870e0b02218c4f90861130627a84c087ef0ec41fb442b89f210aa214c4f9085110be27c842e86130e1418444678766119a24cc4f70931125e27b8496892b13dc24a4eb181ca3ac21eac3af07a9124627b8490892713dc249439d87020e721cfc381073d0e6e1c0839a8a1f13cc28744c989ea1322262c4f50989130e27a84c2898f13d4263450d89e61432285c4f30a15144627985109edb0ebc7b64edd89ee3b727c1c4f309c23d527c0c1711eff1d3c352c7850d490af612f82650aa20af27beceb704ca15341f24f7b827a061a7bcc449021d1ad635a81ec9eef00e41de4f758ace3dce29285b08e6f1d5439b46e58f0a1b927b8c22707413dbe11683a08c07016c3014f6d80ce155c1ea4f6b81d203940124f6989d619ac2824e9b83523a6a7b3c1531eb13d96109835d032606fa67bc2150eae06fc358c7010d6114262758508997733dc6d281b719753d8e3a787838f0a1e0a7b0cf61123a0c5448c4f61863e0c5c4fe4f5f8a9a159a7aec05b007e0232502ca0512513d6e1d984749eb313dc2e483cf092d3d5e020805b01193d56117850e8da71bcc3694a0594460c4c502401d802e00740464f538aaa3d3a7a8c01b01193d3e02d82648aab15542a886549e9b0b1c53446878e921a1a7a5c22b03191c662a682608dab1c6436a4f4981a20aca1abc38306ad3d1e0d081da9e8b19642d4861c9e8708940618110857f0e1c15f4f418702089c1cd4f3f8a5e157a79ec2bb1e7715e429544a788fa129a79cc23d01220a3279bc3e71d5a0f921d1c67107450eee29783ba98eb31d464380f9197931d607d80fd18e93cd602381429e67190c31c86009e63196c30e4f2f82a6125238ec3ab0ada1c747954f2d83de07e40c34f2b847a02541464f298b2e11ca385c7490e153c9e0f781f903191a7e379869e9e4b149430b4eb78aae3ada791c67108961442790c43b0cce15cc3a887730ee2161278fc671046a0e82158c57306fe0b1c06882b09e3b03840884f1b8cbe0e3a78cc4eb0cce10ec2834f1784620e8278ac3af09f213dc1ea418f8ce2063a789c5ef0bee1952089c0950515043e08981f3021d144e0238244831f13cc11a85128317062c0f8818e9e2304b423342f986fa0be2787c6850e090ee601783b89e1b0ebc03080ed07a93c2e16780249e1313dc75d8025033a082a783c79d0da93c163a686ab8f261aaa781c3810cde0c941d14f0187020e8a77fc195096910b627c80ed08593bf6308846109893bee37e87538eaa1d4a77cc151045a0c8c0c64ef78c1e066c1a34ef589e6138c2874ef3848a011c23c41df8b4604b416b41dd83ba07bc0ef4ef18a8a01541e34eef9d3e01bc776c6bf0d0b1e34342444d889a3b42301c06707c917fe301863b0bfd3bae1fd83e69dd31ccc3ce86a09dcf19dc3814ee5876a1a0638586811dc71b0474f43b5874e0ed21dec3a707793b8611181888d971b2c3c587029927324c07b8dd6848300d411e8537048105e60bf817904153b7e2d0861505b13b762e6815d09293b6e10a81ed0a0a1acc3ce874a8d3b1dac34e4ed983da1d0c3c986b49daf05242da81750bce3b5635387550f0d3b4e0f981f1057e19241844ed189e6144a767c54d04e20c0c766c06304c93b2e764818102853b2608e820b02f6050a763c52b0afa165432a411d823e0474105442d8af610b2762c38705793b0e0e281cb017a3aec1054ec189f210b23b1ceb904151c563a487148e331e743b6470f8f161c6233bc6770e1d1cc63c586ca8e371c4438d467d8cfa1cc233cc6790ec51c4633c87108e3b0fb436686d085730e1c15c46cd8d021c72363c6c70f1a1b32362c78b0d891b3e3bd86ce9d7f14f42af4105820a3af63a886978ee61a5a75dc15702b600920aac15902aa009275cc14f029a00921d0c38107413ade03382649d6b1bac3ce878e87230de41c84eb382420b5a758c6410c7a0a4415e4eaf9d5e0c6c1868a049d5f288c18889fc927f3abc758831d062224fa758ceaf151a0c3c4ae4eaf86360c3418c89449d5b11041ea4eab82423aa62cc82d69d4f07c40fc81da9d4b088c751c15103193a860f981fb03b53a7e11c82409d3b149416682669d37190431c829306ad3a5e74b82e105ba3542749ce9310661ed416388049d273a4c40682c30f7d3a6609080250a520b62454c2c5059222a274bcd4105d6377274ac31906361f62749c2c505921ec2748c05f00c6082a747c2c5059222d2746c63f0c7206b426243b7874e0eda745c07b01060092744c221071d) (q (ReplayFast.packedGroup 6 0x3a32831c34120c30b5416981291df90a261448998a0bf116c76e46df819e034c15f89d107e21304218845b0aae019c3a24289843e1974219836f13764184284837b209613344ed84cb09d60a247808fdf06160c8448989b3093a051c4ea844108b62744238847301a615c4159c5a5025e0bc436f872503da106c0c883e909850a261b7904b0c72132c26689db1376183482f876d0dd60d1c0c8819987f6131a0cbc45b0e89040e2b980d10c1a087c08181010052418c3b68f070dd60ac41598199051201343458675032e0d1a831c5730cba1612830c7510ee2417e219865d0882413c4e850559376414e1b79002a097414c1b789bb0f2318347c54199816a066404883488c0f10cc32e821509a6401c7c4879120aa288c30383a09f1f03b47c746078ea21dc482545a78b4e181c798505d877a416e05890598d261c3282ac4d320a610cc26984fb0ce619747c4836f14293c8638683bc8f23134c219865d1f121e442198215200e41641d088db15c62a9c790905514d1416632e8433042a401c3a8877120962b8c553905514d2415e2b98584a0ab2b8c2198215200e1d443b8865d20aa15bc2c25055842a401c3a887710cba3f4c076904f1595412e219836f1582413c825479189a61e44829c4031bc541462af904d8cf21c123c8c4fb0ce610cc10a90070ea21dc434b874d0d561d2c783865d09a63e241cb836f119e2b043c88a5d209a03b4556904f8ae21612826ceb10866209c31e8ec505324134142806b020607940df812f0262254403f8eb90311413656084330ab6161c2b8904b88822ab23c8c0d10ae6040c3c88587209301ac123855b0505411e0668f46a0370e0c80d5045807e3bfc0125043830600fc820ceff011940fe7b08504a07b113c239503b87e2143428581ef0c72131a81cc6f3032a182c0f68481096519c63388ed0a06f05440c44fa784423e9a813c293204d40d63a1874ca0670704818c6af0df940be38e84b4a05b09dc2895003a00a0a3c1d081ef03e6400a815c7330e961422814c13503a9409e16580249fff064c7ff5025833a067c0124fff86ca3ffa811c1a303b540863b685849eff14247bf8176a03f09b4289501d8b8a195280dc6132033167432a5017844e3d1a80ac55f202719e435f50118c7a0afa807c6fd201b1d4c284500b8d9a1ada804c36b0cbe0e42803c4d30cba141a802c28f0c7218f41ab81fb1fa53c861638f20a0073f4c3228356a003064c7ffc60d06913ff63b586f69ff704ec09a80248ec70e1c1ac8ec5050e0a641a48285032201fc3b14ff98e4a1d7a7fbc4e504523fd6338850e9fe71394114850c9f73068c7dc4f979f2e16127f8c45b1e5d3fbe2848f7f02e93fb6064814103ad3e2e3338f8b1e313fae0358fe9848e0a027f3c38f1f2a05d27f2c15506113f8e06d841c9fc318542644fdf845a0cb478040c1818202ec0124fdd8296123a7edc0851fb308ac0854fd788760b247d34fa38ae23e8a7eac447031d3ebe2b982c51f5d3f4e1478ec49fa3077c2624faf9f5e1ddc2c24fcf89c2142a7e6c61f0d631ac43cc4fcb89ce11c27e4c1f30402061a7e3c15106113f1608884011d813f0e7c585069f8315341314f4984523d227dfc1a3098d3ef6119850c9f77182c25a4fb987e2131a7dbc223027a075a7dac3f301513ece1f8842c9f630fc4314c1ad0c2a131a2c4c0c70221160e2c486290b053ebe1098fad8cd20e427d5c44902213ea678281c09f4f19ac1c88fa59df6141a7d1c0d308353e867cb85869f3f1dc42c347778dfe1dda7cec0551f3719d43814f9980820912351c6ab0d453e5e7c885089f2b1a9c37e4f938a0e3e463a987749f1f15ec7624f8d840206327c5c61f1ec31dac3a643a387020e8a7a4c4e50a211ae636986b89e7b04dc0c44f238eb61d2a78dc67f0e953bfe02b80590415041621d81051e313bbe0f6875e9db700640464ed7899611e2769c2231ef53b0e05e80249d5b0f2424b477b8c161dea744c12d05b128166a285331aa11e9e2238ed08f4b04b42d182d88f471dac31147a189ee3b0a3cfc4eb1db51e761c38f3c8f3700b47774793893e3b5a1ddc02f07751c7604a871c8f230dfc7a4478d9ec228123c5c4f31e451e161bc8f1a87730e9c1dc41138ada044a3bdc4ed1dfd1dce0fa8ed28eab14c474f439386f20e4a146c23d05190a2e11e828a8a0f13ac28343c787520f1a17dc37d05f5093611d824c849308ec124424b8476092a159c37f05650fb61d583ec85ef0df417b42f586fa0bd21a2c37b06890ad61bf82b48e930de4744438f86f20e3a1c6c37907191d161d78eac8e0300e41db4457875a115a1e1c3a907850f161d483c488a70eb42294455875a115225ac4ed0969106e278841a8d671c0435946ff8e021bfa374c7010dd107b63aa81ec8d5f1d5435747258eaa1c92379c7550e891a9e3aa86a68d871bcc36146938de61a4a344c6f30d11003e3a4800e8d231d2434847718ee61dc2391c7730e451b5e3b986d68dbb1e1436e47358f0a1cd208dc79302351dae3c987908e871e4c3a146ed8f261bb236dc7930db51d6e3ce875a8cff1e7433f47418f3a1d02399c79d0e651c863ce87208dd71e7437546e18f3a1b822ddc76b0b751de63b587788e8f1dac3a3473d8ed61cf2395c77b0e551a3e3bd868e8e771e3439d47298f1a1ca235dc78b0d75) (ReplayFast.packedGroup 6 0x110457880d30ae21bc2338c2b30ce22754201836f1bc519c6219865b04222af40c9860d0ce2110457880d30ae21bc454c8a8d14860c846ec8f870d521e3c0df82e71e6119c626d8763161d0ace15984d1099619c458787ed1f62275457884390d291fb615984d10ce22c3c265865b04222af40c9860d0fda208c57880d30ae21bc454c8a8d155b3e1c8104a8d858e290c5348a7a8de313c41bd83470de21bb439281ed0ec210740a2814b0b660efc24b8b029047132c7d983f114f60b1c4118de08fdb19c421c8af107e2102c15483a10c7218f426381fb1d810ace15987ed0ce2275434a4a878c1a182c55c4a6986423c044edc63b0c7a412a3b1c60d0cb63bdc375876285671fb421c867115e2276c30582b3161d276e338905314f627541a084390cb60dbc6f184db161e06543b18f070e8240bc15849d5858e414c53d48b58d5e1bc23f6c6710fda2af2411c2a908151fbe3cb861e8fdb18340c98f870cb61d8e3c7861e8c13064c3068fcd038107960568ae3162e040e223867081ff1a9434c40ad815a040c07f89c713ca223421d905313520b1c34a40ff8206085426980ff11fa236c0f290070e9a1aac41145a78a5e0ef20f2c43511c2134c32e81e50c3e182c15988f283cb1e5c357882281ff134c08180ad0cba079421d8f190ea21dc42d380ff14d216ae163905681ff134c78c874d0ea21dc4355874f0d4a10ec10a865d051e3e3c56585710c122a342d58585061603fc51145ab8d2e288a2d3c4d31e321d3410a86ab0e9e1a9421d85ab0d2907962698215020602b457185a7200e1d3c3a686a50d56079434ac36f1bc1169e21b8af50b4e182c34a45a7886e2bd43f6905314fe1d8c068837f086e2bd42d382b316262a6c21b8af509a6085432e84eb0fde1aa43c781bf0c3a04bc2d2882583be11d23f7c7410cfe12cc0a2814b089e2c1c1e484928fdb0dbc1cd4763832a1a5658982b389b63ec2081c0ad0cba040c46d8ae3154e271c21d819789a63e22081c65d032e279444689bb0c1a1e4426584cd13b60acc4d4810320ce4182081c9bb0f2213344ed84cb0c1a3c0431c81031f0e064477e8e890989040e163843b0fde1fb434a81028567087c21d89bb1f66274406985710566419c4d9876303223bf416a477b8b6211c23b1c37b09d60d1c37687610b661d8a159cfb313a215c406989bb06f6087c21d84eb1e0218ec31c82b313661d8c0c884c5098e116c1f489d5083616e47fc476386f60d1c378872503da10740a2814b077e125c4ea42b39e0218f431d904b13310a261488ec4832f1974275821509a6065c47e88cf06f6064c3068f89086a238414488b50ae60acc3bd88c3068e1bc437686af0ec206fc2d987628ef70854275832310ea04c40df86a90d561d6c3a685b30a0a1274475815d1d590ace0c9837b042a13ac780863b0566230c1a386f10dda1abc3b081bf0ec716e409888eb10ea1b7e0a98eac8567064c10a82b30d5206fc0978131206e21d2159c1931f0d0a262168f8f07d20fc414388f306920a2425a4197832e0aca2d3c321148d0ace560860d0326134c10a865d1f0e1aa43c781bf0c3a04bc2d287a508e90a2637986f0832f134c32e843b1e323e243a587511e0e1d043b88197209e2ab41448df9085a1c741588a5c85130fa41f8877b1571065e2698f190e9a1aac3a786a50cba10ec7c48215142a169c1cd84d31e321d343b5865d08763e24831860b1572136c7148623054a0b946c240ad851202b44e389e5111a0b1c4d49055111a279416389a91332087c219865d09d60dec3068791099613344ed819706160cb419089131366051c22089d101a615c436f8509093a275422d8473056611c236fc74f0e961b94375882505ea0d143228247050e0aea0cbc60d1352223410f89e5086619741cd8f010c7618e431e8eb1032e1b7c82589d1136615c4412874b0eda1e3c28484f50c1a0dec3f8865d09d6186c2c085a50ab611c422d89d50b7212743b089130dda022c0c682010ec520963758721068e106c0c883e9098d02b6219865d042a134c8038f890e9a1aac05688db119e208e10a836f07420e6c451832d064221d409881bf032a23cc0ef84db1d1902b62198215200e1d34355874f0d4a19742698f89051202b45718ac103cb0dbc1cd830b148e0cb4190898103ca2a6a056c289042a134c21990070e9a1aac3a786a50cba3e2416380ad154e288c534828f0c122a3434b830b01ff0c9c4ae8131037e070c0f180fe8d2f093c15d82b90c92181a304c65d09a63e2455382f31f1618143058adb035a136c7e840ad89a6085421990070e9a1aac3a786a5015a16ae163836f0736400c18589f9065a0c8449d81e514a902b62198215200e1d34355874f0d4a19742698f89142a02b42d3c30b065a0c844a88a8703cb04c40a381c301ff03dc0b640ad886619742698f89058e297450a8823104a0854803874d0ed6169c35581e50ea21dc434b874b0e423c0407f80ad20c618b4304860b1572065c55686230b0216ac805506389a63e2a07fc1c301fe04bc098806b20c507960f280f30381065e26d863d0c7203b41f882bf086213041298251032d402e20e841b0a76402c1f7506383162542825c24f057e181e10083088513181c4e389e5111a412c26584cd13b60a241d0839b20c6419e1908998a0c7418c4dd906583be))) (q (q (ReplayFast.packedGroup 6 0x402a5d1c3d500ba0f9a5b9cb550bc52dbe0b2807096d70b1c1254b598a6e00ec1de4b558dfe1e225a8c5650bf12d2e1de8b479e1e01c2592d0b7164a2d2c1c18385151a0b542cc82a917722dcc1768ba2964b426485b8b6f21b20e9c84b8b77053a0a9c5a88b4716b2421413a8277164a2dac5aa804d077614f4157870321b71b141254b4785ce2d1a86cc2a716c12dbe5dc82a716dd42de86c85370a6a42da86cd07b21b142661c183852131436684b8b8305de42da86bc04d00e1435638690d38d861d52868c093095a0fba867c5dd0abd43360168e9e8ecf1d9c38583b480534334017802916c1433659b803516491c6e38d83ec92630b1c1648930a1730e0c1c390c696ef42e45bb50cb8b2e14aa61bc09101262f8c8588c36a19300bc1de8f0f00dd431e14b82aaa18b00ec29b8ee48d7315b435c8f2aa12342443b350c382923f44860ced502e142fe0278070a17b18042d8508f82c2423a85dd059212942e61c18385070e0b5416985250036099a85bc383070a426462350b5812202c2859c6c31d3d42c61c18387215f029c14b50ada0261572855c56d07d942a61348512a01b403437350a789422bea852c49d161d428e24f84a111cd42864758875093a23e2776ceed1d3d427e1c283810669427627880db03d9426e1c28387210f155c033826697af024c05a4bc3811e02d25cbc12d0b460b6a5bbd09716ee2f0c8438b9707060e041bb82a3212e07d40fe84e703ad2f0e5e18383070a0bb45eb90998b320b5284bc383070a2a3284ac0910169424e1b489e6a1231c2c1de508f8ba20ce2846c53b009e0f1a845c53b1e7d4226045818ca10f0e0c1c282d5151a16645bb82ef17ad42161c1838505a600541225083870a0e1c02d825e891b127c246508186d21e1283fc37b0c1a1d6a556c1f303f62ab283ec6e10de941ee01d8ee4a0f3119424c50198b42406217bc5b706220bda83bc60d0c3d41d66878e2d05de3552144c0251ed60a22839c63b092d41c60f98ec0a0df0db455447a1899a182c32e8215200e0db43d0506d845a0e6a835c04d005e01c478783b68d4316d40a48663043605c435086a50d4e1ccc3a78787091e14242f383bf0866156c1f148238cba208a834c66d0bf9037e06e80df0049415e271866d20ad419e0c9860d068d418632e84cd0a0d415e114850e889b08cc226505589a60702246c1490b6a1232828c6e50ddd413e3768760a09714dc1de50479ec2188a817c66f1e0118261b286089f5308540ca84cf1f521412095c31702550bee18b81470b6e0bea810c5710eb5402e0ae84989fdf086c7f75003899a2452800c60b0ec53fe610d81749fa316d42f1412b828e3f42093c12b024e082a7fbca13149240044cb4fd18cc6086c2508fee9f9b08641b4865f06320e3a7e1c3830342082a577c1a106ad23ce577843711e53dee4c284cd12ed053e111814f1ef52bd62738fed033a0092470c8e1162e23f421b8af491c3238421d843915e1238647c843511c13ed62bd80ed085d3e260cf8f8781ce3ed2393c14b0e4d3cf682883bc9dbf0c344614ebd8eb64082080cebd02013b0e0a585b903da1b9c17c425981d2096415f4699826e04fc01240f588b61252079c19306f6084407a81bd01e603dc34c86a502d903d635686a90d4a19fc07a816c849b01341264e8d88c611ca3f6c57b0fd93a260f1816c9cb304c410781be9c53182c30f4ab9858e26a245ac6a70dcd040e45a81be815b02b40818ab915c5378e16c8edf0b46131255cc4e716262ae2391c7230ea12c4e06683731e8d2ae627388db15722b7c565c4470a1906760ce813903ad2ae60668aa709ce1e442668adb03463bf40eb813905b12ab606681d4883715c40a5841a951b04841694a8782ba125a51ec153092d208e28287a19ec21872081cff70205106e277837b0b720be40ccc6e90ef9040e27381990836040a3b1c65d1f85040e08184e706ea03340ed819d11460c84169419989ce06643b181031046106c3d049d59ed60afa3d0c10309ce0dd406681db033a1e841694823899a208a378c6f108b6190c26244c387660ec4261482389ce106c2738375019a07740ed813903460b4c1908a3c8fdb03b415f476389ce1d8c1ba8de313aa2a3406681dd02720b4a3d0c32114851d8e2738375019a3d1c0ed81a3150e3e2a39ac0cd03b906660cc898110b6053c09e8189065a291a0a7c4e703f2053c0a68fb71fda3b0a20dc371208d066658b865d03321334589841b0c720792393c5b905f11bc622d84c3092a0fd475d441b8346087c2738fb9098e131457a83e9089e116c21b80d3160e052424e85090e9e1d2c39a8721091a18cc20d4199833207961ba83a083332c5c31d821f0cba216c273838102060e5c72c849d160e06640c881f90346068424a849716262a1c22783c909662bd43a0843703b31d2c283419989ce076c7f681d9017a3aec09c87a1092e0184012410386ea0e6a056c0ad0332271c08189e0833302b40cc88f90206236a0ccc0ad03ca066456f82b3888e0aca03fc3f50356131a03bc077031a062c09f8eb880ef01dc03f8eb91e7a0092351c01b02850ace270850c83330acc22381988d2b1a8c0de46718d661c9a0ccc2b30ce2132c2688b0f0d2a18540d681988d2b0acc219865b04222af40c9860d0d2a1104578857115591a562198a8d1532) (ReplayFast.packedGroup 6 0xfda244c12108ef166416c441989ea13e41fd8c5d07ee31140478035076e1c3434980b1082b03ec60041b3825e11d2028c05118d103662448487082e1054777405188ee139c33d84cb021a2c8c31f84e90c96014437d85f90c1603640d9865d0936244c3ec8195042a0db41248c6308ea120423f812f037e1aa43a0867f0eb6106425a424989ee13d478841b380a231c4325863f0bf213cc4b04051988a11dc33d84cb021a2c8c27984f709d213d427c85a508de11a45c98c63022a11f4240847f18a23db45ea869d0e021c0c38486c50e7a0db4028896312ea12a430586591e8a1e543c787830eb617842ba854106220922028c47700a20ffc62b4051842a19ec32e84f909ee3db45ea823b022a311401c83a708ee132c59184e90fba2db404981b30cea014433f878f0c451f7620484768d3b00e4099869d0e121c0206cc4f309f21f7206bc0d701b219d249ac7830bcd1f764b1849b12cd1bee27984f512ea043431f864b18d217e4506467b88ee100c62e8409041213cc0fb84f912d225fc21b811110ed11de37d84770cf51bee2798c6d09ea24340fb81ff019a075a2fdc2c90df511de63684f309ea24343ee8375126a0dcc1ac84770b4a17ec185864f04120a7c6008ec5128e24dc162897a928f197c266874912961bdc306876b0c3524d627984f512b213344ab47dd98da13cc27a890d0c8e18fc0fb81ff185e076c150836306d20e841ab89468fb73ff430d447798da2a3c23b8b930fb613cc27a890d0bf60dcc14f8a8d05fa2fb4327820909e62f541608935099a1f7449b493589ea24d43eec2af18011f6e23b8b930cf731b427984f5121a2a3c0e78b6d0362043427c89790fb61f744b4813915462edc0198a2718c611442568c5715620b6429283f7011e00640538f1517da314484a83c10cf52ac663684f309ea24341b98a8e95470a94547cc6d09e613d448681f703fe03340ed4477825e11dc513c4f709ea43da506c49b12ed23ae8358b428bf718fc32588eb0bf631c463684f309ea25847bd85a9182e18fc0fb831b1e02257a4b0c97f0b5225f2486c90d12c225d4269897892c3133c268897e91d718fc32588e58b3242f239dcf01127d162e87c8bb683330a9c5db410d89e613dc27a810d12d625b40cc8c6d099a25ca0cccc4509ee04340cc8c170c7e192c634860112e2176c638846f08d22e4c63181150e021c0c39684570b1616c2086c73b0806043239dc1990e7608140fb81888e7731b410284f703ee13d409e873b031a2394267808b145d239604589908e77305c31f84f309ee07dc325860116060c6c7808ad0821b317487a84f709f243fc8808aeb021a10dc47443498e761c120ccc96109e613dc0cc8b0118022d9c62e88e515a60d2422488e8869313dc27a8afd0c9e08241618a7114663b1415f8fd3049e0ccc143824715662a4458382f70336183c1ad86e30dda0d22472c4f309ee2c0431f81f706620e841b781e5160e0d6455989d30cc6065c584410d841207dc219810c8df719a42b8821d08721bec1c9468f9f22161a0cccb230c7e07dc6008a8f03320cb41d0836f03ca0d6433384f709f2289c5068991146e10d40cb419998022c8c10484f703ee066446f88e5113519ee347867a91cb031c043810a91bf0b2450d4199951e199c327820909ee13a427a84f906660c9c55888df058e0b245308ac7159e2b5454482bf1fa615c42db824703322a8a46fc4f711be0b1446948df8c9e082427b84e909ea13e446f88e5115a22ec4758571057e3f4c2db82471192066617b860f03312a3e10484f309ee2a3c56882c91462239c558c0c71fb52a3e27c84f309ee2ba42b884f515f618fc0fb84e906460cc41d0836f151e2c0c1ac8ab10b6e1984827c60f209e3bda5b3c4f909ee2bac10481f7086610dc5b3811111d1440610484f703ee13e421a843b021a237a87fc20909e613dc0fb84f915d22c0421c88e7021b021c08650f598ba13cc27b84f916ce2ba4580843911ce021c1f34b6798ba2d9c7cfc40918d92d9e27e8c6892c313dc4b089208df73e7c37d4961980213dc279896d09f2258432782090c7e07dc4b784350cce43d45b68b67168609bc15f8933058a25541d0836f06ea0d644a4890b032e25ca87ac4f909ee2584279896d12de10d462e84f512d610140668c6d099e242a5b3c0ab041213dc0fb806b021603dc4374b57844219ac30584cd06d24204593cffd0c391d9e5b6852f16ce43fc3b385dd16b644041de87030e1a1b143618b2721e92d4e22483de964f144c8548275053a2d5c5a78b2716a614f402682af0495440601d802f169a2c9c75fc2750a251d9e5b6852f0ece3afa87fcb6716da14bc5a48039077a1c1433c90ff16e2175c75f50ff96922db487d85d1007214bc1de87050cf23afa87ec2fd066943ee2cc85b0a1f3048479a50f787663c425b5c55d16d601ba87ace9f16992d965b28f6d169d3afe29784f709f2422c5b28f6d1d7e2d3a879c52f20f543c632e8622a1df18540d68356a1db0dac1b28946a1d708b41988f009383132c26684c51381400e7b185e2921b2434801890ea1d30c9c18450cf8a5e433a851d0a32141439e02a824aa1cb153484250e381f602c2870c6ed068d437e22b800b078d437607b90d9812602c285bc53d009a092a842c2fd04c9093629e824ca0170bf416b4bb98b9a)) (q (ReplayFast.packedGroup 6 0xffc0288a0d0b4e1c3434990b501f62e7c07d82a5016a2fd40dd8bfe941b02ac0fb81ff175231041528c1d03b606ec50680fb17f128360558051041207dc5fc81110afe222a3cdc53d0a7625823acd04d1e7d1b3e026879a8d730bc436e86ee815f00cc02885310d721c341de80ae8d7300cc86980508a47060c0a140af815e2fe20ccd0ad1d3d02be01980510a62001427a84f907561b04348870b07f60fdc1de808f21c630ea003c1b1016900160cc8a0d000a014423780330a6202bc00343ab80661d52003c0330a62275c6248c3f0bae405474f4005833228342358051075600140038035187230f45d489d7054a30742378c49187e14b42c685d7053a2f942b686b90a461de41b185ac87570664506805115d214b423580ab0c8e08240ff8aa9187230f45d48bf913ae0eac2c68047054a0a74054835717ca08f42b687590d9e044c0908e9905a60abc1228255178d2aa6028852d15d62aa4028852d175a024c20183bd159e2eba554c0510a5a193c32382090c7e07dc0ff82a5053a0e84762835715fa0ef4554870d0d26100c05880fb18492c8e207810c9553014429683bd0e1a1a4c5544afd812602445f34aa9816202d41b08aa906d6296655282c714b12aa61b0836715512bae5fd8b9f01260a941de8bf50e061c343988693016a0a745ed83611e552ba6506819915d211bc6014ae983322834574846f18b12ba6574846f18912ba604980510a5e11bc2018c5f077a2b3e07d905a958f03dc82e4ab18ada1aea551c53d0a762a3e5cc8f6d175528365c2803500a214bc1de81990e0a19e45068403171615742bf8b7c941b13dc27c853d0a762de47b68b8693bb147c28d90de93af13dc27c853d0a7625e65e38f6d18691bee7b683e48333066437d496189ee13e45e88f6d18991c7e87b84708da713dc27c8bd91eda314a236c4f709f23db45e983d9009a2d02120c035016a1a4c790419980a206645c88b8901262e142978035077a1c3434986c3016a06ec5c082a50eaa2dd20ccc05108da06644b0824118aa275c620424180a211b40cc896103fe191c3698c390a5e00d41de870d0d8612241ab82a504822eb2369c56d13ae30f4868871f0da625e24ebc56d0a5e00d41de87030e6225e64bc84889383048416c497986823ce24b0cbe517ce2fa45f5852f006a0ef438187050e1e19e4868851b0b3211562d885d11e7d06660288199053a2ea45da8bad0a5e00d41de80930e1a1a4c2cc812105b20d345d28419837602d20ccc051053e11b405586470c7e13cc0fb81ff09ea076c0cc8c3d1872310460e84ad0376275c4ee83a106d227020ccc0330a6202be1de803321a901466228051218a2eda028c05112c202bc5c98c6902ce059460b8969168502be20c8c4503322db401a80af00a211b42378c6318da31a41db87030e1a1c2439686930e8e02d426a800d093a11524b0c05102c206c44b090f9172525860988050883302bc028896118da11bc5c98131083125a613a8f98883331140cc8b6d006a10644b3c3b70e1a1a4c5eb4961988a06645b6803508320edc3868693012602bc2568c6308da2e4c4abc1b90169106620c8c56928f06e484a419998d23e7c028816103320f1402188f38242050a20ac4f709ea251a0ccc051082a12740cc87090e8e132c27b84f5036213544798947a1ee11ca479c0af08da318c256840118ad10560cc87030e5a1c3c05783c508da318c2008c57095a1154229800d0a3e0fba0cccc45076e00ec0cc43c589ea132c23984f721ed043602a8545078902be62280af00722e4c01a8b6d18e218fc32585f911e6305c170810d082923ce0178b4300762edc01a8b6d00a2058431f81f704ea0a8c1d0833e815f251c22781b3015d162e10d86630a0a13fe7b185e6815f02bc63885a900a213cc27b8c69093e128458240af98e2251c2c688f30a660ef438487790e1a1a4c2d68957015d1056028816105ca162a057cc6d0c16014431f84f30c96100c0578c5d041e06541b681bf18d217e435787970c3e196c27f8b16815f102420183ff16da317462b8093082a02ba4abc4f509f212b42688c5708020fdc5e18b6c928f13dc27a8946929712842d48b0491e7014431f84f309ee192c27a8c690bf223cc8528afe91e713cc27b84f5093e429a475c1490436127432e8f810a09092602e8f14821b073c6174051988a31a41248b6d09ee13d402890f7081211ca028c8f300a2043410284f70c9613e42368c6308fa31447b68bd51d560c240c188ea91e709245b687dd1f3d092612484f709ea23cc4a3d0f718c523ce02888f3021a081427b864b09f240f4634847d18a23db4755859906120cac2d848f3988a11bc5c980310832315c028810d040a07dc2348c6318d206240c3811508fa314402e83b71e2a1c0c38685250e621a7c2d88133066206c40db8c2f06ee0a7c1a08f2b17d909263ee824918d9114620183e684930924638841918ae024c028810d0c7e13cc32584f509f204fc2358c4518c631a42fc80350a660ef4381894708a2252c587840307ce021c4798c5c929713cc27a85a909362c424a3c4f909ee043423e8c511eda2f5411d841918ae0eac0288675009a2d0c0458183048a305c1728bb6849311d47ad82488fbb132c37dca2708e1106627c84f508322db404ec09d07ed1a763488ee28cf713d427c8541814e) (ReplayFast.packedGroup 6 0xbec83e838e9bfb1c0c33b83c6968f00bc5cd804d168d31ee273847898e304c4636cf810a1131a600190590769318e0b881e30379317e08e814298bb03dc8644c5981c615f262bcf691df61d22628c66b201e1d22626c2311e01312e01a89358a7a2fea27fc4ff0a1102ce0598508816f16dc2f340b38e9e16dc49a4003816e000c0594c459ec6142261dc0e1057130be3a887710b01309657285a915c5305e15b857c959f00bc02690b7159e01ba600c22503a9157629e855c96d72e7c02687030e1a1c1436286890cf22daa5fdc52f1e792fb624f90c297d313bc7614be784363dfa5f2c5291e152e4e2e28b9297b713348004bd7842a41525eac6691f5d065e1b1819697a7420c7a94bd18a8e14aa551c2151545040610f81008cfb133c33e4455893611525e7c53d219d2f3601a83bc97970dfc84e4bc989ce3fb25a7c21f1fad05660ac8b4e978705448744bc18b8a41e25dfc36520cd2ef61099008976f085480344df89be3ee23c5c2310f151d26335874893af110c4eb4baf825e023a000c00117a92eb60f781fb02212e7e29783b8973714cc1de4b938a523aec01283d1092d2e461f980e708552a1e2e68a8683cb089c0f24b6d89ba2db25c5c5b705f11076283872308392db622d8b6783461312030c06104152d3e12a830896872d0c5a780f901fa330a5a7cc7b01f632325a1cdfd194603dc66f4b3b84f23e62575d01905b12ac627c80e304152a8e26785048fa31f442954631893618c2547c4eb09de2c0a4eec217043623e24ebc4d92075040616380d10876040478c497981a610e42b8841c92c308d47fa49478cde43aa397c44501c6162611885888e23272c21a89d28cfb065433e469b842a06fa33ec215038118c63318fd088ab198c10d902b091902762ad80af01360efc2ad809d07bd06ce25986310cfd027620181b30b2e0274297803908aa0ef21fec59708cd027604d83bf0ab60f941fe80010d0202745d443fd8ab602ba1fcc2991d8904ce399877e800300045e84009893a04ca000c4f709ea43dc5e3852f0136012c5e7847d00121cbc33e87110e120f1c00083bc8013026c5e783bf0ab60f7c0048b4f000a04bc20184728013026c1df855b07be11f45e3852f07f22f2c02583b50e0619dc38783c713ba00241f784ad080a2f4a1fcc09b077e156c1fe83f907bd0ff62ad809b077e0ff45a7869b00090ff61fe83de8d372f4c33d8bbd01360efc2ad8bc707be14bc01c83bd07fa1c345a78693128d0276329820905de0ba4171869b17b230c460c805b04de0bf4842852501391a6e17182e9178e3074603826f0b32193c104805b05fa097c16a83bb869a3b1204dc09b144e2d9a0d9c12f08e5026e0d9859901362cec34283a7077611563828679009611520d9c44f0ab61a6c3aa81b3011d1e6e21a87a08eab13dc27c8a8e8d37289c5b383ad01362cec016868521aa0eea342c4f709f225e211cc02d0ea9026e04d8239175614c483d8c348473026c34d409d85aa0d3415e409b89ee13e47b683d9179a026c2bf8bbe813713e427b8f6d178e156c04d8aa90a5e00e41de87050cf2012c2ae409b8136156c09780ae81371a14293804b09ee13e42ad86d30a5a25843cd8f6d00ba2f1c04e812f0135027627b84f51e2211d204dc3a7000a023c5548b43173200fc090809d047200ec0128bcb077a026c3818ab11779258627b84f50b1a3c445b3479b8d362eac5e486d30d0a14942ad879b0d362eac17786d28f372aa41728b6505fa3aca34dc68117911a161248bc90d0a1a6c5b28249009614c461a803b12c2177479e46858d022eaa025c55b0a7214f429d804b16760924342808f1546145483d89d68d3709245c546858a7a14ec0258b3b0a722f24342868115451a161718b6d16c91a061358f988a3b119c23a404b80d614ec29e853909ee13e42ad804b16ca2e4436985990df608143258bc906123c5400d82d68097289c340812f08ea1e6c03581f7040a1a0409781870a7a14ec5138b67022a059429c85990a3a0ba455182a706b200ac09781f703fe2d0c0ea81b7120604cc134869b17921a14025451d8a7a14ec34085390a3a193c1048bc918420bf416b82d500360d3476282668a3b1e6c0b2802b0a3a14e402586890e1a2baa340c55b011e2a8c016851d15d614543404b918ab60b94173808f15452e2e5e48b6d84de016c8424b6789ee13e45e78f6d1895012e78a804b00e12cee27b84f916763db45964b6589ee13e46048f6d17812d0e27b84f916c92bf620383e695d70eec4eb4ae9805a013477680708ecf02bc5138767081211c2567c6c50d052a8e27b84f91545044e11e82af022502be00280af080e00140578aa909ee13e41ef83e7075e3db402e80430c8e08140ff864b0242122475580250612026c0c18357039e050a04ec4f509f20272554c08f16ea01448798b84941b2e8c1ef4767800a02ba082c21f0209169e18c841982e23e541c740af8ece2d8a047c005011e0a9c5b1408f854e1d9a002c05109ea13e4002867b015e0ffc1fd83f7011e2aa45068b9b17d62f9415285a708322f82554c0ab00a2082427981f703fe13d401a8ba9188230ec5fc8111054a03ec2bf88f111ee076c267888a941b13d427c83f7011e0fec1ff8051141a2ebc62d8c3b054a169c61284198e1a1a4c20c4a0d89ea13e41fb808f07f6)))) (q (q (ReplayFast.packedGroup 6 0x25724aacad50132460424d8955058a24ca04cc4a1093e026256ad17312ba127456a51978a9e0f528cac449021d462e8ba918aa327038c21551858cc6199456e4733962e26044f29147163912362da873309191b3e29b86ce9eff19947bf4fdba30a3f6a037c06f005a00ac6795185863646127c0c6651f014646031916ca31f16d42db8a90a31b088410a821b1211462e572836d1389462600f82d8a30f2b7410d895aa30b0c644aec95d1301095600c801104aa0554034518395ca27141b28aa492bb2574162893aa30325ec4ac82c5126d45fe0ac8be48c4f44943134e959d2a20d418e87cc937b0d6c1b38369137945f60988102a2f7256410789c2a2c7052420c50318b32458a56aca73058a2b5204cc09914dd043e063810e83870d9c8a79031038545de0909176a2f3151c2a88280a2ef45dc06f41bd84260d9c8a79031037940ce10983672066453a8bbc52905ad45d684982c506ce0da44d5509386ce424a8b6c6510c8a193c31e916ca2e72c5c56f82c514f5026658082c515a1025e04c8097041545c6008801301dd0bde17b8508a2df237483f88c6a2db1554133516b899a298a8b4c49b1265459e23984790b2e16c28b2c3b308e1458e89084749f730ecc7dc5161859a0ce28a1c1f122853ad675a9076a20304c410786590b524402527ca57149e452630584d1032a45222f1c5a90cc6178a8aec87f10fa18342db915c9dfb06b477e479f899e06543cf515f828e16dc10d85a91e4203f476a515d9e2a1d728adcfb90929430610790c09dfb136c77e51598c7a3bd23b6c76d0b0144ae26e912aa2af11643968682a2ab126c893896e9ec70c5c7b14f15828e3c528a9c7cd062e204a8a8c43307cd3d2e0428151064e3d2a8a7c21306ce0e3a8a6c21f086e1422833c31b20cd1b660a382f1068a1b628a5c5250af945260df86b18d623d12880c1470b6e44028a3c65d0262134c81d50c1826243028a2c0c509ce043c0888bad033a075c01f80dea287080408850498c8a116c5dc84c10a9e0fc42be4b73863e3f342d48b729ec7086c87f8f63209103ce1b080f2a2833d8c87f50498942198c82443438cb2450217bc74f0e961b9437582f7055e0d0a8a0c215226d22d60988171116a2e2a89fc3f10981433e250821b028e198479081310afe433c0b8513d832a441c714513b8086050a89cc4e703b9420e0ae9082a26f0db489b503b841e14143a7874d0d4a1aac81d8170a26f134c2d485e38bc61412841cf59210544d683f860d06ca1e3c30e51338a8e159a081cbbf06ca064c08151318792445a897c5770a552d4631e864916a144b637c86dd05e144ae2308b668833086420c51298c7a3f3a638c14704360c3c638441982620d9c20c512788ba1252892c3b3075e1242891c5af0a5544861d985a30a5529a61908a69049e1dca88fc63d0c9244762b28600a0930bec0959049016d446e18a80b68e671ccc3bf85e6a233168c23a46279d76125a2f4c45d1e5d17962f486270bc9445e22e8490a22b117476e511388ba11c2888c08b0509443e10a8880a21b1e3c7a245e38e9e1d343c1876b0bc618ac7a2510b94fa2a0c7908a56a213182c0ca861d220f1ac40df4fd782923f5a81fd03f20ed43562d490d4a20b1b9417c47a38cb23f341b485a90f45440e26984cd11022db446a5101a182178a827c4ed209d3c160988f04a1ff12843318508868b1b8437582f5055e0d120b7c13106da2edc269874f0e9a1a94355816f21eb078c34d4f0586da3c12878d03f21e143ae33185a9208f134c5db836d208d3fae7f5812aa1d301ac14050e7843614243a686ab026231b45f381e301ee06f2827c37d209d33de67b8506a1c7086c10b889ea1bf1004215469583261a5286dc49d146942de0c98149216d435630d862b0bc541360988be68d931b2482650d3828e19840958ff90afe433e3538787016d3ba6043892682eb3ba40ba4c5789a60dac62b4fcf888e3f3a861c14717153e963358fa50e9142f633182faa16f04c434a50ad8b6a123a17dc21b05f5429e33385088a07199c2814695841e1a540b8500d849e0ce217dc2fb09424032852c353041542762db83170bcd42163338c2f0a11420e543907d879215f207fc19301fe05c23d1c7a30ded41e621a812aa0cf0d9c62b4ed58942198c0ba8ed50bc5418e0ae8308a0bb436c35e5055a0f639b2826c54521cd40f6109836b0f091a76119844b02210786019869d216905de019869d000505ce0bb81e102e540ee0f181be9e0b134c5db8f05038540ae32e8196a01f3db478682b89e3b2c5c4c08b07893a2c1a62ccf1d18b1402618888b8a00f021c3c650038cca3f5a800d001063a0c44433500191860c3c43a4ff59fea0c7418889429feb2a6c18789809fdb228444c8fe7886a227a7edc95b063a2b8a62ccc5902213f5e10c8fe69f73117c0124faf80ce098a039cf0f00e53e7e22383e69f2b1b6c3714e998cca086474c4f8184323dfe1c78b550bcd3dee0a4814715213da62d490030a1102b60568b1c9ea73c844d846ad8dba1ab279ec8c11e43086c25081470cc63c8279cc4db08b611c2790c5090e9e3c563728b8a9e2319642d485e29e1703ec65b4eef8b6e051c7774eed996603dc64047158cc6086c25085088d8f1a2485f424b8d8e092a364c6c90e2a3bc2771c22118a13b0e30690629d33) (q (ReplayFast.packedGroup 6 0x45cc498821b02b2128433180ab10d61062529c28504fe016c8b641bd85920b0c0de89a6949b29341648a52984b198c4d09137117123a68ba8c50883310644748881226e237217dc6631fd60bea0acd1730c7a05647ef8a7e82b345cc4c080cd1e5e056410d84fb015618f4539830b073a0dbc6124a73871245cc324873294d725741638a728e67086c27d8a6b163a27941b68f05015a1ccc47081f11d5a25720acc0cd22e63cbc10d84fb015618f47bd839d06de05627bdd17301560c2c44687c1043613ec480836d1e0a451c4708f4da26222ea797d17314fd1ac63318edf1222253c4c1819309a618343588bd69dbf0b1c21d8905125e065c49e4c2594d62b0458e89e5233645f2535c2c7087626a47828a8282e30b1c52a406f82e201bc31e88db85520e722c8cedd1175056647e88f9111a233c48091990cce1822037c1710a8e156c8b9864914fe01bc2c88311063a0c6c4988a4d02b229ac46d873694d729fc18d8e93063a24c41888a4d0cc6087c7978edf14d6234c2da849b0a121d3c3c18c250bbd3cbe10f831d126215bc53588d3093612ba535c6490f2516468b9817114d6164278ec36d1c1d29ae0458e930a8e0a9c13e857d225e3c7453582669e3b0f3422090de9dbf10dc5648a6b225d13fe33185b5093613fa6cfc49b1fe212422c8d17314fe01bc89489311d26151c2ad87370afa12842c8406fa2e63a4c0b8864900de27140ac8d9e8f274484797406fa2e629fc0b885470ab618f40378f831d26192439b857d225e1b7c06688d3093619243c9815914d53a3e8a78e1f858a21ea037c1710c9201bc0ac91731d26367e5358bd080df45cc0b88a7f126201bc608d1290e6d01be2a3855b05420a9c037857c94d702fc0658be491b719245e18151045e09cc0c6486b94d6236c18e886a94d70c6418d8874949b293454549c5938a402446d49c586363b7a4d0c9c5058e268245ccae5058e29aa037ce8f094215bc3248c1100de22b46de8ead0792464470f8d9f055e1b22453c8b9114e2302747c31f062e22e2526c2c7149936fe32e841c99370ba46904c6386d20d9c4474c5798ae12342484c578cc613ac45685b50bce3e048b7877e816746b4059843b12220d0c4c14b0795120b1c5834a8995122692532c2c714f626a45328a5495bb199433088d894a70b0c52948a7858a229a547c20f0262318a544ca51220229f253cca7b058e2c5a537c8fb10e222fc880888894cb199c63848e9916e0b1462b888a82e303340b848b7916e0b1447f48b392c210140c748ab8b523c720b8d12902e1106645588b310f619a40dec1310832078c0de4695858a198444090c10bcd05c613b827104f60c2c2a3855b015645cc322863d0ade192415482a10afa05c4190832d074208340f781f106ae3ab434a895d11760b1c47491ad22d22602474d1a5234e29ba45dd0a3214246b424d886e8d2b1a5445d91ad130202cc25780fd1222253c1b08c9a917723a45328a6f058e2c047bd89df157613bc45d4a6f94de269452d84ef029222ea532c4eb095e12347bd89d311762aca474ca8f11d20b1c2578a7a91d33dec4f28ac1117704c407946958d2a21a4432886106c236fa34ac6951176222446588e706c242da45dca6111760dfc03748bb917623a4867888494c322cc43d90cf114d1a56461888d119e051c09883610d2905c62a3857d22e6192453f873702e2126c25089310dbe234e24888ad91a622b20b8c5470afa0aa413b827b0616156c324817112620c9c36f8a890f2603f421d918b19351e4e538866323621e2437f918f058a22041a188dc8e6f299456e41719d26151c2be855b02e216462469131092112be21d90848923298416382c315a51236331821b0f2616d407e91410bcd05c62a3857d0ab615bc3248a7106fe01bc46983c922421242037c663043613ac3c985b5029212342f387870efe1d4c39b86a70eb614142478171095e1644027812f022a455c0374a71915621ec62b88b694cb29e41648a6494c329841648a7095bb46ac47b48d391a60b144744a7995ba0b0c53c4a7fa3523a3c57182c314fd3a3e7478f4ca35346a447e40b38cc602cc10f85090e9e1e0c05b91af92860b1c49640b38cc621844338215016526064c0893b058e21d2498d1af126221ac1628864a31f23648a7888a94cb0b1c5324a898cc646cc10f85090e9e1e0c2f380b70b6a463c1648a88a367198c8d887870ea61424887c221221d46c62f380b70b6a22ea8d7c95b10e60b0c49c51ad926e25ec16388708a3b136c28e51ab91620b1446b51a99d1e236a898c649226244ba8d3c49d14e54696250849f14dd428e0b090a2a347048c23851a1879a01a26dfcdbf055e369286fc05f21bd467e47e919d911623fc88088c0a3372c5c58e84d313c9466647c890109a6223253ac8ef161a0b1c53a51879c5a343c1768e08817702ec8a15185a2a60c543e55181906a0c4c40d51738112465281fc34315ed3c8e269903e9e3b04c430686d8868b18341a2877e960f277c58c9101152d2b5614980a8955f19a41c7426b84ea09ac1844a67a30a2b745339187154a2b9456984eb0a120dfc30685b51e4525ce332838e92df0d7455742f5828e0bd24aecf1d12aa25bc4bd49558942127c5804949893625cc4a48197121502664aa895d013246044b7c49b12dd25764aa9173160e) (ReplayFast.packedGroup 6 0x5bc15a80b300de45cc31e82f712620e7413a86a701f603f421d8c7712220db44c142f7856a05bc05982f7210a18f41d081ef0942198c322829d06ae3c847f882c71ea62a141b090e685ef05bc15a9173114e3c848af843b150105be8b9863d14fe26044ee839d07420c2c0b742b5a2e618f480082b505ee1cdc1d081f10bc90bde15a9173200218f432482fb074207c417b848d10e6218421a8f7b149a21b2246d0010ade12848cf8435095d0bde31e91730166400415a82fb074207c40f7820d0cc61914246886710c2219414e835710d2151c0c9836105ed123679e8f2114e10bee3318931114e298425085b7028e3c8478a86f9231e15fc34a42b5a2e6400431e8a7f130227741d0816f83e205ba059d1730c7a02cc529830b091a0e8410681f102de0bec15a845ba35a192439982c7160e116c4ae47338c922a2422d91a4856b0bec0598a530616123431e83a1041a07c40b786490cc60ad421d8437210a1f5c4888965130644bc8aa9136856b18f41d0820d00de0aac14382b50d4f428448890eb13050ad63318a53061615bc25090ff0e963c1c7f882c701a23d4c15a8131048e43a45f342fb8166294c185848d0c7a0e8410681f102de45cc17d85e58a8e29ba17dc0b314a60c2c246863d074208340f8816f22e615bc17d8547127210d42578f7b10c112be530837f1e090bee0598a530616123431e83a1041a07c40b791730cc6294c185854712720bec797886085f70bec538416fa2e619244c085e514f229cc0b7849d0d4e12bc535416f81f603dc0b746a794f212747568a6a82df29e453289e502de2c722f2c98111fa23e4461888d0cce151c638878911c1151e32488bb149a12be7ac857c891b02cc19c8a52816701bc8b987330c7a156c2a386a7074207c4106839d061615f420685e50efe1e1c25780fd08762574059848d1546274a3c3d1ad160e255416391a4895f15bc257477f8c923ab2257c4ff095e12844ae82c7126512be27f80b3095e3c8454845e58c7a0aac2ad85470d4e0e840f8820d073a0c2c2be8649149a29bc33189390efe02dc2f285a911891dfe33184410f0e1dfc3a986e10a0a132c64c90af081532662658fb1121a430c538cc5110f91cce31e91730ab6151c353839d04f60c2c1c487330af9293675688ba8e67260432484410f1229e439980f701f6320464c82eb21f632923c4c98111fa23e43e0888d12024664333813106da3d3481d46a794fe1cdc498918d0cc6128445383170b6e051c05b87870f121d4c35386ff21fe3fe407e8a710d2a463a453ca4d114d27261b083631391402619c82829fd70db48a44b5586da2afa0e1c13103850c0e142830305012c061af836b10fd05662d48659043a0c6c8408b551fa101be0ac91730c7a3f7c0378f830e6d0566066815891b70ba4696445b9eb23ab42be44198432083c4404159a2e601bc20c8159116646b20acc41908b644a406580bf042e45cc03781590c92236c58082c710aa277c58c895502620db475d914901ea2c32580d1a51016269453e8ebb02620db407a914914e9236e037917302b20c7410b88db13be2c64098836d0cb216a48808bed22922a5c5808b0d09b6412246dc63d058e2a2419088da9f5313648244a8191720b0c540445ba2e601bc0ac912908b523a6107917c88b719248d688f70f7a222447d8661041e04c41b69149063a16a45f68a7511ce02fc065845b1d76125220cc63d22e601bc0decfcf0e6d056653f898102b222cc53c4159911a240447c820f02623c7c1b788cf12c2132c081406f80de05640de82a72221056631e81bd1fbe05640378649061610644748e8f89363a3c24848e9819a3ea431e8fdf043e23a46124419837a01bc20c8fa98866022c1f34419819a106245bc8b711b910660ac91730c7a06f47ef86490832126c4568e8f9ece1b7c2be44198c7a3f7c8878327114e0c2c33185090eae106437f918e883316dc31e8fdf0e9e1d5c3c186ff1e223a3c46e41bd8c7a06f420c88da9f030c74250866302623ea489b903f20762c54265913e9273198c445913711fd106631e81bd03ca056427d864906160c8420c821f201224e421d84371222259405f80cb1fd63e044ae4feb8cc6430249cc63d037a106418583212012087c0f2815909f615bc32490b709363fac49c891112ba034405f80cb0c4e260c1df83c909a636fc4b24feb8c920b1c3e48feb126542de31e821f03ca198c85b8911218344dc4c150b78c7a0794850c2c7120a43ac49e50098c7a07940ac9009210b03f421d8437154626c48af89e69547128410f8663026205cc352874f15461414265821f0cc6128489b813109d640fc54e8b15028e3ec40798ac2a013128410f86631e423fc416389b1226e2a727f8cf210942087c33184fb133a44dc8854f818792189a7bdc2151ef510660de917302b210643d584fb0c923e0445d8feb817e032c3138ebb07a2456a7c0c63d03ca218410a830b1ef7198c797d13710ed1066190830b0c7a07942508a6106fe10648ce863d03ca15bc21a8f058436128433184eb18a2220c43e888f0b6e3c548ae874f0eba141430584cb1f62221a628c21b0942198c89b90cf1189106610d84a106420c2c31e81e50cc63c8443e9137118906f60ac91731262106406681bc954b0d8c55241bd863a086c2508663015606f46124419819a))) (q (q (ReplayFast.packedGroup 6 0x229c53f816f0c920c440ce821f056a309424d86df092105be8b9863d015a3f7c749806f0c9208d40b788b688b7325407b8ccc88ab198c7b443898cc6126c6228630868f0b5c2948eb8868b07e410080a91d710bee0ce917506da26820f1cb8b03c60d1a11ac6450c9e192411181a106e62bbc0ea8293027604d47fd8eb9046a3f0a15ac5a905860b2418d8b57134e0d0c6cf8a76833b2a0416488b881e745cc31e80ad1fbe03cc39b8a7f00de19240b783630c1a067415a878f1e8a132c26688d503463eda15ac63d1fbe03cc33184eb0ade41fc2da85b7115a229c12ac7a51db90676111863d1fbe03cc30683630b52192418d822121021be437b87830ed618c47a288ad099617a40ce82d8846b017c0758bc322960b5a0b7ca7f0b521cdc331910f02de134c1b690f114fe1cdc11a88d90b52126c45681530dbe03d4468879b11a908d626985a906362d5c833849b115a054c07a823511e105be0b7888a81e703cc46641eb893220b20f3ccc701ee32420dec2cd06ed05661b688dc815b02b48ac91730c7a02b40f28931037a085c53f87370942079c5408fdb03d609542f184cd150219142b7815915b22db426f8a67086e2b220acc2c302b229dc5b6849084ab0da455241eba2e618f405681e5126206f439b8a7f00de079c5408fdb22be229c2d48663042e0dcc0f581dd025e2fb4841849083d745cc31e80ad03ca24c40de873714fe079c5408fdb0b5212843318217099614143a7874d0f061dac788862b0c31079e2508663042e18f40f2864505920b1c21d88b921fe1d3c3a687830ed60c742d48f111fa218ac248861916da45aa0dec06f015a45cc31e81e514fe21ac0f3863d03ca22dc49886450ade086c25081eb037a0d641b985e30996133411a8b6d16ce234c62b844f0afe115211ac23511a907ae25085a915ba23645b98b570b6a23c45b688ac837b191431e81e51262128410d81bd114e22dc2d48add03d603cc1b1860d1046132c26681dd025e2fb44568b6d220608d616288ae83d718f40f28e930c8a2bbc14982cb059a07ac2958e8b22f107ae32282cd05962bbc1498649048600940aa852b04d6153c12a84e71d4106f631e81e5037a079e77a8736837b16dc1be88b715ba19142b784eb09423c8478a8b730eba2364305843511aa137c468419784ae14aa056d1730c8a18f405681bd06420e7478083a306b20dbc10681ef0f4a079c0f58981235a198c3588edf01f624444a78197130507ae0f58235056a0b1c4f389b913be16a430684a11046132c26684c513b10ad64d289ab063a12842f184cb099a13144d14235957227920f5c1eb046a04c415a8abb1632040c8a484cb098a29d215ac31d0cc6128487380fb086e3e0211ac2c7063a04c411a8a7d14b616a435c8bbe846b0c7433084a10876439a0f5ca79026207ac5608345163907ae1638667087629740cb8a8283cf16440f3898110c221a443b91ad0b521834269882283cf08d40f381eb11fe05c447b4235911a223c444831d0bc6132c26684c5110d07ae0f38661063a04c40f584cb098a08d447d914911dd08d68a384cf11e907ae81d88fb0206232a0f3c8cf120246648be41bda2e624c40de821714fe02b418e81eb1502462c32c85a903ce2684098914917da2b6482f849083cf196418e82170586269c09881e72292124482f8a7683d724c453f831d042e0b2433082c7117226842d4836d02622fb48a4849120be298a0f3c49f22c506f68b98931083229fc56e80ad116e21ac2d481bd1116462c098914917da23c482f88ac837b16a420c8add0c9205bc098836d22922fb4456815d037a03d446a41bd82de0db40b88737083204c48a482c51f5222ba0b7ce1f110103ce45488c681672c044408365118d02b68b9856f01660d640b7836f037a02b407991af06fa16dc18881e71222253c4c1860d0cb207aa0f3c661058e3b7c482892f127a46b43068bbf12c21bac265910c81e7085c07981e713622a74098817122922a5c17d8a9483cf085c163899d14ae04c4527817105f629420b8c31d0942451a079c56f06fa0c5c2db817101e6279c4dc86590c1a430c37186e50dda1d740f3834681e70c5c10b813101e62b0c8af914915760bec55b40f38262051c18b80f282e316dc18b856f0cc20b1c0b889ab133e457c4d282fb209e268a0b8c2c702e204c42d4831705e23e548614171828e0c5c52f813101e7064c07990c30c5e438437140ad930202b40b88a9a815b085c1c482b5058e27940568ac1163a04c411a8345a336040a15ac147061e29744d48a8302622efc07986ef0c6a44120dec56f200206f415a887310ce218443488770cc20df42db860d03d72efc37786ed0dca1d840f58b8a856b06f480082b5118221f4462820f18a204c445f9149117a0bee26b8960856b06f4800863d056a12847e788fb1196222445588b0856b051c0de85b720020ad443d888f10fe0d1478842b5841e051c45a41bd930222344678901041e04c408184cb12c246620b7c2fb22e624c453f88a701660d6431e816f094206f20b7c217056a05bc45c42fba2e624c44538a7f062e0bec60842f79d6a3ffa059d12901650ad632c85b7062e2dcc88089a082df16dc18b8f7f0ab6051c18b90031d3201ac1239008816718f4059830b073a24fa059c16f056a45cc31e80b30e6e0e840f8845a8167) (ReplayFast.packedGroup 6 0x2742ca4ad189ee40722c8c2c9087216420b7c0e102dd2b3e29b8bcc94b300fc52c4acd803e006416c82d30f4a149476e83d507b210b2557c37d028e1aca3c8c9390f321bfc5578a25112e28243c88a1e959307d41018186896b141c81a84b48b0710ec2c18f1895830d8c0f14ab9949228944cd82c506ba27ec1478a16956f0c942e18600954b0b1c2b98667134610ec3474aa387ee102a550c52f0a663a1a54ec5270acd2a6e06f8110952f3b7475b4a91950e22e445d4a8586360da42d482f08d77170c7e34691a04a0752145c08b0315092e01881b70169001e0039099212e311c1768b82805302ac592400797ee2ddc60d829f17c61aec0038b37009a0aa41528b6100520a2c5d3400797ee306c003829f16ee0aa41528b61174e30dc019824a800f306c62182a9054a2d845d3803307561b043488b61186e0e0c1c0800706ed092e125805507b630ca125cbe316ee092c35dcb77055e2f8a28dc219043a21c21d3ca97176a2a445d7808f00a20e9c219820903ee07fc5ff857f054e04441528b6903ae30ac07d81b7111511b601a83b6874f316c6208a9100a214bc54b8bb5011e00e41de870307f631542368b690a362fac04a83a68a372a5c14d8bb488db310454880510a5e2a5c5da808f00720ef438183fb18aa024c1d3829d17d50e9e6208a97176a2a4404780390a360144025852f074e08f42b686750d7611b45428c4f18de015404e4a95847a024433a4a9198822a5c5da8b3b168200bc1db870d152e2ed41538b6916762d043498a9115292a5e8628c40952b02c485a809317d619ec62a43b9a0b60ee2548c0f717fd2a2623e908c8a37045428d4a858b1a146e5138c608a2b1974878428b8122092e28d85170a2a092c145451b9d3e12fc35e851b0e620a2a25fd05d1d3d12ee25f84bb08e52a0e4938131132d078e188860d0cb216a40f1878f0c35066601b819883c71b8437581e28727134c10a88228357268c77d8392834f06ac0d34a818cde180253cc61114d6131a53bc4e1141d29d6118839a94e713847de4a718c3a3ff44b94a6f866208b41cf41c38632070a535c3b10a551b7e1e486df0c9210a20d3c1a70049299e3368fce94cb03142054a63835a3f82308c6110a552986071842e8b8b15242e2852a8ecb1cf43b24a5f80ba0f7a52ec73d0e252966091802494af134c1b58b4e94a719b47aa4a4f8cce141a526c2211f49283e117850c84cf3a441334a058b92125a395d01905a9166e2cf859b0ca912662e286550b3e1262383c72b0e0d16562ca85930ca927de09c81411ed5277660a8c13041527662df89bf8b7a14aa2f3c5b5093e179a4d8c32b1f8d26ae2e085f8935317041e48ead040210ba1c9c2c90725269e0a4849f215926963378c4c9347199c4d146338cc210ec4d1874f0ea21e0c3b885df0c66161a4d1c21f087614224d0c5c1092d260e4c189f711420b0c510499f8aa619524cecf2d03ad260e4c182c9058a22424c1c9ef058e225a287c66d0a1d04ee09d8135070e3dac105819f1ff526060128f6b00b60afa4b2ca2311460b2452343fd88f20ff423944e589ca08a45654347829a05441a3496186ea3c5a4acc3690cbe2c9c7e6409d813a01424aac22f127b19b47684939927219a416488a5112a02cc83b4939944a2414504865b20ed24be4c38997058a2632488c90506be262a456c3af1159243e4df8aa106ca2b32482c98d144a0d9450448fd86be279a358c2b70d6123d6333865d15c923c64fc82c51445237601583bc8833085c20c48d58b8a449a463c5c5222d230e2ba8fe2918300bc5cd444d8cda113245ec611225517a62e285e89177173483148b98aae3eba45ac1571781036627880d8916313b481c46a189361a82378c4c30de122be26b8f36915b153c29548ab8a8e176c2ee8e049153290c518849f124921fe6c18cdf1b8e18c4741486b87922a1a358c05b0d612196394868c8f3706540c98a0e8f130384085462f8c5e2b7a2c2c6671f2616122f2c5e5143d1e1e493891d058a245a3bfc77f1252126c490477f8942436a3bbc49d14651d763338c2f0a0d15462a88c168e6708847d0441f8a9e107c2be45919f5a1ddc2c846ef812a42aa371c2af159d1ac62a882628d4f281429a85371be91a76509835d132d179652082c513e901ce1dc802f00e51246248918d22f503ce2f280f28d2b0654267869a8c6b330c7008d4b1b6e18c629881e0872719a41c9462f95a2127c4ac462b9bde18668628d4a8bcb461418f91528b2319a42c245839f22160a2a3cdd71c02176470144df8cce3e5a26bc3af07c912be1d783e08923463410c8213121d1236096847488b70a3c0d0837306ad0ad63068193032f441c30f416f818e1a72079d1810fb102b6056835f06d626ea056c9e906ba2b12037c63d015a3e0c31e80ad1fbe01bc8b9816f032e0c9c0a880f30e6e29fc331819d0b52022c87d845b0636296430683630c361e3c76986eb177e268211ac54f20f9065e8b9863d015a3f7c4538a7f01e61cdc1888e930c92022c7478649029e0ad2079d1730c7a02b47ef816f01e622da0b7d1730c7a02b47ef8e930c9205bc5e182cd032d05be8b9863d015a3f7c53f87371d2601bc32488a702de0c4411a848d0afa153c24882b5843e067415a8c248923126c51e8490891b01bc05691730c7a3f7c7498737046a)) (q (ReplayFast.packedGroup 6 0x2e9c519433d96e6337c734852f006a42442ae417d83c62284523809707b210dc07d8a2b079228cc24d8cd91f3243145a040978b9a078c063805d007a02341d782a905422fac4c18381045a41b47b7817d180218e431f809706ae04a401241e38b9a0f6419e838903c630ec1508f8483c70cf41c4823103c629d403e808707b2031c1d78f9908ca0aaa0b8c36d02e111961508111013e037c86382cb0675078e1c4807d010e0cf42e683d907b601ac1ac8231031e0e0415282a9053e0dbc1ba8bad2286044455881e314962914516892b1336198421a84a1063a41320f1c1e3142a262c48d81711421078e07881e308ca27e44c38171122d078e1df83af148624944ca81e3041e0c7406f8a0116ce30dc518446587262664481898f094210d443f43938c1a134c10a89b90ec60abc2bf8dad218a34d21c4c3d9067a063c2e683db08ca3044330838906b20dbc1ba83991122229444f889510f215cc27585a90c1a078c26990eb137205c41c98893226a15fc15788630ba60c8c6d04399858e27ec4fa89ed1d86261a1c4c46518220f6419e818f070201741cc83a1073618fc185860701020c8c39182c713f627d44f5821f087616a4560838921d627b460989871d3616e2391c465067a0e041ec818f18220e641d0863f07360c2c303817d0646020402e83af114a224c56088951d3600940d2820b01de0b441e5852a8c0f017403583bf011a004c01e80410556431c44d90e30c0e0f248b88723113205748524723858e27c44fa843912f21c8c38a489b922e0b1c431439988ca173460883d9067a063c1ed805d00d60efc10681f103ee08b40468013007a0104863889b115218ec1cc830921f6077c24a877f16d2181a454c3bf075e0e7480d830b0c0e0f3c29546078c0e304a44dc3bf0c7a08d41ce8c130616181e5b3889b058e245a232c33d0c0e119461b8edd0b46414c16c48999132224c44f907910c5119602e83af0b9a0cf430383cf08ca023400a905305a51196040822d02a61192348c29f0c7a0aea232c465053e0aec32481df092911961d0863b0c7a125423282888c0f17343f6833d00ba465c1ea82bf057614940f9828f053e0e6c16a832305b20054046433d8b9a0f641ed805d075e0cf43f688a912ca2b94478860716da0a4414782a1053e237c0408183004a1a4461b85a913e60f5429285b11ca615fc72f48df8b9a0cf445488f116da0a7c02e8607061625943f6806b077e0234615803f1782465c15f8aad11bd2db602e86070fda0ebc15c82bb01ca465c61b802501020cfa478c33707b6313c7cc857f1d5e3142454c5cd188a0cf64c188f1010e0cf419f8983010e1e1c1ec83db152222a424f831d16d90cf64c1808707b20f6c3c6833d1f32311c2bf8c519c3243146ad4c4f87b20f6c7cc8eaf188f355470990f31c5531163f6805d075e01f461d80e105220afc01286491736465a46fc41911be226a05dc3af0aa60c2405d8fe48c0f1fb445d919707aa0afc2a98606959b139c20545cd9d6e2e2c45c83d9085a0f2402e85cd159a023400a8f5d1f66310e1ff83fc96d32da460ac2e505ba3972566c3af00ba155c5668081004a3adc167852a96833c2c6c1489b90c62d9c44d48df96ce237a566c8b901ca2d045668ec496830ebc45c8b411e752f0e1bb82aa968322e42bd8f6d0aae017400985cd011a2d0446a4acd852a029c56645cd80ba0ebc03e808911723adc2e682890af62e2e5e08f6c8b9b0f6404488b90aae173454b842d1786166453545cd811222e400f83d9075e01742ab8a590b9a2e2c21645cd81123adc7b685cd173502e681282250416044405c815497172e2c561c3ff08f126e632e84d305ed23f68c188fd13720dac56148fd86ba23f20ccd05520f636a4690853d033130061918c148eef30043bb8a40988328ac21b8a408b730ebc1e480ef1e1105ce098817282eb16e40a481751fb930de0968edc9707086410d8b83144130ce0f9863d1d8930ae431891d0592249a612c6490c7a180260dc3751e81305e3378ab692b702240358c01148e29045248a03043616dc0a383170b523b520abc15708bf117c461494392860c3c186895a94ab0c3c52a413b844604ec0c44ab9932a2664250890293e72ae44da836b120922a651989f3058a286a3bfc77f115130565248a13148e2b045014c1393e60b1c44d4c1193f20b1c451494392860c645454c0181123ba25ffc5530b820f525fbc1cf22752dce5b98e8297c700d41de905917c52fae1d782bb1f1e0ae4324919717363daa5f1c03517c52a6e090803f00ba0ebc479808d039a073c54d4be381f642d25e1c3ff08e12f061d783cf222a14aa5dac3af174f0f3c2f4852a97370ebc1e78157092a1196232852a8a3b147423c4b8b8b2e29aa2aece830aba36ba5c1c18f14812dce07d8ce28d2301741d7902518021a44111808c96db389c2bf8e2e96d3360c2bf8d9096cf127c0a48175134d2d8607082be9187170424a40d986fe036446140c5818a3eaa5abc215099e141a4d5d12313552d060a88ecc8eb31d645cf4b3786c63bdc8288726952f2a5c7b643aba02a0eaa38cc2650e32017c762411b82361ad2592c22f02a20c9c84449b18b8626c2583c32d20d929be3378a6e960308542678a4f206a12ca572c8a50592289256fcf290b6126d64de89c913692b760268c5c95b3) (ReplayFast.packedGroup 6 0x12743e242f78ae2137a0f5c1eb09a2134c42641eb8fd213343f3419b87621ed41a586450b72066c3f181eb10620cf43da834b0c8a16e40cd87e303d620c410883b3076213044178833015620dc32d84d105ee0aa4150860903de0d5c40e41eb87660ec4260882f03d602ac41b88330cce133c10880ed105610e40ca85070e9a1aac1b68bd683d70ec41c9840a83370ecc1d8834b0c8a16e4260882f10661ed4076882b087215bc32480d3019a116c40e883706f6183c0cd865b090e20c410f81ea890f45641a541eb89e20ebc1d99061099a36fc5ed874b06b21d043ad8ea70966121c0f545b98b7216f627387e28b7320dc3da84cb106613844188f190e9a1dac333836d09b638a441745898b824492210c3af076616dc2da8813177220b21a5c7b50696111c2104511828611ca210c421106620dc32d85890156102406682a105521f8c76281fb03e6130c288882f200a1344304881c8b130ec42bfc4e108150d2e41987b501da20ac21c83b11062087c1a587e30afe20dc269858906da102c26d8bdb105d162620482a71cd643146c2457f8f6a20c41a583930fc5157609785a51eb50e4e10f883301da20ac21c83b10766100c41b84d306da3e2c5ed860507250d2e10f883301da20ac21c855d0696132c1c4882f099a20da1a5c6670a0e1d2c37580cd080620dc1c4882f0c162f6c1ac8ea11fa63b1440e828703360d2a2aec0cd07622b3225dc56509ad11961d783b308bf054c249442184220e6627287e281db15ec0764395903a182c531882e8727130441740ed875e0ec407684308713068c261433d888e102a187c2c51f4d0bde31e84070a210b6e192839c856b0cac81b42299c5a362416e8e5283ab11141ff8ec0835b08c4781417d846629020b6c42122e1057e0d48ad48177262c4cd8ac11311025e10a84cf19ed01062e680410176311404b8ae51491025e2e680410176311402e815f185602045f585cd012e02ec622804102be30ac4d8808100ba1fb41d782911d720094147816d08be0f520b6c52505a9057e02e80970b9a02ec3f68bff008231141ec83db02c2023400a803d007e057c15d82bf053e07ec0f981d5083207cc49e828f050e05b432b817d0bfe0c2c0d6822906d62442114c38f0dea1bdc375876b1fee3b5c49c41ad9442287c4c6890509a61e420bec201051e17cc0cc83091e1a149416d417586320c3c4fe416d88ee17e20afcc25232e2f0419a40bb808202ec2738983010e030c1ec8bad044a076c54d81d68177010405d892f012e17344c1844d0bca134c0438787043601f41ed806b1f32057c1b58fcd063204c437c86fd0d4a1abc87a816c82bf260c22685e509a619743c3821b144227bc1b68131072628240af85ff0b4a1454884849d143a286c0d684db0de1057e185833511d62f0450d40bb93f629241628a248083025c1ed805d128e19bc55b80bb011a005402085bd05ad01061ed85cd012e0e0433780bb02fa01744a3808d008200f40af83a103e607c4106839d061607940098ab707b2063c03583bf0bf20664114854f07960afc32a90c70c2a2a8c26581e31136304c0a482330cce12740ba8fef112610e44ff4233913e0b1c4fa4229875e16642954199875e0f3c86588c282bf05f402e8097128e02ec046803f0b9a0f6c14f836f02be06620f1ca491482249c5198a8311d506661b7866f07020ebc0cc8649224617e20ccc3af137e17e432a85950c22185a0afc0150cde2adc4a38381075e14942a783cb079e154c3ce865522e2057c3008f25072a12ec105417d80ba025c4a380bb011a00fc33783d9031e17341ed81f70412193c0288aa907420afc1ac81e506de2a0c1cc857f114a227c43c902b112902ee04b866f07b208c41d080bb04120aa408840bb80ba0f64118817d017619242a983d501c63f1205dc17d0b9a025c1c083d9031e251c33783db156e08c4626830b07420d6405d807d00ba0ebc2fc85a50e5e16244b0836f188a465c1ea80dd0caa00943028f2509b6118c239812f03c608a40cc89251402284436c89f4845327ec4958a070db2285a0ccc6670c363d840cc41e39206261c4c486d913150666333821509a62edc15a8435141505f62e68097070219bc1ed83af09ee0f3c1e485c10bf2311476340bb87b60efc1d78927140602ec1e789aa8177290410d806b14661ddc0ba40978b9a0f6402e806b077e0ebc0f1809702fa021c03e8bad2286249c5238b8303320e0411881111562037c1148c3714660f545b3830b017508a60f1817d03320f640c7895a833305f404381e314420cfc0f185cd00d60efc52383d902fa021c4938b83063e2d9c5198a491176256c3d18233099614320bec09703c617341ec83db02fa020401f8041124e291c45082291306063c52084a116e62d04298819901f6431466c42298fda28ac17b8a41045207bc0fd90111da10bde250843716e639a48798b408453063c51086650452265c19e81f3057e0ae431e8287051e142c509869d09960bdc524433d831e28842868ed1099618f415d8a49050e0a3c1b582f7142508a67a482290d2207520bec09703c617341ec805d075e0234523817d1482063c507822f1442260c2658ed10cca18f415f89d5057629240fd8287051e0a7c509835f05ee40a44cb417d8b9a078c02e808d012e0f641ed817d1142291c1d7833d0936))))) (q (q (q (ReplayFast.packedGroup 6 0x169a1f6c433071216241ac81ab00d60ec41d98421205e03641f68319218a1f4c7338e71095a39d2210c35906160fb41ba80d887db197c77188451fae1f520f5c3b31f9505be1bd817f0a52008c00b83b307da11cc23881430b4a16c40b78445035607ac04587fc83d70d640d583b10766108404384430f5a07ac3f3821f1d0a39fc2588822888b06ac04588028887298c4a3837688430854269851487db06ac2948023002e0ecc1f685b108ea050c0c1852900460ec421082e51d0239dc16c8b5906820d34381831f1b95108629480230762385c16c8b5906820d34381873108410fb60d5852900464314221846f1a4a0b8c70b82d706520fb2221c3b30356008c00b8e7708ea050c0c182e51c2d10867128f2b1b790fb61d785f506562d4c00e437b82fe0dec8628e3886f70dec0bf82dd05d243140d580171c2e34941c5c18311e50dee0bf83b107160dec8628e6687170ecc8628e7086f705fc27381ab00d60ec41c4837b095a0b7417480cd081607742198447109e2134333813d17ce1f4a1bdd0c51ce905fe222817f1aca0ebc6bc83b31b160ec46bf8d710046005c1bd8cb701260fb412580b5088633cc0d88d590286352c1c5906d01b10fb634586930e1e1c341de851701260fb4868842088870ec46bf80930356008c00b824b016a33cc0d8852286f7110c1508d3e82ff35946b881ab0046005c01a8039196e33cc6a580cd0286060c0bf8d5907360dea222c443053e34fa221c3b11afe14a401184430da23cac1a082d888870ec46bf856d012a0ebc6bc83b31b161b341f783ed095a10862078d8f0806360a1ccc359071603641cac66f07390dee1c580d8863f1cc479543158ae615c441f80ed101d0ace77383bc83570ebc1f284430aca156c25784330766111c22484410a2206ac42a883d0f7e216c8a6821f0e9e1e0c159911b10322ee4423831b09fd0ace1d783e5095e11243df8565088e1444220883d10aa45343a78783043e216c2ad8433076603641bd8b070fae427440c8bb9108e0c7427f41ab875e0f942218565095e111c28884410892156c21982b3072a06ac06287b1100e108440541ab875e110c15983e50aca12bc2238511088211242ad8433062a06ac3db87bd0ae2088426f4315907e215c2b8873283570e541d78443056637dc646804f1bde12bc220844707ca156c0d5883b07320c542fd41ab843a00bc0d58633063e14cc5a543999076202c40b85fb049e0c2c18f87731d461f521cac3af08860acc6fb8c8d009e37bc1f28565095e111c28884490ab610cc2b985870ede1e0c1ca87c121920e6429985de872b156c55288570a5221642d885a91c050ace1d783e50aca12bc2238511088211242ad8433072a0acc3de82c710150ace1598aa51346203c3a78783088a16cc2da9125101111162ef85a910210ace3db8571185e140c15987c2873316cc2da91250f710e561d783b3018a0b243e087bd0442429c3a7878322361ecc5dc83950f720e643d54443875e0f942ad84af0866111c22484410ffa1ebc3ff87f90cce087c8538aa50ae21d443fa8771018a0b242c3437b86ea0dbc1bd87ea8843268c2b8868e87330c7c27f43958a52008c1938697051e0b62159c4cb09a613342dc420d875e0ec422240d981b220da0cdc47f09650366419819b01b216f20cdc19b106203643f18389105e133410680d90fc611241d88a64841b031440285730f6a3a4c10f843b0b09066e1cc80d981b2066c41a8659072a122c062880506fe10842428831041a1d843768bbe841b13b4278882f13ae20aa06cc0d9041a1214159883081b3110c1ca83b307622074531882f09a206540cd88350cb21084062880506fe122c276875f0de612cc7dd87250efa1214418855d0d66130c416814901b21f342708433141d130e0a285e488870ecc1d8881d14c620bc2688195072a066c41a865908420314402837f091613b43af86f31f7618dc36b848510620ebc41584431066464c3da871d05610e561d883b30c1a0e52242c48b033620d432c8421018a20141bf83b1076613ac10a84d3090a14143a587530ebe41fc1ca448b818a181c40244858936128441684650f99066e2ae80c5100a0dfc0cd883109d6197410a84d30b1220b4261882f032a182c24588b10eea185441585750ebe11fc2428ed90965185606283af076211048c983df08521ed42ad856f10663a4c21d8586891706542c4882d042a13ac062880506fe14143cf874b0e8212cc245875b0c0f15cc419455d818a20141d783b101a2036c3da882b088b11148c944c3833620c41d783b10766298c26d84c1098619140fd8431105620741b284d303620ebc1d883772056391c2078e4e833706c40b7c66d09c23e0c22d40c58c0e03b4415816f1062185406286070fc60ecc1d8819b14c620bc0ca883702de20c432e836d042a134467b855d0f41066e348816f82de066a348c0c50c0e207441b87e301da20ac418902b0c2b10d4419434b83d60d2c3f940c58336089407080c48c1f13843f4419b8336181e829852900460b6222fc3af076613bc27887cf08be20e22f2c3af0766124a2e9c66f03c9173609886a08b731eb41c487ba8a23144442b866710b51446330866310a9121e29483b30ef50d2e1a5885888b7008c00b83b30a210e4e18b8f2086f72174410902b10a90d2e2678852867b) (q (ReplayFast.packedGroup 6 0x4bc3a68f5b0ed6169422242f98cd6085467b82e3149907063358379042a065427683af07660d9c0a281c103d2390c24084b10cfe0e640ec41e98366103c0ec41c1828a0ebc1d981c1082e12c472141c183d219ac1bc8215032a13b41d781450732105c67b8a4d05c6358206bc195074a0ebc42b88450f52216430582f906f2084c1b5814508261abc37988b1037e07042598417006204546b08e3301ae1c0c567441386d6197c3f7441189da07b435a875f0e86066a1ccc145075e0ecc20784110826390c0f6847f0ebd0be6305819509da031406c880b14de0dfc2ba80db0faa05241078bcb0d6a1d0c259847f07321d7a0a2c3af07620ecc720847d1c9503ce04283af07620ecc5dc91250926162423285b30c76190c324814503f207c410084c9086203cc1c782f90dce1b8437a84850fb2214441f84e70fe2083c0ca8bcb101e12bc0624485810a0ebc1d98bb90b121194892863b092607c40798485094212b426fc4e70f8912b623284a1075e0ecc24982010762449432484310f9e07e432184c90fa616cc0a2838f05f21b8437a86e7042a06545e584210f911216042824b224a16cc1d783b317721624232863b092607c40798145071e0be437086f50dce08041d88649086207e432184c90faa213441d84e70fd2083c0ca84211796202a125d1250c760ebc1d9824b09251086062903d12e60d747e98828871f0ebc1d984650b122ee43e5881b0942138440b40f3861603ca042c0850b1211940b783718a520a3215ac66d1f05021629482b50ba20214146c5b11eb5021615a81d3010a1f9424d860e810b008c15a852906e20b5c00b81d30046050c09783590a520ec41d983231df20b64146884b14c6210c8a482110ff602143dc4371825e0d6426580d906361994109838f0df21bf436e86af150a130c2108852856b0d642658023002e0ec41d982b506160dc409781d3028612b406c848506561fc425786fd0d5e3d94261882714c62142257d03d10bd121600b81d30046050c25680d9025e0c2c25783330ff6121439387f6890b03641ac84cb0dce1abc24287e10987084c0ca81be895f21243f8881b04261c9c37086f52102217a256c32d066220021b8c3710569122e26d8842890b0d6406c84211086214c40a87270dc21bd43a4903d109a138c3f344458c16197c30e44438fa61274426442187620ecc53184dd06ed0dc67ad85290b62169418583590996008c1d883b305ae0b64195832514c6036427383710fe61f7c4298131032a0bc43568e5886e30dc430587e70fa604c4896903c86e3197c4ac861d0f8a1e6437f903c863f14a429387d11086212c3058958856b0d6429480230a4e0ec41d9837109ce0b5c16c8a63051a21243e887e50b86212c18f82b5045608bc11687b9108a036452b8846863f210c425860b0fca0654265812f08de17f48348657108a08540cb428d8a52008c16c834d06820ebc18f846f08420a342218445090a0dec66282e3195112161d783b11a4e0b8c70e44459b720b8c67c4443875e38441718d1e851b0ebc1d88ced1ad635cc69c8cb10072024c2b6828d0da21c2c1db442187620ecc23e8421088a35bc6788d7d1a7a110c380444587620ecc1718cab1a4634a41bd8cfa863f14a401182d9069a0d041d883b3063e111423e8e7d19c236346e4837b1ce511161d783b11cf233747328d7b06f6371218fc3af07621114242853505ca38746628db9063e3842242c3af076235ac6b98d39196214cc18fcbcd063e1c0a222c3b1076611f421082e51ade35f465a8d3d0a662f34221c7030e1e1bbc20784031b0110861d883b31c46355c6648dbb1c2a0dee049856d051a1b2c5ac437182c205bc7ad85a506e2139c24e816102de3d6c29485a50996008c1d883b305b2298c21081310fce1fcc3f4860b12b20dea210c3b3076214a401182d914c605840b78f5b0b4a0d6426584e10fd2213442c820f22120e6632d885486f70e8c06c416f8046005c0b7437186b2132c294802307620ecc16c8a631096210c305895901b20dc43f28131041e442432e83a3108909e627387e483671d04277847d090606ca125c1f10f4d07ae0ff865483574244845416f83a6050a089c1ab02de044c21082751c2e07ac73b82e1054a38e20f5c16f054a044c0b781ab084209d470b852903d616c2089c1130762092c72682a502dd092e089816f035614a41d8824b1d0225a471283991bf5092e08983b102de06ac1768d2b1d7e0b847124113822606ac0b78017048a09e41bd8093006a008c5e6870d0d2602d40d8808b1e69044e0b7829d03561a04152827906f600d422183bd012602ac381870d0e621a4c05a824b197633f40898d068887024c01a83a5075e0ecc72a8e451a3636947bb811504763e7213cc16f035614a4297842104f209d45508e011c5e0a9472d8399873216c2210c16f002e09121bdc16f002e0dec12243ed88660f7a1bdc16f06f60a941538cd486f70dec0b781ab04f20ebc1ef808b04ea14a4011835907da0e6474a8f410b623cd47ad43ed80460ecc6618405019a3cd4239437b82de06ac13a8ccb054e05ba0f5c1eb1c7103ce1cf80f283d70e646f741cf8cde3c5a0bfc94701b105be1bd817f02de14a41d883b303d616c482b84e708e604bc0e7813d039a102c2c4835907da212c42c87df06ea052410d80d90cd6) (ReplayFast.packedGroup 6 0x5e0298017048a06cc05884cb0a52008c16b8021109212743ec8f4b01161f0477c80d910b60d9c5a7402187660ec4294802305b2298c16b8053002e091401083290b86036c1a389b104d609b40c5846f0bfd036e0d88053002e09140d980b109f6008c1d78f351eb6169406d849d08861f7c3d0856507d9036e29485270fa2212c1b680f281a3014c00b8245019f022c25d40b1899613840f680db108a13bc42c84db109a182c0588359019e215c2da86591e8a21543c780ed0eb5033e058835909c2136c42684e70fd2216402984cb002e091406787d5128e0ccc06c865f01a204bc23784c30bfe1aac13686f70d76453c186881681a3005c1458244819f0d6427387e909b621340ca860b099605840b78e591eb6215435785a50cb61e5c30e40b189c2139c3f484db109a036c42280530382033c16180350162033c3f48023028a05840988f3501a105162548349076d02c60678035028a024c42c85d1076e1c343498371025e452410880b08383138442c84e706da1fa206dc4e10b12119442b87d501b60702145c3330515092e1b380d88457100c1ef41ed86f20dfc062880a81db15c42b9883b01da202a0f4c2c9058e031406c87c9128e203a0d9c58908ca036c27081b309be070625084e70fd106ce27387f081b70ebc892864907620ecc2498201086207e432184c9071e0df42d984650b12132c12581b30a22036c42b8851107e217c42d831509d6182c21a875f0ea62d5a06dc20f075e0ec4218837d09420c5c426883b10aa216427681950ae2182c777875b01b61bd4210880a83670ebc3ea87d90fa61f3c22f87df0cc6085430581b307be156c3eb81b5886a15c43ae41b388662d5c3eb90210e95046e08d808b0ff5046e26b85650ff503ce10d865d099604c4884848a810b14a4293811a80a703cc029808504f1046e42484a103661f42042c053010a139c3f9408580a6021427081bf036a139c3f4811b09361fc20dfc4e7067a1fa20dac0cf058600d44b38144836704f4146411b94de0da406c410387be0f840458a9c80a713840298103010a126c2e883af076621641b6837108de16a472b847d1c91040e02980f309c2035e42284db1096210c1b6884b042a17441d980d508ea04bc8a440d58a5216c2029c4e100a503461d783b31a2a11f468c405381e6132c1d883b300a603444228843042a298c40f884b0c1a2efc32e836502061bac097878f1eb6169430e40d180a602141d783b301a2035416180d708fa32c417582e919ba11bc65440d7996a0bac1748ce108de32aa06ac0d5036e035c1d883b3023611f46be8d2905d611bc73e411b875e0ec46b98d2705d611bc73c40d7836e14a401183af07620ecc08d847d036611bc676836705ba0b5c16c80d901ae34320d9c47d075e0ecc23a81b31ad60bac73241b3812606c42948023002e0ebc01a83b70e061c24387877907de145c28f81b31af60b741b38e2102860b5c19180d883670db42d6411b875e0ecc0d9846f023639ec1758d76823706dc0da821509060db41d9811b1ade0bac739411b812613bc1d283b3006a0edc38187090e1e1de41f783eb0a2e147c29083c1082e16b433a8c65023506ce0db852900460ec41d98cf106ce0b7416b82d901b2344406bca63064a214206ac3af0766051404980cf006a0edc38187090e1e1cb43bc83ef07d6145c28f85690ad60354721840f0806394206ac21509de132c23e847f08b2307c08a8119037e3454354846f0eb6392432e85ac819f0ebc1d980ce81a3136c42640cf9c6e11f4719405381e6021426583af0762065402980d110ae211441d80ed10160dfc06b8a6f01b2084c06a88550cd20b140e08391086606cc067842a838303b45ea880a81ab0dac42c40d180a60654079808509960704068883901aa0dac42540d581da20241d783b101aa1ee48c9884708660c3a06acb4f108d034604280f3032a014c0e084cb093a03441b380d50f9e201c0f487b70456021c3c441e9969e20f206ac0ed041a1ec45a7880c81a303441b3849d09960ebc1d881e9019e035416181ed1f4e10cc21587cf090a1eda0f6c66b042a065426583af07620b140f68cf7086610ac41e41ed899607b2161c3af0766334423e8cd283db065401880b10d1a1a4c394870d087e0edc17c8d5e83d307a40a2866b06f208540ca84ed03660e4416286b50cfe1aac3a5867d0d2a2d5c04980310162219421f41e9875e0ecc24084831c8506ce27683af07661bf437a81ed0366120472140d1842a132c06882c303d20d9c5a7885c83d30de445886fd1779070610a83af0762031406c81c1093a07a43ec880f107e0834116837f07320344208839f0c7a1104214441186160c8c5f4881a83d329bc06b87ce83830364424883914de035e1068441003b0ebc1f083df0aca0072029c19509da03cc04284cb0a52149c06b82150382031406c841303d22124425880914de182c32e906106fe15d406d87d10e961d5c20e87410cfe1d6c55784b300a6150c2c785bb0e260f1a0f4c49d082608540ca84ad0732034c2088a6f0fbe1f24305865d0aea12d40f4841c882308540ca880f10b6144442f837f0aea182c2088481160112b61d781cf0fb21124242c08707c1104e21a8847093a216c53787d687331f0453787aa838307044258399086a211a1ccc36b0cd608540ca8cf70a0e))) (q (q (ReplayFast.packedGroup 6 0x1c1433c83c500a2145c5e78bb28a2f10545d087050cf20f14028804b013a2eec2ec8f3e82c730645ca8163168900ae0158039005e2ca2015cb8500562ce211fc23f0a2b0b9426143d589ee13e41ea45118c7e07dc39d450f8b320c5a1e2c3c5082a081426584f70c9613d487b84711d561664184854d062d0f562a583d48a0700fc0a144d7a05a2eba20ac7dd09ae02bc265812f082913be2668992849b14c4026824c89db2cfc5968b3d09c711f477844dfa18a30f226bc2f30fb913168628c34877303e41dc44a989ea13dc87b84a91719130e5dd90c5189112ee2c68a27176112d65d783c48967024c33a44b1987e43145d944af8ac60c5a256c16502ce2cc20a4cc2917660bac635401d82920072254cc6705de2ec2249c04d009e026a245ca450b52290a243c7250dcd0d7e876890706be2422242c35b0809120e01e90408903086c09884d31d123962075c0e701d60de223fc12117ed119608a845685e717d487d424d847200b435e86c10d7e1b143438679049a0bcc038446389c211e222fd0c51be9116e6a490c51bd500861118fb7027a0082038c55f211e01c2032c463027211ca030c06500c111662b08316889711241c4444588c211c2221c34b03ad10fe12385550a9a0272218c6b91ded10ae0758024884310e47f3441d8c160f1c1e1853f081e1d843a18fba882f15342a5806980d20092209c9ad1212270c7b189c68047182c266875b0e96008a208c02b16dd04ee2a7899e802f005c09d40b9802e02e2202c01713a90fbe00b89aa87db005c52c43eb802e29e21e0c0170c210ece00b85c4834f005c0d343b1802e26021d7c01713ed0e9600b90248733005c4ec4391802e3f921a2c01706890e3e00b9026871b005c8974389802e45121bfc01717a10a2600b828881bf005c06f414f802e053a1bcc0170d310dc600b8af486b7005c79d434b802e4112060c017018101de00b80768693005c3ce433d802e3b1a0aac01702a90c7e00b8eba804b005c0124317802e14aa117c22f1595040e1b5903d1ffa040a18ac4e716250c3e5d680a885f3005c89142db89b21e2a0fec4c5154507ae0fe81ea8427085410941e9862e07a20eac0e303a90b165bb8ad8858719bc16d428d8a662f32110c2210a350a2e33588f484f3005c7b5424b8cc6252210ec65921a9086610a8cf68427197479142118a4a40c2106c4d1221107b61888f1483d3128486941c3861622aa0e0c5c722fd06fe188910083670db48a3419b8cba411a0c8c35b139105fe07591a082df3e3c807414581c63b0208dc13d0e69044e01a9094821f089c811410582a62682042c21d0109040e31186250c41040625085e2816f198c05b40f38a9a09cc7a740ed8bce04cc4d340db8a6e14bc6a740d98c9218f42fc40d78b7e156206ac65f164e0e32067c2150426084446b4017802e044a062c44b021d030e2b28282815719b488e40538b860c22011c65d0a09007610d8c6c802f005c00e8589090d007600b801d018a030c52988550a52008c1d883b300a6298c16c4053818a005c00e80c314a6216432d80ed00a61fa41b683b308e216940f680ab09de0d2c42681950c163cc43cb878f0de6066c3ad40c5802e14a41d9877b00a6007406280cf0fc1031600e80c506b229bc12540c5818a005c1d984710b4a11cc09780d1099e065434d86ab0e9a085442e8a4f1e3210d43e1820d1081034626782150cba4422062c01d01a20314335817e81a3005c8b240c58b4a005c1d98473018a00744299047075e10cc1f08087109e10ec3dd40c587620ecc06240ab80a6007400b83b107661f9423884730b4a04bc0558845042a212c269865d06da442442180c594c61222061c3b3002e035423840ab8766005c2388529045e143c2d8405380a60072042c5710b21014e00b83b3027a11ca00ec053002e116c00b8487003a005c1c483b308e2415c2d287d5109a21640628fcd0c160da43ed4053802e0ebc1d984fb08e21694029849d01ae116c1c487df0886133432e85d301b208841b484450f2e1f1c3a9856507da141a029c017076611c42d285290a4e1f44250884908b60e244258843099a0c7c00ec5d301b1005e2708017003a014c0428405075e040a042c0cf0ff9014e00e81b300a6126c042885b019e1ffa042c01d002e02ac26583af080a0f7c1f0806b010e022c54e80c3010a041427387ac8187251c06c84cb06ce2d3c3d740858366014c24d801d02c207a404280d1019e1eba042c01d002e021406780c30fc102160d980530936005c04287f0803b06cc02980db002e007406b40db8366014c27080170faa127c42b801d81b6101400e40db818e005a06bc49b093a1f62068c4e10366014c3de849b0f810316335865f10b102c66a090c51b9d014e00b80c700a602c442280c51012005c05584cb0f72040442340b180a60364459801680a7005c02980b103a2132c26e8f5b0b4a0c7a058c84b0fca149c29480530fa2086400b80ab0996197c0e14053802e02ac265811b109202143f280531095021629481d10519014e1b485a9063619941d883b3042640cc5388191032a18142648842802f02c427d81b3002e126c02980d70fc9014e0588017093617440d98084804307e40c44017816213ec00b802101a206fc0d982788043005c0d980b10a520ecc42487f1093a1f642d8813d08e9) (ReplayFast.packedGroup 6 0x9140158011002a01141ea847718a62e546338b7117de2d1462483a9009e04540db8a950d16044a007c64703fe0a741ab80010536023c018839f00a2003c6338bef168a31241d68115047a02442498f9b173d0e7e4b482988537191c0ff829d06ae000400782a716e1003e14c8599001d01c614e80011862166414c864703fe0d5c007c47705aa005412283290b61000627a84f721ee0a6c04782ed00020a9c5af400189ea13dc14c90f70536023c1768c27022a16341d680510a5a012c018800117c208f4048839f0d6e003c2498070873f00dc1d3856d07fe308a000c4f509ee43dc14d808f05da307427a84f7053243dc14d808f05da19ec6118093006201442968f77000201c64b48b34800313d427b90f70536014424987050cf21c34344870309ea13dc14c90f70536023c1768c27022a0eb4028852d009618fc0fb86750476000417e83a100e10a6e14c8277048a00441ea80451676135c015829b05da309c59a8c1d16be30841d681150a66013c1de87030e1a1a4c54a8be10cf6308c86e8bf485370a6413b8245008a2cec26b802b006e0e9c5948b85169214cc1ff829d17122dec5be8095158d0a660218647040a07fc325829918320e7c60282eb05da2e845bf808f203e0c2414d8a8c873f18fc0fb8f0100860a7c5ee8037074e0a6460c82a517420bbc5bf81d307fe058c1bb8c0b180e2d6c1a0837a8533192c14c863f11c90a6e14e8356853343ec02184f509ee43dc60783c516fe07fc104820503ee277401b83a709f21744603803905322e8414d83db181211f482587090e7a129c251813107ba30342738710853714dc59884ad11ba1c2439e84a720d62d9214cc043078a2dfc0ff8209040a07dc4ee8189167612b414c82a50c8e082431f81f703fe0e7c1ab829b051e2fc4085893085331664102864b08ee0b5400a830904da0912124c46f1551013601b83a7009a059428c852f16c630fc20883ff0d0612cc61c4165809a012c27984f704922d8c61f80f702ca1044438886f0d12126c3b4855e8493012c5b5423f80a22cbc5fc8bfd009a14bc46e8f0f08210616438886f093621d20b5c0110d45058e01b8409074d010e0b1804302d6194c3278647041218fc0c2843f04da0914008801504c63f4c23b418582c616640fb804302d62cec11f82050616061431f8f010c960c2449f82d7002a1594122423f878a058e021816b16760c2c11f824702c60a641708249006e0e9c0e9820503ee063487c42498c7e07dc1858f010c9608141848b3b0c8e08240ff8b3517ea2a341ab829b021609245af42998c7e07dc185804302d6058c780864b040a08fc12383091676191c10481ff168a300c1528a8d06ae0a6c0858b71049303dc2fe89c482c70c2c3258205047e091c184804302d62cec31f81f7030a092414c816312320c34780891c8533010c17382e1054a2e02124c1f7040a010c0b58b3b06160614325823f048e0c2431f8f010aca24fa11fc04302d62cec1858037074e08140fb823f05ce0b84124901f178a04840e9818d1e690926327820916f22e04136854d05320914762801104c508fe021816b0c9e08245ec901f04da15345ca824505be004461883f904c505ae021808f05ce0b7c0b5809d054a30c20b5c30b0c960814123830900862ebc31f81f70312180439d40d1976211f43aa404381a208fc01b83a704922eec1708ba503a6010c3aa846b17620c2c102863f09ee07dc32583b50bfa11f42ed8a3505660634595816b12e10ace01f808b11e5092628a80d18086027401b83a708d20c2c10284f703ee034409782e303122ecc5d8875502ce1052068c037074e03442378b7481a313dc27c830b0c96081412483091eda00dc1d384690b4a13cc27a82dd056611bc5c78b8d170e11f45188a37145e034427389908567010c04e856521f50926021809d006e0e9c234830b040a13dc0fb84f9078a06241248f6d01e612d45c78b8d170e2ca423e816b056512d6021809d078a09240798037074e0c2c0fb8205031211a427b82e317662ec43aa84ad082b11f4159d0fb0aca2482124cb7905c62e62021c30b006e0e9c102864b048e0c24021823f08d209241718aa9171e2e342cc82d700362e141ea853700762e1c15984e284930c2c3258205048e0c240218037074e08fc2348bb317622dd40b3859905ae006c20a83d521f62eac2e88248882b010c5ba8ba900722ecc028804b0bba2fea11fc23f17760b9c5ba423f85c60b945ca40438616192c1e2863f076a17f4185864b040a091c18483c5006e0e9c2358043047e2ec45dd85db082a0c2c2884415840a07dc0b0818d07b62eac124c4e314ba129a021c30b0c9608141238309078a00dc1d3846b025e07dc02880050bba010c17282dd16e2319c618812108fe0b5c0b0818d0a4a31241248bcf082a314a021c0510bba04bc0028037074e11ac185864b040a091c18481f717622d3402181d1024223cc16b8161031a14945d48249179e2eac20ac765094d0f1601b846f074d0ed663582e5176500de20a84b5076a0f1402885170a6200dc7728c068a2f10543258205078a1f7404e82470612145a25ac4150c9608141e287dd013a091c18484b50a2f3aac55444b585c60ed625a8ba90a3600e41e2808f00a214bc28b83b48a37146c25ac3c50969146e1e280510a5e0ef428bc4151742)) (q (ReplayFast.packedGroup 6 0xe642fc4453862224b2227c1250409110e09385b087e70fcc760443f803e03ba0ebc22503ad10f61e2804c8037006400d43d581d20f5220ec613062d006e008801a882b2b442e4831688230f3c2ac43f9880611e21eac379030d0f1e78683e4878b172c2e38316830b428c0c243c38af20eee17c80d8877317b42f9804c858b0b142d843b581ee32da1d6c04d022e173a1d4c90111f206cc446439f873e0ea472f85db1cb50ea62ec85dd1cb90e9e5998bdf0dc630b21cfce0f1c1a175c705438b9116233447b821311fd0e261238b770531006e00d83b0869b0924677434b89fa10f438383b6868f383c1778d0a867b0b4418b42098412394a178c47b1de1044611881108547452c1bf429b85ce35a214cc117062d09ce17182e71aa1081e1a38ee083eb07d4103811084cf0f04260424985c60b9c6c4423f96760ddc863423d8066436211dc57d022d082e32686410bf9010e17c804284130bbc68b4205822e0b5a0ffc7a50c5243da0dccd85037232ca0fbc3b30c4d018e24d84a112d5017e031805f009506a621a8870825b04b42d1900a805f00bc1dc415d8b821802030c15d04aa30dc01280df0352012a000c00100c10766000904083a30004241413b800204ea0dbc001088505e6000872a82d3000462f40178002005a05cc00101710596000849882c7000457541498002166a093c0010b2904760008266823300040bc41178002406208ac0011f85044e0008126821700041a540d18002410a057c001203502760008efe813700042aa409780022f4a047c0011e2501c60008eca80db000419e405180023b22027c001023901360008654809700041054045844a0e22021c3990bf900de00081c518bd00b602d82731f8100ae21d8a28801f065404b400b88060f82002c3e10a96159a000c005054a0002002c005001e00ac23a4005801600b40008037074e04bc0e9816b00862eac23f80048087002c000802d006e0e9c0e9816b00860f542624043808a12c4005802d005618fc27984f70c9601442fc809b1fd21dfa005c00f0086137c02284b1005a010c026800f001601b40008037074e013c0e9804a80db01445448b38809f013425884e3001e0114016804300160a64027816b01a22f1a027c04d0962003c022802d0086002c025c02b18920bbc5c2400b805611d401d904b0e061cb4271847d00020a6401b83a7025e074c0b5804f0b1a115c00583c70096014403680d109d901b623e803b20961c0c396858d08ae002c1e3804b00a20f0c08c84530e121cf43bc870d0d12138c29b800106b20a64036816901a20f1c2a1853f006e13a45908071094616b4305865d0eb610740ec407189e613dc4a5406d88fa13cc27b896d121601b425384370baa025a027c02b05322d145ec8a8901a20142026c043008a19dc3818b590e2e1b0c0158c49167214d48664043975212c40228b2b001e2ec423e802b177612ec0168001053200dc1d388c10e0619dc39684e3151211945cc805116ea03440e9816a805b12c4022800f00560584026802d17762ec45d48b2b0a6600bc1de87030e1a1c2433b872d0d121cf42718070805b08140fb818702c2010c59c8c3d005a013c25386c70e7d013e027802d011e1b1c38b408f805631242eb805108fa000414c864f0412138c1e38bc70a720bf4138826107762a32021c20503ee061c0978161005600041ac8043007614dc1de87030e1219dc39e808f18ce0bc45a2847d1512129c36d804f094a198c3c083c70a861782047c537007608140fb8187077a1c2439e87030cee058400082990c9e08240478b3d09da129c17e85d7151a3acc028834d0a4a09c47628260811f14dc01d83bd0e1a1a240b090be809b01140b0802b009a023c6248b4520d61b4a047c53502c2431459c8ae90d090136022816100562eec5d48b2b168e1d52002cb4d07aa0012022c04d008a0a6404e8b7515520f6c0478b8716f201542a28b85007637f4825409d80020a6401b809d074d01360008299006e0e9c026809d83a600fc1c5404d808a2e3c01584a9155211f41ed8b86808b00ac097800f08e900ae14c8045015e0bcc028804b02920a640008037074e0bcc028804b013a01142378469040a07dc4b482a321f600ac0c385d1009a2fec59c404d83ee0824085823b00a208fc0268165022a14bc61e40afa18a058c5b1811300a214c402590fb0ba20eaa022c037074e11bc14c82f31551000601b83a7008a045c00080af05d20922057c001218a3072000c045022e01440258001015e05265d480390a5e0ef4382867921f617442af4117808a044e1798298808b011400084c2811f016c0684045808a30740228001218a2e92022c2ed0ece00041758ba905da2dd414c81130e0619dc0228b9904e2153417e80d11e9e004404741138a660a6401b83a711822cac01f818311e607445e68b4c808b00041758bb3008a045c04783db0225045e00883d50227138c5d540d184e24392047c2eb000201145d482ed16ea003c01b83a70292023c27388f2811f2cac46087090e7a1c3434487030e5a19dc017816121ae01c658f858d006e13a43aa80d1009e129c22b83c3094a01b42ea81170232034c21b821f1e36141a022c001001e2ec463382eb184d003e01b83a7089e11a423584a88003289c000829909ae191c0ff8071053a0d5c0078b3b04ee) (ReplayFast.packedGroup 6 0x132c337823107420dd41b78f85053e0d642f7830b005a06b459d9143020601044d0919300d615842be804d0c0a025420881190cb6187c3ca87970d4a1b9435781d5034626544748a1083ab2484393891883471274240899082332904493849d1612274c4748ab280b7016c0818145025601048c9823d00ea01f40f58145047a1584095807d00ea450c02d8b3b03ea2d840d1805308b2102c27381d5053e08fc1498118847f431c00f82d283ab01f403a830f0a360b4411f41a383aa0cd20a2c5070207040c11e812b03ea15840a282310cde06b41d0836f18b205e20a2c103047a04ac03e8075028a464c02d81a303d70a8c1bf8c3b052200942d7848c8347040c11e81eb0b8617ac0d141eb80b604ac5b08103047a15840a29193228607d40ea81a30be201b20d1c103025601f403a8b3b066a07ac14f81a311e645dc7a141eb891a146a0eac0530bee0a620a2c3db0207016c11e85d1020637bc6618d9b18963802081c3df1f32102c11e812b020607541e583ba8207102c095823d00ba051402d81f500fa10a45d181030cde3c5c09d836f03d5040e0a284291746102c8cb8b61099603c423483350bfe1694254841108b60c4c6ed8dcf197a040c28f431392860c4c21a84b288d314941c7851b05560b2c0228376871f0a7c1c79189218d10a62059143118611a42ff85f90cde0cd461b82550a86146a0a2c649028a2ffa02dc12b085200b4079854d047a016c03e8317092e0b3c14444978a9a016c358851b05f21232214c3df117210b425a42958246140a11ecf99025608f4020829507be01f421485550ace15242d88497091a15a224bd143067e13141849006885310a41ef42959ebe141c11ecf99025603c414a8d4b1bde330c6fd8b5920b208f214ac29507b604ac214d1430ace28143bf429582560a5431583df228610a408880dd00ba450c03e84970efd1236090848c892f08c40788061067629d4626829f0c760f42214c33f0efe22ec46a878d0b62373c6ca8ddb038600ec49a429587be016c0958eb71172155c03e842d17462a5c61b80250a360a543d2412b8afe3e642c5804107be04ac2b082f902563e642c5804107be158418b840b0b1a13744638584835321cc0d4886c8843166422c412b9f32162c02083df09ba01ac2aa840b0ace0dfc2c68f5f0a9210a42cd8a87092e0804296812b0841166e2aa85958b621472231c5550b62118a2c7c4dd1fe6140a2c5c57f0816162c1ef858d0b1e352468282ef05c637fc1798dd48b1f162c1ef840b0b1a163c2c8c21108b1163e89984290055163626e84e70a05162e22d805d011a00fc01583cb0b13084418b458786ce10ec21a8c6311a114ae098820c887b10b401541e9870a10f2095c02b03d204aa01dc03b0a55006602080188b0b446428e457987b629822baca5f011915b632186390bf104ae5018a410256249a2b5d14320e63c5a2b4c0df02211576773810c8aab14942b3446188c2099a189c91f13fe0c4c50c454789a628fa222c4db088a0c5a1d8c01309ba0ec44c14543852600921e8c3d10c6908ce21d84391555070e0e185471bb6175c6ee41e9913608cc0f48893058e27aa29fc9cf111610dc4ef4537932e29245208213142510866088a4680573fb46208fed084200aa296c35b057d00c665f80311a0514ae01a8cac896f12f425b840a8a530f141c844dd802a3d4208fc8b90aae05ba068c11f038e0342261c5210efd0476016811c803b127400e430f81ba0c3a227c63b0985080e101844e80cb137403244c18b42130224cc6610931149e21c8fa28a47020c03d80248137091c04d424b8942092a0ccc199134114865e08a868a3f14bc634451784462672051ccff1a820bbc6ee4095812a4314051411f8a06047c06844b184b64482174c2e905d6344a009c0131db5046619e8024812b370c7338dab1cc6025473440a39a7e12c46c1409f813e028c08c4019811a0064313877e8493092483a436786ce0da428b451b804a037c18745199aaa4314709451786da270a1b3c9e306ce2b8228ad0af17850f463bf8627092a0f447dc45118252012a283c04107bd05960a98a3d0c9a059227fca01148a290c5608a1089f30cbc1bb44f793c626bc56089b689eb197c3ed878489e729f45288a7b1582296a276ca4506da2652274c1930ce106460c8906e89bf028c14b411388e6044c1fe44d7937a2412262ce17218a356220ac4150099084e1b282128987190c1e2809689830d4416a444b843613fa0d1ce971b9a09cc68041a1834606820f5c4db1e4906860f581a10c2d01861c28060844b0894225409b96ee026a25dc65f0c363ff47e644b58aae2e2c7a741dd83b6077401f83a4840b07e40548154834b0d5c0d282048967249450f8313140112a62548a1e882328dc495849d148905960b28a05062d069e2e48410809f013c0898474814b02940d383f6896334cc6bc80951afd103e250858a812b15b404a840f0e362c8a039c53300e50d56025835500990c6e48e831b12510d361af891484930d3412482e51a59047611683811df23c9c08e445388a60c7452a445388a624ea256cb93173622d2254c91d093a286a253c61308b1129649b91a514f5128e508860d148912663318659163104762a6811c8927049c0a48474890711e42388123227511fe324863d0bf911962a58a0488af)))) (q (q (q (ReplayFast.packedGroup 6 0x3404a8f85005a03c40308041008a016c0018e611ada335c7348da9006600e41578dc1044a15ac0e7877e800743146598d751b0634c401a83b70e061c3433b869309c6000c6c081b103720a54677400d812a016c1ff8f8501e23e64022800d1cda35b466b8e6b0a6205dc0f081bb1b82089471a400d87fe3e140788f99218a361c6598d850a5e00d41de870d0d26000c85a81bb1a7608946b140099f32025402284dd001235546238c1b0a06343c1778e2d01c2116487d400980fa002404a809d031e3e640308041008a016c7348e611ada335c6d4803300720ab41578dc1044a38d40068c9a807301542a284bf0d9214d423d8e6f0bea1dfa004c095013a004c7cc806100820e04022805b001200348628d7519de34c46c187010e0619dc08684e3081a36041fb82a3096e023c068400d89ba004c0308041012a016c053850307ee0ffc0ea4009812a027426e80131f320184020804500b63ed41fb83ff095600e48628cb31aea33bc6988d831b0a00d40dc87010e061c3438486770d3e1a4c3a38ef1016a13540068008807300fc01c8484813b03cc1928f5e812b3e6406a810300b60fa40228061013a08f42ad8c2b012a0c6451288971442286432d85270ae21c843b6409d81aa018402280410206174404e8d6d1b0e32cc6ba852f211600d4848409da18a39b47308cd70a62027206ac04501aa1462070c59904910356022806100fa016c06a856101ea07d206ac33f0a31027629d83aa80fb141c030cf99008a116a029c3810a06089c06a8f40808715840214045808a0184029807d07b6027433785611e0207cc21782f908fd0276022805300fa155405c83db09ba004c1c0856706fe10bc0fd81f30402042c232859480fb0f7c02e804500b6014c2128111011a00fc26e83c907e2310a029c0450702018402d8053175a313411881110c72027406e807d07ee037c0db83ed09b607f2029c045031e00aa022c0e300a60184022804114c20f7c1bf863d0aee010c2aa404580b63e640718053081a03c403080e104e60ffc21083df07960112139c5ff08fe15e2070c1031bae373c01d83ff06963762029c05301c6038402083df0206158407a805a81c3014c02083df1676038c030805b01c208f62b080f587fe011617c8479008a068a070d1430ace3d7c899846516c2131404c83ff1f79014e07180f5089a450c078806100b603841ff80530ac2082e17c81d7a24211c2029c3df0bfe06647b68053062503d607180f100c2016c08180e19bae373c65e80351f3235045ac870d0e121a4c3a380e1216a36c2070c54107fe12ac6ec84fd09aa06ec07040e381c6018407a8f99081a02541ed8fb5005a075c081856105f23e64206809507b63ed401681d702061374009820b08fe10bc0fd81f3021604620ebcdcf1a8237446ca855d16b103d602d80e307fe0fc426e83df00ba0f24046803f07f9038e071805b07fe00ac2c7850b0cda118a071cf9900c2016c1ef805d0082023401f83ff0056142c336810315be028a04ac0411f6a260a030c0950702016c03080e30462044406e80f50082450c5d68ab103ae0f7a07ac05b012a038c030866f04620e8408880dd070203d2112c36f215d07ae8a5812681eb450c5d68ab100ea03c407a81d78bea158462c83f7011e136c25e847081eb3e642e883df17fe0fdc07a829f174614e40d68d451be632fc3188db2835b00ec8628bfb1a9d038e04a818f012a018401584dd01c617d41ed80a70b0a231c22c40e3805607ac030c09500c2016c03e838122862eb41188ab1022203742b483f7044a23cc0db406180c2010404a805b035a038c05383ff22cd07561ba810e835b141c030c0950702016c03083db035a2eb48a1807d046204442b48ab101ba0fdc09081b789b63a320d6c09506762a1c2aa84dd01c6029c2ca40e389ba004c04a838100b60fdc06885030b1a089c08780d5838e06da068c5550b622b0a05cc0e30221029e26e8381007e140c046822700ae0344217863d1ee1018619d809500c20f7c0c783c90efe37bc7cc861880c3063c0158f850462044406e83df00fa01d48a180f100b601845d185531f32009416590af07a1025619f833500b602541ed80a700ea01f40ea40a7812a0f6c19a8a87067e17d422c84dd035a161204ac507067e075c2268335228601f403a80f106160e1402d823d0b4a25a42f98095003e03741fa80a7017218d4281827309520be41fe841107be04ec26583690c0a0352139c9a1079e0fba04ac3df228601f403a802500b62eb40908094847b0cd419f81d7228601f403a8385091a037c05c85030b0a2684461823b879e44820ebc05b067e004c0eb81eb83d60f7c1e582f883d703644d483df09ba0174046803f0b09075e015866d0a1613641fb41d583d601f403a85610bee0754053845905fa075a0fac3db067e17d400984dd13063ed41fb845900722b0a0f5ca6117222f941c641d7870a30ec11d41d5804a0b3c22c41ad8b1a168c2384039917a140a018c031007200d465341a3852a11c204ac38507fe06640eb81a3012a1664535813b071e14541a882aa8347155c7b68a6b0846049a0a2cd31218a36a2095ce6f218a362208cc27319ce0b94684410386360c6418e8a2281c30a7c6e6405b80b629cc095409581c22d84296859901b1016e095814500b607d411e89a50816) (ReplayFast.packedGroup 6 0x41ac6ef40e5857207cc10080e507a90d7e1a482b9059e09e2177c2ef07c90d761c0838303210d3e525836d1331082e2e8834f0a72082a1a7c34f1ace357c3ac8c7e869f431471e8da3049a325a0c8c9b5137a06421a6c4350876234203ec2f9066a155c03e434b9d56077c23943478822127404e408589a613445868ad715da0214477431f97163ada0c3c049030d046e273811a863706a44b1843912f50a662998298862700e42d488e0861f00e447082210b520a52186c92b1246133449242ff893219743338b1c8137026c02642f181ce10aa177c41f0099061e1a2818685b710d4441409b813615f216cccaf218a333a169c0a9063d0b0601283a507f602a2157ca8d1d66168457742ad9c6a43146b14299812200ba14acd69218a38fa0b3c5670a96059a059c0b311d9054e0a984950c76190c324841484e73acc16b814d030d09866c990c51ced097e3058ebc847b136c29090f6806b00d485d423993c60d8c4db42318a7e222421c89cc816b190c324864d0829023605a808c844b25044b6897f129a2cdc4ba40b5816a36241768cee844300e42c3836d0a7d03ce0798eb707bd082629289c0840b0f0426441fd96662fcc07b8b5c83ef16a47718a2483eb325c07b8cce83cf0f147e340af815e0c5a0eccc93199507567038d9d191e38346a9853d0472404c79f41d1914a227c0d98878839f327c07b8cd88393227c43c88a5042622520e2c5b7081d05666318159110106e61008204836f0f3c20e8414835704e40e280010049066e26984ee832f225c526889e832b032c024417782720a22034c0a9068a01a2056c35f069a257c1ae8952806f02b401b4167888e0f820b1cd53218a381a071c3c504b63f1a06dc0e301b505760f98f8c81bb3a5c06a80dd1bcd056e63a81e71ba903060608a4682530f1418441258a9a1c62084ca870211046645c83e0822b06540cb411185d63822086c54b07c102e60ba80b8821707fc23841099d6e3b344d041079522097c45c826102b6281207ac1df08e103c6094835681c730546b282e11b2503861a38d5281bb0b946a140db9ab2382c1758e308037006c16c40d59d2e373204bc4ed012d03461b0836d15890306521843b114500de01b8aa706ca2b9a01ec5f3024e00f205ac2eb11b502361048d62807300e404688fb08722bca046c4350876238a03ac5f90292116202cc57d0291013e48780ad009e0d3424f89ca809f0dac4b7403d8c2e0ee201dc2ff069e012a01bc0ad138d00a616080198af6465a009c42d1419000e00980290005004e01d80130842004c7ba803a8027000c01e80130212023400c8003081211e2009c003018e000c05a803d03b200dc01d83db0026000c01e808d00b226840ec847908ea12e487b4019839605aa009c003007a013c084808d0032000c01e810909ba004c01d855507b607dc28e404f800600f405a804f00ea076401b8003007a00ec05a804f00ea0764009855507b611e423a84b903ee119a03ac075018102d60fd810703a100ee01d80c70005024e21d8366803300640b5403b8006101c01d405783fe11ca01fc2d92296058a01dc003007a15d201cc8ff163210dc57b401b824a144200cc03d038a072c0ec40038006112400c8381007200fc00984dd011a140c02c8057044e07941ba804b0c7a006c28980b4805b19343208600803300ec0168039007e000c26e83dd13060ec428186490c7a0f0c77a8019067e040c049406180c2249205cc919061a247205ad0c706a60aaa04bc925148229144ca8a390cb6083c295406180c2240a049cf99012500e600184490071018648d902b125500e601c800307ba1374016804100c217fc7998c250b5e02d460b866f012e0574780840301ae07bc1f583fc816b018400183dd007217fc2d784dd005a010418b89830bfe16bc612807d05ad029e2019166812738bc6ac90f31c2d00e6001802d008213741ee80610072024c60b8ea8814728dc04eca310336264204ac8c9110a23b481588e68127260c19a83c305f201f612d80d680c300e4001805b88062b7a016c003005a1124009403b8892000a016c003089213740168381007600fc281808d044e016402b810b022a072423b80538f4a11c201dc03b09ba3aa401c40458232028a01dcf990c56000c0168fd507ba0f645438c170efd00b600183d907ba13747cc83fb0806111c01685d1007604bc01f8f5d0a06014c0228c250bfe015606b82f8808b000c1ec808d00b22684254822107ba137418580450b4a1044006912d0f09014e6618def006a014a01dc02d0ba2000c7cc83dd007617fc2d783170a7206b46a28d0305c6373a029ce011bde37dc06d81aa808b15b42388fbf0b46119a01dc00307b20cd4016840307f613741fc8a8707fa16bc31482d880730fe4001402d8006111c20183fb1f320f6419f81031bae374c6e78cbd1ba211b404987030e1a19dc349802d1eba3654178877e805b373c01d8cbd1bb2255c67f400d88220da425440099a8643146ef4003812a016c001830b00122eb408880b9134a313406e863907fe07f48b38c1b05290026001830b00b63e6404a8045002613741ff80531836002486282e31a4100266c18cef02ce06e4481400380b63e640308041012a011400480f11f0a0ffc0068e13188e00b4001400d812a016c08880dd01720fdc16d83ff1f32)) (q (ReplayFast.packedGroup 6 0x23120bec62b039e43141da8c82821f465457e810f02364544000810f1ede2c1c1918a6f05860f9c22084030cae290c5008a41148a13fc514837d0b6e414c83284f10ae205f412f8a38858700040878b07064629bc18582c307ca0f9c20183611d6e05841d3834f06ba369c64e906b1c750e9e24d90eb176a26421b0c3e50687292c24d8bb5146d0b0e7b7863b0cae2c1c537821b043e0b0c1b08343148d0d8610f85090ea21dc42d58343133227e4109905314290d0e1a184550b6e2622161c21f0a121d3c3728a070e4e28dc7b387928437229410ac87921d6228a0f6ca3109162fb20e8c34311da173443b4143837e12640bb82150686141446281ed10ed008e24c817710fa223c430888b110e21ec10d837d0b6e15cc011410f8002043c161866f07ce100c0a1415183a2218a087c10f02a10abe13c82b8837f0ea443a4177837e21c2087c4510002043c161866f02870d2c22b410f82861144000833b021e405c2908177055d09661ae80a482ef3bac314410f82860cec29081430676144c15584510002043c15781e5044e18f40ed825902ed0abe157871e821f043c02982af82d63dcc457414380020c841b0829d055e050a1d2cb1b16062c3c55e8b371531050e1b0804700020cbc0b58143003e0e942d88f730b2612b445743a586c21144091436392e225144a88985166e25da1b0c00106420e0415582811d662a348298e9d06a605ac113805e81a303444f48363137507d616c800903ea03dc8628c7e847308e41b08b54860b02941828ca1218a32121c7c25100490e361f2847104763db20f6c1ed0e9d0dae3bf83e5047611c21aeca4b1486134c4cc433d9b66431469b430581ee32e467290f319b50c0e47c830191f622fc56088ca85f7219c43a8869158221da0dfc8fb111206fc45f42c58936128449942c19916431463e412388f211c40918f34849b0bec0ac41db83b63d1c26f40e981f2322a000cf9f232a03a431e86510c8a192412683e701d20f0c0008403051e1e9487d847081d303a41f34269883a07a2074c3fb01d1082e03e81bb041503a6134800105420a7414f80e9130618ac004807d080602940dd820b02360cd4290800c8417135c4ca899b0c52066a074c26900020a8414e829f051e0a4416082bf03f607cc074840303b60644105833f06f2459a160c3e504d2110418f426980020a7414083e50c06155c134908717821d12134c001053a0a041f285570c06091c5bb8291049e09a417c84030e8a444c18b4177828205da134c6730672110c1bc83f880032bf400042558e6e24c453f90bd114d07f68628de8834b117c6a8407d995a431465f403b9a9237ac6608db506f637e2000d195000100560a18123080611c2000c001054a005489c800100760054152804708de04e475090fb0b5e0c5c1f383e507a60b0201dc015007631ea00ec7371262007446940519eb2117418b403b802a04e400082a509ce3a9c23887a52242168c8778f5908cd005601d8001054a014403e90fb002a0ca41f380df88060d2a018c35d01bd00562e890f913060cd412282f90062005429c8121032243bc1f383e51782100c1fe41219bca2fec6ef40df96ee001c5f981fd074d01f612a80510002011c0a1812308a211c201dc051000200ec06f8121078609a403e403b800200ec12a40df867e0ce4121826906bd00ee02390a901bd000600082810076069416284e708f20be417ec55707c90b162739166834b00ec024800105020aac162832909f20e94129833d03490b16028800105020b1417e83a4858b4034140403b80020a0401d8329058a04e40a081a507490b16000803b00a20ca414083a502d60ca414083c304a63b1410081df118622ba01dc2ab00020a041238b7700a219cc19c8303060a095c127803b039a04e40a081c703a6012c178809b0afa0b140d0c4710b3e0c5a01dc2ab06ee19cc20e824c800301441558001067e00ec1b983350b86427c1f28c7b05f216bc2f9854f0342139c01e80651bc500ee02882ab066a0ddc028800100760cfc84f85c302420aac1f38351049a100c2f9847884ab114423c403b800201240288335067e0e341e1825b034a3b140ab83c68003014415590fd1ef2014419f8121066a427c01d8373039a071c12a83e500020824457403b846e00ec47983e702da0f9201dc33500760dda090c3c305750146028812106660542090c0510242091400a83011d522092180c32b02a311448b341218242054414042efa1f620920a8c3e50c06155c457813b8bd20c5a090c2ab00a204841958ac907ce0f941fc82f90be6130409d4121959219cc19b81511da60ddc09080e506a20c04126c2ef07cd048617e833681bf0ae4090827880a304dc09f80df00a20694199813f026e037c4c18513065617441f383e51172100c07a82f90a7206b46f98c8b1b3209346a241a5878604f613c8ec480a304dc09e830b071e0c9c02883ab054a09a4339816107ce0f941df8403176a107c1b5838321de43ec0d284710b3e119a1b5c19106d60d921d5c281074b421c1f240a59a9a43146f84051826e04fc09e8181070e3e3c072827904d2094402882ab06f202940af8376871f19cc09e83370a260aac1bb835103d20b3445683e4871b22e41f240df81be3f621b5c8a711a629fc39b85b70936052c24787390dd21c9a1b2cd971912) (ReplayFast.packedGroup 6 0xecc1e48201057208d4036849315a21114238812f0c0a132c07b80f913be2aec58c88e912f503e617f821f0ec6279c0078b1481ef0b1c279821f1f1606d453640d382de257416380b681a3073c057c21311f101c61eb85630ab62d0c087838b0c5601c41e488e1007206a40bb817105b501c618b816f00de049c0a4807108e1023e000856304e2001c196832107020c2c1558287062e027404783e1118e10cc2208403004606144ae81f5015e414c07a81eb0cae034c05bc4a5016e0b1449d40af81a2092c11c402382fa06fc0bb81cf09d607448298efd0045023e003800104e20aac04e8563062e0cb4190808f015e039e07380e900fa03e416040e981fa03ec63990c518f1039e0c283c90626238401c81a909321284444830106da04c41078efd041a23ba057c3d7015d034e2d586d5056102de25291a5234d02be13882f300930124074408f8002001c13882ab013a05f4047409d83ca089c273863d1d420afc0ed4071899601c2047c32d0642156c18582f300e2132c07a407182860274430404d801611e2024c14502560ab41758d6d190232cc2998adc80770d3446b40079ef20134057800100e200ec05b82a5053e03940038561029e11641bb82d1094e023c2be844107c202341e6842702be00941bc8048816f00ec038804d015e0cac00085f5016e033e8168824816f00042b0832b0bea002415580070236064441284a7051e0a4c0bd8379011e05fc2be403b809a02bc19580010bea00ec75b800b025a11c2038c04d015e0cac00085f50076260c2b080b700e20a7c07240719306033c1c382ab05220a3c08d8445104a04fc09b81af04f201c2067d02d053a3f2415c40b78ac20c5c19585f70bea156c1858ecf04ca3adc00883e1001609142198441016e0d64769844501a6263450f8a1d019e2892069c0d301ce28ec5208a49019f033c5ed40e795ca0b24042819681a721e44cb85fb131d02de4c1838705560adc0a340afa32a000401d804d015e0cd42fa856108b20b348908fcb06ed02be000804d015e40b42c840af8076000402680af0bea002419a856108b20b348908fcb032102be000803b066a0e1402685f70bea260c2b0852108b2448408b847109ce002c00c816b0421013601d80011eea0132029c20b01490136000803b0ace152c1f083fb080644cc339804d02ca042a026c33f00770004179803a80970f341bc403ba32a00042b2804b053e000413b80530076013428b81c71f6d013611183ff03a6061a01dc053064e0584000827104ee012c14f804d06160ddc07a8383068219cc2ad83ff080600ec0378093036e0f8201dc6a7067a01f401d80d31a5e35148358c7c81271cdc53f88a711a60f841df80b680a7000402586730672024c1b984e700a5024e1bb8351059a0dfc0f4404d81ca0d2419c835f059a01240a0837680974654000856500020bcc02580010ac6139c0eb404b81260c9c0b98673000209dc1558563062e012c026840b07c242c40a3808d884615f2026c563062e19cc22082a3047e0e0c0a3404b800209dc1558563062e024c19381730ce6156c18584cb07fe100c1f083bf00960c3c36f804d00de00241b381590b06424c5458ad3016e2b8a026cec101ce02bc14b404b811a16842ce817b151a425c0c0804d06a6012c2be409382e619cc000827705560c2c19c8563062e024c07b844108160f84857842304d103de13b8563067219cc15182690295024e29086730ab6100c07b819300de18ac0048185012625720c9c385022d03de07b80e882e7000413b82ab04e20a3c3f6814b83220a5418982ad0806014a0a3c14908e104ce8d18478821f36bc6c18ca30d9e39a207bc73714fe234c225893081d303a46f0404b884e012a074cdff05d6352205bc5b70936052c2478133016d001e00390c51739034e86280e903c102764468889038a21f2000c0011faa027205dc0bb133102768ca91510002027419683230662043c1ba836f05520a9427f83e507ce034c201834304360e9c1ae830481a705f40e4409da32a45441f3800101ee0c94069810f06ea0e5c1b7829f05520a941c0844107320c2c030814707ca17e475b85a502e60d1c208809d1402290451484a31422196c20d4173873206641e78201057201b20a3c30b01ff05f40a840f787ce034c087833b00020dd41b783590616110426180f7148603dc24c8061132a438c098852103d903de17f80f7037e087c284874d0ed60d745259077142903de030853702a2438c38a874f0e9a1a943c186ab0ed608744cd8a2d02e62a3c07b82f681a7454408782a505020004197832106ea0dbc154835906160f9c123844108060fec07f83e50c060efc2ab8745040a06cc4be89e111f22a6458b8abd15e2085c1be814712f2064c27880d30ce106ce2758213043e097c0d98985163a2be454f8ac512f2034c1be814709d1097e4e889e50586121c4bc4213911a240481588ce840b0f942ab8317039e08141829167071a117409785a504ce13dc10984d115262b0455a4213957e10c4588420589420c1446a845d121a07e410241b389a60c1207fc0ff02fa073a07fc1bf036625f44f08a99157a2bc410b80fe83670bfc10f85090e9e1b9412f82c30366084c4a842c392260bd44d9425f930a27a46388a9e81ff04c41be814709e2034c07f41cf85f60c041c9887d02e2))) (q (q (ReplayFast.packedGroup 6 0xc74498408d9b9a37741768cfe810f067c054407d9d36009203ac0fb0c11017612e8288807b03ac21740018032000413d8003007a0cc419181831eea209201ec019000209ec01e85f51ee900f6000801904f6000c0c1803d0656209201ec001003209ec01e800280670644147824c803300640008075006601740018183066202ca02ec03300ea0cbc87d403380020064043800100ba01f400c803280fb000400c807d010f0274001407d80020064137806507be100c099407580ba1924000801900ea000c0c18a3d00af0f7c20183fb00ad01d603a805d010e00641ef8403088215f47b983290695007639b828b003901d6000809500ea023400140758002006402e8087006709d41ef80d9080e1104037857d0d4e18ac0d2853900fa01d42eb81ad0abe35143b480332165021e02e800100320d6c043818307be100c79480ac8167016c1ef40ad8002021c00c809d87be100c046c18308f1021e02e800106b602540468597000609bc0328083010e11ca04ac01904550236000800304de019402e835b16a20b3c19c4087827223ca038c1fd1a8d0176000801907be100c02e807100b6021c001832b0695021e00c83df00ba01c402d85ed000209bc2ac82f880e3017400c83f907bd017600c80010306000c137805d01ae0be400080190306000c02e832907be100c07a405d80320f7c201844700e243ec000818300ba0dd40d14071800200641ef8403080e060c001807b088e43ec000818300ba068c11381dc80bb00040c1800304de006419c8673078a07a42ac81a080770bc4217402389221cdc53f89310046093408040198002006401d81830a9e162200cc03b0c920004001826f003208d45cd8064803300ec2a783170b3200ec2a7800100ba0064046800307b201c420480bf0266148a038c003062e102c27382b304210196041852305220aba01dc001009e0004038803b030601941958825066601047cc895505f20f2c036c02b08b501ae01282f107e5019687d80010076060c032832305dd0196000803b011600f60c18087066d00ee03580950be63f3c038806b012a00ec000800304ea17b42f98329065e017417c83cb21323aa41a5817904060ee400f840909ce0d44077823700d900ee000800304ea1694041832f04de0c2c1c387ed05760afc202828f07720a7c15081f3007a181449e80650922064400482ad05b200e407d84f50076236204ac001000601ac194882500d600040018083065223cc0ef8fca811f08dc281843f02d101ae87d8001000601ac19082ef0002000c03583210106023a049c0b7030a0b1c4ae408f951a23cc113831480d70ce4035808788ea08f423c406b877e01c404383390002000c13a806b0616148404781a508b6024c33983130796064c18b409381063fcc479408f926229fc04488d31fe610645b34089806e24c453f873709420982043c0010006020c137848d080901d66f990c51a9d01c61ec800080db0aac85c8355218d013e0448087000501260f585b0806f29fc2d48023833a22da003c34905a20aba000c00109ca001a000c007018a001c53380070002156c185816704e209dc2b1802305420aa478f8409080e02fc0658401062e08bc1f0850b0a1a01b400583bf0cae18e431e81ef03e601241ab8ec10012116c31580ad11fa00dc027849f087202ca011c0071faa000400381670ac6008c18b84e1045e45841bb406d85760abc0b78649173501264988a7f01da234a011c001000e059c2b1827704e20aac18b8447004608bc205850b0a1a18f40f982bf22c242ba011c4e1000f001c0638007019a008a01fc1cb0355008e0038001004600fc198832d0ace101c086403f8046001c000803f0bea0cac20480f4807f00040038407000a001c06580bf080e102400082a70542008c154830b0ac60c9c18b855b07c2002c0b7809308b618ac052800909fa0d9a011c0070002008c2fa84090905008e00380cb081223cc8b3400b876612b2003d195000e000400585f5064a033c000800b0bee001c1c081e5065e0c942fa89470ac211640118049118e23540ab83c903e208041d0829f06de0ae401f40498616001c005894700020cbc2fb81e5070217bc2fa83250ac2008c222806d0ab603fc208804909da24944ca8a411472438c098865b0c16134408a40498822087c0cd81e308761d74316856f1f1601d41ac847108060122036c001001617dc00381e5065e17d44a38561088a013202cc40308820164238404d90c6229444f8879113a438c098819b0cba0db489e402384ca3adc0b5804c801700040058277205a3dd42b3854b0099002e0038001004615540058323045a09ca005c023067614843bf80010046001c7af806d02fa000401180070616002c1918521030a0542005c5670a9615547ba833b1ece0f84026800b08660fec09b847108ce18a40e480950606126c109406d86ea027415540238002158c1388007065a0c841c0855b0616023c14f836f072e0dd403683e108660c5c220840307f6231c8b3812f00460344038857d03d6051a038c95d05760ae42b7864503f6131c03882ff0496087c2c083630eea12743a98aff20c22c2a038c225042e0e9424f84f7160a3fac57d406d800e023c1ba839706de0a7c1ac80010ac609c4196832107020c2c038831701ce0c5c1eb855b01a2116c06988d508ba) (ReplayFast.packedGroup 6 0x4c00480010016004400a856504fe3aac12b82f88023004c023829d001600240008015223e0e542b285af1e6600b418b8399002202ac03d86810ab20f2c047813915de11da00dcdd91bae13f46ea40138012000400580150aca16bc17c801304fe00cc12b80de80270024000801500160be4008807b073202ac2b28f33005a00ec2d78395053a0a9c1219139046e1a040788529024e01f4050801a8023159417e80c2801b09f484383e080130034004800b002204dc09f90fb0b5e0be41ad805d09090046006800b0002062c0408079001200442d782f900760d6c8028289029a06240f9852d04b60b52008c5b11ee63dd48b3805b0bd20ffc009400d80120004005800d002a00ec8028488801b000c00480110002002c00a85d1072a16bc18b8195073200ec22c80270cda40141f383e5055644e4219855705220644030839102ea0752004c00b00020044006906d130643ec2d7800900620c5c2df8561080e0ad461283df0aae014a004c00b00020044006906d130643ec2d782ab062e0e6401d84591ece0ad408d863d0c82002403c809f00a6155c02b40538ab20f2c1ec806c801341b40c583e708de0fec0298008806316bc18b80278ac22bf2006c003002200040058015072a0be44c1856107ca3e7c3158009079e003200ad0fb001500460058001053a3e64289818b002a43ec122801105f214941a4825b1ef9005600582450a260a9c7cc829d0002143c01385250a723dcc89c85d107320e5422c8031017a309400a898307ce0f9411b83fb080605b408981210c52064204ec56304a609fa034cdcf1bb61d646434033895e09fc2ab83de805309fc1ee827c8047265443c899b03360c1200ccb9704ae448200ac107034d002e00c80150016008c06b80671de5008e0058019002a0004836811b01ba260c4b280cd0046034c0144023851e02cc2aa89c0801700640008015001600cc15380228067002c14e8019000200540458f2720da046c0b083e704da158c07281e7013a0d94067819080470a74045818b026e04fc793815d08060fec2208471007e008c13680688017006400a80010116062c09b813f20da046c13e800b01ba031401980370529002e1428563095e09f41558407019602fc1f081c10016031a00cc0190aca158418b80c90a260842068c0b901d5027e04f8378819300642b2856100020e54068839920d203241ff81d681a3100c0eb4019803217fa064c0dd130610f406840bd8cda1802021c18b22ce062404083ff068900ee1cc80430c0100a601484712242038c0ef4029827e04dc13c83870806019c23583df007601e40a9831f005101f6165807c80d30fec1eb8068816f02f47c4409989f60bfa027c04f232902361c183ac811314cc5f14065896222ea028c3690975005600a800300a2101c0024051802a000c0338001000a0fec032839b073a07bc0f88639098e11c402890f680cb0054001806700ca0a740008005088e022408180d50066058a044cea708e201443bf80da80cf100c002406585560054289801500060fe4002403f82020142011c6fb0505005601180150246139401f8001183500fe00a8023054e000414e8ea71d4211c4028803f011204a415c893f01fa026407b403f87f607fa00ac0650046120c03280150046019c1c0803e80cf02f40338339070a00fe05e80c908f204cc01f852307c1019e23c813301f2148c1f0806704f901ae0d1847880cb008c00a840b02660194238403b8af600ec03540658b460c5c2b183e707be148c11d83f521ed00560008023002a020c142856303ad0056000802300ca306c00a4065880e0aac00084470882008c3398065127e02347538015802a11e2032c0d501c200dc09980c500ca09f2046c12904ae15441c4408984da3d5c1f340238112102420183ff00020a74121802318360e741cd863b03e2045c088810f031e023407680b6822f049c135826d07cd02de05b80fb00720c4c78e408da1f20232011c4e10112000420183ff0996045c2738023085a036405b82210626383a08bc08d09ce43e207bc095006e38c2011c0950045022604480010806063c06d839b03e20e7431d80cd01ee037404980510929022604480830002139c09640898002100c08a827d062e13841f0909b09ce19cc06880dd022e0c3c2bd8088825b23cc0664127837204a208ac56307c6155c140403b879a00ea088c39d18660e6a087c39d073618f4838410d835208cc4a7410b930601b2080c1f904020b4a07ecdcd197a37640dd803481f714fc118843b0a7e0b6c11840f9828204e401240f185ae03c416a40f7a0a629a454640ef927e036412b857d071103b62298ff5058e4002075cdcf197a36c46438ddd05323752073c24704ae094c12a40e19aba431470d40cd81c20334073829b19d5039e17082df19e9038607082e91aba0bb467440d9820602b449f40d781163e6205ac63b016900d66d88cbd1bba373c01a828c81a3034411482e105ca358a069cf5f0aaa0d22068c22902223552002c00507cd033e20e8356815b02b44ed86430c9207a205bd0f9230d02760008a7f114e0c4405b408d813a0232066c2e305ba0b9468e40c782de421a062c291071d02de01b824d1c1d02ce1cf8033038502b634b824f05220a7413e83090106055204ec09d1a120b7c6f3409d85c20b9c680409594fe)) (q (ReplayFast.packedGroup 6 0xbc0d882b318f9002e0198316800f0004002800300120aa414f82a5000e058404583e1022a0034074800f002203844e280ad164a01bc339800a802300dc09d816e801f022c142827d1fbe08b408e8eb100ed0036095851905ca35b477680731901001e000800905520a7c1528007001a003c1ba836f0746004413080131f1e03b44358092802703ec470803909320c7418d810d0352140427e807480230c4c1728f8f01da21ac0498cb71ae2022469f400d800e0004002800300120aa414f82a501c2003401b8f8f013a0c4c2228010801b000400482a500061314002829f07460c4c7c7809310d60f2405a800d1722020c313400780020014001800905520a9428c812b001e0dd41b783a3000e0922008c4e11f9e3ac4551400f81b20252003c2b305ca001c77680ae800f0c7417285a91dda21da002d0fb00120a9400180a700020aa414f83fb080611c4099800501163c9c0ae813f068a0a14054841722410016223800f0ce600241528003014e0004201847108820fec014824716ee04bc21982a9053e00140d881cd038e2f2402f8371007e03bc0438035075e0072002c007088e003c339840307f6002400182a5014e0004014824716ee04bc21982a9053e0d641bb806b06820a14257856307ae231c02c80ad01b2001400b4007801e0fec00482a50006029c000802905520a7c00384c504a203641bc808b1e4e0574054400f80120a940018001080611c4014836f0031001e315803704c100164ae818501ce0b2422284130c5e0264007806315b5000e003800100120a7c1528005000601e404083dd07b600442b0894712aa0c5c009801f1722005409e810a802b166423f4013804a0b441bb8135040d0046003800507ba000c53b8007000a0f6c1ee80090006000414f82a501a644cc7ba8011130601b401e8044802300040048005000608b478086390cae0dbc1ba800707b60f7414f85671ebe15247e3913300f20aa41ac8043025e00f41bc802b0036136c03f400b8712079a002c007000200142b0800b062e0e642cc906880170014000802100220024152829f05520004005801303163c9c0ae8ec51306116c0158f87009610ba009c007000a1584009802b05f2002c003800500120a7c7c781190022260c15282a900021584022802303a602dc00a80b9028214a2011c31705520a7c0de80d08027004400482a5053e001c005800500260aec4c1845a802300040088004804318f401d40138ac204941f0811f060e44844614005800a002e223800700161584000800908060c5c00980210046166407a40239d4a06f2010c0070016158417c8013000e002c2b08317080611041eb800100120aa414f82a506b211fc010862b014a231c20884a9088a0214186831900690086003856100120a7c4c182bb0212001c2b083170b5e111438f401380160004008c66f0075002e003843300020024154829f054a034c2b38f5f0aaa059c2a485b100163f1c759818a8017002c4c1862b008a130c759400b86b20dd41b7800b00c205f455c877f098604c479c84ff0132006a003c001000e002400980030bfe0e640088955184a00b414f82a505f20f7c011804100a5004600080070012004c00185ff184a020403c82a9053e0a9421983d907f6100c2238055068a04142ff85a5184a251c2e880111306098c3158539004207fc03881ad1bda11f40514017997a35046d88dd306f6373a008c017027a0ddc1658010800f004c001800714ee0024000800700260a941ef804108b6030487d81c28047000c1ef80f31172047c0328152800f111c01180130012000c040807900020aa41fd84410806008414f8673054a0ddc1c18027000e260c02481c304b1009e00182a9089e19cc1bb802722ce04dc1bc827902bd009e1a8809a8047004c004800301020004154829f06de08b41fd8403068a062410490fb03ad006e27f80bb0f36003c2a382188027004c0008009053e006c0ae8c251d8a062c2ff83e5117226c4755401b87ce111c00080130012006c0ae8f2705520a7c33983fb08820f94054818b029e0c7c1bc8bb506ee079c07283d3083a15f4046401b87ce004c0048001045a0aa414f818b031a0fec09f83448027004c1f340158036056c44f40138026002400a837500020a9414f905707f6110420185ff1e663efc1f285d105f216bc18f8539079e0d244c1862b014a01a425483190619004e004801506e60dd400082a90206004c0ad8001001200541ba83730026040c154829f07f6100c22380230b62076456f877f0282040446a4023801200541ba8447086600041528403020606c4154829f06b203841b58035091607dc4b2401587ce000400482a505520d6400a83fb0882100c2238399004e0ddc314804d0bfe0f940be82f9060a008c1e780850821009e0008a80802b10cc00482a5055200542d285b11ee60fec201844708c2002c04b8023004e0c1200ac009054a0aa400a810300ce111c1b580fe804f133c0cd8a3e802b10cc0008009054a0aa41d1800b00ce0dac0be4013914a225443188a3112e16a4306805080230e0c15e826503e608042928eb30311002e4528215113d0026005800100120044045818b21f615947998f27050a0a741ab84888023002400a80010022002c009809d05f1004e004801500020044005829d223e0be412982ba8023) (ReplayFast.packedGroup 2 0x13c003800300120a9400285650002002c2cc85fe800f001400185650002002415285ff04fe16bc17c800704ae3aca003c009054a000c00285650002100c2ff827f05f211cc12b81de800b43ec00482a5000e1a9c000800500060aa414f845b034a02c402282e5195a34dc6a280910482))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28327 : (runProg 6 (evenMask 217) (s28327,get4 s28327 0) p28327).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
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
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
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
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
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
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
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
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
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
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h20 h26 h86 h88 h89 h90 h100 h102 h106 h108 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u25 := (R u89 Z1235 89)
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u117 := (R u118 (R u102 (R u86 Z2789 86) 102) 118)
  have u120 := (R u118 (R u102 (R u86 Z2795 86) 102) 118)
  have u114 := (R u118 (R u102 (R u86 Z2798 86) 102) 118)
  have u126 := (R u118 (R u102 (R u86 Z2799 86) 102) 118)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u89 (R u65 Z857 65) 89) 113)
  have good : Claims4 f s28327 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4248 u20 20),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z751 79),(R Z5243 u20 20),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u118 (R u102 Z1960 102) 118),(R Z6392 u88 88),(R u118 (R u102 Z1960 102) 118),(R u118 (R u102 Z1960 102) 118)⟩,⟨(R Z3122 u108 108),(R (R Z7558 u88 88) u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u100 Z182 100),Z4757,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R Z1019 u88 88),(R (R Z5507 u120 120) u126 126),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2193,Z6757,Z2193,Z2193⟩,⟨Z3326,(R Z7811 u108 108),Z3326,Z3326⟩⟩,⟨⟨Z377,(R Z4903 u126 126),Z377,Z377⟩,⟨(R u89 Z1371 89),(R Z5857 u120 120),(R u89 Z1371 89),(R u89 Z1371 89)⟩,⟨Z2472,(R Z7084 u88 88),Z2472,Z2472⟩,Z3620⟩,⟨⟨Z603,(R Z5054 u120 120),Z603,Z603⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6128,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2880 u54 54),Z7272,(R Z2880 u54 54),(R Z2880 u54 54)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4504 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u15 Z768 15),(R (R Z5265 u20 20) u120 120),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2010,Z6500,Z2010,Z2010⟩,⟨(R Z3202 u54 54),Z7659,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4781 u20 20) u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u118 (R u86 Z1112 86) 118),Z5655,(R u118 (R u86 Z1112 86) 118),(R u118 (R u86 Z1112 86) 118)⟩,⟨Z2261,(R Z6844 u98 98),Z2261,Z2261⟩,Z3432⟩,⟨⟨(R u89 (R u65 Z440 65) 89),(R Z4931 u20 20),(R u89 (R u65 Z440 65) 89),(R u89 (R u65 Z440 65) 89)⟩,⟨Z1425,Z5890,Z1425,Z1425⟩,⟨(R u49 Z2520 49),(R Z7130 u98 98),(R u49 Z2520 49),(R u49 Z2520 49)⟩,Z3680⟩,⟨⟨(R u79 Z647 79),Z5091,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1656 u88 88),Z6188,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 (R u89 Z2956 89) 113),Z7340,(R u113 (R u89 Z2956 89) 113),(R u113 (R u89 Z2956 89) 113)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4648 u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z5307 u20 20) u120 120),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u102 (R u100 Z2057 100) 102),(R Z6556 u98 98),(R u102 (R u100 Z2057 100) 102),(R u102 (R u100 Z2057 100) 102)⟩,⟨(R u127 Z3252 127),Z7697,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u86 Z285 86),(R Z4835 u120 120),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1181,(R Z5705 u120 120),Z1181,Z1181⟩,⟨Z2342,(R Z6952 u88 88),Z2342,Z2342⟩,Z3495⟩,⟨⟨(R u106 Z503 106),Z4987,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1447,Z6016,Z1447,Z1447⟩,⟨(R u49 Z2607 49),(R Z7203 u88 88),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3733⟩,⟨⟨Z695,Z5143,Z695,Z695⟩,⟨Z1783,Z6248,Z1783,Z1783⟩,⟨(R u127 Z3050 127),(R Z7446 u98 98),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4044⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4733,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z965 u81 81),Z5458,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u106 Z2115 106),Z6660,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3269 63),(R Z7734 u98 98),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z334 79),Z4881,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 Z1301 26),(R Z5749 u126 126),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u106 (R u102 Z2385 102) 106),Z7026,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,Z3572⟩,⟨⟨Z565,Z5030,Z565,Z565⟩,⟨(R u26 Z1506 26),(R Z6062 u98 98),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u100 Z2681 100),Z7239,(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3774⟩,⟨⟨(R u15 Z727 15),Z5188,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R u100 (R Z1866 u98 98) 100) u108 108),Z6308,(R (R u100 (R Z1866 u98 98) 100) u108 108),(R (R u100 (R Z1866 u98 98) 100) u108 108)⟩,⟨Z3093,(R Z7515 u88 88),Z3093,Z3093⟩,(R Z4124 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4348,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z755 79),(R Z5247 u20 20),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u118 (R u102 Z1970 102) 118),Z6460,(R u118 (R u102 Z1970 102) 118),(R u118 (R u102 Z1970 102) 118)⟩,⟨(R u63 Z3126 63),Z7636,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u100 Z186 100),Z4764,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1037,Z5602,Z1037,Z1037⟩,⟨Z2204,(R Z6795 u88 88),Z2204,Z2204⟩,Z3359⟩,⟨⟨Z390,Z4910,Z390,Z390⟩,⟨Z1392,(R (R Z5861 u120 120) u126 126),Z1392,Z1392⟩,⟨Z2479,(R Z7094 u88 88),Z2479,Z2479⟩,Z3637⟩,⟨⟨(R Z614 u108 108),(R Z5060 u20 20),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1606,Z6140,Z1606,Z1606⟩,⟨(R Z2885 u54 54),Z7277,(R Z2885 u54 54),(R Z2885 u54 54)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4512 u126 126),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u79 Z788 79),(R Z5288 u20 20),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2024,(R Z6516 u108 108),Z2024,Z2024⟩,⟨(R u63 Z3234 63),Z7669,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z244,Z4801,Z244,Z244⟩,⟨(R u118 (R u86 Z1122 86) 118),(R Z5662 u126 126),(R u118 (R u86 Z1122 86) 118),(R u118 (R u86 Z1122 86) 118)⟩,⟨(R (R Z2268 u36 36) u42 42),Z6892,(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,Z3451⟩,⟨⟨(R u89 (R u65 Z449 65) 89),(R Z4935 u20 20),(R u89 (R u65 Z449 65) 89),(R u89 (R u65 Z449 65) 89)⟩,⟨Z1429,Z5960,Z1429,Z1429⟩,⟨(R u113 Z2537 113),Z7146,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3690⟩,⟨⟨(R u79 Z658 79),Z5100,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6196 u98 98),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u26 Z2978 26),(R Z7355 u98 98),(R u26 Z2978 26),(R u26 Z2978 26)⟩,Z3958⟩⟩,⟨⟨⟨(R Z87 u98 98),Z4688,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R Z939 u20 20),(R (R (R Z5311 u20 20) u120 120) u126 126),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u102 (R u100 Z2069 100) 102),(R Z6568 u98 98),(R u102 (R u100 Z2069 100) 102),(R u102 (R u100 Z2069 100) 102)⟩,⟨(R u127 Z3257 127),Z7704,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u102 Z291 102),Z4843,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1202,(R Z5729 u120 120),Z1202,Z1202⟩,⟨Z2347,Z6976,Z2347,Z2347⟩,Z3505⟩,⟨⟨(R u15 Z519 15),Z4996,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1471,Z6032,Z1471,Z1471⟩,⟨(R u113 Z2622 113),(R Z7208 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3756⟩,⟨⟨Z704,(R Z5147 u126 126),Z704,Z704⟩,⟨(R u100 Z1796 100),Z6260,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u127 Z3061 127),Z7478,(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4064⟩⟩,⟨⟨⟨Z139,Z4739,Z139,Z139⟩,⟨Z998,Z5462,Z998,Z998⟩,⟨(R u106 Z2168 106),(R Z6680 u108 108),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u63 Z3273 63),(R (R Z7749 u98 98) u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4891 u120 120),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1305 26),Z5824,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2401,Z7041,Z2401,Z2401⟩,Z3579⟩,⟨⟨Z583,(R Z5035 u126 126),Z583,Z583⟩,⟨(R u26 Z1513 26),Z6088,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2712 49),Z7247,(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3800⟩,⟨⟨(R u15 Z735 15),(R Z5192 u126 126),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1871,Z6328,Z1871,Z1871⟩,⟨Z3097,(R (R Z7522 u88 88) u98 98),Z3097,Z3097⟩,Z4176⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4368 u126 126),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z760 15),(R Z5254 u20 20),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1980,(R Z6473 u108 108),Z1980,Z1980⟩,⟨(R u127 Z3162 127),(R Z7643 u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4769 u20 20),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u86 Z1052 86),(R Z5640 u120 120),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z2236 u108 108),Z6822,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3378⟩,⟨⟨(R Z403 u88 88),(R Z4918 u120 120),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u26 Z1398 26),(R Z5865 u126 126),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2504,Z7112,Z2504,Z2504⟩,Z3644⟩,⟨⟨Z618,(R Z5067 u20 20),Z618,Z618⟩,⟨Z1630,Z6156,Z1630,Z1630⟩,⟨(R u49 Z2929 49),(R Z7284 u108 108),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4540,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u79 Z792 79),(R Z5299 u20 20),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2029,Z6532,Z2029,Z2029⟩,⟨(R u63 Z3240 63),(R Z7681 u108 108),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4809,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1153,Z5694,Z1153,Z1153⟩,⟨Z2312,Z6908,Z2312,Z2312⟩,Z3458⟩,⟨⟨(R u26 Z471 26),Z4955,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1439,Z5984,Z1439,Z1439⟩,⟨(R u49 Z2545 49),Z7181,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3703⟩,⟨⟨Z671,(R Z5124 u120 120),Z671,Z671⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6212,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R (R Z3013 u90 90) u114 114) u126 126),(R Z7399 u88 88),(R (R (R Z3013 u90 90) u114 114) u126 126),(R (R (R Z3013 u90 90) u114 114) u126 126)⟩,Z3992⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4704,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z949,Z5439,Z949,Z949⟩,⟨Z2096,Z6592,Z2096,Z2096⟩,⟨(R u127 Z3261 127),Z7712,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4851,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u89 Z1280 89),Z5739,(R u89 Z1280 89),(R u89 Z1280 89)⟩,⟨Z2358,Z6983,Z2358,Z2358⟩,Z3524⟩,⟨⟨(R u79 Z544 79),Z5000,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u89 Z1480 89),Z6042,(R u89 Z1480 89),(R u89 Z1480 89)⟩,⟨(R u113 Z2633 113),(R Z7214 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3761⟩,⟨⟨Z715,Z5170,Z715,Z715⟩,⟨(R u100 Z1800 100),(R Z6276 u108 108),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z3071,(R Z7503 u88 88),Z3071,Z3071⟩,Z4100⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4747,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1005,(R Z5496 u120 120),Z1005,Z1005⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),Z6708,(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,⟨(R u127 Z3300 127),(R (R Z7754 u98 98) u108 108),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z353,(R Z4895 u120 120),Z353,Z353⟩,⟨(R u26 (R Z1311 u25 25) 26),Z5833,(R u26 (R Z1311 u25 25) 26),(R u26 (R Z1311 u25 25) 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7047,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3595⟩,⟨⟨Z588,Z5045,Z588,Z588⟩,⟨Z1529,Z6100,Z1529,Z1529⟩,⟨(R u63 Z2814 63),(R (R Z7252 u98 98) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3829⟩,⟨⟨(R u79 Z743 79),(R Z5214 u20 20),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1899 102),(R Z6356 u88 88),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z3108,(R (R Z7527 u88 88) u98 98),Z3108,Z3108⟩,Z4184⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4460 u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u15 Z764 15),(R Z5260 u20 20),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1993,Z6492,Z1993,Z1993⟩,⟨(R Z3198 u54 54),(R Z7649 u98 98),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4776 u20 20),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u86 Z1107 86),Z5648,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z2241,Z6832,Z2241,Z2241⟩,Z3403⟩,⟨⟨(R u1 Z424 1),(R Z4924 u20 20),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u26 Z1406 26),(R (R Z5870 u120 120) u126 126),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u49 Z2512 49),Z7122,(R u49 Z2512 49),(R u49 Z2512 49)⟩,Z3661⟩,⟨⟨(R u15 Z632 15),(R Z5071 u20 20),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1651,Z6172,Z1651,Z1651⟩,⟨(R u113 (R u89 Z2947 89) 113),(R (R Z7310 u88 88) u98 98),(R u113 (R u89 Z2947 89) 113),(R u113 (R u89 Z2947 89) 113)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4628,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5303 u20 20),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2040,(R Z6540 u98 98),Z2040,Z2040⟩,⟨(R u127 Z3248 127),(R (R Z7692 u98 98) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z275,Z4827,Z275,Z275⟩,⟨(R Z1176 u88 88),Z5700,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2328,Z6913,Z2328,Z2328⟩,Z3465⟩,⟨⟨(R u106 Z492 106),(R Z4963 u120 120),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R Z1443 u90 90),(R Z5992 u98 98),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2594,Z7193,Z2594,Z2594⟩,Z3724⟩,⟨⟨Z689,(R Z5135 u120 120),Z689,Z689⟩,⟨(R (R Z1735 u36 36) u38 38),Z6230,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u63 Z3037 63),Z7425,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4028⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4720 u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z960,Z5443,Z960,Z960⟩,⟨(R Z2108 u42 42),Z6628,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3265 63),(R Z7723 u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4856 u120 120),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R u89 (R Z1286 u81 81) 89) u90 90),(R Z5744 u120 120),(R (R u89 (R Z1286 u81 81) 89) u90 90),(R (R u89 (R Z1286 u81 81) 89) u90 90)⟩,⟨(R u102 Z2376 102),(R (R Z6996 u98 98) u108 108),(R u102 Z2376 102),(R u102 Z2376 102)⟩,Z3563⟩,⟨⟨(R u79 Z555 79),Z5008,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1500,Z6054,Z1500,Z1500⟩,⟨Z2645,(R Z7233 u108 108),Z2645,Z2645⟩,Z3765⟩,⟨⟨Z720,(R Z5184 u120 120),Z720,Z720⟩,⟨(R u100 Z1851 100),Z6292,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z3086,(R Z7508 u88 88),Z3086,Z3086⟩,Z4116⟩⟩,⟨⟨⟨(R u100 Z176 100),(R Z4751 u20 20),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1012,(R Z5503 u120 120),Z1012,Z1012⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),(R Z6721 u98 98),(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,⟨Z3320,Z7775,Z3320,Z3320⟩⟩,⟨⟨Z366,Z4899,Z366,Z366⟩,⟨(R Z1364 u25 25),(R Z5837 u126 126),(R Z1364 u25 25),(R Z1364 u25 25)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7073,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3616⟩,⟨⟨Z593,(R Z5050 u126 126),Z593,Z593⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6108,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 Z2850 127),(R Z7260 u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3847⟩,⟨⟨(R u79 Z747 79),(R Z5220 u20 20),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1952 102),(R (R Z6364 u88 88) u98 98),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R Z3118 u108 108),(R Z7539 u88 88),(R Z3118 u108 108),(R Z3118 u108 108)⟩,(R Z4224 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4252 u20 20) u126 126),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z752 79),(R (R Z5244 u20 20) u120 120),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u118 (R u102 Z1964 102) 118),(R Z6400 u88 88),(R u118 (R u102 Z1964 102) 118),(R u118 (R u102 Z1964 102) 118)⟩,⟨(R Z3123 u108 108),(R (R Z7560 u88 88) u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u100 Z183 100),Z4760,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R Z1021 u88 88),(R Z5508 u126 126),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2198,(R Z6759 u108 108),Z2198,Z2198⟩,⟨Z3351,(R Z7824 u108 108),Z3351,Z3351⟩⟩,⟨⟨Z378,(R Z4904 u20 20),Z378,Z378⟩,⟨Z1375,Z5858,Z1375,Z1375⟩,⟨Z2475,(R (R Z7085 u88 88) u98 98),Z2475,Z2475⟩,Z3632⟩,⟨⟨Z605,(R (R Z5055 u120 120) u126 126),Z605,Z605⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6130 u98 98),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2882 u54 54),(R Z7273 u108 108),(R Z2882 u54 54),(R Z2882 u54 54)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4505,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u79 Z785 79),(R Z5266 u20 20),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2015,Z6504,Z2015,Z2015⟩,⟨(R Z3203 u54 54),Z7661,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4782 u20 20),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u86 Z1119 86),Z5657,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z6864 u108 108),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,Z3433⟩,⟨⟨(R u65 Z441 65),(R Z4932 u20 20),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1426,Z5942,Z1426,Z1426⟩,⟨(R u49 Z2524 49),(R Z7131 u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3684⟩,⟨⟨(R u79 Z648 79),Z5097,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1657 u88 88),Z6190,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 (R u89 Z2958 89) 113),(R Z7343 u98 98),(R u113 (R u89 Z2958 89) 113),(R u113 (R u89 Z2958 89) 113)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4676,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u86 Z902 86),(R Z5308 u20 20),(R u86 Z902 86),(R u86 Z902 86)⟩,⟨(R u102 Z2058 102),(R Z6558 u98 98),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u127 Z3253 127),Z7699,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u86 Z287 86),Z4836,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1190,(R (R Z5706 u120 120) u126 126),Z1190,Z1190⟩,⟨Z2343,(R (R Z6954 u88 88) u108 108),Z2343,Z2343⟩,Z3496⟩,⟨⟨(R Z506 u90 90),(R Z4988 u120 120),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R Z1468 u25 25),Z6020,(R Z1468 u25 25),(R Z1468 u25 25)⟩,⟨(R u49 Z2608 49),(R Z7204 u88 88),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3735⟩,⟨⟨Z697,Z5144,Z697,Z697⟩,⟨(R Z1787 u36 36),Z6250,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 Z3051 127),(R (R Z7448 u98 98) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4048 u126 126)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4734 u20 20),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z966 u81 81),Z5459,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u106 Z2116 106),Z6664,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3270 63),(R (R Z7736 u98 98) u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4882 u126 126),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 Z1302 26),(R Z5750 u120 120),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u106 Z2387 106),(R Z7028 u108 108),(R u106 Z2387 106),(R u106 Z2387 106)⟩,Z3574⟩,⟨⟨Z579,Z5032,Z579,Z579⟩,⟨(R u26 Z1507 26),(R Z6064 u98 98),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u100 Z2683 100),Z7241,(R u100 Z2683 100),(R u100 Z2683 100)⟩,Z3794⟩,⟨⟨(R u15 Z731 15),(R Z5189 u126 126),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u100 (R Z1867 u98 98) 100),(R Z6310 u98 98),(R u100 (R Z1867 u98 98) 100),(R u100 (R Z1867 u98 98) 100)⟩,⟨Z3094,(R Z7518 u88 88),Z3094,Z3094⟩,Z4148⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4356,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z757 79),(R Z5250 u20 20),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 (R Z1972 u98 98) 102),Z6464,(R u102 (R Z1972 u98 98) 102),(R u102 (R Z1972 u98 98) 102)⟩,⟨(R u63 Z3127 63),(R Z7638 u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u100 Z187 100),(R Z4765 u120 120),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R Z1046 u22 22),(R Z5605 u120 120),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2205,(R (R Z6796 u88 88) u98 98),Z2205,Z2205⟩,Z3372⟩,⟨⟨(R Z400 u88 88),Z4915,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1394,(R Z5862 u126 126),Z1394,Z1394⟩,⟨(R Z2501 u108 108),Z7107,(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3639⟩,⟨⟨(R Z615 u108 108),(R Z5061 u20 20),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1617,Z6144,Z1617,Z1617⟩,⟨Z2912,(R Z7278 u108 108),Z2912,Z2912⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4524,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u79 Z789 79),(R (R Z5289 u20 20) u120 120),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2025,Z6520,Z2025,Z2025⟩,⟨(R u63 Z3237 63),Z7670,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z247,Z4802,Z247,Z247⟩,⟨(R (R u86 Z1123 86) u88 88),Z5683,(R (R u86 Z1123 86) u88 88),(R (R u86 Z1123 86) u88 88)⟩,⟨Z2295,Z6895,Z2295,Z2295⟩,Z3452⟩,⟨⟨(R u65 Z450 65),(R (R Z4936 u20 20) u126 126),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1430,Z5964,Z1430,Z1430⟩,⟨(R (R (R u113 (R Z2540 u81 81) 113) u114 114) u117 117),(R Z7147 u108 108),(R (R (R u113 (R Z2540 u81 81) 113) u114 114) u117 117),(R (R (R u113 (R Z2540 u81 81) 113) u114 114) u117 117)⟩,Z3691⟩,⟨⟨(R u79 Z659 79),(R Z5101 u126 126),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6200,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u26 Z2983 26),(R (R Z7357 u98 98) u108 108),(R u26 Z2983 26),(R u26 Z2983 26)⟩,Z3976⟩⟩,⟨⟨⟨Z88,(R Z4692 u126 126),Z88,Z88⟩,⟨(R Z940 u20 20),(R (R Z5312 u20 20) u126 126),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u102 Z2071 102),Z6580,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u127 Z3258 127),Z7706,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z4845,(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨(R u89 Z1273 89),Z5730,(R u89 Z1273 89),(R u89 Z1273 89)⟩,⟨Z2348,(R Z6977 u108 108),Z2348,Z2348⟩,Z3517⟩,⟨⟨(R u15 Z531 15),Z4997,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1473 u25 25),Z6034,(R Z1473 u25 25),(R Z1473 u25 25)⟩,⟨(R u113 Z2623 113),(R (R Z7210 u88 88) u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3758⟩,⟨⟨Z708,Z5166,Z708,Z708⟩,⟨(R u100 Z1797 100),Z6264,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u127 Z3062 127),(R Z7482 u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4072⟩⟩,⟨⟨⟨Z141,Z4740,Z141,Z141⟩,⟨Z999,(R Z5463 u126 126),Z999,Z999⟩,⟨(R u106 Z2169 106),(R Z6688 u108 108),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u63 Z3274 63),(R Z7750 u98 98),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4892,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1306 26),(R Z5825 u120 120),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7042,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3589⟩,⟨⟨Z585,Z5042,Z585,Z585⟩,⟨Z1516,Z6090,Z1516,Z1516⟩,⟨(R u49 Z2717 49),(R Z7248 u98 98),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3823⟩,⟨⟨(R u15 Z737 15),(R Z5209 u20 20),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1893 u38 38),Z6336,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z3099,(R (R Z7524 u88 88) u98 98),Z3099,Z3099⟩,(R Z4180 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4428,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z761 15),(R (R Z5255 u20 20) u120 120),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1981,(R Z6474 u108 108),Z1981,Z1981⟩,⟨(R u127 Z3163 127),(R Z7645 u98 98),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4771 u20 20),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u86 Z1057 86),Z5643,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2237 u108 108),(R Z6824 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3380⟩,⟨⟨(R Z405 u88 88),Z4919,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1400,(R Z5866 u120 120),Z1400,Z1400⟩,⟨(R Z2505 u108 108),Z7117,(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3647⟩,⟨⟨(R u15 Z621 15),(R Z5068 u20 20),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1631,Z6160,Z1631,Z1631⟩,⟨(R u113 Z2940 113),(R Z7286 u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4544 u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u79 Z793 79),(R (R Z5300 u20 20) u120 120),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2030,(R Z6534 u98 98),Z2030,Z2030⟩,⟨(R u63 Z3241 63),(R Z7688 u98 98),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4810 u120 120),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1154,(R Z5695 u120 120),Z1154,Z1154⟩,⟨Z2318,Z6910,Z2318,Z2318⟩,Z3460⟩,⟨⟨(R Z481 u42 42),Z4960,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1440,Z5986,Z1440,Z1440⟩,⟨(R u49 Z2549 49),(R Z7183 u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3716⟩,⟨⟨Z676,Z5125,Z676,Z676⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6216 u108 108),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z3018,(R (R Z7401 u88 88) u98 98),Z3018,Z3018⟩,Z4000⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4708 u126 126),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z950,(R Z5440 u120 120),Z950,Z950⟩,⟨(R Z2104 u42 42),Z6600,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3262 127),Z7717,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4853,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R u89 (R Z1282 u81 81) 89) u90 90),(R Z5740 u120 120),(R (R u89 (R Z1282 u81 81) 89) u90 90),(R (R u89 (R Z1282 u81 81) 89) u90 90)⟩,⟨Z2364,Z6986,Z2364,Z2364⟩,Z3525⟩,⟨⟨(R u79 Z545 79),(R Z5001 u126 126),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u89 Z1490 89),Z6044,(R u89 Z1490 89),(R u89 Z1490 89)⟩,⟨(R u113 Z2634 113),Z7227,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3762⟩,⟨⟨Z716,(R Z5180 u120 120),Z716,Z716⟩,⟨(R u100 Z1801 100),Z6280,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨Z3081,(R Z7504 u88 88),Z3081,Z3081⟩,Z4104⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R Z4748 u120 120),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1006,Z5497,Z1006,Z1006⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),Z6714,(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,⟨(R (R Z3316 u120 120) u126 126),(R Z7758 u98 98),(R (R Z3316 u120 120) u126 126),(R (R Z3316 u120 120) u126 126)⟩⟩,⟨⟨Z356,Z4896,Z356,Z356⟩,⟨Z1341,(R Z5834 u126 126),Z1341,Z1341⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7048 u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3613⟩,⟨⟨Z589,(R Z5046 u126 126),Z589,Z589⟩,⟨(R u86 Z1534 86),Z6102,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u63 Z2815 63),Z7257,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3830⟩,⟨⟨(R u79 Z744 79),(R Z5216 u20 20),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1901 102),(R Z6358 u88 88),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z3110,(R (R Z7528 u88 88) u98 98),Z3110,Z3110⟩,(R Z4188 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4464,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z765 15),(R Z5262 u20 20),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2001,(R Z6494 u98 98),Z2001,Z2001⟩,⟨(R Z3199 u54 54),(R Z7651 u98 98),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4778 u20 20),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u86 Z1108 86),(R Z5650 u120 120),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2248,(R Z6834 u108 108),Z2248,Z2248⟩,Z3413⟩,⟨⟨(R Z429 u25 25),(R Z4925 u20 20),(R Z429 u25 25),(R Z429 u25 25)⟩,⟨(R u26 Z1407 26),(R Z5871 u126 126),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u49 Z2514 49),(R Z7123 u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3663⟩,⟨⟨(R u15 Z634 15),(R (R Z5072 u20 20) u126 126),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1653 u88 88),Z6176,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2952 113),(R (R Z7315 u88 88) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4636,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5304 u20 20) u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2050,(R Z6544 u98 98),Z2050,Z2050⟩,⟨(R u127 Z3249 127),(R Z7693 u98 98),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u86 Z276 86),Z4832,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R Z1177 u88 88),(R Z5702 u120 120),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2331,(R Z6927 u108 108),Z2331,Z2331⟩,Z3467⟩,⟨⟨Z496,Z4964,Z496,Z496⟩,⟨(R Z1444 u90 90),Z5996,(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R u49 Z2597 49),Z7195,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3726⟩,⟨⟨Z691,Z5136,Z691,Z691⟩,⟨(R (R Z1736 u36 36) u42 42),Z6232,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z3042,Z7428,Z3042,Z3042⟩,Z4032⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4724 u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z961,Z5450,Z961,Z961⟩,⟨(R u106 Z2110 106),Z6640,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u63 Z3266 63),(R Z7724 u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4857,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u89 (R Z1287 u81 81) 89),Z5745,(R u89 (R Z1287 u81 81) 89),(R u89 (R Z1287 u81 81) 89)⟩,⟨(R u106 (R u102 Z2379 102) 106),(R Z6997 u98 98),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,Z3564⟩,⟨⟨(R u79 Z556 79),(R Z5009 u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u26 Z1501 26),Z6056,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2647,Z7235,Z2647,Z2647⟩,Z3769⟩,⟨⟨Z721,Z5185,Z721,Z721⟩,⟨(R u100 Z1854 100),(R Z6296 u88 88),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z3087,(R Z7509 u88 88),Z3087,Z3087⟩,(R Z4117 u126 126)⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4753,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1016,Z5504,Z1016,Z1016⟩,⟨Z2189,(R Z6726 u108 108),Z2189,Z2189⟩,⟨Z3321,Z7786,Z3321,Z3321⟩⟩,⟨⟨Z369,(R Z4900 u126 126),Z369,Z369⟩,⟨Z1366,Z5853,Z1366,Z1366⟩,⟨Z2454,Z7076,Z2454,Z2454⟩,Z3617⟩,⟨⟨Z594,(R Z5051 u120 120),Z594,Z594⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6112,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 Z2852 127),Z7264,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3854⟩,⟨⟨(R u79 Z748 79),(R (R Z5221 u20 20) u126 126),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u118 (R u102 Z1953 102) 118),(R Z6372 u88 88),(R u118 (R u102 Z1953 102) 118),(R u118 (R u102 Z1953 102) 118)⟩,⟨Z3119,(R (R Z7541 u88 88) u108 108),Z3119,Z3119⟩,(R Z4232 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4328,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z753 79),(R Z5245 u20 20),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1965 102),Z6452,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z3124,(R Z7565 u88 88),Z3124,Z3124⟩⟩,⟨⟨Z184,Z4762,Z184,Z184⟩,⟨(R Z1022 u88 88),(R Z5595 u120 120),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨Z2199,Z6760,Z2199,Z2199⟩,⟨Z3352,(R Z7833 u108 108),Z3352,Z3352⟩⟩,⟨⟨Z379,Z4906,Z379,Z379⟩,⟨Z1376,(R Z5859 u126 126),Z1376,Z1376⟩,⟨Z2477,(R Z7088 u88 88),Z2477,Z2477⟩,Z3633⟩,⟨⟨Z612,(R Z5056 u126 126),Z612,Z612⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6132 u98 98),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2883 u54 54),Z7274,(R Z2883 u54 54),(R Z2883 u54 54)⟩,Z3861⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z4507,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u79 Z786 79),(R (R Z5267 u20 20) u126 126),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2016,Z6508,Z2016,Z2016⟩,⟨(R u63 Z3232 63),(R Z7662 u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4783 u20 20) u126 126),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u118 (R u86 Z1120 86) 118),(R Z5660 u120 120),(R u118 (R u86 Z1120 86) 118),(R u118 (R u86 Z1120 86) 118)⟩,⟨(R (R Z2264 u36 36) u42 42),Z6868,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,Z3434⟩,⟨⟨(R u89 (R u65 Z446 65) 89),(R Z4933 u20 20),(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨Z1427,Z5954,Z1427,Z1427⟩,⟨(R u113 Z2531 113),(R (R Z7132 u98 98) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3686⟩,⟨⟨(R u79 Z656 79),Z5098,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1659,Z6192,Z1659,Z1659⟩,⟨Z2965,(R Z7348 u108 108),Z2965,Z2965⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4680,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z914 u81 81) u90 90) u114 114),(R (R Z5309 u20 20) u126 126),(R (R (R Z914 u81 81) u90 90) u114 114),(R (R (R Z914 u81 81) u90 90) u114 114)⟩,⟨(R u102 Z2060 102),(R Z6560 u98 98),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u127 Z3254 127),(R Z7700 u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4837 u126 126),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1191,(R Z5707 u126 126),Z1191,Z1191⟩,⟨Z2344,Z6973,Z2344,Z2344⟩,Z3498⟩,⟨⟨Z512,Z4989,Z512,Z512⟩,⟨(R Z1469 u25 25),Z6028,(R Z1469 u25 25),(R Z1469 u25 25)⟩,⟨(R u49 Z2610 49),(R (R Z7205 u88 88) u98 98),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3739⟩,⟨⟨Z702,(R Z5145 u120 120),Z702,Z702⟩,⟨(R Z1788 u36 36),Z6252,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z3056 127),Z7460,(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4052⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4736,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z967 u81 81),Z5460,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2125,Z6669,Z2125,Z2125⟩,⟨(R u63 Z3271 63),(R Z7740 u98 98),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4889,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1303 26),(R (R Z5751 u120 120) u126 126),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u102 Z2389 102),Z7031,(R u102 Z2389 102),(R u102 Z2389 102)⟩,Z3575⟩,⟨⟨Z580,(R Z5033 u120 120),Z580,Z580⟩,⟨Z1510,Z6068,Z1510,Z1510⟩,⟨(R u100 Z2693 100),(R Z7243 u108 108),(R u100 Z2693 100),(R u100 Z2693 100)⟩,Z3797⟩,⟨⟨(R u15 Z732 15),(R Z5190 u120 120),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R u100 (R Z1868 u98 98) 100) u108 108),(R Z6312 u98 98),(R (R u100 (R Z1868 u98 98) 100) u108 108),(R (R u100 (R Z1868 u98 98) 100) u108 108)⟩,⟨Z3095,(R Z7519 u88 88),Z3095,Z3095⟩,Z4168⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4360 u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z758,(R Z5252 u20 20),Z758,Z758⟩,⟨Z1977,Z6468,Z1977,Z1977⟩,⟨(R u63 Z3128 63),Z7640,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z188,Z4766,Z188,Z188⟩,⟨(R Z1048 u22 22),Z5606,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2212,(R (R Z6801 u88 88) u108 108),Z2212,Z2212⟩,Z3373⟩,⟨⟨Z401,Z4916,Z401,Z401⟩,⟨(R u26 Z1395 26),(R Z5863 u120 120),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R Z2502 u108 108),Z7109,(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3641⟩,⟨⟨(R Z616 u108 108),(R Z5062 u20 20),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1628,Z6148,Z1628,Z1628⟩,⟨(R u49 Z2920 49),Z7282,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4532,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u79 Z790 79),(R (R Z5291 u20 20) u126 126),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2027,Z6522,Z2027,Z2027⟩,⟨(R u63 Z3238 63),Z7672,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z249,Z4807,Z249,Z249⟩,⟨Z1129,Z5685,Z1129,Z1129⟩,⟨Z2300,(R Z6903 u88 88),Z2300,Z2300⟩,Z3454⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z4953,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨Z1437,Z5968,Z1437,Z1437⟩,⟨(R u49 Z2543 49),Z7157,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3697⟩,⟨⟨(R u79 Z660 79),Z5116,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6204,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2986 u42 42),(R Z7359 u98 98),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3980⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4696,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z941 u20 20),Z5432,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u100 Z2074 100),(R Z6584 u108 108),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u127 Z3259 127),(R Z7707 u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),(R Z4846 u120 120),(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨(R u89 Z1274 89),(R Z5731 u126 126),(R u89 Z1274 89),(R u89 Z1274 89)⟩,⟨Z2351,Z6981,Z2351,Z2351⟩,Z3519⟩,⟨⟨(R u79 Z539 79),Z4998,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u89 Z1478 89),Z6036,(R u89 Z1478 89),(R u89 Z1478 89)⟩,⟨(R u113 Z2624 113),(R Z7211 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3759⟩,⟨⟨Z709,Z5168,Z709,Z709⟩,⟨(R u100 Z1798 100),Z6268,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u127 Z3063 127),(R Z7501 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4080⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4743,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1000,(R Z5487 u126 126),Z1000,Z1000⟩,⟨(R u106 Z2172 106),Z6692,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3296 127),(R Z7751 u98 98),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4893 u126 126),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1307 26),Z5828,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7044,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3591⟩,⟨⟨Z586,Z5043,Z586,Z586⟩,⟨(R u26 Z1519 26),Z6092,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2719 49),(R Z7250 u98 98),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3826⟩,⟨⟨(R u15 Z741 15),(R Z5210 u20 20),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1894 u38 38),Z6340,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z3101,(R (R Z7525 u88 88) u98 98),Z3101,Z3101⟩,Z4181⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4452,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 Z762 15),(R Z5256 u20 20),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1989,(R Z6476 u108 108),Z1989,Z1989⟩,⟨(R u127 Z3166 127),(R Z7646 u98 98),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4772 u20 20),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1063,(R Z5644 u120 120),Z1063,Z1063⟩,⟨(R Z2238 u108 108),Z6828,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3392⟩,⟨⟨(R u1 Z415 1),(R Z4920 u126 126),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1401,(R (R Z5867 u120 120) u126 126),Z1401,Z1401⟩,⟨(R u49 Z2509 49),Z7119,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3649⟩,⟨⟨(R u15 Z622 15),(R Z5069 u20 20),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1644,Z6168,Z1644,Z1644⟩,⟨(R u113 Z2943 113),(R Z7308 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4548,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u79 Z794 79),(R Z5301 u20 20),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2038,(R Z6536 u98 98),Z2038,Z2038⟩,⟨(R u63 Z3242 63),(R Z7690 u98 98),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4811,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1155,Z5698,Z1155,Z1155⟩,⟨Z2319,Z6911,Z2319,Z2319⟩,Z3462⟩,⟨⟨Z486,Z4961,Z486,Z486⟩,⟨(R Z1441 u90 90),Z5988,(R Z1441 u90 90),(R Z1441 u90 90)⟩,⟨(R u49 Z2550 49),Z7185,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3719⟩,⟨⟨Z679,Z5127,Z679,Z679⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z6220,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u63 Z3024 63),(R Z7404 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4008⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4712 u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z951,Z5441,Z951,Z951⟩,⟨(R Z2105 u42 42),Z6616,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3263 127),(R Z7718 u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z314 15),Z4854,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R (R u89 (R Z1283 u81 81) 89) u90 90),Z5741,(R (R u89 (R Z1283 u81 81) 89) u90 90),(R (R u89 (R Z1283 u81 81) 89) u90 90)⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z6987 u108 108),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,Z3536⟩,⟨⟨(R u79 Z550 79),Z5006,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1493,(R Z6046 u88 88),Z1493,Z1493⟩,⟨(R u113 Z2635 113),Z7231,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3763⟩,⟨⟨Z718,Z5181,Z718,Z718⟩,⟨Z1817,Z6284,Z1817,Z1817⟩,⟨Z3083,(R Z7505 u88 88),Z3083,Z3083⟩,Z4108⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4749,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1010,Z5499,Z1010,Z1010⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),Z6719,(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨Z3317,(R (R Z7759 u98 98) u108 108),Z3317,Z3317⟩⟩,⟨⟨Z359,(R Z4897 u126 126),Z359,Z359⟩,⟨(R Z1362 u25 25),(R Z5835 u120 120),(R Z1362 u25 25),(R Z1362 u25 25)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7052,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3614⟩,⟨⟨Z590,Z5047,Z590,Z590⟩,⟨(R u86 Z1540 86),Z6104,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u63 Z2826 63),Z7258,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3831⟩,⟨⟨(R u79 Z745 79),(R Z5218 u20 20),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1906 102),(R Z6360 u88 88),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z3112,(R (R Z7530 u88 88) u98 98),Z3112,Z3112⟩,(R Z4196 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4472,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u15 Z766 15),(R Z5263 u20 20),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2002,(R Z6496 u98 98),Z2002,Z2002⟩,⟨Z3200,Z7652,Z3200,Z3200⟩⟩,⟨⟨(R u65 Z227 65),(R Z4779 u20 20),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u118 (R u86 Z1109 86) 118),(R (R Z5651 u120 120) u126 126),(R u118 (R u86 Z1109 86) 118),(R u118 (R u86 Z1109 86) 118)⟩,⟨Z2249,Z6835,Z2249,Z2249⟩,Z3417⟩,⟨⟨(R u65 Z434 65),(R Z4926 u20 20),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1410 26),(R (R Z5872 u120 120) u126 126),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u49 Z2516 49),Z7127,(R u49 Z2516 49),(R u49 Z2516 49)⟩,Z3668⟩,⟨⟨(R u79 Z645 79),Z5089,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1654 u88 88),(R Z6178 u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 (R u89 Z2953 89) 113),Z7332,(R u113 (R u89 Z2953 89) 113),(R u113 (R u89 Z2953 89) 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4640 u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5305 u20 20),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z6548 u98 98),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u127 Z3250 127),(R Z7694 u98 98),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u102 Z282 102),Z4833,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1179 u88 88),Z5703,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2338,(R Z6947 u88 88),Z2338,Z2338⟩,Z3488⟩,⟨⟨(R u106 Z498 106),(R Z4965 u126 126),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1445,Z6008,Z1445,Z1445⟩,⟨(R u49 Z2598 49),Z7196,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3729⟩,⟨⟨Z692,(R Z5137 u126 126),Z692,Z692⟩,⟨(R (R Z1737 u38 38) u42 42),Z6236,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u127 Z3045 127),(R Z7429 u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4036⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4728 u120 120) u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z962,Z5452,Z962,Z962⟩,⟨(R u106 Z2112 106),Z6644,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u63 Z3267 63),(R Z7726 u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4858 u126 126),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 Z1299 26),(R Z5747 u120 120),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u106 Z2381 106),Z7008,(R u106 Z2381 106),(R u106 Z2381 106)⟩,Z3566⟩,⟨⟨(R u79 Z557 79),Z5010,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1503,Z6058,Z1503,Z1503⟩,⟨(R (R Z2670 u20 20) u36 36),Z7237,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3771⟩,⟨⟨Z722,(R Z5186 u126 126),Z722,Z722⟩,⟨(R u100 Z1863 100),Z6304,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z3091,(R Z7511 u88 88),Z3091,Z3091⟩,(R Z4119 u126 126)⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4755,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R Z1017 u88 88),(R Z5505 u126 126),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2191,(R Z6750 u88 88),Z2191,Z2191⟩,⟨Z3324,Z7807,Z3324,Z3324⟩⟩,⟨⟨Z372,(R Z4901 u120 120),Z372,Z372⟩,⟨(R u89 Z1369 89),(R Z5854 u120 120),(R u89 Z1369 89),(R u89 Z1369 89)⟩,⟨Z2465,(R Z7077 u108 108),Z2465,Z2465⟩,Z3618⟩,⟨⟨Z599,Z5052,Z599,Z599⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6116 u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2855 u117 117) u120 120),Z7266,(R (R Z2855 u117 117) u120 120),(R (R Z2855 u117 117) u120 120)⟩,Z3855⟩,⟨⟨(R u79 Z749 79),(R Z5236 u20 20),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1954 102),(R (R Z6384 u88 88) u108 108),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R Z3120 u108 108),(R (R Z7547 u88 88) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩,(R Z4240 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4340,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u79 Z754 79),(R (R Z5246 u20 20) u126 126),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u118 (R u102 Z1966 102) 118),(R Z6456 u98 98),(R u118 (R u102 Z1966 102) 118),(R u118 (R u102 Z1966 102) 118)⟩,⟨(R u63 Z3125 63),(R Z7633 u98 98),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u100 Z185 100),Z4763,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1023,Z5596,Z1023,Z1023⟩,⟨Z2203,(R Z6794 u88 88),Z2203,Z2203⟩,⟨Z3357,(R Z7847 u108 108),Z3357,Z3357⟩⟩,⟨⟨Z380,Z4909,Z380,Z380⟩,⟨(R u89 Z1381 89),(R Z5860 u120 120),(R u89 Z1381 89),(R u89 Z1381 89)⟩,⟨Z2478,(R (R Z7090 u88 88) u108 108),Z2478,Z2478⟩,Z3635⟩,⟨⟨(R Z613 u108 108),(R Z5058 u20 20),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6136,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2884,Z7275,Z2884,Z2884⟩,Z3863⟩⟩,⟨⟨⟨Z35,Z4508,Z35,Z35⟩,⟨(R u79 Z787 79),(R Z5286 u20 20),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2022,Z6512,Z2022,Z2022⟩,⟨(R u63 Z3233 63),(R Z7668 u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u65 Z239 65),Z4800,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u118 (R u86 Z1121 86) 118),Z5661,(R u118 (R u86 Z1121 86) 118),(R u118 (R u86 Z1121 86) 118)⟩,⟨(R (R Z2266 u36 36) u42 42),(R Z6887 u88 88),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,Z3437⟩,⟨⟨(R u65 Z447 65),(R (R Z4934 u20 20) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1428,Z5956,Z1428,Z1428⟩,⟨(R u113 Z2532 113),Z7137,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3688⟩,⟨⟨(R u79 Z657 79),(R Z5099 u120 120),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6194 u98 98),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u26 Z2972 26),Z7349,(R u26 Z2972 26),(R u26 Z2972 26)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4684 u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z917,(R (R Z5310 u20 20) u120 120),Z917,Z917⟩,⟨(R u102 (R u100 Z2067 100) 102),(R Z6566 u98 98),(R u102 (R u100 Z2067 100) 102),(R u102 (R u100 Z2067 100) 102)⟩,⟨(R u127 Z3255 127),Z7701,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z4838,(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1192,Z5726,Z1192,Z1192⟩,⟨Z2345,Z6975,Z2345,Z2345⟩,Z3500⟩,⟨⟨(R u15 Z518 15),Z4991,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1470 u25 25),Z6030,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨(R u113 Z2621 113),(R Z7206 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3746⟩,⟨⟨Z703,Z5146,Z703,Z703⟩,⟨(R Z1789 u36 36),(R Z6256 u98 98),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z3057 127),(R Z7469 u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4056 u20 20)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4738,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z969 u81 81),(R Z5461 u120 120),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2135,Z6672,Z2135,Z2135⟩,⟨(R u63 Z3272 63),(R (R Z7743 u98 98) u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4890,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1304 26),(R Z5752 u126 126),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u106 (R u102 Z2392 102) 106),(R Z7039 u88 88),(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,Z3578⟩,⟨⟨Z581,Z5034,Z581,Z581⟩,⟨(R u26 Z1512 26),(R Z6084 u108 108),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R (R Z2695 u114 114) u120 120),Z7245,(R (R Z2695 u114 114) u120 120),(R (R Z2695 u114 114) u120 120)⟩,Z3799⟩,⟨⟨(R u15 Z734 15),(R (R Z5191 u120 120) u126 126),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R u100 (R Z1870 u98 98) 100) u108 108),Z6320,(R (R u100 (R Z1870 u98 98) 100) u108 108),(R (R u100 (R Z1870 u98 98) 100) u108 108)⟩,⟨Z3096,(R Z7521 u88 88),Z3096,Z3096⟩,Z4172⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4364,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u15 Z759 15),(R Z5253 u20 20),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1978,Z6472,Z1978,Z1978⟩,⟨(R u63 Z3140 63),Z7642,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z194,(R Z4767 u126 126),Z194,Z194⟩,⟨(R u86 Z1051 86),Z5639,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2214,Z6818,Z2214,Z2214⟩,Z3375⟩,⟨⟨(R Z402 u88 88),Z4917,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u26 Z1397 26),Z5864,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R Z2503 u108 108),Z7111,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3642⟩,⟨⟨(R Z617 u108 108),(R Z5065 u20 20),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1629,(R Z6152 u108 108),Z1629,Z1629⟩,⟨(R u49 Z2926 49),(R Z7283 u108 108),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4536,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u79 Z791 79),(R Z5298 u20 20),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2028,Z6524,Z2028,Z2028⟩,⟨(R u63 Z3239 63),(R Z7679 u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z269 u38 38),Z4808,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1130,(R Z5686 u126 126),Z1130,Z1130⟩,⟨Z2301,Z6906,Z2301,Z2301⟩,Z3456⟩,⟨⟨Z459,Z4954,Z459,Z459⟩,⟨Z1438,(R Z5976 u88 88),Z1438,Z1438⟩,⟨(R u49 Z2544 49),(R Z7174 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3699⟩,⟨⟨Z669,Z5123,Z669,Z669⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6208,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u106 Z2994 106),(R Z7378 u108 108),(R u106 Z2994 106),(R u106 Z2994 106)⟩,(R Z3984 u20 20)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4700 u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z948,Z5438,Z948,Z948⟩,⟨Z2083,Z6588,Z2083,Z2083⟩,⟨(R u127 Z3260 127),Z7708,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z300,Z4847,Z300,Z300⟩,⟨(R u89 Z1277 89),Z5738,(R u89 Z1277 89),(R u89 Z1277 89)⟩,⟨Z2352,(R Z6982 u98 98),Z2352,Z2352⟩,Z3521⟩,⟨⟨(R u79 Z543 79),(R Z4999 u120 120),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u89 Z1479 89),Z6040,(R u89 Z1479 89),(R u89 Z1479 89)⟩,⟨(R u113 Z2632 113),(R Z7212 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3760⟩,⟨⟨Z714,(R Z5169 u120 120),Z714,Z714⟩,⟨(R u100 Z1799 100),Z6272,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z3068,(R (R Z7502 u88 88) u98 98),Z3068,Z3068⟩,Z4092⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4745,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1004,Z5495,Z1004,Z1004⟩,⟨(R u106 Z2181 106),Z6700,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u127 Z3297 127),(R Z7753 u98 98),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z349,Z4894,Z349,Z349⟩,⟨(R u26 Z1308 26),Z5830,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7046,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3593⟩,⟨⟨Z587,(R Z5044 u120 120),Z587,Z587⟩,⟨(R u86 Z1528 86),Z6098,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2806,(R Z7251 u98 98),Z2806,Z2806⟩,Z3828⟩,⟨⟨(R u79 Z742 79),(R Z5211 u20 20),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1896 u38 38),Z6348,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z3106,(R (R (R Z7526 u88 88) u98 98) u108 108),Z3106,Z3106⟩,Z4183⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4456,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u15 Z763 15),(R (R Z5257 u20 20) u126 126),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1990,Z6484,Z1990,Z1990⟩,⟨(R (R Z3175 u117 117) u126 126),(R (R Z7647 u98 98) u108 108),(R (R Z3175 u117 117) u126 126),(R (R Z3175 u117 117) u126 126)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4773 u20 20),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1075 u81 81) u117 117),(R Z5647 u120 120),(R (R Z1075 u81 81) u117 117),(R (R Z1075 u81 81) u117 117)⟩,⟨(R Z2240 u108 108),(R Z6829 u98 98),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3395⟩,⟨⟨(R u1 Z421 1),(R Z4922 u20 20),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1404,(R Z5869 u120 120),Z1404,Z1404⟩,⟨(R u49 Z2510 49),Z7121,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3651⟩,⟨⟨(R u15 Z630 15),(R (R Z5070 u20 20) u120 120),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1645,Z6170,Z1645,Z1645⟩,⟨(R u113 Z2946 113),(R Z7309 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4552 u126 126),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z810,(R (R Z5302 u20 20) u126 126),Z810,Z810⟩,⟨Z2039,(R Z6538 u98 98),Z2039,Z2039⟩,⟨(R u63 Z3247 63),(R Z7691 u98 98),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4812 u126 126),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1168,(R Z5699 u120 120),Z1168,Z1168⟩,⟨Z2327,(R Z6912 u108 108),Z2327,Z2327⟩,Z3463⟩,⟨⟨(R u106 Z489 106),Z4962,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R Z1442 u90 90),(R Z5990 u98 98),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u49 Z2551 49),(R Z7188 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3722⟩,⟨⟨Z688,Z5134,Z688,Z688⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z6224,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u63 Z3025 63),(R (R Z7406 u88 88) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4020⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4716,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z952,(R Z5442 u126 126),Z952,Z952⟩,⟨(R Z2107 u42 42),Z6620,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3264,Z7722,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z315 15),Z4855,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R u89 (R Z1285 u81 81) 89) u90 90),Z5743,(R (R u89 (R Z1285 u81 81) 89) u90 90),(R (R u89 (R Z1285 u81 81) 89) u90 90)⟩,⟨(R u106 Z2375 106),(R Z6994 u98 98),(R u106 Z2375 106),(R u106 Z2375 106)⟩,Z3540⟩,⟨⟨(R u79 Z551 79),Z5007,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1497,(R Z6048 u88 88),Z1497,Z1497⟩,⟨(R u113 Z2636 113),Z7232,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3764⟩,⟨⟨Z719,Z5183,Z719,Z719⟩,⟨(R u100 Z1850 100),Z6290,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z3085,(R (R Z7507 u88 88) u108 108),Z3085,Z3085⟩,(R Z4112 u120 120)⟩⟩,⟨⟨⟨Z175,(R Z4750 u126 126),Z175,Z175⟩,⟨Z1011,(R Z5500 u120 120),Z1011,Z1011⟩,⟨(R u106 (R Z2187 u98 98) 106),Z6720,(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨Z3318,(R (R Z7762 u98 98) u108 108),Z3318,Z3318⟩⟩,⟨⟨Z365,(R Z4898 u120 120),Z365,Z365⟩,⟨(R Z1363 u25 25),(R (R Z5836 u120 120) u126 126),(R Z1363 u25 25),(R Z1363 u25 25)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7063 u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3615⟩,⟨⟨Z591,Z5049,Z591,Z591⟩,⟨(R (R Z1549 u90 90) u126 126),Z6106,(R (R Z1549 u90 90) u126 126),(R (R Z1549 u90 90) u126 126)⟩,⟨(R u127 Z2849 127),Z7259,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3832⟩,⟨⟨(R u79 Z746 79),(R (R Z5219 u20 20) u120 120),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1923 u117 117),(R (R Z6362 u88 88) u98 98),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3115,(R (R Z7534 u88 88) u108 108),Z3115,Z3115⟩,(R Z4204 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4492,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u15 Z767 15),(R Z5264 u20 20),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2009,Z6497,Z2009,Z2009⟩,⟨(R Z3201 u54 54),(R Z7655 u108 108),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4780 u20 20),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u118 (R u86 Z1111 86) 118),(R Z5652 u126 126),(R u118 (R u86 Z1111 86) 118),(R u118 (R u86 Z1111 86) 118)⟩,⟨Z2252,(R (R Z6843 u98 98) u108 108),Z2252,Z2252⟩,Z3420⟩,⟨⟨(R u65 Z437 65),(R Z4929 u20 20),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1413,Z5886,Z1413,Z1413⟩,⟨(R u49 Z2518 49),(R Z7128 u98 98),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3670⟩,⟨⟨(R u79 Z646 79),Z5090,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1655,(R Z6180 u88 88),Z1655,Z1655⟩,⟨(R u113 Z2955 113),(R Z7338 u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4644,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z864,(R (R Z5306 u20 20) u126 126),Z864,Z864⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z6552 u98 98) u108 108),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 Z3251 127),(R Z7696 u98 98),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z4834,(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨(R Z1180 u88 88),(R Z5704 u126 126),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2340,(R (R Z6949 u88 88) u98 98),Z2340,Z2340⟩,Z3489⟩,⟨⟨(R u106 Z500 106),Z4980,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R Z1446 u90 90),(R Z6012 u108 108),(R Z1446 u90 90),(R Z1446 u90 90)⟩,⟨(R u49 Z2606 49),(R Z7197 u108 108),(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3732⟩,⟨⟨Z694,Z5140,Z694,Z694⟩,⟨Z1765,(R Z6240 u88 88),Z1765,Z1765⟩,⟨(R u127 Z3049 127),(R Z7439 u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4040 u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4732 u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z964 u81 81),(R Z5453 u126 126),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u106 Z2113 106),Z6652,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u63 Z3268 63),Z7731,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z331 79),Z4877,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 Z1300 26),Z5748,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u102 Z2383 102),(R Z7017 u108 108),(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3569⟩,⟨⟨Z562,(R Z5011 u126 126),Z562,Z562⟩,⟨Z1504,Z6060,Z1504,Z1504⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z7238 u98 98),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3773⟩,⟨⟨Z723,(R Z5187 u120 120),Z723,Z723⟩,⟨(R (R u100 (R Z1865 u98 98) 100) u108 108),Z6306,(R (R u100 (R Z1865 u98 98) 100) u108 108),(R (R u100 (R Z1865 u98 98) 100) u108 108)⟩,⟨Z3092,(R (R Z7512 u88 88) u98 98),Z3092,Z3092⟩,(R Z4120 u126 126)⟩⟩,⟨⟨⟨Z181,Z4756,Z181,Z181⟩,⟨(R Z1018 u88 88),(R Z5506 u120 120),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2192,Z6753,Z2192,Z2192⟩,⟨Z3325,(R Z7808 u108 108),Z3325,Z3325⟩⟩,⟨⟨Z375,(R (R Z4902 u120 120) u126 126),Z375,Z375⟩,⟨(R u89 Z1370 89),Z5855,(R u89 Z1370 89),(R u89 Z1370 89)⟩,⟨Z2471,(R Z7083 u88 88),Z2471,Z2471⟩,Z3619⟩,⟨⟨Z602,(R Z5053 u126 126),Z602,Z602⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6124,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2878,(R Z7267 u108 108),Z2878,Z2878⟩,Z3858⟩,⟨⟨(R u79 Z750 79),(R Z5239 u20 20),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u118 (R u102 Z1958 102) 118),(R Z6388 u88 88),(R u118 (R u102 Z1958 102) 118),(R u118 (R u102 Z1958 102) 118)⟩,⟨(R Z3121 u108 108),(R Z7551 u88 88),(R Z3121 u108 108),(R Z3121 u108 108)⟩,(R (R Z4244 u20 20) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28327 ok28327)
