import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1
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
private def s28247 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9150666003643397701648) (lf 155653) (lf 155653)) (node (lf 15906349227) (lf 864791190456238134) (lf 15906349227) (lf 15906349227)) (node (lf 1108007568553853078) (lf 129756331606111) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 114852675792889672658419804) (lf 8707709980683172020280) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 11745222791) (lf 927825092565123096) (lf 11745222791) (lf 11745222791)) (node (lf 101717107859607) (lf 1117010363385823308) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733455517) (lf 846777894142705720) (lf 121510733455517) (lf 121510733455517)) (lf 3244301)) (node (node (lf 3825410069) (lf 954848889352650780) (lf 3825410069) (lf 3825410069)) (node (lf 16980091037) (lf 860278797688422412) (lf 16980091037) (lf 16980091037)) (node (lf 1941613) (lf 9002920912068589207564) (lf 1941613) (lf 1941613)) (lf 3359067)) (node (node (lf 1319063) (lf 117654187327528) (lf 1319063) (lf 1319063)) (node (lf 113813078204559) (lf 115455096930352) (lf 113813078204559) (lf 113813078204559)) (node (lf 13724936103172250681428) (lf 1044938478783528998) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 5756068777307456864272))) (node (node (node (lf 13355835527) (lf 837753097467265048) (lf 13355835527) (lf 13355835527)) (node (lf 1071961176664260750) (lf 7822284280641524072506) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8120868889) (lf 801717708613107724) (lf 8120868889) (lf 8120868889)) (node (lf 9445872513900345131196) (lf 9003074058645175894072) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 720655664502898824) (lf 9298239960631389061144) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 66524816023593) (lf 981901273442500692) (lf 66524816023593) (lf 66524816023593)) (node (lf 12987084341976450695200) (lf 13960265864) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3440925)) (node (node (lf 6107389979) (lf 954858784151683112) (lf 6107389979) (lf 6107389979)) (node (lf 96718788228421268019740704) (lf 1062972117002059788) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7584211023) (lf 7748398204264028389396) (lf 7584211023) (lf 7584211023)) (lf 3244397)) (node (node (lf 6509830173) (lf 819750794793762862) (lf 6509830173) (lf 6509830173)) (node (lf 12470512451469814947858) (lf 909832140437930040) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 8121147447) (lf 846774590507466800) (lf 8121147447) (lf 8121147447)) (lf 783705503087001616))) (node (node (node (lf 10403029131) (lf 8855220865286147522584) (lf 10403029131) (lf 10403029131)) (node (lf 12550856883) (lf 9298276008120105762874) (lf 12550856883) (lf 12550856883)) (node (lf 120410684874907) (lf 1062930885047582740) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105535) (lf 127557309120586) (lf 2105535) (lf 2105535))) (node (node (lf 14161436819) (lf 783712102170083356) (lf 14161436819) (lf 14161436819)) (node (lf 94905178124558541550665754) (lf 1135026961187078234) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7449927719) (lf 134155988959348) (lf 7449927719) (lf 7449927719)) (lf 3326259)) (node (node (lf 51129237020685) (lf 102259682132008) (lf 51129237020685) (lf 51129237020685)) (node (lf 8486466157489704943750) (lf 1099000914557960212) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1657386792662171696) (lf 1044932980017348628) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 3424633)) (node (node (lf 1368103) (lf 9150449847353957941294) (lf 1368103) (lf 1368103)) (node (lf 8929206034056095482002) (lf 1004423675799896124) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905775456441) (lf 114361826246704) (lf 136905775456441) (lf 136905775456441)) (lf 8855220860888101011472))) (node (node (node (lf 10537246859) (lf 864774696439644184) (lf 10537246859) (lf 10537246859)) (node (lf 16443220153) (lf 9150566950839874437184) (lf 16443220153) (lf 16443220153)) (node (lf 51133398229021) (lf 97865662087216) (lf 51133398229021) (lf 51133398229021)) (lf 8658034753)) (node (node (lf 10537345173) (lf 864776895462899740) (lf 10537345173) (lf 10537345173)) (node (lf 1423205656265465914) (lf 103363220594748) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 16644964585) (lf 127552744456204) (lf 16644964585) (lf 16644964585)) (lf 3547567)) (node (node (lf 121506840682645) (lf 117653516156968) (lf 121506840682645) (lf 121506840682645)) (node (lf 7315497035) (lf 990896932791222314) (lf 7315497035) (lf 7315497035)) (node (lf 7852679251) (lf 990906277163663380) (lf 7852679251) (lf 7852679251)) (lf 107214061027368)) (node (node (lf 10994520702000933650442) (lf 9150548926545760272430) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6241820693) (lf 129757338976364) (lf 6241820693) (lf 6241820693)) (node (lf 16980599003) (lf 127557442355248) (lf 16980599003) (lf 16980599003)) (lf 9298023783451228373008)))) (node (node (node (node (lf 1204359) (lf 6715317487938654404632) (lf 1204359) (lf 1204359)) (node (lf 1941645) (lf 954863182198439990) (lf 1941645) (lf 1941645)) (node (lf 5839167513) (lf 127558114336860) (lf 5839167513) (lf 5839167513)) (node (lf 139105067245805) (lf 990900782021443640) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1224996691971784716) (lf 9150539907251877609496) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 9076653869361651925158) (lf 136347495694412) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510666338460) (lf 990893082218823736) (lf 121510666338460) (lf 121510666338460)) (lf 3375377)) (node (node (lf 88520954912905) (lf 981870487116922908) (lf 88520954912905) (lf 88520954912905)) (node (lf 516155) (lf 860285394758287372) (lf 516155) (lf 516155)) (node (lf 13429734148749317144652) (lf 9002956940865608237068) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3277149)) (node (node (lf 1269911) (lf 119853210615848) (lf 1269911) (lf 1269911)) (node (lf 8781650092016033906830) (lf 15570821168) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104933028083) (lf 8707854085975643488294) (lf 139104933028083) (lf 139104933028083)) (lf 7084234350616960499728))) (node (node (node (lf 7305658333200028598407) (lf 954846689523728408) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 26941189333009) (lf 9298023806540972556346) (lf 26941189333009) (lf 26941189333009)) (node (lf 991257) (lf 114358605643788) (lf 991257) (lf 991257)) (node (lf 9445872510601273245884) (lf 936859785784541244) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 936836693155233928) (lf 837755296490520604) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 12416639129) (lf 1117009263874277460) (lf 12416639129) (lf 12416639129)) (node (lf 13060808272824844976162) (lf 1062960571861532746) (lf 13060808272824844976162) (lf 13060808272824844976162)) (lf 3490079)) (node (node (lf 14698127515) (lf 1116988373152940072) (lf 14698127515) (lf 14698127515)) (node (lf 1153027620231151776) (lf 105013292957716) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16175194347) (lf 828743699055116308) (lf 16175194347) (lf 16175194347)) (lf 3285391)) (node (node (lf 4362346513) (lf 7084387489496965791790) (lf 4362346513) (lf 4362346513)) (node (lf 118211795902611) (lf 1004423675531460664) (lf 118211795902611) (lf 118211795902611)) (node (lf 16712130791) (lf 127555294609456) (lf 16712130791) (lf 16712130791)) (lf 79169937801232))) (node (node (node (lf 13624270987) (lf 7084369463003828371480) (lf 13624270987) (lf 13624270987)) (node (lf 16308986035) (lf 1080969471202000960) (lf 16308986035) (lf 16308986035)) (node (lf 9224371956933029675162) (lf 990883186614173734) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056383) (lf 8707854105766852788298) (lf 2056383) (lf 2056383))) (node (node (lf 46731190542357) (lf 9150368772665060474908) (lf 46731190542357) (lf 46731190542357)) (node (lf 138001260044443) (lf 105014501302310) (lf 138001260044443) (lf 138001260044443)) (node (lf 15638257831) (lf 6567707499954620760076) (lf 15638257831) (lf 15638257831)) (lf 3440955)) (node (node (lf 85837127663781805736280084) (lf 1116994970222805032) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12175256455500821782538) (lf 860288695038050342) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 132507192107241) (lf 8117396136133673811988) (lf 132507192107241) (lf 132507192107241)) (lf 3375485)) (node (node (lf 127005875364007) (lf 1080959575597350958) (lf 127005875364007) (lf 127005875364007)) (node (lf 5704933397) (lf 1098983325056270396) (lf 5704933397) (lf 5704933397)) (node (lf 1153058410315284712) (lf 1098981670956531760) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 7084369458605781860368))) (node (node (node (lf 1140973579) (lf 8855301930079440338968) (lf 1140973579) (lf 1140973579)) (node (lf 1548437) (lf 9150666030031676768320) (lf 1548437) (lf 1548437)) (node (lf 53332555767837) (lf 13959757872) (lf 53332555767837) (lf 53332555767837)) (lf 17249050873)) (node (node (lf 954848893111279762) (lf 9150449837458353291292) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12685107357) (lf 13959757919) (lf 12685107357) (lf 12685107357)) (node (lf 7315742763) (lf 7453313345080875483148) (lf 7315742763) (lf 7315742763)) (lf 3293509)) (node (node (lf 121506572181645) (lf 136347495530536) (lf 121506572181645) (lf 121506572181645)) (node (lf 6241755149) (lf 1098983323848310826) (lf 6241755149) (lf 6241755149)) (node (lf 16846332147) (lf 1044950572203655188) (lf 16846332147) (lf 16846332147)) (lf 878307492130979886)) (node (node (lf 12550791339) (lf 1116988373153349678) (lf 12550791339) (lf 12550791339)) (node (lf 134704470319253) (lf 990902975072010314) (lf 134704470319253) (lf 134704470319253)) (node (lf 16846250203) (lf 1098999263142838320) (lf 16846250203) (lf 16846250203)) (lf 1080943082922934288)))) (node (node (node (node (lf 1409392645) (lf 7822122132363240767512) (lf 1409392645) (lf 1409392645)) (node (lf 26941189349415) (lf 9150539923744552026166) (lf 26941189349415) (lf 26941189349415)) (node (lf 991319) (lf 1098999268176199772) (lf 991319) (lf 991319)) (node (lf 141304224719085) (lf 8707773031077955321912) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1225005489071464460) (lf 9150548914451132366872) (lf 1225005489071464460) (lf 1225005489071464460)) (node (lf 1515577) (lf 1135043453861691468) (lf 1515577) (lf 1515577)) (node (lf 138553297895580) (lf 108864268730428) (lf 138553297895580) (lf 138553297895580)) (lf 3178773)) (node (node (lf 720660063086346376) (lf 1134992876326617116) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1564859) (lf 122608835198988) (lf 1564859) (lf 1564859)) (node (lf 139104396091627) (lf 9003074034455920082956) (lf 139104396091627) (lf 139104396091627)) (lf 3440993)) (node (node (lf 1237135) (lf 131948912312360) (lf 1237135) (lf 1237135)) (node (lf 131955422773392) (lf 860288695843356722) (lf 131955422773392) (lf 131955422773392)) (node (lf 16980549875) (lf 114360618188842) (lf 16980549875) (lf 16980549875)) (lf 9150269686876188377104))) (node (node (node (lf 9664798854) (lf 1116976278524985368) (lf 9664798854) (lf 9664798854)) (node (lf 62125695688721) (lf 1135009369000869946) (lf 62125695688721) (lf 62125695688721)) (node (lf 104576584825608357357961242) (lf 1062926487001071628) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1007711) (lf 990906279848017980) (lf 1007711) (lf 1007711))) (node (node (lf 5570453523) (lf 963856087935942684) (lf 5570453523) (lf 5570453523)) (node (lf 16711688377) (lf 981902372954128470) (lf 16711688377) (lf 16711688377)) (node (lf 1990891) (lf 129756331835500) (lf 1990891) (lf 1990891)) (lf 3260715)) (node (node (lf 14698111115) (lf 100060658843688) (lf 14698111115) (lf 14698111115)) (node (lf 1728707) (lf 860290892853379092) (lf 1728707) (lf 1728707)) (node (lf 16040943823) (lf 114359141793812) (lf 16040943823) (lf 16040943823)) (lf 3506545)) (node (node (lf 10805813393) (lf 9150422825756193669166) (lf 10805813393) (lf 10805813393)) (node (lf 133605361377491) (lf 1098983324787834936) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880247) (lf 108863999639600) (lf 16577880247) (lf 16577880247)) (lf 1116971880478474256))) (node (node (node (lf 7453250302387237781643) (lf 819738701508034584) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1515699) (lf 7896161332227578953792) (lf 1515699) (lf 1515699)) (node (lf 53332555817045) (lf 846770197561311274) (lf 53332555817045) (lf 53332555817045)) (node (lf 1958079) (lf 1062970472298020956) (lf 1958079) (lf 1958079))) (node (node (lf 10182981044251920580612) (lf 819740900531290140) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9224227824150619963546) (lf 105014770073642) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16577781927) (lf 8707529812508821061644) (lf 16577781927) (lf 16577781927)) (lf 3244349)) (node (node (lf 86322065875085) (lf 954868679756480552) (lf 86322065875085) (lf 86322065875085)) (node (lf 120410416439435) (lf 1098983323579875366) (lf 120410416439435) (lf 120410416439435)) (node (lf 132507057856721) (lf 9002857866071852417044) (lf 132507057856721) (lf 132507057856721)) (lf 3539325)) (node (node (lf 126456052433063) (lf 9150512897748741242926) (lf 126456052433063) (lf 126456052433063)) (node (lf 64327135158293) (lf 13960265823) (lf 64327135158293) (lf 64327135158293)) (node (lf 1153058410315186360) (lf 990902974870536240) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 837748700628860944))) (node (node (node (lf 3154239495) (lf 954846689524023320) (lf 3154239495) (lf 3154239495)) (node (lf 31339772796967) (lf 963886874261880908) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718556749) (lf 846774595607822386) (lf 68725718556749) (lf 68725718556749)) (lf 17249018049)) (node (node (lf 12282175639) (lf 963856087936237596) (lf 12282175639) (lf 12282175639)) (node (lf 1581245) (lf 15570821256) (lf 1581245) (lf 1581245)) (node (lf 15906726091) (lf 936852085981806604) (lf 15906726091) (lf 15906726091)) (lf 3293515)) (node (node (lf 8117414157133615939724) (lf 1080977167783411752) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1504253957890457614) (lf 103360468844592) (lf 1504253957890457614) (lf 1504253957890457614)) (node (lf 16577880243) (lf 1099005862360285204) (lf 16577880243) (lf 16577880243)) (lf 1116998268757737507)) (node (node (lf 15772115115) (lf 9298276001523035996206) (lf 15772115115) (lf 15772115115)) (node (lf 134154714497172) (lf 1062960575552520266) (lf 134154714497172) (lf 134154714497172)) (node (lf 2072701) (lf 1062958375656849458) (lf 2072701) (lf 2072701)) (lf 954842292282884112)))) (node (node (node (node (lf 10134560903) (lf 9150287705672744402968) (lf 10134560903) (lf 10134560903)) (node (lf 91277957943850287122137102) (lf 1116992771199860790) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8120967253) (lf 134155989409908) (lf 8120967253) (lf 8120967253)) (node (lf 139104664527069) (lf 9002956965054864048184) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 88520417976457) (lf 1080947480969609240) (lf 88520417976457) (lf 88520417976457)) (node (lf 31339772715033) (lf 1135020364117311566) (lf 31339772715033) (lf 31339772715033)) (node (lf 778319) (lf 990895281242079292) (lf 778319) (lf 778319)) (lf 3326229)) (node (node (lf 828750302635262088) (lf 819750793317302312) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 35738222010417) (lf 1004423672578670604) (lf 35738222010417) (lf 35738222010417)) (node (lf 138554573168874) (lf 6567806583544469602324) (lf 138554573168874) (lf 138554573168874)) (lf 3539297)) (node (node (lf 8191210140627507527822) (lf 1135039055815114792) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1728595) (lf 127556168073266) (lf 1728595) (lf 1728595)) (node (lf 16712114389) (lf 990906278640058410) (lf 16712114389) (lf 16712114389)) (lf 7084252365015470014480))) (node (node (node (lf 2885787659) (lf 783709903146827800) (lf 2885787659) (lf 2885787659)) (node (lf 62126769446929) (lf 1080966172667281466) (lf 62126769446929) (lf 62126769446929)) (node (lf 121510733439131) (lf 846758102933405716) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105595) (lf 1099005865044639804) (lf 2105595) (lf 2105595))) (node (node (lf 14161191059) (lf 1116978477548240924) (lf 14161191059) (lf 14161191059)) (node (lf 1531963) (lf 9150666042126304673878) (lf 1531963) (lf 1531963)) (node (lf 7852630117) (lf 127558113886300) (lf 7852630117) (lf 7852630117)) (lf 3506479)) (node (node (lf 15944730714125) (lf 1080963973643681832) (lf 15944730714125) (lf 15944730714125)) (node (lf 1035945575865442498) (lf 1004423673115541524) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040714415) (lf 7453286327881157722132) (lf 16040714415) (lf 16040714415)) (lf 3277173)) (node (node (lf 12953329809) (lf 7896071250339426730030) (lf 12953329809) (lf 12953329809)) (node (lf 8929206034056162730178) (lf 114361826533436) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2039929) (lf 1062950674377408560) (lf 2039929) (lf 2039929)) (lf 783705505100316688))) (node (node (node (lf 9887797105876965343236) (lf 7084387477402337886232) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1466517) (lf 9298113881832055013440) (lf 1466517) (lf 1466517)) (node (lf 51133398294605) (lf 945849389363642410) (lf 51133398294605) (lf 51133398294605)) (node (lf 8658067553) (lf 9003074072938827055186) (lf 8658067553) (lf 8658067553))) (node (node (lf 10268876947) (lf 7822257242551085383708) (lf 10268876947) (lf 10268876947)) (node (lf 68723839311931) (lf 105015709597752) (lf 68723839311931) (lf 68723839311931)) (node (lf 136355549880550) (lf 846753699786522636) (lf 136355549880550) (lf 136355549880550)) (lf 3440961)) (node (node (lf 121506572230797) (lf 1080969471201902632) (lf 121506572230797) (lf 121506572230797)) (node (lf 1053955576127045770) (lf 860290894329774122) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1085498367919587536) (lf 1044946174157078548) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3506559)) (node (node (lf 31339370061863) (lf 9150539919346505515054) (lf 31339370061863) (lf 31339370061863)) (node (lf 958549) (lf 15570878655) (lf 958549) (lf 958549)) (node (lf 8389615675) (lf 15570960432) (lf 8389615675) (lf 8389615675)) (lf 7896071233846752313360))) (node (node (node (lf 11745239183) (lf 1080947480969445400) (lf 11745239183) (lf 11745239183)) (node (lf 93696104730989123407855638) (lf 1117009263874179148) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 105181121531399715726983244) (lf 990889783683940402) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 3227907)) (node (node (lf 12282159239) (lf 1116978477548535836) (lf 12282159239) (lf 12282159239)) (node (lf 16980123837) (lf 129751499767903) (lf 16980123837) (lf 16980123837)) (node (lf 16846250187) (lf 936859782563315724) (lf 16846250187) (lf 16846250187)) (lf 3490127)) (node (node (lf 270351) (lf 116554675683368) (lf 270351) (lf 270351)) (node (lf 131405666967755) (lf 111057050353712) (lf 131405666967755) (lf 131405666967755)) (node (lf 9224480056519836713138) (lf 127554489286694) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 1117009268907638868)) (node (node (lf 1548459) (lf 9150422830154240180278) (lf 1548459) (lf 1548459)) (node (lf 135804116164807) (lf 120960239263836) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329366109) (lf 936852088934596664) (lf 68727329366109) (lf 68727329366109)) (lf 9150548910053085855760))))) (node (node (node (node (node (lf 155659) (lf 9298239956233342550032) (lf 155659) (lf 155659)) (node (lf 15906201741) (lf 8855301946572114755638) (lf 15906201741) (lf 15906201741)) (node (lf 9076798001593970114710) (lf 1004423677276291154) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672658419772) (lf 9002857885863061717048) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 13892706439) (lf 7896161310237346398232) (lf 13892706439) (lf 13892706439)) (node (lf 135802102669479) (lf 119853210615884) (lf 135802102669479) (lf 135802102669479)) (node (lf 139103053766813) (lf 108864000294968) (lf 139103053766813) (lf 139103053766813)) (lf 3260685)) (node (node (lf 10330428900450345598996) (lf 8855392004271011168284) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16980091037) (lf 860280996711710732) (lf 16980091037) (lf 16980091037)) (node (lf 68727060930661) (lf 990906276626792460) (lf 68727060930661) (lf 68727060930661)) (lf 3391835)) (node (node (lf 1319055) (lf 1080981565829988392) (lf 1319055) (lf 1319055)) (node (lf 8191291231262545068174) (lf 120959097602096) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13724918087124272316500) (lf 127556637736998) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 684626310882066448))) (node (node (node (lf 11208417415) (lf 864774695634141208) (lf 11208417415) (lf 11208417415)) (node (lf 1071961176664227982) (lf 864793389479493690) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 991329) (lf 828739306377379852) (lf 991329) (lf 991329)) (node (lf 9445872513900345000124) (lf 114362498383932) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 7674566190327676371080) (lf 9298275989428408090648) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 66524816023577) (lf 8855419056655101018196) (lf 66524816023577) (lf 66524816023577)) (node (lf 876645) (lf 15570878600) (lf 876645) (lf 876645)) (lf 3490077)) (node (node (lf 10537361555) (lf 963865983540641832) (lf 10537361555) (lf 10537361555)) (node (lf 869299194305118368) (lf 1098983321835044876) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7584210991) (lf 8117333085738890510356) (lf 7584210991) (lf 7584210991)) (lf 3260781)) (node (node (lf 2214797329) (lf 7822239238048180518958) (lf 2214797329) (lf 2214797329)) (node (lf 12470512453668838203410) (lf 114362028589112) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 7986798647) (lf 909824986230177840) (lf 7986798647) (lf 7986798647)) (lf 819734300642836496))) (node (node (node (lf 11476770955) (lf 9150368770466037219352) (lf 11476770955) (lf 11476770955)) (node (lf 12282388627) (lf 954868679756578880) (lf 12282388627) (lf 12282388627)) (node (lf 138003407855771) (lf 1098959682066612244) (lf 138003407855771) (lf 138003407855771)) (node (lf 2056439) (lf 1062963874825601098) (lf 2056439) (lf 2056439))) (node (node (lf 7748434236364146507923) (lf 7822203199355556839452) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124558541550600218) (lf 1117024657037197408) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16040927463) (lf 1099008060578234476) (lf 16040927463) (lf 16040927463)) (lf 3424567)) (node (node (lf 51131384569877) (lf 954865381221548072) (lf 51131384569877) (lf 51131384569877)) (node (lf 1663051) (lf 860280998456541222) (lf 1663051) (lf 1663051)) (node (lf 13577380161132323242032) (lf 6936804515414115024916) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3449251)) (node (node (lf 30239724216359) (lf 9298023799943902789678) (lf 30239724216359) (lf 30239724216359)) (node (lf 1744981) (lf 127556168155196) (lf 1744981) (lf 1744981)) (node (lf 141303956283625) (lf 990895278289027120) (lf 141303956283625) (lf 141303956283625)) (lf 9150368766067990708240))) (node (node (node (lf 10537279629) (lf 7822284261949826400280) (lf 10537279629) (lf 10537279629)) (node (lf 1515669) (lf 1080969471202164800) (lf 1515669) (lf 1515669)) (node (lf 68725718605853) (lf 101164197019696) (lf 68725718605853) (lf 68725718605853)) (lf 8657969249)) (node (node (lf 117108525703317) (lf 7822284264148849655836) (lf 117108525703317) (lf 117108525703317)) (node (lf 1423205656064114716) (lf 13288669279) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1925227) (lf 1062926485121531916) (lf 1925227) (lf 1925227)) (lf 3178821)) (node (node (lf 103914654638221) (lf 119852807847976) (lf 103914654638221) (lf 103914654638221)) (node (lf 5167996941) (lf 1004423674591936554) (lf 5167996941) (lf 5167996941)) (node (lf 7852679219) (lf 127557308678164) (lf 7852679219) (lf 7852679219)) (lf 107215269134376)) (node (node (lf 10994736881380318601250) (lf 981880382721572910) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 7852433429) (lf 134153707094111) (lf 7852433429) (lf 7852433429)) (node (lf 16980598971) (lf 1098993765584617520) (lf 16980598971) (lf 16980598971)) (lf 954842291477512208)))) (node (node (node (node (lf 1204363) (lf 6862891440528599253016) (lf 1204363) (lf 1204363)) (node (lf 15906349197) (lf 1116992771199696950) (lf 15906349197) (lf 15906349197)) (node (lf 794711) (lf 127558113550428) (lf 794711) (lf 794711)) (node (lf 139105067245789) (lf 127556637884472) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1225005488064806924) (lf 9298113859841822457880) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 9076653869361651925142) (lf 138546787385420) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1135028616763703452) (lf 127555697967160) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3457297)) (node (node (lf 101715094446217) (lf 9298140883638609985564) (lf 101715094446217) (lf 101715094446217)) (node (lf 516151) (lf 860288693293219852) (lf 516151) (lf 516151)) (node (lf 13429788193594314408012) (lf 1044956069225005068) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3318163)) (node (node (lf 1269903) (lf 1080983764853276712) (lf 1269903) (lf 1269903)) (node (lf 132505178595473) (lf 15570034736) (lf 132505178595473) (lf 132505178595473)) (node (lf 136905641320661) (lf 1099005863568244774) (lf 136905641320661) (lf 136905641320661)) (lf 684626313297985552))) (node (node (node (lf 84122371432583) (lf 963853888912687128) (lf 84122371432583) (lf 84122371432583)) (node (lf 62125695688745) (lf 102261024456762) (lf 62125695688745) (lf 62125695688745)) (node (lf 12691900407449786155032) (lf 945832896689225740) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 1056879) (lf 8117477222917199183932) (lf 1056879) (lf 1056879))) (node (node (lf 936836693155217544) (lf 864776894657396764) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 16711622839) (lf 1135023662652194900) (lf 16711622839) (lf 16711622839)) (node (lf 1925351) (lf 1098989368880562250) (lf 1925351) (lf 1925351)) (lf 3424553)) (node (node (lf 12550627475) (lf 1135002771930857512) (lf 12550627475) (lf 12550627475)) (node (lf 1153027620231119008) (lf 81370236190740) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16175194343) (lf 846758097833033748) (lf 16175194343) (lf 16175194343)) (lf 3375473)) (node (node (lf 6509830161) (lf 837765193303277614) (lf 6509830161) (lf 6509830161)) (node (lf 133605361361107) (lf 127556168122424) (lf 133605361361107) (lf 133605361361107)) (node (lf 16712130775) (lf 1062947375842476080) (lf 16712130775) (lf 16712130775)) (lf 954842291477217296))) (node (node (node (lf 11476885643) (lf 819738700165857304) (lf 11476885643) (lf 11476885643)) (node (lf 133602945163411) (lf 1116998268757835840) (lf 133602945163411) (lf 133602945163411)) (node (lf 9224371956933029609626) (lf 127554490007590) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2023663) (lf 1062977068965134410) (lf 2023663) (lf 2023663))) (node (node (lf 10182728842672787832836) (lf 9297942725255005323292) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 7010609527555859234970) (lf 76974941528076) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16040911047) (lf 7453151215494289850380) (lf 16040911047) (lf 16040911047)) (lf 3506491)) (node (node (lf 85837127663781805736280076) (lf 1135009369000722472) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12175328513094859710474) (lf 860290894061338662) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 132507192107217) (lf 1044936278552281108) (lf 132507192107217) (lf 132507192107217)) (lf 3391869)) (node (node (lf 127005338427527) (lf 1116988373153185838) (lf 127005338427527) (lf 127005338427527)) (node (lf 6241820755) (lf 111063962738762) (lf 6241820755) (lf 6241820755)) (node (lf 9445854497302812360888) (lf 13960265776) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 819734302119346192))) (node (node (node (lf 1140973575) (lf 9150449835259330035736) (lf 1140973575) (lf 1140973575)) (node (lf 2007229) (lf 9298239982621621616704) (lf 2007229) (lf 2007229)) (node (lf 68725987057741) (lf 15570370608) (lf 68725987057741) (lf 68725987057741)) (lf 17249050865)) (node (node (lf 3691192343) (lf 9298023790048298139676) (lf 3691192343) (lf 3691192343)) (node (lf 16980091067) (lf 115457848500306) (lf 16980091067) (lf 16980091067)) (node (lf 7181262891) (lf 936849886958518284) (lf 7181262891) (lf 7181262891)) (lf 3342661)) (node (node (lf 121508719730829) (lf 138546787221544) (lf 121508719730829) (lf 121508719730829)) (node (lf 7315496973) (lf 105015306240048) (lf 7315496973) (lf 7315496973)) (node (lf 16443662547) (lf 9002956945263654748180) (lf 16443662547) (lf 16443662547)) (lf 1080971124630487086)) (node (node (lf 11745452171) (lf 1135002771931267118) (lf 11745452171) (lf 11745452171)) (node (lf 134155184283858) (lf 1004423676739420234) (lf 134155184283858) (lf 134155184283858)) (node (lf 16846250171) (lf 129757942218800) (lf 16846250171) (lf 16846250171)) (lf 1116971880478769168)))) (node (node (node (node (lf 106501) (lf 7895909108658213191704) (lf 106501) (lf 106501)) (node (lf 26941189349391) (lf 963870382258569270) (lf 26941189349391) (lf 26941189349391)) (node (lf 712729) (lf 1099000919389798492) (lf 712729) (lf 712729)) (node (lf 141304224719069) (lf 990906279579582520) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 79724190736521) (lf 9298122867041077215256) (lf 79724190736521) (lf 79724190736521)) (node (lf 35737953558569) (lf 954876377143345230) (lf 35737953558569) (lf 35737953558569)) (node (lf 794719) (lf 909830487949262908) (lf 794719) (lf 794719)) (lf 3227925)) (node (node (lf 828750302635278484) (lf 9150666010240467468316) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1564855) (lf 909832137485139980) (lf 1564855) (lf 1564855)) (node (lf 16175177963) (lf 747678905225494548) (lf 16175177963) (lf 16175177963)) (lf 3473761)) (node (node (lf 1564823) (lf 136347495694376) (lf 1564823) (lf 1564823)) (node (lf 131955422773392) (lf 860290894866645042) (lf 131955422773392) (lf 131955422773392)) (node (lf 16443662549) (lf 990885382684278826) (lf 16443662549) (lf 16443662549)) (lf 702640709391581200))) (node (node (node (lf 10201669766) (lf 1134990677302902808) (lf 10201669766) (lf 10201669766)) (node (lf 35737416572945) (lf 954865382027067450) (lf 35737416572945) (lf 35737416572945)) (node (lf 104576584825608357357895706) (lf 1098955284020101132) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 974959) (lf 127557309005884) (lf 974959) (lf 974959))) (node (node (lf 10134659219) (lf 981870486713860124) (lf 10134659219) (lf 10134659219)) (node (lf 16711622809) (lf 1080981565830070358) (lf 16711622809) (lf 16711622809)) (node (lf 1925315) (lf 134154378346612) (lf 1925315) (lf 1925315)) (lf 3309867)) (node (node (lf 14698373275) (lf 927841584031383592) (lf 14698373275) (lf 14698373275)) (node (lf 696397) (lf 108861584039956) (lf 696397) (lf 696397)) (node (lf 16040943791) (lf 990873288056373268) (lf 16040943791) (lf 16040943791)) (lf 3539313)) (node (node (lf 12953329821) (lf 9297996778346138517550) (lf 12953329821) (lf 12953329821)) (node (lf 120410953375891) (lf 108864470483004) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577781975) (lf 909828284765110320) (lf 16577781975) (lf 16577781975)) (lf 1134986279256391696))) (node (node (node (lf 1155085) (lf 8855256894083166552088) (lf 1155085) (lf 1155085)) (node (lf 12416606357) (lf 954868680561950784) (lf 12416606357) (lf 12416606357)) (node (lf 53332555817037) (lf 108863060770858) (lf 53332555817037) (lf 53332555817037)) (node (lf 9445859000902036996286) (lf 134155989549172) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10182981046450943836164) (lf 9150404801462079504412) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9224227823600260169882) (lf 12818907184) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15503777959) (lf 9002677717688710758412) (lf 15503777959) (lf 15503777959)) (lf 3350935)) (node (node (lf 103914386186389) (lf 963875879145439272) (lf 103914386186389) (lf 103914386186389)) (node (lf 129207314768011) (lf 105014769352746) (lf 129207314768011) (lf 129207314768011)) (node (lf 141303419347153) (lf 1062958373643583508) (lf 141303419347153) (lf 141303419347153)) (lf 3359103)) (node (node (lf 126455515504774) (lf 7896161322331974303790) (lf 126455515504774) (lf 126455515504774)) (node (lf 761941) (lf 14966980806) (lf 761941) (lf 761941)) (node (lf 1153058410180968632) (lf 1062960569982206000) (lf 1153058410180968632) (lf 1153058410180968632)) (lf 9297996761853464100880))) (node (node (node (lf 5301985295) (lf 963853888912982040) (lf 5301985295) (lf 5301985295)) (node (lf 31339772796951) (lf 981901273039798348) (lf 31339772796951) (lf 31339772796951)) (node (lf 51132995575837) (lf 909824990391124018) (lf 51132995575837) (lf 51132995575837)) (lf 17248952513)) (node (node (lf 14429659287) (lf 981870486714155036) (lf 14429659287) (lf 14429659287)) (node (lf 12953559197) (lf 15570370655) (lf 12953559197) (lf 12953559197)) (node (lf 15906726059) (lf 8707709956493916209164) (lf 15906726059) (lf 15906726059)) (lf 3359055)) (node (node (lf 8117414155484147122316) (lf 1117005965339246632) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12322920488879339945998) (lf 13289119792) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16846315731) (lf 801731996492890150) (lf 16846315731) (lf 16846315731)) (lf 136347495530531)) (node (node (lf 15771984011) (lf 7084387493895012302902) (lf 15771984011) (lf 15771984011)) (node (lf 1098999269653364884) (lf 1062960569982378058) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 68727732084845) (lf 1098987172675878962) (lf 68727732084845) (lf 68727732084845)) (lf 8855391997673941401616)))) (node (node (node (node (lf 11208302727) (lf 9297861658262689251352) (lf 11208302727) (lf 11208302727)) (node (lf 96218744414351) (lf 1135007169977778230) (lf 96218744414351) (lf 96218744414351)) (node (lf 6510256153) (lf 1099008064269221996) (lf 6510256153) (lf 6510256153)) (node (lf 139104664527037) (lf 8707854095871248138296) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 114908697043081) (lf 1116976278525444120) (lf 114908697043081) (lf 114908697043081)) (node (lf 66524279136297) (lf 963886874932985940) (lf 66524279136297) (lf 66524279136297)) (node (lf 1827035) (lf 127555966402620) (lf 1827035) (lf 1827035)) (lf 3424537)) (node (node (lf 1269787) (lf 837765192095219752) (lf 1269787) (lf 1269787)) (node (lf 96718788228421268288241712) (lf 127556167761932) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1957999) (lf 891806194640175124) (lf 1957999) (lf 1957999)) (lf 3162467)) (node (node (lf 2214830105) (lf 1135043453861691432) (lf 2214830105) (lf 2214830105)) (node (lf 50033483997203) (lf 1062954527366152242) (lf 50033483997203) (lf 50033483997203)) (node (lf 16980549845) (lf 127557308858410) (lf 16980549845) (lf 16980549845)) (lf 702640711807500304))) (node (node (node (lf 5033271307) (lf 7822203197156533583896) (lf 5033271307) (lf 5033271307)) (node (lf 1466419) (lf 1116994970223116346) (lf 1466419) (lf 1466419)) (node (lf 138003542139083) (lf 945837294735736852) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105591) (lf 120960239321180) (lf 2105591) (lf 2105591))) (node (node (lf 14161207443) (lf 1134992876326158364) (lf 14161207443) (lf 14161207443)) (node (lf 33539064487979) (lf 9298239994716249522262) (lf 33539064487979) (lf 33539064487979)) (node (lf 893029) (lf 1062970467466182748) (lf 893029) (lf 893029)) (lf 3162419)) (node (node (lf 51131384569883) (lf 1116992771199516712) (lf 51131384569883) (lf 51131384569883)) (node (lf 963883583311200390) (lf 127556167827476) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8855513644349823500462) (lf 936846588960456724) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3309941)) (node (node (lf 319523) (lf 8043645202929371578414) (lf 319523) (lf 319523)) (node (lf 8043744303020015894674) (lf 945860937725395004) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121131065) (lf 1098979471933243440) (lf 8121131065) (lf 8121131065)) (lf 7822203192758487072784))) (node (node (node (lf 9887797112474035109892) (lf 837753098675372056) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 2007219) (lf 963875879816708160) (lf 2007219) (lf 2007219)) (node (lf 68725718605909) (lf 127554758443050) (lf 68725718605909) (lf 68725718605909)) (node (lf 8658067521) (lf 1062977070173093980) (lf 8658067521) (lf 8658067521))) (node (node (lf 117108257235091) (lf 837755299040804892) (lf 117108257235091) (lf 117108257235091)) (node (lf 68723570860061) (lf 101164197339192) (lf 68723570860061) (lf 68723570860061)) (node (lf 136355549880550) (lf 909804095509233676) (lf 136355549880550) (lf 136355549880550)) (lf 3473729)) (node (node (lf 121508719730843) (lf 1116998268757737512) (lf 121508719730843) (lf 121508719730843)) (node (lf 1053962173196812426) (lf 122608835444778) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1153054011731837136) (lf 8707773011286746021908) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 963877532842246168)) (node (node (lf 1333096279248805926) (lf 9298113871936450363438) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 696341) (lf 15570878559) (lf 696341) (lf 696341)) (node (lf 8255135803) (lf 129756331606064) (lf 8255135803) (lf 8255135803)) (lf 864770299735310352))) (node (node (node (lf 13892722831) (lf 1116976278525280280) (lf 13892722831) (lf 13892722831)) (node (lf 93696104730989123407757334) (lf 1135023662652096588) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 105180088500219139439820828) (lf 127555295313970) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 3285391)) (node (node (lf 14429642887) (lf 1134992876326453276) (lf 14429642887) (lf 14429642887)) (node (lf 139101174472861) (lf 134153237495924) (lf 139101174472861) (lf 139101174472861)) (node (lf 16846250155) (lf 8117477196528920117260) (lf 16846250155) (lf 16846250155)) (lf 3162451)) (node (node (lf 221199) (lf 1080980466318344232) (lf 221199) (lf 221199)) (node (lf 114912858300559) (lf 13960208432) (lf 114912858300559) (lf 114912858300559)) (node (lf 2007157) (lf 1098969576328527910) (lf 2007157) (lf 2007157)) (lf 117660831187030)) (node (node (lf 1400973) (lf 9297996782744185028662) (lf 1400973) (lf 1400973)) (node (lf 1108007568553951430) (lf 120960238477404) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68727329366077) (lf 7748479288848530505784) (lf 68727329366077) (lf 68727329366077)) (lf 981863890047156240))))) (node (node (node (node (node (lf 9518673074317735018500) (lf 702645107438092312) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 1548429) (lf 9150449851752004452406) (lf 1548429) (lf 1548429)) (node (lf 6510272597) (lf 127557442461778) (lf 6510272597) (lf 6510272597)) (node (lf 114852675792889672658288700) (lf 909835988728627256) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 13892968591) (lf 954846690329395224) (lf 13892968591) (lf 13892968591)) (node (lf 135801968418983) (lf 1135026961187029068) (lf 135801968418983) (lf 135801968418983)) (node (lf 139103053717661) (lf 909828288926007352) (lf 139103053717661) (lf 139103053717661)) (lf 3293453)) (node (node (lf 84122774184073) (lf 9298113862040845713436) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564735) (lf 105012756086796) (lf 1564735) (lf 1564735)) (node (lf 68727060930637) (lf 127557308612620) (lf 68727060930637) (lf 68727060930637)) (lf 3490139)) (node (node (lf 1564833) (lf 1117010363385823272) (lf 1564833) (lf 1564833)) (node (lf 8781650092566125297806) (lf 120952655151152) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13724936101522781798484) (lf 1044946175365038118) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 6420151563962208682000))) (node (node (node (lf 13355901063) (lf 83567984312344) (lf 13355901063) (lf 13355901063)) (node (lf 8781505959233624260750) (lf 8855301948771138011194) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 794649) (lf 846753704886894604) (lf 794649) (lf 794649)) (node (lf 9445872513899808129212) (lf 990900782289879100) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 936828446616682632) (lf 783712100156768284) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 66524279021593) (lf 9298140914424935563348) (lf 66524279021593) (lf 66524279021593)) (node (lf 942181) (lf 129755660746860) (lf 942181) (lf 942181)) (lf 3522845)) (node (node (lf 10537361547) (lf 95663954444328) (lf 10537361547) (lf 10537361547)) (node (lf 1153027620231151800) (lf 860278798225293332) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449927727) (lf 1044928581970771988) (lf 7449927727) (lf 7449927727)) (lf 3309933)) (node (node (lf 4362346521) (lf 819750796135940142) (lf 4362346521) (lf 4362346521)) (node (lf 120410953392339) (lf 945860937456959544) (lf 120410953392339) (lf 120410953392339)) (node (lf 7986667575) (lf 114361155076144) (lf 7986667575) (lf 7986667575)) (lf 837748699420753936))) (node (node (node (lf 13624254603) (lf 9297942723055982067736) (lf 13624254603) (lf 13624254603)) (node (lf 16308953267) (lf 963875879145537600) (lf 16308953267) (lf 16308953267)) (node (lf 138003407790235) (lf 846767998538055718) (lf 138003407790235) (lf 138003407790235)) (node (lf 2056431) (lf 9002956974950468698186) (lf 2056431) (lf 2056431))) (node (node (lf 1220629) (lf 783712103512260636) (lf 1220629) (lf 1220629)) (node (lf 102816351084699) (lf 1135039055815114848) (lf 102816351084699) (lf 102816351084699)) (node (lf 16577798375) (lf 6272559594774731063308) (lf 16577798375) (lf 16577798375)) (lf 3359035)) (node (node (lf 51131384569869) (lf 102261024309288) (lf 51131384569869) (lf 51131384569869)) (node (lf 50033081294923) (lf 105014500917286) (lf 50033081294923) (lf 50033081294923)) (node (lf 1657395039200722992) (lf 891813891221684244) (lf 1657395039200722992) (lf 1657395039200722992)) (lf 3539321)) (node (node (lf 56628540137479) (lf 954858784151928878) (lf 56628540137479) (lf 56628540137479)) (node (lf 696403) (lf 127555966066748) (lf 696403) (lf 696403)) (node (lf 136905641238713) (lf 127555965780016) (lf 136905641238713) (lf 136905641238713)) (lf 9297942718657935556624))) (node (node (node (lf 85771571798154) (lf 7896071238244798824472) (lf 85771571798154) (lf 85771571798154)) (node (lf 2007225) (lf 1116998268757999680) (lf 2007225) (lf 2007225)) (node (lf 53332555767885) (lf 103363220308016) (lf 53332555767885) (lf 53332555767885)) (lf 8657969217)) (node (node (lf 14295441557) (lf 864776896805077020) (lf 14295441557) (lf 14295441557)) (node (lf 12953559227) (lf 14966898824) (lf 12953559227) (lf 12953559227)) (node (lf 7449976939) (lf 1098955282677366796) (lf 7449976939) (lf 7449976939)) (lf 3227973)) (node (node (lf 121506840682637) (lf 6443073576) (lf 121506840682637) (lf 121506840682637)) (node (lf 59928551710733) (lf 127556168007722) (lf 59928551710733) (lf 59928551710733)) (node (lf 7718199347) (lf 1098992668220751892) (lf 7718199347) (lf 7718199347)) (lf 116553870016547)) (node (node (lf 10994736874783047434250) (lf 9150566940944269787182) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 134705007206611) (lf 114362766057546) (lf 134705007206611) (lf 134705007206611)) (node (lf 16846315739) (lf 127558113525808) (lf 16846315739) (lf 16846315739)) (lf 981863889644388368)))) (node (node (node (node (lf 1597579) (lf 7084252369413516525592) (lf 1597579) (lf 1597579)) (node (lf 129754989936780) (lf 954863183003811894) (lf 129754989936780) (lf 129754989936780)) (node (lf 8120967255) (lf 1062970465587028060) (lf 8120967255) (lf 8120967255)) (node (lf 139105067180253) (lf 1062958376059502648) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10035244966473436872716) (lf 963853889584152600) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 9076653869361651826838) (lf 1117024657037197388) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138553297944732) (lf 1062950676256882744) (lf 138553297944732) (lf 138553297944732)) (lf 3490065)) (node (node (lf 101715631349897) (lf 1080949679992864796) (lf 101715631349897) (lf 101715631349897)) (node (lf 516143) (lf 860290892316508172) (lf 516143) (lf 516143)) (node (lf 13429788191944845590604) (lf 8707854071681992327180) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3375457)) (node (node (lf 1564827) (lf 1117012562409111592) (lf 1564827) (lf 1564827)) (node (lf 16107839694) (lf 129755190755376) (lf 16107839694) (lf 16107839694)) (node (lf 16712114419) (lf 828755793683021866) (lf 16712114419) (lf 16712114419)) (lf 684626314640162832))) (node (node (node (lf 83572548509830) (lf 83569326489624) (lf 83572548509830) (lf 83572548509830)) (node (lf 35737416622097) (lf 1080966172667117626) (lf 35737416622097) (lf 35737416622097)) (node (lf 1794139) (lf 990868892963012620) (lf 1794139) (lf 1794139)) (node (lf 1056863) (lf 1044946176841433148) (lf 1056863) (lf 1056863))) (node (node (lf 3422724115) (lf 85767007567900) (lf 3422724115) (lf 3422724115)) (node (lf 136901614297241) (lf 9150666041026793046100) (lf 136901614297241) (lf 136901614297241)) (node (lf 1990887) (lf 120960238813276) (lf 1990887) (lf 1990887)) (lf 3162411)) (node (node (lf 14698111123) (lf 837769590141796392) (lf 14698111123) (lf 14698111123)) (node (lf 1630403) (lf 860285395295158292) (lf 1630403) (lf 1630403)) (node (lf 16175194319) (lf 108861583654932) (lf 16175194319) (lf 16175194319)) (lf 3457393)) (node (node (lf 6510092321) (lf 7822257252446690033710) (lf 6510092321) (lf 6510092321)) (node (lf 120410819158163) (lf 127555697631288) (lf 120410819158163) (lf 120410819158163)) (node (lf 16712130743) (lf 1098976173398310960) (lf 16712130743) (lf 16712130743)) (lf 79171279978512))) (node (node (node (lf 13624369291) (lf 7822239225953552613400) (lf 13624369291) (lf 13624369291)) (node (lf 133603213598867) (lf 1135012667535753280) (lf 133603213598867) (lf 133603213598867)) (node (lf 9224371956382669815962) (lf 93467615559722) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023615) (lf 1099005865984163914) (lf 2023615) (lf 2023615))) (node (node (lf 83418980732527781374738436) (lf 7084369465202851627036) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9224227824150620029098) (lf 81372988039188) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16040911015) (lf 7748299120674179547148) (lf 16040911015) (lf 16040911015)) (lf 3522875)) (node (node (lf 85837127663780156267462668) (lf 105558217064488) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12175328519691929477130) (lf 1004423674323501094) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 132507192074449) (lf 9002839851673342902292) (lf 132507192074449) (lf 132507192074449)) (lf 3416479)) (node (node (lf 127005875298439) (lf 1135002771931103278) (lf 127005875298439) (lf 127005875298439)) (node (lf 7852433491) (lf 122609104109642) (lf 7852433491) (lf 7852433491)) (node (lf 1153058410315284664) (lf 15570878512) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 9150404794865009737744))) (node (node (node (lf 3154255887) (lf 9298023787849274884120) (lf 3154255887) (lf 3154255887)) (node (lf 2007189) (lf 9298276011418640646208) (lf 2007189) (lf 2007189)) (node (lf 53332555702301) (lf 129751499767856) (lf 53332555702301) (lf 53332555702301)) (lf 17249050817)) (node (node (lf 10268893331) (lf 927827290380402716) (lf 10268893331) (lf 10268893331)) (node (lf 12685107357) (lf 120955406639196) (lf 12685107357) (lf 12685107357)) (node (lf 16040960235) (lf 8707691942095406694412) (lf 16040960235) (lf 16040960235)) (lf 3162443)) (node (node (lf 6936696433977169445004) (lf 954876376337989672) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 59929625468941) (lf 105015708942384) (lf 59929625468941) (lf 59929625468941)) (node (lf 16443662515) (lf 1044956069761875988) (lf 16443662515) (lf 16443662515)) (lf 105558217064483)) (node (node (lf 15772016811) (lf 9150666020136072118318) (lf 15772016811) (lf 15772016811)) (node (lf 120960574963860) (lf 127556906377290) (lf 120960574963860) (lf 120960574963860)) (node (lf 16846119099) (lf 134155988795440) (lf 16846119099) (lf 16846119099)) (lf 1134986279256686608)))) (node (node (node (node (lf 172037) (lf 702645111196188696) (lf 172037) (lf 172037)) (node (lf 61026184060971) (lf 9150548930943806783542) (lf 61026184060971) (lf 61026184060971)) (node (lf 8120885273) (lf 129757942898796) (lf 8120885273) (lf 8120885273)) (node (lf 141304224653533) (lf 127557308973112) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 114908697059469) (lf 981868288093667352) (lf 114908697059469) (lf 114908697059469)) (node (lf 35737953558553) (lf 963883576398102606) (lf 35737953558553) (lf 35737953558553)) (node (lf 778331) (lf 114361826869308) (lf 778331) (lf 778331)) (lf 3277077)) (node (node (lf 828746454143238280) (lf 9298239962830412316700) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564847) (lf 114358605307916) (lf 1564847) (lf 1564847)) (node (lf 16980484331) (lf 6567788569145960087572) (lf 16980484331) (lf 16980484331)) (lf 3490145)) (node (node (lf 1564815) (lf 138546787385384) (lf 1564815) (lf 1564815)) (node (lf 131955422773392) (lf 114361155444786) (lf 131955422773392) (lf 131955422773392)) (node (lf 139104933028053) (lf 1062942977795948586) (lf 139104933028053) (lf 139104933028053)) (lf 6420169578360718196752))) (node (node (node (lf 10201727113) (lf 6715398552731947221016) (lf 10201727113) (lf 10201727113)) (node (lf 62126769446953) (lf 8855392020763685584954) (lf 62126769446953) (lf 62126769446953)) (node (lf 121510733439179) (lf 801722106659618836) (lf 121510733439179) (lf 121510733439179)) (node (lf 909407) (lf 1044956072446230588) (lf 909407) (lf 909407))) (node (node (lf 10403094675) (lf 85768349745180) (lf 10403094675) (lf 10403094675)) (node (lf 136902151184537) (lf 1117010363385905238) (lf 136902151184537) (lf 136902151184537)) (node (lf 1990851) (lf 1062964969908043858) (lf 1990851) (lf 1990851)) (lf 3326251)) (node (node (lf 8043618171440365453450) (lf 954863182198259752) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1459221260487196676) (lf 114359142178836) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 16040911055) (lf 127553281327124) (lf 16040911055) (lf 16040911055)) (lf 3178869)) (node (node (lf 10805780625) (lf 864786791067549742) (lf 10805780625) (lf 10805780625)) (node (lf 133605092909203) (lf 909832140706365500) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577781943) (lf 990893079265738800) (lf 16577781943) (lf 16577781943)) (lf 6862972500923845558288))) (node (node (node (lf 15944059559941) (lf 9150404799263056248856) (lf 15944059559941) (lf 15944059559941)) (node (lf 16443187379) (lf 8855392024062220468288) (lf 16443187379) (lf 16443187379)) (node (lf 68725987057755) (lf 909820592344612906) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658067577) (lf 9003002015344788996178) (lf 8658067577) (lf 8658067577))) (node (node (lf 10182981046451145187332) (lf 7084387479601361141788) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1548349) (lf 9127583792) (lf 1548349) (lf 1548349)) (node (lf 9076870068535266164902) (lf 1044926382410612748) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3375425)) (node (node (lf 121506572230805) (lf 981890277923356712) (lf 121506572230805) (lf 121506572230805)) (node (lf 1053962173398212802) (lf 860285396771553322) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 141303419314385) (lf 1098987170662613012) (lf 141303419314385) (lf 141303419314385)) (lf 3383707)) (node (node (lf 126456052375686) (lf 954858784957300782) (lf 126456052375686) (lf 126456052375686)) (node (lf 7852499029) (lf 122609640980562) (lf 7852499029) (lf 7852499029)) (node (lf 2056315) (lf 1098989367538040880) (lf 2056315) (lf 2056315)) (lf 864770298393133072))) (node (node (node (lf 9731956875) (lf 981868287690899480) (lf 9731956875) (lf 9731956875)) (node (lf 65424767508531) (lf 116554675683404) (lf 65424767508531) (lf 65424767508531)) (node (lf 68725718556701) (lf 114361155780658) (lf 68725718556701) (lf 68725718556701)) (lf 1157563659344281792)) (node (node (lf 12282159251) (lf 85768350040092) (lf 12282159251) (lf 12282159251)) (node (lf 16980123837) (lf 15571083400) (lf 16980123837) (lf 16980123837)) (node (lf 16040943819) (lf 909835985775837196) (lf 16040943819) (lf 16040943819)) (lf 3408207)) (node (node (lf 8117414157133615890572) (lf 963886874261880872) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1504262754990153742) (lf 13288333360) (lf 1504262754990153742) (lf 1504262754990153742)) (node (lf 16846315699) (lf 828753594659766310) (lf 16846315699) (lf 16846315699)) (lf 963886881576763476)) (node (node (lf 129204361715851) (lf 837769591349788726) (lf 129204361715851) (lf 129204361715851)) (node (lf 134155184283796) (lf 1062972121162809418) (lf 134155184283796) (lf 134155184283796)) (node (lf 68727732019293) (lf 1044946176170344498) (lf 68727732019293) (lf 68727732019293)) (lf 963849491537641488)))) (node (node (node (node (lf 13355786375) (lf 783709901133512728) (lf 13355786375) (lf 13355786375)) (node (lf 855780147877691534) (lf 9298276005921082507318) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 991317) (lf 666609719791747084) (lf 991317) (lf 991317)) (node (lf 139104127525053) (lf 9003002001051137835064) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 114909770817677) (lf 1134990677303361560) (lf 114909770817677) (lf 114909770817677)) (node (lf 66524279136281) (lf 8855401042256591503444) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827031) (lf 1062952875280138300) (lf 1827031) (lf 1827031)) (lf 3375389)) (node (node (lf 3959660571) (lf 864786790262095912) (lf 3959660571) (lf 3959660571)) (node (lf 96718788228421268288241696) (lf 127552744841228) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7584211051) (lf 7453250299084138692628) (lf 7584211051) (lf 7584211051)) (lf 3342691)) (node (node (lf 2214830097) (lf 6863008546213539004462) (lf 2214830097) (lf 2214830097)) (node (lf 12470512453668972429395) (lf 860290895269298232) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 1135043461982863572) (lf 8707854088174666743850) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 702640713149677584))) (node (node (node (lf 5033517067) (lf 7895990173451506008088) (lf 5033517067) (lf 5033517067)) (node (lf 11289920813158002606098) (lf 1135009369001033786) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 138003542139035) (lf 990873291009523732) (lf 138003542139035) (lf 138003542139035)) (node (lf 2105583) (lf 15570960582) (lf 2105583) (lf 2105583))) (node (node (lf 12013756563) (lf 6862972507520915324956) (lf 12013756563) (lf 12013756563)) (node (lf 32439015923739) (lf 1080983764853325914) (lf 32439015923739) (lf 32439015923739)) (node (lf 958565) (lf 1098999264485212252) (lf 958565) (lf 958565)) (lf 3227955)) (node (node (lf 18143888187405) (lf 1135007169977434152) (lf 18143888187405) (lf 18143888187405)) (node (lf 1035941177349128326) (lf 127553281712148) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1974385) (lf 7748434233061047418900) (lf 1974385) (lf 1974385)) (lf 3342709)) (node (node (lf 352291) (lf 864786792409727022) (lf 352291) (lf 352291)) (node (lf 8929188018558074372242) (lf 990896933999181884) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13872528070710259515448) (lf 108864268107824) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 7895990169053459496976))) (node (node (node (lf 86321394720907) (lf 8855274908481676066840) (lf 86321394720907) (lf 86321394720907)) (node (lf 16443138197) (lf 8855401031261475225664) (lf 16443138197) (lf 16443138197)) (node (lf 51133398294557) (lf 1062942979675488298) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658034801) (lf 1099005867192123484) (lf 8658034801) (lf 8658034801))) (node (node (lf 10537312403) (lf 8855274910680699322396) (lf 10537312403) (lf 10537312403)) (node (lf 68723839311901) (lf 103363220332604) (lf 68723839311901) (lf 68723839311901)) (node (lf 16108036326) (lf 114358604922892) (lf 16108036326) (lf 16108036326)) (lf 3506497)) (node (node (lf 88521223348365) (lf 1135012667535654952) (lf 88521223348365) (lf 88521223348365)) (node (lf 8634058124478159274122) (lf 114360618573866) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1153054011731804368) (lf 9002920916466635718676) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 107212585041944)) (node (node (lf 162731479400489) (lf 963865984212058158) (lf 162731479400489) (lf 162731479400489)) (node (lf 7852433429) (lf 15571083462) (lf 7852433429) (lf 7852433429)) (node (lf 16980599027) (lf 134154378182704) (lf 16980599027) (lf 16980599027)) (lf 8855301925681393827856))) (node (node (node (lf 11745222795) (lf 1134990677303197720) (lf 11745222795) (lf 11745222795)) (node (lf 101717107957927) (lf 117654187327564) (lf 101717107957927) (lf 101717107957927)) (node (lf 105181121531399715726983196) (lf 1062947377721999410) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 3318163)) (node (node (lf 14429905047) (lf 927827291588378652) (lf 14429905047) (lf 14429905047)) (node (lf 1548445) (lf 134149546344543) (lf 1548445) (lf 1548445)) (node (lf 15772246187) (lf 1044946173620207628) (lf 15772246187) (lf 15772246187)) (lf 3277139)) (node (node (lf 86441664369572614215221262) (lf 1117009263874179112) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 131405666967751) (lf 13959422000) (lf 131405666967751) (lf 131405666967751)) (node (lf 68727597867093) (lf 8117396146029278461990) (lf 68727597867093) (lf 68727597867093)) (lf 1117010368419266646)) (node (node (lf 1941675) (lf 864791189114060854) (lf 1941675) (lf 1941675)) (node (lf 999917328870719638) (lf 122610312151132) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 68727329235005) (lf 8117414170323392626744) (lf 68727329235005) (lf 68727329235005)) (lf 1080943082923098128))))) (node (node (node (node (node (lf 1138823) (lf 6420169582758764707864) (lf 1138823) (lf 1138823)) (node (lf 1941693) (lf 9298023804341949300790) (lf 1941693) (lf 1941693)) (node (lf 712789) (lf 1099000918718709842) (lf 712789) (lf 712789)) (node (lf 114852675792889672121417788) (lf 114362498351160) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1187857) (lf 8855392002071987912728) (lf 1187857) (lf 1187857)) (node (lf 7010591510958326464662) (lf 131948912312396) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138553297944788) (lf 114361558433848) (lf 138553297944788) (lf 138553297944788)) (lf 3326221)) (node (node (lf 101715094462601) (lf 963856088607408156) (lf 101715094462601) (lf 101715094462601)) (node (lf 532543) (lf 76972189679628) (lf 532543) (lf 532543)) (node (lf 13429788193594314408036) (lf 1062963870664851468) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3244381)) (node (node (lf 1826977) (lf 1135024762163740712) (lf 1826977) (lf 1826977)) (node (lf 8781650092566125265038) (lf 122610311200816) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13724936103172250566740) (lf 127557308825638) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 6715299469142098378768))) (node (node (node (lf 13356032135) (lf 927825091356852248) (lf 13356032135) (lf 13356032135)) (node (lf 35737416622121) (lf 9150449853951027707962) (lf 35737416622121) (lf 35737416622121)) (node (lf 8120967193) (lf 909804099670196236) (lf 8120967193) (lf 8120967193)) (node (lf 9335178535360133824700) (lf 127556637917244) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 936836693155233932) (lf 819740897712603164) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 12953526455) (lf 1080980466318442580) (lf 12953526455) (lf 12953526455)) (node (lf 942187) (lf 127556905926730) (lf 942187) (lf 942187)) (lf 3440927)) (node (node (lf 12550643867) (lf 1080959575597105192) (lf 12550643867) (lf 12550643867)) (node (lf 9445602264933595545760) (lf 860280997248581652) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7449731119) (lf 801722100888240148) (lf 7449731119) (lf 7449731119)) (lf 3342701)) (node (node (lf 6509830169) (lf 9297978763947629002798) (lf 6509830169) (lf 6509830169)) (node (lf 133605092925651) (lf 990896933730746424) (lf 133605092925651) (lf 133605092925651)) (node (lf 16712130803) (lf 990889780730806320) (lf 16712130803) (lf 16712130803)) (lf 864770297587630096))) (node (node (node (lf 11476787339) (lf 6863008534118911098904) (lf 11476787339) (lf 11476787339)) (node (lf 12550824083) (lf 105559559340096) (lf 12550824083) (lf 12550824083)) (node (lf 8191345281055680184474) (lf 114360350474278) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056415) (lf 1044956073385754698) (lf 2056415) (lf 2056415))) (node (node (lf 15944596496389) (lf 8855220867485170778140) (lf 15944596496389) (lf 15944596496389)) (node (lf 138001260109995) (lf 1135043453861691488) (lf 138001260109995) (lf 138001260109995)) (node (lf 15638257863) (lf 666609713886167052) (lf 15638257863) (lf 15638257863)) (lf 3391803)) (node (node (lf 85837127537679366701088780) (lf 1080966172666970152) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12175328519692063703115) (lf 860285396503117862) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 1657395039200706608) (lf 7748461254658811691028) (lf 1657395039200706608) (lf 1657395039200706608)) (lf 3187075)) (node (node (lf 100617059360903) (lf 95663954690094) (lf 100617059360903) (lf 100617059360903)) (node (lf 7852433491) (lf 1062954528037240892) (lf 7852433491) (lf 7852433491)) (node (lf 141303956185273) (lf 1062952873400696880) (lf 141303956185273) (lf 141303956185273)) (lf 6863008529720864587792))) (node (node (node (lf 1171471) (lf 864774697781821464) (lf 1171471) (lf 1171471)) (node (lf 16443187349) (lf 1135012667535917120) (lf 16443187349) (lf 16443187349)) (node (lf 68725987057749) (lf 13288669232) (lf 68725987057749) (lf 68725987057749)) (lf 8657838145)) (node (node (lf 14295474325) (lf 8855301932278463594524) (lf 14295474325) (lf 14295474325)) (node (lf 1548475) (lf 111059801989194) (lf 1548475) (lf 1548475)) (node (lf 7315742795) (lf 891813890684813324) (lf 7315742795) (lf 7315742795)) (lf 3260741)) (node (node (lf 103914386137229) (lf 131948912148520) (lf 103914386137229) (lf 103914386137229)) (node (lf 7315628109) (lf 1062954526829281322) (lf 7315628109) (lf 7315628109)) (node (lf 16577896691) (lf 8117513229723985657876) (lf 16577896691) (lf 16577896691)) (lf 131954482479144)) (node (node (lf 10994736881380117200906) (lf 1080959575597514798) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 121510330785941) (lf 122609506795594) (lf 121510330785941) (lf 121510330785941)) (node (lf 16846315707) (lf 1062970465587003440) (lf 16846315707) (lf 16846315707)) (lf 79171280273424)))) (node (node (node (node (lf 106662426919046) (lf 702645109854011416) (lf 106662426919046) (lf 106662426919046)) (node (lf 1433647) (lf 8855392018564662329398) (lf 1433647) (lf 1433647)) (node (lf 6510272537) (lf 1062972122370768988) (lf 6510272537) (lf 6510272537)) (node (lf 139105067180221) (lf 936859785516105784) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1225005489071464462) (lf 8855401009271242670104) (lf 1225005489071464462) (lf 1225005489071464462)) (node (lf 9076653868811560468630) (lf 1135039055815114828) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1135028616763703452) (lf 1098979473275912248) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3522833)) (node (node (lf 6789122479188201341064) (lf 1116978477548699676) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1581247) (lf 108861047169036) (lf 1581247) (lf 1581247)) (node (lf 13429788193594314358860) (lf 1062977064804384780) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3408225)) (node (node (lf 1826971) (lf 1135026961187029032) (lf 1826971) (lf 1826971)) (node (lf 14027440272) (lf 134153237332016) (lf 14027440272) (lf 14027440272)) (node (lf 139104664576213) (lf 909820588183650346) (lf 139104664576213) (lf 139104664576213)) (lf 8855121781696298680336))) (node (node (node (lf 83572548509830) (lf 1080947480969150488) (lf 83572548509830) (lf 83572548509830)) (node (lf 62126769446959) (lf 1116994970222952506) (lf 62126769446959) (lf 62126769446959)) (node (lf 51133398278219) (lf 127552745177100) (lf 51133398278219) (lf 51133398278219)) (node (lf 1007727) (lf 8707773033276978577468) (lf 1007727) (lf 1007727))) (node (node (lf 5570207763) (lf 954848888546983964) (lf 5570207763) (lf 5570207763)) (node (lf 12953526425) (lf 9298239993616737894484) (lf 12953526425) (lf 12953526425)) (node (lf 1892547) (lf 15570960520) (lf 1892547) (lf 1892547)) (lf 3244331)) (node (node (lf 12550627467) (lf 864791188308672552) (lf 12550627467) (lf 12550627467)) (node (lf 1663171) (lf 860288693830090772) (lf 1663171) (lf 1663171)) (node (lf 16175194287) (lf 909808493555744788) (lf 16175194287) (lf 16175194287)) (lf 3482023)) (node (node (lf 10805813401) (lf 8855274920576303972398) (lf 10805813401) (lf 10805813401)) (node (lf 133604958691475) (lf 1062954527768805432) (lf 133604958691475) (lf 133604958691475)) (node (lf 16577880279) (lf 846777889042399280) (lf 16577880279) (lf 16577880279)) (lf 1080943082922639376))) (node (node (node (lf 13624500363) (lf 7896026202248525037592) (lf 13624500363) (lf 13624500363)) (node (lf 1089973376620322962) (lf 927847082797678656) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1810525) (lf 801734201287524394) (lf 1810525) (lf 1810525)) (node (lf 1958111) (lf 9003074068540780544074) (lf 1958111) (lf 1958111))) (node (node (lf 10182981046451145187346) (lf 819740899189112860) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 9224227824150620029082) (lf 105014501638182) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16577781959) (lf 8117234002149041668108) (lf 16577781959) (lf 16577781959)) (lf 3178813)) (node (node (lf 85837127663781805736230924) (lf 927847081589604392) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 129207314800843) (lf 1062954526560845862) (lf 129207314800843) (lf 129207314800843)) (node (lf 141303419347177) (lf 891816090244972564) (lf 141303419347177) (lf 141303419347177)) (lf 3473789)) (node (node (lf 100067236438150) (lf 927837187193028654) (lf 100067236438150) (lf 100067236438150)) (node (lf 5704933397) (lf 13960265919) (lf 5704933397) (lf 5704933397)) (node (lf 1121531563521933496) (lf 114362765885488) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 7084387473004291375120))) (node (node (node (lf 5301739535) (lf 927825091357147160) (lf 5301739535) (lf 5301739535)) (node (lf 1098981675520901268) (lf 113256140750924) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 68725987057693) (lf 134149546344496) (lf 68725987057693) (lf 68725987057693)) (lf 17249018097)) (node (node (lf 10268893319) (lf 954848888547278876) (lf 10268893319) (lf 10268893319)) (node (lf 16980091067) (lf 122610311561308) (lf 16980091067) (lf 16980091067)) (node (lf 16846266603) (lf 7453331359479384997900) (lf 16846266603) (lf 16846266603)) (lf 3244363)) (node (node (lf 8117414157133615939732) (lf 113256140750888) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1695823) (lf 105015977410608) (lf 1695823) (lf 1695823)) (node (lf 16577880275) (lf 9003001981259928535060) (lf 16577880275) (lf 16577880275)) (lf 1080971125838446656)) (node (node (lf 12550758539) (lf 9298239972726016966702) (lf 12550758539) (lf 12550758539)) (node (lf 1098999269653364884) (lf 127556905590858) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9298289549712696230074) (lf 1099008059235991600) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 927820694518611984)))) (node (node (node (node (lf 9597689991) (lf 8855139800492854706200) (lf 9597689991) (lf 9597689991)) (node (lf 25841409253391) (lf 1080963973644025910) (lf 25841409253391) (lf 25841409253391)) (node (lf 794709) (lf 129757942218847) (lf 794709) (lf 794709)) (node (lf 141304224522429) (lf 1062963873617641528) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 114908697059465) (lf 9298140881439586730008) (lf 114908697059465) (lf 114908697059465)) (node (lf 66524816023607) (lf 981897974907617358) (lf 66524816023607) (lf 66524816023607)) (node (lf 778327) (lf 945859284968292412) (lf 778327) (lf 778327)) (lf 3293461)) (node (node (lf 828750302635278472) (lf 9298275991627431346204) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1581121) (lf 945860934504169484) (lf 1581121) (lf 1581121)) (node (lf 16980517101) (lf 1044926382947483668) (lf 16980517101) (lf 16980517101)) (lf 3514795)) (node (node (lf 1826959) (lf 1117024657037197352) (lf 1826959) (lf 1826959)) (node (lf 16107839632) (lf 1004423675128807474) (lf 16107839632) (lf 16107839632)) (node (lf 16980582645) (lf 1044946175633473578) (lf 16980582645) (lf 16980582645)) (lf 6862891436130552741904))) (node (node (node (lf 1006739467) (lf 7084333434206809341976) (lf 1006739467) (lf 1006739467)) (node (lf 62125695639569) (lf 9298113878533520130106) (lf 62125695639569) (lf 62125695639569)) (node (lf 138003542139091) (lf 828743704423890964) (lf 138003542139091) (lf 138003542139091)) (node (lf 115457138689183988937637950) (lf 8707854098070271393852) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12013707411) (lf 1080949679992406044) (lf 12013707411) (lf 12013707411)) (node (lf 1116998273120780440) (lf 1135024762163822678) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 133056612319426) (lf 1098993766927073362) (lf 133056612319426) (lf 133056612319426)) (lf 3359023)) (node (node (lf 1286173) (lf 100062001020968) (lf 1286173) (lf 1286173)) (node (lf 127008023109831) (lf 990873288258060308) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911023) (lf 1098959680723877908) (lf 16040911023) (lf 16040911023)) (lf 3228021)) (node (node (lf 12953329817) (lf 7822284274044454305838) (lf 12953329817) (lf 12953329817)) (node (lf 133605361344659) (lf 114362028621884) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577650871) (lf 127555697311792) (lf 16577650871) (lf 16577650871)) (lf 7084333429808762830864))) (node (node (node (lf 42333143965709) (lf 9297978751853001097240) (lf 42333143965709) (lf 42333143965709)) (node (lf 1548467) (lf 9150539929242110165056) (lf 1548467) (lf 1548467)) (node (lf 53332555816989) (lf 114360618909738) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658067569) (lf 1099005866521034834) (lf 8658067569) (lf 8658067569))) (node (node (lf 86321931657363) (lf 837755297698627612) (lf 86321931657363) (lf 86321931657363)) (node (lf 35738222026781) (lf 105015306944562) (lf 35738222026781) (lf 35738222026781)) (node (lf 136905372803303) (lf 828739301008605196) (lf 136905372803303) (lf 136905372803303)) (lf 3408193)) (node (node (lf 103914386186381) (lf 105559559241768) (lf 103914386186381) (lf 103914386186381)) (node (lf 981897982089117834) (lf 860288695306485802) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1153054011731837160) (lf 7748542319452104507412) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3408255)) (node (node (lf 1035927981531652230) (lf 8855392014166615818286) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6241820693) (lf 120959567388764) (lf 6241820693) (lf 6241820693)) (node (lf 8389615707) (lf 120960238452784) (lf 8389615707) (lf 8389615707)) (lf 7822284257551779889168))) (node (node (node (lf 9731956871) (lf 83569326784536) (lf 9731956871) (lf 9731956871)) (node (lf 93694038668630720082395158) (lf 1080980466318344268) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 68725718491165) (lf 945853787410153522) (lf 68725718491165) (lf 68725718491165)) (lf 3162371)) (node (node (lf 14429642899) (lf 1080949679992700956) (lf 14429642899) (lf 14429642899)) (node (lf 12953559197) (lf 129755190984812) (lf 12953559197) (lf 12953559197)) (node (lf 16040943787) (lf 127556637523980) (lf 16040943787) (lf 16040943787)) (lf 3457359)) (node (node (lf 270363) (lf 981901273039798312) (lf 270363) (lf 270363)) (node (lf 114912858300615) (lf 111063492804656) (lf 114912858300615) (lf 114912858300615)) (node (lf 16309182643) (lf 114360349753382) (lf 16309182643) (lf 16309182643)) (lf 116561319559252)) (node (node (lf 1053944579064422538) (lf 8855274924974350483510) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1761367) (lf 115462680338514) (lf 1761367) (lf 1761367)) (node (lf 70926889558125) (lf 127557308923954) (lf 70926889558125) (lf 70926889558125)) (lf 8855401004873196158992)))) (node (node (node (node (lf 11208351879) (lf 819738698689347608) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176664260774) (lf 864793388137316410) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 696345) (lf 765688911594078220) (lf 696345) (lf 696345)) (node (lf 9445872513900345131228) (lf 1099005864776204344) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 114909770817673) (lf 9150666008041444212760) (lf 114909770817673) (lf 114909770817673)) (node (lf 35737953443865) (lf 9150548947436481200212) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827023) (lf 1098981672299167804) (lf 1827023) (lf 1827023)) (lf 3391773)) (node (node (lf 6107144219) (lf 95662612267048) (lf 6107144219) (lf 6107144219)) (node (lf 96718788228421268288176160) (lf 1062954524816015372) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7584211047) (lf 936842190913880084) (lf 7584211047) (lf 7584211047)) (lf 3178861)) (node (node (lf 4362346525) (lf 7084369475098456277038) (lf 4362346525) (lf 4362346525)) (node (lf 12470404365078758055954) (lf 108864470450232) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 2023543) (lf 828760191729549360) (lf 2023543) (lf 2023543)) (lf 9297861653864642740240))) (node (node (node (lf 9597722763) (lf 783709904489005080) (lf 9597722763) (lf 9597722763)) (node (lf 11289920815357025861650) (lf 9298239979323086733370) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 138003407855819) (lf 127553282048020) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105567) (lf 990906280787542090) (lf 2105567) (lf 2105567))) (node (node (lf 14161240211) (lf 7084333436405832597532) (lf 14161240211) (lf 14161240211)) (node (lf 67623924949035) (lf 1117012562409160794) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892455) (lf 129757942448236) (lf 1892455) (lf 1892455)) (lf 3309875)) (node (node (lf 33537050976269) (lf 864793387331960872) (lf 33537050976269) (lf 33537050976269)) (node (lf 1035945575395639430) (lf 1062954525352886292) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1657395039200723052) (lf 8117369114535909539860) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3252619)) (node (node (lf 417827) (lf 8855301942174068244526) (lf 417827) (lf 417827)) (node (lf 8929206032956583854226) (lf 990895278490615868) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 136905775554793) (lf 909830483788398640) (lf 136905775554793) (lf 136905775554793)) (lf 783705506442493968))) (node (node (node (lf 9731940491) (lf 9297996766251510611992) (lf 9731940491) (lf 9731940491)) (node (lf 1548473) (lf 9150548936441364922432) (lf 1548473) (lf 1548473)) (node (lf 68725718605901) (lf 1098971776694517802) (lf 68725718605901) (lf 68725718605901)) (lf 8658034785)) (node (node (lf 14295408787) (lf 9150422815860589019164) (lf 14295408787) (lf 14295408787)) (node (lf 1423172670715281436) (lf 105015978033212) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 16644907238) (lf 990868890009862156) (lf 16644907238) (lf 16644907238)) (lf 3522881)) (node (node (lf 103914654638229) (lf 116553870311464) (lf 103914654638229) (lf 103914654638229)) (node (lf 6241755211) (lf 945860936517435434) (lf 6241755211) (lf 6241755211)) (node (lf 1153054011597586640) (lf 945870280889876500) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 1116999920173121560)) (node (node (lf 1400875) (lf 8855401021365870575662) (lf 1400875) (lf 1400875)) (node (lf 7852499029) (lf 129755660517471) (lf 7852499029) (lf 7852499029)) (node (lf 16980599019) (lf 990907372917112880) (lf 16980599019) (lf 16980599019)) (lf 9150449830861283524624))) (node (node (node (lf 13892706443) (lf 7822347312344609701912) (lf 13892706443) (lf 13892706443)) (node (lf 101717107957911) (lf 1080981565829988428) (lf 101717107957911) (lf 101717107957911)) (node (lf 139103053766869) (lf 1098976174741028914) (lf 139103053766869) (lf 139103053766869)) (lf 3178765)) (node (node (lf 1253401) (lf 8043735265026314502172) (lf 1253401) (lf 1253401)) (node (lf 2072765) (lf 860268902083624972) (lf 2072765) (lf 2072765)) (node (lf 9224444023324234301610) (lf 8707773006888699510796) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3342681)) (node (node (lf 1319067) (lf 1135023662652096552) (lf 1319067) (lf 1319067)) (node (lf 114912858267791) (lf 115461539381296) (lf 114912858267791) (lf 114912858267791)) (node (lf 13724936103172250681444) (lf 936852087726637094) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 136352529055840)) (node (node (lf 12684976269) (lf 7822284278442500816950) (lf 12684976269) (lf 12684976269)) (node (lf 1108007568553951382) (lf 15570960479) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68726792364093) (lf 1044938479991488568) (lf 68726792364093) (lf 68726792364093)) (lf 1116971880478933008))))))
set_option maxRecDepth 524288 in
private def p28247 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3caa789c49d1e253cbe1888f2e9e7b0cc479e4f21855e3c827abc1ab1ded3b063338ec09e1b13ac7864ee3865e3b8a772c5771dc93b461978ed09dbb0cbc76e4ecf89363b3a6a6c3151a993a261888e88843f0c5410f4225862a08921c4c49f07110d76197835c86af0cbc1ab4355865e0d521c1c49f07050e1e24f838685130c4c144428d86260a32147c313051d0ee619883b885a70c4416942cd86220b32165c31105950f0619883c087770cc41dd433f865a0cfa201c49d0805100624e840087ff12741ff428786260a1a145c31305150d061968340867b0cb419e4339865a0ce219dc32d06750d66197835886b70cbc1ad43bf86620efa1fdc49d07f50ff624e83fc864b0c3c1924327861e0c9a191c30f0645113624d844c8893126c22444478936111a225c49b0895399e1978e669e730ab47ab4efd86623ce274dc1b31df93a4624e8e908e870c4c74d469b8e861a6a110c1cf03aa13341104f69843a020403c802c8d571d0c35546c38e861b0a7b3c52f0aad3d960da80a89ec71ba439d4f61836e0ca27afc6970e753d7600f8f5903a5157e098855e9eb7178c2ee824e9eb3020403e800e9eaf0c4c2d680f105153d566998dc3027e337a1dec33107793d4e18a80791a993d460cf82d71e9f04740a44f4d826201d40cc46a58dc21a927a5c1b5021d3d262f182cc9e8b132426f4c3f8a5614a425b4849862603c414347418e861d0240fc849187e208c14b881e987f0a8c14e892e90930a9414d82a1109130f60318172985b326c617813f187d30767a28c2d0286051460e4c2d987a04fc6164f478992136a7a2cc39184a050464c4d0186c20dac680493b9ade0f3c72a43bd8aee0ef242ac93b10a93d0e092806102d93d0633585170c410ef606083bc9e7f0cbc27e84b6859f0c441674a0582fe062408746b58da61ad249dca05053e0a5449d4a0592b60a64502485590aa20c4149886a9e7b02e41df4f3b8036075279cc49b093a0ee279bc4d1099a194a79ac1e9059908f60df823c9e6706bc0874f3184622702797c5e3059d3cb652588f905ae28ba75ec66b1d793cae33683269e530cc41de4f278a2a12da792c28d01e203e40194f2389920742790c30f036e0bd41934f1f80da0862168c31105a13c7618885e305a13c6e0d88063014d088e18a82229e330c3c0d9832283c306f401c81e09a1b087c67fc5370a6612da67dccfb19fe0d846864cff86be33ee67f836719f53c5e32186390ba13c5632b86049e2703cc1ff4f1180263c2a787c17f03120442786c1bd007a079a785c4bb06691ba638586e89e1305fc0c481168d2f1c2c34b4f07854a160a782c36902823a5c75a8f038dd61a6636986989e0312ac25685ee9cdf134c7374eff835601b4345c7130e5e1a2c0474efd85f63bee33683289df3196c18e4ef78926198c2504ef583720ca20aec06300c2057400f800e9de712e42fd850c9de3158c1ee80ad01a208f4777c0ab0d213bb676f86690ca53bae2e085c70ca51aee01e81e481571d1c35d40a58156060c0524ee9845608d43db4119896e162428c4115822a060408c4ee781ca0fd2772c0c1078109e618582789d830c1c760424b801e39d4125828a9dc701141ab46b78eaa1ada770c70f0d3f1d3434f472b81e6045a379c663092614841ba85450e561bca76fc5df0bba12da76ec04506b1390e6ed83611b9d341e721836306c2341a721ce4306d633e276dc4f906aa179425b432b861e0caa76cc5c509b53b5e2f084830c493b5608f84329da7148c1158544870b127c04283849da301141ad4ecf8bca0eac2244ecd89063b2e18186269d930d9c1b48d069d8f340c1b58e509d8b124c0d68ec109423b0e36e87158e2e1c52760c1ad06413afe18885eb1d7b14a43294ebb89360c442f686529d7316543114eb780f205d60dc80a082e705cc0bf81749d6b0f8c05680d29d670a7c14c89fc9d6306d408b4eaf809612bc25581f71d5b04ac0074eab813600c2754c52f0ab5174e2f186528b9f174c31d85ce9d4f19ac30f4ea589ce1422751c4e90a113a860d781129d3f1b94390c73f0e413a762fd85848cf719ec39c85849d3716dc07e828a8ddb1bb43a386e29d33042408281989d2f12f400a83e306693a562a785490ca53a4e1e880af01a53a462db80fd07fd1a5639486949d1f1bb43a3867e9d1b16fc2e186529d1714b42ad4d4d8a5e088a2afc5e10891143e1978d4c85031324140850b80460752251c50f0946142a2acc5590c7a157a6a6c4fd009e0d626a1cd4d1aa209946a14d4d84d6097c6a64e898bd60b32059c0b5016606621c2c5390709398e18a82208c53127c29c838882bb05440ae8061033202cc73146278c4e18e43144e6380ca003c0a8815d1cc53a1e012800e9d0b03c4154810e8d7b127c1c246ad8d7a1ab2395c7550e553a0e3a386ec9d031d1c35646f189d21bc273fc0f303311bf633d86fc8de31c7c28646bd8e8e1c7a10ec315043919f633e86f08d5f1af439f86ae9cfb024473dc7131cf31cbc3454e7781ee03ec0074e7581f203d40074e7381de03b40074329861e0ca2738c06d045a023a737c02703a939b636287550e910c7e183831e9cd706040c48170950321ec544840f150139a60d780f1022d399e092812906b538461b1836b1c21399600f8e6380460662730c22f04721f0a72fc1ad0639) (ReplayFast.packedGroup 6 0x6dc1914e87833202ec74350738cd216542e6507180ea01dc0074125824a048c837c02b001d41b608e906b8bb20b02834c5b5051d411e22983451c7d0bde17b8328a00706ac8014eb7837201e475b90471cc51d4623b8750a0bb41745634eb783f63ada82dc1b920b5419e158867106551d4616d8750a0cb0bc47fe502b85b640aa831ce75001e090c14550478c7a411a830ce770801417e231845d15554176214889ca0b70bc4191488da0b6226c208888ca0b7104c2148ab4a0b3108c20b8888a0931094824505781fa100a824c4230816224275bceb7209201e431e8223003606e41788323055e00ca724ccfb06c60dac7245055884e2a0205dc0bf01760662829c3ad09193f464a389991fa222da828c46b08da114c485504fa09e11ac237880ea09f21f4236881aa09b0e241c6504b88d611b42328904a09306e4823c2f10651411600380329df70bd477d42e9824e0ba40b650438622049c0cc50418bce17ac25b503f8a7202141c3503d85863e9636386d69f0b06b47c245db8bb63e927ecc19d0cae015c7ec503b80ae06747ed90399cf60232774c66303563ba281bc081038e088a06dc0db001d40d61d283fea0670e44811c539204540c60d08fdaa05f175c303502d8462150a80fd01f029140ae2828750a05340a44878477151140a6237846b11f11bde37b8712a04f03f42004f1f8cb23c7a812cf590445408e0428222a04304b40cc46a58d4a052a80fc6a30d951d4608e85d90ea2052a80ec1eb1cc5406e34b86b2a0330e947484fd585ca3f527b6c0851ed9405e34386eaa02b17ac0f882d0a0273c140075011831602a2807c5170ab53dfe0d68f7ea01b01d4053500b82660b3a0a3c0c9028d4026381870ea00f0c7c0a590058d461b72801c06f01193ba6290806f1dd13f662828fe09fab3f640f4832902fe060c7ea50018c8a3eaa7ffc1b1001e048c06b816c9ffb19cc77a4fcf823a3f3a7fdc123024a003a7fcc0f308013f3e16d8fce9df706e477d4ff78e061bd27fac63b0c8618927f9c6870e4d3fc666f835f19b53fbe2d786529fdb0d141b9c52706e515c62b886529fd706cc7f4c67306513f9e73383889faf049c7eb4dd186d20d8c6e84fe5874a112432183fe9fc714041064fe180da148c7744f1d83d23eac0c58f1c9fbf047416b814a9fbb0b7432d831e8a4b06747ed82db0a493f6e237865909413f660f486390c7a0b440c58faa9dff08c477f4fd783d23f567d58fd38c8a0b427e8c11d1f9f17641614e7f893a39fa7e6c65b1f913f2e339855c9f930c7c3038fc78e521b5a7e2c0d7001d151e033817b0a8d3f0e1d28f129f83176c1a284329f7f39d41464fbd80e60dd27ddc5ed08993ee602f800e9f6f113422583a5092114962ec811d061211bc32c81a109261c3438786c50d3e1ca416182c10292052c30386051d7a00e42748563015a015c284871f1d0202ac25481e5047a168c29286a89f6b06d40504fb384723dfa7d8c0f105153ebe116806d1f130c7c7c4808c849b179c095824d05a53eb603c8fab83d2398a7d4c7330a851d4630386a58d4a1d427d3c1210bb60b0a7d2c12108653e8e03c8f1a9f43060c0c881109f3f03c41464f9d8036074a78fcf1f09413e6e26481d29f3314b403d855d1e9a0e1a7cbc4d3067d3e5608f84630bae10ca7c9c0c902913e4632584008a8f0b0c0ef8e628a83151c31585409f1f06842504f8d833e3e2e332831e9f131a3436e4f8780f2398a7c2c667063d3e0e0a08d349f0301e47b74f7f8cce0c7c761cec309413df607881129ef71cb42a24f7982963b8425047338dbe1cca7bbcf0500613dd625087318e2a1cc27b9c68f011d3dc603c81e91edf14bc7314f6d8a72398a7b5c4c91e753d3626384de9e6b023c34785448dfb1bf43734f258322045a78fc6070e521c3a345c68b1ead1ad635a86a69e2306cc1954f05802e00640cc4ef9836e0caa73ece7d1ead3bc60be871a9dd302342a1868f8d1e1cca76dc52d070d3b56003802c9d93175c39c4ec78446353429b84da9d8b14bc10f46cd8d9a1c6275ec6050972181a125c31304953ae61898f249a1b0c546864eb5837e3bc2738c3071d89397e7648ec690ab126c7a6475986d63c423abc5df1d791d561868f1e8ea70c5479a474d903e21523a5c2371dd11d1e1838ef88e7f005478246bb89d61aea39cc4951da91cbe1978eda8e2f005475a470b8cd23ae2190c3070641078e0de81e283cf06f40f341e5837a0792382c1a91ce1128624984a084f70c2c13d4219861a086213bc30b04ed08fe0df823e8dc30c1c72f431d860e0c7218dc307063510ce24a843286e712641b946df8dc21b7a366c6e10d991a3e370868e82fb1c5c0be46a38e2e1a8a37cc7170df11b4e38b87048d1b1c5c34646878da61a1a360c6d30d811a1638586848e5b1cbc39646f78e5e1bda394c74d0e951c0e3a687028d8f1d3436346a98eaa1aa2380c7550e011b163aa86c48e3b1ca439c47098e521c22383c73f0e0d1bbe39f86ee8da31cfc36846818e7e1a02254c747095119de3a386768df71d1c37d46378eae18da38dc7590c6d1aa63a9863689531c6c25446a78e3a12a20bec6a902f919e6353817c800b19e400246778cee0012160c30905810b0e18482c288631254218437189320dc21bac49906e9157e24d855e9e930c447a44f2b861e)) (q (ReplayFast.packedGroup 6 0x408624d90209f2f19c47cb50ef8b32173a876c2b302253f7e0cf8fdea1d7158c11e50e988aa21f2873c56b0781427613285d091ff23fc4804b5ba13a2d6a1e4c0af079143960de82110d7539f60d58e7ca1c702c42b286a6a1c30f9477e50df871a2f9a80bc335202e016a85ec3e72179437600d8032a1b73bf41e28c02a1b3126c22e84691505435e15d8f0ca1ab126c24f8ee2a1a718642464e938ac23d7c74946ef81360e3a002c0050dde2e825eec49d093e42da33dc67b0dcd2bd657a8bdca1a30d8c19a50cf89620f025b3cb670dd5433674f8ef2a18b126c24f835d809e13f41ae40cd802202bc1e780cd0eb12bd624e849f0676007457a4fc784724312301cfc70c053b9624e849b1dc9432e1b48334a19303447afcf5f0b09431e073816ea183430425040cd9e060332862c6650a4206a4861cf7b0641430639885449ef73dec36d50bf9f8e181285ec49d093642f277ec56b1df942f605c83ba9dcb0cc477250bb8936127c85cc4f106a942de00e833a91ff241422a88fea16b17b409982d0a1670b7416d88589f93196c2eb8fc89fe3139c284c4bb0a1137466e88ff09f2f06dc15a832a9e5f009c7cb42eb85d63cba858c66f0ba1174e33585d2a15f02b42b180d11ddf3bbc11f5057898e0cf2803c6fb0d212f262788358977713f41ad405980760d9402c4ba5890e04a42484ba18076139c5d0434b89ce0d2a5d1ce9d027e1cec34b8e9297430d941a54b678d3203425afc5b720ad2d1e0f7812f05952c7e1b08b1e968b067c8034b3181364232591c0b10aca0e8a58bc36109ce1432001c003047d1d1636f874496071c7439146a7847e1b043534aff8cc20c8246ac8cf13fa0b5c4fa43a18e6a235209ecb0304b22d1459280cb0376095c1288b23027a2cbc5d28b0b173a0f8c2b080af03f63a745ab87350e7613a437d84a90dd20e8425f8e9707ee2e7c1b0833917460ddc5d0413d9646095c581825b04b22d14592813d15fe2cc40fd8b2721262ca209ec6410a0219243108b17027a02bc1f18015168e2c3209ec0cb061e07ec09e8b5916a617ec0ec831912b904f6057856107c600540658315061e2d7c5b781d904222d9c09e891c96cf0c4c18a891896bf02bc1f18015168f3a745a3873a962f2c5c5dd81fb16fe424c5af4b2384a2095c12d8b2317922ec40fd8b6921262e3a581cb03163e09445d78257178e07ec5b38b8d21270c6406581d9062a0c3c8494b0384122c0c1288b0a9607095c0fe8b0301960c541878b0d160a0764108831912392d1625e84bb04b62c8c1048c1a87930f245a250ad80160192284c3351d3e1422855c44d09193a761e885611d3942a61e68582a127084448e46858e4a1a1484e40cb81960c4c18a8f232125429e25881f6a127424c06546b584c60442275c4eb0d6a3c32849d09317b119e63618678a14b12ac28c50a389621462508c2931421428638e8582a13f10d41dc509d8072016284dc311062a415627e804f03ed2a065408a7d20aa21ca84cc239046226d284bc7d50f7208bc3f44a8187ee2a04206841510ed42562558358a1270c4c18a909189a6009c0eb508f89e23b42846c02f16a3001c0324b4f886a3b425a5c01d067d2d2601e84eb06992d1e34b8b45820203425a1c56b0b392c961888313160303042bb824e959f13c428c4ac98e3a23562dd85828d070e2c05440cb8c920c443208315061e032c0fd8209040a2d145a18b4f16961a0c5a4826504a22d443108b470bf60aec4a589b3044e28a2341c0cb040a2d2c0fd8b43168a082418886510c820c54187831911aa096c5a382bb135224fc114822b0f9e1a0c51248d596962d1418c8b4f0c9219443208315061e2d4431085fb13862574114822b0fc229ac341cacf0136156a065cb01211e2c940088b4511aa2d248488b4b05fe095c135820703f20bf45a38b51169e2d0c25c80cb07ba0c162b180ad027a08f435f80ab0d2e1cd406882a30b0504f614b82950d05032e25c80ad160200445648311060a0c4c18a830f019604e409e83dd1e0e24fc497891d12ba0afc1398275042a084c2fb8ef09e0f158c056908d047a1afc05586970e6a3c1c068508d85320a6c341c0d11ebe160a065c01106260c3c84688ab119a1a0c14c8695019542465a48b45164a2c040c98185031a0c4c18782d5027e0c640b688ab119a0a64089880c91ab2d148478b25160219241888185031a0c54187825f04ca09445a5816d16a22d1c09f90931156235445f82bb04562d0c47381fd1e8242445a7509396960c4418a909303fa2d0c15d88a9044e22f2849cb51169619243208315169e18842fd88cb044e22ea848c5fb11d5423e5a28269169609645a38263169209b41888641062619341878319211e42440fe8b43057627cc14d85cd144d42465a58b4916a2192432083130c9a0c3c5a786210bf6281c14d85cd14d9423e1348b4b04b22d1c1368b510c920c44320830f127e0aec5a181fd169e18842fd895ca11b0dac01c805aa117190432685d0a113131c19f50878aca02c41d050858c8219342e650838ac6160a79ec56b1e794206159907f81ca044a83ec313062a41ee00d81cea05b148c8164edb87163b6a184c3090bb21aa22bac665035208e47c445718aea15c2303c5d90c0d40760078f59203941e602b819d02950dce0398372a0ef18ec3258556a0eb) (ReplayFast.packedGroup 6 0x4734167521b94d608c44e152178cb20dd2815c9c9045a2922798c7c5045e200a4efc65720551fde2a491a28f7b277c3fb87bc94bb3cc490b49df93be08c41168a5c9e633cc411c921a93bf26e411c89dea42f485c3fe47f78fb208bc3fb521593d208b45324f3194c608b44f34e61a42a3984534822d13d939867308f30a42b4854400521b846226f290cc3c107e1485e3df822f0fb5485673087dea38f10a48e35213881e27828e0c4272381484617e80dd02d945e6322864b22f1483e1af836919f948361738241168d482e0f78050a413199418e51fd809647f28f7c66106390e0e19683829447239451182db14cd47b616c88d6a3cf02e407451d98b36188a13bc0eb04ed45568aa91d923de22628ecc427082a2aca8a9d1e722a647648f691ef881a223a8a9d1e723b6454c8f751e7a3ce47648f6840d10ca08bc41e51d9884e10548ec51e7a3b647bc20791e6a40b4814226453b8a0a3c7a1c1c32f0a7601ec1c1465f8cbe1984531520788ae2982902c44b075a1242901c077005107fe32281ff059e47f2900c3a907fd47fe2828a4a912306b40d081a71019220e44184130852107c54f4883910622242038890a3fb13dc0fb51fba1fa0e328fcd027111947de0d88063014147d62658338a26b060489a51f380ee03e401451efa3de227a8f8ca6b11ce0b6c5124913922623a28f7c86b045e210a8f6c89910ce08bc41f4ff79fee21da824d061111b412444651eb85fe16447a05061a32641828d9c181236547a6433819b11c947262b691c8a3cf27841178a5ea3cb108c20891d9a3b227728f1d1d323ca1dfa8e9c42323c547468e8841123a54796205877ca3c710443bd51e1841a0b3c0fb4913919208bc48951df88ee118c541453b895e14ea8e7c6510c8a193c31e91cea3bb13d41ac51db9586299411789e8a3b32acc1178a5a8083010401f8198a3af008419e51d588da257a4c2c9930816261289bd11f226d474e2038a56a3a3297c20e8a50a39f3cdc0eb4ab99ff2108c2058ab8a36f39cc8db800ea02305fc80851cd83120a2a8e5c42514c947268c783f0a38f109420f8aa8a38b002c07451b1830246c28e1ce6d0c0d470620a89dca37f14bc8a151bd8b2215e28ddc4270f1146e626184dca36f036408751878552461a767c47f1d9d459e2cd9166a017092480551b585160a2407c81d2a367064405451b18322029a8d7c3a707fd46b60708114a357165c2e6453b896614ea871c1bf21c546a612082cea34f095c31051a59fba0b6c08e901ea347130c26c51a18b32173287bc53521ed467e12482cea33b464c25b4cf399e638ba8cdc2650c4146660728114a32f0e9c8cac3ff07f603ec19e519386620cb41fd519181fa0a3c748918f866215dc25b518d85523ec28c5c2450515462615985cca30f09147d85185889e0fd28c1c3a71e2546062be8604a2ff3fe44a9517d83421e628bdc995084e266a7fbc42915113f5e0908ff71fad45e62268189080545de2138968a2eb109c4e55173884e27028b8c7e7084e1e2a8b7c0fd051d3fae1798feaa2db0abc77c516b8cbe265a8b4c40f130933b62128ceca2cf1214311427981d609e28b2c4271045458e21189569d87199c76186e09c232264211889e953b103c54e4ced88522b0a674ce1119da0d8467451618bfe17ec70e515f87b245761b08f0aa2b704cc09583bea2b303f414640899cf60222687ce4b06c6343a3a3c19f05ba1d1a352c38d014905de38186d6829f047c352902e829b05340bb814ea2af4524013853922094556561889f22a7103c55c515192b20a5c49c514f854a21a28a6c82f12b20a5449c488388221074441514b884e1ff28a4c02703a5451e213878ea28b109c3df5059884a41628a1c539071945066b68d70a27f0e44657513d8c7a192c2e8513b8b4203ac7785139803600641475137820e100289ac191014144ce0dc832aa26302ec1e0512f8c7a192c2e4512da1fa01e429d512b803a415a894c37d0719449e03c821ca24b1c4c396853e99df0d846774cf386c633ca727c17f03160282688ce4f06c63442891c1b102d944861bc8edca23f007419e511d8ac602b411f511b80263fc2883c1b10141436605690ea8247048c0614e9387a23a4a7f0c2311fc13e260d48f88849712d41254ba389722e8a7f8c3611fe13ebe0d48faea1a3130c8835039835640e2865c01321a1174e18885d2a0bf004c8654b1789762c5a7f6c45720bd3f5e0398fec9f830bb47eb412182423f027d9c1ab1f6541b623990d89fbb0b6c8364f3d833e3f7235dc1bd0d751b8633386e087d30fa479e4edb80f63b6a790c66d1e4144660bf818b014d079601c84e903c9445e21a835aa04f16dc81351158986131432942f783660bda886c481221909e62d08278a2270bb4888c1e921691bde021803f1cc50dd625086f706e944361d2910ca21f002c04e816500c944360948448a217192c3228579187d4426012833aa20f13b425b510589960cf2881c021033121fe20b842510fd0dc60378370a20343fc555841f113943fe20b8425111535b61ef83e31ad943f624f807b03311d6e3ad84b68f03067c0d481a50f0138ae1b383611c5543ee27e804f09060d6a87cc06f0dba1a3404750f78a6212da81cc23100da40e47ab4e718cce39c287ac63d0c8a187a879c6690b9143c60da885520de))) (q (q (ReplayFast.packedGroup 6 0x4b1e494822f12b53a7625c8e9c974700445d14fd984623f62925c1ef24954b160b49268a45b068c91651af8b5e46ba32fc65d0cbd462e2d8918a84f30a7413c500b8bda402a7dec5271f79461e2d89186a30716bc8c151598b6e45628a4c4d32291448627a91209d0f0cb474346a7837e1a9a7ffc02b1ffd4a1600682ff24b641143b092470c9600cc00e9048a4b7191431e84c32582496c3104a0b836a46c4053811301b241c24fed285141627f45254a0b85260a8450549fd853627f2896c651223244b40535157899a455a8a1c54b099a450c7ce52c386fa4412960c54923714afe14f82a111114af611a822f123d4aee6dc836b19ad4ae626584b6a4e34a4c546519ba4e24ae48cd8a4aa5730a84152886099d7385c1b58ceaa56f0cbc91e9054a5272a1c2138878a4bb16ec6f6519b853e21ea3b0c7612335476e04d8558a38f002401947618a2e1d848cd4d3787b20f6c69b51919df60ada8b3c1db0d561b62489c913115944a65248a2d05ae23da489c94105ae25323b0c00d23723bec17f92b70a7201ec48981b100c6459c085802b1e863c6c8948dcd0ec23ffa8b3c91322ce4a4a489c00d256e14e493785351df6192c8dc925d09da140428d9191020e4ae48948ff91b9a47948ed8913238e2ae40d0844f22494ae60da865121fa082488c5191856e464444652b7801a4ac48dc92b5871a38f2959c0bd0269490e9218cfea563007488252af820e0662949c64b252510564c98981082a20b2956c3d907b60f146b54a9d953a2a9a4e4c227139149be00d926ea5571c1c3724cf986be33e2954c46108da2a82953c04d088204d2951c9ad136e0b5c4614e579cae0f3c6b8524b825e489a3bcc227046a275a006c6450ef2492c294852f2546393c17f91eb234e00348f052a58a9a0292951c54b01494a8617f8f40a53f0a8444d529d852e24d294dc251051d49fe93f8a1985260a8450c529994b61044532529780f2028294ac2d714554a4e8dc925d20b14a4626681d0a51f07a49134a9d953a221c946c405111d2a7620d8a9c9403280414c88669eeb280c14c88688ed31da4113823513cd150e3318f750a85492e3bc8651251a46e492591b90ef21944325919b03fa029472791fb22520e340c1837900a24974824528d836a47ee0528e4f226a47ea925d2470ef2029489a912924951d8e3b18956a51720bc411822f103945a68b48831081a20aa8b4c42722d149ee93d9250a51310244c051258cc6449425047678ece2562943c825129a0a54498528592d2253414b8930a34f191431e825b234d466e322863d04be466a941d1351d614a0689a81109f1749ec7c5527f94ca0a6c500527d92ae24dc14b8992a4f71ccc927455f8abe2f2293ccce11bda34d46d4873f1bc949de0dc82f51e5549d67398f4aa4e724844a8822f12f549c6412896905462532358c71d0d6149be26681d2a4db15842b18c76987749b461d83cd188549b61f183cf196d486623f9218a4d30f9c8f352558ac216123bcc77924aa130c32282ff1e82496e2cb84dea4ab46e43bcc2090c8a18f43bc85290ab2025404e912105fe018c7a0862524da166c244859b0b2e416492a91e324d11de61048c6b24b6191431e8efb05fe18842cb859b0b22192c93785330a6e12dc8c992710ef2101c3be5271882210743ba526f8ec21dbc1c6426784ce044292dc6450c7a082417f86210b2e166c8d9826504da3d2c82c476f85fe496a3b5c22b106d1da6531822b13791d9e4a382d7116d1d8e4c8822f12491d863b087630ede08ac3b44763846a089c3b547618ece1d841178762a4db0cb4935c6450c7a1884934c591187d495e16b9256a2a345444cb526792ae22d416b8944a4cb198c8604985930a10442118980a4bf497c931c42324c31094418525f905a10a44c9525d8b2e43ca922c3c507b232da72cc3c507b2396290fc577243d47a692291e8a4b7191431e86210b2243da7bdc6651ef63e3292cc45714e5495e08e8b44a4ab194473f843922f147a644891e8a4a702ec1dd52498c96132c8ca91f49acf0f346b351c78c8a18f412f82650c4546f6322864b2379416682c91c7249149463328320a49f19942a151678602191431e9166a49b41647fb524b9f222232398c7310a814926924889aa397472c214842310cd051e0cd8146a493107444252478c7a192c2cb85ca814706040c880a2a48b22440d2819f1029236e92282d905ba236a922ca3d05ae2442921c2ff03d209247a452418bae047c2318430a47f02e42bc523d85fe191431e86210b2233fa366d0310d9a3f3a91dd035091948160969204a397472c43548dfa4760b6416e88dea477245c16b8a40a47312341fa52378756124276bc3031dad46768c1919ca46b11ac25052338f2e1f82915c18903220144739521b89ea0de41aa51fd8ca2193c27b81f723fa011c0cc4f79a45608e490d461f88fe187a724c1ab1ef11ef620687bc99f733ec1b48e489ef3015c2368f78a463039c0b94f9388ea3e4a3cbc7970f320b6c3e752158a0a181a8e1d1c31f9d1ffe90a87fea45f291c23b8a668f2f0b6416e8796a45b06940cd8798a457486c11689eea45313b428c522785ce0b42798cf310fc14896322863d0412081431052238e521802044c089094147ae32291eb187d48867398116a43f03041df521d8c8a192c17391cd8482) (ReplayFast.packedGroup 6 0x4d265298a5b0812219a95ec189059d2d1632d811f08c62d122bac06f0ae94a8e2298345086548562d88245051d10ce2509009086540f616b8f8d023a40f28c4c2f1064922261789189111219c48cfc2b1064946262dc9058a29f19cc19250d58bce467a866c2f926293bf60dc90669dcb195c90a4d758ce644ca398c7311ead0ee62cb85ce847b10dc1dc417185fa05c2058c0b1047934ae325926f05193366278835a8b07089c2c14c138c86100a4e4c9c9129a26d41158a4893934af44e48966981f0f141ec8d0898072e5c28c4bfd8542453a5f5c89f053e29a25e0ca71082229e25d4c2fd04192e5e25584d8970f409c8a4915896c716b41454b4d9ff605b259ccc3f0aad2c661bb912a95df0b6c50f4ac99d6a03fc01a478d834a06a43c646ef85523e7a340cf270c41193e2cb91888b070a4c0e18d74865713a428641979a56331c0a18cd881a323bc53d846f14e902be0578bfc807306f401c8676815f065c37780d117d6431486a8b63163200e485d8c0f06d612ec3ac84e9015e1b9459c872104da09a42868c130bf62f02068c6ef032e0cac58c803b06c602bc59c826d04c6304c5d484bd1dca432c56486e6815f1bbc057864f182612f47728e970dc61bac37380ab0d321c7406880d30b0604fc5e0825704be2e5c5d4829d21d5193e057826b178204fc06986930d02016a195c64f16720cac57783c3079e3bf46014aef832e2bbc24f809b04120e54607853d1fe10cae0cb82050655193e0cb826d04d20cae6098bc1097a0f641048c0f06c2139c8668334832f193c32381970c7e061c0c78013002a2bbc58c8b39013609b4134826304b22e1c19581fb261600d46098bc1059e2d8c7318b4d01ca03841ec82112545436e24e849f267d1bbe1e183d921b6304a1e8c49f0ddd02be05780ad07a13b962b1856107a32e5c7728c02874702bc1e8856107454d1e221843d07d94d168a4808526014d0e2d583fa8b17162c25b41718362018c0b85341987e157278dd2111e354cfe2638338a67b15ac789412d826204b299dc1af02214ce6337866b0b394cde0dc8322a66b015c5a2444b8bca12dc1a7844a856b04cc2f682ce836f0ad40db8326a667131c5a547458e8a16f2991c71f1d450cbe1979322a6630e941f7412d825a003a997c2b3022946263349188a65b0ec42d79194912b10a444a5005a00a0c72995c18b08993eee0998fba8bcb17942f484b6870f01ec1c35329809a0d6a993c4c50b5e12da992c04500c94c8e27884b6a6430074019531f801203a21a4c499092a0d2223cc495092611e21cec495092e15841ce531d808a003a37ec495092e0f342b086fd1e1511e62fc84788dfb1bf41ce531b807e011435e4347893212542738346869300ec1a4439f892a125c057839ea63302e400753178b563c4a11ec56504794c56336832483c30aec10881e0a62710e41df83bb0b5e3fe2988c02b1d610d36273834ca61f11bc16e8fb2a61b17ec25c850681ab01cc06a4ec3835a3b0a985c01b00614c2618985ad0ca54c1e28984b6a60b08cc33292da9777013c5dd5303871601e46a69301804e4c02732c4d7096d075e73281d6a603134c19e52ff8b66100297ec4ab09bd4bee83484dea5f302ec1f8501f823a407c7e7407d800e01f40ea8d4c8adf15cc2b78652a5ef16bc32985730805475e82b84c723ae009c6a652f589920752736c5d91f9e39b430245678ad2159c32952f381ba3d62978c66f1d514bbe2d485a7096d4bb633882b11e214bae2db8ff922920aa48ac4e8f85661382156c2ad1f3d2e8602c8e8f17414ba611c9250a5cf19c48994a2d928208d451652e58b2a43ca971c35107114b862c490f2a5bf16ac20052dd897a1c5c2b18f5ea5b7148c0368f34924f1e8449387af045a256296cc3d31bd14b5e2678652a5ab445426c47a1a5aa08e411787a0a5ab247411887a6a5a73cbc111853923e94b460078f590036088a967c95b0f6208e44cb52cd83523e2a873c3f521ce0fb2010c021067543e60d4831e86e706a433290f9063d086632e854481ab149c1b980d504314b2e325828ca59312b426c52b9895a475a95bc031002e00741c35285803a00c2908c1830316018c9089070a48f1214313523d8c8a18e42ab51e58c72190c2e451a78b2e0bfc3134fa98c8a18e42ad46b989ae3b7a06ac6f90d71033e3328fa90635000606a8001019d450e26384dca183198c0d090c0a25b229445b822f11553e0e16c88a8974b2e9489184909a5705040a28d2a9b033e0c6704a23865a4ae2505c29f0526214248ac8ab12ba0b6c49f48db85b224523b7c8db14451d8e331865914d51d8655e8ac508c62432175c7690ec50036006863d0c8a0bfc50586210b22166c3129285036a1d84106826d234e044c0c480ed01e6448c1758f29256e1134244438383b23602006c63d0c8a0bfc50586210b36189492d9285001a194404991db00c6017c04d84890ede0e0c55cce7321e11dbe3b08a0b250a0bfc92d92470ede192c7fc91e324791dbe505800d065a1dbc9584a0b85fe0034505928500564b0c28b876124b6491c93b864b071a450c29c8f9f157237349648d8383b2360a6c2c1b501c204940b64ab99ff236dc4c291e50ed2102c55c823514bd33560ec8cd506c63612505c5150a2e4a140da8761041246c489684af14154b268a887630846)) (q (ReplayFast.packedGroup 6 0x108c08d45d5831a2c6c5d5836906c6042c103826518122fb428b816d26fd046e33381ad0a02274428b89f108d61284387872902360c444d882d90c0d046e07981b51cfe43c4329811b13ca1754951407388822fc42ae838b0aae0d04211892912e6145c039846b1335335618b834105d63354211909da58e265a66ac235044e108c4f646178c7618f4320861700be3354049809b0d7a06d45ee832d26e62ae405d8ed109563c4c5a54cd5812606d45ee801d065a42dc84e8fb88c2f0c5c66a83410cea06d45ee801d2756025c1c683771392467419f9357095a190430b81991d3203b48f88cfb0c26486230bceaf0c2e184430a8ee68c2f33ec30b820ca33b4eac66a8341062e19d41c6833713920ddc31d8bdd003a0cb497c8515233a4d5e18b935705d54be632081b5012e39fc0798cfb21e23fec30986170912083402592f9001d4eae66a83410c7606d400e832d014e01ec03a90b7001e0c5c8d882eb07fe0ea49abc41726ad4e0e03d838b014d33565f88cd50cd6190431d81b517ba007419693830ab2025c1c590b7067a03cc73f84ad21e23fec757848d07fe02ec1df93ab02164e9c1fa53ab81e641fa9c1c1b506822fc466a8553014e01ec85b832d20e246c431d83ff07524d5c199841707614d5e9ab897d084625e29abc317044e4e0c900c42313a933568ed80930c8218ec0da8bdd003a0cb466a9369216e03cc020800f213b02ec7894cd58126190419680451572423a5f8c3411e990ec64e3822712c90d061a091430761248e1b5836317e10ec600e803305664274334801d00663e5c90083410762026c04b809f22922f74196892326ae42dc19f83770956272428c8cd519d14276900909d0b914ea623781a11e3d248e90083410762025c04f8bdd003a0cb47cb93571246102c1755357a62e03cc9ab8112a56310941755201899e16ac5a54d17886e17ba1a0c01d07620e2c895834126420acc8584bf99cfe194c0978f00889711ac232897e876720ec21289d487630ec477e83b287630074196866f088215742ad84c722562d2c03d83b0888314b495843b1a6d213c401981b5262e029c8478b4f0762110422543b3803a0ecc0da803287672f7400e83b3014e01ec8958341067a4414255819513924dd468385190cd243cc304865287672fe417589c900c6017c049801d00662f741968fb91ce6345c5a583b3240211943bc4d17803a00cc8a484c71a2e42043bc4bf997f20baa9d3c26b04192fe64e48bdd003a0cb401980990126017c0318fb91ce644b423683b30816248a1d9d31724020ecc05d848917f1467e178919e89db1eb4118892486eb13b4277865280e701cc2938374a74b2534116891ea74720741188782a6f34de419453a18a7a4dec11c87a8a7174e2c11b82350f114e7e4ad894905b2266a9cec803046629aa3ebc2350fad4e6e17e8172a67315ac99c538da71a20ba9ccc6390af14e5e12180c299e338c41b48cf0a72b182430683f4a3e3184430a83f491bb19a42e844f389da13cc7c348dba3e2236c46e82dd147d236e16b88daa723408c8ee93908fd308d411987e8a6f71f549bd894c83eb07d42998f86a727060c31e8e629c1f0d8470753918a1e087a9b9c01d065a003c98e9372a71f106c559538d8f1e08cc434538b8f06208c11c882ea71303dc9b352018b5648029c3c589096d4e1606c8112a59f4b3c9c28237046a1f7a9c2c801046629a29bbc183022545a67378222a0371fcc80d897a9aa30f6c1ec8d50a057408c287501b84662952729c2370472254270fc25f0419260e45a88b9084e2012491c983124608bc4a94415a2d210526fbc92904621ec26cdc9651b1745dc4124d87a23247826b8d02b0fd10d0626785ab0681345e1ec8d7107b6345a6b8c1d91a97361c1ec8d7104ca0f6c6a54d7187b635c26c3c26304da387a68bcd1704da362a0f0c1fd040e08240f04d05855e4dda0f0cd051b0e38cc6cd81d91c2a098c13282511ac6394c6fb813f03c2406c38b47798ef226dc1158a54a70727641138a56a7034e0411482270fad4e064db82330f754dfe248848d26fb10d41f85053a0a612429b0d205091926fe25893608f831d2c4df87c0a6f708dc52447b98466089c3dc53798306088a4dfc229044e1f723e0c7c1046626fa9bbc2f120e9451e0708ea085e70bcc78c47fda28e1ff29bac07b00ea0d629b9c03f0d79387e1ec8e1ea5f3037c97c53718ad60cba444c7a7052e1e8a431c88910c54dbe31d864b0ab9000e15d800303cd4db630c8518a6d701e4111536980f614b41c586bca6cf16ac1ff4431823e10c29b2c1a108ae128238dc5a10e354d8e078850aa2df16dc8b742d383e217ac169536183da34329afc26504b61d0a9aec4f908760d6a9adc37726010d5e5dd8f6d06ad0126024837b06ad4d660ea8f23003e398a156c5ad05594d5e2e885cf0c820fa409681988cf3090479c427981d619e413c535585ae3e329a9c295045e49ea356c50d0d5a3c32804c11d05b6052a0a7c463029d06de33881b68863068422b8ef7201210c2875d0eb0f6608e44ae50eb846a08dc3f0505f8422079233bc5510a3107161ef905e837702ac0dd8563015a12a433b81c521d53fbe24e8feea6a312b426f534f8716143a9a6c571049d4d2e1fa911707e105e66c68d9f057636ba048c2e72221022e04581790121) (ReplayFast.packedGroup 6 0x361293ac32d24e949ae196926aa4570cb491551eb865a47aa8dbc32d236d43de19690f6a1e30cb4878510b865a442a868c32d21a141be196906e824b0cb4092501d865a4072838c32d20e1418e19690629f8b0cb47e240db865a036a67fc32d19fd41061969040a0270cb48094fb9865a3ee27ffc32d1ffd3d761968f5c987f0cb461f4d0d865a3432793c32d1e4d0576196815c9ddb0cb47764119865a046276fc32d1dbd39d61968e749ce70cb47394e77865a39da007c32d001d12de19684b6a75f15cc21b83c0a6f717e4251532d8b5642c2988c6450ab93c360c68f0c86e708e41b953058cb64dea3afc45f0ebd1dfe291877e9e3b0bbc78e4b4585ba2d12974c4ad2659187e2f0861e8f4306a4982474b8e961e820ffc04303fd1d562d387549f7b0aac7de423d8ae608f20e2c4bd03894b8607793108f1b06b43c652a983524ba28e4c5a725c11d8e33387629eb30cb47ac513b861644ea8cbc4ad23913e4e0cd8f928eab12b48cb44eb837a13aa125c5b104951ade23992a88d1301ec35e462b83521a2473c86b70db61d54315822d06413f863318fe0a75b03cc96f53ab86023f2a9d2c46f1efd4e360d68542a7170a84861537b85b243e2927c521249d4c662f08622a4db11b47bf52438346040a194c2cb02fe0ca41664d47878a0f6c6a3500d865a06d47b2802b20de3ee48064f65865a02947b280771f7130f61818c3ca34b066c23781012349488e1969242a05740ac8934f1b865a3c6a8f1c53923b9474e00a84bd1e0d1a0e03d8682a31305a499250bf8a96154c2b341e19e5e07847cf4f558b52135218dc65b217e0c6a65bc32d0bce17ac7324565a4da31fc2b28cb688bb117423a84691581065e0cb8f54a03706840cf819d0fb502260d0846d00ae0222493c7c1124d394e22684470bc2124266dc32d032201fc04193190225274666d836b1ba51f5e80d8e530fae1eaa3f4d37b0fd22742861c665218542769c5938c9fc306ac7f04f4f8cde3d9a71bd21d1f5919c633891889c5f19143114e2b8b5a0a3270cc5e305de3d026b2cf19266e0192688c00d0ab534066808d108efb38ac717835f1c6d1dee032820c8eef0f346b2475d801a4daa3adc00d0aad12d60d88063252d12ce16d8f4e895f488c3874331846a39c2196c32d0662102c257832d0eba0cc2257c32d0662102c19691e3213a1dda198c4b3095e12d4198875b084a1dea3bac3d9078a3862198d1d30efa0cc43ba53a1835e05b48b6c189022542a628b90a88eef0cc43bb477f8cca08bc2a2432da2da0cb421284290efd0cc61988599274142a626e85ce8eeb42743ba475d88261d72764c05720711d7e1a28ec8865b0cb48b6875f08461d727d2cfa51fb93c360c786528e7b12f42b180b10d821cf485446af8b5a0a2211fc2bb047e1abc78653a181ca0fc29b9c12705954c8e7409322a6af19c477a52f9801a3e1a963c67106494af61208289050e190c95e52a38c8618e42e651ab8cd246aa91dc2f1229d3f5e32186209e6b114c7eb4f2b8b36189a73dc23700de148479a42fb9cf63d5a0d9c1b305f63caa90cce5106c238fa8cfc671233d482e2cc83ea865318e41944f739ee615028e1c0572011181e16d8606a33b015c73e5193831206040b7516d8b56464a196c32d0662441607983fca13b0cc420b841f083a101c3ae877f262e1dea314c0850c513f2e0d780e102dd3ef61208b62967312b426b8b389ec314142a14f4d9cde408a75dc4230f593ab63f38233148d335623a88f49813245c152881a97f32fc44c9841d12f12fc6211841712f92f76212886c93cb20bc21289908e37109440240738e3601ca4f1c0f321d927469d089668e372f7400e832d250a00cc03c92d301e6274438d930093a3408c88282228e373db429c8e6f0e3607841ff443f8ca610fc30749cf8c2a183432947b9a476124239cc2db23851c6e18a81b5033202ec02592d08e071ee44da82290fa901ce00e807300611bd6339916c8c1f15bc1df4527a74a1ea2276cf4d0ab91106492822d12ad0ec6276899080e70074039803286830e2c2ac41e1899e16dc5a5407380e60ec40f08d050a4d01ce1a0807303c20ec468284408bab04bc90543b19a0a07841a083b08a4f108c3b4444194d208ac4e043b1a13a108c17541e180e62fc41a08bdd003a0cb422081e1012e0e2c85b833d099e149c2ea83b08a4f12b418786731ec2194c293860f1671175600e81e107160cf426784ab216e03cc04d8097088201cc0da8bf106822f7419685d50aae19043358e7f21e23fec1aa848d19f6185e52384231495175604d80970aa606d40fe85170a4e032c0ec85d516ca08444da452781e606d43298e7f21e23c045fc8eac83c311045f88fcb00e60d048a483b103c215621d8c9570846256a08dcc1506d62c6a039c07306820ec408d82270846272a08dc42312d101ce30b8307036a2fc41a08bdd003a0cb466a84410aba155c04b809b071642dc19e80f30956133c039811b124a264c4b785170cc212647de8527132a1bd437c87030e72262475d90f1128a0c4c2ec871b126d1ce61a2845f0bae048439c8945208622d208dc0f3036a089c4f489cf0a2e0a842ea8e7f21e23fec1aa89e3091a23141a284611c8d01ce00e8cd50882185c5f8855d07160cf426790b70aae025c1a08bdd065a06b43338073044e)))) (q (q (q (ReplayFast.packedGroup 6 0xfca087c1830322431408754179dbe500aa0ad01304dd02a60c281950151504e75781989c7337fc2dd8e38a82306bc0b6540f8c8219442ab4f5f9ebe034aa06d2ef0b95502e7279122a813500c32188dca5e7062c0c192f302d9501e335926b0aad50160808c38850b07040658571050a0dd425b54038b2e50063348620a7ff07547fd8e7503314ff600492d0a7f7062c0b7c18302dd4fe632186390b9538c60b28159033138a60d78e7e86bf38c41af8e28a7ef4bbc5f053798cda4de29fac6110acd4fce90a82b6a7e304340838040a7df06e405353ed836a029a820d04105a14fae337913d0ab94fa697790b0a7cf102c4a94ea19ce63a829f2c185032a029a9dbd2e71aea13829d5c63b0c96156a75ac1011d694d363df82270fb54cae11a822b13852ade55b84130816205444e82dd10cd2ade995934d05ba224c2128ab6a69b21942128a5aa657204c2128906a61313847cb8926a5ef131426f52d5884a102c4058892a533002400384d7276d4a262098ab68887110c7865259855a137c26286ee8d5b13a43565253a2ce0c828f0c319140d3ad61388eb4a3b308a411989b8a303137c97e8eed062207da65bc311196e194a898c86710a220b42c1883e9427104c21289dd142626042c18a5aa22b43c457250f5814e44640619070a1d3286494c50e184a2097c8f050df8256003a6b5c105021201046b5806502a23a5286dc38b1d15431e07a80c28c570a4c0e1862aa18b03647ac50bf836a01e40cc50bd870e4ada85dd32720c117a61a785e926560e226b5c0411f8a0192133c267022d2d0623a8b409acf008c00f81988d131a241e583df1ad51a266b38d6e815f1a2419e4025815e00922e1c0af0b852ae60578ab8805b02bc0165051815e43d2821c0af217d0dd60578374887f02bc21f460f815e183a4e7c0af139d404e057934ca00b02bc9294ff1815e4bda7bbc0af25a9010605780408adf02bc2b74567815e159a0ebc0af03ad3cde0578f769e0b02bc9844e99815e3a62776c0af2229174e05785d28ae302bc2b84e87815e3a1a775c0af208502ee05780ba9d7f02bc8094e95815e3c123abc0af0ead3a360578f3682bb02bc0ae4bf5815e3baa5f0c0af1dd92f4e0578e8c979b02bc74a4b5b815e3afa059c0af0165194e0578652833302bc0cc4b418caa4602588c19f05ae40147a84af5844e08a43ec4ae5815e15bc8984a1190ce1014432497594222b944bc840f12e92b9620d9288942320a4415840510591bae97785cc893f02bc012833c87a341445fa41878a2e155a057caf51422127c8958bd3015e127c508912b030e2c44009838f071a021c29e855117c20dac3ac8ff10dd62f3434390c516b5061e1e88a10815f061c0578ae5078a2d02850c01b1f3541b60e180d4980f0a8452d4bd585ba3b0a5b3c4ad09b92a7e2058a9e968343845ea4ae5830e02bc1ed83d916820f1485e8c06819b04fc0664a1195ea436c57246479d2e1b8c05580ad0ac6436425e8e9709361b9c14e90a08c7f12ac7ce445588aa22ca24ec10b0069126e74b801516cd11661508a10831f104454d4187830e0bfc17e906c830f11642278187031e126c863906c8937191c31f91d888b3113c0c7845909364eac24e4b2192d611544b14a85800e00c224dcb21093629cc5418a8b08b629d224ecb21089e191c31f849d0602188c2cb8a8094e729cc2338451150929ce53d845514e521d68748874a0db2c8424d8bf515162a0c23188f497eb2f9c47d845511e52f9e22b846f15091166590849b08b22f9c234925897cf23cc22888ee96432c841af8be6964342ec5904be797ce127c86f4be795ea0d7c24f849b20da0d541b38bf50aa22f9a836d06d095612c4983506d96420d9c1af8bf49643126c24f8ee306ce0da45904459893641b448088f508b22422836c49b20da1adc53a53e388d639c2807c66b201d4f86325863d0a6a14c4859d3db0b99202e859880b05b220329efccff20494abe20b841f10ed00b6003804b005a0434957532f81ca4cba9eec46b1d854f6e2c684b6a7b319ac28b91eb0ab54f5e20d8830a7ab0a446ba874ca7a708b41198924a7a3452481353cf8ac612e42fd84e90b0a1cd474080ab000519ee25e83df06ce17e433d8f0aa79b1c741ec85848a8b1b6c39686570a4615129e5c46b1efd40b632b850520594f262d585cca78f06ac046527b8a0a49ea8e1c19d08ee470a764c46d1d914f161d283fc8de32d2474186f0a787148c86151039ce60442012c02522053e3e3318f8ea35304cc2f682e723514f062358ef685eb19b42cd82f50c45423e847835b09f21892502c1af140a05b29dfc5ad23554ef6041800e9efb0aa47be53bb85fe3caa87ad07325ca165477590d121e94ee68a48385260110ce08f81a108651a2e0d5868aa76f32dc2f28134a76b1784310502f8cae141481753b38c9618f42e54f6188d63d829d8c30302e5170e26485c31d1a159c27d84b6a5af132426e4ab989964b5a196c32d15714e1e196938696730cb459c5025865a40924dfc32d137d162e196858aa63b0cb498e4681865a1a022f2c32d0bc94c9e1969326825b0cb40964b4d865a2d329a0c32d26814b4619692d09ff70cb47fd5211865a484235cc32d0d714bbe19692eea5e70cb49794fbf865a3efa732c32d1cc94c1e1969306a4430cb49104d85865a) (ReplayFast.packedGroup 6 0x8345fa850f09f61794732848d0ade33ec8ca9368a42302ec30751b3a32a4ab4a13500b8cde1d526cccd9901a1375e16b881a8427144c97780a90aa219bc1094d9988ce11a447d48eb88d611b447549bba42247da341c0a9071619bc148809b208a1a0c26b85c10a9a15448958f6b28563d4c448825f1ffa418496a921891230bf4106826303ee448c27d8f0c90ff102c44946838cde1a0c3aad4450aad1a0e3378513095f4bbc109c2650b9107fe32c84af094102a68328683014602a48058f1b298a0294448805f23ba30fc29786450a36170480891b325d21d541ff87b91f6e43fc2bb887f07a2485c0ff89bb1b32084c6eb52e9a67e3282054c66f2016028c34194c50b82135c05280a90ab62fd410593070ae63ff48ca92188d07411434180a32256530429490bb20164ba2a60c683014644ac822900b0cde156c28990bb25d3419490cc4252975410620d8a42a017486405280a92022028c1489041288a029402f852f0a5614a4322864b00c6404418b8e65201646543aa92e90aee43fc1e881ff244e10944058ec2a083018c051866f052215742ad84d70b82080c105904125aa4c1c2b79194a433028c14890451e361a0c89594c10a5230fc85d900b8a92477496a936905ce402c98d848d243153062e084d7014619bc148855b196e4c1c96a919525be064c2b753698816109443952d5862e4c6c96a8ec2a637109482746838cde5302051c66f26d23b6c29690db298613c42ae818509ae17045e680a3208a17941ad432d8ab206d403d93690a5a1a0c9c184f10aba4c6c76886410659536611d8fdca9af179461f8652a917522c8ac54d5809a33eaa69c245187d534604f80970331533e7f78652a99b1ae45fa53638cde2ce20e9d363036a359c85f81d2a503098c94054cb8a5e4a42a64c6431fdd43ce97790f2a8ab4bbc70886090ca53e6603d93691db60e2c9c193331f3218ec3209454a98f17ec65954c58ab20824052437582520dd2981c54d26060a0420054c39db64c8434154c1a88a15721bac18d1e1a049c1ba46038c060c7a342c6851d4552fe06c800ea97b02ec1df40a38bca13e425b835b1da215cc00380a326ce0cfaa22c5290a565112a58c56d187d1b06360872681d3471c07453d183820744746c0cb1d1945be9e8916e9167114c23688b2877b11aca584131877a4ab2097c131025e17ba994c12d2651281e4ae8299140d52ee4f88866a97320b44ab8295126d24d64a882951269056e1fa83f102b610e424654b7848246328ead1d5115a119445751d588d24752a5ac98908c222d2a59c5670b3952c623b88b4a1d343a4211840b142a0a4c52f54af9fe24bfc25b54ad8b661352937c52f24dd52ae66e8ddd1a62369439f8dd6921722e4453829711551146228890aa5374a6c14654a9816602ec1f854a79cea39cc15b54a5a08a4122a51c4ff25dd5286152829f11d1527e9778e650ace1732a4ece73001e02cc089549b911a516426f549986b2341a94fd29f10cd525e9f69044a91f0aaca3c506d9e46523a1a2c34520d933be1b58ceea91f523c6d8549593aa294c2c18a0ca927102c7bf8a50a92325942058960a91f284c898840b13e220ac149884e81fb16dc07e828d04a245baa46c3f1086a3b9a06ac34501a9522e9809026a91322348fc930122dd521e49e895d052e266aa42d30123f1520e12b825f05154ebe9d783f0a90306d48db547fa0de412240dc80b103551f63358620a8f7435479f5479a0ee42c2a3bd387225d34463358d10a8eb039c82c522fa45e239253cca79084629d2a39c2a5053a1e8aa38d41f05154dde0c893769a9315c46a4428183220a04111546f80e6409c7b5546d905a102c415546b872e40faa34d41f051d126e1f1849aa8cf13fc25b5465a366044291bd23709193b667768ed8a8c720fc8e089e8a8c33d148345047928a17644ca44038806220a4ddc9bb208e26d28fdc1b9061e47ea6b7c3db1add517e0228388a8bb159c2b783f0a8b7192c31e85cca8b3131c97f542b8622194c5ad942aa8af19340c98400a47348e482c541d81260264092805d2839384697785c893e3102c43249b188262aca464c9e9119227c436689b099db33b47085455808a4c7473b80bb07fd514e8ac888c86eb0dd42f754518cd6155aa27c56f1e511d6e335875a814306140ca80a0a62318e4988476187a21d82012c025067d075e74681d6a89b027404a8198a8630c5410f8e63003e50c2a25c01f03a94ff600393fca893036c0885447804a0ceaa22d3db225d510e2d682ab11b951063348f04a87f0c543298223283e13440ea5439a8721e0aa1ec52f062a19bc9778652a87722b43668940a8730a543d1543788262602a1ac833084a2652a19c295127945ee8bd8832a8633a340ea542f834206743d6468987c21a2249dc68907c624eaa16cfc5022150ae2f384b69fdf3fbc2d984b6811305ec04454299422509e4318a51081e294a508ca110836102452d51bb8fb646ec3ef5425834e1e22899c3f507e212341d2888c9a133e1c31e9132879f0f3c1f18d08a84702ec794542199a60f346664d5b86c6356a668ccd106c2332a70ed0ef092135262b780c29a87350c1f083e31c39350e6a183df1a910cf655c833ca83f16d42d884b6a83b39cc0cc458b8a6e14cc2c5912ea83713e43295419910e109c55343f38176)) (q (ReplayFast.packedGroup 6 0x22d447e88c504ce0d1448448c984920b323aac227032d099e4628227116902a65558a3305b2294a051c0a30cd6145c3aa88c9036a3444054806300be026c8818e7304ce039450ac627276a1222054c0a30a2e02a43aa93af1a2223240da9065041a3dac0158107012e09947a984df25423abc32481988eab0bfc05140a99fde028e05181b501521a0e89b9064825b036480640a9825a028c0da80a91ed600ac0858f5304be3ff43aa868300c6017c04d8fb91f5207ec1328251059a0acc3b792fd1f3235441ac93611dce47f2341cffd0216041c01581b527060834341912b04ca0acc97e935109be30fc7578af70aaa025c50a83110ede2eca57bcfa9201a002c87047558412028c0968551201a153c2a4825f1ffa042c08381b501521a0c9f2911918224c1c77681fd04ca094416590f50ede3c048298d5119e20eb453a435f92f2089c4ea412d814606d4096805f06be476c88a435f841204b212ac41d151104b605181b501524e0c12f868304aa1564a07820d0a1e4a040da802b020e042c04b8265033243c4025848d20de04b41af4255814606d494080a30152097c341810b0eaa152c05180a904be1a0c083825502161d5404b85530a260acc1328a15a1e2123477391b3255a28540c7c18f15511d5628993ed262240349ba93611c7a01cc0cb8dd111e91a0e0da8af71ffe042c7a1435f99f602eca3342559712084e0398bd8814702a4341866f0146018c02f82550b8217143aa90db1b0e3ff40fd826304a2084c322854d23ba30fc88582cd246e1dbc1fa835f1aa229d2109c4d70cde32dc3b78d512202084c5da51fd8efa29d2109c491091a0fc4109923709fe3992880cd510e5e4dfc32983f5177a2aac480847714e93bae94c944c9b0f08140514b3990ce104c52d4891902a104c48347558412028a257c41314f90956341866f0eaa028c03186830cde02a4289820b04063ff4708944504aa16342cc855d0136326c3b782cb22b606249b3910128920b749a440a38d0619bc05480a321b62ce425785c10b8a097c7fe820d04c6224405089bb254a143c5fa8cb70bca1dbc2468d51176b1df41fa8a749123028c12f8ffd04a212bc131820d0d0617142e0866f01523dac8e3904500663d4c83880191122361c65b90551769361e32285290a9a361a5dac66f0a7a32dc3b781f71aa213ec3298b0d178e446c5da48918d06170433781b11dd647f44485467a55a29d2257c6832016028e341866f0152144c25784d70b8217142a88549014a4f948d880a32256194ca578e651e3617942b7848d07d603a4956888508262a6a257c5130d0619bc2575449902a107c480443d887a1232a16d47b20a9465673b83fe942b532478943f3884a108c50a886a825b04b4007848d07e51ad602f8e77289a480c1fe80bf1f71177e61f9466834f069c43040a98152177c8ca805f119239cc35a54139e8a3d4a9d7c6b90b8a3d028cac5df015241944644fef8a2e1d6a2efc0a90a2e177c04d8d108bbf02a428b88c9036a00ac0838fef041a0994a3e8649247a3ea42ee85df1ed6025c25b8f5328253fbe17f80a89193145c77d82b7065b0bfc2cb875b0d7251f2054c8c90152017c739832d0d6b06d435a4a1591be3b0a464cfef065b465419692fd015206d40158f992256232404d806300be3b747dc8265041242ec7d49361275d23261968f6b1ea602a4083802b232a097c0da8d85285a154404b820d03be137ca2c8eaf03320c440658985084623240e1840b142950b619691950152097c6c281b500563e64895810b020e4bf4806800b04ca094485d90f520a64ebe7738a9ea6734ce4613836118614ce61b5836319514c0e02581f6a42f0b6c4d4504b836a3ed489a807500ee51226ccd04b1b3140d605d8fb8865b02a419681b5206a44de02f911584c6440a81ac32d1fdf4194054432d865a025c1c580a90216041c8ca81b51fde41dca0790f1033204942469217020e2a7c1ff9137017612b41df4fef865a025c04d838b0152041c28985530a963fbc88a9183260e16cc81a83ff06aa0ea483785d51e023c340fe8050a22b042c08390b726064454326907d09aa164c9835115836a43c40cc9115024a12341f653038216041c0da83f507e24454326907d09aa4c1c91b92e985fa36127f7c32d0152152c2a98097020e46547f78a9f1ff20ffc0399205971246ce0da90f124212a7e20b8a9e9fdf0cb4054854b0aa6144c04b810b020e46540da86430c9a3fbca599115255a2a7e2118a9e865b156410485590a2602a4806800b065a0d64988810b020e00ac9f291b31e364d84902921784ca0fd2902d311240a4dbc90b8ff907fe01cc90f933926c252aa90bd0b71c7946ce988833d1c79465615980a8a1ff4ebc1fa5065836a4a026a4c40b082e2942608d3e52232352257bc1b500c647dc89a807500ee50b2054c0a90d07419415b4213892210dc1f840a9a0ca084c34189bb201602a498d8af6815302a42a685c10cde084c59c868313760e2c18a8f811ea64c0c1408bf50a1e4bd49b485e525321234a268cfa95ef02a4109900b0a9a19bc2e08b392856171434189bb07160a44791826304be485c04e809515ee19242f2848d07ea48448ca92d523652bde2e085c517ea064c57b8c110f724dfc9b0933f00523ee2608c3f5177a30442fd90fea42f17043378b390142) (ReplayFast.packedGroup 6 0x21321d6c1f91e4609ac13485cd254616ac27f937f07ea284c1d6841722610fce05180d5025a029495285550142527c1f9887383da3e021f9c0a301aa04b40528551254a1554050949f250635d47918873041a13ec1f986530b562a62439c0d5025a02942a889bb01464a942aa80a1293e4a0c6ba81f905ce0b54791826b04d2173495185ab09fe4dfc1fa8d431a92284c7a5412d90e603540518d75025a1d340da938309be44ac2628a519ff20d4e8748984825b035443980a3025a15546c3412d814603547b58f53025a0d4c106887309be131c76d850f26a230fc29e855b013e025c528802b1d5e2ed400585d5049e2e7c74c826f29660f0c6738e0d223638125dad1810c923042528c4df098a232a49ac935105121ce06a812d06a608340518f6b1ea6135c528809f176a19bc86d912b1aea04bc0f98e09109a3acc6bf803310e6006496f4e09825a0d4c10680a301aa04bc27d81f31ed63d4c33790db0a1e44ac6ba8cfb1c1200cc00c92df0b07284c89894bb081620f44158583109d382683792e926c1016602c8ff31d492ed605183f30cde436c8958f6b1ea635d409781f3176a35fe8378e7327092ed6019801925be2a665098872825f135c337812e94a319bc9d5855b0a5242ca48acd7f03b237021a9c0d50aa24f942a785490a26028ca4f8d8682b72ed4683412d81aa028c6ba815b06a61d340da938322560bf4173812d0aaa153454c92fd0e9a0cf4874484b90c20a4c425484d92622534a48829512290d4e0518d7501aa3dac7a9884d040e19bc0ad82d505fa07e413582690b9a4a8c842864b0b56169c97793ab292213fc04f80971d664dfc1fa8dd70056044ca4e80ed06a63ca49568a509baf4abc4384d859d6621ce898840b10e525b65c6836b1609213606a826904d60b9c0fc82fd040e19bc86d815b05aa3dac7a980a31aea173495190850c9616ac2d392ef275613fc04f809726fe0fd44268c1100160d4c79492ad14a2250c4bb896d12423cd44bc4a51a92a102c1e8949313a6089c528484d87ea471c79492ad07590d6614f8358875b509c4ba8a1306b30a4c426415b81aa081c16a80a305fa07e413582691b0a0e2c04b912b1bae4bf426f84c51c1209a413582d506b2056c1fa8d4314f1056e248848d02b60fc402883ad28fd0d661ac937f208a0fd46a18ff917813826674835906aa4114674937f291a3fe454f8d43031d375e06a8d85071644ac2a68555040e09a413581f905fa0b540518dd70b9a4a8c97784ff26fe0fd46a180d11c11375e10380a301aa33a46c28097013e1554134826b05ce0bf416a8f6b1ea635d42e6937f210a16ac97783f51a86284c6a48f4b18220d4c7898dd712f13d2e96a91309a9335245294f139bae28342c189d49baf0f447614d87a362361a6c2cd8501aa46c40518d87825a526a6c2c20701464eac1358ceb8cde17325dad375292e0d6248ad3ad10490fce675934f19d10b462008a8083df135c2a78513025f4bbc85940d5814635d40978f7103de018c02f83f3176a24541688341247a07ec85a82cd01aa1d3412c927495ef0f4464442d1841207be05182d1176a07bc727923d025e0b3ca3c913504b23d2c9ea8c8a85a307bc89a8e4f025e028c10381fd216a0b4416589bb04b609649fc8f4b247103562468dff19120f4406a922e83df04bc18880a315ee156483b8bb5041a07bca3c8097013e30444654af78622028c289820703fa42d46c2838b013e025c2a58553217217541af8c1115ed36169889119244d3046015949c976b0b9c097435f8a264fa2097cbb5025e017c48a80a31aea30442ac809d06be48843a64d5191d20a6c466435f976a0d7a678d22120913046104812e976b04bc1f9c20923b504be48a80a31aea04bc1f98bb3a5061d32588c36b19190fce097835f8146322a097c12f0ab2025c04f80a31aea24541af874d281e00aca4e92e913fa41dc1f990e915310fce0798e7f0f7253521afc915025e0fcc1a080a306be08342878ce9122a028c6ba8dff0ede23462118f2c86bf0d7c83d81f91f010d7e16a8915025e0fcc2ac809f20ee028c6ba8f5304d607e413488cb022603cc915937f07ea350c54f91d106be36da1f9d07705fa3614465412f840e04bc89a89bb122a028c6ba8eb127aa37fc3b7931b07e50e0e1c18dc4825b06d48d8812c825f028c6ba8915025e1d340da9383040e2c442898bb31532152c2a9809721d203cc19e811300e6447c07285b3240a3c4a097c20703fa24547c08b110a26028c6ba8bb30716152c2a9809f012e04bc54c925e825f37fc3b78bb525c204bc19e8dcd0816108c45e8a5e867b03cc4688ff8825f01cc19d911f16da39fc256833d025e52725dac033111a41641f9801d00324f141e84bb3a6de46c446581b5025b04b408948cb80660074a5248bd919622f2588c5131e3636142a58553208a2bde019801d0032223482488d18c9a52ba462c8d111890a5e49f892d052e252254cc98501e6044c06280e517e226544a2896512ae22d493e865b077a2c4248ac0a3122a51e2503ca0710d9286e14f8dd710bd252ea198832922b144c05193e89197089c16e82d7136522f611388bd05b2232a468c91505ba0b5c4a548c591763e0c455434588e611dc5554267848e0b2a06ac26705ba286c4ca8a9913d62a2c56081c3044e0352133c8f511a2))) (q (q (ReplayFast.packedGroup 6 0x42fa5d9c1c11d1909e61858278973f148c9a946a581261a92581c52127192bde11c92cc95cb02fc9894a99846e4b6a4e2c2db203d220e0498034868b36641a289008e07373c1b18cdc8a4f1c0c2934873854a1f7a42ac7430392463a426ce0f1c2d1cbe1e9872e909706bc7a18ea088b311644ff829b14ad1d567508064808f19cc77c402d808e00b2397c3d91add15a68629376875f4e041d744ed87e20fd424083c0875f25443d5822d12410eb6542806481ab2a644b240bd9d66212a049c093075a03e407a8fb901260eb406a80f9017a3ce40199134875b035404980bd024b0aac5b140d5824a024c18980d501e2271404980d5017a0ebc28983ac875f035404980bd2756463206ac093017a03548b7888c81ab0354092438b949a11bc47043419cea0a2a0e9c7550e5d049605e8093068244d40e981250a260aa4a384125824a074e0e9834186820e2c2898093017a0eb6a0f918c87170d04092c093024a02f483b918c8683049405e8093208a00cc86e8e75227241a483b85b1260d0a3e71f83631a05049605e8093024a44d4a3084de83a702941c58093017a5222092c093024a504c8509258824b0494049838b1099049605e8093062644648d88125005642fc7cd92fa824b074c0928513236202f40498fa3051d074e0928513236202f404981d3051f4284a3441d3824a153c2a484ed0a26145c8d88093062640dc7a98079039250fc25b85690ae617947f8848d07d6220a092d1b1223202f404983131f524eac1479139051613240e9926f1f3a21cc13284b7203a15e41da83af110502f61a08855075a049404983130b5a018c04a805f1cea02740cc80bd1f72523c337854d2532194a42ac093024a0eb4a478341012604942d6866f075a0c4c2a686530ae2399427d850784ae08321a0c1250cde0eb404994d30ab509fe5818506824b0eb4049827f0682215483b8241036a049404d82591d0904960da81251f6a01dc03a8251236d04960788313024a520c10649c5a89a026c1548f0890ab09fc0498f4524b1049604b94d121e2012c09292b28683024c13f8243201909fe42a8edb01260eb41a0838b275609fc4e291491eda07ac013906294a333741b58dda938b131c146915901f20cfa13fc27d04fe4a6a43fc2a311552156049948501260944a29484da25647e23bec97d12a20a8c41443ad8412024c1d681b501e2144ca0f85170626461c154824304824c1c61f8f9f201a07342a986530bde21548379480875b024c28983ad109a4fa43be484d8a26507c18985490a9e15442b891b1260e1324146477d875a024c289941f048a4c1c3be9135051a134c8fc477d8126437475c475b85420a7c4214755a53e0a7c1528a648e5f255c4c982a310590eb6049827d04fe144ca0f929a865b385c1b38e12829b15bc1ff412d868a2444238890081470a5450640938126145c0518d75029a0cb4688874d036a0eb402f812c875b024c28b80a31aea0534196875b0cd6436c5d9912b25ee0eb235ac97d253a25421d6ca510e990cb6049851706590d5617f9402829b0d5402f80a30d6a05340da9220829b05341d6835500be137c26384c520911ad61aa809b0d690eb6049851706aa053426b8205282d0d560a68355176a0d540a692a50142024c35c8bd325410d560a68f6b1ea6024c28b866b21b644ac05183ad26a24bf435a854d013e025c97b85d3173e194c2f0835519d2232c7fc8c1115ca5244005824f0a2e35d417f92e9041a012c74c826f1a8e166c3058a43138a1d5447746b58126145c68843ad829a024c28b866b21b644ac05184d70d720eb42a686b5173e194a35ac093029a1ae42df92a0875b145c335900f275614a49c385cc829b3fbc04940d583f63e02049c09301aa14ac0a684de825b026c910409381aa0534096805f0146024c04e809b09be131c2628cf081270eb42ad8641025a017c05186b5036a4b847398eb10126527235ac0d5025a0eb49d5814d00be137c2639048893f4ca40cc43ad841204b20a6c12d00c6035433784d7029a0c547c0852f1ea621cc101855b25ea142c775943c829b1ad40968ce7013a03542a68d4310fe19bc1d690db09ae017c03180a31aea4884a5c8af7029a1cbc2df942b118a2b7c24f8bd3109a1794246877c8e5f07ec6bf414da3d2135c029850f1dc61cbc85a88c5286a053456f8bd2829b196433785cd210a16ac24f9491077a1284712870f26fe1a7c062814d081622c26bfc66f0b9a4a8ca514a1b853e202c50d46b581aa04b4031866f075a436c673854d013a21fc6a18d49093e028c791805f1aea081491086b520da07645098c45063252ea6a4c0cb03b22b4a24fc4d70cde4cfc82b849f0b564a647864af7840a04b243fc66f075a436c06a812d00be018c0518d751a8608140fd8ce7013a153426b866f244204bc640887f09fe17ac2f2876f091a2bda43fcc811dc61cbc85a876f084a1dbc405904f1a9221fa673c0d50cde0eb40518ce69a9316ac73b87b9174e194a6a1c66f075a035409680a30136339e2ad8529025d0eb606a8513014604ba096c0d5025a0eb45dac0a3226a4a0ca4d4a99a87625aa1f9c87710b621f4366880e875b04b405280a31aea4a0c1f980d50aa24a942aa80a1293e21cc79184d7071644d472789bb075a0834a1681f309f6194c2d5933f2406003c9b08cfb1b0a) (ReplayFast.packedGroup 6 0x141e70b84e120e2352428a8506918f43741689045006a02f475b8e052056449c3a681fd19d1101649f822f12350b4604f8073238e411401a80bd11060b44132825f04a2437483884051c3e361c6838cfb118e387c128825f1bf20e343258645001a13dc87b8f13246e15e2463d2d1237244ba202c0330032471c01a907121ba094412f82d1013e01cc82280bd1106387c6c38d07080a231c7068a50918f341c128825f2536192c6fc44059d6e4fcc70742d1813e01cc8e39045006a220c16882b104ca098c0fe90711c2e13cc463851511c6137485d84ad1d621012463c0731262141a168c09f00e6471c01a888320e2385c4638efb05a24fba463c883006a385c0198019238e41c486e825109c2027c03982b7242a41a4793850785a238f2202cf29255a1de2164d1411ada0f8472e409fa08a00d405e88830a0e027c1648d0320ce231c6bf89d10e0600cc86e8019257638ac6bf89d120564b7c6e68e2525de46ac5098405226216649a580e708164c6c55b8f7f10c92f263178fcc918f340c16488832642373433bce251d4a1462164c2c90a0e4114441867709e22f2466c8379118e099412f826304a22b3c97785f10cd217843298b05171e2dac5948b6f027e2b62463c0350cee220c4639191159d19de99080350a0e02f44418dd11a0637342e08e250cee344c582836316ed340e990888309c23732528c2b71a063bd2381c377212a447a283d045006a02f44418a510e062f2427893211c120e1a27ecd49050e13f42834eaf853e0a4c42b493392664532752c5971b6719a43754d87a722253a6bfc36106c6338a6bdd1c91e4d35ce7a6903e9adf1454a0f8d128ce319c46bf82352259344e00689ce98233ca49564483890605ca4a5c94b140d2ff65948b6b0c8f0f8c32342c5858a429c1274beb83da35ba5cfc2ff281128462d6906292eb4b447528e0e880b10141ac488f911e20bc6c38958911f2ff45f540bd911e25d405e484f9ae6344c6088d7a817b223c44180bd237244f4427913d142102f644180bd173e36ca712c4ab09b92e7e01a89c9173e4dac212841328de29f26d9cdb3111e389249aca9d06b1102620489349b6702f4427c883173e10a45258a8d046a25a205eceaf017a223c4278db31d663a3481384afa6d212bc43b4eb39106450a6d9c035010e335c0098db119ae36e48958b1906de2e865d08db29d5f223c5088e258b9e16646ebd2af1bae109453a4a11a33636da465d3db28b5213e42788cb0986220c26e48cb909e192c447913d1195213e427888f12eb416c01a484f910641148e38eb3109d20ae41582ea909f00cc00e8dca832f09a412c819704191016a14897514160a7c1498405109d223e132888e88130f0c5088975046a10249468898881310249c74b9f90f2218411a8824953b105c20f8899105a08d443349f1846e389249aca9d284e08d44ba488f910624d41588eeb006a43745cf91b91d5d1de63bc92729057102c21289f1111e08d44154f1b99c234d46f68da9027e17ec56c4eeb817a0b2612f820d126a0aac4418eeb0b82171c7b591431b9600d482280332372137400c936b095607dc188865305925342789c25f041a438409393029dd74c846e64e0d8c7a37e20cbc19720a937e61c68389129f2eec15a9054926b097c01a88c7056e3bd431d88ca918f00cc00e91f88ce3231c473435d9396271c2138838832f0ad41ae40bd9106065c01a80bd126a19c47064915922a23147114915956e24546fc4933845e246414a881c904f209c4998295129d27fe4ff895c9db711bc4084eb3a5a227225cfc9c9225e4daa4ffc22f125524d60cb82b1017a00d44418e0c817b065c4418eb30ce207f401990dd1ed2007400c8e2b017a36c2498d0a509b902f628080bc86b324d41ac89ff0532218a05ec0bd123e25344b38825173e24c275cc417083e44c2759c265238e220c019801d0032098c6e684dd095612b4a2c8d371d6221c42098a709d630fc41fa83c108fe14624a8c95112fe0b744574eafa6d62722752c58d27653a3605e92869d0b0f6496c4e3f950e08d45234e0d83fa3832712c2350fb5385e00692289c270bac4ba8779080a106c508822710792416334945491c7145487948d991b2241416c88e2950306140b64197950200d482d8a81040e00d477a863d11063bec0cb809700660074168cacf2099065e5408207006a3bd431d8efb04a2098c0dc91b11e36029c87a819700e60b420cbd07120a6065c47c880f084e23d26fbc8011bed27be92e8db693db08c448c4803900608ac11b87c49007200c11489ee9003200411582370f8520064f68229100137de6fb89969c1f33fc1114e0d939213ce2798f871c13003428c4e05a38e39d486e92cb25a1361e15189969b0b40dc80e48c7a25a089c4634d7fa25a08ac45f4d1188de2282540c88309c200d4688888303fa2a043a68d75224e27246db4d75a0fa006c83d807904412a0668890dd22b22a026b7c1c9096d3526a0f8fbe9a8739d41434d11856e2a04990902682630f0c09845b58b6216d498390769a070bc415b4cf1830205b265bc66f196d10ce22b84328a8b08e42a24cdb8306336a673c2371ee52e7e0d28b9e8c5708b43154be788da2f9a66ec45f205d30461f191d295b30f8c96e48c98962465a2f4cd4915b1179e2f388c88a6314c42f44bb5862a)) (q (ReplayFast.packedGroup 6 0x301e3d3879305ba1eca59ccb11184514262748508914f22e414e88a6943315c42b3826e88ab11bc22a487384ba21cc0f7c1ef06bd21ce4398c8b04ba154464348dfa4322ce2357ca4b148e109c430425d8d5e011c69581151e12301c12e9077216248f42ac8a1911be3d9c7b7866b03d6361c4c282591f6243a26c3c1c101960ff47fc8e29004e39bc9ad80db1f623edc90f46af84ba41dc8588a19111a416407d83fd0a5e0e9c1d486af0802008c80e46afa68a1abc7374a1984ba41dc8588d87022a011c7cf8c0701ca28626c3c25d20ee42c4603887390e62232603c25d191521ce8ac923b0e99010602080648efb38143c1472b866611620a6d459096e4c9c0a645838efa4afc43182a514ad0b4e169829f10e50b4e3c482a10f2109762c181151a5635d416984c90e56097470381d10a9a3dbc6bf8d86943328645fc4a138a5e3612395cf4505a51abe5f58f6e85a7024c35793630b061cac08a8d2b1a9a011c78480d9025e039407084b11e520b4a4a5c1f1244d0b4e136825904d20b4ca0b9245075e0a3c63246af8b0604546958d4d008e237c6e045839bf24d8c2c181c11c0e032c2a68d871afe16fc561825b180e46d22c1ca131bf219bc097919f137e1abc4a58cf90b05381e9b1866f25e24eac2ad8f23236a52c42e64a13942637e49b18c870a9a381c6c3c66f2546173478292ef1b0e0742703c1c10196170c561935f1e5e320a509cdf9025e26fc8cf866f142628dc2d591590b9a166475c8979084a20a2509cdf90cde284c357c5ad0d5e096c2e64a139bf219bc049812f137e467c75c8c63075e16642e685ab142644c42058af510793816411822d103937e691d8dc10e9a22347a291589b83137c2638c829b4b03740ae4d9192b608b44944c078a5e40dc6034d8783da2b0a603d06300164072554c52f2049281e1d383f091bf03945fc8a19170e2a7c8e888df0542101c554494b86b2105c20f94b91416219a46fcc071569206e3b7880b084e0542405c80b103621b416b885e82a3237c0a845ef940e3abc4a544fb89f617ba19cd3010671288e07994cf017a192c99e8a229aff13dc9ed425d8cde09726bac1850326045a395c66f022a03cc39585ab26ce4f240c2856b29ae0fa26b6c093071d359e32185a70bbd356e7fc89849a8f21944fe4d2b83063c92444c8890f61097679c85ad04ba173250cc459082e107450c8a649a07020c7cd4cf98b564682678ceed096d0a36a0f828c8673456419c9109099e0a32674c539010a0892151c7830f620a8c3d347b987e20fd41fc87b8958713249ac4a37a8da1094a1b4a21a09e3dfa49ad41f051124568da8f2289ef13dc27d8bd28b0f500c32191aa8b0316a426e44a58b0e12942c044d19ace3e6a1fece911cde0fec1fe84d10a1503ee5c381cf2292074407d92fe920b240452982d7146523ee92883210cbe2b0a228c45d08ce11420a8c151144e0b6c53648d9a41a437c165482b8b2e47941aa44cb8a0a181a204ca31149a0b5c47d428f851e236452c82db14410a3e46c82dd05ae28da04fc09f051d058e6bd84cb1209054646f88e8813f0da467c4099831233c2019c09f006a00cc86e80930136007400c8099061e0c541898641062219241048d2b00c608144e483330ef203a40a892df122a165431040e9806a024c6958099061e0c54019801d0626006415b92df1055026604f80330032007401a80990136024c86e840904d2098c12c8323050e03a40fd8f690ed6054496f8a1282a3138449a40e9813e00cc01a840904b20264134826d04123a540a880e90786026c0fd8162926b1d3470a4409806a024c6818d2b19d22d9c04f8033003a006496f80991d2a026c86e91c708124edc7158e07126a166421c4409806a024c6818d2b19d22d9c04f8033003a006496f80991d2a471c2e2843920ce00d4049840888730fd421c83f099d3027c67480349a5700d404f8033003a026c6e54d03806a027c04984e119d300cc00e809b1c79058e6e08ddd1b4a36449e78dda82af058c0ab819899c70bcc032476ba5161dac420822710d124ee14c8a1c8a5714ac26a46898d1224ea3b5c2350ed53346668836b1ab5337e6ba91268887110c9084a5187e20fd49a58435219d10e621c83c093a31234873497589fa0d6a463c8c706ce0da467148c79bce0dac66f48659afe2742266c4cd120913d627a84f917ea2e5a2e5c6690b9519dea2d91a28c374e8c4174507a6fa0fd227ec4f528350eee21a83ba85a300540098cc6858b186c28c41b183d2449a0adc1b105d102f67c894ae813f00d405e809f00e619dc44188651c4a46e40ad82d109fa4b9c82291c721ba41c42838033003238ac1c68389118e0b12471cb0b06d62eba463d0bb118d0b16106909b1b0e0b14a6848c784d609a49a58e1282b70e1c0ad486591060b4401a84fd25ce027c82291c721ba41c42838033003201cc2e792df04d609b42c688648cef220c168803509fa027c82291c721ba41c42838033003201cc33b820725ce231c28c84b10b9e4b7c13688658b321de47948d471c4e107c203831910c9231e2cb86690a2a5032283d2d1237225d227ec0330032471c01a907121ba0b4404f8073208a02f444184e1118e141c82d88e300e613f46958389071a341a283c88309c2471c01a90dd05a2027c039904520b6141c471c74d1c15) (q (ReplayFast.packedGroup 6 0x3a42230d1df08c11e5e91987970fa60b5c3cf48bd9142205c16e8868839b39bc3148f2482c7179c46c81cd096d057e875939d133102ce05980af1d1e00ca057c0b30066341410380b30066057c01582a9021a042c0578163214a3cec10481fd04a214648938e89169a37343388e27118a22f446d822b1d4d057e05980330552058c8528f3b1f0602bc72b415382be054c74a489180c61ee617e8b4c8edf341401944d5843e088c1018f4c815f02bc0b19228899b07ac7e240e9803a4b0a057c16301662244074801d015d03a613288910166058c266809b01d2041c08584d525d21ee226ac891016603a40b1809b00e6042c1038251174a49e2266d0a5169502be8528acf015d0f1631d83c4893f3fdc211842510f5058e0b1800d1ab9058e24f80b30a2a058c9778d7b099a13520b1c0731712058a24fcd5d016603a40858107021a00ac3b78e3d012e0e341c48bd9093d1dbe28a807317121dbc61e8dd900e6026c1c683771ba237946c088f5084623e272bc9271b9935766ae83971c793576059839700e63762074c0e901652ed605e888c91234a14059476f8c1a1854a678ab9169502ce0598c67228602cc63545c1a1fa511a059c0b3112232bc059c0b3126202cc7478d5d01664b5c2e08203224e3bec958876a8b8302cc3b785c11aba3bec96b80a125824dac4e7838d00f60bac7da82630ed6398420d87788edf1384059cd5d01661dbc10393568edf081c1048e571aba393c89a876f05d60e3403d84251f6a1daa3b7c4b5176a094c3b741638a2a058a72bc0b30a2a4bbc6ae81fd15e202841c6807b220e098c6898c1d0ce11dbe3b78c9a816708246ae91fb040e02ca578cf6d0d4902ce1048d5d01662ade0da91350222036479a481b9ea64242059c0b315e2357415b89bb1936206c120916f156d2bc61048d5d096a393c12984f39036326a129cfad03d23f4a059c2ff1aba3f340da8f791936145457884f320ca080c031805f012a39cc88180b31f72480c154825301ca395c7a489af23a113ce6ae81b5252e080c2794fcd9ef247e415b4f799ef235748a48fcd041241927e6c515056e507c104913525353de60fe8f529007200c495899904621eca6aecd5d072e2242798cf791e610cee9698081010a0cea126cd0d049a3f126aec397195d0f0683083c096870f945a146998d320002669c3d907b635741b18cd29db34c9c7fc446195161184560478f8f1e08ac3c2483da8c63b6441e88429db3518c8e092129cc30fd48f893951db1297630486111eed1ef652e87bd1cc111360c4844c9f8b3d6410e4fb7846e1cc27d1cf53229127b64f689389f3b52a4276483d881a109c41e49e7846e08a44f34f9992d23b244944f919172015c3d84f83937e146278ed2231e393e067b68bbb0c513dce6898615185d3dc60aa931e9ed7018400748eb80c223aa6d2c1c101963692475c1af1f8a440a266c1c1019614542668d7a871723ac1c549af8ce20b5c7b58767044e26ba7b5c23508093da646d88c521d608dc3cb4f539eda4c0468692b904393d360c5818302d902de10f8d0d043a192c3228f59016e48fa7a5cf591cc53cd68388fb49e6742d45a3835a9123450c65048139122109420588128edf202c212876e9e4b45240e79291003e0e22789c8a308de2062722c07f277938be31e8e2e956b22cca5a455f8abe42e2203c41d080e2ad268bc337295928765d98f26819f148c06743c5985e0ffa0b0cc0f078a0f641b18e4482ab05840aa81988ae718342b98d1693f313144e748d391a6287416d89f89adf0c4c6b74ef580a239da18dc2d906353bae43588a305ba206272ace5508ea11cc4b54e55917611c445643d387a639526b4cd6924a13ae607983ff1c9718ec7254eb394a6240416e8aaa9caf070473780cb080218ec05e4d0ba16a487c6854e5587b20f1472a4d0b859a0b2c2b9915a88b7342c1b18e46888f04a422343459222116c48440d1868a0342725c6430c96533a709c0bf254d35d602b808a9ad31ccc2a04d51856600ca617c6430c961934a67418f953e063a614c2a90065127e278837b093d28161b1836b1c95242e15088188ecb291c94a88f48b6b384c502425d8eca16d41af825c90e7395c1f183cd1ad11d962da866f10e6135c12e85490a264c1c97787650b991eae19985268ecb35d42b3472b812614f445787ab0eca25e44bf8525128511362f2844c8b6b21cc8d685b4879f0f3ca1046b59aa2242a22cc4590d6916d64398c290b6a011c75989fd05a6024c39588891216015c617472b985221cc02385b51d6627f48cc872a9d6730a464545b58b6a3e7a6a8cd5105420a4c4694eb18fc211bc3cc4eaf85ba3dfa66acd9919aa2a2a614cc290aa20972710cedf0c41385e056849a9bf319ac935855a985321cc02382d3190e388470b89fd012637e4444890b00ae30a270bc2fd1c2d311663281d918893a9e90b89c29c433e7c2d884c5260e4eaa70dd41f1f3d385e0708a049c27018466cce731e65233614c88cc8d7b4cfc19f80070106336435e42d384120972151c2d30545383604985269c13166c7534e07987e156a42cd0550419211e8b08e210bfa386a301c65b0c0513ee27d829f053227ca27dc8590526211a163c2c709f5359e2d48d669c0b50e43d34df998d2311e0ec8c468d131a241ac4dc1a646417a6c3c03f28bd) (ReplayFast.packedGroup 6 0xae02580e100560634025809700c6504205ac3df1ac1025e17e804a80bb138471292c112624bbc4e7402b80960174a0e804b01c20174015804b036a1ee202ecab700c6012a026c63d0c8a1882025c04b036a013480680ed2709013602680931d1d0136026804b00ed0136025804d01b23d92026c04b036a5192025c04b032606d4049804d09c201742e2826d0225017604984e10c82193474785cc809b012c0c98313062a0c3c02e81b501260134089908b088a09b41ec8c18809b0a440258315061e01740498b891a961de2025c117012e06d40cc92e10126012ca4e8e2509c246e48a184dd25de46ac026826b04b62f4c5a38f0125c60e32026c05d036a045c049804b16ce025c2709143275a508c0cc8e2525de46ac96b8e0f25c252749db92a324960134082826921e2122c1e9828f0ef236f2026c093022e012c96b81991c4a386c04b81b525c252740058b6709c24a8c925824f25de01748a193ad284646ac70793b701364ab4137828f0ef2081c24888c719e6102c538404b822e03340cc81b501e6044c04b8e7f016a4b8402680e9203a2e1c02e905b00e6026c049826904da527487885cf009611141068e85091e14547b940cd809a045c85b8377012e06d40cc92e11696527404d85d500ba12b4a1184cf06763cbc0f080e900e603fc04982970ede038c1368113245607f406640e38b9e27bc1c184451e5a05446f28864809b045c04b804d01e63fe488285af01c5013608b8097036a0664970949d0016017482d8131020a3a64136825921e20134025900502c2461c730863e82c3173c04d809306b611143ba816113f904c60cc81170136025c02e829720b606d4970949d0126044c7be835b20f604c412d8b47077644f42c68f55096e07cc91584f104190eee04983ba87070e0c5fc43bb9b9a47444d78e268263173c137813108890d6e0f58cde852f416c0da92e1293a002c02e809304d209ac0fc81131efa173c66f922b088a4ab41dd8333052d045e0cc92e1036a045c0768fb925050cfe55c833e8333024c7478683012e06d404980b30136041c0cc8e1f009641bc05d82af0566042c02e80ff04be0994956835b03da3ae40c74683836a1a0a2bcc23511c109f613e81c7206a15e239ccb6d17fa2e3a2e0c405128d116e907845a888b138422c87791b6d01d602680751e190ea630c8be686df1cf464b435b90e61de4066435187c64f3a164c4e9014d0a5e27082c91781038e02e81b521e252f203ac44506b501760da807501c60174015889081b70cec7c0405d836a01d4071904b00ba440a03ac075036a024c06d84e100be39cc84040db80ea036c04d807681e33d2463640db80ea017c0da80e5220502fe62d8cbf19824f3c63d40af86c21ab2053c4b90a1a3a7c74b40779bb201cc71e4075836a02bc053819100ea01dc06d40a7815e06d407880af014e06d404980e5022603b40798e73052e166c05f81fd1ab902fe0498fb5015e029c83a80e5036a044c07680f31ce60a5c2cc84e10b36096c5a3820d03be013c1a8809321d202fa1a8c0871c164424039836f1b72335c1688ba0852f43fc137924b1192093a078c0f120fd084e8498baa819b34d46708deb1bc203346e240bf8d6a521c8a889fd052e195c28288ff0e71029e057904b014e00ac0da819100ea036a053c0af036a029c0c9907e814f412c04981b5014e00ac05f80af29a23a6473f949d01da0bfc1a881f9245502fe0c480af036a41fa057d04b020e02fc12f8265021606d404982511d1e02bc1d482131e350ea61f8819929a241c41d485c11c7902fe825810b04ca0fc405f906f0096024c74780af1c3d33ce47a8a87148e3dec4e342259e5e089467491f499df33bc6794351871a0d444e840db81b6044a31fc8490c7e51c27e2c671139211b41754f839f7244d27bdc5231ef5378e90388e88f1b1e346f181a30fb539164c889650a0a2652061c191018639127bcc46308de26226c9cdc31bd2379c6d393cf1b253d664a3891b04621e9278dcdeb1e3637126f1c78d1bc6219a7a4cc4d18ca31bc9e78c609e77330c1b38cbc98f331f41b38c789bff002c1d491949bc706aca1243cb87be0f2c6f14ddf9ede512c10f4b43821600ca3c0c78110192a56249849709322a52044c0891c9129ce11489c0922f40a448b8a9092230ef453988ba88c32d0c06143d188c20f4447a891108be242268bc2cb168e437a5d9cbb3260d30b61168918958f30b445f4917a052245c2368ac694e711b44ca415d81ae05721e6cddf079a37a250eca1d154229d422f8aaa943b345c5394a0b8a2a4fda500ca0b1401163e2c786090c22287268bc45308d62a925f3c5150c2a5032230cbe708c128461558a109297198c76945358a6a345a2b9c4ef0ae517ae2f5894a82b7018c0ad48ff889e33ea28fc045211d0e0e1c18dfe88a349fc93e434591fe11441a2451d8a3a147c2544f35864a4e4c1914f25853a186a77acfd51bed229e45388049d4f06240c88ef48aef03042bb8e609d23264c49b829d105916c625685b1236939867ac8cff1cc505760e080cb02b9225e2298896985f18ec6174e559caa034272bcf47259234323adc75b138137961e989cf16fe0f1c5c74dd188da46726c0c57d259d35ee0d5917c878b465473b83c49abb2b3c91548d985420a6c3e44855924e27ba3cfc0fd10aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38ea100c0930d7a144c41e85170a9e15241008e650ace3544951420185ee3d149a894b3255a0ebc686820109a90dd62a780930a92144c2a88ca1006a1af441e86430a2e51742f68375035e3cda2f6c0930aa2328401a85130a9e1af42a4945d1cca145c41e833d0706341425b84c913a217b44c2820703fa388c762879702a210448ec483d8a9e2f3477692ef09bd1af62a88bcf0d7a4ccc0a68ad28d7b024c2a8819328b24c1c8d783b516f5088618a883d067615bc1fe414d898e15442a785490126137c4c0825d107a097c13185c5260e144c4c38221061e3fa45fa81810bca053435e4987898e0fc450383ab0d7926060fe8fa28f1b13bc5e943d787ae050c000460b89c23d1412e45918036101a2b4c0531fc5147e0f5824b17d5120e2b4822288af10d45dd4203840631fa1c7cfcb006508f69f88ed4839f30a40e742039b5a01cc6f941b3812602ca0b9c5d905b64ea2091c123090a05ca091c111060600a4a038123187a0e5c09193b100c20c0c0888f2b1fea00a45cf81b304060024831874d065a4932101c1232762044476585910606464c61e8ff500522e7c0d981fb04b6398414589270e9a36da0b9c02902222e7c82c4123822200a45cf9474822300cc28b89bb072e00a465740d7809a5142046c08d278e1e32018c0d7024500a6018802900c604441638203036646e41cb92d7043e249c5bd8456822304442cb803109c1044618180310052018c313815902d205940b980611ce6044427041b58c763f5a088d4010c923cdc088417380520c0c0268063006205cc0da8e9b124e4b5c10f41b580520c0c31381691d9a018c01885f11c4a0e5c76881b482e700a4181862702d23b34923806300622eec74d85f1072e06d43eb841f213900a60148303090a48c2014c031060608f40b984030052175402e838f009a138433492d72806190c2f1803507063a3c377941480530c0c11e8099267600c48a18028880706345404029860608f404c84830062147c90f82510052136c262840280530c0c04c8f4d02e600c496b8029169a061402e85868a3f00c4181851f1e8e13242cb9417058e09ba28fc30301323d3401880291ff6448c1cb8ca0871f184c30585971eed08f6131803109ba13842d491aa8187184c305856719e100c60498031071e145c1818df88063260428b80930606147c24289a10316060c0c88195010a020c268803104ba261c132825109be51f406194590479268618189810a5a147c4c385170cd63b5c26f92fd098e0e2487d8ed10419261e28b862589ae505a28fc52d0a2e19ac76b83030c4a4ec476f851f098e4fec1c4498184da145c181947d0d72098c070892381263d1447fc03504b9232635c923c918f0d8469c43cda5560cd21e5c3cb079922c63398f66912331f463885fb18fd21ce1e18f2907a5144633586090a2215249fa8cf090bb1754942483da046475a3dcc2b30b324a8a39fcdb51a52335c6cf873f1b750e366b6838c81ef03dc2ab47ab8ac602b47af4775846a0a7c190473d8a4249ea399c03301491a96352866322d51a964c8865d13251a0e18783130e99079e27481e68c7f3e9479e45d5805600ca2e3c42510c116be4d08295107115ce117877f0e663e120d3c1a7148e069443b41a7835a069a2b8c923163e2c4a2a5c59b0c3d14d62098a44899f0dac1b08cf488af138426e84c50cd2194c30485cc88ab0be49bc4445888a22d44ca8981074a3de2222c44508de115c4c383a5131d111645888bb074a115221fc093087e402c3d8443f81263aea20ac007080f00cc0158030877703cc0a643b7a7ee136215bc5c70aaa13820c7c18f153e101a07ec0fd01ef082416380f704c6097c0fe8185031a05b418a830f056e4a145ec43b5862a0c3c11040f781ee03f62a880b281ef03f407b8397071e154c2a58513076a04340838031250a3cdc02080171fcd0ed66a8802f003200745da40f784ca03da1c1c00900610b1e28b80b281ef03f41c1810b021a0abc0598d510a26152c2a981fd058e00c494283f5001203dca2783d3031d0e0e01a80fc858f144c98581fd00624a1479b8ec500120cf41638ae5255a0d6e1d78dcc858f517421c40fd84ca03f2110c7ab075d03f610480fc83af18a41c4818b0306064460981d682c314d42f240fd81fa0aa416382631e1e3e8415780b30a2e154c2a58161282207f47b782b682c339bc289833d1f4208041738f6f044205840e88009095a3ca495683af18d50b1e12f80fd055e02cc1318fa11a9a145c787941103fa0ade12882cb193623143cb8c6b045208cc56340f7985e02f41fd8ea701ee10fa0b0d45d17660fd42b983f081fb02cc2a985131c22145c13181fd01fa3e8c8fc816081fb38440b080fd1119058615b8feb02c1036e06d806305fa502a141c2831b2a374c86b8daa85070d846ea8da3279e363a13ec02b0126105441e822b22a9036e06d8efb0056058206dc0db00560adc128916f0056223206dc02b1d6e0adc13e825115e2393c35290230a722fac6c290c7076a0edc06d427d80f202740fd91271f0e0a0c322827d19fd0a5e1d283d083e718ec9cc41e1936222620dacdcf1bba34c46ed8e430333139c0534161a2664162098c5051b1208446ce41179fba2172074c3f51c6239dc7ce40e39bce17ec6f440cd8ae20b1c329409798420dac63e404ba0b2) (ReplayFast.packedGroup 6 0x214c3c38851061620d214ec29d10861e4444f881911360c2e2379038853b0a644698c6484eb229c748846f053a09d44cb87b1207224a214ec81d105e40e43c14275853a51cc48c9039127109ce1398833127a0a744cd427384e624ec4514273854a0a6c42b41799b5e36ec6dc81790bf6217c51e8427148103c640180f108be462496290aa81e337dc0788273054a1e3c14d823710a509ce45382db1eb103c66fb80330b76327a05bc25904c60574019826d007e07ec1048205016e03c40e589271eda13cc7b4815f1902327c1398c990bf23272139c0c5089e4b14638881f213a48b41b78e05229a209c11c865709321484037892f127e22ac185827304ea176477882bd13890dbe14c836e81e30824136820503f6057412c80b701c700cc03291c5078603c205bc25904c60574136803f03f6082410281691b4a4dcc0738ecb016e171c22f83591d1a11c40718dc28b8f17bc6dc81791b6a0d9c51845bd93da1e8a2a7c3251e6a096431d91b482bb098c12c8205007e14440ae907503f609b406c854f124e16be26e84c718cd153e33b8f4a82bb09b42e7815c89e7345c040820082bb1444102907504da00fc0fd82091e1234ac1658c6b124e4b3c10e8e631c7205740268f68807f098c12c803f041213cc83b8fb10ab207ec1ff8d6b04ba057440d83ff1ad64c945a88d2b1ede473c1c4838c89e700fc0fd80e101b213cc2648f5d1ede15265a88f9a89e700fc131851104b900fe01f82630066369412e403f84c607ec104826d007e4c943378d670b9900fe019820504c609640fd820900ca2d445a3803f04ba3dbc019914f1f36501c279451187fe35aa26ad097213235c224ecb6f171e2dac5a98b8d16ee12f415d85fb015d0ffe13484d5093a09b40c9864d062a0c3c288854907fe153c8a9802b0f79153e13190848a93127418a830f258a00ac493451184da2e3c1ec8053027a07ec2888b6b16de2d4c9e78209171914461368b8e89ab014c09e849d04da0c5418781fb04d2135449386410c92188c1888315171e2dac5c18b5316de0f7c2fe82bb279e28f43e98a3f1fc226ca26ac4d503f6014c09e826d019619241888641062a098c13486230a222db45d88b9d16ae2e442fe8211057626ca288c1fb01960c441898511171e2dac5a98b6f04e20aec2fe89fa8a2307ec0658313061e1524138851104222da45ac85fd23c115265c9909316a914460158313062a0c3c4d3899f134a11ac2d744d583f62d845c1826304d22e9c8498bbc893b098c13680cb03820974842885d0066515c072818e88bf211c7018dfd0bf23802229c013202d0f860a183e1087b00540698f03066910862888a5c88130bf47a142ed835e03841598113035e0bb47a18e72878f0f1c4ca845f12c90f1e2298b2086eb3afc910408b80a6022a0dcc66d03710c9e25e8584837306e419341f3848a16c205bc1cb124e0964134826304da03144df80b7126a077c0f483750e9a516c81280dd01be07ca1bac92704da02dc0f481cb04c600cc1348375078e0374812867719150f1e3eb8f6923ce380c1e38dfa86eb249c13680b703d2072c019826904c6039c125cf69190107ce2f7909d006648b47b48c451c0a3954a5c914d1f6622ac4e2893e839700cc4938263024610240e581fd03f6408c28793390fd1072e131826d124e09a412c83750396471498f803323ce07cc12581b520c61f5c84e92f528121084967440984c609b4493826904b20dd40e591c5263e00cc8f381f30ef6092e493826d03fa3c9c7b680b7099244fa0f9c5dd049607cc31081fd2861072e12c826901be40947a5901d03fa07b40e586271c4212dc1f381f286eb33fc7179269237908068008752829b05540a682d706ea0804796414d893a053420482d510b60804796843d0566161a21ec49d10b6053420482011e5a0acc21e449d884a1d9221ec5151d4905560aa879b0eca00ac17bc425101d055624e8155010e053420482f70a2a03f475242f791c2021c0aa82f7225208e426a814d08120b54489843d0b0d13560a684090a92469c26a8b9e8a9319a42cb851501fa503217bc14d08120e1417b88f889ab113c1488e710ec90e1621188f482ab053420482d502aa145c6fc4155922623840a68409070a0a44150829302a90e16470912911ae053420482d5070a127646888f4870b4aa411c8fc711da19a42cb86db0e5a1b74369877f0a8223042808385234e4ed41a1844f0bb623ca21ec087072e021c07e88e1046606a4148814d08120b549d78f2d0cc210a4190880f0db21b7415487410e2a233c2d085bd0af6189c3b2844f09410fee0d2866522ce1dd21ddc5970cd228521bac14d08120b542cb876506ea500c7a0851525de02cc8d5437586ea102c5224375829a1024334859705aa0dd450a851701664f221bac7b90b8d0bde33485970a2e47ac95086b90aad0806211876482ab23e49df88d4829b05348f688e0829b0b74577409f812600d465740759c960fea023c6bd0a2620f432185170aa2153c2a4809305ee08040a68ca1070600d4542849d1ad604140848ebf008e4b440c580750a4e027c0aa843c829b024c2a4854f0aa21af4289814d05ef31a46e5803507764cca100c201029b01cc0a642018d7a144c41e85170aa2153c2a4809319420e0c01a833d06ea513c100818f0922154426b85e507a2)) (q (ReplayFast.packedGroup 6 0x114a0c6d0af1b56368c2fd819881c7372470b8da0805300cc08681070ede17540d9825f04a2099413181fb00520104188832a805300cc08681071aa217547a18407002e00746e68b7309c20adc9a884df0052153479b8e3101d21314094818d01c501de0d9826504c6354403b432b808205345b74077806600ac3b78407250a2a141c1930b002e0cac6838e4303f6019410e807725fa4d4476c832509da0eba195c02b1b960b862938d4d0fd109fe9428e26836709fc0d980fc84ff02cc125c047039f01dc65740b584c602d40e781b30496098c07e8d628497092c02380b28497098c05a81cf9aa6098c05a885d188102d61328263049619442fd827f016a0f640dec4b90b0a3d8c3ac40b584c6094405a8cc904ca092c32881bd198a0f649e741bd84c6094405a8cc904fe073c132824b0ca217ec12f8bbb198e06f41e783df086a333a0dec42d049612e428085850e6a1cdc37d87211646333421a8ccf0c4e0d9c9bd81bd12d509fe05a826504c6092c32885fb09720944253856319920dac28687250dd212943ac41cf816a0994131824b0ca217ec25c850104a233440e784a70ac614346648d390e4a004c374915e839f098c28080b519a2099412586510bf612e425285850e761cdc37487210a1a139c3ac8cca816b02d41328263049619442fd825f04a20e040fd827f05c234e468c8d27162e1c7c74086bb21ca083c68a81cf18690b862fd84b90ac60cac68e8b17279a1c8a13fc8c7091213a49e783c30576158c2fd84b904fe1b3c38f873505c24c342bf83170a7a16e472b84db097e13ac8718d2f1aae08d4685840489130d8468e4381816a05a405a826504c6092c32885fb097209440fd8380847b175411e432b8bf612e4274832b0e3e09fe74080ab04fd0e066a08d591a4a0aec356427f8ac6000a0dec22b046a08dc4e68a4d1d6e1fb205ac26504c6092c328850104be128c0fd81bd09c60e0431380b504fd0e0625184f5086a122412f826504c61404022843506ae2d3c258909f1cee3b8c9ae80630a0e0e04696848728fa3a6c49345079c620ed459444f583f6138c0de826504c6092c3288d1f279e1ddc6af44e384ca098c12581bd0ac6097c0fd84a30ca217ec25c84e3094a4f3c2c28b270e6a1bec05d8d21164610b477183771a35129613182650949138e12585010c4e1cbc13fc5fb279e19b453d41bd89460994131824b0ca217ec280825f04a212940de86271a7e0d9c53d41bd84c6099412884a31a76129489081fb1a3213a40de8b2d008a4d7413f80bb1a7909fe1288263165a099412586510bf612e42b0925504fe1cd429e84a91a8212fc27a8bf5259212da252c3d90495128e1e1865104ca098c12581fb094a4f3c2518b2709c63492252c26304a209941258651078607ec2fd8d191a8213a4283930d0e461c7425285b9008a099413192fd2695141e59684e38a7a13d42838ed089470f0c2fd84b90ac64f3c2c2827f0e6a1cdc27186fb0e423b44251842d1646348421a866d86ce348a13fc4b904fe1612328c26304be30e4131825f080e00746a74639855638aa307c7d71b02057a0b4c36102d10d460568563219108fe0568563047d05a62808169140a33f20b4ce4106ce391c0b4860f0c7235640fd8d97040a0d44716463982d218e408980ef080e045231cc169022a00ac0d783ac8c47184c248435184ca094472683511be9183e30783671c8e2fb40118ca68c1f390404d8ca682d305a43078b31194d183e015803e88871a6437f418d831a110a133c04727d103b60159308806303b401841cf8036073a095c12b04cd17b60d691e9005635ea2eecec111f5110e0bf84428b8f0c5c50d40bda8ae02f22aece891e65153e2dd860489a3011c2ad40f781ee157222fc52d07190efe0cd819d033e1e221b7c02b24bd0d968cd94431d190d06015873286530ca4332865b151d0ca6524865714990c961e18c108617249c059832281772d3c21a84b100920efc88780ba80b30d9402c429d86d612ec342424b8496310a144c045264a008c7398e3084eb4ff4203424b90ba3552112c4f1086a445c90d800b0c1e18542a98ace83970654328838883130cdc9a1416182c2533a0bcc7f709b227e48524023805e423400b80191c61007e0e080cb16a2007c0118e3082c7081c0fe8f3482bb0644145944a80433cbc6748021044903c643a846b112d038e1e58a1d1b2502de0b48626807f00fc0fd820502ba00cc1318259016e03c40bc816301c606240e5824a8313038c131815d0066318a071c20503f6098c12c80b702c605e40ae80f1006600fc0718275053a062440588c5053e318462682bb14510626102820903f600fc136815d04c6096405b80f104ea00cc1ff81b5244a0a2414583410dee06240c084d118d50a760198c6484eb072c0af40e3840a07ec1318259016e05e40ae80f104da00fc10482750b5a0d0407189270dee46e49d942758be208140fd826304b202dc0b1817902ba03c4019803f04ea0a747b48c6a853b00fc1318259016e09d410281fb02ba03c4019826d18ca38e496742759e8e2e5c49a427390fe22e20b1ce8902c64af20bcc0611b4a350a078c54f064612ac0c09470816f0964131815d006609b401f81fb0412081402980b705e6467c86683291e6a0c8c192817f0c7203c40bc827304ea0a74152829b1012) (ReplayFast.packedGroup 6 0xe4280809707fe083204bc0010072025c5948b6f16da02745b58b25027a096c5bf8ba3171d02765b780cb06220c4c15d827113e9025e0658211062a01c42ea85e9123d01c606581c1032a0c3c1704039819609a401c80710002081401e820703f2025c29e8257014202b4135809d09763702056c03d00022c240248b0a814300045aa804916ad027659f8baf1836191c5cd4097862a0c3c4934095808e1352038c039040a00f40388049040e095c584836b173501c6000820711c501260658313062a0c3c0ec8271125e30b43d14039807201c4024820516090126029896d16f61544024407184d2095c13580010e7101261b4836317062ddc30e8ace807b1754050403984d22cec01c80531712032c10381f9023630545b2905f0d661ba474b826b183100e61028b1a806f024c47f4029861e0b54201814c804b132448a4011987e14bc2d894ca8007024c015882e800302d404b800104be099414880290006327c5708add097a00440ef802503f63092012c3e3002a158c056836b037a1d6424d843d0bee17cc37186e7033604e4055871d21b2447484180eb1f9e168436486cb0d8e1b0c0be863704f600dc27281ba8023000412f80030052099464f80b5002a025c2b1867b07c612f456e8ae1015a06fc1488c5109d2004474b849b087a1b8c37386e503363a0405584a90e3a1c8486c911d0b0a420c07582bf057a17dc012814b00723a8c0f280710a3a44ea012c5a30d421a7436186a9098209ea008c02904be000c0008c5109d2099464f80b5002a025c2b1867b193212f456f825104c60dac1b08c95184a324c890804526ba0b340088c97007a009406d8064804b327c1f1856315be06fc09b816502b21c5c34886fb0952421c25f83f7004a324201ecbf51935004602280010006097c0148265193e02d400a80970ac619ec64c8adf0366098c21a8b4f009212ac7098065091a5134a0b8efb294d000e01480b5012e02b400081b304be0944132826301d2004457d818d18be005415d84e9007a0254655809d06d632cc619804518de4d7416680af01a61a443498e8101561b440f1800305c60b7c11385650be20c5c02488c4815f0dac61983c3017630ea04ec00104ca098c12f80b5012e00a407481b3015a094401e84bb020d025625d80ad06c2041a01ec01118be0aec00a80ad031a04dc04a8cab06c200f404e86b30be21ba433e8f0b16920f0c216848e812b04fc6198c5f057602b40c68137008a157404a8065078630ec064802b0176216a04ec4bb015d0256056818d008a01940498095169e3894660409598be13a415d84bb015a159435384bf09ba02fa008c563097217ec00a83e315b24f3c0088351064e04dc5688c1f0e6a1cec05586fb0dd244748ae82b918aa315c0228065012a02740cc8c590826421a0ccc0451c263a1c62940e9805202d404b80ad000206cc12f826504c603a40c685fb15b207ec60e418d997a3cec25d83e081d300a405a8097015a000413280e9097607ec619813f06d6041e1ed843c81d300a404b80b50ac612e42fd80e90e6a0f742c240e98052025c00080b50df607ec2fd856307c60c9c0de87370e422c5c6138bbb08ae10b41d18c2a8053025c00081b3016a097c1328cc3193a00a462e80e915b21c5c2fe86910d2a32ec37d86e71d2e07ec99c8bbb08ae10b41d18cb4805309940d98001198602d41f184bd012e097c64e82bb0052447461886bf01561a5c39a8717210604dc2dc823f19520114032809309c232fa074c13f03f630c205dcafb06c232cc05d8caa8023004409f87aa812f00041288ad704ca06cc12f889118e206340838203016a098c04b81fb189e0b2463c836118ea03a4639809300be4484270935d17e9063600081b304a231f2083c251000231ea074c01515ae080c2fd84b903f6313c164836118e60114032813700923a4c63b404982ca011421a8b4f0176012425880e8812f0f8c2fd8c21012e00b201ec2bb007a079a071ce351cba17ec72d40a7814e452c1159144814f109c4f340779386257411487e0809f067c57f40318fae2aa41d74001816a097c128826504c6000402785d5264a01146a8876f07b600c40ac8ffb0252399c1fa801d06ae4bf41ad40318baa4c9401981af071e01dc01883f1263a007474a83b516e501de01985d5264a06bc0229117086a12c403b928507060f0203bc64d1e6d013e000804f0366387a027c25f04a200cc5dd850f009e253c84d8107021a478c042902125a100b60de84a7014d00a609f8011015a158c15d8eef01a500060008073006603fc3b78d5100ee17540d980b504be09441328263002a00a4106818d01c615c4680802d057242bc2678df0805b01cc2ea802d124e18a41c9402d805a01cc019810d00820ebc0fb84b125fa0e0c79b907720c210e20c6ccd301c7149c3f480418a5e09d2014c0b507b607ec000876f00ee175401489271eda0e52014c00100e600cc083876f00ee1754132840707064c2c00b8b5115520ebc773838d039638c2000c033021a041c07f85d5036602d412f825104ca098c69b802910ca07ec00a849d008204dc00086910d2a3a0437382831b8e45746df402984ca098c69b803301fe1dbc03b81b3016a097c128802905a2038c0c682b9029a04dc00086950dce3c2c74b8dee831b0b440c68ce51baa37bc09f803b0976))) (q (q (ReplayFast.packedGroup 6 0x2ec211896481af11bc5ea40bb81a6035c06d811302961fa429784d702ea02ec81b818520ae061c4129027082625820c3c66f0a5e3ce4156838d050a4bc205dc0290176052c0ba894d0cb6044c3d481a901ae036c3f484d70cde034c2978ddf03be35fc0f681e925de50f44a085e505b2258c7d386c50daa0c7414885cc82eb02ec06b80db0226052c3f484d701a614bc0ba87d5030e377c3e581df03da07a4149943d0fa2179416c87e51f4e1b1436a86e11d59061e069811302961fa406b818701b505d606b80db0296044c3f4817501a6061e3378185008e0e34754418589ae19bc2978f050bca3db48118f8104422faa0bac029029608cc06981130fd214bc06b80db09ae377c0f68e6525de35fc337817510c204bc1408221080214d20bac2b319d502ee0a58113017629343f6823312d5052e8cf80da8227034c75b8093030a017c05d811b0baa034c03c91f7027a0ca406d81750272044c0cf82dd005640c4761870d0e323a3436286df1cea052a0bac0930baa034c03c91f7027a00ac430819b149202ec08d8329041e04e4089817501a607a4173812b8256179c73041858176024c08d85d501a601e48fb813d065200ac06d820f1c9e44d40d381390226128438687190d8a1b7c0a58a4910c205d47d68645251d05d6250870f0e521a7c38686c5029a287c2ec811d02e61b347ee90091d7a3c547c981e50d62420a0a5c02b01260b7418e82911d1a2d8c7de823b1fba28b208dc11b1499044e09c813d022611bc08d413d829622b209cce3f12c9046e547823512d5044e1c58a4681d307f48d340bb8176003401480bb01ae036c0698f8726d607b426493f6817702ec06d80d701a61fa429784d70d7250f4a2081ed1bbd02ee06d80d701a602ec074853709b903a605d92d708a902ee014852f0175036e4b480e901b6024c3f582331496000486640e992d2034c08980d30fd608dc1198a8d14963f547f58a8911f228bc54887730a49035e06980d701d225a4548811b0fd608dc1198a8d149622c47ea8feb0a022a24517817311f1046e074896901a6044e0498a8d046a3adc52540e981ae034c0748093022604e408d813d1d6e38fc8208235083629da0a5c57911ed04f6015809301a621e411a8eb710c104e60158033096a034a08dc0e9005600cc06980790b163e1c7d5811b02ea0534083411b81a607ec7c3411381d200ac41289650236044c20d895e823700ac01980d300f247dc7c38fab03be0352089c58b01a503a608980d31e9e144c977866f0a5e03dc2e840d781ae03a4335818681d3035c06d80e90227467c3f440e981d2034a083c1f9193503a67c381fd1055035e069852f01ae036e5468969046a08dc5258efb0fd5035e06985330a6e51da069c0d301ae024c3f389650452271a069c0d301ae1bd48cf80db1b16109c06980d70dea024c41c82290f15036e06b80930fd625a411489ca81af034c06b919f1a0a49c206bc0d701a6467c682835c81af035c118822b0f51035e069802b01ae036c8cf9271045645d44e340db81a600ac06b8965233e45da06bc879107208ac41240d39c1a2722065c5130cde011c70840bba99a433205ac0b5006602ec01580bfa50a373205dc001016a01cc6c180b500e6382a016c36b0bf600b205acc6b189607640008c8a812b00a4023936d0c320252058c00104dd02be258812f26a102b65b38e0f124d02ae0008ea081430974493409d8baa0e5a04bc0290aa2017204acc0324521e32038c1e90499016e28b80d6809307a4279403d835e43b201dc45f072d001601d800480730efc916878080530c4418a8029009200e45c4803d16360d8c5f6905516ca0004109403d80722e2402480cb06220c54187805303f604f45b28b9904220aec4d4831900022eaa01cc0490196064c188818506260c3c01c803d00a60ffc0fd813d16a62dac00082bb16da09c4496811309f500f601c802912da2c1401e836316ee2dec2a8839106ee2dca01cc02900720c4418a805b00e221642b8407180b600f401c8185062a025202dc0490072032c1888315061e014c0fd813d0002016c050821121262e4415d891b135208cc3da405b800208241ff86490622190418a830f012600ac2ea80630bd22314310859b06aa19c43b587790d06032459740498072032c189831516de012402981fb027a2d645c9800104222e740ec82711231012601c8bc316de00a40c28315007a2c341b58bc7176e15441854029807200a4024805b03f600f4038405b96b2016c01e820d01420964056405b86220c3c029813d0142018c0a64049805200e45a98315062241545bb8b6f019601241ff8b05002600ec04b813700b619fc34380ab1d061c9c12c800103fa2dac5b68b8d04e2139c1a68ef3016210b45c783e916fd025e5b78311061e0532024cb6f06220c3c0a681fb080500a601c8311012e012404e8b6f00522e3204ec09d0092025c00080ad21262eba056c31100530824014409d812e00e40c2831517862f1c104803d012b011c185404987fe025c01c8259013a02545c98001007a01245ce4095819600e404b809d042209641ff81df06220c54106809517320aec4d5409587fe0c54187803d0129027612c83ff01960c441898315061e2e245b78b6b171a000401e82bb008e2db4138899d0f8e27cc4fb82170352339c496409783be) (ReplayFast.packedGroup 6 0x75a0e2c3d90615025e104830b160e081c5b884950926025c5c285fd028a0f5423e87090dce071204bcb7d012e2e2a189c5bb092e124c09f8101088610aa188d3d312ae08a44de430f86ee0e32185cbe310ba2bf2171c361068d030e97e93510b3a496c06141d796be075a170c51110950b7e015803313750b2640585c711990b0601580931eea00ac049829f0526214a144c1af1e86440a0b6c07b18d503be070933b01de3c3c0d782fd11d605b2141c0e105fa212a107c2fd016103a63bc87d7041e03a20eec3b3007b0a0c15982831f2e00f414481dc85772d9c2d38cea85130a041d789b712420a0c14982bb1346428415641dd936e0b044ed865b05021eec0d483af12420c8436c86ab03b900f649082831e2e00f431d8288807b26dc14190b113ae00f44ea42c192420a0c33482c111ba3c5c144c5ad05110b0614182bf8b2e193c95192a10b0100f6141840b13a616ac07982810f76193c4ed930f007a230a15dc2830526268c2d68f391cd252dc327823b118626b431f89da85134f4405a4283a4022762140c0e913aa0a04074c0e925f207f403c802b006647dc17f802b0776416213dc23507f503a603c802b006647dc074827b01260a0c15d8235084a222c40882891d5d0aee2128886850700ac15d831701262a9c4428eb3046a0a7c53a849101a2370c173828281d309ec490897912be01e4015803323ee0afc4578829034a024c4bd8665062e11b477b870f0e321ca436f831d0b060d64074897f0a0a33740b989772352250a074c2ff01d235bc1dd42bf915e0c5c4a882d71e3a250a15ec425154d0aee0d681a511090ae667d807a856f0dac03d42899db6222a051c0a311090a0e33292090dba1b5c38a87291dee240455584cb14650a060158425107509f632b875084f709f413d8efd050103a607492f8850300ac431842514a509f6015842910c509ee52b8eb713b109c608e82c0847b0bac220843e805300a411e4225805208920b0c02902c1098e014837484bf00a4144425380521082011c029004505e6014817882a700a40a940c38052030a03ac02900e9094601483b6849b00a419f41d78052075a02ec02900b9033601480cc847f00a4505422180523dc210bc0291431084e0148d7e842300a427b4203805225d20abc02902ad080601484fc83ef00a468941e7805253320f2c029299d078e01494b283b300a49fa41cb805238a20dfc02927fd06f601485c2837700a482841b38052410a0d1c029202506660148f76832b00a42b741938052159a0c6c0291e6d061e0148eec830b00a474a416380521d5a0a7c02917c104f60148bd2827300a432941318cde3a2c2ac92f1027204c409e8032826319bc2ad8c3f25e23ea40a7891d137a31a42128131106d053e09c866f0ab63ea40a7895702c605d6212882282c74f9c01485290cde288c15993c8829f08a4634413da25642849d682ad027a24bc4cf82291b9504f609e89b9081626f209ec14f027a102c4ab413d845204f20a7c95323b204f60e18d768273024c337855b187e1f6c000858d2792102c3ec41318566461c64393d1188d046e5518aaf14aa2d144814113868a3fb422e8aa508de2a82071c46f034240c4770900881b7068c047403d81c200f206ac0e12741017e000905b040a08240fd805f00c6044c09e80db01c604e470e800100f6014c0498b671c4a4b5c08d8d4901a9038e85a848d0bc60d5206dc13d00f6044c2ea806300be07ec104820500a6000482d802b0126469c0b185ef01c6179c85a811b0ce211dc0a780db063205d48a68131123905d60ec8c48829f01ec049867108ee17547918cb881c701ec2ea80530056024c000814f04da05d40718f8725ae4eca071c5ef0ce23c8c23b80e282eb449c06a414f805617bc03d809302ea02c42cc858d06b2046c238814e82eb096c58083ef0d11058e03d80010b5a39d45088fbd1f7e071c7e2814f9932236c0838505197504f609e85d518d504f62ea8c670126450a09cc1130412081400085868227044c0fd800100be00ac82d874d1cea462c08d8b8704f9046e67f8f868227175404984e118d5041e99589fe81b7024c015876b033600cc622914d1266141432b814f12a903560498671005617bc23b876b033600cc0698c45229a277c2e040d38bde0b6c27d88c4817728ac47a8fcf1515002e00584cc80f7036c03d802b1a0a1fa203dc033017616e406980d500f63f5408340d58002036c06984b505e61fa203dc07b03be000406d80bb0b72034c08990cd07e603549388427046e3adc3f34113817616e4083c6af017616e406d9271046a366a03dc07b0066000406d80d31eda0e4c03c91f71a12058c17f80bb0b72466c06d8139023604f203dc00101a6044c03d82f11e6901ee019807b01b602ec2dc84e1020d044e06d87e90682044c0fd8163817616e406d87e900f600cc06991271e8e326a089c0db0fd208141a0407b8066000406d80d305aa01ec08987e902ea4044129411381a60b540008f3502c607ec089407b806601ea089c2d50066000406d80d3041a077c0f481750fd24c5478c811301a905d616a80d300f24cdc8fb814c80f70b5400080db01a60e341cb807b1eda4cdc8fb81e90299046e08d80d70d5d052e17382008227036c05d9293046e45c206dc0db000248ea06dc0930176036c2118eac81b7)) (q (ReplayFast.packedGroup 6 0x3f41334023832612da006c0950052025c062800d022a0f6c00a802304d62b6c56a8ae102020c64431807515d60e7c80383c880eb003404b83db00461254249856b07ca2bb41eb81430d261c1c23d807502f100a6579800d90ba00345e88ae3013600d40148ae3001a2f4404d8097018a10543aa402995c600345ed859100462f4404d809707b6031401985c5021a00a40c6838325fa13845ba90bb0a9a1bd40e28031268e0c5204bc0970626025c566409584ca008a03ac0470087010c868807480874294021407584a6182409e4043a1a2136402184b6801b1254249800d06521254249800d15421254249800d02ca2a0c1b480750176025203ac251092a124c24c800d152e0ddc24b8ab100ea05940118bd707ca4d0c0ec40bb801a01d4011849509262a0c869831c812b12542498499001a0cd454b400d8932124c04a8a6f092e29f403d81610192113c03a8251004615ec31a86310c5a0564006837d066e05047dd8a2b036611fc54582db0c0a1d243a786c50e5a02ec0ef85930b3212dc2f28a8909fe08649838a868367008c12880750192125c249809514fa003424c8a6f06fa05040ac8a750922188c72985e103663c320a0c3e5086e0fe43118138801b124c04a80c900ea0944011814107ca10dc53a84910c46072c006803a8397124c24b8a7d027206ce2d582548283056424c8493012a29bc24b8a7d22f20e240c892df028105662498095093229bc24b8a7d0192094421a837726860506249849714fa44147fb409582c2032403a825102ca125c249836306d6015c04a8093028205643fa409584a20e340b2836b019209440118095069e0ddc9b68bde812b05941b5836300462fcc04a8bee82c3032403a82510046126424b849311ea241c47e81610f3a00ac40a833312020f94214890f26864d9c0c4837708990586249807511ea0944043839702ca0dac1b180750926126447e8497120e03241288159865614b42a985510a26075a064c07504a2059424980c9036605640b088f4836709440b2809309261f9c0b0c369044a1544605415982ca015c03d825f02ca015c0f141418932124c47e8a6f00ae1fba064c07504a2008c24b849305c600ac064814111ea241c18e822506660d3c1bc815912020c3c28c858f02c10506171802b0192025c0b281cb036601ec5c28141165506ce0b2802306d20c741128bbf069e0b12064c075012e059424c849311fa29bc44081b306d2032459b42e3872e094212fc1411709078e03d80971655072e04b8165027e051459b41b3812e1264249832707da2a4a03ac0972736008c0e586190a02113c171857b0c6a18c424a862d0926078c2438ac107ca18043a7872d00ea14fc55e40758926125424b8ab1004609440d98513260e0cdc03a41e38046072c171809704a2120412f81e30c320e5c17e8ba483c7186404985530a5a011c0f180fd2659072e1718251066a04a4240825f065e01ec5ba837f0396375a197c251065e059219ac25102ca12542498a83065f0d8c1b5832b97e60ddc5ef432986662a0a18ec16506c60da45f44315892a125c2498ab0861f18442a985188617186456742e3871a094212fc497092629f41998a9a844b05941b583691819076624a849315062afc48480570ff600ac44a41c58aaa04f40b5c18709bd05662788acf26da1824308818726e20cbc2af837903b1025e1368022808713bc09e402386160f640b581c5004608945768043007e2cda021c09700463034021801502b22fa4022870317ad089604b830b05c60054112825f15f10b8e0e2816b05c600fc56642e3807e0c4a0e2c023038a010c04b82e2838b07142ea8aca844b12f411242e381362b540bc807a844b0d9c1e6847882f32bb41b38af88047008c021817915ce0c3c5714179812e2be41b0807b15a9008e185816b0086026c011817907b20894021809b0a220b8c189c85d16650b8e04b801502b2097e42e8bde82f3026c12f837b071905ae0e2816595962174587415985c61bb48ae404386160f6457481c5162a0c541858097180212e424a8313166a0c745fb8179026e05940ac816b030a2ee42fd8ad9172a0304007931d00862f945ae83610de105e60bc836117ca1754992431d873a1bec39a8e9d040a2ee2189c1c506262c5218ac30b012e30040e28b1517f60c541b384790e121b9c74b8b3515d20c4e2ea803e838b0714128cae910ba2f420e2c30b0626004c1b586fd038a0c72112c85d179507161858313038a004c25c836b066a1b9c384822506520c2c18981c509720dac128832b00f62de2195c495092610d4541432995da21745eb43278932124c54a83a515250c7603d8b80862b0f541854313812e0c2c25e83d904a2305c5f98bdf16322be2112c36d08f105e603d8b7c812f025c104830b038a00041128b15097a09445f284f117fe01ec18a8047064e05e2128c36306921bb48654225812e094418e807b06c62fbc103831d00022eb45e283290616071412884bd063a0894602839d0ac21bec1d04225844a0f9c1898b3c8653094404b807b06d2302c18ec0970aa2094418e84d9098e01ec0bc836917ad0c7618e855100020c9e6d98518863b15447124251863a1544712831d0aa2000419384c709b2516c1288518864f0824587431d84122c7218acb1506d22fea0ebc1e502c210ec2f2843709a6) (q (ReplayFast.packedGroup 6 0x75a097c1cb04b900e601c80e902be044c09788ab116e08e43c9412f88ea2712089c7a5127e08e44a340cb89f6032c49f41058b7a3c946fb40d5954e08e452940afa6b6328a023c09d007b175401a82b3008e03542ea8035150a0e0c0bc810510ba164412b826b05fa04bc05782bf05ce4eb437a81f901ee4a8ca2d832509fe29440be8491007a0ebc395873f08920b444278113038637a46d38ac91a65041606a85d5006a05e402383830b2204bc0579015055a093c1378211041903562ea8035150a0e0c3378b43021204142039285008e061496f801b01aa4a8c37582bb210203847948269036e008c12c8153026a14c4106850f03e2303c72c820306d60532101ccef00f636f20f8c031051e36f20a9c1f10599035620385d5006a04240c280471686135c33785bf025e12c410882010bbe4a640a980d4805f041401741f780f6318a0f7ce5f00f507962d682e7243a090495e91cd1f5a009478b4195832a38aa0f1d1ab0cd2165c17f8643098a1a020b5c093016605aa00ec5e52219005e00e801683b3164405a41d798d221746e54043808e010a0dcc5410d1e35d20b5c16b0c3a06e430a86190a2a1bac0fb802b283e1d320c3c5ed203623920b5c6150c1a061c0b58e15030e382c28a85170c2a18341cb838d00560df40f2888c830f0ea430a860d030e186485441d1838e147a08cc11904ea14bc059411984ea4b042978537137e074408c93b283a314bc019802b0c7a3be496080b50c963e7c03992cf03a204448a88239082245fa0e8d2c11c2a14bc019802b2065010e02192c90b12428a069c0d3059223120e5c15d1f3506fe43088790f1615d443741bd81e63f920dac6690c3d06ce449840b113900de1e38963006e263a0d1c44b132a11c44bc4195a3e6064e07a8f82812f025c3378193008e16347034193812e19bc000945b09a1025e04b8f97015a13742638dca81db043c11140ad805646e400080ed015a09d4087409789ba131c8dc8e250326467c0ca89272046002c10f81fd03f6025a0cac00106820e1c02f82091dba213403d4193806631a2088c88911b204420bfc04709c1057629782750c1603de00080f709ae05fc2d68ceb04263dbc762825b02b905fe07b84d70a5e377c10992a303da50f207bc66f1ece14bc28980930cde03dc133417d94a23ca20b7c2dd274904463d887df05261f3206ecc371a5201cc6a24097a93201ea03ecd0700f50046148801100fa51e403e829103dd01f6019829104ba01f401991490022328a03ec29102fa026c17e81c70a5e147c5098ffb1cc603d406e8243022205ba008c29112460654019829104ba132404d807d0022064c0e3817f03d6025a0bfc66f1e0a16b42648e6302ba0a140bf8fa8832716b40c98024802301f4148803304ba30fc1228010832b00cc148825d0136060403e8b63032630fc2b682ba832716b433784c91e0a0a142f28fa9019a05fe0048ba880fb19bc03e82910066097426481d129962b0c0f682fd042e12da03ec033052209747a2803305220974264866f1e22039c06e8f5d02fe0744a6592f50a162b0c1ac807d0442084c6d281ed25de12dca1e81950bca07f41e58203057105fe019829104ba16b406e8a1304b200920bec29105e61d320b1ca012971055611d827080df0e1447a82f700de0acc47c406f91ea0bdc47c806f1f2e2382037c8f511f21094205880f11e20c5c03d80f30b564c5c037866f0b9a42c42b58e6528b214a40b18b5b027205542f288f507a23dfa037c8f7056623d40be87190dbe00ac3cd806f11da4c5c66d83170cca01ec87c814d27c23bfc7d588c082fb00ac3cd88f50b563d5c20b88ef1f8641cc1e8406f80f601bc379417982fe45b20b2c00105050586188934d0f5905660fe8f868197208414a892c8187191431e8093019500de235898880332d4400c80c28013000400480290cde024c9b194790a9a0e346c3812f015e056412e80370a221d520acc157040213e41bd8f3f0b5a398c9e84157871218a468140c18052402a004c093007e024c0ab90ad001200a417e900b211205849c480c10161055e0bc866f02ca05640ab85c904c242c20abc1790cde05949618eab0002055a0acc1790cde0594961817d196e3aac0ab815903461714058417d8cde05e496180290aad05e600e802702cf000412e41618cde05842e285bf10ba30fc0ab41658c8616ac1264161832615ac296924882b316b415581578cde09742e681bd1f45005e00b838882830504205842301fa1fe411689e08283050420887fe828303f43fa822d13b9044623080b08187005c0ab4023808e050408a811100463fd42cd86250185008e0a08115008e04442cd862524d619ac0b18023098e0cf40c7411181260e0c0884141808e49ac07080d902b206d40a0415981b20384023862524d605047fa80e50185050633580930ba604e42f0825d02122a1409a8262822309bc0da947d0dde3d6a086cd91046629ca07eca5b0846297a065c18709b9003600682788193003418440bb801a05f205bc00d0d51026e04d8001024502ae00080d481370c0c0d780e11e8602aa03ac59700e900be00c802e812f086c0df409591923c1203ac30100ea000406a812280eb000404a807501c2044204ac3011096048a03ac167016d00a6023835f0052032c33785c50b1a4d02014c0930a26) (ReplayFast.packedGroup 6 0x255c0c487ad0376264411c8f8d0dba1a346ba41bb8bc2145c704414385fe04c40458177089e2ad423989790312178438581431e56145c27083971c65050e2f0844f0e16050c93382b5048203942cd8f2b08a2037495080b2811705dc0988ab508e6022c4bc4189805617840c4851506de1c2c977820b0066393c76781ba831306241b74177916a04c6236871b089e22cc8ea813102520222098c59507d60eac2f081890376192c2d4823e825316e42118985230604a455a83bd1f86265431d85b31e4e152a094c5b9130a113c094809b006d04160bb8f9480230a4400880ef81c216d2055d19f1a0a4cdc082401792ae0734015801703ae058429780ab00c239cc07082752675005e098802b035e00ec1c680ef031a101c2c88017037a399a0e6c02b039a298a098c02b0262298c4ab81cd93e204e2098c0ab001200a409840ab85fa02aa0e5c093007d070e3d381c30f6d06f697e80b4825304a40de41c59cde02d20dfc0e1051106d602384e0835b06b40d587de834f1974769401380260a720d0c29f04f506262ca81b48033175400c4171924613820adc4451ca9051e18b85dc824300040e840cf845e033a078c52f1bbd0226029899281032f247c54053810222e4090899b00a6252404489970bb20b6c0d0815a8113020445c805312920474090899b05b6196404980f10f61014e4b480010112048404081470f62024c02982e5266d051e49481211336020445c8ec900da265c81d923b02190226090899b0cb2020445c8fd512b6014c16e80930f6202244b44121810222e40b886a502420bbc0a387b10312069c888898d26ca1c4c73c8d7512d1069e0b88147132e1ec40408f991171062677a92ce828f00ac930412192d2020445c812112fa11a44a4811d02e2265c0d08ef70e1e1a7c0c48f91028e3f7c4188f2112b50626090897d00564f5a090c94912d205c44cb818912b63bec3d8808111723b2423689291f1e1c348668701054e022c4c685db02420d0c4b981cd2045062604088b9023a05c44cb831705ae06243d8802b12d211b49368ec3045e0a443a6892925f207443ae418982e21a9404080f1117105c604088b901261ec493186f512b6199c0b88bf10b3638620c2c11f1c9105c64a482d7023a03c672489688117178423f82f4810305c44ad80f10136266c045892901024f2c4b4408b82e2256c0d680f10116265c04d899b0a463d844b4417180020bca078c08b01e23414930415b92d2049e235853a81e3265c4ad92cf045e00ac49480330969022e04d899b012600047f587b112b625a4045810d01024f741418010811b1024750408185aa4e7c0248fc1048e02047b592f28117024c3d881ab0136266c4b480630e2639e47f5895b27c64f2c008939f035e038404582e880c7196491a4053932e22e44ad899b13264c3c1b787b0803b01ec0c2887d10ee0714430801d00de413c757401d830a21f40e28861011a018c16c885b03d220e402981a710ee007443c8ef71dfe0b7c3c5408d80a60714430887700f63dfa029c18510fa21dc2338871089e023402981be811b061443e81270bea17fc43b80f10252113c0b8807b038a218443b8f850daa1b1436e868d00c6077c0c2887d003a21e43c5808d0a8a05ec0ad8838824f018c0e2886110ee061443e801d10f2049c3c5818905b2072c42d805303d23f8441c4189824e1e2c0c2887701e206240298877030a21f42338871089e06fa0c4c1c510c221dc0c2887d003a21e403d8f850a8a20e436a86c515ee18bc03181df0cae3e240bd815b8586444c42d412780f607144308877030a21f4233887102b63e1436d872d003a150443c4063838a069c4308877003a21e403d8063024e07c40e58f850db61cb4927886f03123e2a0f8c127038a069c4308877003a21e403d8b0310de150c0c4c5230311072e0c2887d10ee119c438844f05aa48c2093c12700f60e340eb412785be061443e81c510c221dc03d81cb05aa0b642ff885b1ce2049c16582411d19072e00e878b030a21f443c81c510c221dc03d8f850a8a06220dfc2fd2461018e0e28861003a21e40c2887d0cae014c0e580630f1606fc0f88faf031107c602981cb030a21f400e887900c606fc3c588770bfe40e40c441bf8f16071443b818510fa007443c807b10de06fc80185ff05f5072e02981c5034e218443b818510fa007443c807b039621bc2908b031dd23e2c233878b02b621c20e5c05310ee007443c8f6d10723f84031878a838b21dc00e8879030a21f432b81cb038a01bc81887130e5a3adc41c8ed31049072e43b818510fa007443c878b03963f5441c8eff206201bc976849e83970bc443b818510fa216c0e2806f07e605cc07181df0ad1071643b92ed0389056e0c2887d05b20b7442d806f01ce056a0c4cf6d107106160e5817d80020bfc2c385970cd2145416386ea82730e5c0eb401d803a19cc43b9369093e375c1588cf8803b21dc09c886101261e2c03d849f02fa3b0473886dd26d2375c22786f90b564b9400e904f01e20e94223818906860dc4437417d893e21dc09c8291265a4da209cc86110ee06140e5817d0271072e43b81c5884621ea00ec0f1003a413a0c2c07b0a9a075a0bec5ab095d04e626b866f00f6053c09c8cb710fa179442d80f105b23dfa068ccd501a1054e282827c829b15340e24135872a))))) (q (q (q (ReplayFast.packedGroup 6 0x20b443382351ad2141400e4103820600ac8e5410385be01640158103046a497a081c02b03a647a4861862f0a36148c21489e91f5a3e1c51d81df207a243a062c02b20b901660498ac514c60b7c48682dd00562264001829f0e8e1b5436280590ed2000404982df121a175464082e714723f3c0ef8f531905016604982df121a2b14015889900060a7c3a386d70e521b5436286dd0da61a8c36c869b010e016455e812d08262acc0628a1723520aac3a194d9147103160cd80eb0206107c062804f0b320fc41cc83a524822af208fc12700dd0466237846b00dd039e06193b2801b0034738882d01ce25ba040c02b095e05dc01588df27c6024c8f48813023211dc16e808103c1046e14b80d0823300ac049850501ae0782082c1691a1d039e0d2873c81b732c4a638c94814301cc8a480a081ab000482d402d87c600b2064c5cf016a087442a8088817311dc040401b821600ac790826d003609b408582bf0b9d006e203801b150a0e0c27080b505fe02244f7892725a204640264025800209740ae8024815300ac95b40a3915608a43cc404383ee010c6468c8706ce0d846448c850146318c03d8b1118464484022935d029a04f40cc861304d6359433a40a38aa20c2a04ac87307a602e43974023a7b202540008f4502e20bfc01140958aa215343358009012a03dc0f3804700bb3c8c12e40218042026c08f4021823628cc8cf8a530fe2035455593050dba1a34010888500ba05ec06d405da33e294c3f880d5023628cc55593050daa1b142ec80a9023e06a4027906b0476017417e80a30af600fc05840a381ce180a02ec11b14662aac8cf80a914a61fc406a93050daa1b14835823b00421b6434d811f009e017406280c905fa22147358125141a028c0759242819328cc98286d70e52041202eca530fe2035498286d50d8a41ac11d86d70e521764027939b089e017478a4021a33e294c3f880d5023628cc55593050daa1b1436e868d0bb202a408f804f0cca06a40d780e1029e278c5068a9b06e6169454980c90a4607740a482c303be0084a354149a60a1b7434681a9029104162278104829f3ce411d906b029305ec047411fa33e294c027811b14661fc406a890126aa1b74351811f03662aaa08fd19f14a6013c08d8a330fe2035448093550dba1a8c08e89050cd2165c0a79079089e1adc17f93188237013c8cf8a530cca1fc40d480d512f21e8473d81dd1526408c0e081a124a62214149867914190416772814e81cf14140a7404f857a221c68281491206013c5578aa708de0614556800301ce0a6c52a80e91ce1039e0c28aad283234145078185155a013c55786550292240c52a80e9020a039c92b811b235228d2073c04f155e04140a4890314aa0b740018185155a0a840748a0f0552195408f87f3033a015c0738a3505ce36ba073cf3d0dae1ca436a86c50dba1a8c16e85d90c7e039c7e784b30c0e3af486c86c11d4504160a481a31205013e0c281051e4229540748aad0292240c00182a1009e1b74346811f0fe635d40a74185829e05244818aa708da047c3f98189033a35d473c87130942018c2128667155e061444341a388ee053a0a4c1a3029229520d1caa7062e053c04d8aaf01d2068c9f141b7a97e4dda0c2cf2114a9052697682f3155a0abca0c411f8056041615e888680b3175c32d81a5023e0b742318105168a061402c81488367470c0a741a385220bcc52a81a3110e0a7c00141a385220a0a0c4d19f01d1006600c8406830b0414920842f1f9105de0d984252511033e4ab80cf1249054e015801c829f29d40a78dd714f23e5c52180930fc6257c20580f714e207749d68705229218ac1568a08829f29d403d81d7072e00ac212801c826f3d14791866f03e630fc782409f8002027c9b793eb195e07640eb80731ab5031e213805281674524737879f1e5d0276406890b100902363b7809d03ae1754203892723724ff2001c9910006105c4bd40039322000c042c423011101762bd820e800701744cc80030f5e26440d58967001a018c38787190d3e1b7c04688b72386251c8cf8959010a3cf44c58091124d02364c8805d1332259c976895913ca03840d782ed128e0b649ee8291011901764c880b312b2199c00187af00ba0b5418182ef026e22da02ec99101662564333805d018e000c3d7870b0bc2178c04d898b0ece259c0c288b681670be44b3800d0006017406381b7006a0e5c656405d9322031c2ca8485116e11fc4c5811f00ba0be40db8425105d017645b896700061ebc4ac86671c920b543b385e32802017405983a8826f251c08e8e4912cd031e04484231321021600187af12ce25644cc82dd026e047c0a790790d3a1b14380875f12e2021429c8f6d1f56077c7e84059818e3af402c4003932210940014105820a3cf20a7c087124e25644b3865b001a4cd20a1c5a7095a172c0a782ff2582505a003c007038e3efa09dc5cf011104c6a028c80825b00ac0498cec825330bc1e28dff074e4f7a073c5d9063503466cc812d01a1022e0ce805702a500de150938b064218cc3a2400d801a026c0d1800d089e00dc073808b025216649988a3682531664773408b811204a492f400d9222113c098817708e62ad44bc85e103121eb4a17808b028620b40dd82d524ce04ec3859111056a0224492823b048201b400689368377) (ReplayFast.packedGroup 6 0x3bf44ae8059006e003416f85d50ae624ac00385ef08363b0c207897f089e056c90540078b5a001c0c981250c72090c7dc81210419018e006846f00c60b747bf807b001a018c16e90310e261cb416f802b00a63bf48f480370cc61414093862f0a7d018e0298efd00260034015817480a70034009806300a60354015916480c7004c015917b00260b7c015806305ba260a031c3170026003402982df0056024c213880501ae11bc148881f1efe1dac03c8e3700c501e6006802b05be004c0298427100a40c438787290d3e1c34362846f01ae00dc33185d908323f747a88ebd1e2a00541824059801a00dc00982df00560b5417882e723d2016403c80810bb2049c6cd408180b2004c006802b018e20ca03cc02b00c7031c410405985be00ac17891e905ce0b5400680370026016449f895d0bb2049c4a6405980b2003403190310e1e1ca416a846f1efe035c17382f1006e17540158257040a44d409280cb1dca01ea031c05905be00ac17891e905ce0b5401b8013001a22a42ec811e80b30bc416a8013001a1754015826904ae09ac1028833226a106c092897f0bde461476140378026024c0014013801a0b7c2ea802b0126021c01b8eb700f20164535886911ce40c4388870d0d861b140318013144a0b9c0f48049224e08ec12081c104ee280a009c1730d9a004c07140639d6e00ac04982910582223c2d68007032604947de823b1fba289202cc08100f2003404980371d6e1d8c16f802b23d2175402c84a11d861c343628062810301e401b8eb705be024c46d91bf1f59018e75b802b01260a44160888f053e16b400388171142064c0928fbd0476045a02cc079001a0b7c0158093018601e401b8eb701260b7c2278063001a0164213840f0836245c027859907d601ec08d846b1575018e03c800d012600dc75b876305be00ac8f48081089e1d8404888db063e413c06886dd084e103c48b87150b320fac08d8abb00c629fa040c0c51ce101e601b838d204601e475b800d05be02e4067833101020f4406883a507f9033e05c8037071a408c0e08079001a024c75b876305be00ac8f4838b09421c4435581da817300dc1c685391f5a01e400680931d6e1d8c16f802b23d2033c1c584a10e261cb42a080b90a0a03aa067c29f0b8e288205dd1ff14d901e611a80790173003401b8eb7020501e611a80bb05be00ac01b8eb723d2003403c807b07161414892862f0a363c7c0ac8fad0172054203cc23505be00ac01b8eb723d201e4006807b07161414892862f0a363c7c7d682231f0e048406940bb8846003201bc00d05be00ac04980bb0cc6033c07380d523d2046411a814706621b6c3968917084e00dc2a081a70bf2211208cc663005647a41c584a10e261cb408e8119045645ca08cc1190056047421389c10a463d84525411994da069c4e140e7819e02ec00682df00560a4482d80e7071600ac16f800d0176033c148905b01ce47a433184a10e261cb408e82a50eb608ac08c411d906e069c43540e7846a0a8414f8eeb1e263dfa067c0bb001a0b7c01580e7019e08d414f811d108a05bc403411d81ce033c14f80bb046a0a4416f802b1dfa47a40068523003a413c7b08f7f0bde07942e340eb943e01bc075801c820700ac5ee40cf8206033c77e80bb001a0b7c01591e90716046629192648207039c14882df00563bf48f480bb001a22fc4e188370532267c07581e5135103ae818870f0e521a7c23780ea819f039c14882df00563bf48f480bb001a024c11581070ed619c406782992062267c387869f0e5207944d480eb85b605cc2ec811d234a12cc78a85031f26005478340e785be00ac77e91e9001a02ec33180e709421c4c3968103046a03aa081ce7101d7252c212883681cf046404980cf005647a4212886d27862112067c10708de19c2062c02b01263dfc14f88bc81870a7c68888168177175405d80b52292328a05dc09325ae024c061800d025a3bf416f85d509ba131c0ca82c10175030e09682911dfa003416f80bb884a01660158093102e228406b8868801b035416f85d50056024c02c80c5001a23945338a470a0a11dc05d829102c6030c4988e1d1971030e53388e5148e11dc65d8491091a406446f40bb8baa024c05d8001191902ee0008931191502e603c85d5197e323406182ab22d23292006c059001a265405c838d0056227481181c1034102e6006899500b200ac44e82df23d20a7c11a93c313d5003602c82df012602e445a82dd0206003472280ce801b02ec16f80b9116a040c16e800d05ce00046d7400d8176040c01580b905be22d402c9047128a40f40ef8f6d001a259205dc2df017222d408187470daa1b1436c86c30dba0b741838059045e000404982eb00f21a8c015882d05be22d406291e9027a24dc07581490476052c8238945023a3e4c05d82810a8e16640734149805620b413b8fdd038206c44a2413d81260bac16f88b5018a17542d6800703263ef4092904702aa2512081c02b018a1754049829102c616b408182eb000e064c31c81250392090c50881f51b0a4f6c073410385be02e445a805901263cf436d872d1c8a150205cc05905be00ac8f48235020604f414f881502a60b7405c413d846a35a2081c059046a0b7c01591e90a0a054c14f838d03424f0c0e09023138d031602c82df005647a40e980c50206)) (q (ReplayFast.packedGroup 6 0x1b7438a8fdb01e100de0048227045200bc01b80bd081a03c201bc227045200dc08880f10012109c0174037844e0024114802f05fe01dc32a82e7012a0bf405182d5000201cc06380370e92024c2d092eb00b501ce079800901ca03c45c380fb022a034406a805b00e6041c9e2848d1af9025e014802328a1024e2ec830d0d8a02dc10a8fce80bf2294455822d013d01764ae892b045a017a01ec93f123608b40494009801200f48cf80a8807b000402e85990012467c0748a9d007a3db4811805d0182025c6b940c183da07249ed40978012012a01ec009003600f2008c0d701ce000c0818e551cda004201ec03d227a025c0398d2b2602088a04bc03d1c7901762e7803d80124b5c00490230036025a008c09f047222aa004c0f70022030400080090a9a044c01e866f25460172089c02926c6084c9d34111807208a441b405d9e0a0172085c2910229011e0d480468027004c09c40a180260282051c0130145008600980208213004c0d641078026070a081c01302250406009818681e3004c0b0403b802600ea03bc01300ed03ae009860e814f004c05340e78026057a01fc013007d038e0098f3081bf004c30d40d980260ec206bc0131ed10356009811081a7004c3be40d180263ac2067c013180d032e00982a28193004c67140c780260eba062c0131001030e0098df6817f004c8dd40bd80262bd205cc013203502ce00987fc8163004c96740ad80261f02055c013270102a6009892680cb004c03240a580261e8a04fc0130f25027600987a6812b004c3e7409380261e92043c0130f29020e00987c48103004c3db407f80261efa03ec0130fb901e600987ac80e3004c3c1406380261e12030c0130f85017e00987b280b7004c3e4404780261e7201cc0130f1100c600987da805f004c3ef401b80260e4a00cc0130fa9005600987e0801700cc00585910baa0054000937720ea006442e8a8502ca00bc27092fd1a9a42ec0a0801a805f101c2c885d5012e2d44023401b8002175400c8a850b22496442e801520ea4bf485d83531b6100662c880b5002a000483a800b02f2175442592850032389c00d88c500e217ac86a8927096e00a483b852a803717549428591016a00041dc80891c160c648b140198baa02fa00ac0150b22354413585cf012e081402340158002081c0059377002a006413585910baa006c3b781f90191006e0059377002a00642c886f51a9a164405a8089084608f200cc5910baa217427092fd150a1dbc6a690bb028100562c88257109209ac00585d51a6e005442e84e125fa2a141c180190ede07e4103853d21760b4400d845914a2351a00dcd8d257614246dc40159b6e006c00a8d34803734d46bc8ded1d6a36a2005c269005e1754942826d003600fc00591b9036a42f409a402f8baa2a1494280e504da006c01f800b007a4bf485d818e803709b4017801b0046016a017c0e504da042c83a810901c2175401f802f0b22096414380d9250a00c4542818d007202b4014803d1552083497e9351260642ec099848b012900e62ea80b50b9e09fc7058cf7118a022435a9487028a04cc2be848b1cb9002e2c880b5168627bc09d40079936017c29e8001190232540038c6500c21d2c96b80610002002c03889bf1a92018c97791ab0072130c4654039988a00042419025043e088c84e81fb03be040409892f301be00e2031c0012346120c3a6406180020c8c963818103063d1c8d18b97051a088c62280aa80bf0004640805f000209746328029193a32547a28009056e309202fc00325ae3112029c029087d012e00383968083326c42e8e26804b0a0c441401f871a004600880530126007a008c0250022017c04f8093008207ec00080630162097426485490a5e15dc7318f4b01e2062c0c89396804b027c0128093013e012c00fc3ad0023017c04f8093008200040eb807b00f200a49d580610126004412e832d0992007c83181d480f30b8401940638396014a02fc09f040a0102029c09f008300a40208053000209747d4813680b30274a50827280a700040ae40418082217401481d700fa01640298257041a41541248c3f217a143a02cc0330052065c29680a880a7075c9ec804b041e00a403e81ef26fe012e014800103ae3ea40ae826d04d60834012803304b601f40bc82cf20a9009601493ab04b6009201bc5d9168100d681380e510ba0452015c46f0a9d00a601b852d005600d41c4808300fe00040db80350052092c2a980370a5a00ac1c481910a2602f4446403589e2092c2a9802b012600dc02580350a5a0cf400082670aa207644c2404b805632840158551194500de1c6824a80572174289800101660972009c5d5000e0294003800100be321a006c09b11d1001e003800d0b2e166c025400d8002003400392770baa00ac04984e100261d3402f8ca306720ddc1b2810502d6116a009c09309c200ac003927724be472c09682351b6d0036003814303c60ee4003c02b05be004c0038805084a0032003c093006e24c400340378026014c77e805905be175401b88c5193500de02980131dfa018c4ae8059006e0034040808700f2041a043ce7108da25aa040c02b05220202003c00100a63bf4009806312ba0b7c01591e900b200dc00388c500f224ac0838523218602060f285ee80f307a409540078056004c031883300a6) (ReplayFast.packedGroup 5 0x31b200fc08d0037000401f80370016006c12e801f007601ec012815718d5009600d8025001605b2012c00b04ba009c097401b806e009401481050036219201fc037007e4ee40058ca0807f002c12e4037806e0004005815d000600fc8a48c66807f002c0b340378002002c12e80af195d009601b841500ca00dc0008024806f0004169402d8676000a00bc867002e239200dc15d0005001e0038c8d005a00a400d8c86805b001c64681fd18c63db40014007806e00fc00381f706c2321402f8c86800f001c64780431915001e0168007040a00da016c25d01ba00b42fd8c2303ee0d846428c63008a019402980c92722048c071405fa6b6320a01bc501167207da00ec2b321dd006603d80130032185c0be8a4d148e06ac03d801f0a5a007403790310e2639e4047806700da017c4da401d8c2e007407082b3006d017e29e80190eda3eac04b8a1f0a4a293200ec01d084a291a021c0010085017600480b080b70024075405381c23362023c50510d100f605c85ed008e040201cc03d001200e201ec17f0052012c0e740398052004a01bc025022900ae0018f6d001213847a992b48047002427040038002002c01b8023045200ac1188003229e00e40508ca280730024005860a804700ac00480390112008c8a7803c8047014c05480230072002c02d80cf00560284648405b8012022401581bf0852034a01cc053006e089c02d80ad0072008c00a403980b602b401b8227001200bc015805d004a03bc01c405d806e089c004805b005e17c402e80f10822106405e80730155017601b822700b6002405f4039885200e202dc037045600ac004914f20ea02cc06140538056002402d8053011203148a7802e80a7016c015805d00a6027401ed075007a036202ec037005608ac02e914f20ea02ca02ec0b52292016c01b8009015a00a483b80f1017e3fe420680bc80b700dc18b822700a602a201bc009006e0184211807e806f00dc004805b00ba1bd421184251085017602d80090846043202dc037001203c44f486f5085220fa01bc03700b6279c03f405b8012030c01b805b00ba08dc053884080bb016c0318009084e030a02dcd05015100f621380de806f00f4492402b806e00ac4928037007b0024042402b806e00ac11880030012022401e86f500b500f6178802b001200dc044822d1046109c078402b801200dc04482d505e20bf417382ff00be027401e805d0cc2176403c802b00ee109c038402b833e198436a8749005647ba03bc00901121b140498fdd0b3e168411d918d014900de1788009006e043402dc42301e100de01b82ff05fa00240438081010601841508747033e))) (q (q (ReplayFast.packedGroup 4 0xcc20f802100720bf42cc804301b500be07a80f91ed60262002c005239500360218cae800b00bc0338165007a00d402e8a65009600343b888e90cc639ec5308de30d1639f486087311ba201ac03480550c5e10c4219800506960e6c74186e31e1500d6211805700c20aa4208841d01fa00d452940618076071403340578846019c0b2803d005e01840238e7b149e2a6402b89bc805f00bc211803080db006428281b880cf255c211805d0055019660488ba80af010c81f400d801a29b4017804b00ae23a403289c11fb20062032c00d14da00bc025805711d200640458091144d015e0068a6d14ca012c01c8019017611ac02b84810086394202bc04b003200bc0068a6d14ca04249e087130e5a40b44e0846b0176295c8898a270bb20f640ff400d801a00640328a5700ba2994232802f00ae39f40254065807211fc9dd401f80123b1c001401d8a0a009200dd32f003e0072008c01b0021013e00d804e8043006c010405b8036016a031c01b111d017600d805c80c3006c32f405f803619d2029c01b00f9012e00d8a68808f006c5314045803621a2021c01b009500fe6f685fb008100ee00d84e0805b328c0168c6a806f006c023886c8027006c00180128057006c0094029803616ba013c01b0026006c0fd802a8047006c01140258016) (ReplayFast.packedGroup 3 0xe4001810f20ea0174002866101da007c02680b500b60042007c29105061d34a29829100760a0c0198ca31e5e005417e829105061d340178017013616dc3a19019204e2e1ca45833722ae4d1402f80cd001d005e148828320b1005601d800501c200cc03180cb047231aa007c1c723160a2c1218f6b001e3fec0288201096d00160028017002a105c02740158032005c0028021003a105c52c4005800a005c00a802100ce00645ee842508d6011401b8fb6800b006c0024015802a00860be8004802b006400a8053003b001400480390039005e00280090062011c00b817d00da299a00bc00511ca01d4533801701fe)) (q (ReplayFast.packedGroup 2 0x74013800b001200ec6708dc51a6a36dc09f800f00724c541798d05004a00fc032400f827e0024007810b00b100760058009007607e400b8ca28013002400e8009001631aa00ec00b0051006e0058ca2802704a400940198092004a00bcf53002500560f68012802307ac009400d806600ac011800c8007) (q (ReplayFast.packedGroup 1 0x31ac12c8019003600b400b874303be004400a8e6f1cee003400991470005001e005801d001e00160028d0500190016004803b000a010418c8006801f) (ReplayFast.packedGroup 0 0x600ac005800104d60012001c001000e09a400580090076)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28247 : (runProg 6 (evenMask 217) (s28247,get4 s28247 0) p28247).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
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
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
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
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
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
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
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
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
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
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h34 h36 h44 h82 h86 h88 h90 h100 h102 h108 h112
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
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
  have u98 := (R u34 Z1712 34)
  have u35 := (R u44 (R u36 (R u34 Z1820 34) 36) 44)
  have u40 := (R u44 (R u36 (R u34 Z1829 34) 36) 44)
  have u52 := (R u44 (R u36 (R u34 Z1832 34) 36) 44)
  have u4 := (R u44 (R u36 (R u34 Z1833 34) 36) 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s28247 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4901,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u86 Z1111 86),(R Z5604 u112 112),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R Z2240 u108 108),(R Z6647 u40 40),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3198,Z7641,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z343 79),(R Z5032 u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1375,(R Z5805 u102 102),Z1375,Z1375⟩,⟨Z2381,(R Z6818 u4 4),Z2381,Z2381⟩,Z3375⟩,⟨⟨(R u44 Z581 44),(R Z5174 u112 112),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u90 Z1545 90),Z6038,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2753,Z7015,Z2753,Z2753⟩,Z3733⟩,⟨⟨(R u79 Z743 79),(R (R Z5299 u84 84) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2016,(R Z6379 u88 88),Z2016,Z2016⟩,⟨(R Z2988 u26 26),(R Z7350 u52 52),(R Z2988 u26 26),(R Z2988 u26 26)⟩,Z4733⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4925 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1179 u88 88),Z5656,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u44 Z2258 44),(R Z6718 u4 4),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3225,Z7687,Z3225,Z3225⟩⟩,⟨⟨(R Z400 u88 88),Z5055,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1412,(R Z5843 u112 112),Z1412,Z1412⟩,⟨(R Z2478 u40 40),(R (R (R Z6849 u4 4) u35 35) u40 40),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3454⟩,⟨⟨(R u15 Z634 15),(R Z5215 u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1631,Z6096,Z1631,Z1631⟩,⟨(R u63 Z2814 63),Z7076,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3813⟩,⟨⟨(R u15 Z762 15),(R Z5434 u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2107 u33 33),Z6462,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u63 Z3025 63),(R Z7490 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4769 u84 84)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4963,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1262 90),Z5707,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2339,(R Z6746 u4 4),Z2339,Z2339⟩,⟨(R u127 Z3252 127),(R (R Z7800 u40 40) u52 52),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z5093 u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1470,(R Z5865 u112 112),Z1470,Z1470⟩,⟨(R u49 Z2607 49),(R (R Z6882 u4 4) u52 52),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3561⟩,⟨⟨Z689,(R (R Z5249 u84 84) u102 102),Z689,Z689⟩,⟨Z1817,Z6168,Z1817,Z1817⟩,⟨(R (R Z2882 u40 40) u52 52),(R Z7104 u52 52),(R (R Z2882 u40 40) u52 52),(R (R Z2882 u40 40) u52 52)⟩,Z3860⟩,⟨⟨Z917,Z5462,Z917,Z917⟩,⟨Z2135,Z6520,Z2135,Z2135⟩,⟨Z3106,(R (R Z7515 u40 40) u88 88),Z3106,Z3106⟩,Z4810⟩⟩,⟨⟨⟨(R u86 Z281 86),(R Z5003 u102 102),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u90 Z1327 90),Z5745,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2357,(R (R Z6793 u4 4) u88 88),Z2357,Z2357⟩,(R u63 Z3271 63)⟩,⟨⟨(R u90 Z497 90),(R Z5139 u102 102),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5987 u4 4),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R (R (R Z2699 u84 84) u100 100) u114 114),(R (R Z6956 u52 52) u88 88),(R (R (R Z2699 u84 84) u100 100) u114 114),(R (R (R Z2699 u84 84) u100 100) u114 114)⟩,Z3620⟩,⟨⟨Z710,(R (R Z5279 u84 84) u102 102),Z710,Z710⟩,⟨(R u34 Z1930 34),Z6334,(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨(R u49 Z2920 49),(R Z7154 u40 40),(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R Z4196 u84 84)⟩,⟨⟨(R Z1044 u22 22),Z5497,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u34 Z2154 34),(R Z6596 u35 35),(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨(R u127 Z3153 127),(R (R Z7554 u52 52) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4908,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 (R u82 Z1121 82) 86),(R Z5618 u102 102),(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨(R u44 Z2246 44),(R Z6690 u52 52),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3208,(R Z7656 u35 35),Z3208,Z3208⟩⟩,⟨⟨(R (R Z375 u4 4) u40 40),Z5040,(R (R Z375 u4 4) u40 40),(R (R Z375 u4 4) u40 40)⟩,⟨Z1389,(R (R Z5812 u102 102) u112 112),Z1389,Z1389⟩,⟨(R (R Z2396 u102 102) u112 112),(R Z6825 u4 4),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,Z3392⟩,⟨⟨Z602,(R Z5183 u112 112),Z602,Z602⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6050,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2776 u22 22),Z7026,(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3746⟩,⟨⟨(R u79 Z747 79),(R (R Z5303 u84 84) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2029,(R (R Z6390 u52 52) u88 88),Z2029,Z2029⟩,⟨Z2992,Z7393,Z2992,Z2992⟩,Z4740⟩⟩,⟨⟨⟨Z139,(R Z4930 u84 84),Z139,Z139⟩,⟨Z1188,Z5662,Z1188,Z1188⟩,⟨(R u44 (R u36 Z2262 36) 44),(R (R Z6724 u4 4) u40 40),(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨Z3229,(R Z7705 u40 40),Z3229,Z3229⟩⟩,⟨⟨(R Z404 u88 88),(R Z5061 u84 84),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u90 Z1423 90),(R Z5848 u112 112),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u49 (R Z2524 u33 33) 49),(R Z6861 u4 4),(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,Z3465⟩,⟨⟨(R u79 Z648 79),(R Z5220 u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1656 u88 88),(R Z6114 u88 88),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u127 Z2834 127),(R Z7083 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3823⟩,⟨⟨(R u15 Z766 15),Z5443,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2113,Z6480,Z2113,Z2113⟩,⟨(R u127 Z3049 127),(R (R Z7498 u52 52) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R (R Z4775 u84 84) u102 102)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4980,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 Z1268 90),(R Z5722 u102 102),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2344,(R Z6775 u4 4),Z2344,Z2344⟩,⟨(R u127 Z3256 127),Z7813,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z472,Z5100,Z472,Z472⟩,⟨Z1493,Z5891,Z1493,Z1493⟩,⟨(R u113 Z2624 113),Z6888,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3593⟩,⟨⟨Z694,(R Z5256 u84 84),Z694,Z694⟩,⟨(R Z1893 u33 33),Z6246,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨Z2886,Z7114,Z2886,Z2886⟩,Z3873⟩,⟨⟨Z961,(R Z5478 u102 102),Z961,Z961⟩,⟨(R u44 Z2140 44),Z6530,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R Z3118 u108 108),(R Z7521 u88 88),(R Z3118 u108 108),(R Z3118 u108 108)⟩,Z4827⟩⟩,⟨⟨⟨(R u15 Z302 15),Z5009,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u90 (R u82 Z1331 82) 90),Z5750,(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨Z2361,(R (R (R Z6799 u4 4) u40 40) u88 88),Z2361,Z2361⟩,(R u127 Z3291 127)⟩,⟨⟨(R Z507 u66 66),Z5146,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u90 Z1532 90),(R (R Z6003 u4 4) u40 40),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2707 49),Z6974,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3639⟩,⟨⟨Z715,(R (R Z5283 u84 84) u102 102),Z715,Z715⟩,⟨(R u34 Z1942 34),Z6346,(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨(R u113 Z2943 113),(R Z7160 u52 52),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z4328⟩,⟨⟨(R u86 Z1051 86),(R Z5504 u112 112),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2172,Z6615,Z2172,Z2172⟩,⟨(R u127 Z3164 127),(R Z7563 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4873 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4914,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1130,Z5636,Z1130,Z1130⟩,⟨(R u44 (R u36 Z2250 36) 44),Z6698,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨Z3214,Z7665,Z3214,Z3214⟩⟩,⟨⟨(R (R Z379 u4 4) u40 40),Z5045,(R (R Z379 u4 4) u40 40),(R (R Z379 u4 4) u40 40)⟩,⟨Z1394,(R Z5816 u102 102),Z1394,Z1394⟩,⟨(R (R Z2400 u102 102) u112 112),(R (R Z6830 u4 4) u35 35),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,Z3412⟩,⟨⟨(R Z613 u108 108),(R Z5189 u112 112),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6068 u35 35),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2781,Z7036,Z2781,Z2781⟩,Z3760⟩,⟨⟨(R u79 Z751 79),(R (R Z5307 u84 84) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z2079 u100 100) u102 102),Z6402,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u90 Z2998 90),(R (R Z7404 u40 40) u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z4749⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u84 84) u100 100),(R Z4935 u84 84),(R (R (R Z190 u66 66) u84 84) u100 100),(R (R (R Z190 u66 66) u84 84) u100 100)⟩,⟨Z1192,(R Z5679 u102 102),Z1192,Z1192⟩,⟨Z2318,(R Z6729 u4 4),Z2318,Z2318⟩,⟨(R u63 Z3239 63),(R Z7714 u40 40),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z5067 u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1433 90),(R Z5853 u112 112),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u113 Z2534 113),(R (R Z6867 u4 4) u40 40),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3522⟩,⟨⟨(R u79 Z659 79),(R (R Z5238 u84 84) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6126,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2846 127),(R (R Z7088 u40 40) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3831⟩,⟨⟨(R u79 Z786 79),Z5452,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2121,Z6490,Z2121,Z2121⟩,⟨(R u127 Z3057 127),(R (R Z7503 u35 35) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4782 u84 84)⟩⟩,⟨⟨⟨Z244,(R Z4987 u112 112),Z244,Z244⟩,⟨(R u90 (R u82 Z1316 82) 90),Z5732,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2349,(R Z6782 u4 4),Z2349,Z2349⟩,⟨(R u127 Z3261 127),(R Z7828 u40 40),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z483 u26 26),(R Z5123 u112 112),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1497,(R Z5970 u4 4),Z1497,Z1497⟩,⟨(R u113 Z2635 113),Z6899,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3601⟩,⟨⟨Z702,(R Z5261 u84 84),Z702,Z702⟩,⟨Z1912,Z6290,Z1912,Z1912⟩,⟨Z2897,Z7127,Z2897,Z2897⟩,Z3879⟩,⟨⟨(R (R Z965 u81 81) u84 84),Z5486,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z2146,(R (R Z6575 u35 35) u40 40),Z2146,Z2146⟩,⟨(R Z3122 u108 108),(R Z7542 u88 88),(R Z3122 u108 108),(R Z3122 u108 108)⟩,(R Z4840 u102 102)⟩⟩,⟨⟨⟨(R u15 Z317 15),(R Z5022 u102 102),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1343,(R Z5796 u102 102),Z1343,Z1343⟩,⟨Z2365,(R Z6807 u4 4),Z2365,Z2365⟩,(R u127 Z3297 127)⟩,⟨⟨(R u79 Z544 79),(R Z5159 u102 102),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u90 (R u86 Z1537 86) 90),(R (R Z6018 u4 4) u52 52),(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u113 Z2732 113),(R Z6985 u40 40),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3668⟩,⟨⟨Z721,(R Z5289 u84 84),Z721,Z721⟩,⟨(R (R Z1999 u35 35) u40 40),(R Z6359 u88 88),(R (R Z1999 u35 35) u40 40),(R (R Z1999 u35 35) u40 40)⟩,⟨(R u113 Z2953 113),(R Z7171 u52 52),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4545⟩,⟨⟨(R u86 Z1058 86),Z5508,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R (R Z2186 u98 98) u108 108),Z6622,(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨Z3177,(R Z7603 u35 35),Z3177,Z3177⟩,(R Z4885 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4919,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1154,(R Z5648 u112 112),Z1154,Z1154⟩,⟨(R u44 Z2254 44),(R Z6706 u52 52),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3220,Z7677,Z3220,Z3220⟩⟩,⟨⟨Z390,(R Z5051 u112 112),Z390,Z390⟩,⟨Z1402,(R Z5834 u112 112),Z1402,Z1402⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6835 u4 4),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3420⟩,⟨⟨(R Z617 u108 108),(R Z5209 u84 84),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1617,Z6088,Z1617,Z1617⟩,⟨(R (R Z2800 u102 102) u114 114),Z7069,(R (R Z2800 u102 102) u114 114),(R (R Z2800 u102 102) u114 114)⟩,Z3764⟩,⟨⟨(R u79 Z757 79),(R Z5311 u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2083,(R Z6438 u52 52),Z2083,Z2083⟩,⟨(R u90 Z3007 90),(R Z7470 u40 40),(R u90 Z3007 90),(R u90 Z3007 90)⟩,Z4757⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4957 u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1202,(R Z5702 u112 112),Z1202,Z1202⟩,⟨Z2328,(R Z6737 u4 4),Z2328,Z2328⟩,⟨(R u127 Z3248 127),(R Z7731 u52 52),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z5071 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1447,Z5860,Z1447,Z1447⟩,⟨(R u49 Z2546 49),(R (R Z6878 u4 4) u52 52),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3542⟩,⟨⟨Z676,(R Z5244 u84 84),Z676,Z676⟩,⟨(R Z1812 u100 100),Z6156,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u127 Z2852 127),Z7099,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3847⟩,⟨⟨(R u79 Z792 79),Z5458,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2130,(R Z6507 u40 40),Z2130,Z2130⟩,⟨Z3071,(R Z7510 u88 88),Z3071,Z3071⟩,(R Z4804 u102 102)⟩⟩,⟨⟨⟨(R Z270 u22 22),Z4991,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z5737,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2353,(R Z6787 u4 4),Z2353,Z2353⟩,⟨(R u63 Z3267 63),Z7842,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u90 Z488 90),Z5131,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1504,(R Z5982 u4 4),Z1504,Z1504⟩,⟨(R (R Z2694 u100 100) u114 114),(R Z6948 u88 88),(R (R Z2694 u100 100) u114 114),(R (R Z2694 u100 100) u114 114)⟩,Z3616⟩,⟨⟨Z706,(R Z5265 u84 84),Z706,Z706⟩,⟨(R Z1920 u102 102),Z6306,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2908 u88 88),(R Z7149 u52 52),(R Z2908 u88 88),(R Z2908 u88 88)⟩,Z3885⟩,⟨⟨Z975,Z5492,Z975,Z975⟩,⟨(R u44 (R u34 Z2150 34) 44),(R (R Z6590 u35 35) u52 52),(R u44 (R u34 Z2150 34) 44),(R u44 (R u34 Z2150 34) 44)⟩,⟨(R u63 Z3128 63),(R (R (R Z7549 u40 40) u52 52) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4853⟩⟩,⟨⟨⟨(R u79 Z334 79),(R Z5026 u102 102),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1364,(R Z5800 u102 102),Z1364,Z1364⟩,⟨Z2369,(R Z6814 u4 4),Z2369,Z2369⟩,Z3321⟩,⟨⟨(R u79 Z555 79),(R Z5163 u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u86 Z1541 86),(R Z6023 u4 4),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2743 113),(R Z7009 u40 40),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3686⟩,⟨⟨(R u15 Z728 15),(R (R Z5294 u84 84) u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2006,(R Z6371 u88 88),Z2006,Z2006⟩,⟨Z2961,(R (R Z7317 u52 52) u88 88),Z2961,Z2961⟩,Z4668⟩,⟨⟨(R u86 (R u82 Z1107 82) 86),Z5596,(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z2229,(R Z6638 u40 40),Z2229,Z2229⟩,⟨Z3194,(R Z7636 u40 40),Z3194,Z3194⟩,Z4892⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4902,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u86 Z1112 86),Z5605,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2241,Z6660,Z2241,Z2241⟩,⟨Z3199,Z7642,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z344 79),Z5036,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1376,(R (R Z5807 u102 102) u112 112),Z1376,Z1376⟩,⟨Z2384,(R (R Z6820 u4 4) u35 35),Z2384,Z2384⟩,Z3376⟩,⟨⟨(R Z586 u4 4),Z5175,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u86 Z1546 86),Z6042,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2764,(R Z7018 u40 40),Z2764,Z2764⟩,Z3735⟩,⟨⟨(R u79 Z744 79),(R Z5300 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2025,(R Z6386 u88 88),Z2025,Z2025⟩,⟨(R Z2989 u26 26),(R (R Z7367 u35 35) u52 52),(R Z2989 u26 26),(R Z2989 u26 26)⟩,(R Z4734 u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4926 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1180 u88 88),(R Z5659 u112 112),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 (R u36 Z2259 36) 44),(R Z6719 u4 4),(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨Z3226,(R (R Z7698 u35 35) u40 40),Z3226,Z3226⟩⟩,⟨⟨Z401,Z5056,Z401,Z401⟩,⟨Z1413,Z5844,Z1413,Z1413⟩,⟨(R u49 Z2510 49),(R (R (R Z6853 u4 4) u35 35) u52 52),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3456⟩,⟨⟨(R u79 Z645 79),(R Z5216 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1653 u88 88),Z6098,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u63 Z2815 63),Z7078,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3814⟩,⟨⟨(R u15 Z763 15),Z5436,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2108 u33 33),(R Z6466 u40 40),(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R u63 Z3036 63),(R Z7493 u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩,(R Z4771 u84 84)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4964,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1264 90),(R Z5718 u102 102),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2340,(R Z6747 u4 4),Z2340,Z2340⟩,⟨(R u127 Z3253 127),(R Z7801 u40 40),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z455,Z5095,Z455,Z455⟩,⟨Z1471,(R Z5869 u112 112),Z1471,Z1471⟩,⟨(R u113 Z2621 113),(R Z6883 u4 4),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3575⟩,⟨⟨Z690,(R Z5251 u84 84),Z690,Z690⟩,⟨Z1871,Z6234,Z1871,Z1871⟩,⟨(R Z2883 u40 40),Z7107,(R Z2883 u40 40),(R Z2883 u40 40)⟩,Z3861⟩,⟨⟨Z922,Z5463,Z922,Z922⟩,⟨Z2136,(R Z6522 u52 52),Z2136,Z2136⟩,⟨Z3108,(R Z7518 u88 88),Z3108,Z3108⟩,Z4811⟩⟩,⟨⟨⟨(R u86 Z287 86),Z5005,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R Z5747 u112 112),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2358,(R (R Z6794 u4 4) u88 88),Z2358,Z2358⟩,(R u63 Z3272 63)⟩,⟨⟨Z498,Z5141,Z498,Z498⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R Z5995 u4 4) u35 35),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2700,(R Z6957 u88 88),Z2700,Z2700⟩,Z3632⟩,⟨⟨Z711,(R (R Z5280 u84 84) u102 102),Z711,Z711⟩,⟨(R u34 Z1931 34),Z6336,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R u49 Z2921 49),(R (R Z7155 u40 40) u52 52),(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R Z4212 u84 84)⟩,⟨⟨(R Z1045 u22 22),(R Z5499 u112 112),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u34 Z2156 34),(R Z6599 u35 35),(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨(R u127 Z3154 127),(R Z7556 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4869 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4909,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u86 Z1122 86),(R Z5623 u102 102),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u44 (R u36 Z2247 36) 44),(R Z6691 u52 52),(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨Z3209,(R (R Z7657 u35 35) u52 52),Z3209,Z3209⟩⟩,⟨⟨(R (R Z376 u4 4) u40 40),Z5041,(R (R Z376 u4 4) u40 40),(R (R Z376 u4 4) u40 40)⟩,⟨Z1390,(R (R Z5813 u102 102) u112 112),Z1390,Z1390⟩,⟨(R Z2397 u112 112),(R (R Z6826 u4 4) u52 52),(R Z2397 u112 112),(R Z2397 u112 112)⟩,Z3395⟩,⟨⟨Z605,Z5186,Z605,Z605⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6054,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2777 u22 22),(R Z7031 u52 52),(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3756⟩,⟨⟨(R u79 Z748 79),(R Z5304 u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2066,(R (R Z6391 u52 52) u88 88),Z2066,Z2066⟩,⟨Z2994,(R Z7396 u52 52),Z2994,Z2994⟩,(R Z4742 u102 102)⟩⟩,⟨⟨⟨Z172,(R Z4931 u84 84),Z172,Z172⟩,⟨Z1189,(R (R Z5676 u102 102) u112 112),Z1189,Z1189⟩,⟨(R u44 Z2265 44),(R Z6725 u4 4),(R u44 Z2265 44),(R u44 Z2265 44)⟩,⟨(R u63 Z3234 63),Z7708,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z405 u88 88),(R Z5062 u84 84),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u90 Z1424 90),(R Z5849 u112 112),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2530 113),(R Z6862 u4 4),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3510⟩,⟨⟨(R u79 Z656 79),(R Z5221 u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1657 u88 88),(R Z6115 u88 88),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u127 Z2837 127),(R Z7084 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3826⟩,⟨⟨(R u15 Z767 15),(R Z5445 u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2115,(R Z6482 u52 52),Z2115,Z2115⟩,⟨(R u127 Z3050 127),(R Z7499 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4777 u84 84)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4982 u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1277,(R Z5723 u102 102),Z1277,Z1277⟩,⟨Z2345,(R (R Z6776 u4 4) u52 52),Z2345,Z2345⟩,⟨(R u127 Z3257 127),(R Z7815 u52 52),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z480 u26 26),Z5101,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1494,(R Z5955 u4 4),Z1494,Z1494⟩,⟨(R u113 Z2632 113),Z6893,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3595⟩,⟨⟨Z695,(R Z5257 u84 84),Z695,Z695⟩,⟨(R Z1894 u33 33),Z6250,(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨Z2888,(R Z7115 u52 52),Z2888,Z2888⟩,Z3874⟩,⟨⟨Z962,(R Z5479 u102 102),Z962,Z962⟩,⟨(R u34 Z2141 34),(R Z6571 u35 35),(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨Z3119,(R (R (R Z7532 u35 35) u40 40) u88 88),Z3119,Z3119⟩,(R Z4829 u102 102)⟩⟩,⟨⟨⟨(R u15 Z305 15),Z5010,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u90 (R u82 Z1332 82) 90),Z5751,(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨Z2362,(R (R (R Z6803 u4 4) u52 52) u88 88),Z2362,Z2362⟩,(R u127 Z3292 127)⟩,⟨⟨(R u15 Z518 15),Z5147,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u90 Z1533 90),(R Z6007 u4 4),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2719 49),(R Z6975 u40 40),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3641⟩,⟨⟨Z717,(R (R Z5284 u84 84) u102 102),Z717,Z717⟩,⟨(R u34 Z1943 34),(R Z6350 u88 88),(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨(R u113 Z2946 113),Z7162,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z4360⟩,⟨⟨(R u86 Z1052 86),(R Z5505 u112 112),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R (R Z2183 u98 98) u108 108),Z6616,(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨(R u127 Z3165 127),(R (R Z7564 u52 52) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R Z4874 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z4915,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1132,(R Z5639 u112 112),Z1132,Z1132⟩,⟨(R u44 (R u36 Z2251 36) 44),Z6700,(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨Z3215,(R Z7669 u40 40),Z3215,Z3215⟩⟩,⟨⟨Z380,Z5046,Z380,Z380⟩,⟨Z1399,(R Z5819 u112 112),Z1399,Z1399⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6831 u4 4),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3415⟩,⟨⟨(R Z614 u108 108),Z5190,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6070,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u86 Z2783 86),(R Z7054 u88 88),(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3761⟩,⟨⟨(R u79 Z752 79),(R (R Z5308 u84 84) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z2080 u102 102) u112 112),Z6406,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u90 Z3001 90),(R Z7407 u88 88),(R u90 Z3001 90),(R u90 Z3001 90)⟩,(R Z4751 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u84 84) u100 100),(R Z4936 u84 84),(R (R (R Z191 u66 66) u84 84) u100 100),(R (R (R Z191 u66 66) u84 84) u100 100)⟩,⟨Z1199,(R Z5689 u112 112),Z1199,Z1199⟩,⟨Z2319,(R Z6730 u4 4),Z2319,Z2319⟩,⟨(R u63 Z3241 63),(R (R Z7715 u40 40) u52 52),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z5068 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1436 90),(R Z5857 u112 112),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u113 Z2535 113),(R (R Z6868 u4 4) u40 40),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3524⟩,⟨⟨(R u79 Z660 79),(R Z5239 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u36 (R u34 Z1723 34) 36),(R Z6135 u35 35),(R u36 (R u34 Z1723 34) 36),(R u36 (R u34 Z1723 34) 36)⟩,⟨(R u127 Z2847 127),(R Z7091 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3832⟩,⟨⟨(R u79 Z787 79),Z5453,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2122,(R Z6498 u35 35),Z2122,Z2122⟩,⟨(R u127 Z3061 127),(R Z7504 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4783 u84 84)⟩⟩,⟨⟨⟨Z247,Z4988,Z247,Z247⟩,⟨(R u90 Z1317 90),(R Z5734 u112 112),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2350,(R (R Z6784 u4 4) u35 35),Z2350,Z2350⟩,⟨(R u127 Z3263 127),(R (R Z7831 u40 40) u52 52),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z484 u26 26),Z5125,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1499,(R (R Z5974 u4 4) u88 88),Z1499,Z1499⟩,⟨(R u113 Z2636 113),Z6900,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3613⟩,⟨⟨Z703,(R Z5262 u84 84),Z703,Z703⟩,⟨Z1917,(R Z6294 u88 88),Z1917,Z1917⟩,⟨Z2899,(R Z7143 u35 35),Z2899,Z2899⟩,Z3880⟩,⟨⟨(R (R Z966 u81 81) u84 84),Z5488,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u44 (R u34 Z2147 34) 44),(R (R Z6576 u35 35) u40 40),(R u44 (R u34 Z2147 34) 44),(R u44 (R u34 Z2147 34) 44)⟩,⟨(R Z3123 u108 108),(R Z7544 u88 88),(R Z3123 u108 108),(R Z3123 u108 108)⟩,Z4848⟩⟩,⟨⟨⟨(R u15 Z320 15),(R Z5023 u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1344,(R Z5797 u102 102),Z1344,Z1344⟩,⟨Z2366,(R Z6810 u4 4),Z2366,Z2366⟩,(R u127 Z3299 127)⟩,⟨⟨(R u79 Z545 79),(R Z5160 u102 102),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u90 Z1538 90),(R (R Z6019 u4 4) u52 52),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2733 113),Z6990,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3680⟩,⟨⟨Z722,(R Z5290 u84 84),Z722,Z722⟩,⟨(R Z2001 u40 40),(R (R Z6366 u35 35) u88 88),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2955 113),(R Z7307 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z4613 u102 102)⟩,⟨⟨(R u86 Z1059 86),Z5587,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R Z2187 u98 98),Z6623,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3182,(R Z7604 u35 35),Z3182,Z3182⟩,Z4886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4920,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1167,(R Z5649 u112 112),Z1167,Z1167⟩,⟨(R u44 Z2255 44),Z6710,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3221,Z7683,Z3221,Z3221⟩⟩,⟨⟨Z392,(R Z5052 u112 112),Z392,Z392⟩,⟨Z1403,(R Z5839 u112 112),Z1403,Z1403⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6836 u4 4) u52 52),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3434⟩,⟨⟨Z618,(R Z5210 u84 84),Z618,Z618⟩,⟨Z1628,(R Z6090 u52 52),Z1628,Z1628⟩,⟨Z2806,(R Z7073 u35 35),Z2806,Z2806⟩,Z3765⟩,⟨⟨(R u15 Z759 15),(R Z5312 u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2090,Z6442,Z2090,Z2090⟩,⟨(R u90 Z3010 90),(R (R Z7471 u40 40) u52 52),(R u90 Z3010 90),(R u90 Z3010 90)⟩,(R Z4759 u102 102)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4959,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1235,(R Z5703 u112 112),Z1235,Z1235⟩,⟨Z2329,(R Z6742 u4 4),Z2329,Z2329⟩,⟨(R u127 Z3249 127),(R (R Z7778 u35 35) u40 40),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z5072 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1452,Z5861,Z1452,Z1452⟩,⟨(R u49 (R u34 Z2547 34) 49),(R Z6879 u4 4),(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,Z3553⟩,⟨⟨Z681,(R Z5245 u84 84),Z681,Z681⟩,⟨(R Z1813 u100 100),(R Z6158 u52 52),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2855,(R Z7100 u40 40),Z2855,Z2855⟩,Z3848⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5459,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2131,Z6510,Z2131,Z2131⟩,⟨(R u44 Z3087 44),(R Z7511 u88 88),(R u44 Z3087 44),(R u44 Z3087 44)⟩,Z4806⟩⟩,⟨⟨⟨(R Z272 u22 22),(R Z4993 u102 102),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u90 (R u82 Z1323 82) 90),(R Z5739 u112 112),(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨Z2354,(R (R Z6790 u4 4) u52 52),Z2354,Z2354⟩,⟨(R u63 Z3268 63),(R Z7849 u52 52),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z489,(R Z5134 u112 112),Z489,Z489⟩,⟨Z1510,(R Z5983 u4 4),Z1510,Z1510⟩,⟨(R (R Z2695 u84 84) u114 114),(R Z6951 u88 88),(R (R Z2695 u84 84) u114 114),(R (R Z2695 u84 84) u114 114)⟩,Z3617⟩,⟨⟨Z707,(R Z5266 u84 84),Z707,Z707⟩,⟨(R Z1922 u102 102),(R Z6316 u35 35),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2909 u88 88),Z7150,(R Z2909 u88 88),(R Z2909 u88 88)⟩,Z4100⟩,⟨⟨(R (R Z995 u4 4) u52 52),Z5493,(R (R Z995 u4 4) u52 52),(R (R Z995 u4 4) u52 52)⟩,⟨(R u44 (R u34 Z2151 34) 44),(R (R Z6591 u35 35) u52 52),(R u44 (R u34 Z2151 34) 44),(R u44 (R u34 Z2151 34) 44)⟩,⟨(R u63 Z3140 63),(R (R Z7550 u40 40) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4855 u112 112)⟩⟩,⟨⟨⟨(R u79 Z335 79),(R Z5027 u102 102),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1366,(R Z5801 u102 102),Z1366,Z1366⟩,⟨Z2370,(R (R Z6815 u4 4) u52 52),Z2370,Z2370⟩,Z3324⟩,⟨⟨(R u79 Z556 79),(R Z5164 u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1542,(R Z6026 u4 4),Z1542,Z1542⟩,⟨(R u113 Z2744 113),Z7012,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3697⟩,⟨⟨(R u15 Z732 15),(R Z5295 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2007,(R (R Z6374 u40 40) u88 88),Z2007,Z2007⟩,⟨Z2965,(R Z7319 u88 88),Z2965,Z2965⟩,(R Z4680 u112 112)⟩,⟨⟨(R u86 (R u82 Z1108 82) 86),Z5597,(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨(R Z2236 u108 108),(R Z6639 u40 40),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3195,Z7637,Z3195,Z3195⟩,(R Z4894 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),(R Z4904 u84 84),(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R u86 (R u82 Z1119 82) 86),Z5606,(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨(R u44 Z2243 44),(R Z6663 u52 52),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3200,(R Z7652 u35 35),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z346 79),(R Z5038 u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1382,(R Z5810 u102 102),Z1382,Z1382⟩,⟨Z2393,(R Z6821 u4 4),Z2393,Z2393⟩,Z3378⟩,⟨⟨Z593,Z5177,Z593,Z593⟩,⟨Z1553,(R Z6046 u88 88),Z1553,Z1553⟩,⟨Z2767,(R (R Z7019 u40 40) u52 52),Z2767,Z2767⟩,Z3739⟩,⟨⟨(R u79 Z745 79),(R Z5301 u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2027,(R Z6387 u88 88),Z2027,Z2027⟩,⟨(R Z2990 u26 26),(R Z7374 u52 52),(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z4736⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4928 u84 84) u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1181,Z5660,Z1181,Z1181⟩,⟨(R u44 (R u36 Z2260 36) 44),(R Z6720 u4 4),(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨Z3227,(R Z7701 u35 35),Z3227,Z3227⟩⟩,⟨⟨(R Z402 u88 88),(R Z5058 u84 84),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1414,Z5846,Z1414,Z1414⟩,⟨(R u49 Z2511 49),(R (R Z6854 u4 4) u35 35),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3458⟩,⟨⟨(R u79 Z646 79),(R (R Z5218 u84 84) u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1654 u88 88),Z6106,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u63 Z2824 63),(R Z7079 u52 52),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3816⟩,⟨⟨(R u15 Z764 15),(R Z5439 u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2110,Z6470,Z2110,Z2110⟩,⟨(R u63 Z3037 63),(R (R Z7494 u40 40) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4772 u84 84)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4965,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1265 90),(R Z5719 u102 102),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2341,(R Z6768 u4 4),Z2341,Z2341⟩,⟨(R u127 Z3254 127),Z7807,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z459,(R Z5098 u112 112),Z459,Z459⟩,⟨Z1490,(R Z5870 u112 112),Z1490,Z1490⟩,⟨(R u113 Z2622 113),Z6886,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3589⟩,⟨⟨Z691,(R (R Z5254 u84 84) u112 112),Z691,Z691⟩,⟨Z1873,(R Z6238 u88 88),Z1873,Z1873⟩,⟨(R (R Z2884 u40 40) u52 52),(R Z7109 u35 35),(R (R Z2884 u40 40) u52 52),(R (R Z2884 u40 40) u52 52)⟩,Z3864⟩,⟨⟨Z937,(R Z5474 u102 102),Z937,Z937⟩,⟨(R u44 (R u34 Z2138 34) 44),(R Z6523 u52 52),(R u44 (R u34 Z2138 34) 44),(R u44 (R u34 Z2138 34) 44)⟩,⟨Z3112,(R (R Z7519 u52 52) u88 88),Z3112,Z3112⟩,Z4812⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u102 102),Z5006,(R (R Z295 u66 66) u102 102),(R (R Z295 u66 66) u102 102)⟩,⟨(R u90 (R u82 Z1329 82) 90),(R Z5748 u112 112),(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,⟨Z2359,(R (R Z6795 u4 4) u88 88),Z2359,Z2359⟩,(R u63 Z3273 63)⟩,⟨⟨(R u90 Z501 90),(R Z5144 u112 112),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u86 Z1528 86),(R (R Z5996 u4 4) u35 35),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u49 Z2701 49),(R Z6958 u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3635⟩,⟨⟨Z712,(R (R (R Z5281 u84 84) u102 102) u112 112),Z712,Z712⟩,⟨Z1934,(R Z6338 u52 52),Z1934,Z1934⟩,⟨(R u49 Z2932 49),(R Z7157 u40 40),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4225 u84 84)⟩,⟨⟨(R Z1046 u22 22),Z5501,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2168,(R Z6603 u40 40),Z2168,Z2168⟩,⟨(R u127 Z3162 127),(R (R Z7561 u52 52) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4871 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4910,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u86 Z1126 86) u88 88),(R Z5634 u112 112),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨(R u44 Z2248 44),Z6695,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3211,(R Z7658 u35 35),Z3211,Z3211⟩⟩,⟨⟨(R Z377 u40 40),(R Z5043 u112 112),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1392,(R Z5814 u102 102),Z1392,Z1392⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z6827 u4 4),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,Z3397⟩,⟨⟨Z608,(R Z5187 u112 112),Z608,Z608⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6058,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2778 u22 22),Z7032,(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3758⟩,⟨⟨(R u79 Z749 79),(R Z5305 u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),(R Z6394 u88 88),(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨(R u90 Z2995 90),(R Z7399 u88 88),(R u90 Z2995 90),(R u90 Z2995 90)⟩,(R Z4747 u112 112)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),(R (R Z4933 u84 84) u112 112),(R (R Z188 u66 66) u84 84),(R (R Z188 u66 66) u84 84)⟩,⟨Z1190,(R Z5677 u102 102),Z1190,Z1190⟩,⟨Z2295,(R Z6727 u4 4),Z2295,Z2295⟩,⟨(R u63 Z3235 63),(R Z7709 u52 52),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z5064 u84 84) u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1430,Z5850,Z1430,Z1430⟩,⟨(R u113 Z2531 113),(R (R Z6865 u4 4) u40 40),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3517⟩,⟨⟨(R u79 Z657 79),(R Z5235 u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6118,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z2840 127),(R (R Z7086 u35 35) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3829⟩,⟨⟨(R u15 Z768 15),Z5447,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2116,(R Z6483 u52 52),Z2116,Z2116⟩,⟨(R u127 Z3051 127),(R Z7500 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R (R Z4780 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4984,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1280,(R Z5724 u102 102),Z1280,Z1280⟩,⟨Z2347,(R (R Z6779 u4 4) u88 88),Z2347,Z2347⟩,⟨(R u127 Z3259 127),(R Z7816 u52 52),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z481,Z5116,Z481,Z481⟩,⟨Z1495,(R Z5959 u4 4),Z1495,Z1495⟩,⟨(R u113 Z2633 113),Z6895,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3596⟩,⟨⟨Z696,(R (R Z5259 u84 84) u102 102),Z696,Z696⟩,⟨(R Z1896 u33 33),Z6280,(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨Z2891,Z7117,Z2891,Z2891⟩,Z3875⟩,⟨⟨Z963,(R Z5480 u102 102),Z963,Z963⟩,⟨(R u34 Z2144 34),(R Z6572 u35 35),(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R Z3120 u108 108),(R (R (R Z7536 u35 35) u52 52) u88 88),(R Z3120 u108 108),(R Z3120 u108 108)⟩,Z4836⟩⟩,⟨⟨⟨(R u15 Z308 15),Z5011,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 (R u82 Z1334 82) 90),Z5752,(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨Z2363,(R (R Z6804 u4 4) u88 88),Z2363,Z2363⟩,(R u127 Z3294 127)⟩,⟨⟨(R u79 Z539 79),(R Z5157 u102 102),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u86 Z1534 86),(R Z6015 u4 4),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2727 113),Z6980,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3661⟩,⟨⟨Z718,(R Z5285 u84 84),Z718,Z718⟩,⟨Z1944,(R Z6354 u88 88),Z1944,Z1944⟩,⟨(R u113 Z2947 113),(R Z7167 u52 52),(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z4517 u102 102)⟩,⟨⟨(R u86 Z1053 86),Z5506,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R (R Z2184 u98 98) u108 108),(R Z6618 u52 52),(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨(R u127 Z3166 127),(R (R Z7565 u52 52) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4875 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R Z4917 u112 112),(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1133,Z5641,Z1133,Z1133⟩,⟨(R u44 Z2252 44),(R Z6702 u52 52),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3217,(R (R Z7670 u40 40) u52 52),Z3217,Z3217⟩⟩,⟨⟨Z383,(R Z5047 u112 112),Z383,Z383⟩,⟨Z1400,(R Z5824 u112 112),Z1400,Z1400⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6832 u4 4) u40 40),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3417⟩,⟨⟨(R Z615 u108 108),Z5191,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6075 u40 40),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u86 Z2788 86),Z7055,(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3762⟩,⟨⟨(R u79 Z754 79),(R (R Z5309 u84 84) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z6423 u40 40),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨Z3003,(R Z7409 u88 88),Z3003,Z3003⟩,Z4753⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u84 84) u100 100),Z4953,(R (R (R Z193 u66 66) u84 84) u100 100),(R (R (R Z193 u66 66) u84 84) u100 100)⟩,⟨Z1200,Z5690,Z1200,Z1200⟩,⟨Z2326,(R Z6735 u4 4),Z2326,Z2326⟩,⟨(R u63 Z3244 63),(R Z7727 u52 52),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z5069 u84 84) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1439,(R Z5858 u112 112),Z1439,Z1439⟩,⟨(R u113 Z2537 113),(R Z6872 u4 4),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3525⟩,⟨⟨Z669,(R Z5240 u84 84),Z669,Z669⟩,⟨(R u34 (R Z1737 u33 33) 34),(R Z6143 u40 40),(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨(R u127 Z2849 127),(R (R Z7092 u52 52) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3842⟩,⟨⟨(R u79 Z789 79),(R Z5455 u102 102),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2125,Z6502,Z2125,Z2125⟩,⟨(R u127 Z3062 127),(R Z7508 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4801⟩⟩,⟨⟨⟨Z258,Z4989,Z258,Z258⟩,⟨(R u90 Z1318 90),Z5735,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2351,(R Z6785 u4 4),Z2351,Z2351⟩,⟨(R u63 Z3265 63),Z7839,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z485 u26 26),Z5127,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1500,(R (R Z5975 u4 4) u88 88),Z1500,Z1500⟩,⟨Z2645,(R Z6929 u52 52),Z2645,Z2645⟩,Z3614⟩,⟨⟨Z704,(R Z5263 u84 84),Z704,Z704⟩,⟨(R Z1918 u102 102),Z6298,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2902,(R Z7144 u35 35),Z2902,Z2902⟩,Z3881⟩,⟨⟨(R (R Z967 u81 81) u84 84),(R Z5490 u112 112),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u44 Z2148 44),(R Z6580 u35 35),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z3124,(R Z7545 u88 88),Z3124,Z3124⟩,(R Z4850 u102 102)⟩⟩,⟨⟨⟨(R u79 Z328 79),(R Z5024 u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1345,(R (R Z5798 u102 102) u112 112),Z1345,Z1345⟩,⟨Z2367,(R (R Z6811 u4 4) u40 40),Z2367,Z2367⟩,(R Z3316 u112 112)⟩,⟨⟨(R u79 Z550 79),(R (R Z5161 u102 102) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u90 Z1539 90),(R (R Z6020 u4 4) u52 52),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2738 113),(R Z7001 u35 35),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3682⟩,⟨⟨Z723,(R Z5292 u84 84),Z723,Z723⟩,⟨(R (R Z2002 u35 35) u40 40),(R (R Z6367 u35 35) u88 88),(R (R Z2002 u35 35) u40 40),(R (R Z2002 u35 35) u40 40)⟩,⟨(R u113 Z2956 113),(R Z7308 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4652⟩,⟨⟨Z1065,(R Z5589 u102 102),Z1065,Z1065⟩,⟨(R (R Z2188 u98 98) u108 108),Z6624,(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨Z3185,(R Z7609 u52 52),Z3185,Z3185⟩,(R Z4890 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),(R Z4922 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1176 u88 88),Z5652,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u44 (R u36 Z2256 36) 44),(R Z6713 u4 4),(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨Z3223,Z7684,Z3223,Z3223⟩⟩,⟨⟨Z394,(R Z5053 u112 112),Z394,Z394⟩,⟨Z1404,Z5840,Z1404,Z1404⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6837 u4 4),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3451⟩,⟨⟨(R u15 Z621 15),(R Z5211 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1629,(R Z6091 u52 52),Z1629,Z1629⟩,⟨(R u63 Z2808 63),Z7074,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3774⟩,⟨⟨(R u15 Z760 15),Z5431,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2104 u33 33),Z6450,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R Z3012 u114 114),Z7484,(R Z3012 u114 114),(R Z3012 u114 114)⟩,(R Z4764 u112 112)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4960,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1259 u26 26),(R Z5704 u112 112),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2331,(R Z6744 u4 4),Z2331,Z2331⟩,⟨(R u127 Z3250 127),(R (R (R Z7779 u35 35) u40 40) u52 52),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u65 Z449 65),Z5090,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1464,(R Z5863 u112 112),Z1464,Z1464⟩,⟨(R u49 (R u34 Z2549 34) 49),(R Z6880 u4 4),(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,Z3557⟩,⟨⟨Z682,(R Z5246 u84 84),Z682,Z682⟩,⟨(R Z1814 u100 100),(R Z6159 u52 52),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2859,Z7101,Z2859,Z2859⟩,Z3849⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5460 u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2133,Z6518,Z2133,Z2133⟩,⟨(R Z3093 u52 52),(R (R Z7513 u35 35) u88 88),(R Z3093 u52 52),(R Z3093 u52 52)⟩,Z4807⟩⟩,⟨⟨⟨Z275,Z4999,Z275,Z275⟩,⟨(R u90 Z1324 90),Z5740,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2355,(R Z6791 u4 4),Z2355,Z2355⟩,⟨(R u63 Z3269 63),(R Z7850 u52 52),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u90 Z491 90),Z5135,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1516,(R Z5985 u4 4),Z1516,Z1516⟩,⟨(R (R (R Z2696 u84 84) u100 100) u114 114),(R (R Z6952 u40 40) u88 88),(R (R (R Z2696 u84 84) u100 100) u114 114),(R (R (R Z2696 u84 84) u100 100) u114 114)⟩,Z3618⟩,⟨⟨Z708,(R Z5267 u84 84),Z708,Z708⟩,⟨Z1923,(R Z6323 u40 40),Z1923,Z1923⟩,⟨(R Z2910 u88 88),Z7151,(R Z2910 u88 88),(R Z2910 u88 88)⟩,(R Z4108 u112 112)⟩,⟨⟨(R (R (R Z996 u4 4) u18 18) u52 52),(R Z5495 u112 112),(R (R (R Z996 u4 4) u18 18) u52 52),(R (R (R Z996 u4 4) u18 18) u52 52)⟩,⟨(R u44 Z2152 44),(R (R Z6592 u35 35) u52 52),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3151 127),(R (R Z7551 u40 40) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4856⟩⟩,⟨⟨⟨(R u79 Z340 79),(R Z5028 u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1369,(R (R Z5803 u102 102) u112 112),Z1369,Z1369⟩,⟨Z2371,(R Z6816 u4 4),Z2371,Z2371⟩,Z3326⟩,⟨⟨(R u79 Z557 79),(R Z5168 u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u90 (R u86 Z1543 86) 90),(R Z6027 u4 4),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u113 Z2745 113),(R Z7013 u52 52),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3703⟩,⟨⟨(R u15 Z741 15),(R Z5296 u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2009,(R (R Z6375 u40 40) u88 88),Z2009,Z2009⟩,⟨Z2977,Z7339,Z2977,Z2977⟩,Z4688⟩,⟨⟨(R u86 (R u82 Z1109 82) 86),(R Z5599 u102 102),(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨(R Z2237 u108 108),(R Z6640 u40 40),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3196,Z7639,Z3196,Z3196⟩,(R Z4898 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4906,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 (R u82 Z1120 82) 86),Z5607,(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨(R u44 (R u36 Z2244 36) 44),Z6672,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨Z3201,(R (R Z7653 u35 35) u40 40),Z3201,Z3201⟩⟩,⟨⟨Z353,Z5039,Z353,Z353⟩,⟨Z1388,(R (R Z5811 u102 102) u112 112),Z1388,Z1388⟩,⟨(R (R Z2395 u102 102) u112 112),(R (R Z6822 u4 4) u40 40),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,Z3380⟩,⟨⟨Z599,(R Z5179 u112 112),Z599,Z599⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6047 u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2775 u22 22),(R Z7020 u40 40),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3745⟩,⟨⟨(R u79 Z746 79),(R Z5302 u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2028,(R Z6388 u88 88),Z2028,Z2028⟩,⟨(R Z2991 u26 26),(R (R Z7380 u40 40) u52 52),(R Z2991 u26 26),(R Z2991 u26 26)⟩,Z4738⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4929 u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1187,Z5661,Z1187,Z1187⟩,⟨(R u44 Z2261 44),(R Z6723 u4 4),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3228,(R (R Z7702 u35 35) u52 52),Z3228,Z3228⟩⟩,⟨⟨(R Z403 u88 88),(R Z5060 u84 84),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u90 Z1421 90),(R Z5847 u112 112),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u49 Z2518 49),(R (R Z6860 u4 4) u52 52),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3463⟩,⟨⟨(R u79 Z647 79),(R Z5219 u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1655,Z6110,Z1655,Z1655⟩,⟨(R u63 Z2826 63),(R Z7082 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3817⟩,⟨⟨(R u15 Z765 15),Z5442,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2112,Z6478,Z2112,Z2112⟩,⟨(R u127 Z3045 127),(R Z7497 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4773 u84 84)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4979,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1267 90),(R (R Z5721 u102 102) u112 112),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2343,(R (R Z6772 u4 4) u40 40),Z2343,Z2343⟩,⟨(R u127 Z3255 127),(R Z7812 u52 52),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z470,Z5099,Z470,Z470⟩,⟨Z1491,(R Z5871 u112 112),Z1491,Z1491⟩,⟨(R u113 Z2623 113),(R Z6887 u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3591⟩,⟨⟨Z693,(R Z5255 u84 84),Z693,Z693⟩,⟨(R Z1892 u33 33),Z6242,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R (R Z2885 u40 40) u52 52),Z7112,(R (R Z2885 u40 40) u52 52),(R (R Z2885 u40 40) u52 52)⟩,Z3866⟩,⟨⟨Z960,(R (R Z5477 u102 102) u112 112),Z960,Z960⟩,⟨(R u44 Z2139 44),Z6526,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z3115,(R Z7520 u88 88),Z3115,Z3115⟩,Z4826⟩⟩,⟨⟨⟨Z300,(R Z5008 u112 112),Z300,Z300⟩,⟨(R u90 Z1330 90),(R Z5749 u112 112),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2360,(R (R (R Z6797 u4 4) u35 35) u88 88),Z2360,Z2360⟩,(R u63 Z3274 63)⟩,⟨⟨(R u90 Z504 90),Z5145,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R Z5999 u4 4),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u49 Z2706 49),(R Z6973 u35 35),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3637⟩,⟨⟨Z714,(R (R Z5282 u84 84) u102 102),Z714,Z714⟩,⟨(R u34 Z1941 34),Z6342,(R u34 Z1941 34),(R u34 Z1941 34)⟩,⟨(R u113 Z2940 113),Z7159,(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z4244 u84 84)⟩,⟨⟨(R Z1048 u22 22),(R Z5503 u112 112),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2169,(R Z6604 u40 40),Z2169,Z2169⟩,⟨(R u127 Z3163 127),(R Z7562 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R (R Z4872 u102 102) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R Z4912 u102 102),(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z1129,Z5635,Z1129,Z1129⟩,⟨(R u44 Z2249 44),Z6696,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3212,(R Z7660 u40 40),Z3212,Z3212⟩⟩,⟨⟨(R (R Z378 u4 4) u40 40),Z5044,(R (R Z378 u4 4) u40 40),(R (R Z378 u4 4) u40 40)⟩,⟨Z1393,(R Z5815 u102 102),Z1393,Z1393⟩,⟨(R Z2399 u102 102),(R Z6828 u4 4),(R Z2399 u102 102),(R Z2399 u102 102)⟩,Z3399⟩,⟨⟨Z612,(R Z5188 u112 112),Z612,Z612⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6067 u35 35),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2779 u22 22),(R Z7034 u52 52),(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3759⟩,⟨⟨(R u79 Z750 79),(R Z5306 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),(R Z6398 u88 88),(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨Z2997,(R Z7403 u88 88),Z2997,Z2997⟩,Z4748⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),(R Z4934 u84 84),(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨Z1191,(R Z5678 u102 102),Z1191,Z1191⟩,⟨Z2300,(R (R Z6728 u4 4) u52 52),Z2300,Z2300⟩,⟨(R u63 Z3238 63),Z7710,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z5066 u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1432 90),Z5851,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u113 Z2532 113),(R (R (R Z6866 u4 4) u40 40) u52 52),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3521⟩,⟨⟨(R u79 Z658 79),(R Z5236 u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6122,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2841 127),(R Z7087 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3830⟩,⟨⟨(R u79 Z785 79),Z5451,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2119,Z6486,Z2119,Z2119⟩,⟨(R u127 Z3056 127),(R Z7501 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4781 u84 84)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4985,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1287 u81 81),(R Z5728 u112 112),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2348,(R Z6780 u4 4),Z2348,Z2348⟩,⟨(R u127 Z3260 127),Z7817,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z482 u26 26),(R Z5118 u102 102),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1496,(R Z5966 u4 4),Z1496,Z1496⟩,⟨(R u113 Z2634 113),Z6897,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3598⟩,⟨⟨Z697,(R Z5260 u84 84),Z697,Z697⟩,⟨Z1911,Z6286,Z1911,Z1911⟩,⟨Z2896,(R Z7119 u35 35),Z2896,Z2896⟩,Z3877⟩,⟨⟨(R (R Z964 u81 81) u84 84),(R Z5484 u112 112),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u34 Z2145 34),(R (R Z6574 u35 35) u40 40),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R Z3121 u108 108),(R (R Z7539 u40 40) u88 88),(R Z3121 u108 108),(R Z3121 u108 108)⟩,Z4838⟩⟩,⟨⟨⟨(R u15 Z309 15),(R Z5021 u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1337 90),(R (R Z5792 u102 102) u112 112),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2364,(R (R Z6805 u4 4) u88 88),Z2364,Z2364⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 Z543 79),(R Z5158 u102 102),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u86 Z1535 86),(R Z6016 u4 4),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2731 113),Z6984,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3665⟩,⟨⟨Z720,(R (R Z5288 u84 84) u112 112),Z720,Z720⟩,⟨Z1977,(R Z6358 u88 88),Z1977,Z1977⟩,⟨(R u113 Z2952 113),Z7169,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z4544⟩,⟨⟨(R u86 Z1057 86),Z5507,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2185 u108 108),(R Z6619 u52 52),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3175,(R Z7566 u88 88),Z3175,Z3175⟩,(R Z4879 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4918,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1141,(R Z5647 u112 112),Z1141,Z1141⟩,⟨(R u44 (R u36 Z2253 36) 44),(R Z6703 u52 52),(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨Z3219,(R Z7671 u40 40),Z3219,Z3219⟩⟩,⟨⟨Z386,Z5050,Z386,Z386⟩,⟨Z1401,(R Z5828 u112 112),Z1401,Z1401⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6833 u4 4),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3418⟩,⟨⟨(R Z616 u108 108),Z5192,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1606,Z6078,Z1606,Z1606⟩,⟨(R u86 Z2794 86),(R Z7065 u52 52),(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3763⟩,⟨⟨(R u79 Z755 79),(R Z5310 u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),Z6436,(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨(R u90 Z3004 90),(R Z7465 u52 52),(R u90 Z3004 90),(R u90 Z3004 90)⟩,Z4756⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4955,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1201,Z5692,Z1201,Z1201⟩,⟨Z2327,(R Z6736 u4 4),Z2327,Z2327⟩,⟨(R u63 Z3247 63),Z7728,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z5070 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1445 u84 84),(R Z5859 u112 112),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),(R Z6873 u4 4),(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,Z3536⟩,⟨⟨Z671,(R (R Z5243 u84 84) u112 112),Z671,Z671⟩,⟨Z1808,Z6155,Z1808,Z1808⟩,⟨(R u127 Z2850 127),(R Z7094 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3845⟩,⟨⟨(R u79 Z790 79),Z5457,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2128,(R Z6506 u40 40),Z2128,Z2128⟩,⟨(R u127 Z3063 127),(R (R Z7509 u52 52) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4802⟩⟩,⟨⟨⟨Z262,Z4990,Z262,Z262⟩,⟨(R u90 (R u82 Z1319 82) 90),Z5736,(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨Z2352,(R (R Z6786 u4 4) u40 40),Z2352,Z2352⟩,⟨(R u63 Z3266 63),(R Z7841 u52 52),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z486,(R Z5129 u102 102),Z486,Z486⟩,⟨Z1503,(R Z5978 u4 4),Z1503,Z1503⟩,⟨Z2678,(R Z6947 u88 88),Z2678,Z2678⟩,Z3615⟩,⟨⟨Z705,(R (R Z5264 u84 84) u112 112),Z705,Z705⟩,⟨(R Z1919 u102 102),Z6302,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2907 u88 88),Z7146,(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3882⟩,⟨⟨(R Z969 u81 81),Z5491,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u44 Z2149 44),(R Z6587 u35 35),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u63 Z3127 63),(R (R Z7548 u40 40) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4852⟩⟩,⟨⟨⟨(R u79 Z331 79),(R (R Z5025 u102 102) u112 112),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1362,(R Z5799 u102 102),Z1362,Z1362⟩,⟨Z2368,(R Z6812 u4 4),Z2368,Z2368⟩,Z3317⟩,⟨⟨(R u79 Z551 79),(R Z5162 u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u86 Z1540 86),(R Z6022 u4 4),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2739 113),(R (R Z7006 u35 35) u52 52),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3684⟩,⟨⟨(R u15 Z726 15),(R Z5293 u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2004,(R Z6370 u88 88),Z2004,Z2004⟩,⟨(R u113 Z2958 113),(R (R Z7313 u40 40) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4660 u112 112)⟩,⟨⟨(R Z1075 u81 81),Z5595,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2189,(R Z6631 u40 40),Z2189,Z2189⟩,⟨Z3188,(R (R Z7615 u40 40) u52 52),Z3188,Z3188⟩,Z4891⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),(R Z4924 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1177 u88 88),(R Z5654 u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u44 (R u36 Z2257 36) 44),(R Z6716 u4 4),(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨Z3224,(R Z7686 u52 52),Z3224,Z3224⟩⟩,⟨⟨Z397,Z5054,Z397,Z397⟩,⟨Z1411,Z5841,Z1411,Z1411⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6838 u4 4),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3452⟩,⟨⟨(R u15 Z622 15),(R (R Z5213 u84 84) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1630,Z6094,Z1630,Z1630⟩,⟨(R u63 Z2811 63),(R Z7075 u40 40),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3810⟩,⟨⟨(R u15 Z761 15),Z5432,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2105 u33 33),(R Z6458 u35 35),(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨Z3018,(R Z7489 u88 88),Z3018,Z3018⟩,Z4767⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4962 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1260 u26 26),Z5706,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2338,(R (R Z6745 u4 4) u52 52),Z2338,Z2338⟩,⟨(R u127 Z3251 127),(R Z7799 u40 40),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u65 Z450 65),Z5091,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1465,(R Z5864 u112 112),Z1465,Z1465⟩,⟨Z2594,(R (R Z6881 u4 4) u52 52),Z2594,Z2594⟩,Z3560⟩,⟨⟨Z688,(R Z5247 u84 84),Z688,Z688⟩,⟨(R Z1815 u100 100),Z6162,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2880 u40 40) u52 52),Z7103,(R (R Z2880 u40 40) u52 52),(R (R Z2880 u40 40) u52 52)⟩,Z3854⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5461,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2134,Z6519,Z2134,Z2134⟩,⟨Z3099,(R Z7514 u88 88),Z3099,Z3099⟩,(R Z4809 u112 112)⟩⟩,⟨⟨⟨(R u86 Z276 86),Z5001,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u90 (R u82 Z1325 82) 90),Z5741,(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,⟨Z2356,(R Z6792 u4 4),Z2356,Z2356⟩,(R u63 Z3270 63)⟩,⟨⟨(R u90 Z495 90),Z5136,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z5986 u4 4),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R (R (R Z2697 u84 84) u100 100) u114 114),(R Z6955 u88 88),(R (R (R Z2697 u84 84) u100 100) u114 114),(R (R (R Z2697 u84 84) u100 100) u114 114)⟩,Z3619⟩,⟨⟨Z709,(R (R Z5278 u84 84) u102 102),Z709,Z709⟩,⟨(R u34 Z1929 34),Z6326,(R u34 Z1929 34),(R u34 Z1929 34)⟩,⟨(R Z2911 u88 88),(R Z7152 u40 40),(R Z2911 u88 88),(R Z2911 u88 88)⟩,Z4116⟩,⟨⟨Z1023,Z5496,Z1023,Z1023⟩,⟨(R u34 Z2153 34),(R Z6595 u35 35),(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨(R u127 Z3152 127),(R Z7553 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4857⟩⟩,⟨⟨⟨(R u79 Z341 79),Z5029,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1370,(R Z5804 u102 102),Z1370,Z1370⟩,⟨Z2380,(R Z6817 u4 4),Z2380,Z2380⟩,Z3372⟩,⟨⟨Z565,Z5173,Z565,Z565⟩,⟨(R u90 (R u86 Z1544 86) 90),Z6030,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨Z2750,Z7014,Z2750,Z2750⟩,Z3732⟩,⟨⟨(R u79 Z742 79),(R Z5297 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2010,(R Z6378 u88 88),Z2010,Z2010⟩,⟨(R Z2987 u26 26),(R Z7346 u40 40),(R Z2987 u26 26),(R Z2987 u26 26)⟩,(R Z4716 u112 112)⟩,⟨⟨(R u86 Z1110 86),Z5601,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R Z2238 u108 108),(R (R Z6643 u40 40) u52 52),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3197,(R Z7640 u52 52),Z3197,Z3197⟩,(R Z4899 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28247 ok28247)
