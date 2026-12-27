import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s32072 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195219) (lf 9002920936257845018680) (lf 57349)) (node (lf 4362346513) (lf 119856431841296) (lf 4362346513) (lf 4362346513)) (node (lf 43435743043599) (lf 12885426228) (lf 43435743043599) (lf 43435743043599)) (node (lf 8255332403) (lf 122606687453222) (lf 8255332403) (lf 8255332403))) (node (node (lf 10268844169) (lf 3506557) (lf 10268844169) (lf 10268844169)) (node (lf 63225878454323) (lf 112160387203096) (lf 63225878454323) (lf 63225878454323)) (node (lf 66526426882073) (lf 8855419042361449857082) (lf 66526426882073) (lf 66526426882073)) (node (lf 141303956185273) (lf 828737101985054728) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 7748434236364146507923) (lf 11677491246) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279021593) (lf 7896125283639350624284) (lf 66524279021593) (lf 66524279021593)) (node (lf 12987084341976450695256) (lf 8855419053356566134862) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 1958079) (lf 1044936275599491084) (lf 1958079) (lf 1958079))) (node (node (lf 1946378259) (lf 16912769148) (lf 1946378259) (lf 1946378259)) (node (lf 15369543813) (lf 981896874993221672) (lf 15369543813) (lf 15369543813)) (node (lf 136905372803303) (lf 122609640030220) (lf 136905372803303) (lf 136905372803303)) (node (lf 3522847) (lf 107764085456946) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1204363) (lf 3277149) (lf 990899676335767620) (lf 1204363)) (node (lf 1368227) (lf 85772107743256) (lf 1368227) (lf 1368227)) (node (lf 1974479) (lf 1135020364117164084) (lf 1974479) (lf 1974479)) (node (lf 68727597867109) (lf 990899676537126980) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 42333143965709) (lf 918823943845543952) (lf 42333143965709) (lf 42333143965709)) (node (lf 64325255864371) (lf 8855401009271242670104) (lf 64325255864371) (lf 64325255864371)) (node (lf 138003542139083) (lf 117660629778496) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599003) (lf 111059801817096) (lf 16980599003) (lf 16980599003))) (node (node (lf 85772108734610) (lf 1116992774085738550) (lf 85772108734610) (lf 85772108734610)) (node (lf 12550824091) (lf 8043744272225569259548) (lf 12550824091) (lf 12550824091)) (node (lf 1892581) (lf 136355548954736) (lf 1892581) (lf 1892581)) (node (lf 17249018097) (lf 1098989367538040844) (lf 17249018097) (lf 17249018097))) (node (node (lf 1286173) (lf 8264825971336519286800) (lf 1286173) (lf 1286173)) (node (lf 15637995657) (lf 1008926169741606952) (lf 15637995657) (lf 15637995657)) (node (lf 137454927306954) (lf 945837291984273428) (lf 137454927306954) (lf 137454927306954)) (node (lf 3162419) (lf 111063828348996) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1105927) (lf 3211625) (lf 1044956067077619804) (lf 1105927)) (node (lf 31338833174537) (lf 7084333434206809341976) (lf 31338833174537) (lf 31338833174537)) (node (lf 12470404365078690807826) (lf 7527136373262611120182) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8121147479) (lf 1099000917913403462) (lf 8121147479) (lf 8121147479))) (node (node (lf 13892706443) (lf 918841536568459288) (lf 13892706443) (lf 13892706443)) (node (lf 101717107957911) (lf 963856087935942684) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133398229021) (lf 9298239982621621616704) (lf 51133398229021) (lf 51133398229021)) (node (lf 14020102025498824900700) (lf 828737105475076104) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 14429642899) (lf 1116998271643877440) (lf 14429642899) (lf 14429642899)) (node (lf 516151) (lf 105557411659816) (lf 516151) (lf 516151)) (node (lf 7047258181) (lf 122606687084582) (lf 7047258181) (lf 7047258181)) (node (lf 3178761) (lf 127553281785876) (lf 3178761) (lf 3178761))) (node (node (lf 990879889489084564) (lf 1008885487810969616) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 129206509478091) (lf 7600977388355065577518) (lf 129206509478091) (lf 129206509478091)) (node (lf 7449731119) (lf 14966784056) (lf 7449731119) (lf 7449731119)) (node (lf 3375425) (lf 13556875338) (lf 3375425) (lf 3375425)))) (node (node (node (lf 7305658333200028598407) (lf 3539315) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16040452239) (lf 100065759117336) (lf 16040452239) (lf 16040452239)) (node (lf 48934106587159) (lf 8855446061760190873654) (lf 48934106587159) (lf 48934106587159)) (node (lf 66528440295513) (lf 122609640243282) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1319057) (lf 1134996726765027356) (lf 1319057) (lf 1319057)) (node (lf 66524279136309) (lf 7084369465202851627036) (lf 66524279136309) (lf 66524279136309)) (node (lf 1135030266232520908) (lf 8265123241897275113548) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 974959) (lf 12348489740) (lf 974959) (lf 974959))) (node (node (lf 84628054252200188107210760) (lf 14362632278) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 565315) (lf 927843783054671912) (lf 565315) (lf 565315)) (node (lf 16040911047) (lf 1004418174752014344) (lf 16040911047) (lf 16040911047)) (node (lf 3522833) (lf 111061815083046) (lf 3522833) (lf 3522833))) (node (node (lf 1564827) (lf 7896071233846752313360) (lf 1564827) (lf 1564827)) (node (lf 51132458688525) (lf 8855446057362144362542) (lf 51132458688525) (lf 51132458688525)) (node (lf 1657386792662171752) (lf 15570821224) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3260743) (lf 828753596807315494) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 90119) (lf 3178841) (lf 990893080339775544) (lf 90119)) (node (lf 10805813393) (lf 138548129792016) (lf 10805813393) (lf 10805813393)) (node (lf 12322920488879339913230) (lf 1080969471201902644) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16846332147) (lf 891810589130145842) (lf 16846332147) (lf 16846332147))) (node (node (lf 2885787659) (lf 3408255) (lf 2885787659) (lf 2885787659)) (node (lf 63225610002451) (lf 9150503878454858579992) (lf 63225610002451) (lf 63225610002451)) (node (lf 1549304248486510616) (lf 8043699256020504772672) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 1121531563521933496) (lf 945830694041518088) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 29139004465171) (lf 105564055535668) (lf 29139004465171) (lf 29139004465171)) (node (lf 136902151184537) (lf 113260167282716) (lf 136902151184537) (lf 136902151184537)) (node (lf 12987084341976450662432) (lf 119861129461846) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 8658067569) (lf 909834881834975244) (lf 8658067569) (lf 8658067569))) (node (node (lf 6107127827) (lf 1080983768276009050) (lf 6107127827) (lf 6107127827)) (node (lf 56630687883271) (lf 13825065000) (lf 56630687883271) (lf 56630687883271)) (node (lf 16175145189) (lf 12818677772) (lf 16175145189) (lf 16175145189)) (node (lf 3424553) (lf 127555295051826) (lf 3424553) (lf 3424553)))) (node (node (node (lf 7158066364012550996100) (lf 3440993) (lf 1098986069003436100) (lf 7158066364012550996100)) (node (lf 30239724199943) (lf 9150287705672744402968) (lf 30239724199943) (lf 30239724199943)) (node (lf 1974477) (lf 16107044916) (lf 1974477) (lf 1974477)) (node (lf 13724918087124272316468) (lf 122608700719172) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 9887797112474035109892) (lf 13087408144) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1387172460663054386) (lf 9150593950447406153752) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 138003407855771) (lf 136352327729216) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846250203) (lf 127552476479496) (lf 16846250203) (lf 16846250203))) (node (node (lf 1237015) (lf 918839888039215168) (lf 1237015) (lf 1237015)) (node (lf 1126004372998078618) (lf 8855446047466539712540) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1876131) (lf 8855419057754612645974) (lf 1876131) (lf 1876131)) (node (lf 17248821441) (lf 134148203937804) (lf 17248821441) (lf 17248821441))) (node (node (lf 51129237020685) (lf 85771570872336) (lf 51129237020685) (lf 51129237020685)) (node (lf 1908873) (lf 1117024657037197352) (lf 1908873) (lf 1908873)) (node (lf 110016824881924623630630988) (lf 1004423673115541524) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3424565) (lf 13154222148) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2617368583) (lf 3244397) (lf 2617368583) (lf 2617368583)) (node (lf 1333096278779019272) (lf 9150368770466037219352) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 133605361377491) (lf 112162400469046) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986798647) (lf 990902975072010314) (lf 7986798647) (lf 7986798647))) (node (node (lf 7600842263877932630150) (lf 1008895936929988632) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 100617327796375) (lf 1134992876326158364) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725987057693) (lf 8043708269816829296716) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224719069) (lf 909801898767892488) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 7896026202252887867526) (lf 13691543628) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564855) (lf 117653515960360) (lf 1564855) (lf 1564855)) (node (lf 16443580645) (lf 105012487356424) (lf 16443580645) (lf 16443580645)) (node (lf 3293449) (lf 8117396136133673811988) (lf 3293449) (lf 3293449))) (node (node (lf 221199) (lf 95667175669776) (lf 221199) (lf 221199)) (node (lf 120410416439435) (lf 113261375242286) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194287) (lf 13289119814) (lf 16175194287) (lf 16175194287)) (node (lf 3506497) (lf 134154512400466) (lf 3506497) (lf 3506497)))) (node (node (node (lf 22541666164743) (lf 3309941) (lf 22541666164743) (lf 22541666164743)) (node (lf 1433745) (lf 102264782405656) (lf 1433745) (lf 1433745)) (node (lf 47834326425623) (lf 7527136375461634375738) (lf 47834326425623) (lf 47834326425623)) (node (lf 70926621024345) (lf 7248535640) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 5570207763) (lf 112155286634531) (lf 5570207763) (lf 5570207763)) (node (lf 31339772715033) (lf 102265050841116) (lf 31339772715033) (lf 31339772715033)) (node (lf 1135028616763637916) (lf 9298167931624653324364) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 2105595) (lf 14093533196) (lf 2105595) (lf 2105595))) (node (node (lf 101715094462601) (lf 14631329882) (lf 101715094462601) (lf 101715094462601)) (node (lf 1614019) (lf 918839882200645672) (lf 1614019) (lf 1614019)) (node (lf 15503777959) (lf 74774039224328) (lf 15503777959) (lf 15503777959)) (node (lf 3326229) (lf 127554489745446) (lf 3326229) (lf 3326229))) (node (node (lf 1826967) (lf 9150449830861283524624) (lf 1826967) (lf 1826967)) (node (lf 59928551661581) (lf 963870381587218484) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194345) (lf 1826924) (lf 16175194345) (lf 16175194345)) (node (lf 3195211) (lf 107758045659178) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342681) (lf 7453376426261984362564) (lf 77978150488493595035746308)) (node (lf 12953329817) (lf 9298140877041540218896) (lf 12953329817) (lf 12953329817)) (node (lf 16040714439) (lf 13690830900) (lf 16040714439) (lf 16040714439)) (node (lf 16577880243) (lf 105015709204536) (lf 16577880243) (lf 16577880243))) (node (node (lf 5033517067) (lf 10939293748) (lf 5033517067) (lf 5033517067)) (node (lf 92487031319406406267060242) (lf 117657945423896) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 67626072694859) (lf 9298077853035035983936) (lf 67626072694859) (lf 67626072694859)) (node (lf 8389615731) (lf 1098953083653816328) (lf 8389615731) (lf 8389615731))) (node (node (lf 29139004465157) (lf 548916) (lf 29139004465157) (lf 29139004465157)) (node (lf 136351858475160) (lf 8855364982673246896156) (lf 136351858475160) (lf 136351858475160)) (node (lf 843877) (lf 138552827412566) (lf 843877) (lf 843877)) (node (lf 8658034785) (lf 107759387836428) (lf 8658034785) (lf 8658034785))) (node (node (lf 12550643867) (lf 1135039058432458864) (lf 12550643867) (lf 12550643867)) (node (lf 12027736550504384708614) (lf 14630469672) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1925227) (lf 1004400583371014164) (lf 1925227) (lf 1925227)) (node (lf 3260715) (lf 108863999754296) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4630585349) (lf 3539297) (lf 1098989367538155594) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 864774695634141208) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1974417) (lf 1008923970718318644) (lf 1974417) (lf 1974417)) (node (lf 1135043461982863588) (lf 945864779774967878) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1140973575) (lf 1080953530431176720) (lf 1140973575) (lf 1140973575)) (node (lf 1499191) (lf 9298275989428408090648) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675162) (lf 9298122889031309770816) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2072701) (lf 747672310840082440) (lf 2072701) (lf 2072701))) (node (node (lf 5838675991) (lf 12885426211) (lf 5838675991) (lf 5838675991)) (node (lf 2072763) (lf 837765192095219752) (lf 2072763) (lf 2072763)) (node (lf 1990891) (lf 9298239994716249522262) (lf 1990891) (lf 1990891)) (node (lf 3195139) (lf 91269397528596) (lf 3195139) (lf 3195139))) (node (node (lf 10478164982626875817996) (lf 9297861653864642740240) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 58829979639883) (lf 1135002771930906670) (lf 58829979639883) (lf 58829979639883)) (node (lf 13429788191944845590604) (lf 12819152934) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3506487) (lf 120959567364166) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9597689991) (lf 3285391) (lf 9597689991) (lf 9597689991)) (node (lf 10994520702000933650442) (lf 10200973336) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1089990970954113218) (lf 8265069186607118663734) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130775) (lf 122609103372362) (lf 16712130775) (lf 16712130775))) (node (node (lf 10035172900632860393480) (lf 89620667072540) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 9076653869361651925158) (lf 864776894657495068) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709890977997) (lf 123158993305676) (lf 123709890977997) (lf 123709890977997)) (node (lf 1153060609606975708) (lf 747678904554258444) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 48930482233365) (lf 13825761358) (lf 48930482233365) (lf 48930482233365)) (node (lf 1441222253865320504) (lf 864791188308672552) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 1892455) (lf 14966390792) (lf 1892455) (lf 1892455)) (node (lf 3244301) (lf 909808495837659156) (lf 3244301) (lf 3244301))) (node (node (lf 86441664369572614215221262) (lf 1008885487811067920) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8634004080183119200394) (lf 117659421818926) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040911023) (lf 13556768842) (lf 16040911023) (lf 16040911023)) (node (lf 3195205) (lf 16375513176) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9739988966106397196292) (lf 3449251) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1581201) (lf 105563317338136) (lf 1581201) (lf 1581201)) (node (lf 135804116066455) (lf 112162668904506) (lf 135804116066455) (lf 135804116066455)) (node (lf 113643749955258445950812216) (lf 120959097733212) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10403094675) (lf 123156241842216) (lf 10403094675) (lf 10403094675)) (node (lf 35737953542169) (lf 7896071240443822080028) (lf 35737953542169) (lf 35737953542169)) (node (lf 778331) (lf 119860592590926) (lf 778331) (lf 778331)) (node (lf 2105535) (lf 884748) (lf 2105535) (lf 2105535))) (node (node (lf 101715631349897) (lf 15033983072) (lf 101715631349897) (lf 101715631349897)) (node (lf 1613893) (lf 981890277923356712) (lf 1613893) (lf 1613893)) (node (lf 62129454243881) (lf 778252) (lf 62129454243881) (lf 62129454243881)) (node (lf 3391773) (lf 12348489770) (lf 3391773) (lf 3391773))) (node (node (lf 1318945) (lf 8265060158517142978576) (lf 1318945) (lf 1318945)) (node (lf 12249124504285601103884) (lf 918836583665713204) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1974505) (lf 122606686912550) (lf 1974505) (lf 1974505)) (node (lf 3391821) (lf 7453367412465659838520) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1335429) (lf 3473755) (lf 8117477227315245695044) (lf 1335429)) (node (lf 1335331) (lf 702645107438092312) (lf 1335331) (lf 1335331)) (node (lf 8781650092016033906830) (lf 1135019264605519924) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9224480056519836713138) (lf 891820484734795844) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 15944059559947) (lf 837759150552727568) (lf 15944059559947) (lf 15944059559947)) (node (lf 1089971177395601554) (lf 136349643374616) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 104576584825608357357895706) (lf 8265069192104676802624) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8255266875) (lf 97865662087176) (lf 8255266875) (lf 8255266875))) (node (node (lf 86321931657363) (lf 138549404860468) (lf 86321931657363) (lf 86321931657363)) (node (lf 11584834533905444192282) (lf 123155772080156) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 942183) (lf 138553095848026) (lf 942183) (lf 942183)) (node (lf 8657838145) (lf 945866977925742604) (lf 8657838145) (lf 8657838145))) (node (node (lf 12550627467) (lf 7084234350616960499728) (lf 12550627467) (lf 12550627467)) (node (lf 8486466157489704943750) (lf 16912449576) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8255266891) (lf 891794096455729172) (lf 8255266891) (lf 8255266891)) (node (lf 3440943) (lf 120958627840056) (lf 3440943) (lf 3440943)))) (node (node (node (lf 10000343173) (lf 3260771) (lf 1044956066809086040) (lf 10000343173)) (node (lf 1035927981531652258) (lf 1008889885857480728) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 50033618214931) (lf 1135030259721961524) (lf 50033618214931) (lf 50033618214931)) (node (lf 138554908754148) (lf 1004423676470984774) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 9731956875) (lf 89620398637080) (lf 9731956875) (lf 9731956875)) (node (lf 93694038668630720082395158) (lf 864776894657396764) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332555817037) (lf 9298140903429819285568) (lf 53332555817037) (lf 53332555817037)) (node (lf 14020102025499227619436) (lf 7453313342881852227592) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10268893319) (lf 1008911880586788928) (lf 10268893319) (lf 10268893319)) (node (lf 2072733) (lf 1008901980485435432) (lf 2072733) (lf 2072733)) (node (lf 8929278100447367282850) (lf 9298240000213807661152) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3285391) (lf 107762072190996) (lf 3285391) (lf 3285391))) (node (node (lf 14832345243) (lf 918813493921382416) (lf 14832345243) (lf 14832345243)) (node (lf 99740291179273090748661770) (lf 105564793733166) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584211047) (lf 12819251250) (lf 7584211047) (lf 7584211047)) (node (lf 3440955) (lf 115462277578826) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13355835527) (lf 3457393) (lf 13355835527) (lf 13355835527)) (node (lf 11142328850567594852366) (lf 1116976278525083672) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8929206034056095482002) (lf 131953610063926) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781975) (lf 990907373118521426) (lf 16577781975) (lf 16577781975))) (node (node (lf 1224996691971768328) (lf 10940022812) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1515577) (lf 963856087936040988) (lf 1515577) (lf 1515577)) (node (lf 121510733389981) (lf 8043744298613848326220) (lf 121510733389981) (lf 121510733389981)) (node (lf 1056863) (lf 81369766199308) (lf 1056863) (lf 1056863))) (node (node (lf 48932092846089) (lf 1080977171206242382) (lf 48932092846089) (lf 48932092846089)) (node (lf 1581217) (lf 1116992771199516712) (lf 1581217) (lf 1581217)) (node (lf 16040927463) (lf 1004403881100640264) (lf 16040927463) (lf 16040927463)) (node (lf 3408145) (lf 97867675353126) (lf 3408145) (lf 3408145))) (node (node (lf 1564833) (lf 7084387473004291375120) (lf 1564833) (lf 1564833)) (node (lf 51132458688581) (lf 136351119769646) (lf 51132458688581) (lf 51132458688581)) (node (lf 62129856946281) (lf 778328) (lf 62129856946281) (lf 62129856946281)) (node (lf 3342661) (lf 15570141288) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9740061028098951421956) (lf 3219847) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 1466419) (lf 8855301930079440338968) (lf 1466419) (lf 1466419)) (node (lf 1108007568553853078) (lf 123157785346106) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905775456441) (lf 127550597431391) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14161207443) (lf 138546787147816) (lf 14161207443) (lf 14161207443)) (node (lf 66524279119897) (lf 9150449837458353291292) (lf 66524279119897) (lf 66524279119897)) (node (lf 1827035) (lf 138552290541646) (lf 1827035) (lf 1827035)) (node (lf 2023663) (lf 882806686598234124) (lf 2023663) (lf 2023663))) (node (node (lf 828746454143238280) (lf 16107724912) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1459221259480481796) (lf 1135012667535654952) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 66528037642281) (lf 107764957872140) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359007) (lf 15570108458) (lf 3359007) (lf 3359007))) (node (node (lf 6509830173) (lf 8265069165716397735952) (lf 6509830173) (lf 6509830173)) (node (lf 14832738501) (lf 1080966172666970164) (lf 14832738501) (lf 14832738501)) (node (lf 7852679219) (lf 1004418176765280294) (lf 7852679219) (lf 7852679219)) (node (lf 3457359) (lf 9002893914660080746552) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 90117) (lf 3277139) (lf 8117513249515194957880) (lf 90117)) (node (lf 6509830161) (lf 123154966773776) (lf 6509830161) (lf 6509830161)) (node (lf 12322920488879339946054) (lf 963875879145439284) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7718199347) (lf 1099000915765919782) (lf 7718199347) (lf 7718199347))) (node (node (lf 684626317392527492) (lf 3539325) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 63225475784723) (lf 7896125281440327368728) (lf 63225475784723) (lf 63225475784723)) (node (lf 66526963769369) (lf 7600977398250670227520) (lf 66526963769369) (lf 66526963769369)) (node (lf 1153058410315284712) (lf 882780298318807048) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1220629) (lf 13087653934) (lf 1220629) (lf 1220629)) (node (lf 106115288719513) (lf 8043699236229295472668) (lf 106115288719513) (lf 106115288719513)) (node (lf 12986944728738600517664) (lf 9298140911126400680014) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 9445859000902036996286) (lf 101162317971468) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 3959660571) (lf 16913031292) (lf 3959660571) (lf 3959660571)) (node (lf 1026932878448541828) (lf 1008918473160097832) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16175145191) (lf 14965997580) (lf 16175145191) (lf 16175145191)) (node (lf 3162407) (lf 108863597101106) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335435) (lf 3318163) (lf 107759388000324) (lf 1335435)) (node (lf 1466531) (lf 7895909108658213191704) (lf 1466531) (lf 1466531)) (node (lf 1695889) (lf 14362001460) (lf 1695889) (lf 1695889)) (node (lf 68727597867061) (lf 1004423676336767044) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9887580933094851559428) (lf 927831143100301328) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 64324987412501) (lf 9298122867041077215256) (lf 64324987412501) (lf 64324987412501)) (node (lf 121510733373595) (lf 119859653066816) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980598971) (lf 115457848393736) (lf 16980598971) (lf 16980598971))) (node (node (lf 83572884127876) (lf 927843788759089210) (lf 83572884127876) (lf 83572884127876)) (node (lf 16845856947) (lf 8265105201110486532124) (lf 16845856947) (lf 16845856947)) (node (lf 1925349) (lf 138554572243056) (lf 1925349) (lf 1925349)) (node (lf 17249018081) (lf 115455969345548) (lf 17249018081) (lf 17249018081))) (node (node (lf 15944730714125) (lf 9150269686876188377104) (lf 15944730714125) (lf 15944730714125)) (node (lf 1908933) (lf 1080987063388209192) (lf 1908933) (lf 1908933)) (node (lf 68727060930667) (lf 1004418175557320724) (lf 68727060930667) (lf 68727060930667)) (node (lf 3277107) (lf 13154058308) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1543577607) (lf 3309929) (lf 1099005860212736104) (lf 1543577607)) (node (lf 57728185999399) (lf 95667712540696) (lf 57728185999399) (lf 57728185999399)) (node (lf 12470512451469747699730) (lf 105565330604086) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8121147447) (lf 1004418179181199434) (lf 8121147447) (lf 8121147447))) (node (node (lf 11745222791) (lf 13087473688) (lf 11745222791) (lf 11745222791)) (node (lf 135802102669491) (lf 981870486713860124) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725718605853) (lf 9298276011418640646208) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067245789) (lf 7453367386077380771848) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12282159239) (lf 1135012670153392192) (lf 12282159239) (lf 12282159239)) (node (lf 516143) (lf 112155286732840) (lf 516143) (lf 516143)) (node (lf 7852630117) (lf 122608834625599) (lf 7852630117) (lf 7852630117)) (node (lf 3211529) (lf 9932996628) (lf 3211529) (lf 3211529))) (node (node (lf 270351) (lf 1080943082922639376) (lf 270351) (lf 270351)) (node (lf 129207314784459) (lf 112161863598126) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175194347) (lf 13154902084) (lf 16175194347) (lf 16175194347)) (node (lf 3408193) (lf 134153975529546) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1122313) (lf 3178869) (lf 1122313) (lf 1122313)) (node (lf 131403384938639) (lf 7896026202248525037592) (lf 131403384938639) (lf 131403384938639)) (node (lf 65426915254343) (lf 9150593966940080570422) (lf 65426915254343) (lf 65426915254343)) (node (lf 66528306077785) (lf 1099000918718709842) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1204243) (lf 10939170856) (lf 1204243) (lf 1204243)) (node (lf 35737953558569) (lf 100066027552796) (lf 35737953558569) (lf 35737953558569)) (node (lf 1008927827197264028) (lf 9298140910026889052236) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 909407) (lf 13153894412) (lf 909407) (lf 909407))) (node (node (lf 84628054252200188107194376) (lf 14362894422) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 581699) (lf 12482723880) (lf 581699) (lf 581699)) (node (lf 16040911015) (lf 990866691188293640) (lf 16040911015) (lf 16040911015)) (node (lf 3195157) (lf 115459861659686) (lf 3195157) (lf 3195157))) (node (node (lf 1826971) (lf 8043645186436697161744) (lf 1826971) (lf 1826971)) (node (lf 59928551710733) (lf 9150593962542034059310) (lf 59928551710733) (lf 59928551710733)) (node (lf 1657395039200723052) (lf 15571083368) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3293511) (lf 8117450189224807006246) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 155655) (lf 3211609) (lf 9003002001051137835064) (lf 155655)) (node (lf 12953329821) (lf 8265105194513416765456) (lf 12953329821) (lf 12953329821)) (node (lf 13893198023) (lf 1116998268757737524) (lf 13893198023) (lf 13893198023)) (node (lf 16443662547) (lf 1004418177570586674) (lf 16443662547) (lf 16443662547))) (node (node (lf 5033271307) (lf 3473791) (lf 5033271307) (lf 5033271307)) (node (lf 63225878437907) (lf 113259898847256) (lf 63225878437907) (lf 63225878437907)) (node (lf 1549304248956297240) (lf 8265060184905422045248) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 1153058410315186360) (lf 74772696367112) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 15944596496389) (lf 112155286732835) (lf 15944596496389) (lf 15944596496389)) (node (lf 105565532897432) (lf 7896134290838605381660) (lf 105565532897432) (lf 105565532897432)) (node (lf 17248821469) (lf 123159664394326) (lf 17248821469) (lf 17248821469)) (node (lf 8658067553) (lf 945863679390810124) (lf 8658067553) (lf 8658067553))) (node (node (lf 6107389979) (lf 1080987066810892384) (lf 6107389979) (lf 6107389979)) (node (lf 12027736550504854511682) (lf 1008919572671741992) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16712016101) (lf 14966161420) (lf 16712016101) (lf 16712016101)) (node (lf 3162411) (lf 11946262578) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1089541) (lf 3473761) (lf 909835983628353606) (lf 1089541)) (node (lf 56628540203047) (lf 83566373699608) (lf 56628540203047) (lf 56628540203047)) (node (lf 1679505) (lf 16643981364) (lf 1679505) (lf 1679505)) (node (lf 13724936101522781798452) (lf 1099000917779185732) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 9887797112474236461060) (lf 963859940119330832) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 11363716797751741530132) (lf 9298167903037351002136) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 138003407790235) (lf 138551351017536) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846250171) (lf 9127690248) (lf 16846250171) (lf 16846250171))) (node (node (lf 1677910035) (lf 927847081589604387) (lf 1677910035) (lf 1677910035)) (node (lf 1581243) (lf 9150593952646429409308) (lf 1581243) (lf 1581243)) (node (lf 1925351) (lf 8855446079352376918102) (lf 1925351) (lf 1925351)) (node (lf 9482761497348356702400) (lf 120953527566348) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 10477894764999764770828) (lf 8043483056850111528976) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 127556637982856) (lf 864786790262145070) (lf 127556637982856) (lf 127556637982856)) (node (lf 13429788193594314408036) (lf 81371108990996) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3506485) (lf 134153572876356) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4764852231) (lf 3260781) (lf 4764852231) (lf 4764852231)) (node (lf 1333122668064743462) (lf 819738698689445912) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 120410953375891) (lf 8265060179407863906358) (lf 120410953375891) (lf 120410953375891)) (node (lf 7986667575) (lf 1004423676739420234) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187857) (lf 1080953530968047640) (lf 1187857) (lf 1187857)) (node (lf 135801968418983) (lf 95667980976156) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718491165) (lf 8265069198701746569292) (lf 68725718491165) (lf 68725718491165)) (node (lf 17249050869) (lf 1044909887320686600) (lf 17249050869) (lf 17249050869))) (node (node (lf 1253401) (lf 13691805772) (lf 1253401) (lf 1253401)) (node (lf 1564847) (lf 119852807651368) (lf 1564847) (lf 1564847)) (node (lf 15638241477) (lf 1004384089891045384) (lf 15638241477) (lf 15638241477)) (node (lf 3326217) (lf 7453367392674450538516) (lf 3326217) (lf 3326217))) (node (node (lf 778267) (lf 864770297587728400) (lf 778267) (lf 778267)) (node (lf 129207314768011) (lf 8265069182209072152622) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040943823) (lf 13288333382) (lf 16040943823) (lf 16040943823)) (node (lf 3522881) (lf 14764703832) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13745036271621) (lf 3252619) (lf 13745036271621) (lf 13745036271621)) (node (lf 1974447) (lf 9150422813661565763608) (lf 1974447) (lf 1974447)) (node (lf 103367511432038939215151126) (lf 105565599039546) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 70926621024313) (lf 14966161496) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 5570256915) (lf 112155286855720) (lf 5570256915) (lf 5570256915)) (node (lf 66524279136297) (lf 7527136358968959959068) (lf 66524279136297) (lf 66524279136297)) (node (lf 1135030266232406172) (lf 9150666036628746534988) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 2105591) (lf 720908) (lf 2105591) (lf 2105591))) (node (node (lf 88520954912905) (lf 15033172003) (lf 88520954912905) (lf 88520954912905)) (node (lf 1630403) (lf 927847081589604392) (lf 1630403) (lf 1630403)) (node (lf 9076870068535266164902) (lf 1099000913752653832) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424537) (lf 11140956198) (lf 3424537) (lf 3424537))) (node (node (lf 1564815) (lf 9298023783451228373008) (lf 1564815) (lf 1564815)) (node (lf 59929625468941) (lf 1116992771199516724) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175194345) (lf 16376127604) (lf 16175194345) (lf 16175194345)) (node (lf 3244363) (lf 120952453791786) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1106053) (lf 3359067) (lf 891820485607211076) (lf 1106053)) (node (lf 15100813465) (lf 8855446040869469945872) (lf 15100813465) (lf 15100813465)) (node (lf 13893165199) (lf 963882476215304244) (lf 13893165199) (lf 13893165199)) (node (lf 16846315731) (lf 122607895248952) (lf 16846315731) (lf 16846315731))) (node (node (lf 13624270987) (lf 734170311808974864) (lf 13624270987) (lf 13624270987)) (node (lf 133603213631667) (lf 119856968712216) (lf 133603213631667) (lf 133603213631667)) (node (lf 50033349713947) (lf 113262583201856) (lf 50033349713947) (lf 50033349713947)) (node (lf 8389615707) (lf 81372987424776) (lf 8389615707) (lf 8389615707))) (node (node (lf 10182728842672787832836) (lf 117658683621428) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1116998273120780440) (lf 9298086840443081441308) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 876645) (lf 123159932829786) (lf 876645) (lf 876645)) (node (lf 8658034753) (lf 1098986069003108364) (lf 8658034753) (lf 8658034753))) (node (node (lf 14698127515) (lf 5756068777307456864272) (lf 14698127515) (lf 14698127515)) (node (lf 14430101703) (lf 15033172008) (lf 14430101703) (lf 14430101703)) (node (lf 7315742795) (lf 1004403881905946644) (lf 7315742795) (lf 7315742795)) (node (lf 3309867) (lf 111063023042616) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1409392645) (lf 3162467) (lf 990902975944425546) (lf 1409392645)) (node (lf 100617059360903) (lf 918817891967893528) (lf 100617059360903) (lf 100617059360903)) (node (lf 1080987069697327248) (lf 1080981565829988404) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 1135043461982863588) (lf 108858027212870) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 3154255887) (lf 1116982327450206224) (lf 3154255887) (lf 3154255887)) (node (lf 31339772796951) (lf 85765396955164) (lf 31339772796951) (lf 31339772796951)) (node (lf 9224371956933029609626) (lf 8265123235300205346880) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727732084845) (lf 828737101985300488) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 3691175955) (lf 12886237248) (lf 3691175955) (lf 3691175955)) (node (lf 16980074653) (lf 864786790262095912) (lf 16980074653) (lf 16980074653)) (node (lf 1925283) (lf 9298276023513268551766) (lf 1925283) (lf 1925283)) (node (lf 3219847) (lf 9932455956) (lf 3219847) (lf 3219847))) (node (node (lf 10478164982626875768844) (lf 819734300642836496) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 50033081278475) (lf 100067235512366) (lf 50033081278475) (lf 50033081278475)) (node (lf 13429788193594314358860) (lf 14966636582) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3522871) (lf 127556637229126) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10134560903) (lf 3375473) (lf 10134560903) (lf 10134560903)) (node (lf 10994736874783047434250) (lf 963853888912785432) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 981902380672499858) (lf 117659958689846) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130743) (lf 1099000918181838922) (lf 16712130743) (lf 16712130743))) (node (node (lf 1224988445433233416) (lf 864776894657355804) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 9076653869361651925142) (lf 918820090991247388) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103322218715) (lf 131955086458956) (lf 139103322218715) (lf 139103322218715)) (node (lf 1056891) (lf 828743699054886924) (lf 1056891) (lf 1056891))) (node (node (lf 31337759285257) (lf 13826023502) (lf 31337759285257) (lf 31337759285257)) (node (lf 11806492703664705568800) (lf 918834384642424872) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7047274567) (lf 1004393985495842824) (lf 7047274567) (lf 7047274567)) (node (lf 3293453) (lf 1044916484390453268) (lf 3293453) (lf 3293453))) (node (node (lf 1319067) (lf 100065222246416) (lf 1319067) (lf 1319067)) (node (lf 8634058123378647646346) (lf 119858445107246) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040714415) (lf 14966931530) (lf 16040714415) (lf 16040714415)) (node (lf 3227973) (lf 127558113624156) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9740061023700435124228) (lf 3506553) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1974465) (lf 7896071238244798824472) (lf 1974465) (lf 1974465)) (node (lf 1108007568553951430) (lf 113262180548666) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 113643749955258445145505848) (lf 120953527591004) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12013707411) (lf 123151745310760) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023605) (lf 8043645193033766928412) (lf 66524816023605) (lf 66524816023605)) (node (lf 778327) (lf 123159127523406) (lf 778327) (lf 778327)) (node (lf 2056439) (lf 16375513100) (lf 2056439) (lf 2056439))) (node (node (lf 6789122479188201341064) (lf 16107044899) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1459221259950268482) (lf 1008911876090232872) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 66528037642341) (lf 1826828) (lf 66528037642341) (lf 66528037642341)) (node (lf 3473693) (lf 13153894442) (lf 3473693) (lf 3473693))) (node (node (lf 2214830105) (lf 9150503874056812068880) (lf 2214830105) (lf 2214830105)) (node (lf 13758980293) (lf 927843783054671924) (lf 13758980293) (lf 13758980293)) (node (lf 2105585) (lf 1004400584578973734) (lf 2105585) (lf 2105585)) (node (lf 3490125) (lf 882806687940509752) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1138823) (lf 3490139) (lf 909834884116725828) (lf 1138823)) (node (lf 319523) (lf 702645108243398680) (lf 319523) (lf 319523)) (node (lf 1695949) (lf 13825065012) (lf 1695949) (lf 1695949)) (node (lf 2007157) (lf 1004413780731969604) (lf 2007157) (lf 2007157))) (node (node (lf 42332338626571) (lf 864770297587589136) (lf 42332338626571) (lf 42332338626571)) (node (lf 1089973376418857106) (lf 138548666662936) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 121510733439179) (lf 8855365002464456196160) (lf 121510733439179) (lf 121510733439179)) (node (lf 8255135803) (lf 101164197019656) (lf 8255135803) (lf 8255135803))) (node (node (lf 86321931657349) (lf 12215148598) (lf 86321931657349) (lf 86321931657349)) (node (lf 11585104751532957909034) (lf 131951865233436) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 942187) (lf 131956428636256) (lf 942187) (lf 942187)) (node (lf 17249050873) (lf 111056580591628) (lf 17249050873) (lf 17249050873))) (node (node (lf 14698111115) (lf 7526956208386795044880) (lf 14698111115) (lf 14698111115)) (node (lf 1630405) (lf 981902372551442472) (lf 1630405) (lf 1630405)) (node (lf 7181262891) (lf 1004411578487455764) (lf 7181262891) (lf 7181262891)) (node (lf 3457327) (lf 127555697705016) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13221568645) (lf 3309923) (lf 120953527566424) (lf 13221568645)) (node (lf 1035923583015338118) (lf 1080947480969150488) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 63227757748243) (lf 1135039055815114804) (lf 63227757748243) (lf 63227757748243)) (node (lf 138555110105316) (lf 1044943972181205062) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 9731956871) (lf 864774695634100248) (lf 9731956871) (lf 9731956871)) (node (lf 93696104730989123407855638) (lf 918820090991149084) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725987057755) (lf 8855446067257749012544) (lf 68725987057755) (lf 68725987057755)) (node (lf 14020102025499227619420) (lf 7748461248061741924360) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 12282175639) (lf 1080969471201902627) (lf 12282175639) (lf 12282175639)) (node (lf 138551351525532) (lf 1135002771930857512) (lf 138551351525532) (lf 138551351525532)) (node (lf 1876069) (lf 9298276029010826690656) (lf 1876069) (lf 1876069)) (node (lf 3293443) (lf 108861583835156) (lf 3293443) (lf 3293443))) (node (node (lf 10805813397) (lf 927820693310341136) (lf 10805813397) (lf 10805813397)) (node (lf 99740291233316286277107722) (lf 8043645202929371578414) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7584211023) (lf 14966734898) (lf 7584211023) (lf 7584211023)) (node (lf 3506491) (lf 13556711498) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11208417415) (lf 3482023) (lf 11208417415) (lf 11208417415)) (node (lf 11142328850567594819598) (lf 1134990677303001112) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1761367) (lf 136351656640566) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 1004423677276291154) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731956873) (lf 13087506460) (lf 9731956873) (lf 9731956873)) (node (lf 35737953558581) (lf 1008892084880834588) (lf 35737953558581) (lf 35737953558581)) (node (lf 139103053766813) (lf 8265105227498765598796) (lf 139103053766813) (lf 139103053766813)) (node (lf 1007735) (lf 81371108376588) (lf 1007735) (lf 1007735))) (node (node (lf 84626873552489231146975240) (lf 1117005968225271886) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 2105537) (lf 1135007169977434152) (lf 2105537) (lf 2105537)) (node (lf 16577798375) (lf 882810539452432392) (lf 16577798375) (lf 16577798375)) (node (lf 3440913) (lf 101166210285606) (lf 3440913) (lf 3440913))) (node (node (lf 1826977) (lf 102264245534736) (lf 1826977) (lf 1826977)) (node (lf 59928551710789) (lf 138550143057966) (lf 59928551710789) (lf 59928551710789)) (node (lf 70926084186217) (lf 1826904) (lf 70926084186217) (lf 70926084186217)) (node (lf 3162439) (lf 134155988795496) (lf 3162439) (lf 3162439)))) (node (node (node (lf 84122371432583) (lf 3375485) (lf 84122371432583) (lf 84122371432583)) (node (lf 32439284441139) (lf 9150449835259330035736) (lf 32439284441139) (lf 32439284441139)) (node (lf 9076798001593970114710) (lf 131953878499386) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956283625) (lf 666607512983797768) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12013756563) (lf 927848737299611694) (lf 12013756563) (lf 12013756563)) (node (lf 35737953443865) (lf 9298023790048298139676) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827031) (lf 8043744299713359953998) (lf 1827031) (lf 1827031)) (node (lf 2023647) (lf 909828284765110284) (lf 2023647) (lf 2023647))) (node (node (lf 828750302635278472) (lf 16643981347) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 11953940561512599404548) (lf 927853678659469352) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 13282196226605860044900) (lf 122608700391436) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3408159) (lf 884778) (lf 3408159) (lf 3408159))) (node (node (lf 2214797329) (lf 8855364976076177129488) (lf 2214797329) (lf 2214797329)) (node (lf 120960038027460) (lf 1135009369000722484) (lf 120960038027460) (lf 120960038027460)) (node (lf 7986896979) (lf 122606687289382) (lf 7986896979) (lf 7986896979)) (node (lf 3490127) (lf 8117459206319666413624) (lf 3490127) (lf 3490127)))))) (node (node (node (node (node (lf 155653) (lf 3424599) (lf 1044936275599753272) (lf 155653)) (node (lf 6510092321) (lf 131951059927056) (lf 6510092321) (lf 6510092321)) (node (lf 12322848423038629232654) (lf 981890277923356724) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 111830139851395719213236274) (lf 14965997610) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1138699) (lf 3359103) (lf 1138699) (lf 1138699)) (node (lf 32439284424723) (lf 8265060162915189489688) (lf 32439284424723) (lf 32439284424723)) (node (lf 1549304248956297302) (lf 112163071557696) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 9445854497302812360888) (lf 891787497707765768) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 15944596496403) (lf 100066497314868) (lf 15944596496403) (lf 15944596496403)) (node (lf 136902151184567) (lf 8265060165114212745244) (lf 136902151184567) (lf 136902151184567)) (node (lf 106390194929471084095537184) (lf 8855446074954330406990) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2105473) (lf 1098979471933243404) (lf 2105473) (lf 2105473))) (node (node (lf 6107144219) (lf 1080981569252753494) (lf 6107144219) (lf 6107144219)) (node (lf 1630279) (lf 1117004865827602472) (lf 1630279) (lf 1630279)) (node (lf 16712016103) (lf 120959097602060) (lf 16712016103) (lf 16712016103)) (node (lf 3211559) (lf 115460666966066) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335443) (lf 3375457) (lf 990899677409542212) (lf 1335443)) (node (lf 1368103) (lf 8043483061248158040088) (lf 1368103) (lf 1368103)) (node (lf 16175079631) (lf 14630469684) (lf 16175079631) (lf 16175079631)) (node (lf 68727329300533) (lf 1044942872669577284) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 9887797105876965343236) (lf 10939924496) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 64325255864341) (lf 8265123213309972791320) (lf 64325255864341) (lf 64325255864341)) (node (lf 138003407855819) (lf 123158187999296) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846315739) (lf 9127526408) (lf 16846315739) (lf 16846315739))) (node (node (lf 85771907383428) (lf 12483584058) (lf 85771907383428) (lf 85771907383428)) (node (lf 16845856923) (lf 8265123215508996046876) (lf 16845856923) (lf 16845856923)) (node (lf 1990885) (lf 138555109113976) (lf 1990885) (lf 1990885)) (node (lf 17249018049) (lf 120952453791756) (lf 17249018049) (lf 17249018049))) (node (node (lf 51129237069837) (lf 702640709391581200) (lf 51129237069837) (lf 51129237069837)) (node (lf 1613961) (lf 1117015860944044072) (lf 1613961) (lf 1613961)) (node (lf 68727060930661) (lf 81370236518420) (lf 68727060930661) (lf 68727060930661)) (node (lf 3326259) (lf 120959433146436) (lf 3326259) (lf 3326259)))) (node (node (node (lf 2617319431) (lf 3178861) (lf 2617319431) (lf 2617319431)) (node (lf 57727112241161) (lf 7895990173451506008088) (lf 57727112241161) (lf 57727112241161)) (node (lf 12470512453668770955282) (lf 8043645207327418089526) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 7986896983) (lf 111057050468426) (lf 7986896983) (lf 7986896983))) (node (node (lf 13892706439) (lf 963859940656201752) (lf 13892706439) (lf 13892706439)) (node (lf 101717107859607) (lf 1008892084880736284) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725987057741) (lf 113263388508236) (lf 68725987057741) (lf 68725987057741)) (node (lf 16980599029) (lf 882780301003620360) (lf 16980599029) (lf 16980599029))) (node (node (lf 14429642887) (lf 927853684363739212) (lf 14429642887) (lf 14429642887)) (node (lf 1581247) (lf 113254932578344) (lf 1581247) (lf 1581247)) (node (lf 7315693637) (lf 14965997631) (lf 7315693637) (lf 7315693637)) (node (lf 3227913) (lf 134150351650836) (lf 3227913) (lf 3227913))) (node (node (lf 778273) (lf 1116971880478474256) (lf 778273) (lf 778273)) (node (lf 120410282221707) (lf 7896125293534955274286) (lf 120410282221707) (lf 120410282221707)) (node (lf 16175194343) (lf 13154115652) (lf 16175194343) (lf 16175194343)) (node (lf 3440961) (lf 14093582418) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13745036271623) (lf 3195253) (lf 13745036271623) (lf 13745036271623)) (node (lf 1071961176664227982) (lf 9150404799263056248856) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 48934106488855) (lf 9150666024534118629430) (lf 48934106488855) (lf 48934106488855)) (node (lf 66528306077753) (lf 120952655151192) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1543675923) (lf 100066497314856) (lf 1543675923) (lf 1543675923)) (node (lf 35737953558553) (lf 9150404801462079504412) (lf 35737953558553) (lf 35737953558553)) (node (lf 1135030266232520860) (lf 8855446073854818779212) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 909375) (lf 13288128524) (lf 909375) (lf 909375))) (node (node (lf 84122774184073) (lf 14630469667) (lf 84122774184073) (lf 84122774184073)) (node (lf 614467) (lf 1008908577555300392) (lf 614467) (lf 614467)) (node (lf 16577781959) (lf 1004423672310235144) (lf 16577781959) (lf 16577781959)) (node (lf 3277077) (lf 11140792358) (lf 3277077) (lf 3277077))) (node (node (lf 1237135) (lf 8265006115321614434320) (lf 1237135) (lf 1237135)) (node (lf 59929625468997) (lf 864791188308672564) (lf 59929625468997) (lf 59929625468997)) (node (lf 1657395039200723048) (lf 1564780) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3342663) (lf 1044926379995103270) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 155659) (lf 3227993) (lf 1044936275868319800) (lf 155659)) (node (lf 15100813469) (lf 9150548910053085855760) (lf 15100813469) (lf 15100813469)) (node (lf 16040714443) (lf 1135012667535654964) (lf 16040714443) (lf 16040714443)) (node (lf 16443662515) (lf 97863783407666) (lf 16443662515) (lf 16443662515))) (node (node (lf 2885804043) (lf 3506559) (lf 2885804043) (lf 2885804043)) (node (lf 92487031301390908245950482) (lf 7896134288639582126104) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1794139) (lf 8855355995265201438784) (lf 1794139) (lf 1794139)) (node (lf 1153058410180968632) (lf 1044909887320064008) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 29139004497941) (lf 112155286855732) (lf 29139004497941) (lf 29139004497941)) (node (lf 136352328261814) (lf 8043708243428550230044) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101304993) (lf 131955757547606) (lf 15101304993) (lf 15101304993)) (node (lf 8658067521) (lf 107758045659148) (lf 8658067521) (lf 8658067521))) (node (node (lf 10537361555) (lf 1117015863829921888) (lf 10537361555) (lf 10537361555)) (node (lf 12027664488512300269574) (lf 1135020364117164072) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16712081641) (lf 9932890132) (lf 16712081641) (lf 16712081641)) (node (lf 3195179) (lf 134152364916786) (lf 3195179) (lf 3195179)))) (node (node (node (lf 872488965) (lf 3490145) (lf 108858899628102) (lf 872488965)) (node (lf 88859811084653856798556166) (lf 819738698689347608) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1974497) (lf 16912449588) (lf 1974497) (lf 1974497)) (node (lf 139104933028083) (lf 909835982755938374) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1171471) (lf 981874338628845584) (lf 1171471) (lf 1171471)) (node (lf 1387172460461703188) (lf 9150666008041444212760) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 9224371956933029675210) (lf 8043744292016778559552) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846119099) (lf 134149546344456) (lf 16846119099) (lf 16846119099))) (node (node (lf 1677910023) (lf 927847087293972544) (lf 1677910023) (lf 1677910023)) (node (lf 12953542813) (lf 9298167905236374257692) (lf 12953542813) (lf 12953542813)) (node (lf 1990887) (lf 9298167937122211463254) (lf 1990887) (lf 1990887)) (node (lf 3162371) (lf 127550597431308) (lf 3162371) (lf 3162371))) (node (node (lf 85837127537679366701088780) (lf 8264843985735028801552) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1663051) (lf 11677368366) (lf 1663051) (lf 1663051)) (node (lf 13429734148749317144652) (lf 122605479493652) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3359031) (lf 111063962566726) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4764917767) (lf 3309933) (lf 4764917767) (lf 4764917767)) (node (lf 10920940896786378440712) (lf 864774695634239512) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 133605092909203) (lf 9150503894947532996662) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130803) (lf 1044946171204460618) (lf 16712130803) (lf 16712130803))) (node (node (lf 9346855575561) (lf 85764591607836) (lf 9346855575561) (lf 9346855575561)) (node (lf 135801968320663) (lf 9150368772665060474908) (lf 135801968320663) (lf 135801968320663)) (node (lf 12839492374438441861196) (lf 117661435084876) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 17249050845) (lf 1044909887589253128) (lf 17249050845) (lf 17249050845))) (node (node (lf 48929945346069) (lf 963882481382768716) (lf 48929945346069) (lf 48929945346069)) (node (lf 1581121) (lf 123151745187880) (lf 1581121) (lf 1581121)) (node (lf 16443547845) (lf 12818907144) (lf 16443547845) (lf 16443547845)) (node (lf 3178765) (lf 882786898073387028) (lf 3178765) (lf 3178765))) (node (node (lf 188431) (lf 9664102416) (lf 188431) (lf 188431)) (node (lf 8634058124478226456770) (lf 9150512897748741242926) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040943791) (lf 14966898758) (lf 16040943791) (lf 16040943791)) (node (lf 3547567) (lf 15570108504) (lf 3547567) (lf 3547567)))) (node (node (node (lf 22541129293829) (lf 3375481) (lf 22541129293829) (lf 22541129293829)) (node (lf 12953444497) (lf 7527136356769936703512) (lf 12953444497) (lf 12953444497)) (node (lf 103367511432038389123694614) (lf 8043645209526441345082) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 66527500640313) (lf 134155384815704) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5570453523) (lf 1335336) (lf 5570453523) (lf 5570453523)) (node (lf 66524279136281) (lf 7600923335263932383260) (lf 66524279136281) (lf 66524279136281)) (node (lf 1826911) (lf 9298276018015710412876) (lf 1826911) (lf 1826911)) (node (lf 2105583) (lf 14764703756) (lf 2105583) (lf 2105583))) (node (node (lf 101715631349909) (lf 15033720928) (lf 101715631349909) (lf 101715631349909)) (node (lf 1663171) (lf 12885426216) (lf 1663171) (lf 1663171)) (node (lf 1908841) (lf 122605478772748) (lf 1908841) (lf 1908841)) (node (lf 3490073) (lf 134151559610406) (lf 3490073) (lf 3490073))) (node (node (lf 1826959) (lf 7600977371862391160848) (lf 1826959) (lf 1826959)) (node (lf 12249124504285601153092) (lf 1135007169977434164) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1974511) (lf 16375513183) (lf 1974511) (lf 1974511)) (node (lf 3260747) (lf 7248478250) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1138821) (lf 3391835) (lf 7748542345840383574084) (lf 1138821)) (node (lf 15101075617) (lf 9150593946049359642640) (lf 15101075617) (lf 15101075617)) (node (lf 16040714383) (lf 1008918473160097844) (lf 16040714383) (lf 16040714383)) (node (lf 16846315699) (lf 1044940129259290680) (lf 16846315699) (lf 16846315699))) (node (node (lf 13624369291) (lf 734172510832263184) (lf 13624369291) (lf 13624369291)) (node (lf 837769598262853778) (lf 123155503644696) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 104576584825608357357961290) (lf 7896134310629814681664) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8389615675) (lf 91268592222216) (lf 8389615675) (lf 8389615675))) (node (node (lf 10182836929063844724740) (lf 123156241842228) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 136352328261784) (lf 117658213859356) (lf 136352328261784) (lf 136352328261784)) (node (lf 942181) (lf 131956025983066) (lf 942181) (lf 942181)) (node (lf 8657969249) (lf 909835981346619404) (lf 8657969249) (lf 8657969249))) (node (node (lf 12550627475) (lf 684626310882066448) (lf 12550627475) (lf 12550627475)) (node (lf 15503909063) (lf 16107044904) (lf 15503909063) (lf 15503909063)) (node (lf 7315742763) (lf 882786897200971796) (lf 7315742763) (lf 7315742763)) (node (lf 3326251) (lf 115461069619256) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630618117) (lf 3195235) (lf 1044946171472969802) (lf 4630618117)) (node (lf 127005875364007) (lf 10200875032) (lf 127005875364007) (lf 127005875364007)) (node (lf 1728595) (lf 1135026961187029044) (lf 1728595) (lf 1728595)) (node (lf 138555110105330) (lf 122608834773062) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 5301739535) (lf 1134996725959720976) (lf 5301739535) (lf 5301739535)) (node (lf 65424767508531) (lf 819740897712603164) (lf 65424767508531) (lf 65424767508531)) (node (lf 9224371956382669815962) (lf 8855419045659984740416) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329366109) (lf 7231952413996934955016) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5838921751) (lf 963875884313002048) (lf 5838921751) (lf 5838921751)) (node (lf 1581213) (lf 927837185984806952) (lf 1581213) (lf 1581213)) (node (lf 1990851) (lf 9298167939321234718810) (lf 1990851) (lf 1990851)) (node (lf 3227907) (lf 97866467393556) (lf 3227907) (lf 3227907))) (node (node (lf 10537361557) (lf 837748699420753936) (lf 10537361557) (lf 10537361557)) (node (lf 99740291233317385855918146) (lf 102266258800686) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1957999) (lf 1564714) (lf 1957999) (lf 1957999)) (node (lf 3359035) (lf 13288439878) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208302727) (lf 3408241) (lf 11208302727) (lf 11208302727)) (node (lf 10994736881380117200906) (lf 1008889885857579032) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1089988771729391762) (lf 119858981978166) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880279) (lf 115455096979538) (lf 16577880279) (lf 16577880279))) (node (node (lf 1224996691971784716) (lf 864780749122306076) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 9076653869361651826838) (lf 927827290380206108) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709890977949) (lf 136353133035596) (lf 123709890977949) (lf 123709890977949)) (node (lf 1056887) (lf 882786895388639244) (lf 1056887) (lf 1056887))) (node (node (lf 48929945329673) (lf 981897979403911246) (lf 48929945329673) (lf 48929945329673)) (node (lf 1441222253865320480) (lf 12214255656) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7047274535) (lf 828737102455177224) (lf 7047274535) (lf 7047274535)) (node (lf 3326221) (lf 81371108933652) (lf 3326221) (lf 3326221))) (node (node (lf 1319063) (lf 7896026197850478526480) (lf 1319063) (lf 1319063)) (node (lf 8634058124478159274122) (lf 123156980039726) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8855513644349823500462) (lf 14966997074) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3260741) (lf 14764834908) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9740061028098481635332) (lf 3539321) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1974417) (lf 8043645190834743672856) (lf 1974417) (lf 1974417)) (node (lf 999917328870719638) (lf 8265069188806141919290) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905775554793) (lf 122610311331932) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14161191059) (lf 131952334995496) (lf 14161191059) (lf 14161191059)) (node (lf 31339638497305) (lf 8265006121918684200988) (lf 31339638497305) (lf 31339638497305)) (node (lf 778319) (lf 131955220676686) (lf 778319) (lf 778319)) (node (lf 2056431) (lf 828753594659684364) (lf 2056431) (lf 2056431))) (node (node (lf 720660063086346376) (lf 16107462768) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1459208065340948484) (lf 1080969471201902632) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 62129454227497) (lf 122606686879756) (lf 62129454227497) (lf 62129454227497)) (node (lf 3490077) (lf 13288128554) (lf 3490077) (lf 3490077))) (node (node (lf 2214830097) (lf 113259361976336) (lf 2214830097) (lf 2214830097)) (node (lf 14832738507) (lf 12482723892) (lf 14832738507) (lf 14832738507)) (node (lf 1990771) (lf 1004410480183771174) (lf 1990771) (lf 1990771)) (node (lf 3359055) (lf 8117450199120411656248) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1204359) (lf 3539291) (lf 9002920942854914785348) (lf 1204359)) (node (lf 352291) (lf 7084252369413516525592) (lf 352291) (lf 352291)) (node (lf 15101190349) (lf 1008919572671742004) (lf 15101190349) (lf 15101190349)) (node (lf 68727597867123) (lf 1004418178778546244) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 15944059559941) (lf 864780748316999696) (lf 15944059559941) (lf 15944059559941)) (node (lf 8929061901273685835922) (lf 8043744270026546003992) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003542139091) (lf 9150512907644345892928) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599027) (lf 107761266884616) (lf 16980599027) (lf 16980599027))) (node (node (lf 702645114753925252) (lf 13087719478) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 11585104751532957909018) (lf 136349911810076) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 942115) (lf 136354475212896) (lf 942115) (lf 942115)) (node (lf 17249050865) (lf 990902974870536204) (lf 17249050865) (lf 17249050865))) (node (node (lf 14698373275) (lf 83572547584016) (lf 14698373275) (lf 14698373275)) (node (lf 1908935) (lf 1008923970718318632) (lf 1908935) (lf 1908935)) (node (lf 16040943819) (lf 909808494965243924) (lf 16040943819) (lf 16040943819)) (node (lf 3506479) (lf 12348915768) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13221666949) (lf 3342691) (lf 1098999263142838360) (lf 13221666949)) (node (lf 1035927981061849222) (lf 1116976278524985368) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 63228026183699) (lf 7527109351664846848054) (lf 63228026183699) (lf 63228026183699)) (node (lf 2023543) (lf 108858899685446) (lf 2023543) (lf 2023543))) (node (node (lf 13892722831) (lf 864780748853870616) (lf 13892722831) (lf 13892722831)) (node (lf 93696104730989123407757334) (lf 927827290380107804) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555816989) (lf 9298167925027583557696) (lf 53332555816989) (lf 53332555816989)) (node (lf 14020102025499227553884) (lf 828737104132898824) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 14429659287) (lf 1080969474624847936) (lf 14429659287) (lf 14429659287)) (node (lf 532543) (lf 100059182432296) (lf 532543) (lf 532543)) (node (lf 7315726437) (lf 9298276037806919712880) (lf 7315726437) (lf 7315726437)) (node (lf 3318163) (lf 111060607123476) (lf 3318163) (lf 3318163))) (node (node (lf 14832378013) (lf 9664004112) (lf 14832378013) (lf 14832378013)) (node (lf 99740291233317385788735498) (lf 8265006131814288850990) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584210991) (lf 12348547128) (lf 7584210991) (lf 7584210991)) (node (lf 3522875) (lf 120959835799626) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13355901063) (lf 3506545) (lf 13355901063) (lf 13355901063)) (node (lf 11745419407) (lf 7084369463003828371480) (lf 11745419407) (lf 11745419407)) (node (lf 48934106587207) (lf 138550679928886) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577650871) (lf 1044950569250971730) (lf 16577650871) (lf 16577650871))) (node (node (lf 1187983) (lf 981874339434151964) (lf 1187983) (lf 1187983)) (node (lf 31339772813353) (lf 1080949679992504348) (lf 31339772813353) (lf 31339772813353)) (node (lf 139103322218701) (lf 8855401037858544992332) (lf 139103322218701) (lf 139103322218701)) (node (lf 1007727) (lf 11140382732) (lf 1007727) (lf 1007727))) (node (node (lf 84628054144109948558278664) (lf 1135020366734786638) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 12953526433) (lf 864793387331960872) (lf 12953526433) (lf 12953526433)) (node (lf 15638257863) (lf 909801897895477256) (lf 15638257863) (lf 15638257863)) (node (lf 3457297) (lf 107763280150566) (lf 3457297) (lf 3457297))) (node (node (lf 1269911) (lf 7600923328666862616592) (lf 1269911) (lf 1269911)) (node (lf 42336231399437) (lf 8265105211006091182126) (lf 42336231399437) (lf 42336231399437)) (node (lf 13577380161132323242088) (lf 14764728412) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3211591) (lf 16375513196) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10268778631) (lf 3391869) (lf 10268778631) (lf 10268778631)) (node (lf 63225610018867) (lf 9298023787849274884120) (lf 63225610018867) (lf 63225610018867)) (node (lf 66526963769431) (lf 136351925076026) (lf 66526963769431) (lf 66526963769431)) (node (lf 141303956283577) (lf 9126903816) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14161240211) (lf 11677319203) (lf 14161240211) (lf 14161240211)) (node (lf 66524816023593) (lf 7600977378459460927516) (lf 66524816023593) (lf 66524816023593)) (node (lf 1827023) (lf 8265105228598277226574) (lf 1827023) (lf 1827023)) (node (lf 2023615) (lf 101160975794188) (lf 2023615) (lf 2023615))) (node (node (lf 828750302635262088) (lf 16644333688) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 15369609413) (lf 13690830888) (lf 15369609413) (lf 15369609413)) (node (lf 13282160193960349040680) (lf 122608834625548) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3473695) (lf 16375513130) (lf 3473695) (lf 3473695))) (node (node (lf 4362346521) (lf 9298086833846011674640) (lf 4362346521) (lf 4362346521)) (node (lf 1695823) (lf 918839882200645684) (lf 1695823) (lf 1695823)) (node (lf 7986896947) (lf 1004423674323501094) (lf 7986896947) (lf 7986896947)) (node (lf 3539279) (lf 8117477220718175928376) (lf 3539279) (lf 3539279)))))) (node (node (node (node (node (lf 548869) (lf 3473751) (lf 101162318233656) (lf 548869)) (node (lf 10805813401) (lf 136349106503696) (lf 10805813401) (lf 10805813401)) (node (lf 12322920488879339945998) (lf 1008911876090232884) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577896691) (lf 1004410480989077554) (lf 16577896691) (lf 16577896691))) (node (node (lf 1812045835) (lf 3383707) (lf 1812045835) (lf 1812045835)) (node (lf 63225878470707) (lf 8855355973274968883224) (lf 63225878470707) (lf 63225878470707)) (node (lf 1549291054346977304) (lf 7896125303430559924288) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 1153058410315284664) (lf 909801896485683208) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 29138736029715) (lf 102265520603188) (lf 29138736029715) (lf 29138736029715)) (node (lf 136901614297241) (lf 9298077833243826683932) (lf 136901614297241) (lf 136901614297241)) (node (lf 12987084341976450695200) (lf 9298167932724164952142) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067577) (lf 891820483057057804) (lf 8658067577) (lf 8658067577))) (node (node (lf 3959644179) (lf 1135024764781297750) (lf 3959644179) (lf 3959644179)) (node (lf 47834057990151) (lf 1135019264605519912) (lf 47834057990151) (lf 47834057990151)) (node (lf 136905372803301) (lf 122610311200780) (lf 136905372803301) (lf 136905372803301)) (node (lf 3309863) (lf 11946098738) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597587) (lf 3408225) (lf 1044942872938086468) (lf 1597587)) (node (lf 30239724216359) (lf 8264843990133075312664) (lf 30239724216359) (lf 30239724216359)) (node (lf 1843405) (lf 15033172020) (lf 1843405) (lf 1843405)) (node (lf 13724936103172250681444) (lf 107759388057668) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 9887797112474236461066) (lf 9664225296) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 1387139475112869908) (lf 8855446045267516456984) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 120410684874907) (lf 131954281152576) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846315707) (lf 120955406614536) (lf 16846315707) (lf 16846315707))) (node (node (lf 85772108734596) (lf 1080966176089964602) (lf 85772108734596) (lf 85772108734596)) (node (lf 138001260109979) (lf 9298140883638609985564) (lf 138001260109979) (lf 138001260109979)) (node (lf 1876163) (lf 8265123247394833252438) (lf 1876163) (lf 1876163)) (node (lf 17248952545) (lf 7248478220) (lf 17248952545) (lf 17248952545))) (node (node (lf 18143888187405) (lf 7084252365015470014480) (lf 18143888187405) (lf 18143888187405)) (node (lf 15637979273) (lf 1135030259721961512) (lf 15637979273) (lf 15637979273)) (node (lf 68727060930637) (lf 122605479329812) (lf 68727060930637) (lf 68727060930637)) (node (lf 3375413) (lf 127556503011396) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4764803079) (lf 3195245) (lf 4764803079) (lf 4764803079)) (node (lf 57728185999369) (lf 8264925054926368129048) (lf 57728185999369) (lf 57728185999369)) (node (lf 102158438020456222074355730) (lf 9150449851752004452406) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7986896951) (lf 122609103208522) (lf 7986896951) (lf 7986896951))) (node (node (lf 13892968591) (lf 963877532842246168) (lf 13892968591) (lf 13892968591)) (node (lf 135802102669479) (lf 1116978477548240924) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332555702301) (lf 7896134317226884448332) (lf 53332555702301) (lf 53332555702301)) (node (lf 16980599005) (lf 8560199052099731406856) (lf 16980599005) (lf 16980599005))) (node (node (lf 14429905047) (lf 13690830883) (lf 14429905047) (lf 14429905047)) (node (lf 1564859) (lf 426024) (lf 1564859) (lf 1564859)) (node (lf 7852564549) (lf 134155384815679) (lf 7852564549) (lf 7852564549)) (node (lf 3260681) (lf 747678909252026388) (lf 3260681) (lf 3260681))) (node (node (lf 221207) (lf 1134986279256391696) (lf 221207) (lf 221207)) (node (lf 129207314800843) (lf 8265060175009817395246) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194319) (lf 14966882372) (lf 16175194319) (lf 16175194319)) (node (lf 3473729) (lf 127557442535506) (lf 3473729) (lf 3473729)))) (node (node (node (lf 22541129293831) (lf 3277173) (lf 22541129293831) (lf 22541129293831)) (node (lf 1581231) (lf 7084387477402337886232) (lf 1581231) (lf 1581231)) (node (lf 65426781003847) (lf 9298276005921082507318) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528305946681) (lf 122610311200856) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 3422724115) (lf 105564055535656) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023607) (lf 7084387479601361141788) (lf 66524816023607) (lf 66524816023607)) (node (lf 9298167940976811278492) (lf 9150593979034708475980) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 115457138689183988937637950) (lf 13556596748) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 101715094462613) (lf 14631067738) (lf 101715094462613) (lf 101715094462613)) (node (lf 680003) (lf 1135009369000722472) (lf 680003) (lf 680003)) (node (lf 16577781927) (lf 1044909887320743944) (lf 16577781927) (lf 16577781927)) (node (lf 3293461) (lf 120957419880486) (lf 3293461) (lf 3293461))) (node (node (lf 1564823) (lf 8855301925681393827856) (lf 1564823) (lf 1564823)) (node (lf 51132458639373) (lf 12214255668) (lf 51132458639373) (lf 51132458639373)) (node (lf 1657395039200706664) (lf 884831) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3162443) (lf 1098979471933243434) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 286739) (lf 3277145) (lf 1098979471933669432) (lf 286739)) (node (lf 10805780625) (lf 8265123208911926280208) (lf 10805780625) (lf 10805780625)) (node (lf 13893197967) (lf 927853678659469364) (lf 13893197967) (lf 13893197967)) (node (lf 16577880275) (lf 1099000916571226162) (lf 16577880275) (lf 16577880275))) (node (node (lf 2885902347) (lf 3539327) (lf 2885902347) (lf 2885902347)) (node (lf 92487031319405306755432466) (lf 8265069170114444247064) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 51133398278219) (lf 9150503900445091135552) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056315) (lf 74774038544392) (lf 2056315) (lf 2056315))) (node (node (lf 29138736029701) (lf 113260637044788) (lf 29138736029701) (lf 29138736029701)) (node (lf 1116998273120780440) (lf 8265069172313467502620) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1153045214564941984) (lf 136353804124246) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658034801) (lf 990899676335603724) (lf 8658034801) (lf 8658034801))) (node (node (lf 10537361547) (lf 1117024659922944112) (lf 10537361547) (lf 10537361547)) (node (lf 12027736546106338197510) (lf 14362001448) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1117024664621465828) (lf 14966489108) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3244331) (lf 107764488110136) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1409359877) (lf 3514795) (lf 945866979670638666) (lf 1409359877)) (node (lf 88859811120682653817520134) (lf 837753097467265048) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1843345) (lf 981902372551442484) (lf 1843345) (lf 1843345)) (node (lf 139104933028069) (lf 1004413780866187334) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1140973579) (lf 1008895936393117712) (lf 1140973579) (lf 1140973579)) (node (lf 1387172460663054356) (lf 9298239960631389061144) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 8191345281055680184474) (lf 8855401031261475225664) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9298289549712696230074) (lf 6789149491433807593480) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3691192343) (lf 927847081589628992) (lf 3691192343) (lf 3691192343)) (node (lf 1532061) (lf 95661001654312) (lf 1532061) (lf 1532061)) (node (lf 1892515) (lf 9150666042126304673878) (lf 1892515) (lf 1892515)) (node (lf 3187075) (lf 134148204101644) (lf 3187075) (lf 3187075))) (node (node (lf 10478164982626875818004) (lf 8855139796094808195088) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 50033081294923) (lf 963865983540690990) (lf 50033081294923) (lf 50033081294923)) (node (lf 13429788193594314408012) (lf 1099000914557960212) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3424567) (lf 13288276038) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4765048839) (lf 3342701) (lf 4765048839) (lf 4765048839)) (node (lf 1333122668064743432) (lf 918817891967991832) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 133605361344659) (lf 113261912113206) (lf 133605361344659) (lf 133605361344659)) (node (lf 16712130791) (lf 111057922941002) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143082815497) (lf 85766403588124) (lf 18143082815497) (lf 18143082815497)) (node (lf 7010591510958326464662) (lf 819740897712701468) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12839366271999406604316) (lf 119860458373196) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 16980549853) (lf 9932275724) (lf 16980549853) (lf 16980549853))) (node (node (lf 48929945346057) (lf 1008918477656555596) (lf 48929945346057) (lf 48929945346057)) (node (lf 1441187619047669792) (lf 138546787024936) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 134155989721284) (lf 9127583752) (lf 134155989721284) (lf 134155989721284)) (node (lf 3195149) (lf 909808494495481876) (lf 3195149) (lf 3195149))) (node (node (lf 778255) (lf 963849490866274320) (lf 778255) (lf 778255)) (node (lf 8043708269824413548682) (lf 9298086850338686091310) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040911055) (lf 13557555274) (lf 16040911055) (lf 16040911055)) (node (lf 3178821) (lf 884824) (lf 3178821) (lf 3178821)))) (node (node (node (lf 22541666230281) (lf 3424633) (lf 22541666230281) (lf 22541666230281)) (node (lf 16174817455) (lf 7600923333064909127704) (lf 16174817455) (lf 16174817455)) (node (lf 135804116164759) (lf 9298023806540972556346) (lf 135804116164759) (lf 135804116164759)) (node (lf 113643749955258445950943288) (lf 1044956066809110620) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10134659219) (lf 123151745089571) (lf 10134659219) (lf 10134659219)) (node (lf 35737953542185) (lf 105563585773596) (lf 35737953542185) (lf 35737953542185)) (node (lf 794719) (lf 117661569302606) (lf 794719) (lf 794719)) (node (lf 2105567) (lf 15570108428) (lf 2105567) (lf 2105567))) (node (node (lf 101715094446217) (lf 15033172035) (lf 101715094446217) (lf 101715094446217)) (node (lf 1728707) (lf 963875879145439272) (lf 1728707) (lf 1728707)) (node (lf 66528037642343) (lf 1564684) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375389) (lf 11945787434) (lf 3375389) (lf 3375389))) (node (node (lf 8191210140627507527822) (lf 112159850332176) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12249124504285601153036) (lf 864793387331960884) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 17248952553) (lf 16376389748) (lf 17248952553) (lf 17248952553)) (node (lf 3293515) (lf 828760195219259442) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1204357) (lf 3440987) (lf 909834882774548548) (lf 1204357)) (node (lf 8265006124671490523280) (lf 9298167898639304491024) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 131405532717255) (lf 1080976068271767604) (lf 131405532717255) (lf 131405532717255)) (node (lf 16309182643) (lf 1099000916973879352) (lf 16309182643) (lf 16309182643))) (node (node (lf 111061010333835) (lf 89619861766160) (lf 111061010333835) (lf 111061010333835)) (node (lf 1089973376620322978) (lf 131951596797976) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 104576584825608357357961242) (lf 8043708263219759530048) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255332411) (lf 9127149576) (lf 8255332411) (lf 8255332411))) (node (node (lf 10182836931262867980292) (lf 131952334995508) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1531963) (lf 119857237147676) (lf 1531963) (lf 1531963)) (node (lf 876647) (lf 136354072559706) (lf 876647) (lf 876647)) (node (lf 8657969217) (lf 108858899480588) (lf 8657969217) (lf 8657969217))) (node (node (lf 14698111123) (lf 684626311687372816) (lf 14698111123) (lf 14698111123)) (node (lf 14430036103) (lf 16643981352) (lf 14430036103) (lf 14430036103)) (node (lf 7449960523) (lf 1004410478975811604) (lf 7449960523) (lf 7449960523)) (node (lf 3359023) (lf 12348751928) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4630683653) (lf 3228003) (lf 1098989367538319434) (lf 4630683653)) (node (lf 819750800901554310) (lf 963853888912687128) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 63228026216531) (lf 1080987063388209204) (lf 63228026216531) (lf 63228026216531)) (node (lf 136355885498596) (lf 990900776048754758) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 5301985295) (lf 734172511369134104) (lf 5301985295) (lf 5301985295)) (node (lf 65424767508503) (lf 837755296490520604) (lf 65424767508503) (lf 65424767508503)) (node (lf 1810525) (lf 9150566950839874437184) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658419804) (lf 7305739390291907379208) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10268893331) (lf 981890282822516800) (lf 10268893331) (lf 10268893331)) (node (lf 2072769) (lf 11677319208) (lf 2072769) (lf 2072769)) (node (lf 1990819) (lf 9150666047623862812768) (lf 1990819) (lf 1990819)) (node (lf 3260675) (lf 101165002326036) (lf 3260675) (lf 3260675))) (node (node (lf 121506572230805) (lf 864770297587630096) (lf 121506572230805) (lf 121506572230805)) (node (lf 99739700883462732043010058) (lf 7527136368864564609070) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584211051) (lf 1826858) (lf 7584211051) (lf 7584211051)) (node (lf 3391803) (lf 134153707094086) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11208351879) (lf 3441009) (lf 11208351879) (lf 11208351879)) (node (lf 1433647) (lf 1080947480969248792) (lf 1433647) (lf 1433647)) (node (lf 1089990970752647314) (lf 123157516910646) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880247) (lf 122609640079442) (lf 16577880247) (lf 16577880247))) (node (node (lf 1224996691971784712) (lf 927831143905607708) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 9076653868811560468630) (lf 10469408796) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103053766861) (lf 138552156323916) (lf 139103053766861) (lf 139103053766861)) (node (lf 1056879) (lf 909808493555515404) (lf 1056879) (lf 1056879))) (node (node (lf 48932092846101) (lf 1008919577168183374) (lf 48932092846101) (lf 48932092846101)) (node (lf 1581241) (lf 1008906378532012072) (lf 1581241) (lf 1581241)) (node (lf 6912794663) (lf 860288693024784392) (lf 6912794663) (lf 6912794663)) (node (lf 3375377) (lf 11140415526) (lf 3375377) (lf 3375377))) (node (node (lf 1319055) (lf 9150404794865009737744) (lf 1319055) (lf 1319055)) (node (lf 1679437) (lf 131953073193006) (lf 1679437) (lf 1679437)) (node (lf 1974385) (lf 1564760) (lf 1974385) (lf 1974385)) (node (lf 3293509) (lf 134155183489116) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9740061028098951421958) (lf 3187075) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 131954281660560) (lf 8265006119719660945432) (lf 131954281660560) (lf 131954281660560)) (node (lf 1108007568553951382) (lf 119859250413626) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905775554745) (lf 1099000919389798492) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12013723795) (lf 138546786926627) (lf 12013723795) (lf 12013723795)) (node (lf 66524279119913) (lf 8855301932278463594524) (lf 66524279119913) (lf 66524279119913)) (node (lf 1843423) (lf 136353267253326) (lf 1843423) (lf 1843423)) (node (lf 2056415) (lf 1044926379994693644) (lf 2056415) (lf 2056415))) (node (node (lf 828750302635278484) (lf 16107044931) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 11953940561512599404548) (lf 1116998268757737512) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 66527500738601) (lf 122607894986764) (lf 66527500738601) (lf 66527500738601)) (node (lf 3522845) (lf 720938) (lf 3522845) (lf 3522845))) (node (node (lf 4362346525) (lf 7896134284241535614992) (lf 4362346525) (lf 4362346525)) (node (lf 121509793849541) (lf 981886979388424244) (lf 121509793849541) (lf 121509793849541)) (node (lf 7852679251) (lf 1004413778718703654) (lf 7852679251) (lf 7852679251)) (node (lf 3408207) (lf 882806689282687032) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1335431) (lf 3244381) (lf 945863681135755332) (lf 1335431)) (node (lf 417827) (lf 7526974227183351070744) (lf 417827) (lf 417827)) (node (lf 1843407) (lf 1080977167783411764) (lf 1843407) (lf 1843407)) (node (lf 68727329415221) (lf 122608700555332) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 42332338626565) (lf 864770297789153296) (lf 42332338626565) (lf 42332338626565)) (node (lf 31339638579221) (lf 8265105198911463276568) (lf 31339638579221) (lf 31339638579221)) (node (lf 121510733439131) (lf 9298086860234290741312) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599019) (lf 108860778528776) (lf 16980599019) (lf 16980599019))) (node (node (lf 702645114753925252) (lf 1008906383028650038) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 11585104751532957843482) (lf 138548935098396) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 106994141370981130044981282) (lf 138553498501216) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050849) (lf 111057922768908) (lf 17249050849) (lf 17249050849))) (node (node (lf 8043618171440365453450) (lf 7895891089861657165840) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1630345) (lf 1135024762163740712) (lf 1630345) (lf 1630345)) (node (lf 16846250187) (lf 1004413777510744084) (lf 16846250187) (lf 16846250187)) (node (lf 3522863) (lf 134152767569976) (lf 3522863) (lf 3522863)))) (node (node (node (lf 107762072748165) (lf 3178857) (lf 134148204101720) (lf 107762072748165)) (node (lf 8486322024707295297670) (lf 1134990677302902808) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12470512453668972421186) (lf 102266795671606) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8121147507) (lf 122608834936902) (lf 8121147507) (lf 8121147507))) (node (node (lf 11745222795) (lf 918823944382414872) (lf 11745222795) (lf 11745222795)) (node (lf 101717107957927) (lf 10469310492) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718605901) (lf 9150666030031676768320) (lf 68725718605901) (lf 68725718605901)) (node (lf 14020088513050675347548) (lf 8117396129536604045320) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12282159251) (lf 1080969471201927232) (lf 12282159251) (lf 12282159251)) (node (lf 516155) (lf 102258474123304) (lf 516155) (lf 516155)) (node (lf 7852597349) (lf 1826879) (lf 7852597349) (lf 7852597349)) (node (lf 3326211) (lf 9932832788) (lf 3326211) (lf 3326211))) (node (node (lf 14832345237) (lf 981863889644093456) (lf 14832345237) (lf 14832345237)) (node (lf 120410416455883) (lf 9298023799943902789678) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449927727) (lf 12819300408) (lf 7449927727) (lf 7449927727)) (node (lf 3350935) (lf 127556905664586) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13356032135) (lf 3539313) (lf 13356032135) (lf 13356032135)) (node (lf 16040452263) (lf 7527091320773662916632) (lf 16040452263) (lf 16040452263)) (node (lf 65426915254355) (lf 8265123229802647207990) (lf 65426915254355) (lf 65426915254355)) (node (lf 2039929) (lf 115455969452114) (lf 2039929) (lf 2039929))) (node (node (lf 1187977) (lf 1080953531236483100) (lf 1187977) (lf 1187977)) (node (lf 31339772813337) (lf 1134992876326256668) (lf 31339772813337) (lf 31339772813337)) (node (lf 139103322218653) (lf 9150548943038434689100) (lf 139103322218653) (lf 139103322218653)) (node (lf 1007711) (lf 11945787404) (lf 1007711) (lf 1007711))) (node (node (lf 84628054252200188107210772) (lf 14362001443) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1597507) (lf 918836583665713192) (lf 1597507) (lf 1597507)) (node (lf 15638257831) (lf 945830694914506760) (lf 15638257831) (lf 15638257831)) (node (lf 3490065) (lf 108862791794726) (lf 3490065) (lf 3490065))) (node (node (lf 1269903) (lf 105562780467216) (lf 1269903) (lf 1269903)) (node (lf 59929625469003) (lf 9150548926545760272430) (lf 59929625469003) (lf 59929625469003)) (node (lf 13577380161132323242088) (lf 14967079004) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3227975) (lf 801731996492840998) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10268778629) (lf 3416479) (lf 10268778629) (lf 10268778629)) (node (lf 32439150206995) (lf 7600977376260437671960) (lf 32439150206995) (lf 32439150206995)) (node (lf 53332287348761) (lf 138550948364346) (lf 53332287348761) (lf 53332287348761)) (node (lf 136905641238713) (lf 747672307484426248) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14161436819) (lf 11678277678) (lf 14161436819) (lf 14161436819)) (node (lf 66524816023577) (lf 112160655638556) (lf 66524816023577) (lf 66524816023577)) (node (lf 1843297) (lf 8265123242996786741326) (lf 1843297) (lf 1843297)) (node (lf 1958111) (lf 990893079265738764) (lf 1958111) (lf 1958111))) (node (node (lf 1269787) (lf 16644595832) (lf 1269787) (lf 1269787)) (node (lf 13758931077) (lf 963882476215304232) (lf 13758931077) (lf 13758931077)) (node (lf 13282196222757368004648) (lf 122609103093772) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3490079) (lf 101167015591986) (lf 3490079) (lf 3490079))) (node (node (lf 6509830169) (lf 117657408552976) (lf 6509830169) (lf 6509830169)) (node (lf 61028197556295) (lf 927847081589604404) (lf 61028197556295) (lf 61028197556295)) (node (lf 8255332435) (lf 1044957720237375526) (lf 8255332435) (lf 8255332435)) (node (lf 3162451) (lf 909828287046959160) (lf 3162451) (lf 3162451)))))))
set_option maxRecDepth 524288 in
private def p32072 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d9e3b38868a2e3015c8b3823aa2df159c2af8684a2db084c0bd516b8336049a857c055215d098e381826303dd45a602f85690731459e06180bf00510de61b08378a2cb0d24329813b05a5458e27787190a0911561b78454a2c304f48a7515f83ee45760c181aea2b707e441881af0eef1f343bb450989de14222e1c5c50b8614e28acc34902760b3a8abc82910df21c44374a5d94ba455c51882e71459455e17f82ed16a1297618082eb05fa29728aac55f0b1d3c861ed83e91e41454e37586f30da145461b08037022a44541bc44558c2e11528a7c4fb0cb20e5423c514d842605da22ac0ff08a9452e1d5840b0731452627b82130e3e143a8a3c1d303ba05ca8a2c45708a2050423c51438426143a8a0c5950112147c129883d0f2b1efc3ca513f81ea115a08fc039023e44f600e8082a277015411e513989f213ec22851378ace158c381428d843e0a3289ac20702e544ce1b780f508a942f638e90bca2630dbc22a512f8aa6011c896c57f00ea44ae421874990461d22843c20f02f5413e110855f04711e5e84387969e5702cc12d4f1f8e0e188c35d4f1d94ca3c22788c5410afd3c3e2e885cd0a713c2610e808904a910461d5841107313b4e82783aa9817302c0ac81551da5302e77e81531db12fae5f58c0b1e1e0f6c7954c0b97d6302c1ec8f1098170f7c5f5cf1f1e3a0f947844a65a0fe1d3252cca6514b2302c5f282ff17d5302e17282ed181529665328a5914960b9c52651298de61ba434551278e121aea892c13d08ed448e1a386090c1a0ca2812c3e107ba4092890c03506f5447e0e981dd02e9447610e809104a90dee2a2837a8e5f0fa42a2859506c2087404480350e5d1f5e41187d6a237074c0ee817a8ecf208c3b351198bde17ac38151178d9e18d288ac7d90ed31efc3b451138a5614b435750558ad24152888c5bd068602cc12c510f8e121a4c2d384bf0d7a44362f1910b90fa21fc42a43558e160cf41028354a2131c341a9510789de1c542835105a1b21c6c381510386d613f427d8398a20319e43408702a1ff024412947a190ee1e8287ecf8f04823d720becfa90a863eaa0bcc17903aa05f287dc0ff08b10aee1a082baa1f31d0c3e850f788fe2a02822c33d20890dde0188376a1eb0dac02c80c7073143ce15f9054a1e311fc54d50ef8326063c1e750ed867a1c5486290cb21d71f04874c8870f2d439e2778507035a439641390e390fe1dc2870c13d02f5437e38a84ef0b76102486ec5e521b7421c3fa50d98d3e1a7429c50d78b3a175211dc221047541561109054a1ab167c1e883cd00461a9429c50d38a9219fc2c750d183920352867c185093143362de85e4a19716f4113825aa19313bc10290450a0e431e3e4882d905e20b2862c34105c64112861c13b04220c0c0bd50c18d36062c18e50bf868e1aac85ec5c30e0542ee27c83470d5a1c0a85cc61701fe0a6285bc2a301ce045a85ac2fb05d23102859c557009e0e423a1c8790e8542c62b683aaa15f017c1d5468d8d461c0a344c68d0dd61a22856c71d0da142ae35a83eb0b6142a63ed87cea14f0d841bd50a58b2a16b2851c3770b6242863e9884990d621223c5c3e91df91ce639c88670c551cbe12a878b0e5e1f3c1bd509f8cba051c16947e78fce21dc3e7437386c20dca0b5c16b02ca07ba84ec547006e0dea84dc6150d5a0a6a84cc65d028e11da3acc6bb01ae21f443f87588ecb21443b250978fce21dc3a650958cea19ec381509383520fac05548738eda20bc43941278d4212c2090c127002e04822d9c55f058a016c11e45af8b66144c2d75091a12205b408e509181de07bc0b3811ca11f164c1ef85b0a10314e42ea86090e0503be07880ef03dd1e0e2bf90810f05423627e85d308313fc61118ff0a117106c55e47e390461f8a844c6e70bca2214843c88710a5421643b87e687070da41c147db8e5e1f6a841c7db210321dc41f506986d241a283fc8770f1541f60108124800f00b4778802d00623b8c1b49071016a00ac0038003000241f41c183d707e60e6c7738ee50b260ee42a9838f0fba1fa283ec02d00623b8c2a68ef320e214f403680b520fe1cbc83e86631dd541fe01680311dc61f6c83b9062a0fb20fc2bf855320c541ee1ab8314a0f304f40f75075907e218c83a48038e72200a83bc007000221062a9838e8e671ccc42050758afe146431347a38e721e8a3eec7330fb941ce39e8792a0e300c40168ee307463bba837c5b120db1f9c43b8844a0d71c242f2478590f21e12834c54d07051fbe07981248e7b1cf43f750678e1e19c2832c8770f051e3e435878ea0c70e6c772506181ea049282fc0d920bb20ac3aec85b0eb9416e0a08145005104fe0a1813f0051416609c81370051415e05980d6a0ab017c11e5053867a0d5231dc0f3053118d631d85250c69311e62382f305b60bbc5ac4c47a0a6311c16e8b76a0a70b8417b8b5094cb299482982f905c22972829ca65188e0b7c53d4a6585e60b6c1788a64a0a3281c501847d13fd413e20d83989fe303cc306829899bf337c7fa83dd1ff9337e1f083e71fe12a265448ce708fe337a826c207027605ea825d04b1ffe0fa47f8504b87c60f747fb504980ae016c0f7437586c20dd2823d047209200b476750499d26411e01780331cf93c967928f2707ce40ea792c3e907ca3c92822c20506a5) (ReplayFast.packedGroup 6 0x1af4909c8670f85484608d81190051483e102917ea41b46a42f1520b8a1246040b048478e66211a8f6c71723d948263b5875aa40f07248f85205a0ba1422901d0e90ead48060f28172a3ff1a6c1d78498a3fb04fc16a51fb816e10228fcc1f7099245fa3d0c6ad096919260c081ae8b7f1a540c1833f09921c2c0fc84ef104a209c3da90e310ce0c7c18e81af03621af435d90a3011216542fc80e7014216b4422907f0f4220cc129828d0c9216fc41c51f782760b4a8fac3ad236b16ec8da51f3816647c682991bf01a947be2de91eda38e47ae42f85e2a3d3169c38484cb030a1a4c1d786bd239212628f3c6bd0eef1ddc44151e583161a6c18f477383621dcc06a51e3831612628f0c1bf02f246de8db8174a3bf075c0f28174a3bb04ec16a51db8abe476602a823aa3af464c28351d58abe08ea8e9c70d20a547460c984b2a39f16ec20351cd830a130c8e5c693093147263df88808bcf067435684b28bc3179c36b85e0a38f07dc8e2c71720a5470e05a90532383035c8dfc75f0f9146f638c9052a37743940d8517f8e3245fa8dcc179236f04ec18651b5816a101a8d9c8590bc946c60c181b0a35f06c48728506a35b1a84259485f8f96217a8d5c103038146a68d185088edb1db43e451a78b7617928d2c507234720b442e51a18b82096a8cfc55f2275467606b91090bc91dce3ae8772a337200c3ea51998d26125a8cbc1e502f5465628291938d7a46464338826a31f46248c6d05d01ad45fe82991758f9220b428351718f2a1e02029c05100a607ba8a5c73b0efd434686881b0a0bf417c8c4514583a220ea8a0c0d52243178c884c76110bd43fe00d8082a1cf151c8ba50d5872611e2867c69310b5432605a80d6a18b21642f150bd8f7a20c285bc0ff0c2e0a6a855c013003a0492851c6bb0a861af2131c34b04c5424e1b6914aa0eb08748a0505786de4512812c36121453cae110917e911f07e4873488d8a7e41d2445c22122e122260199092910f150c8554885867a432243fc3e3204921f61f4912090f31a7c85e487786863caa438c33d22110dee1b0837a86ef0d841bb486b8b3643fa42dc4f1219d21061b18840905f1c64862482386da435240dc037216d09661a1825884ab087412a4253843a094a1dec36507791f3610090568a0f13bc283438b86c60e2a1c8c36307210af61a082bc845f086c117422d843608b2118c21b0461096e1a1825a87730d941dc42b986820ae218dc33f0635094610e82508523087c148428f843e0a3a1a9c33d06a50d4619e8350869f0cf41a7444386ce110a1c6c36307190e3e1b1838e887f0d9c21f444786ce111a220c367088112662788498880f13d4203449589e212523bcc7cd0ef11f2e3e687ca8f7b1f343de47b38f9a1eca3cfc7cd0f3d1d863e6876083a320bc0e84775905e1dd23f9c82f0fe51fee41787fa8f7f20bc40d475f905e1d7a3b6c82f0ed900463df80108eab1efc3aa474b8f7e1d2a3d2c7bf0f491cee411873a8ea7208c3a9485990b621623fcc85b0ff11e6e42d879a8f5321c43d4480590e22012433c87f10f9205643f88148fe321fc3f847b790fe1eda41cc88710711cfe443873e9027221c40947f5910e1fd23dac8870f691eb644387ac90a32144433482190a22082407c851101d207e435881e8fd721ac3f5475190d61d42405c879101520ce43b88328e5b21dc39647ff90ee1ffa373c88b0dcd218644786e6907b2224373483b911a1b9a41cc8850dcd181643086048a3f20e428f4837906e147a41ac8350a3d20ce419851e8f0320f428f477f9076147a0e8c77f03a11df63be81d08ef31e040e8473f8ef20742008c73f00211cee39d80108e6f1cdc00847358e6a0042398c73100211cb639680108ee307e42778507104e21fc3b88183035e21f434a86bb104a221c3da82a30639462e01e838286330cfc18c431d867e0c7218fc33f063d125e278849688d713cc235446d89e611b2202c4f50809100e27a8402881313d420443b786ca0eda1ddc36507750ed61b283b4888b0d9c222450589de1412280c4ef0a01140e2778502a2d713e48b55163840a458a093c4f9024d450e27b9142a277088489d512589f6449289fc36f227d43ce2b490f2a313080c88350458e32411288ec59b223943be1b690eea1f7185c87d509d86c2427284dc2232135430619f90c0a1670d8c85942658696099220cc4fd083112b627c84ac87ab0db41ea43cf86da0f3a1e6c36d079918ee111863a85a30d2416842d586920b5216bc34905ad11461b7845086530d1c194423d844208f211cc221047108fe110823e852b088c14a429984460a6222cc36f08b1114e1b78452846f088411b447b89f611ea23cc4fb08f111de27d8476859f0d2416742d386920b4a14ec22305390a5e11182968537088c14d439986d60e621e8c36d07a10f4e1b683d288af0dbc22b447389f611ca23ac4fb08e9143e27b850e896b13e425a44b189f212c2257c4f9095d12ce27c84b2a2d30dac8b45165860e459289cc36f2271426627d9098a173088c85c509f8692427a2d9c2210b65461e01e9068a30b06fc090518382be4606414876b90e21daa8bfd055047a157c1d5477b8ef607428bec03706f145ee2a4858f22f314b4319478990e21e223d7c8710f5d45de02b81eea2eb18a41bc88698fae21a28b9c0e722a1)) (q (ReplayFast.packedGroup 6 0xee29b3c5951e114d9615f823c845f155411753638aa615fa9b0c3e307714d7e15f8298a573197495c535d80360f429aac347068a06fc9aa535b8c16126c89f5359a3a61cfc3e0535783ee490a222c0ed08894d56367833a888b180c222535387b6164c2d8535182aa01d243ac7cb10e9212e428884aa69f1c4c33888750f960d4a046c71306a5012610d808d00920042985c52326154d3685390a10b594d2e2d39140a6930d2c1a28276a11f16544434d79891e0eea6adc0a90986423a08ac157022935266a48031005a35e26a4cd5b006a3522996c5530af90a26144842906960d142158276a1db02dc8764db18c1644c2144cdb1265a0a229a3d0f906f14cc61c8845b22610a269988289268b37842a08dc285134cc41448db0900f1fe4403487390e6057a997c04700e94c2e2988632a5df052c9854db980260074091429d86920d149804289868e0d241a582891b724bbc00e829d0a5a08e2977c349069608da144c2891bc1373e0928dc9867218e261ec08901490a2614492ef1a990a269978349069608dc11c8dc31b923794020801b0a5615440188db50512373c1e883fd10821f6c3e7934506ed0a262ca8361043e0d1c1a483db0122429c3e788330e5a0a2c1448c3ca68b0fa46b753319b620d241a593310a4208e2933d2670afd4d0e2ca8832a6830d241a28a58a67f08fc0098382a6634cc46d853198a7e0a8c98c533d87221464221533b88864ce640187e0941712042418a0a941b28344d1847f14294cde29f8663225d4cd627a80b703a14cce3ee8730a63317e498c533186920d2c1c18013046d4cbe1a4834b0ad2017c11f532d86920d2c827532b8b1a1a0a994c15900e94c9e2a5918aa64b117468753238aa60e2a990c0910b360eea98fc08b01514c760e081a916314c6e24d84e0a633198c314531787d2429a98ac34b068a4bd2989c79f10c14c463cd877ca61f183414b530d811202a2985c65f061d4c262a99307808e0e42982c60301da110a981c0f502454c06978830ca5ff17e431452fd8a964bee1fc918aa5f32d1c1718c00a5ef0d2c1a280df25eb17c413b52f38c1644fa978c6f10dfa1a0a977c34906964bb602a8236a5d716f42f152e9867e1a5441c52e7826a192c13d82db057621c43d687c0a5cb1c5c8f8c20123e111ee226847a8c23185430846bd8d2a1af2971c0a103ea06c2938c56d24e20eaa915c0b724554b8609e8174a507072406b521f89761a4c38581f92506487a94bc203016a4a5c28452df83fe057c3b588290a114b760ce86ad09614a163859284a5b71c8c34340bb817202ec01452d98e464b3296bd1bf06a54b560c192d38d2a0c72968c65b05ad4b3e38584bb0a0d4b36106850ea597080c91f52c984061422963c64b026a0af2962c7af0f71479e26591e6907b1edc41e52c389922e62699c48308fe34ca960c5bb0bc54afe2618d1ea37746ec28252bd85da04bc821c6430579403695e900d0cce410a95ec6630cda403a95dc4811a15469e2bc91a6a573051c23d520b83fe482a95bc1ff02c140ce3208670a0332fac43f901907d240ca810c0fd01f207ba593c4c5098e12e45934f259e4a408295ac4c5098e2c7a959c71103fe120c9054c818d2a1a4c64052b183fa1c341788352a42b1c3434984bf24294abe0c983c3096521a64348626a4fb04d493e52ad837603ba92cd259214d46f610291bca5571a6c8f152a98402444438b90e90f820d4a862c4cb0b4e1c240fc921f218a475a912c1f50e120284912520990724822868c1f50ebe1dd486852a581424a92953c0b5254b07d490f92a3a0ba0352950c8030889053610184ef01ae1d5c3ae873f105605342845299a532065c14a422f808a08ba94cd0b925320a5a94fc10d03e606ba94ec1f9243d4a6e34986bca4df49bc0d7509b8536426c30b84b0a53318542585297880e4a563fc882aa5270b3c32b829aa52309ec860528f84f60c72940c13525014a3620d8cf6a51703cc14a5289828e11e2943c13d08f14a162829283a3221aea940c4f3067e192c13d927f85761ece3d98860979b02d40598bcca3af1c2c8eb527d8c960aea93dc3c5033612ca93cc01d023949de3bc87fca4eb04d43259144a4e7065c0f7527180c6035a937c7750f75479e0c1869523ce06c2862c82b0dba4312936c0450aaa452a3b8c4c90ee149ae09e90d4a4d309e416952678e6620d239ec409080e154c39e83baa4cb1ea41545263830e0c72930c0a524bf1d543ec525d84aa011492dc73b0f2519260848648a4b315fc92bc7330fa149560c0872ca4a700e40298028a4a31dac3e28352a49f04ec0bb524d8a4614c431b524b8a9218da924c815104d491e8df9044a48b07ec03780d6a487414c0d892418eea1f2291fc0b501a948962d392248e6f1e8c39b418d831a063c014523d8c1644ca91dc1ef0592099291cc75d0ef91fde40a87f6a30301bc0989180a413214c2f1518182c2482406b41638a1246040b152378a9a18da91ac5b1109f1d544275233a4364622918c3af0fea101a917c6550e0548b61d7922b8b82101a308c6110e0548a62e08258a44f1f2441685088e7b1cf43bf5225816616f48a0522381660352910c6f904c9487e264921d8e16141a90dc82b10b21d7441290e9016616f48668877048a035a90cc1830d2a0c7a83cc4fb20f1485e3869215a0a6) (ReplayFast.packedGroup 6 0x9141164d79805a00d46e383a51aa135ae0df81249ab705bc0914333837e0cca6a3c5550aa635166d991691b99350e102871906a6431c8b1477f81d61dfc6cf497ba472035a3bfc97b1b2e00d46f1854107ba429c6d6808b0fa6212427b84f90efe068427286b126a51dfe6cb80351bc615043bf497b87f22a944bd83e31b5925ee0f481db074a05d44bd4aa589ee13e4544c6cf09c125ee6d38de30dde13dc27d86fb1b5e1a0c3318a88887b1cb421e883292cb1b3c31c433387f2138a075c1db03c603ac19981c11b5e25946d44437886e345a4b2cde30dde13dc37d8da70d06198c1d8c3b1086f347425e8b1c866703ac21b83330dde1bec34186f70dde13dc27c8d171a3a12ec3688d24866710dc075833312ca4e4427b84fb09f22a944bd8e6c954b378c37b86ef09f2198c72b848f0da24f9473549659bc6394c55289650cc6391a552c6ef0df61a0a4b2ce472722390c27d839b264a38ba3fcc6b519ad166693b84068b2f1fec203443988720e1c396457d816a080c90280d6866710dc0758de30dde1bec34183331c3638ac70f86630762123c9c88e1c876313e468b43338df603ac3778683086e378c1d883330a37198c6ed43b19bc60ec42aa855312c90ec66f18e6d006a15049e487cf210a394c28d87d10e661f643a587db06c21bec377868309f613e419986690cc219b470b8d430ff214b42be836f21f60e14707821f10660ec4701939b07550ec61c284f709f242cc40e847d09020ec4552816f075515f66a390651bc613b44b28e41043620cc2cd85970b3221843cf9103073e01046b582450afa01cc888822c9a8739b427b84fb09f225ee731848f1a2611f4684496589f613f470191691c810cce1998e53272213e4731848f1a2d1fe627d84f9272d146e27d84f90a3617d46bc93971cc50cce01a854109ee13e49e487d510a21fe468b8d1d097612f43138d25163a17d42fc85f706664fa470547f98a8213ec27c80f508b217d431386b51bd110de0758437006a00b4711845f874a359221bce772722396c2fb8de308be14fc725808b06ca1bbc27d86fb09f239d42c986831cce198c6878d1712f610e422e8781086e004222fc4fb09fa15542a98dfd22d238e221bc9651c7103ae6f18d8f01d6117c3fc8e2307f610da4b2c4fb09fa45a46fe839f008a359221bc3dd006a378c2a0938f1cb6022c1b284fb09f213f46668ccf198a251c853843708720ec43e7872d106601041c393ea92bf42143e790a68ff3117c37b83fb0ff215049bd938f1ab639823fcd38f0dee4dec70e47ed806a1dfe05484678eaa1f64853445f9c96386c1f384f709f20fec6678cd1097612f466b833915fd03ae9c78de309ee13ec27c918707ae0e941cd842b085203ac7218e471c9638bc22e8d0b277a3422075d38f0efe375404584f709f613b427c84fd091e344c67889651a12280468a8203016a16ec38a84671a8638fc71a84090b26118422f87fd0ff235e43bc86e70fda03ac2ff92a088cf0d94276845d08ce351473585090a7a164c41287f5107217fc39e477f81160d949c784fb1cce396c73a8d651c7214f42c9802d008e154c22e83910fca1f7c3f187eb0776257c3bf843d00214fb6399857a9ab70fac01a90a70f9e1f643e990850eaa21246ad53eb8aa2440c71c53e981e60a6a6adc08b0b260eec0458d5aa4bf4c3492f837a90374e1c27b84fb1036343a9c3c4f709f60a3a95ec4f709f21b3c1fc84e0a5772db41728b54903b013c2ab838e903711fc68e481799ee120467747358e6a1fac9b0462ba2ae19ca147c483257501262fc87690a8e0d84151881b01ce18ac31481f3030a4e1c147828d0986125c0978817103a1ebc3de8779257a012490c5183826207fc23f870b230614129f3ccd1241e32129f2c6b51a311ce639c87d4a7c7076c0f184f9020606a40e0848f162d4f861ee90a6a7bf13dc27c8b1f1a3212f468f53dd909a1f5c43e53db81e64f66306829aa7af0fdc9e853d587e64f42234c46908ce10041ff9144a7a713dc27c84e0a7a313e427e83cf079a00549e7c52307054f361d78a8aa427484c35c53c789ee13e49e353cb89f613e492153c987ce429a3b3c7670c554f1e5498a95097a28829e2ca9509762a6a9e1c60d0c7148a605b9228a7830b5414b53bf89ee13e40df86cf09c94ef625e8b15276a0ce49d853bb83f24ee69d28506a76f32849078d0aa76b13ec27c93b3897634229d8c4fb1a21445688a81129017202c3e853af89f613f467753ad8ea21d129d5c7170b7608049d4d1b306a54e9e38a9189274b468c2f253a38ea21cd241ec69b107a4a429d0c71706a146ce8d987c6a73f484c35d539da72236029cdc055007205bc9ccc0df01054e5e07a8458a72b0afc1855393890230c29c8c4fb09f24e329c7c60b22714e3607a8452a4870dbc87d44df8e3e137c9665207899602840fa8709240e490a9c5cb1f271312ec58b45118a220de29a6c54526994e1e3008695051d4e16390868a8d1b1c743464a0da4ae15f2505ca0b141935e604583e11af14e0e74c82a31d254e0618b9366a6ff002c1c8537b886a12dc9bd537d8d4212b29bdc4ad091e0f846675379885a13aa9bbca81090633429bac6270b4e15ea9b9c6630af54dc6270819309d54dbe27084eb032612d29b0c08b0b264d829b6c55326d7011c1c753698b26))) (q (q (ReplayFast.packedGroup 6 0x18ac28440a78156000c05351f3806201cc8abd0f906ed40a68ab850890af21bc42b4fa1a0523e841f18ee2a0530fa41ed8ee69e5f40a481b83dd1e5d283650690a690db21b433851398a8249620b1c1ff02c5415e89c9056a04b15148124e5b8caa396a6c3c2011b0d382e2a18e0aa3df1c5c8f751d3840247ca66cc20319b1289625e8a24a2ff00d49f051778a8245f2346c3470d19458e9da93b0a1f70d0c99a50eb897a4afa865c0b7245942c60c591fea0bf08049115033840645fa788c343219508be122822e88f7195423d4e7789b24aba73ac1f723a537fe10990e090fb0d8443e486b843a21aa1ffc3ff1bfd39b62a083769cd70224733c59504a5398e2a383789cc3126c1e94e5b8a6e14d482d8029072e11e270bc0ef0249381632e92889c0715642ad87029c03190c15d4dfd8a0e4a542044dfb832612c26fcc2a51d5937d63528df49bef07740ea81c09beb064c22484d9096137ce2ce83d480b301640f74df1816a10126c3c34f21d621da6bad137047a04e48bb4d658c220a6a463c4fd017a07ba0afc1fd02bd231646288c70a7135860fb820103fa264a22fc47d08bd354e5778c01021a29c2694c27b0555172e2e5853899b302cc9519188910b1c644424b9b816a16ec2044b23842a1ca42874b21812a128c1e94b018dda1bd43684afd8e361a0a552c4f924e52a0e2dd93a6944b06144ea4a2383f206ba4f0c203259d27560fc81b088bf1c44819428d8bf20a3221cc2a31b75012e6a2836303b6078c27c84fd0ada012c9c7845f1b06395c075803302064af40e08e670352275451289e11c8e0f3c70280851cd608741f580a916062bf421c874c93c3123c1f08b0293ab15b40758e6727c60fcc723445f80964e3c4ea845f257a396a22fc56d1a8e351402589d508ba117c1fc89d51bbd117e0f484fb03b6078c55291871ada07044f0845f074a05d46b28155144527866b681e909f6076c1d281751aca0554541445f9b0e00cc050845f008e05541c88e3900e127566a2804b09ee13ec0ed81e309f215b425b89e108ba27548c381c1144a2c0466d84c11a4d2c0627d84f9098e12f466c4a2589ee13ec27c8b01164212e459149d588ba12dc27d81db03c6289458a81c1020603ac4ea848f07e635fa512c45d09ee13ec4ea84bd1a15278625b804b271e076c0f1856d1b0203ac08181c1074a040c0f481db02ea35840aa93c693ab13ec27c845d1a1119a622e9304809715b4025815181d635ca025cddb02a228940318dc71a8a150401b83790faa203c3ec87690f9e1f6c06f804b08ba01369c78dd48097040c6a28d4709f613e41c88489090e002c026804b0cd21984336811303f2275426384bd19b210a45cd85791a5127560f484fb03b62214283882910561ebc3ae82bd01ae267c4ea89e11a830c0c0bb4461971e11f45c9415187fe289427d84f9029605443058459002e11820a8cddb1a8a054422e8dd482a335045128dc71a8a150401b83790fa21ccc03181510f9e1f6c6a3838b0722012c2a08d4709ee13ec27c93871a12342c2bd87150b76141c412882b0fea1d7420383af199a10ac06b89fe9a83371c2a0803706f21f54407810309f6076c0f184f9096e4e1c6a084851a1212f40e08b149a8312dc0818d4509ee076c0f1847f08ba4c746c04a259a8a0e148584a1f8c1a18ca276d38b1631124e6b981a91bbd12463328b9687ff0ffc6fd4401a5f22f9a1ffcd75144a37d42a08d450ada287c6fb8d411a8e13dc27d84ed09f213f4075803327c20f743e787d50fb61ffc42883ff1bf20dbc87d938f1be64c6470143ff81d211746858ccd1a1233bc1c88443085610a4249849108020ffc02685fb13fe34341018715228928966ba81e903b6078c2b680eb020628946fe81c1074a06a46a9817502aa2882512ce01143e37dc1f192bd0dde1bec2b686831cc20fe466a4a1f8ada287c700853d27ae37c470085951aea03ac0198e171be9287e2b68d7501d637f46f88a1f1bea150401b83790fb235d43aa83e703524c3250fc1031bfa07a427b81db03c613e46ba81c103520e941f98d5302ea05545128a1f0972289a730ce030cc637ea729c3570619392e1ab93949a8b13ec27e8d449c870afc186411581d20452720c2bf053200749b24d4789f613f46a34e3f8fb64dfa71cc74b0fc9294e529939314a9294e23e848314a535b60758d6c9ad703cc6b54e358406417a717c21d0a7a4d0a711c299065137a61788db7a4a2057a075cd8f1bd203ac6f18db71c46377c71793d51b8d38be1f58595011214f41b080351b5e37bc9c88dd510fa1cbc3e787d90fa60c5c3ff875510924f6c05485b11b76130c2224e239b6e165429e93d71b8e00d470bc3e91c2d386e2d1857a9c2f409435883f527a5383e92b8f109c171ad43134dd3a4ae429a6d7c36127ba423a6d6c02d225d36a63e783789af3008408e4d3f8fb21d5461e497b89861dfe2648d128a370d5c13b446180aa4e62199d3ed0fa103ae6d480eb0efe374c9c88de309ee13e46ea8def0a3611846a883331ba635e46e344619a7e1bbc27b84fb09da1bec27c84fd00c6037c6ed86831a3a41446878d1719ee080c05a8461092625ea6d4c0eb277e1dfa6cfc039227a048a6bccde301d637a41f18593011635e429e84f709f20ddc81287d90d621d540548d9783421392116c555008a) (ReplayFast.packedGroup 6 0x90c7b34a99851e2a6468e54a3893e067a2eac59d079915662ac85d4a9430e4c702537fa6fe346aa4fcca515de12f4651549d82c2526e3b6834ea93313042638d1284632b8c1138aca809f013c118547da8fa3a9aa4bc563047132be23f8caea92b29b423f8c86a6ff4dfc54b51718b3645c443551a58e2a46942f14e8d946a2e5c2418b929cff3a341218e7ea92728cc5b482e516a552465c28b6905ce2d4aa47cf9d1d5609047b5548d87d24092a45cb69110a2e0aa3bd4771d55520ea4191c4a913520c1a7548796e62d5c1738ba4a90b08140fc8ab8a907217ca2c548184823db2a3fceef048a3b72a3ecfd3048a3d9aa3dcb7f08fe28ca4c2c8cb130a11fc4c554799f7e09147b054779ed609147ec5475808a011c7af547381d24542a38d4711d523a541218e9aa8e351c412382411ed151c67ad82451f3551be2a285411fb151b62b1825f0475439e01890e6a8d73e9c7ae82451d394ee638a93b8a8d33de41228f56a8cf14f47e654659e7e054c7cb4417882e435a4bed05902f525864be896d08fa258287cc377006243e2380c2230e01518e01b90e6a3e7151c8f954438c2e510a91ac595011248d405252418a8a05f2513ca272481518638a93a4a3671c5c8d991c6a8bf12f4667545d83064d5a338c2ed0ce150be0fe82ff28754906a179240a8b708140fe88c89447061425e8a2298c334ac93e8c60a8b31c5c2f15387a70e515e8d185e0a41b1c54906541b9952506c538541d840a1c6428490c723792a66687847f1531486642f91c4851f0a3ca0e8a94a3930dac1b483aa944f50bc0fe81f7144d464625f9190892f1a4c0c284c3092d46be3f88826a17b4a7485e9218a1631ea46945029898a141a22fc71108fa40a422f503183ba079404b9058a037167420683cc9c03380480cc1c706393ca610191ae97d73ca41f1903090ff2fac80c887f07d60f9c80d4815902a42c28c8c70d2162472435e4f1fa3223c7a2cbc5970f9146be05084c7235d496643a9258a8ab42dc95c5453880e0eb4a274db7890236daa28c5a70d79453e8a78538a89f13548e8537b8e264deaa26c0b501662f2a0d9c10d03655056a0a8c90a897132c2608d18a89307f40f989a6a88f12ec5795445840a1422380c70100514e4e38c939281a3034428340ab8e22190423e80aaa88703fc22b49cb89a61b424cbc997139627a417c899893970bc417989a2932f30ac4e582ff132d51063858dfca87f188c5044bdf88fe2f7a5eec48309022f72505c14b141550f62ca9024a7db13d49f6537b8e0e32f2380c7010dfe03dc9bd543b8e2e0d4a697c4bd19112a86697943b15422a9aa1dc483090234aa550c47d154150e62b083989e9b0f747a651d78b4e475a9eec4f327b950de7a182a31f1550d63068298a8671c443898cbaa55f1c4c95754318b4e323aa17c20503f207fc50e53b5a76a2a62a06cafb097a32e29fed40727f9490653b81f315e936de0988db6882310442b083aa8367503492081b2a85b132c2618ce0a85707dca069241035550a6194833aa84f16741e8542580260054064542381f60c8414a542184f649f2a0fc4c716f9507623e8a90a837120c652541984f60c62a0bc18503a150562618c88a8270434571488f898e223aa08c227258d503e3fd87c8a81b07dc1a9540b8a5a14c42ea4671825e190c338414385a60b440a1823aa8131bd437c829328120b5a3ddc7bb063950260ee8328a4df088411182d08b9f4b540c1926e8b97173c2e5500785e236da3c5d0070f163fca6dbc1fd021a36daa03c36f06d611caa02d0990615500e09d8307210d50061518f86a7ff1a6c0c58496a7fb416c23c53fb8c1618da8bac2050e3213148ba93f985de21c29f8c70b27e14fde0c981c0a7eb07e44d353f389ae12ca9c9c20527254fc62628500a7df188c5cc53ed875e1662786c3eb1e194e5e23c939708e5432e85887f721954fae3118a508eef1a4c0c286bb0eee06ba9f2c623168d4f8e34a831aa4470bfc91153e18f5e0aea932d2650f894f7634a87b2a747064c26c84b290e74e8c054467190e619c241ec4f110794f5e010801d01914f560a382d6a7a72c6c0868c28a7931bb437c8682907b0d0441e515ba2b6141a9dec1ff03f6270271ccf41277a3f6a039c047261238e403953bd85463e223d9c3410c961ecc96353b5821a2c729d8ce050625231e10488c6a73713246a153978282115a398c7430e614e5625984ad032e44c29c9c4c722ea41129c5c7150a114e1e38a8500a707134c259537f88fe34329bdc0fb03dd412e83f8f089d9b412c7818ef907b63bea359c6b310713b1e7668ec707c63a329b2c3db06f540d60ce819508ad409e0a382d481a341740684f2da06a3cb41ee9026a4ef03ec93b4815902a1f0a9a9c10d02b51dc638587709a5f34dc556847f1a5d4d0e1808a78a66b016c11e4fb785463cca7c1cfb71e760a8c7c15325a16e0b5a98ecfa91de20f747e04ceb89ae1b4266ecceb08fa337298cc19d0651017e02f823aa1f343e403c523980b648e297cc3e51dc54afe9c18eaca55f0d4c43a8672a543329c8ff8d1aa52b329c6a18d1aa513188c691527786420a6a939c6952501496638386230ce1495e798925185463d6291cc2c5047948b61f18406a3ff08148ff5227805e3a72911c1fd090647fe38c9227208918ae89580728157)) (q (ReplayFast.packedGroup 6 0x182c22b556b81261682ab4c6f90dda1a2aa37d46f1f5214f47d355678c5a18bc29c55659f9a19947e855378e4a54daab1c5650ca20e626adc0391ab5558632982d6990f126c27340bd991611f464340b9817a02e41e8555f86d60e540a08477089a14e2506c0350a821554506555d9f36198c7cf555b936e0b9c4d94a71aa7a29c2aacceef03523d02289c035011202943a6875520fe1f641298513214d427e85b909ea34704f4885c65108ed2f961758be4900f468c866446b8c82120409885bb016a101c403846a8bbf1adc88585deaaaf04ec99a53d58cba4f52707ce0f1cd905ce1088172a6531aac19452c584f64a44962927c887701149944367808e0d9c3ed872d08764c22a97d52f22d14ca61209328a25744ac2bf555584ae39aa250c59f09420f4aa80d4ed08ad4dd6a8087e09c37024c20783ce8c4f1284a5b400f88ba154c1b186630bee4dd4007800b07221f843ed87dd10a220fc41a8e1b0c4d4dd62fb85530a861174331844310021ffc399886326e9554e36795518a9a18e2aa7c60b2a9b126c22b5417816a07dc19e84f528764eac3e494172a99537632994dcaa9b1f1c42c87c90ff61d7c38b8201258216ec05a853d080e03542c980990b6241b41dd554ba37e034aa5ac6230d815156a2a909e8bd31c6c2f494b4aa93148c2988638aa8f1ac419d522f89f648baa7dc70926950c660c1831888e3097411d41c388e20e6206cc03929f5034e06981c301b155061a0812f0ef154fe0ec81e702e9188631085a50d6d4d5e386818509864d5a924c0b525c912662839249093154f6a9f954104e22674aa38a95066a288419b953d15351b6e36d831caa8f0cd4510833706562a6c528877114d155161e19394aa872e6c545554184ce290aa9fc273152d54f69128427150151463849450aa7714842968638a8af515c8c4553985fa4112901c227016616f443b920301ad54de18293e58ca61a2a9d2c5bd26871c549d294d691834f945a748bf918222fc014446788ce029a65fc2fd26852ab655682fb197d54d65408ccd09023352a99c52b0a46163aa98c52f0a52163aa97d09920a954b6702805f204d0aae1798623055554ae32982d2aa5307f410089a0aa4f16542d8552595fe335c2648cd0aa47213c9865521843a02243965261a4c20dda700c45d26111eb62af85f121a51e9e170827b0d2a188c3d687a705511eb63d687b51c0142c685887b8a50b13240fc9284a18f535c863943aaa3f1944239551d869617443815515890a122c098846ca37707e48dd419b83365452a8dc09307a1546609e8883840e05d235cc8830d7143560868c269107220c3e5905283670bc40d948758ca24352337c8750cdd545e1848276aa2b065c0144bcb84d22f2aa5ad4b50e051e860ce87a0aa271a943548538aa17151ca854d79802a35e2a88c5a71c4d543e27a84ef19e5540ea81950892bf00d44af83b6aa1b1c8432886829c671f6c9918e32876f13d427883b6aa0f13c42779506aa170de48cd950989e213cc2fb843eaa0f1ad426655058fb60e32a7ec4f309de055424394fd2a071ffc40443b589ea13c42c983b4a64713d42799322aa03203c24343b781160edaa7fc03706ea466ca7ec4f109e603a422054fb81ea00a28a7c36906fa453a0c3c0470719023e83f808f04aa061c396449f893e115c22990878caa4a1a03dc07b210d0eee2c983baa9f31c8c8a154b1816e52c28b8c21d22e153de316862f0b95161e1a486530e0516062c385810a714126824823ea9eb196423c54f39e720a8c7c054f18c220a5aa77c18525c553b6309860f0e0553ae66b8c110c463352a74c55f0479181e30486070e05539e33f9116a3431a8c1944e13816e4682708ce131c2207baa72c5c1044e21daa71c64f0c9a14e23b6c2fb0ed9538626a9142a5af080496b54df8276084c3299165060e05dc9ed92daa9bb0c1c8ee54db8b1a4e12a6cc20100de4b5e96b80d68edb01bc95b876d2089534e2c294d28d3b1a8434e86f315fa18bc9cb839521b1535e38a92c8a9ab0f2420c54d38b164362a68c71b0da1533e2bc870f016643343cb8f109bff19441849287073e37fa7dbcecf05463b7a7b7cfb71edd53363168afca997194423c4079889e12d203bc2db2501000603c800100ed497e1f4925ea993159438154bf816e52fa9f7d3ef172d531e88f81c0831f046c08c834b22ce07bc0c79210a98b088413254c38402520a910d22105ad53061009052a97f16f42f1879704b552c62e0922b2962096a989c4f506861704989825aa97b4b5c06a4173827605caa5dc60b08a152e62dd948290af215c2f254b78b3e0f3280cc7c50f821ebc3da901905754c960a38e052132017c99254b58b0e160486c54b382760c52a58c7fb0f39012e0258de2a3d71c5c8f58350a95f30a460089cd2756306a9ddc715277517761d785bb0e12169c25f86930bba21743df87fb093252b60e48406a9571c543858cc0a95300bc1bc517f8a8245fa9bdc71126f551260fd9448a8671c3ca1953838d424e0a8fdc5c123f548ee0188e62a04f1974813405f8ad2017a23dc14108f539de3548e76887b0d9c21e446989ea11a22ccc4f50b3147261a5923a9da747247694411a3921042a48d491295652a464754ab85c60bf462654a985d63102a30d4612715529e7e682431ec934fe69f90a6a94b) (q (ReplayFast.packedGroup 6 0x2d4100826b13161c5c8e287c90f821f1c3af87fb10b217f4478493784d610ca300c8ff04d21802493d4a71f2d248e1208f64922f14bc36d48f58af21792470c13d29951806300893304ce23fa452cf43053e3e2a300c8ff295a180445280b512a118064708975114a46f43e388590f921fec3af87c10e32081419e84ef11da17f447f94ad12a117f606b8223044216ec5cd92c1239e17941b1856d0a7a15c412294691eb245c42fe86011071238613588fe91bf1c34a6048dd927222f423f893491af02d496b48d5804a00640e0957b0245232e4b688b591b212f44b34597884e165a458c2012875228e17e85791e45165e47f8949085a165a44ac2210daf51fc73e459784ce10bc29994ad00460f442cb832f06721b5c44a896712a2260444cc5bb221d2256a2784d50dd24b3236bc8b112b224f447a89271322245c05a82010e1a0bbc9fc94d90f92232c3df86d71312513c37494e08daf1a5425f83af23c5165e299802307a2165c4588959127a237c05a8201014203548f887570dae1c343fa8991080e56041d789888b2f14cc01183d10b2e560444c88a3116a225444e85bb0b4e47b244cc89911ae238446a85a7115b0804a5c4899814207d444c85bb016a4924a7d894291332574903892c8b2f226419888ad0b2e02840fa88dd12ba25549ab892c915b228c45a88ad23d2225244cc923114622b444a889d1132130480988152389248e2cb80a103ea23744aa892d1246130438b945c91bb16ec05a924901aa24dc91887568b2f235c46e88d50b7602d41d782010b2e4712ac0c5290032134c1c1887ea98b0beca6c54ad818e174ca6247f7875e1fdaa2cc5bb28b1407e263920e82b707ec037815a8db717c42c742bb8db60aea80ac2dd203d06760ce9014a82314a429b8638a80f173413253e18e264b5a9d4c579273d1b0678c86890ca60c2a35fc6c10da61afa2f4c0270bd14e7e10293598b763c8a995c2451ec9057e23f815ea22b00dc88a456b8c9e15aa8e5c03701d2445688a8378a2af1c349cf83508827079420994caa19f1c6496b50838992221281bc2451ec5160601386a70d56160280fc7af284140760fc81f703ea279280ac2230d5a0ca2809c1f703ea2272068c1f9098e02840685011896a12bc35084ea9e5f009c0f280c1018a05ec06c81769e471c5c9d443698b4e47aa013c369004d3c8606f94709e331c849954f178eba1f1c1a74f1589ba53e2789c33d030a4d62785c65305a93c1e01891568a031c442804983808e01c24bfccdf1dfd25e67978f21203a0f8c78947318e6201d24b8c1fd287525a6841936292c719149844953821a288a0afc13102bd252e17a830118552476101918c92071fec3df83af295a472a0c4c189233123ee391850e91b70b74a0848a9a7c21ee229ac2ef11090da61b495828a4f07740bb436fa4364a721b6c48b10160dd21b5c70d25ad0da6293836d129610a41b7894b12f214d44b884b706d20dac1d5842b00c622a4101918910561d7406b80ad120514d61b7853512e1230e38b85e48a6b15b44a584b70a6a22a49d385bd1506230cac389529187106c47d45358856252a1b7c527084e252c1b6c36906d60dbc461853506da0f8c46d8f0a91870dac1b788c3202a0f74791845d1e2d236e22e8f0686db0da41b5836d06de404229ac3e907b614d2461c36906d60dbc80f845d202514d61b5836d06de3c5422e8f188a4f258cac78527219e230cac089708a4f258cad495b112c6247446d958b12fe0daca0386f906da0dbc23a81e50832077437984b52b1614d4293896912a625e44c18631075e17742d38663206d236e26f88da923b258ca03836b06de11d4ad886f906da079420c81dd0de612d448e8341025256cc0f9896912a625e40c283af2b0a166421780b5115156ceac788c2ab63258c21695a9ab1e230cad4848312e156a6ac5897ea05f1dd4511502b83f601bc901501586d60db41b7902f08ba40aa808d01508ba404288ec0a119b1433e213894a9f8b0ebc867491d86d60dbc95c891c8b3707dc0c281ae888f194c96d43b9884e13a21c3c1e30e050d7e32982d0812313cc2788446804f3ddcad4836b1f5e0dbc7e2836d1f760da47d18535004e0d7c10e80910b3656c43c9911d062e0a6c7c395b301da0dd43e790850ffe1cb41dc8387260956ce1b48fa3006a3baaad8c3691f461f5c1b985451f9d460e25d9182ab5f42a41bc55ad8a8a16b48508376a2af455c03a55ab8de61ba434355a986d20db4ad3cfa31f7656961ee8eeaab4704ec183916cab4307f417d943aab3f12e4865559d8166566e10180d4a547080c9518506a33b1c3c05a85bb0af24672accc2c70479565e10191a4ab2b04c4ac9c47f241556462dd920c8b7f4a743b885be8fef473c3fb885aab1f0dac1b7958d827a11d2ac5c651280d56260508e34ab0f174c1b5836d018e1062ac2c36b06da16d42dd841912a5560e1b4836d07f621fc4a5490386d60db405980b512055606241847f2b0225fc3288962ab0311fca038962a11b031c846490392a64234481557fa7b242dc07d8126aafb0c1c927531d8b4e46927d0cfa126394fde10393f68933062c24c557b82d60702abcc4b9098e2c5aabbc09507a955d62628b98a9e753cc7d555738b7602d46fe55718c1618e265dc71b0d1532be53c8caf197555be0a0910aaadb) (ReplayFast.packedGroup 6 0x165c0fb834f1b0e1f143e087af21d2384c12d81cd057209ec44b8423121d00960ce82b101060d5c012830c8433423c4258e0a804b0674158808306ae0b6400f8597043200941469167121223440fb834f0f8a1f043d790e9258e384c489890f04eb194493540258432007c0128019024a0a1a10cc19d0106007c19c8275051a086213ac2b122ce081c1ab82d90512165c29b80251212246438683510f8a1f043d790e9258e384c489890f2346115c0c9841320f10866041819d0562459c1ab801f04420a1c0df94f912da24cc7b5801f050e06fc0da8083033a0ac48b38167040e0ce41448597044220bc3e287c10f5e43a446d8e1304323d9c35a9163130e257420981ee8433007c1108f6c833b09d4041819d060e246a0cec01f04423dac30082750106007c8b390130442088c9ea8357043214cc33e828503aa077429b8223004a08847ac8f3101ce14a40ce833b0d8a1b3c89884b10a1e232c7b3419d8442088c7ac8f570a6e009418b819d26ce11643c88f630f460a42294c5370a523722299c01f004a00641468123050d0a361108f6d04460884928428784423cc2142c0250032048a10cc2750106459c80981290442088c9ea80250032244c45c828502460862142c597003e020c1ab890905b207f41a787c121d2384c48782210cfe0a148b8932b1fc90a1623f841f12290866041835712120b6445c81fd069e1f143c4889101060b6400f8223043208847ab8f591e623db412480890066039c0348737051909d614282750c010a1600f82211ed509d604182d9050a0d5c4a0828727420d3c4c7820104ea22ca143c08306ae250416c801f0b2e095c3e487c10ff643a4709895b0846107c1438276850b020c1ab830d050a020c1ab859704ae09dc110822327aa007c76e8f6b085a088416c8533126a24e423e8f648a671c4c2fe87c90ff60a1e210842912ae165c4508929128a17046c34285844209d4a9880df112a51dc217842304ea020c1ab82d9003e165ca1982850bfa1f243e087fb21d210ac4ab8e1312890a160418357003e165c49e892d1c261e5c8d3408384420a1448b8285003e08847ad82870a66020c4824533850a007c1108f5b050e0bdc0418920850f0b741758c2a850b088c110835f050a14cc1108223003e3d6429b80250a520064482829f05423cc46e78f6c850b007c1108f5b050a0b74171889704e22422142c01f0446088429982dd0c023d5c7ac8f6b050a0ea41d2839f1ed23d741438f5e850b088400f8f5701123dac1118f590196165c12b821928e23a542f8806700da0e741d182771ebe43f4195836310fa241c3e782850e59180600f82211db90a1e2a9836310fa1f3c83f8e2f050e4d9a299c01f04423d6a00fc01f1e420d5c299859704ae10b413b4533885e007e1108223237a4f54790835705b2165c00f8935127214cc13a893d0e2a215c45e860111ba04c49058509048a201a42bcf2106ae007c49c853304ea24f438a85970b7a088411191bd27aa24d416c813b29ba0b5c4a0863d08fa15e442b86728a673c841ab801f1272088411191bd27aa24d416c8597113a02cc101853329ba2504388847d01561424122918c8a6724e444e82030b2e02cc49a82d9117a23748c0401f9e420d5c2cb8257003e09dc1108223237a4f5416c853329ba22ac44980b3219e4f844c648aba37a08841118f2106ae007c2cb825704ee14cc09d82d70c7a53749ea82d9048a22ac449c893115d22ae1008893131a2584957489392c25072299c22104464f5416c8597068614dc29485330a5e0c5430090130ca60d3c09481dd03aa1f143e487a90ebe22ac45c88c51192224c279920f0166417c25b81d11e32069430d88b723560aba455c597115601bc3e648ab915e22ac23f941c803f46f4790835705b2165c13a91e9062a1804809834f02521f1c42c801f283a23244c59171048a230a00fc221044646f49ea827523d2261479082d906ae18041a787c710b2165c461856d1e420b641ab91e90c020d3c3e487fb237a0c5480981e503d207540ee822104464f541a4801f12da14dc012920f096e235489888b5033a008e093833a803f009400f80230442006444a94770856108c4ab88bf129e11fc4a649578b2e0fac1f188852456255a8f4c2750442088c8de93d5003e14a4297801929ba54c40408423073210ac1c183aaa3c713249d34f219e4246f62cb822712353c86111822106be020c48bc2752a623c82041c2230442456400c801f010651c4294835f122d3a5ea348e96a2e307f4a4e516786ae0c2a7bcc2431ef10a463018290a2b700d477650c7851237841218dbe870f1634328938483c307841c3501384460884ab04fc584020d4a7c5c2fd275136de25f8fc48d7b1c3435e48c38b7a230a4afc3dd12bd264610290c692931c4c4a449898e3251120e1c5650385260635093f282e70c0c0b9407b827201ea4bac2052a5101e60cb807892cf1934a6649598e3252aa4aac02704ae165c8b3404989e201224a8c1f922b51dde261877692930bfc6db41b383fa06ca3d9c4f30f6516a62a285a8928716f4a41491f83f2441a47fc7c9069d23c6261929e8c03516c49c81ff117917f6111822120a60d448de81fd05b223c448f88c88b2f165c47f86010bfa099c49c491f85c6456448f45fd867a165c47f94ad0c02255c27a8269115e))))) (q (q (q (ReplayFast.packedGroup 6 0x13ec6ed8dd51a8a25ec22e8a3692fb0b644be815f1bbe263c3678d8f053e36ec30689ab8dde1bec31a88c90d15263e6f782a51b1d25f616c86fb124a1bbc34382d90df607a411282d5124a1bdc6dd897d2515263601c812492fb0cac62349619532049401c817a924b057c9df8dde90370a8c8b9455d89f613f42ae46ff82ae454237bc2a11bdd15762ae83988aef117424793392609124e6a39372891f117485943b189f213ec21c92431ba90aae2fb85f91baa4f2c6dd41ed804211620f1c9b1135612ec4d6415f8762378c37f815f0556078c3368dc083c71bdc1d882ab009607a46f181ed03b6078c7088243091d0aae4b086ff02be1bdc1d88de305564e3c25b84f709f6123c2bb8ddb1b8e375454c881b02de35b424991ca8dff1bdc1d886ef0df61a2c4b0865f009608946f18d47055624941eb8dc70a820dcc3e887330af6175c37f81ed06ae037c4b6c26504ed25861d886f70096378c22f848e87632584247415f82be13dc1d84961931a0ea437b815f03da07a40ed81e312c205ec090896d12fa0bd4708498d8dee19fc2a486370dee2494296842921a526162f8915485571bdc0f481db05560e940ba896d091e26144be8dda930b378c22f804a92fb13dc27d8a990cfe25ec6c981591a9525ee0aa81571ab125b60af93c6891f057c27b84f912d911862308b9685570e944bd803d0dee15349c7815f03d213dc27d81db09f213f40bd812500420aac4be86370a620f54247898513172c644c3cb1508fa2c724c2c2ab097a0e8c37b84f71bc6012c22f8b9292fb1bdc0af84f70cfe378c025845f157e12f45c9445f848a3542155c15f0dee07a40ed897b02f60b6408184f709f2344c58b81f908be19fc07582aa88bf13e427d8d0909ee344c30d845f1a2d25ee0af812092db2afc5c984bd17211bde37786f7096e1b444b644938926363a4b6c15f27be057c27b84f912da4e2458c496d89ee13e44bd496182be13dc27c8c27184a12f456b485780fa00a23dcc68715310aae9c88d8109f613e46848d8308ba0e6c6be415f896e1bbc27b84fb03b6078c37d84f90556344c684832f066a0ce40e08c77184a328c68c8103040a4b9c62a8b9105de4fe43e2876b02be2a4c3dc8d17060e45949ed86868f73081423e864110ad0aae25b84f703b6078c15587b906720cbc19a81c118fe30b4655896105de2e624b0ccab09f6344461687190d3608144b08c5d020641143e287c10ed61ed40af90c1153609e48b28ddb125311f469247b98672347a155c4b709ee13ec0ed81e30976342c1978335038231e46138ca5020624a49628c57055608949c8810309ee32944928ddb1a8a13ec27b8d0b09fa33cc22e8d8101d610ac214856d14064eac68d42ab83d213dc37d82d704f243043dc87b50f521f0415592b11a3a537454a492989ee0bbc5c94925924a0ce449449618c960b6c13d901906a525766978aea891f391c2478e5692b7322425d8c90925324a427b84f9128325046684957a1ee33324a6c13125bd251649e8b0709762c0a4a0ccd70976333a49ec4bd0992338a21ccd8f087237ba492c92909f2249449cd45f15fd24b602280471a8924a627e84f912520f344964487808e121a49ac53f1bdd24ce2fb85f91c3a4f2c70349298dfe1bdc49485a0925b24b46c583e11ca124b61f583df1afd24a69e889291c520fac6bd492987ca0f9c6c5492589ee2c6427b84f929323342490c3070ca65374345855f23b208ec0bc904d2155246e14d82d69233131444249179486120c5ec491580be3812243c45d02aa03a424388090fb61ffc99e491381d2110a459c8b3028211d2487c5490cfe287a484d0b90f41241ea5982d6920b131490749038d4233aa478c7090b4e4baa476c74d26192366399822f05622362426c18511e11ff638a85e48f3f02cc45a47618b4e52223a9c20301661c5427785bd0ffa1fd43cf8761104a214c888825b01ae035428392eb0bca011401683eb0b2a14f412285b1108a213483f90650e921d4c9b3822f00ea4c340c1954091bb131c88e48dbaa4e41b499048d98afe4bbc03a48d5803e23b2468c0a11dd9232e15d81749193152431c405980ba0162462c58b0b0a0a4245fc0a121a122f62e081c0917306340e046c18b1a1b0245bd0b125210316062802882c307340b048b58406463a459c4731c0a195414c48af80c200a2455c3250675228625f85bb1205227638485a72535225e37c86ed0d0902a606b80d5008e00b40458075275a02a244ac4c52639224e01e9302912300bc9a8488b8ac2532242bc2f324b221c2425c2ef2725009e013956681b3009c06c4807804e544a0cdc02703350636013818c8f47009ca69469d804e1a723cbc02729c5063e013818e8f23009c8fe4737804e53da380c02712f91ade01387008c03009c81845cb804e172a05dc027017517f601392108b87009c78745c1804e494a29cc027111514ce01385c28a53009c8824413804e43621ffc027210104fe013813e8577009c82c42b9804e416a014c02700510a460138538851b12fc2dd85a70e121a4c48188810d6d0a1e3e287c10f5e1ed415d419d94a630aa041cfb71de5009609887192b25007e00f808306ae06741588025061a0a1ca08833112490a1e110867f07fe19f433b82d9050e504419c88d8850f0c5c14481a106761b1438185b51266) (ReplayFast.packedGroup 6 0x35662b395989aa340442714d4b8de61ba43424d4796ee11f45b745c18b8242ec270489182aa52a488a87d900161d2c4484d4582920542697c20720f1343e3cb82aa99d710642194ce382e205a40a84c89831a0542619c54d2ae130c64ce89cd021a26a2617cf1d1879082610481910381300e0ef81e502012fa638d841388261b425d7c09502a12c9e0cd84b0895b201c2564b07854a3f42581c80f09092a7e37e86f10d0d2a7604a809302d52a362a8829894e7167c1ea44a989520782531c67f1ca5294e40384b2946f1a840cf4581868e16040af41958332065401449e18d0e193414c49b183ae48024d5c349027605424d1c3070ca61c6c65d86870b0a162c01382ab0b9a24824cfc71f09a6143a4bec71f09ba143a4bdc213027a05da4a2c95504c924d602d805702a103fe07f861726bd244e2fb89129267151c8be492d8042048a492c1f705e24d4a487c3d1079e167c25848bd8ca21a2a445c39f08f121ee43d888b02b305640aa8f3691173a6c0ab8e9290f751947524059988e2cf461582e7168100be017805890f300bc4454865805e22f22f4c02f0bd1206e01794f08f7300bcabd47ab805e54023b2c02f2a391d8e0178d64831f00bc0c74747805e53b2303c02f0c0d1c0e01790488b0f00bc2c346fb805e385a0b5c02f02d51bbe0178d748d1b00bc7014611805e44622e0c02f0d19154601786108a5300bc95644fd805e408227dc02f0b8113e601791c880a700bc0294263805e098a27bc02f10f110e6017913687ff00bc88042ab805e14a2136c02f212907be01790be83d300bc84841db805e0ffa077c02f01dd057e017870282a300bc0f74115840e37dc0bb40eb946a2e4c23f8b8e809b1e5c343404b964e2512017cddb02a200bc0af845d009635b4075939c80970454017815f08ba01346f1804b1bde198c155402f933e00ba0afc15f09ee13ec685415f89ee13ec0af8a9902be05440a5802f1bc6076c6b680eb02de35dc33684fb1a1d076e08a85411a8e012c8bb91511c7e1f3a0afc02f0dde1bec0ed93af0872012c27d815f18060c145a48be909262ebc137826d186607a44e74493844e52c20afc2d902be221221cc493005e012c27b84fb0872304c6188081139e07a42148c328927012c27d84f9075e30ba08ac115074a00ba08ac1151c3d07a6017806302be07a208ac1151c5624cc01780630096057c37784f709f61bec27e81511bc61a0c29f8663153218a468e8cf710ca02043999051092607a605a88b483b70ea43454151875200ba08ac7651b8d00be0af8ddf005e363c9df8ddb02a20b640f481db02f61bbc27b84fb0df61ee2017cd51005e376c0a8815905b207a40ed817b009613ec2a88dd5022a1d8c3a1843b12f62a42155c2ab28c505466ed8d511b8205440258c2b009613dc27d86f7984e11f4611455d8a4a163a0a8c65f02a219fc2ae4439809613dc27d8c27184611fc21c455d809637bc155855d1b1e439c43d8dc68abb0aac02594630746371a0a8c1e903b60544081815502ea10e22a8c6ef09ee13ec37d938f0f71117e2a3881a8873012c52843b18a5a18da025c04b121e376c1d8843908be01046f78dcd1aa235146c7802f02aa0e746f18d47126a0914331912c88bf10e41d88ddb121e012c6f78dcd1aa235146c791030aba15446f18935048a198c895845e88731bdc49243b18dee376c1d8804b02be377c6f782ab1baa117421c87e11006110c07491851b1d10e66ed83b11baa10e46dd86f70e8e123c7258db28def057c6ef81e903b6243c0ba81bf02061bdc4be80f3024a004c6e68d730aba03aa37bc1e903b6243c0ba8ddb02be377c0df8103076210e437b84f709f613e46ea82a708ba1eac6848d0b205e2c52492c15f230a377a487c3a90dde012c37d86831bc61d1c6f78ddb06ae198c0af84f71952483c68e404b8e8e057c6ef938f0d9e24943b2897d121e378c0258dd51bb6371c01b854106f21f3c3ec87db0e96123c6e6839f08bf117c6a8892d112125f621c8dba924b057c6ef86cf277e1d1c21c8d6d121e36423b2c15f257a377a1d8c435271e4e441d847478dee370221cc6f71b822494073810304f2057c6ef84f709f225f46f18439271e1b3c0258ddb1baa15dc4cf8d5108be00bc022815511221d1c3b28d970225267e1cf8dcc92fb040c13c815f12fa377a4c7c9a1133e11f44d1492584f21bdc0af8ddf124a364c6b6897da9ce10e2492c6f71b82057c6ef93bf02a237bc6ed8925230925860099278924b4e446ea816f1aa221ec6e3923b0f9e1ffc334839d1b9921ee0af92fd1bbd1b6e2a4924b0a5a1b6a37bcddb0dee4e3c43d896112f6090c1208de31baa354422e83a11b9921ee37b896105ba0bd416c81e909f6076c37d887b044a0b54492817714c521ee37b861b12c20bbc17a82d902be377c0f484f709f6076c27c84fd12fa05dc3678a9f153a2a345398aa30d261c2c35d888110f620b487489e11c26267c1368a4492fb249437b497b9baa11746a2496192f61bde4c7815f1bbe06fc37b80f305b21bbc37d8ddb0d0e07a427b84fb03b6258237bc6f71b7525ee16c86fb03d225ec169860d1356057c3678dde92f725f4025938f05b207a427d81db09fa24940bb8db322d2467c4bd8da71b46366c6a5845d02b228da4bdc97d009624946d9919f05b2076c0f48177271e)) (q (ReplayFast.packedGroup 6 0x395a5acc94b05be2d62930cda3110a494292fcdfb067549469bf8a0324a233ca92cc30b0692107c35491e8a4a727bc6698c85198a494638b88d6a4871c6c34252419802294417d8b46a463009c272522f85ea0bbc5364df38c7235b6a0586068b3b16746b64cbfa84e32fa539ca731be6161a602c49b08a5098e3b2923904c529365268c04a42f371c18552138d8a46f2908c5871b752f165e2847f178d3256537847f19294806a3d8b82a3fb1dac0ad51e9a7921c8c34491bd0b0e0c2a525c2ef05ea29c2175c2eb1495476e66f8ef8a3971b7490b51c98e461a0a65fc82302bd316e38d8e2a8d53509c1e883cf0d5235925d4c72308650ba618082e918b52ab632d91d894772ab451d8ba916e92ab665f8aac94f700d453d51bd8de61ba4341455d8a5a157252fcb6d23fe2e4a473ca5f11ce310c1748a7085c70b8ca4951af9896480c5e351ab96322c5423f8a209a87277c6a18a0297530bfc5d451a799aa2df42bc8cd2a27b005c89e5115990a33446668025150141ce43590732641392e8ed8e4a93470d244d1494d88fe253248dc13b12353cbe0eb8f2e9e2707dc789451d87d214720c7c207031d24f6263893c913b12fc44e469d8f461a7272bc03524bd185630a911483871c3c72b405d80ba070a03cc6a500f11e9624d83f70a460f4c010852508ad10e6112843880931e94024519589e649d28c9c7090bbd463e01892609e2713c4789451d8b2a56b21b3c51d06cd003e29f800e811f08740474de983fa37a28c6c70f234d18863878620a307131c9dd449f8e0e52d207ec0fd093d45c632e9324a2a3081ca634c41976e2da41138c40a1ff45448b88b18a16b005487f4be391aa2f8a05ec0bd191d0b8e85a82e2a303060c94f4a5594aa29dc60382f516e5295652a82f105de28e252aca5505f62d328becc9109922baa1f6c3ed235e141a8bcd17922fa0bcc87b8b84a2fb2da417b8c8ea2f32d0c87b8bfca07f43dc56882f715f140d61e683cf0a5639c600d823a980b2e5c5b682ff14692ffe30b9035216d2fae5f5903e8f2349bc3c84bab97562fbc6028c072b3e2ffa54fcd0f004e2a7a6c4c0fb02a1297e95d8a3485c729b41718a5e9b0b36141f283e71b11361673883e91b09239e17d82e314c1239623e8cd091c7238c47282db11cd388e01081991c452dde5638b51a2d247fc5bb8b5116ba2de43d38b40a2e73ad41f48ec09ffb0f8c7fe51718996347a8b4cb57174e2d345d287a716c93eee77583e31f75458e386921310e10ae615c847697c714cc5f1512d83fe29b2764c4c522593a1e7648e8707b63a3a764c3e907ba3b228a8c4ff256a54923d5c4fd0f5544de26284c715f544b6385919327e144ae2628caaa23b238409e83a102f544663288cba8cb319640af511586460a5a882c095079d440e49a823aa203162414850fd8c0e492a87bc2ef05fa30aa87ac05f28e1439e752932b1f9943668748e12a19f1c4c1a850bf851236fc1208d4ca16343f475a509f8a420e0a84ad2dd08aa3872848c225047210e61448438a1030d2432985e915fa259c362862f0a66371a836c69322ad160639085eb0cf2160248ac91527a9417e0cd84aea0b74b0c55f505983ba025c09f40b7816e4c4a824c70b232940c66508ca514e232ac8c18ca29ba715046e9857aa05f4f145495021a92a322a5b7cb6f16e52e7e5cf8a3f08fe2e9a5a5cc85283a33425a2ccd1127355e449c4b3fa83e2afa597cb43167e2d145a68b2f2b3e2d2a199c54106660dca53dc0371d9d29364a58a4d05de0bdc53d4a4d949a30aa80cc2431eb9293618082fd1499113e2278126988f04c48b84be5868e0542563cc4717c90b9e5638ab505ce2ae2809c05d027a0e627dbd37719a93da6a3c8ea09ec714848bc4f5f974e50745bc4f519f9a091c7524f4d970650745b44be580b230ac17e8be49e4328cc5c18b8524462da278ec65102913c66668888519093c3e0fd89ac9db7282c8fb4d7d83ca075c0bb4c0b981635f276bc18312a13b562d981749d2b120c6134e5b94160b5a725c211068a430c88d8e4a97c71684148447b9cb6557c23d4b6f946211fc5b746a78d561a9c4624a47948e2f745f14e8b96ca1a545d34e7b8e1e19ca72bc7110e0e34e2728c54724823f72725c55f0e05391e0c28c6c9c7f1be437686869c5f1a9c1944e1f8de6387a715c7970d0538a626494469c3f16845054e1d8d5a4c6270bc7251179384601783989c171d1c8984e07a7a62a5a701d09f213137be6bf81269bc700840644ddf926a08da6edc6c70d4252dc43f4dd58de60c8c16b4d7f8d8e35fa6e6c95719a137267cf8f7f05463cda6e3c71b0b0d370643386be9b7710e411e4db3858e057a459d0b9116532f60808028996332c465e4659a45e19641484ad389922b4a068c1c901a1369e79f94011fa132c653e847f1961368e5388ca108fe32926cdc9a913be280c9cd8a089b2f10848b44d9383fe266244bc027112d36461fa84329b1f0d2c43c90f49817302c73d81571d15362e7818efb07be3bfa6c1c7471b0313f48984d7f8d9a057a6becc0b1d0135ee7a68f509aef3b5476d83db1dad35d610381c09ae7347469284c91639282e32d86570521263e505898e9adb167c0af4d658cee19f40af47b9840e1ee26a2cfab0cc63e9a3b3c81b020114a629481bb036a351208bc767022d) (ReplayFast.packedGroup 6 0xb824e2caa3155611f4558478b991e322c2418a6c85cf077c030405980b217c41d5826b00bd016602c82e70be21c840bc911b0d16194432786f113890b9e17380590e4217c4ab491290b0e09cc47342e780b21c842f8868b0ca2193c378827304d6175c3c5947105ce446c0bc89c587564984017820721550b9e21687210be21a2c328843116de10a41d5842124a248041c28b9f12321c344e08b3917163f14a0791fa80b310b45c085f126ae01645068273256a3bf477a8179223609ac218842108524d7c17391dd0cb642ac93042e7a922521c17389c5167e5214050850320ba3fda9afd079204e07c4a48948705ce2cfc281882b0eba27140508ff680b309cca388461204e01629abcb8104e629327fbd59b259602cc59a4b8184e617c42eb878b1702446c77a8efd28e2118469784291feb2afc5b68b93283e22125c0c5f128e23a3255dcb8316d22aec5c084bd11093be67fb8ff507d63be2990c35f11cd1d1e5c78a3509022e5a228c74708a13e067c082a11f554b7e75682a11d310bae5a18b5f15762e1c3b88b8285c30b8417552c39c3a139a74ace051d292e965d28b7305e62d3295ad04d158d22be04b8601115d4a8621c910288df11bc6c0529589022c528cbcd890531418601e86faa00b2d545b682db168d3fce80983aa9fcb00f48304fe18d9e13aa77ec1d903ce05ea77ac1d7232d2716aad89c496932d24615847d16993af68c581788def1bdc61544a9895205422b5c56b1f2d3ac62a59154941b3af45068eb09d97174c77a4ebd848609047654a0d848e09047f2478b8f163af47f090051dfa3fcc1228a0c9def3d447cb4ef5818e099273fcef51cfe091c1208ef69b2f365c1d552798a9a10a41c14a59a0aa0eaa174ca5905d254f2930c3ab08420e6292fca0b05a149660188070a10315242c74f019c0a420277acf011d02091477a4d3b80de07ec8ce4b038faa198c5814d2d9a7612046964e95a66a11e25acce95185528f61c98432945b0be45cb42e196b228f41708a2c96b30be45ac5253870e03aa928c71b24f1483651a82f116d9458e2de91829a6f162c69b5115926a475284ac65311cd420682a9335299534de33d86751a6d40c62618a0e9b374d646794d5ba132415423984750ace4cd269bc2ab0c0e23221aac7cb06a92a6ea96823700be08e40a294f4924716f4906456b92463a92250cd8905350936a1d8353286634da012c02506920c2a012c315073e0094702830a804b037c1cf88d5075200944b3830b0ca62bf4317824d210209da126c6530ad5009601284a1049a037c21682d9084e018c20f9253216a0ea492c83a51f41093630d830b0ca6037c89e8d5b073e0b640318da301d6093488a90f112321c3454a8a03298a235c0598cf317aa1084846840d26fe35942d3868f22c5093606f8da312ea0cf4075913d1b62186c031842908364dfc9309251257650ec25b84ef037a1f143e487c125ba1e243fd93d9153637dc6fd82d70d1e08948b1824d0bb220e46cd847f08c6550c4ce4d9b93fe235c6774a9b92ea4dfca1d87c9105a4aec92892df2355128606f83a5216a0ea416c80630942109c92c95a72641128601280df074a42d416c80631b3644542508a9b08421aa443f4a9b80c60b6488a8fcf1536169c95044a181be0e7c1d290b50942108435495a69b37037c16c80630852106c54d92a10e12366c95a8a949b3747fc6cd8ca1026229c2817c67d0c0e4b0a250c2770866423420684a11ac9366e90589990afa29ba6a1c75f21911b0619d8e1d09c90096185865301be44f46ad83a905b2018c9e491bd23d21b0434182770e0a00949bf8da301d625d4a1d87c50f12366c21980c71a8609926cdc0df1b4625d49bf943b0f8a1e24031841b24a2498425b81bd188e425422a833b1bee0b5c6a1c2250491311e96e925e837b06f4817402580c60b6406f802504ee44f46ad830b1b4e0afc1328c47018e10ca623c0df04ee018c0128da708aa09940eb81df2542106c62384b10382366c9ab8d532061311e06f841b04ee018c25b8d43252a09949ab80ad116a329254dca9b1956311c68841bd88fe06f296fd2df253a235c50452dfa4a24b7c8d553579322235c679456b8b8615aa9a8cdf705ad4cf6a04833aa67304341b6532593fe26742408a06a64333345408c4719094c76a4c8b18a6332e4c62b8bd5092633ca989cc73255633c2982c19b22094bf66508ca9090229c296fd29d19f115ae2b582aaa5871abc6b252bd83ca09926a1c9ff1406267423f8d42a2c7368c4ba916321e3347c8788d10a5771c543848d1ea56b342c6238ca4837b4ecc68841b9837a06e40a84e1f833612d259ec6890ca2547c65d8c32804b308c6138c01004a2942515c6f91c3d0bae61582eb18562cf41768a2aa45f0a6ca0587629b1303dc6c446f18dfa1bc434551db8e461c7c31a4f7d8e464f927b7c31506161c8c7a5c6530d053bee23f8bd092ff25fc51c4cdf821a2542517cf6f1ef925fe5178a1887b3337c4bf91db07b23bea175c30105d528be5158a2f0ee228fa6bdc1d3270535de6bb8d7b07c60fa47a5456b846a15aa527d22f149d4ac62ce83cca55f169c68f52ad968247fc5a6529f8d8a18e2730ce610a625532254c4a90f554a6e17d8a50949f293c17d8bfc97cb50d430680fb81f603dc5f28296a4f322f407552758352))) (q (q (ReplayFast.packedGroup 6 0x50de38d84ea9ca350dc7ee417d9ca205f2850d4f3257e42847c1549d8aba492aa43ce39257e3e0c29f912ea81702541e85357a6ae3e62255c4ab07a5487ea75921ea77f3604a058e0a876314841d850598d5a41629a3c6a12729416696e90590969496601f86009b67097c6d951639b12458a850c047232d42769f888289873150c2d890a121392b4e569948718712b4e60c8ad31829465e92c8031268d458e8cb940b068d433619d82991c392ede4ae920f19063104a588bb69e9b42c466ec3e91dc12dd64c1920f15722ccc5ba916316d12f06251910492bb2c146728c8b12ba2f1a05eccdd017a0d443e38859293a43349cf8bc0970b2e147a693bf1705012e19d92c31c3a012c43f947d15751ce62a3873880474b740114073a08e01caa53c309237a534419d52ad8a7e3f642a18fda8a7f14fc29e8fdc98732b7c2638c3896932d249564c379812221461b549d99ce46346654ba390b246324c1cac516722dcc4ae8ba2814b3a9c7769071014a1d3c3a189831f613d867b08f6b07c63b727e4cb4d1b4e01ce95f8e391f064cdc039845d1f91376e2d38b7888b342e470e8e2f08b12a3609d817492bb16f48d946b389fe25742638dda8bb317643594a7792ea2a324f2c97514ee07ec4f2549997462e0c2d38ba6938726e44e185a7138d50360f281010189264e0f9899285cf12d41738e1e969b2d049078b4c836f558c4b081b7005d304e6098c2a94ef25d45468a769c5338a4a064f47894e0f3a768d47d1d8b1b5c1f594769d873d1c1f48ed0951f01bca588a8e9d073b1476183e31d0522ce70288b2a6bb4d747794d938976328a4adcca522563212227c95b098a113a546c2031b2507b60f683d2868f0d1c54654979a3e12fc689411d836a047281bd0371d454cfe6148d3b183535866b08a1ca5874b0c19d49cf939e30aa11fd33f047d525627784f309ea33f2068c0d11e512dde2308b76a92701f44655491866a0c523b2c0270f2e1d9265ec5830ad20eaa659c18d1979274665984bf1915113e4ad84b91971012e227804b160a2cb425f8b24939f274423e89cea90f13142658adaa90b080c1f6547f97fa221460a5409a81230aaa3dcc271822131461654798e461a2a9abd3571d4d300e1328c03128951a61d481789bb72bd425c8af2948f12e42628d18927b0f5c6ed444f927a291a0cbc197089d012601b804888f7149423d477383ea1dca8cac341232951962db85b91065261e4c38c2694a7294c2929132a8bf0ba42844a6581124c345328252a8bb54fc708545b941a0b4a708d11f07564b8470842e983fe0ba25accb5914a1511e0b2807d031f063c13b485780fe215a595c6eb165543d687a83aaa88b0e7420c5435963a32a468e901f19a950b62639588a7eb174c21950af84064fd211fd0af047d507e1d5841f0731505605a9140a823255413b4ff39fe605ea75ec3a51d79502656882ff143550066c48294a7e31ebc93e4a47a85a291a8a0c1f501424502575d41515d54f969f893e515f547f638b8353298a1f140e691fca7f3097416b53f3917e1f226a3c8851a8d304e60a847d18254f1e82a908d278d4fc626084cb19714f9625f8af2a78b084c0ba53018736381294ac8d507364f142194a53a71a064c5294ceb873633aa505ca0b061934d61a4930097bf06ec0da8052868f0d1c14a4bdd86760d1c0a888ab02bd292694a8a20948f33a42608d34948b291c5ee8a4514912f765238bdd17bd2426484829699bb337467253e183f21422522c47d09062912892c6eb2249378e85586fb1bc604929efc7231c554f4e01880371d25239666a88e519992eae5d58bfca2fb44dc8be4a0b9416241a529d133271a14b452953d18cfa35b2500ccf11402328c4568d14a7972e645c98b6d23f22afa09fc92d024604fc07982d6864f0b04161832703c205429e3c05f046e525c02b8418a78b1064062c0c101894efe23e8b7ea77709c418a4907920e0c3259ac5bd0b762cd277fcb211dfd01e603c829490d3398c2a38868925b005449653b394a230049118c26968b2d1478c432782a20c9c25053af96362bbc4d488ad16114c7609f82d6882b0a5440d82971b121054a054987985a12ec6124929925213244c3485f90be50ea82dd05b172524e649c931d16894eb68d19099061911de09e84770cb31bac32c53a998022214613539da1322a629cdc5bd291132662bc85e0977b2ef4a5f8c98a723064c25750ffa1fe549232cc6f30df219629c7d0af046d18ee31d8299026e05d29c4c20324354e0e7568fdb048a3db29bbc0a101a54dce2dd94fa90bf217c2f0535f8142552a9aec6631ddd4a5694a8b1c96571bcc37c86fd0cb103ee07d8298925334444948d1e946f39f41238eee942b28540508b2a8953051c32e84a925711a8e11c84390d4628da90fcaff19ae333c90f8cd09db71484295852d27d23b6a51bc225051208e411b8ddf0872006c00e8a36a6af091c7e9526196ae0b6c5b948c1a7de23046155251957202844db521582a2382c049890ea2e739dc6fa8290a0b30fd42754ff7840248527e2c52b26b93c0e00e80c91b113bfe20781508d731c3435c4b8187d22e0277cc9b723fe2702647d1731d012e0601a934c954716549a64a0d83ca41624d0cef913420f9c1f4900893433c0c1f28efe932707d44d042e9840607e44c942e185d2) (ReplayFast.packedGroup 6 0x3bc107cb6517162ce48658ba081df47fc5ae8b3316d6567c5b840bd897e512c58b40bb8ac2105a05cc3df1e3502963288afc814700042188cae810b4f243418347003a558a040c59d0171012e315857e8003037c0008431041e079c04083d90002012c04281bf01020684065842b230e370c6a493451ade3614233408181020004051814b01960e8c0be80ee814700041a48345053a4bc45638dbf0001021600081e7041e037c0ba407b8bfa05da00fcc29185a169c608400188460004218807b009609a419c917b119219ec6b640018102012c134807b073a0e8c215842f084615b40d0820f01960cd419c832f01761614a018239017a454408d8119036a4a2c06e815102ce000400f82bb115e02141d680a3014915969078bfc814b09a40a58431019602944ad93191786312466290ed19a5028e20089a08003052c0518b7d1342000447180850575000600089a0814751ec5a64001a5be41c400087450ea2028c77892f91dd902f6a01804b065e0cd4107814b019612dc0df817923be0b64a00817d21424ea205dc04b065e0ce419a826900f615b410784312a6247848a8811b023206d405d9115135641e47298b77158e15ac4d08cd3257602f203dc0df00f5124e25594868703059c4ae407b80f6083c21584230702124c34491871fe60eac290852d0aca01ca249ca5f070318ec823839b00f6083c0ba804b22a212dc09b817906120b6488f84230856500c2178431065e09a419c82951bbe1c0c1c0891512361b5ca3b84ab28fe30dc1f185a7176230842498bec92370c2432f814b290e2d3248ad3d10c711c0e03d842f085605e416c83090096083c0ba863b0736447ca0182691bbe04dc1978295208e454425b91df2a32052c065838320d214946c08fc909564ea231dc07b041e05d40259151096e04e40bc830905b25464211842b280610bc0d0814b01960eaca2e8f2b0822558c2968d7f0c7654eca378f192752369c95f84ab29e622447438ec280f7012c4c1842b085e083c48d90e100f6462c826911b0a4209a41388703122901ee025842f041e246c870904d00f63cac1388915a8e22b1c48a498382f2246e02589831235297e025898382ce083c06e895d836a054248dc20f04e246da48ac46114bd0b3e1678aad23ed07862a78e2a83b71bdc873404b81be012a077cdc303b60a22025c431041e012c0f380ef074607841ecc17b076319fc1d890d283c3370c144814b019605f40edce871a9903be06f80ef041e012c0f3817b2a7e032c215839b1b864d146a4829d051208941a293551b0a07845be40ef841e012c0f3817b2a7e0d1421583ab230e34d2025c0df009501ce3448cbb0c71012e025842f0856108c03983a3041e05ec09d8ef521c2446c0bc84310df6005413883d90b0a162c218820f1dea446c870817b027601ec09b81790df6005413883d904d200ac00c94e90ada2454a47891b0cea19ec6d880ef1ada076c65f901110fe23242c8893912ba1ac4907902518823f8a48dc20f02f23bd4218817b0df609a41388915291e04ec0158019002a438488d80cb12360eb41e885311b02243c25b8bb708023d3248dce3f2b56523c2d08a9f067613ac18b887f080252b248acb75167e260a1ecc55d2a662b1c6c083d1202224e427183d91e3101ce211842b085e012c77a820f02f604ec870911b02f2418437d8ff307560054138852b0a5a15941e88d81202224e42718f99158e1a2465d953a8097012c1d180df04e2012c107807303be418488f44aba57e38e41229257270501ce10780dd02a204e413489ab046e0c3409b804b05b210c4217842b08460e6c039863b21725004255896720b224e4a3e8ff480e7083c0a8813904d226ac11b830d026e41e42188073122a15346d8867d1ada18e40778331004624e4a3e8b2e922b0b648de8329294e116625b93a880e7083c0a8813904d226ac11b813720f241840a580cb122a0cec22c8e2f2aa201ca48ac20f13560c340a8813904d208dc09b907905b2052c21880cb12ce1c6c6c0807301de19dc01192b1127251f4776948b1faa0f8c7de4073a08e369c71c8f8300e614fc9c181e128ee003c81b44ada7aa4b441cc4321a8fa2df20f0ce970dae51dc2ca8c2f246a0c5caa340ef8d9e35b486684e88097108c215842f0102083c065826904e20374190940300960e74107808104d209c419094030862032c025868122c619fc0be8679250e16142c582d903c203bc37d93bf002a006465f891509d621fc2568b44922b1e8c48d94d083c3052c06590a11822300456b901f184d012e16c938f03c24b848d1865120f21bec5ff801500563d1ca37804b0d622bf4367887f29522df20f0d38f07560b6448a816721561bec0a89563073250e400a94230a560f4402592130e36078248ac3ab02ea447c708813700ba14ac296852f0ac236048cb83cd1bde4332190c081041e09a4218830d027626ac0ba80f121561bec00a891506420eac2ae953323aa492c89983d105b249dc48386eb0de64964275887f188e487a92cc6d1123712dc7d08f18864304ec02f83990a5a159496883211235245684c8bff1229465e0b392589d0f01148cb4e839d0e3a0aa56cf710b2a30bc77044ab89d61b34198922e812b103404a84ab03c1100620082ef05ba310aa55c08b077530e62ca8c38a9531b5ca3b92351d2d)) (q (ReplayFast.packedGroup 6 0xd1414480011dfa05d413b8429230e0a72144c6fd00960e6c0f384791bae0e8c1d282891cc21bc49a08e151aae09143a343f7933251246b0434987ee1e92025cdc31ade00d402580df2692175c6f28db507d22a8a025cd4d1ade1d3c00080cb1b8614749a28de10692012a3a7cdc30a3a4d146f080630e9e0d2614482450aaa01141a483451bca0fa470792ef1e0d012e14490c71b860d241a2804b14ba36fa3a7c34b068a3102025c045006215042aa804a8e87000497a451d9b860d241a583451ade4bdc6a68743217e459c0008db51bca147413b47439b8635bc3a78edb0e851d3e1f48de48e870a246a6804523e600d414483491a9a36d46f58c3d14c61d3c6df874303d6375a77fc00122cd3b6e06593149cc30d248b34d9ba6764c1a66fc68d0d151ce601b8738990322146cd4c37952e2a2c538939f15291ce639c8e62986b0d0c9888f10982b0b146ef4395872a0eaa606c7150306337a604c5bd04b523d638788f4855b0abc15682d924d12ff616d827b054d068e8a98afc81cb02242a283610b2a069c0d1802d204a4d341bb918f0e121f3c066907f1cd616f42f2885d03a20394021952092cb18344b247a58f4a0e0c00a80171cc111ee7df83e31ddd0a66ab79099053110ee298847a83d700c421d408183d6020242dc71f10b511c602b847094ef0304a6a49e593ca13fc53b499383f2264a4e5c20509fe289c00090ae925313fc494424da08a09320dec4ff03790a16937945a827f0a1409f453787ea3bfa23dc53708f514be2978eda892b1a4c25d8494804f009ca68485b8d42272a3b7c1c91e511b9e1a087070c861b9a1d7c0b5030a0ebc0d6876f0fea204c20386dd10b526660f981f503ee2662492c1fd2936249245cc20711711da606b91090ff9044e1019205186d003601990a70fb21da43f6800d02252fee84284e5091a0eea28ec5d70a392fe600093ba921309fc008407989d613941fb90b912121e8403c4ad1808e4ccc984496d87c63d3a46cd5591fa5205634984bb20911e0e0ef81d703811c9e26490308d3f1f3c3ec87d120ca1d2c46c45cd8b9a1a7a377c727259909560008276800720fc421907f0e92095400180748cff09143c1822e83874dec13981c2893b303419c8ad086d30cdc616428b8d2e0a2c931407791661152029c68106120b6402982072afa0cbc000861b0cfa0ce433f849d110654648a88139096e1bbc95e87670b6a10441fc843309aa20545fb83691956348c62e8c7f1a22346438b869b00ed0da64b68369221e328a5fbcccf18e231249628ccc8ddf1a04357c0012a2d127600093490002235403f807d031a081c45c868106720cbcabe930f0cfa0c245f8849d1aca098413b449d8002235430495490d5e18ac26c849d281a10ca33fc67f044a0a2482a8207223e0eac37786092aa1205640a8b41181230345fe85a728ed2fce29e912e97e3081c46a807f00fa05a40dc88b886d3455c36e8369190120565f88c3b17f6306461a8c21102a4e825f8d1570d2a2fcc5f88bf9051a2fda4b6cd1518b234349628c7a8d03081c0bb817900a61a240f295692afa0ce419a86810cff54ec89d456585de0b6c5ab43a18aca3052029c0530cfe51a2029c3a1110605e42d98309000209dc10380532afa0cbca9f94010cf254642c588d51bee4af437a85c30c320e8c09b88d5180a465a3b3c5d325790e8602982072afa467c1d08e3f066a1a06000896c8743000446a807f00fa0634103816926920542029c0011afa0c2402980c704ed014e10381df03d6477c029800111aa01fc197957d1afa0c247a3802903ca0e84a6586810b0a162c064826107fe201c3b34f47817e09da380ca03241e277a27dc8d509f61c024f0cff113c13c96a9d916e9e3b40647c7411d81e204725d7c00106291ade9ae8eea864f0c9c1608baf0d6d0c9e2a883269e37116c22a4f0d957e04345a34ec3aa764f640a14e8785b224621dcc3b909c9390637c86f30dd6004c00b8aea87b31bcc375843907b138461d791b521b64632314c5f70c5137be89495692421196632c84729b83283451582d488d74d8c996936d261211ac9974d858ca6490a6c0c30d2572352685b93d49a6b24d4a744cbfa04e017ca2a4caf88160eaa34fc69f0b41310602c8276986f0354acd89e492eb25d41a9440188024012077c0ef2915104e2958523249a104a617d53d19a6331466a89ef1a762df23b3c4510ecd2ffe53d90a6909f4c344279526946716ec519446f88de05425dbcf99294a3f4a5d8d55d0cda199c7ed4ba180020c2a193c32701f52dde29285211c812dd685c92dd25312d1669d8c96965f17f454c4b1789420a6c010846695d7161c78e46bfa21a1afa08bc3af2369039e2fc80e7022d2ab66e08854953f07f4240864105fe4d3a52fc7090b4e4b02527c3052a591d862dd8760946702d40fd82ff285e260ea4487c90ebe1fec91680d492d325a4984495d8e2a46a48c644df89be048248dc3050049245693782d10c1a0a42471ca4f16d228cc1788b4291870d5c01248af8b2a09523a8d32114991d1617a92b68e074864461463b8c76322c0fe8a848c77081489643e59e4a0f94786902287cb0f9c1f28f2689fb13f4aa7462b89aa4b322b5c15f0586206a07cd131226603e40bb446780a2032220bd3e515d50f661638238835b07d405081ac81df) (q (ReplayFast.packedGroup 6 0x36420a8a43175a0bd459b40d9842a2f5420c8bb90e9e2f0c3b6882f1596106c2148bc917ae0364264833717b503662dd8971139202d410a8bd509de10645dc8415148607ec06c865f11fa24042838a83116a46946fe8825105620c42b685530a7a01bc03580650fea1d74a9b857f236a4b2c5d9883f01164954aa0476d8e2a1db23a7c74f159620be20c833517711d3e4b889c9042a2f5420c8bb9082a290c3a7891726ed1d3e20a8a4312e2272426381fb0eba20ac883874e842b10645dc8415148625c44e482151e3a20bc5ed8339084e2eb45658bc3021a2c8c4cf84b7075e2f4a417cf1d12e2272405a84151486109c2168bc317ae1c242d392c110ba1d7c9228b368e9f09cc5eb44198e9e107c2168bc908322f5a3a7c74f17591db62148bd68e9f1054521897113922f540fd834f0f921fec3ba87c50f5220bc5da874f0eda0ce45ed476d882a290c4b889c90eda2f440fd834f0f921fec3e287a9120a2f0c81984b709762f4c5ec81471bee2ecc0818bfc8edb25c420a8a43139204c423f876d166d2f6673b80d912e227242cb8df5299621d48a7838517920fec1d68df08e9f2ed41a68415148603644b889c90b2e2b2c3a7810d12a646045e88bd3096e194419d86a10e3653440af861b0c5a18bc39b8d290a662f245d98bd717360e14702482f97aa0cbc565833121062f6a20cc9711392260c2138bc2882b25c406c84192a2e2f5c59b82770e4a084419b882f06562f6c5ea8bad12422ed420a8427176609ec5e182dd0b4e3fba417c335066e0cac77d441981b216342168bd508322f6c2148bc312e22724101870b098a141c41887cb01b21c841398bb91d0e1a2c3298b37105e2eca20cc42d17aa03642cb8429178609cc5dc89a308024e4c5ec40d988322ee413980d8922f01bc59b441981b210642168bd48833106448b8bc3123222145ed84c717b30ce456549178852036220ccbd9166e0bdc5d640d981b225c413b40d997ae2f6406c8a431e5e290c20c8bd512e2272448b94d710562164414886f17b22cdc2bc88f50dc239ea797c301166d106620c8f1d883e2f2220cc97113922f6469d8b3681b32f6406c84270e522f0c20f9143179212dc4b889c917ae2cdc8c6833510ba22fc56540d997aa0d5c5ec8bd7166e15e44b889c9040608442cb8bad05ee02ac5e8813d21c205dc031807d233a2f2493583930df2563420c8a9d01b1106609e84751e5e106277dcbad17b62ed43b88aca92e309a478e90050002290c17d842f17aa47fc1348971085e2f5478e834d00020c2c06f900514860bec2188bd708fe2f4454d842317924e7c2b6947092e309a480c805f1e3a10c4802800114860bec5eb89710f9220b438b81fd085e38145ea8efb0a11406678e843104d240140008a4305f62f5c4b887c90ff620b438b81fd085e2f54284888508fe12dc5e894a127aa38148b8909917920e14a2185bb080640461d685e6a00f2a5486a8b18a00b09a459b4ff385de4a6a7f1c02908962c9a7e9c20503fa2a527e4cfc914c20b6c5284897912e343a7e4c2f105ca2f9a7dfc7f715fd2fde5fb8c109ed7057c3508dbe9e3b09c478e4f4f8e12479a7a6c9351b693d1e61492891a413c761348bb89e07107c5c44efda93a1c7437e4eef8d8a057a76ec84520fe39ac7b84edb8a863e7a730c9cd185230049248c1a9c2b2e245ca8b6d249226f266eccdd1dc1383e78e8fa69c17305466e83e91be73f641218f6a99bb3bbc1218edc982b33747ce404b8096305266fc04b19bd338e0258ce2918f012c46344fb809613ea5f8c04b17e10c9e0258326953b012c54e4bdf80962f7a237c04b08dd196602586589bdf012c6f74b1780962c5a69ac04b1a6915ae025856a89fb012c27e438180960e026f5c04b20c136ce0258db29bcb012ca0041b7809606da6f1c04b220512a602584a888ef012c23b4de18096378a20ac04b082914de025853688a3012c2284ddf809648526ebc04b254134de0258d369b87012c70544a1809612826c4c04b1b1106e602581b88b3b012c2ce4dbf80964ac26b6c04b1ad91aa602586a89b77012c90847ab80961eaa6bfc04b1afd14a602585289b6b012c6dd4d65809635926c1c04b1bbd34be0258d2e9a1f012c6874935809624d2017c04b005d21e6025887890cb012c43245e9809617a240dc04b10351ee602587b88ec7012c3b146078096181a552c04b15491bee02586fa9a33012c83c416b809605aa346c04b0d19184602586108aa3012c2a844f7809613da1ffc04b07fd0aae02582aa84db012c13641e9809607a20afc04b02bd05460258150823f037c08f477f8096360a276c4ed21d61dfc68c4d9b899207e494e90e52361065e010924d0c6e065c1ea4d6f809648bc0108f029ac330ac5a3933f1399355e00a907c9a9b00e43f74c8991aa268a620d165060e194c39194df0d0e3df414988c8930708042dd80b5130622c2531c35d02da0c5252ec04b040e32224cccb8716a62d7c3d38b428fef2a040868c108f4b5484476474f82621c6423f90068e8f012c6f9400d87ce06a40064735809640bc31a46fd809643f2378c33d06862ee233fcc851956169c653466589821fda28ecbb12aca3e5a1a5c5550cfd0d162e493f4853b19947a242898116164c93641e786ca022c39a41d988ba366a025c04b07460e940f381d90696) (ReplayFast.packedGroup 6 0x221e1e891db0b39207e0049504903735c40768035120913ee0508a0e81db13ec7138d7109f603b440d881f110e106c210888b122e13c42778d131a36136c957491789de3342445c4fb110e106c40f8d7109de388471383eb19a1221ea87881f9ae203b427d881b09ea13c420f8427085a0ce471387e71a0233242d38d029037365427a881b083e109c217842d198a13d4278881f161a2c4471383eb0b4e38842698b12903f113427a81a9014238844fd86cf2a2227f240dd50f089a13bc20d881b160a06a47f08e209037108422684ef10362ca471383eb0b4e38843678b2c90371084211844d09de06a40508e2114261b3ca888a16901b13d42798427085e107c5858cc7014227da3f3c4d5032608340e044fb81da13ea32cc6592a3e4c2a301d097263d151e27a84ef084e106c58744fb9b1a13ec1cd8dcb08ee376227dc3a51a9d03b66b880ed07363712076c44d09ea13c427780ed1c32461c1f983f9084e106c67f94950bce38149ed8c7518a2382413d8c1c81db3714226918707ae0fcc1d183a501da1f7c3f583b71ba103b699181871acd024630180ed012112162a0837888a311448bb447789e613bc0aa9375030d0ed61da87e726c911362268d70883b1074678444d9bce37b427a84f309de11341cd83a3074a376423b84fb0cc61214404880d0fb6421440f932326c2206c2a344fb89ea13cc71d8d67008e0e343f087df10421fac9b084fb10370faca83447789ea13cc40d87e1110e11dc71d488789e613bc3319323090a540c718481b89e613bc401880f2a1212143318e5c8a8f38b41a48e3689f737741a48dd0889b3714226839d1bda150c27884ef006a206c1f483db12be1f5441085471c5a13ec4179507083e38dc24d8ce08a8f00d41ed87d310921f3c3ed8ded0a86257c1f4881b089a0ea427a84f3071a0e2c0c380090a2e35743f69025110e06843588d6309f620bc20f8c86889b37b42a184f509e213cc277844d1c4a00d440d854707d20f6c4af8e3b0f9e1f4c72687db10920e2c28b88871cde126c1fa888b105d11366f68dc5006a151c1ed844d1c661f3a482c45107b5222e20f8ce0905f13d46624547903637b42a3895f006a13d4278839d1cc6222c3ea8e791c9a20841f49507081620bc737488b9bda151c4af803509ea13c4731844d0faa39a4722882107d2541c2058e65105f126c1fa8cc8903737b401a950b1cbe0f6c3e787db103638c41ce8e5d089a395240dd323030e204672e83a91abd13ee27a84ef084e12fe20d8cf288ef0e340238d66889b13cc277844c88a342a4991444d9606398a1edc545262d061e27a84f3030d0ed61ed83b4883313d464184ef083e322a13ec27d0d2249fa131c33504ed063e721825f07fd062e7c783e91f3904a677e863481f33564131407b884e081c19a832f00f618ac26a81930dd61ba4391841f289e12c485b80f901260f4429581290232046c27d8539120d04a603d819309aa35d207cc07b0326135431586e909621c8c19a842d084e081c0a889ab1a5e04e418680f90a5a14942ae8df70f72462ca0f407b840e01ec09e81290372054428781b5223e1bac4454129825201ec46a8525031614c423b418b840e077c03d813d0caa11e40178335000210b446a818f00f6113419a842d0002546403f9410825301ec1038129037e44fc892850e825301ec09e832f066a54644bd807d11160e7c6ac86511b0103061d2817880f710640df832f066a00042168339097e1c8c62084010eda09dc060807b0f920d3c9d08201140903068ef825d04c201fc228881b180501ee3df8335085a000413b8257083206fc25f868106720cbc62084010eda0cf420f865f084e030441784b700f613fc103814b037237945f88129122e369c5178f83257e411c24580471012204483f874b10d601c4989820109ea02d44c181d118f6062c68a44bf8002109c19c8419085a0cd406081bf105e01ec1978207159612fc16c8bf1018209dc12e8ecb017e2ed41e783a512f112fe0bb81e5027637945638dc8883301ec19a842d0672109c00094f9083e2cdc0608905083212fc68a85a7140124166558d2514120bcc48244198002109c19c842d066a030420f94f9065e10646548c7d1a2e2ee46904419867253e431a83350c4640f480582f308312ed67a38bb5195231f468b8d25177333dc2d39190966f10b4a7c8b36976b188ca1f8bb3920a32aa59bc33511aa2cdc5d6c2070002046408d8bb480f70cd4000842d040e01eca7c8bad0232046c5d98bb5a8220e025d9c427085a0cd403d94f922f22eb45d9832f209a2fda5d9c00111aa511a5d6c33511aa2cde565807d00fe22e2565d1b911052726009801b292501ee19c81bf096e0cbc19a84271392453416c807b18822fda4e4c339096e109c19a813b139204ec21681bf065e109c34082d917ed290e132951693932b1c03d49178272107c285805d2872404c889815e920b348c4c18cf8920322c4a078b9a91fb0804a5e407ba9d601ea417c0530c691cd6aa48734818330046088c2d184a273400f8ff680f7333c66b906d1909014610388d503ca0144060807a8edb30046508ca318d64b1462146ef9c16383a20cc3390c6a1bbc2138ca9195619fc60084190c460ea495a900e8e9f04f444590e0883332a433f900c882b0ce431a4215883e0e741cf945c81b3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x58c37281cd038e05320cbcc2b15b611f456c40f7927251f40758fca81931834198829b002e0324254842b20d103263068331053603dc00e8021052e42dc84c833724ee1b2c3628223032e1be4a3682d50192104492585e90761032606f88c30192338a0cbc60d06620a6c0108297216e4264367957f27b60cdc36586c50446161c17582150ad6104c16584cf032e106c1e944cfa8de0fec43f91791f2e54d45be814b176e3374707800d1e6d065e36786cb0c1a0a6cabf819689531b2c3068331052e1b142a684a90b0e18da254c3a309521834198829b002e0a5c2a686cb0672088c2e185cb1ade18dc83495371346109c10b44879d7e3fec80184871e9112fe5148a1d05e6286a254c60d06620a6c00b9278887310e411d419780420f545398523032d03262b5826104ee171c0644485a0ba535a23bc8d50a6511d683480171b6109f612b85970b8503e607c8dd68013002413e446f80121b9a228c0091869039600480e4889b00242ec44418012451221fc009241110960049088883b0024aa0441980124ba21eec0090ef50f6e004877c83a300240e843b780121cfa1dac0090ef10e3600488608717002441d4375801220e2175c6cb1ddd00ee01d9068842b09b437e420b808a155434f41cfa33e3b520e5c9350479061e09d8a5c81db113c4e840918a92181c1484009801208540e78d7101da00d427a84f109e60244220843f00161454ad7838c812303b410a81cf1ae200d427a84f31002200c3ee87d50a220e2a004c215039e11340c381cb00121434105809101da368472a847708a2204210ac44d030e072c004850d04160fd4285809101da0dc46b884f50816189c43c839f042a0bac6d08e551abe397c0aa83e914fd0bae04880ed1ae20bac6d28e6907d253fa175c1870816072c1fa809101da35c427a82eb090a36aa175c39f01da35c4a7f94fd07d235a2105c3f50936386c27e41cf81da061c0e583f5001235c420f8e3d07d220ba0e5c00909ea107c21389171989061e0c3880d012235c4076803509e213bc0e58e491b3a06a426788210faa0dd20e5c187101a35c40768035076e42143e78374830f00240c384d309a212dc0768d7103960f741db90850f9e45fc6b880ed07ba002401a844d0c361b8c36f84f5076a331466b9193084a334a0e5c009030e13440768d7109ea393c1f481c5883e33120c3c0ed1ae211d40c384f1199d061e00484f509e21072004c4f109de00240c38b2509ea33fc6b8841b084613ec670418789ea13bc25f818700123f842264187801235c40c384310396108427a84ef161e332c05089f8830f061c211950e830f061c0e28009039e151a0e2c00909de245c0e78b04830f082c0048d7101da00d422684ef0a8a0fa40e58433160a33944f883db12be1f3c3ed818729fe06a472c8e490c161294253840d081e0d6c1ac846f02bd061e27984ef19b60e4c0048091038a36746cc840d081e0cdc195835b04ce0d640c382eb095246ba105c00901221b8c27984ef039610cc48b8cdb160a339420c8393039e136c1058d9889b735c437181a91c6e082e40d91b2839f02440e78d708397072c1df950e839f36ac0d48e72839703b41b883fa8013543c20d950f012203b41b886e309e207140e786d909e613bc0048df7122e338466d8193118e07044f8820b0832414c3e487c70ebe2164210839319ca49c42f24009889a2a24a878421096e06840768d71089a186c37186df09e613bc26d80090ce2336c6728ce90726072c72791930a82257a0e5cd7101da00d427a84f30a8a0f6c4af87cf0fda207c716400989b6543c21084b7034202446b880ed006a13d4279840b0936072c2a283e907b61f3c3ed87ed00120e346cc94ff1c61072e04880ed089a186c37186df0db213bc6d58e3d08a2346c2ef8d1e812303b46b8809108ea221c2778cd1012203b41b883fb120a13642a3890509ae12dc4438103089a186c36f84f50396071436c84ef035e1dd444086bb0836341a482c4f109de221c27a8cff0122106c3388ce0910f107c04884f5084e19c4662480d81da35c41ee83e71c9119c60768d7108eb0f741f48e4e812311d4048844d23b619c48a181208ce31134048847523b64b3223ac4f509de33cc0488917101a113427884ef081611d433892f32572317a338c80d09de0efc7028c4a88eb102c207840d0122245c406810301da0dc422684ef08ea4bcc25284a714ee0f1c1df894f110e19c4328826d27fa00e4657488789de253c406844d250e05ac5958549195d19c62778ce7089a186c0e286d90ce22a1223ac40b0122245c40684f109de11cc23a86f303ba12c4689480d89e213cc277949519b60efc69340918122107c27984ef1a160244205844d26b62412338cfb70ce10246443844d26b602444068905aa3e445a048c3f501da35c427a839d012212161f48cc4812335c407680351cbe383473c809123361212406cd7109ea13c42798cfb292a13544064887889a13cc2778ff1110e0fd49ad8d6b002a2414205841f2572342a482c3d10a462592443c44d1fe24f6c4bc80150c1a2414899865d12f627dc213888693ef543c4bdc44d1fe218349ed8905294244ca48bc0ed1ae20fa41f38e72920b13c427984ef25ba2414205841f122d25e69ed832f0fdd245e95c8d26920b13d427884f3213233ea445c1bb02a1) (ReplayFast.packedGroup 6 0x7660da832f037e04640bd909b0f7201ec46a84af0dce118419088650c1e37ec379859f0d4a241c0ec94708c1f44c430985310a4a183c505861128e1219652993908643046c46a8bdf0642294c82f46e7836a0cbc0df811902f6426c10393d51a320c3477a832123a21bcc3a744af836a0cbc0df811902f6426c08d87b9128a081c37384af27aa0c3487044af823604643dc8945036a0cbc0df817b21361b9c257833900f623545299131094a14c4292860f1416497c3088ac728e22d42373c16f059e2b6a257c1b5037e05ec3dc833911aa12bc6fd859f0d4a076456c417b8f7210a40bd4321836a046410388d5153a21920bdc7b90be2108457581b502f60f34a5b83cf0a56148cab5801b153a462c697909282f72bac197811b11aa180419c81bf00f6081c0a58af502f61cd4190887f07361b9c76286e28dcf51f47e58fb10dce3a9c5448eec864325041904af582de0e9443f8941176e2df2575c5ed0f73000408c811b00f609dc4aa8265068a00040df81190236081c46a841b04ee06d44aa82650f6603144d587b90b6a1744300901307e61df42b68aeb137a2db42008e15172a3a6c0678f2295d70684a47840121623b8472b8f7095b72b1c7cb4ad98c6a439c4608fd095a34a4c8ee4a8d87561df49e783d0951300b499b8fd6950f1df48c54a85805a213a53fcd1b19e64eac6524a7b994233bc9d58d0c928b17244a24a1b85f6286a111c07b15fd05362bc814c81b7036c111404b83ba012a32ac64f19bd10ee32a843a922f29ec48b473f8e2e1cfa53bc54d27f529ce0b49196810b3d2c0424a6d86c62b4251ecaeb02bd11362ed844c943707f48fe424d869a09321d7c4c1075d285e6f98f9c924b0bc4492475185b21d4204ac59d01290b3e09d82ce87030fe475e434782da0e02165c34705961b92509c2a1054a3cd2508cbdf12c1283e79b8f4104863cc24fecf451f1a0a7c6e449fb89964fca189c001062512860ea81e5094127e61ab87659dc21d9477949f791aa218419449d1a396520a4cdc53d069525fe26291d692f71c2c81447f7866a25fa05ec0bd163d130e57f84c319ad09fe8f880d3039202c40578007063e4b4c129827f24b51dee57f81210fed121e2168b7d07460e9417194711dee23941358a9a85c70e8c4cd94790c9a3df4217841f085a0e943449187073625ecaa984ff02f24b645918aff05c63e5c79b84870352302c3bd49a38dc6522a4cdc3a30d12461c48d83a502f20e6c32f881b1b9a3bdc43d8fcf1f5e3f347529467225d1fde3fb8f3692f730cc88c8474874f05e41d3868892f30c541868213151925962d38f4e92bf095c8ec488d84ae47523fcc2a51e85130e2618cce8fd728a41788af88fc31b143658db51b6610e22ccca3d1b99021e04385988fbf13748a4476585423b7a2c1c71b0d8a18bc3b2440fa84a37820ecc583220102462f5809080a31c845d44005805601440188005083641a2002c7df1de61f7c02880310fc2103c77485f720e2001477581d920c5103e3f090710fbe246c1fe8051081e107c018802b0cbe03d49e491bd0736108c3f58ee51de20d249b68eed29a21f6c35a8a0900da22323f5c41b0842108c94a47e180a239f43efc3fd00a2103c0188005005a3ab4754839b083646f47528e9f1d5641dc3f087df10061fac9b08ea112be3a8c1a487f892bf17dc22e84428ff33aac7568ea729a20fac3fc440f874600c2062c16702da0542018c0311d3a00b47714051883e031406f913d12be246c06280f501e2007446a802b02d6014420783a5075244a470f841b1aa224e44b240c591aa246c01580c5024605ac0da812492cb456c7d2495f9236253e0b788c2926b1484296864f00e5246e53d8917074a411a48bcee300663ce22e3c5c90b8a171c73894268c3b187441949059d1a3e5a463c695251d222e29685250476396a443c183251d21e6303955083d707ac91d486d860e246a3a5c60d019218e2144c02d0a7a0a220f5c7d90e9607aa435c04303a1144610885111afa2f92430c07d00fe065241dc5e122124dda41ccf0b11cd20be0908d531e6d208e4e5901d15e9207e0908f3690372cf41d54811aaae45b230ec63f0d221874383837510d920364ce8a9714e24eac545405b80b647542d988019dc23dc412b8f9d1cd61e4c3eb887d07463e3a094c55f044234dc09447b3836a222a3bec3f307551dee5368a871336492453f4779806e489a3b4c823220a0f3c2ea956b02a11d8e05092e48e7f1c4c3868d3c8e4f34147098be08aaf155c52646e788f64102372c15f06461d8a371cb7d0dbf55d45c946d9a8fa48e49ab46c9a42e0c52239c39d08e51b0e10187688d3f548c85246858cc611ec80643338a2e0cca338c2eb1ec5170e33b82eb0c5a18bc2e145df8cea16740484031806a00c473e45d99d3637e474945579b0a239a2a3c6c30d92057a2a0c2dd0f6514ce18395a307523df2293c2110612447470b451583a6149a288c211027635020ecc55303b1013e2ab804e89fb028450e44fbaa3e182c9cb44f59e1a28d2279c6851a9613c6329909089df405c4358fe889b70bac31a44cf8bda057a254ca9b28e1104e7678f4307c63cf2208cfbb1f9d0b5620c8f0883c7078c3938a11097a285a111c40f08cd085610989aa82c718bc31685c31b8d0536101871100de120c18094612566)) (q (ReplayFast.packedGroup 6 0x16ec0658cab0cfe1c242ee906b2282328c42e8aef0c561fec374945291273294653867f12b6515a441c6d30dba179243ac2eb06751d6e059836a8dbf04643f745ef912604647f2435d8aaa44e21a3c8c10dbe3d12174c9a5138213244e3421786ba085a10ad16b07a102462f78090838b264c1748f0e829b04846188f3681972df40468a811822292c0658cd103fe071410a89ef00de09cc1338cd301b21c540a692032b2a33546248a4f1999085613881c581962df40468c11149632140e2843112e2108c6698cd1208a1f243fd8cc521da47ec8ff8c49070a38144ab41c596fa02346088a4b0196334464290450f921d7c54081ff13de4f9c03784b713920714669899114360d1c4ab81031f7e37dc43a41c5811a2a040658cd103fe2df46088a4b190a41143e4875f13de01bc44140cb96fa023454080cb190a10bc4f781c5085a334a0e2c06f03fa0712065c215085a023454081fb16fa01bc6088a4b19a6032c20f8cc50b7643243ad875f0ed621744728cd706722bfc3bd9353060a04bc62448e596fa41ac2b682672a6e03648158c48838b56843e4875f21920712441c4211391085621789ee8197032c046841f185d02360468c85042a220c66b8cd10e1609cc13380d9000227bc668820316fa334c90d8335253a2bfa441c08d066e321210ac08d190a085419b8cd68447099c06c4215885a334c0468c85083e33142dd8b7d0e12099c60880d9042a33546ff8533065633346248c7105ba49ca10ac00113de01ec57f81f5299e4674624806306060852046c00113de088c441808d085a334c8d393ab03890236046822311060d3478c84b721fe2504233c11927ed0236668822319aa00044f78201110602343e4882d0e262df42338cd31f1619bc4c89189198a186c47284b722a649aa233c4671892088c66a800113de0804441808d0f8243a45be8421198a539413580d888cf088c00089ef11062df42338cd319a2335400089ef040202343e487fb105a1c4c2108cc525922394702838504d647ec06c446799a233547c58991198a52844724223869a00045be89ab04460c1c329853329ba536c13b86811e32097c49c90ff0d42371a111cb7d13560d340008c4912ca1ac41118cd1208a1f143d789a313fa2df44d58c4912ca1ac41118cd1208a1f04874800113de3314a72893701b1088e4d5800113de08044a3842d083e088c6698cc50e2e50ec05a93ab282e235c3e488fd026604d403687fb0132119a4b2cc4916fa26ac00089ef0402335c38683530f8a1f243d787fb13462594216841f19a633149d58b9b11ae09141c2898c92cb335c6688a1100c62592509c11922a1284600089ef04022df44d58cd70e1a0d4c3e4875f069a27244fec4211d9609da4e4c9ef219233124d1cc49044a268a4d5c2ef1821268e82a898da58e23846664965800227bc10091f915fe0464103832f2a3255f46388c11199a4b9c624494584264b82468c885158904de12e89ab0395040609b81008dfb17ac37e476f8e4a1dba361c0b50b761b0a447c11913191a0608c868091072df417e8cd48f23004c00d82330f2121962dd8715252d20e608c888280a704640294821859e4bb23d6c03914224e62220c1830d2a11023bbc689172d10ee1bf843b229d02f6a2580bc899b1ecc4b04347990a33549118cd0864b0d5c79b419f899622fa0cac25f1bad02ae5808955229204ec1d48883223e05d409381f10ada095c4b882d90be2099415f819f032a106ca5780ab20a2369a0cfc3d707ca24e44c588d120a1063e135839d1c0a3ac412f83a900620c5416382690f5a157c23885b30ada26ac0ba818f01e20cec6bf812522921ac4078810302fe05f416c8015033e12343508db30e0a06641f2898b20a20284447942b194906660ca841b0332262c828901d015506667d18fcb06f21f5441084cd139647fc05589de832b23945a540ab94fe29ec0558d2119524e7c67b418f84d6097c0c7822105b20cc470e8199064a0ffc18a830d1d6221841198db3032a1c14395803f0206109c20f850b079e21fc4f7834729d6130c57f8ccf1dda3a9c0678776831f0afc30a818f209d1ee66e48a1313f91dbe3cb868a8dcf3b3c1528ef28dbf3c34a9e46a595ae2fd461680a112c919be17e857911460d4c370866e8c27184419c86128d3f107c34f46138d4a184436f807b0c2612dc5b689bd25b229342168b9513063c0a352c3350c211a7e4c18b8c8c270f5c21786e28c2318445c98abf096e10bc591842d083e26f40508e148c230f5c59f460f949a2b1c10ad11b1dea0852300c87724ba09622fec70b0ede4a92233ca6d17350aee00088d5057601f42338a5c822b046410381c122a204540ef8bf08a7320e4526452f80de2e4a1a3ccd717662822190d3d50615076612e805e82f75284219416587be0eea08dc8d51391046619a820702360464197817b03b20c8446a87b303ba059409c813b2aae180482a8d351e561484543432183be255429c852f1b0507665d6816f02f6046408d83470a721484214918b197905ee3dc85d7037e01ec10381a111aa06d419c817b03b2163419091a31a322384a868387005e30cc16c816f0bfa51bc0188093085221fc4d184af9d2e1b5c34f9476864316343908119040e235443283211bf648f49e48dc28643163421087210dea44a421481671bbd) (ReplayFast.packedGroup 6 0xbea1aac41b1611042e1aa819f069a29c4085836906be0cdc62e435f869a29c408682df22ce3cda085c7150cbe132494e8829104a209c418876b0f6a438c433835506be060c34a877122ba42f46cd92d52146449c4888be70216041497f841d10c602c4a90435f97ea30fc08682df025e056c5b14355860a380a192c335044e27341928305029a292c4de4325939a0d3453889d305be459c0a642fb917a54dc8b341f3866a07ca118c8a110ba4b020f9c337069a089c538819f03e630c4118870905f6107c2138b09019616ec05a85a7157e448492242fb833e0d341138a71066e07cc1188709186204340cf841f084e306c065801f0b765052118cb1f021a30b20f9c22702420cdc1ab8f3703e630b45258b9883e70d5c11381211e6e07cc56b8a4b157d07ce0cf8227066e0d3453881f30462273419586a5128d08c61a6822714e20d5c0908f3714960b7c1a6822714e2067c4de8b5503e60cac1338b63197e036419f8183171e16f4059813107b60f743cd87b710ee0d7c9694227833e089c392832b066e099c19a8abf15d2036458f8ad70d2a16f43848527162a2484118854115c5089e0cf822706560cdc1338c7f1412060c06c80b303ea2e6439285271242344462e813508a1089e0cf87090656099c06c822705f631e44ed8b6304060dba17dc22705f62e4c3b88b4685f7099c06c819f044e0bec05981f50d2a060c2de87090e4a0c943b885271a1624848ca8c56864b07d40cf870906de309a17dca030ee22732113c19f04ce03642de832b0e121ac46208dff05f6274c4de89cd13b627fc11382dd27b90bee0cf826701b248944a3419f8daa28141aa8b1b172a30a40d28325080a0bec1dc8d23087653e46208dff09a2316468680cb05ba067c3d8942111c910ee1dc8d23126e069217dc1a5172a30a41aa82fa880b0694202833709ad101669083b91a463d1c31a8355163630a40d28b9505ee0c9424686d5140a1014181900f1fce3c1476d80890b2a02842d68b81019621147fc908507760fcc80044059852069462c87a711c90c9619283b9866e0692192c1a506aa2c6c36a8a0512e625dc691832511fa346a192c1a506aa0ee459142fb9c0e04845258324834b0bec36a8a0506aa2c6c0fa81a5194e30a45ca82ef069e1f243af86d31a361c6406883c58836032a17dc1a50daa28141aa8b1b194e30a45ca82ef128e07d49af834e834b1b545028355163607d46538c29172a0bbc1a787c90eea0bec54b84cb1a46069410984a6834b132c6918b950daa28141aa8b1b03ea329c61482ef069e1f243fd87c105f62a5c19e8d1b0a6a12f42638d1501961a848ff843b034a03341db83c5115210121e2c35516361b545028d1b097a345426380cb18522e5465382ef096e07d41a787c90ff620b417d8a971a42141c1e28d0c88771b545028355163607d46538c29172a0bbc1a787c90ebe10ea29acca71a362e5429a8c2889972e546538c2905de132c4ab88851a35255e36a8b95194e132c5028355163607d461482ef069e1f2486889558142251a265c355163613242658d1b128f109c06549379a361b545028355163625cc4bb88fd8b7e23961958c7a8e17131c95145079a3611f447e44d786aa3d1c31a81211c0e3d12253c35516361b545029149133e25f425b8d1529de032a1aac8e506aa129a21dd2cb080b106c67a43558daa281421d8a9700f6346c1018355096e1c2c28388310f960464103834d080a3484abe840110e1101636a8a0508762a5c03d8d1b04060d5425b870b0a0e20c43e5840488770cd465386d508750d561aa84a7866a329a1aac33900f6346c08c835527ee34521aacd230daa281410192cf06aa20c221dc2fb17291016a9c8b94878b10ec1fd86d5140a106c67a80b522c204f41d6840524560e1406c88e108f21bac1e2807f1072135a1e2d58d0896129c09e84790de61bac47083c522c223547f1895500fa34bc26bc3ab1636420426489031a4510ee8b0813d11aa0dfc1be9173100e2c6c93d8fe3099210ec1cb8d230786135a47ec9891a35135e26b937d089226040ee86a108f21bac368923707f522a638d86d5140a02d445484090b6a371c0af8c590ca204d468648a9870a11944708d0c8dab09c465388a90856032c36a842f11f922a649b8c29000222a249bc93704e2329a49bcb1b0856032c21793931a3523060908e071e6d22a65258b948dab329c0008a9705e230a217dc2fb0daa032c4548b1b118223f668d891911cb0ce469148c191522c6c50282fb04020ce4691870d06a61f243af88c1083e33d2454c6d50196281405088a88dab0f5c1a686d4918301bc10090c891530bec50282011e2e281403780d28dab28140378ca705f6032c10084271a3641143e4875f08361b4e50290c919e90a1e0c182f103ee04bc13d828706a61b4c36a88a9110d0d7e112827906bd224e08c9134880f17c42b68ca7080e277c4b885bd000229c4217842b194a032c0ff93b92306256c2eec33915dd101e2f88ca70ada17744498ca50746106c64985bb016a2a0c3fe84b710ba1fec20383ad07f5224e21385dd8be2177406585f10ada32944498ca706722bbc26380a12312209c41590e30eba566c0e492e28bbb032c653856d083e324c2dd80b50bba0ce457780a103ea03543ab87f5080e045c1d68ca31af6267a2eec0b5194e))) (q (q (ReplayFast.packedGroup 6 0x23fa09bd3b1153102462a48f63261602442c741139ada18c2087c20103ee26ba014c5bb005102ae05a85bb21ba473a043c7791e71015e05a811280531c3c2f2400d801a0e8c647400d81960f5c1d18eb51d0200d400683f51d823ae42a2808b0b26109c43e87ed204a1f3c0d086b117f500367608f9707463ad475f8e81006a0f5c6aa85490a8a0dec1fd87cf0fb20eb42f8907f0fb61d541ce841b084e3adc46a802922aa3abc247881d21663aec22d8465247a3cdc0bc81a91112003455087ed016a07ec2dd80868053161433d85df21ae5554759400780ae0cdc003858b0629001e00383370e85001e02b8b77066e152c29285230abe088419c88c50b122ebc18a830d058e043c12f8d7f229211c40038d57004200548a483a9223e10cc0bd8097079207b405540078abe16cc11088c5062a097c238830d04660b1c003816d031d001e4628baf08660ea401f802901c6231418a8baf05b215b4a22926b07a62a940f880cb033e50d420383e5219e3fd4791905113161bdc3e485b70142212c517875f12de25ac003410f84be015c19b82210a4a148c462830d058e35fc2a5839d07f6152c1d480310836015c2af83370442149429188c5061a0b1c74a83150fbe0f5c5d7858905b214ec19c86b10ada066424690572aee0f5409b8015004205b40554057821e016c19b858902c606748ea805704aa13320d5d0ab29d1058e0b1819d821e20020b1c10f0b1208842928523118a0cdc19891d5209e32fc00e829b0f7209dc000842f025f06747cb410f866e0cc419c85f1075214942918221118a2934563860f02f2040c9f4810f22a612dc0978c2b169a50cc17e903f17de3b5c603412f896e04bc5cb82ef195104be17b943305e62e945ae8ed71571043e292852304420b4c8fb805b118a2932084c05b05a5000e00183390211000e0858ca51406000c63c8d1f11be1f0c43387c10f6a1f243af81090402067c613810f040e04640978c57118e4a440bf8d13038212dc26c9451019504be8b2813b060e09e444992d300c64a0a087ca95021e042c6528a03033e040c0d5410f984e042c6528a03000631e468f88df0f821ed43e4875f02120684100896b12de197c0cf812f0356043c083816305464b4c9f181c925ca035c03287a482c70bc446f87c310ce1f143d487890d2a1c5c35d84b71bee0aa413c827b18ae194c16b8b93044a01bc124412f91be1f1c42c87c310ce1f043da87c90ebe1f1440286950e2e080444e85a711e251442f086b92906189430f86e10b6e16e4a32827f0a3e20d43c08741101220fc04f83e10136200c3ee879504a60c7c18d81c9038e0a8c22280d7248a37a423595148213000c085833b033e280c0858ca5000631e458c91c70f8a1ea43e087b5184e042405080cb025e315c0b1827922ca2a5408681ab94362e4a0b1cb191406067c085800318f2042405080cb0e36235465291c70f8a1ea43e487c10f6a1f1c42c8c27025e315c04c87fb030625ac4b7831d21821a3c36e86970d32344c2c389030e6e058c679944d23da220c29e873c825f060c16d88c704f64a4468f8d130e36240c30d82a88213309c65291c70f821ed43e487750f8a1ebc0c18a030402235492481b1035633cc25b810d152a04bc68f8109044e315a084d1c70f821ed461387c90eea060c10081ab021a2a54084875f12d625bc8b28279063a0c6434c8006844f1c6c16d888728421a3c68586d10ca2056e39b82ea825f060c96a88c704f204ba003c71725ca474c06980af0162094c003925a825f459462b40038006042c6528c2705e204bc1138131033e1c5c501814b12ea1f143b58b9302b604341978b18844f000c68594a1033e042c65287171406052c4ba87c90ff6197c53f8cf3115a02d446b8b9b0a7a53144b4412f8006315c097810b194a280c613832f163214bc49241c58d4e44a2001c19f0216280c1978b19194a08048e287c90ebe089c05a8cf300064ddc1e24003952a280c085819f0006036411380b519e609d46858ca50402309c8e287c50f5e1ea40e28c5705b64b1c1128eca844f3294100819f152a0cbc58c8c27238a1f243fd875f0f8a1ebc3d487170cbe47c406b80a1013a032c0e28c5705b6106c53f8cf3115a2e6c29e8385225e238412292c71a1507160318c27152a4594183827902f22e4c08182ef054d000e1978b19062e329450182010cbe16f461391ef238a1c0c3e487c10a7a1d7c87480030f9a0d2c43b400384021c0c29e80b30b7a1c5c16d92a925ae361c2ca8245045608a4001857e82170c940f9834d044e29c419a819f02160d540e28ad7162a46ac09894d710521dac55f82df80de1d120e2c22703e60cd41a68a71038a0c940858355033e048416f810d184611fca6b87151e1a486c11142df833e1c541a68a7105be0b64182894d18a62e3c815822285bf0d345388f3705be11fc0758a4b18450b7e79b834d14e2197ca6b8829104a209c415876b21d2438c3ae836f248a2d1c5c782df0262057413380d90b7a248c9d2899b10ed0dbe0e481cd02ba0d7e06681aa86ab04841a6835514e1042e19a8227024207cc1a68a7102160d5658c8c27021a0d5c79b8a4b17250bee90d8b4682170c940f9834d044e29c419a81c50656067c090810b15d20cdc58f869512fe032c0cf834d14e22afc03782fb0d860d5217dc7250ada) (ReplayFast.packedGroup 6 0x10bc0008431150209fc57f414580022214138814485830ce41048271002e000425b8b0122a63dac37486c9134200043bd42098412032a13fc885074232346068c688413005c7d041c784e200042178a2708622e543089107110a209c5ae8b41157228c4871918081bb028c19c842f04e200040a48baf0e36401c0908271175e2e8432983d7002e03740708d770b3a02540a882c1038e3944a7983e90105071e2178c26812b0254a0541498242401c79b4145867220ba0a0c2f1272504de00b89a0826321f41bb8e80822750c466140ed8dc223d205cc4eb05f1028e21580ca80333f5477683e91f49005e2158019002e0e8c000868904e205241d180170172050409b868904e20b6421180df028a51dc11280e101ba1a2416c842f000209a402583d902a21a0c38281132042028c65880ed0bc62174429882d21d22ef44bd81ff192a384c52040ed814600042dd8c9501d9044e2178001038e04c4540863b02264e6c5e241c7885e00040e38209291207f41028aaa841316ec2de8bce838f00042188aaf1a6211fc69c413182fe10bc00084311232071c6958be10e4e341455381310f3a07f487d41c7885e03b48f54145884610bc0008431172a48045b78b9f0c26221451c827f171504de00b83a300321a249e491bd1b8e3bfa00cc019172e04dc1714141817210bc00082091d1a082405c8017074610bc00084310d124f248de8b95028248042d381c7173d050600b83a30d1246f49e4839b00024c04a658145028228f4392830a84130e6c1d180df0196082417e951f06261b5c1f183eb1ed20d24a3e43138736082417e94cb03aa0e8c00b868904d2012a17ec13704130824171c42f00022a6405c423f938a34cc6964209819602e400b83a3085e00042188689279246f49bf85a721e2071e00082710d910526980830a826f09c41d180df26020c4c13484a8822710c40cf40ed8b7616f45e5401981720e8c21780df0002197c00c826901d9006621782710cbe02e41cd801881730e8c00b80b90cbe2fe428e40b99f9e0e8c00b8137237a4f2413881131f2e10bc06f8001086202e48738b950d9252648ff8ddb16d102e609b80170746044c00b83a304d23e5c1ec8afd01c2012c1128271084610bc0008ba1057e02e409092c31b4e51ec7e540b981ba03840a881b921de064c05c413784e2005c1d18113175e3e5a089c0df05b23d443bb40f79502043457f40ed953212a47464017802e0ce413482710a9a0e6c21183a3085e037c00084310d9e032436586c51ada41a431b8013002a10e43a880ed0d52459c702939501ed03b67cb8b3d28e203aa00cc001026d005e1348271000210bc00b8a270a9a0e6c21183a301be10c400c90ff09d63f2c089881b01d9044e33e874681db09c41d1842f01be000421882e326ae2e545cf827b16dd006613482710a9a108c21784310e56044a00bc2710a9a108c2178431002e1cac1348112802f30cc8348019002e004c07080dd0a9a0e6c211842f00021964076937102a239040a4843104d20cbc3a3867d1d8503b60709187084610bc0e090ef0326071c7e78fcb01da25020e3d18720d2005c10493d90a9a00641cd865900260e8c6fb8423085e037c000843104d203ac3a386392a9254ec33e888b047e51c2076c3eb07be3b9a05ccfcb1f9e03b41f580b881db09c42178001086218ec0e380ed1921071e0e3941d0f82332c86c8bc685f343fca3e42d19de20f9c7d442ab9efa194c00692da8537189c5e083cf2036386c0a8801b004228f2142c47b1e5909fe0fe876084f7169c4e841898b26154c1b1853d1066011c1b190850e5a0d9c0c483ba817b02f4261426d900e2c9a12ac03d0dbd094e33c83570b0217a419d423382f61bd42f5861904fa146a113c01320d1088635a884e83db022492d8e6a8213042416841c7a3fe21c4a1d8d38838b22947ce41b1946e3b820d5d241149648320ccd4811f3d06460908346831f3e1c1508fd08287502425f82f90fd5042e0c58ee0801b17c4a4e85f1001a0246138810a801b003433d854904ee024419c81908123063c2da800d04ee10bc0488a27028605ec2b688e711823c8c417419188461d1a0c7c6750cf6181c17588c8828705ec33a800d0b0a15243a581428253031ca22400d801a1614094817b04d219d433d8091031e0ea41d1819105a20a14a95847104be00fc0ea9445230a143c21941918a921d2a0c7c585025219d40bd8549031e0dfc3a58284831f19ec2a4867504ae165c2c2818f025205ec3c8809107f60ea48c2803f04ce28346e0828508e2097c6dd832303720cea094c2570b2e19d433d817b0a92177c2ce825f1229003612b85970122152413481290d4e09b413e85d32246064409082670122239c1d4800c82530ea40cc825f0251066613385490cea095c2cb8585031e09a40488ecb0e960664132827d0c160cec3a8800d1b7211cc294419984ae165c2c282611a6d00360bd856d1e6e3e5c00681551019024604886cb0d8a1a340cc86fd210102460cc88d5012106660cc811911aa05ec33a83a91dea06c413681c527b647dc0e381ab04c9071e000858d038d06c62c680010362071e13b8001021506c60bd85850b1a19d41d4911b03320464000854904ce09f4306819d8dea235413b818f285106660bd9468831f18b413e82aa82f717c41d84163917e)) (q (ReplayFast.packedGroup 6 0xc9e00b89a6864b005c4d64323802e275a18fc01713d10c7600b84328637005c4f54319802e278a09fc653027d0c4e0aa8e7c800f003400340f9867e03e20ccd471001a066475641a5a5fa06944c1881715150c266c583eb1ff90bf6523949685f303d401c888f26050bce2d380ca85cf1c849c2912904d613c2171c71d084210a47b542c1885a2a62077c20f1a8e03ba13fc2ef05e62e5a13bc13b011a224a138cf1f243909be2fd85ff06e906260c4874c838f168c30e414587ea032a072c08907d2151407287ec811b051404681c3874a042a0a2c1c3040e04640a2957d04e610020a2c145038e0cb456341458386081c2188271028a20848ec852d08422c5a0a2c27100aa070c46a826f158e01fc0a2427184e2070c103811904de493c56342718386081c2188271027645645688d8908424f5a138c273158d071e0e182070232493a046c429011a070e2148421067209cc216843100c60ea41348f9704e209dc540878b04d6070c67689f3179a0daa0e1c1c32446071c4f8427784e20ea41348f97074a0e7c210833904e610b42188063216a09ac0ce88b31d9a0f449858b591b3e1ee2138c3a904d23e5c1d2842d0e4222f40858dcc84d309cc2f685f3047b293447391290b0d082610192472191071e46b8cca833b3e5c4c7941b047e1d6c522416d96e612645b8414584ba061a09cc9b7241e2702097c0a1247d04965cd91b3013a169489740c1a37e4322000c079040e03040b6821103a600041d189352252461c1f9854d11aa049444b85cd04ed049601e87ef2851030603c816d07461a2203cc03b00f20304184812f074604948de94d1023200f437d813783be50a2092c0c1025e000408c803d0a9a461c33e86fb08363784092863904c2181a097c0c1061201e401d83a3074a447c09791bd29a2284ca14412f818219f433b80530a9a0e9488f830900f2000435781252a7618e40ce8606824b23542e140c18182049401e86810df504961d28ef480f3095413c803b29f2000446a81452afa01e41d382d9061203ec6f28b75217214b4292832f23462fa40cf800309da483c4e59107276e42746214079aafa2f9201dc03b04aa0514092812f00760e8c18388d5026e03ec5f285310a4a259c9ef8078826f04dc092812f00760c1c109833100f104de092812f00760e8c1838309052e259c19d4125825e00ec12a8307040e0cbc0a28de48083483c1a78ac5174e27ec4e0403b874604bc46a803b01e2010439083f9074a04dc01e811902ce4bec2f78125215646f421684e30736108429180211b760f441734137825e00ec46a80f100820e8c09b83a50296197c48d81c71c7214fc104839b027108263638721060e09ac84841c791aa04bc01d80f100820c2416c84b7085a4ea209bc03b025e2354078804107f20e6c09b811926f104de01d83a3025e23540788041074a447c48d91bd026e14ec39083f9060e0c2416c84b70296197c21684eb040e3d349d481399c723e0c95f84ab225d04de01d83a3025e23540788041074a1c841fc830905b212dc0a5865f25f60e0c8de842d0736246c0098dbb09264ea2078c6770cfa15342a386072a9254ec1484041874604bc1838309237a03c41d291df073604bc1848307074646f407883f900760b6425b8001026e081c109843307fa04e40e3804104121c6c84893a904ae38e47288f830aa60e3c3f280830f2a39ac517420987f213aa0e3d4371b7504e60008a42826f04bc1848307074646f407881750272000432f839b07f204dc21983fd038e0b6422c41c79c7239447c192bf0a7e4db43f287db0f2a20fc9b184ab046e020caaa8a2e828b0e948ef4137825e0c241d191bd060e03c401d800104261c8c1d2911f23be3d3452140f187f20b6425b800111aa040c01e811902de05b40b392fb0bde049485586fb0736148429d8523004203c411e8137083e103c5468e1f09d21ac412b81450dae51dc74b8e6b0b2a41fc42285b107c63da20a2cb95028a2dac55c89b716e20ebc5b44145a7421f243ba87fb019605142cd88bf137d051656189a5022e2af209bc4330a6e354201dc3a327920fe42a6812f0bda1bd48c5803b20d2014c88f80150d9e30cc27584e9096a107c354412f87461a242a68380825b04ac096873a81f3060c0e840e1802e09da06fc0351a7d028e43f80ca81032934097401784e210bc0008431033e25c40d585bd01023f4c7918017010310c40cf89710b7a0204138842f000232945388cab03fe225405140178ada10c40cf89710b7a000413881ab0102005c06f91eb27421f243fd842308560eac06583850b4e47ec67c40bb8a5a157c9e0408181c22fe41348081002e1b3c05d887f07f6032a05dc08101c219dc175817b002e037c21880bb07550386138800101c2293419c8271085e00040a4882f01f2221425b813681f30004215877a81c30204000833904e210bc06f80e104d2003465d81210e36194c32888e70d463e5c79b8149105e03ac44291ab035239fa040c001010209c4526808105b21c6c07c86530d0d03e6000808104e2239a06ed1530d0d0206211842b04120374138800106720cc4160888504fe071c171871b028a2e843298f6b1b7e16740408b01284e128c00a801b1af21bd413880df174210c4070826901f20c9c2ac84ab18010b8e06e82c104e22ebc0a2427f84e2) (q (ReplayFast.packedGroup 6 0x18bc3168451035e11dc0cf809106722c242a5924907d6251a039c62f0c5a11440d7809104fa11dc0cf80d90b6a1be40ad83390c361ac419280030e2a07dc039905312861c0c1dc87c90f8214f405992e50ebe43a406b825907d62a12039c4bd098e471c8d991ef0f921f042b6853d0ff643a4039826f077648ac46d922884df0b648e387c50f5202cc97281a9055d07de316862f08ee067c00181af096e024413e80d908a20ce4358838f293e324c3a991b517360eb41c28473268d06be048862d0c5e09f423b819f01b211442da83390cbe1ac422d81af064a000c90785e30ea6237438a93a7123e469464991b5173614f490d859326c6211c2d841af88b60244316862f04fa11dc0cf80d908a206bc1c78c9303ea02cc0fb80d50ee61d5c0c181850fea31ac65191b509a640420fbc091035e0e3c4aa845a835f116c316862f08ee067c19c81f7238e1f243ba826f0502129c0d7915f019205fc8d0838085031b3ca7c426f88b618b43178477033e024413e91c70f921dd406c86f108a216d40ad861b04de434405080cb06623c546399181151509be8e387c121d2444410e8877016607dc3e487750c921fec3af87cb0e2e22b492490c9236a2e6c8d98595013a02641b2828914da18043228697050209bc302445b812218b43178477033e114419c83b915de2c242a5820120661c5c829924916321f243fd8427236a0f8c065415b8122300419c8ad703ee10ac362862d0c5e1c6c358845b184e11fc0cf901f2066471c06584b7097a1f243e087c7184a1fec87488590ac2057c0ad85b504fa306ca4187fd01b246d429e88db22211586328954508d511fe22d8c270122300419c8ad7203e10a4065445b86722b5c048842d128e10ac050841f0bfd0efea098a60812309cc048420594d20434574402788fe116c013920f096e081438c90530f921fec31683391442407c25e80cb15264e541d683bf07862a2c2c1922b01b1009e90784b70192116c102871920a61f243fd87c50f5e0ce48b285c5203e12f4065802718ee158462a40278c5a009c9ca45c595d22b8c2b0c2db2841009e1d6871b01924594316862f077e0f0c2358583004e128c0af80d90ac21714915877d033e0eec6278b8900c6480a207c1b907f50aee03f82ba83af075c207412f83ea04ba04ac59d01290bf617e89408253174c09440db8126036a025c1d50095082e122820a841f184c107428984360a22004c64700111a1607989e08547186c34240e78546039a34ec16f17e11a664c194168c3b14c430e4611a5be3a6a2efc1190bbd16b650982d909b20464a8c84b7107204ec03d8acb065e10a4001876d2066178a25fc3a9097d16363bf86111b8512fe08c8acb039f01ec1038119060e163403c86af039e0ea441c8a130ece12fc2d6461982322b2a267c0d923f6324a249c5f3099d121608c817888cb1214acd43258926272c1928618829b11940a642cb84be0b2a0c7c18f1f2d072e89d911b03951a365838f3e846b08d40704681923a535a33dc1c9254519d67d582a51e7118263408119011a05e227dc609253d11ce32894cb08e60774a6884b309f5196619a8ab28c771824355829082cb2e5482987c90f8e1d7c3fd885917120ec49078613259646d4a2c802d1732022c25d860302c903065ca80c107e62b1455e8ab912b2470a060c63b16f20d1c5c680c1238d18ee31d83e516d62dcc05a84c9116918ee8e391f90f922e2c6a18366853b0a7479b43b5868602cc1da452584be0382192c2010649021e9e98086834b0694292419d91aa215a00bc0170339056e46a815a8083005c0204139802e04e2078c8d501e1043e00b810e84db2354136463791aa32ca02bc01700ad08ce00b823284a7235412941f3802e07ca318c8d50edd000e00b80028a37005c28d4217802e085a174c01705d1053600b814c8c4b235462d458391aa160a207c017081d166600b859883c323540f0461d91aa222a028c01700a1186600b88228c23005c9eb404d91aa0132307c8d510c1182e00b880c83c7005c0f14263802e098a2ffc0171cc1061e46a81868bf7005c6b045eb91aa29722f4c0171add0fde00b83f6868b005c1a2402791aa009a2f1c0170e01177e46a88b88b97235498e45c391aa2cba2d9c01712e916b646a8a728b3723545f44597802e27922c7c017139d162600b89c28b03005ca2f4559802e33aa2a5c017275d152646a8a0a8a8f005ca574541802e280229dc017142914d646a91728a5f005c9284529802e3be2292c0172649147e46a92308a0f235498244f1802e44f215cc8d50571135e46a8a2a89a3005c4c744cb91aa1a9a261c8d51c5512fe00b8d90896b235468744a7802e30c2251c8d51189126646a88ca8927005c80e419b91aa066a0c6c8d50319123e46a87a288e7235434e446b91aa1e5a232c017132d116600b942488a323542e54445802e4ef221dc017133910ce00b88a68863005c44f442f802e226a215c0171399108e00b89b8880b005c4d943f3802e26921f2c017136d0f7e00b89d887bb005c4da429191aa0a421edc01713750f2600b89dc8777005c4fa43b9802e26a21d8c01713790ebe00b8a08874f005c4e943a1802e281a1c7c01713bd0e0600b89da86f7005c8284377802e27fa1b7c01713cd0dae00b89ec86cf005c4e04355802e26521a3c017138d) (ReplayFast.packedGroup 6 0x14bc05088d08047005402c4021802e09cc2f984931b7e025431384a5004500762eb85910a564d348ec8a16802f17c400a8017011a10b424282691f2e0234a3892531d19005e00a801704d608dc13b842d003a0b9c482401d802a17b4135823704ee17cc19c8273003a293200bc017002a023413590f4803b08dc2c3859f1e4a39c41e84017802a0eb42168487011a08941738ef704e609ac19c86191536293400b8081047e2914268941b22ea2a3a00ac26b04760674729813b002a43bc08c820702a2024c22c82bb093100561ab823b033a394c09d804b05b200741e694b7079e1754882852b0a46005401080930ed207a467181f1042604040e084b709ce1b3c6bf8331058617c407784ab21ce2eac2c78c1302c6065a077c0ef1709070672982d9092617c4161832903822e140e7820f1a8e3f2a0e0d4770dae51f41f580ca82030674729801d296e1974249401d86ae08ec0ce81c1066210b4350871d1ca6012c16c85ed092617c42b5865d0cb604040e98a6302e2007488b81d7169211846d341d78956076a00ec71d22a6008c23a9093003a370a0e7c613170904060ce8e5303821a84249865d06ae0cc438e85ed0ad617c411d842d0276012c2c681cf215a12dc5e0826d02a20f2c0eb8100839f445c926821483830d5c0ce8e530676387435682c3092506761ab823b060e07040e7819d067638749bc8b74833b073c1ab81c104a608ec183804b0662009c35094d110b612dc01d8bc10936153c312896707960a5c228810185b204047fa93a9033a12aa0e7c3570382094c11d83070e420f34a5b83cf0baa44146df852b0a4614c400d80931c4635943288ce30676166c01d9092838308ec0e7833921de01ec08c8207038200ec313931b23461384103811902361c84238868303c2193c1e582bb212511c633b849284770d5c18a830b0e42194c2ce83d1125a08ea171cb6f173e4804309915684770d5c18a87210616194c2ce83d1004236fc02585ed0b0e3dac85d86e50c4e4d4419d404b84e609ac81a83d9009608dc15f8e1d047614ac2ce84f708e21c8419d83150372119a11dc26b206a08dc15f8e1d07b209cc2e383d1002a006c049823b030e0b8c19d423b84d60f4400d823b0a4247540258237057e18741ec85c720f61c847b586390e42130a11bc2391f8a08da258c3e5110a0d9a23fc0b101ad11de6a4909888e747e457f426f84de39f222dced912da3d521f0c4b70612362c1f08ffe81cf06a435a80e6835f009c0d7445183ae031220ec325090a165a200cf8f074a3a6a1dfc3e329550ede0d4803326190e0634a8758851739ac3c987d702610a1e87f84eb26ad03b6076867285030cac4cc40438086011482140fd81963e84140828b050e0fac1f18fbd07c6461c20893272316148407e834187363eb207ec47b07c600b40a580fd266e3f0a07ec38508f605bc7e18f69001e11c47dc80fd01890a1e2089327231614841a08fd9042610b403c803d02de01ec3318b97050e51da1a0d1871fb90a2e1458ef085af198c91d880b09150a2e7d09327073611ec20891871dca3bcc00782898bde3ba2140c41102de3a0c8c382811d223a3c1cd83a31d0a3b1c00785ef1d110a060b782811d550a1e23886fa850305bc137c3e31d4109b659085372a3605420c0c0270d1104b676580e0811f16f4059834304064e2c3408923274a1194412883100ca01ac874911110ee1654044812d011e0604476412d883a0edc117812d0f0d06060598180840b01140e2418183060604300413382661cc20e2c595011200b403a87310e8241fc419828b115d06bea68848f2425057e470839f1289056e26380a10cf63ca20a4c0b50cc9037605a937280e7009c38d8903019500e6013871b01b9009e36786c50e3601cc04885870802024436280730e360ce40d7862f02be19443278d650b0e056c316861b1f2e05240e28103226642ac01c80271946310c45b833118d5009e31786c500e6359438d815f0c9e0ce4048815b0b0e19440d78f97029207143169133215600e40138f98807312c413680392235009e19c815b0d8a1c6c0398d6502be19440d78f97127209bc21480030662009a0e2c3390122056c362871b00e6161c6b2815f0ca206bc0648f9702920714a5d820484df342c68484bd162908163278f9502f23e5c7bf913b1eb615dc0fbc39f1f21071619c809102b61b1438d80730b0e35940af8651035e3e5c0a485150c5a18bc2b084b1019611d44d04149824220bc0a491ab1e6e411408683bf0f8a2a443d79421066208120d7c0910d8a01cc38d815f0ca235942c3815b067206bc36794f90a1e03247e481d3084e53e409080cb134241a423a841f038a005401183cf061106be362871b00e6057c3288d650b0e024419c838f15de310c65081f5068204d40d794f91e2a134c0658ca3030a107c2168c93033e02d42dd93ec835f239c41740738c5a18bc23b819f012207dc1c78451192609f4039833915de06bc25b826f0eae1fd48da83ad099e0e14362842708e6032c9ca84c1194509be048838f025e251a0fbc091067206bc25b807329f20fdc317862d08a21c6c064827d08ee067c06c86f902b61c5c82987c121d207dc1dc83bb0876384c112850f03a607548d082d707020a1c1d341f780e618bc3168477033e09f406c80b303ee1d8c4a341f780e6))))) (q (q (q (ReplayFast.packedGroup 6 0x15b42c584b5027240cc54193a716d61b742de8b330b9a0cc41d683c702da2d72160c6090396416c0048b790c12072c9078124839700243048427083e072c1a38b8d170e02d4564828916f21c5c1a380a123e1072e29994f90e46084c01386c7030238fc32a83a903963bd415dc26501450496144832506ce2dcc5628ba7004e06bc36681810d0e12dc2b6858b08d6471438191b30f922ce42dd88bf0b9a2e2c1e08b828013182400482890e121ac40928ab905760b041fe8ab9158a0c940b280c0824b182400483250512197c0a5812523f20f941618b6b083617f406542c3a53a20ac42c875d09921c242dd80b5254e2a0c6fe90c9258202745f941258c12002419286b10cbe0a240a5836716e60aec8e382c10f920ff42dd9249115a1fec09280c08583422c8fc841b17150aee0048609057611cc5c142bb8c12002419281358512184c13d40098c120a24213841f00122dec55e83db240e2daa004c2bb0d62109ca7c860909d2123429982890e1216ec161833d0582169c2d285a3047e2bfc47488eb16862d4c5bf80b5298247c48d982db026a1f2404c80090ff61cf2161c2890b761c241f28ab9019602d40fa80a126950b0614494c323da0fca15dc2130ca21d3a096cb4123f22aca007c00f02590a5e00785248183003c0604235801e08d20b2c00f02c9069600781a48003003c0004079801e01e2148c00f18c1043e007810e83e7003c0f9419f801e067a001c00f00050a260078b94850b003c2cc4277801e1cfa139c00f1c0d09be007860a84db003c3574263801e098a135c00f0cfd09a600785fa84ab003c2f44253801e30da029c00f00a5007e007801e849b003ca4c423f801e162211dc00f0ab108de0078546842b003c2a0420f801e09320f8c00f0ab907be007895883d3003c9bf41e1801e329a0edc00f0e55075e0078adc839f003c60f41c3801e326a0e0c00f06dd068e0078af6833b003c52b4197801e32d20b5c00f1875054e0078c648203003c49d40e1801e24fa06dc00f14f1033e0078c16816f003c66040a3801e038204ac00f07ea103480d84d30639023600780cb033e33e433f8983075d020643e87d310921f643aa87cf20fe0fa42a18daf01be4d9c9869527019e173a038c00f0a350166007831c809702cc0578e66808328ec007c429001d008e9c69087227d00865628885157100763fc8fdc802b468ca024013804e068a007c05906ae0164007830b062a1c842f88f4b004e040400985c910f1004e02c800f06160c543298721003a10b42f685c1002a028c02c800f06160c543298721003a07bc04a85f11e96009c012801518661e84216802709c230cc84c80eb2a760bf436c8012803b016400783150e4202542f8830b1e96009c19d81a122e2186c329802505b200542eb842d003a51bc0188d9709261a3c1718fa1095d007602c800f062a1c842f8830b1e96009c21680150a9a30cc00e84fb26dd007602c800f062a1c842f8830b1e96009c19d801d230e37dcaa480138a9a0a4430683830026187200ec059001e0c5439085f106163d2c013852d2aa1003e02c800f0202153400a801d004e1b1472984d70925007602c800f0202020408a842d06ae005419d85e709da00741d283250be2016416c947d019604e4020808d16e5007602c8357001e04048c3854d04d6020408a833b003a0c1c39084fb212100769858f630c66287c2a48e2f23b2447a007c01501963e8401080cb002a008c1cd80cb0be2005406d804b00b20d5c0108095003a1864729842d0196005429f82451ec20b1c15f84930d1e003c05b80710cc63f0c1f18fdc80e301641ab814b012a175c29d826b00e102de1a083e31f6901c601680470aa615ec41f88430fb61d249b5930700e2118c0508af9159a1c6405b400f812a17c477886b71de63b94615800f0512020a025c05906ae008400e8619085a032c2f882d9172e012c35b401d8042032c216801d0076284c02c835705b2054c309804b1dd9054e39085f10d060164768826b07b1040600a80ef9f42032a04ac0cb002a1042049c1831c8d020601d911680b3032c216801500b2020404a84eb012a008400a80591d9a02041d18181012605e488d85ef1aa1025600a805901023b34010848501de024e13580591f2e005476683a300423a3425482c081030f84184900880b3008402c80950ada005404087210d1655a434491290c9e181c2a68be28103020404a82470c2615b42168021002a2e5c335866d0126461c0bc845b02a628e41aa850110621f2c13994c1146103be1d1842d002a0e1c3448181225211d49b74095802a02541d180db88f63f6204ac5f10509024e5f586890921020600a8021004709bc755402181960e9400ecfa1002b108400a401780fe01f428380db19c500560658023002a070c01183a500c610b42f88017002a09ac13980210be617b406d823d0de601fc03e8507087205ac48b808129ba19340c0833b2852388c85c83d1121e12dc0498e0f0dde0072049cb4d02724984065808da41e2ae42fe8b78810345e43778b970c262e9409c920f0e22034455c40238be2005c00a8081004609ac13980210be617b411e8179230e1a24563808d04aa4562046c6f3215610e2040c5f100421bcc3758015085a005c13582730046121c1cd8ee1009651c421c801300362a32025c6130962) (ReplayFast.packedGroup 6 0x30ac0cf8c01034a309c101871515a604b42bc90f71f1619bc42f86b5029904b6613812d169d069661382670349069e894800d2b5504162d385a30b4a4624413886721c6209440987f5144628943498497239a00cc0828099224e18a42fb8863210a1ffc419872d26d2110c1c48b9a834b40cc600419580ce11fa0c3c0a10e15053620d8c208287106ca3d412b81fa0ef48428da881fb10f46d440c9804e240a02ec69503060cfc02e82b7056a07443dd405d8d2a0cfc1c6805d0f7a0acc96a409591621f243fd91b50b2600b49d589010aa6011c29e80b50f821ed40f68a6520e607140958f130d3101de01b8e9a80bb07d422040399d9601c200bc039002e461401c84dd00ba005c269841f01fa386c5e080c480bb00e400b84dd09a601741d4818105f20e9420f83391aae0f3c7d0833722f1017601c801709ba017420f84d30a1a0ce477a8d571bd60f3c077405d89be005e06483570192017400b803909ba01dc0658315074619e46bf80951aed032603b80171e6e0cdc52688e7004e111a03bc0170192050c19b841f0672129c01c825f1aa6053403b909525b505362538d53149a01da0a1c00d00b9032620f8339002e01742b682d90286129c139826f012206540648d3b09e903260648c1a82870b6420f8339002e129c139803904be354c4c18c1b151603260868b0880ef09cc01b8f971d36260c0aa8a8a80bb00e402e8181083e005c25b83390d9e002c0648337029a0cc403b8c2b18020a74389827329821f2445f814313062b5203bc6cf030212dc3dc90b70aae3e5c79b807709ea356ca3840c984be00e202ec05d002e41ea02ec0272392194c8b3801780721374269805d083e0ea4367800b0a1a046c0648d7f1ab2005c1d280ee802f386c1e69407002d017601c805d007605e41ab897880bb00e42868175019235fc20f805d027605e41d586791ca503260648039012a137407740c980720e9401d8179066e25e201cc0390e3e450c46180c882c707dc36840c9835e2c8c19c80390e3e450c09089788073452401c80c9012206aa064c1630073109c01c83390ef6048479b803713420e8ca3884f4807300e438f9143084e032419c81a50d8a0b846da8227030d069638f91430672048401c841f084e03248a9885b1b7e0b8401b877b1e6e268427a819507463e7c1518ef6832b4ed461540c9819204ec0a38039034a1c7c06481d5059a0774362819505d503260d382d30192216ca21914925b642640d2c41f084e2c0438f86d1034a07de49e80ca834b0e8c19b823d019606947cb41a78e3e454c32b8653246e450c19c842702c6061e4d0877a82c70cdc526415780320fac97c4077949a0fdc03b92fd02c6292203bc42b07420ee41c7843b12920dda025c5bb016a4654325817f071612cc3fd91f4809316f48f1400b874a1474956803700923f347d38f411fb6012c49986ff28c6055ca39839f0f9e002c07185190bea3f1c7d987db266101261d2851d255a1a2401b80490cea007403b812787d21b9a03bc037073e1ee400e867500c6049c3e48187034e01dc0fc882b0eba0e8406590c92519061e1cf88b300c6067c2ed83a101962c74a608309084e32a454c8359065a01fc03e8d7d030e3792093c0630ebe0e84065841b19ee109c86482031a3901de33a83730fa621243dc81a7253a01dc19985a880ef13fc0d088b30bb6247c9f084b700ee24a454c84370a2a049a0d3c3730fa21ccc3ea880f034e3cfc79d848b12964d8a0d3c11126722c1a024c51d0091012e7a082a51fb501263448c2a806f0be479b8063080200dc7ce854506f21f643aa837102163b841d48f9b0092186c3e7907f00961f4a024c3a905f23cdc03184010092052c01b8f9d0a8a0de43ea880f1f2e2ec424482f91e6e018c200804902963e7c22f8f7f1f2e0e7c7c8845d00ee3e52024cee100c6100417c8f37006e3e742a283790fb21d543e7907f0fa60dc47cb818b009207dc30d800d1f36012e7b888490a8a00dc2ca872f214a0edc72b8c3d0b62176c0d3804b070107de1b8818b1e6e00dc7ce854506f21f544078f9f1ee21cbc72b8c390ee20434311848a8093018c200837103160be479b80371f3a15141bc87d90eaa07dc1a98063080213c47cb8f370a8a00dc1bc87cf0ffe1f544288f9f062e3e5484287d906820124aa6832908ad01267ca8f9f1b7a3cdc2fa86170892518c39c8f7f184a01249f5434186823e5218bd4730c52120448941f780c6100427882f91e6e00dc7ce854506f21f3c3ff90851f2e0d541af8f95062e3dfc33481f6862f4f6418b872f1ee10d7eaa783292ad90d561b8818b1e6e00dc7ce854506f21f643aa83539f320edc7b8434188a63014194c48d077e3e4a17cc7ad1f3a04647cb80630802151419483730f9e1ffc1cf8f911a9a3dfc33482f91f290ca660a8400863b0f0c1e3805886130e840cf84270836347467b87150af90a7679b8f45053a199c7a942e78742081465442e38742235c67b42db9eae3de47b842c3823235d2073c54301cd0b0625f848484bf13740654205840247041a741cb84be097489d864f17b9010e021847e82db095c05140f98eea060c1af80f882c30814604413983fa0d4c3e2876b02c24b5a092d34d0b5e145c3118dd280130a24304800903960c9409287150582009c0d786c70d9a060471f84b70caa)) (q (ReplayFast.packedGroup 6 0x452a0d6c13d099203b40318b6d0ada091c7cb8307035a415499541ad83ae3f2a089c0a701622db4089841b019604bc0d68326825f01bc27e41138052029c19282570162123409e81ef16da142441287f5071e01bc0668a1d14fa036c5378187239e1324ac88b9b075a41cc1df8a83217a1fa453387dd1c3a1e8478d9308814f02c4031848d027a07bc0148b6d0342064c06881130b2e10c421781c106360cbc1ef833f0d2a04bc1eb841b014e0f243a685090b7656443ed9085104a51841ba85a50b460efc3fa85711066258c201412f8d2a07044bf80ca822701bc53840d3840616ec94b959114be180c1df40d181da00a4304805302320b0c01d82c1060e16b49e491df04ca016465793c68163067c5b68029027a03441c780a3022607bc2be94d70d0220a40e6876b0162032c26c841b08ce08d453740b1827a0e3ca6b882b0eba034c42c8681016202b45b68029014607bc2be820307ae027c1188059025e0eb489583ed0b4e32aa11ac745003d08c61eb83e90bc201642ba812f081608c2089c1ef0afa080c0d18aed15f6535c340841b018e20ac05880cb22fa216408985a71c6a15d404f812f075a102c1f68231a05a07fead7884083ef0bd400f41ad86360704862813c81a303441c741498836327a068c13d03de0344065857d03b904f60768029000503b60148ca5033e00a45b68715027a052c0ff941b271620a4415886f10b232a42bc830101d904f6654838f033e2db42bc8a710292032c0d68aef027a32ac26481f6827b080c0cf8b6d0af21c54014823108fa328409e841b1926467405a8a830156018c86f84b7293e0eb41c2937d0892112c1fd91ad08f20dfc1be911f1b9e454a118c20312ba07720fdc41b125d06b60658579067232ac0d681f79506077620d8c92835b12dc25d84671945052601483d70292256c26385dc82930f5c101819f16da15e48839457104e438c0a480a10bba09aa0a4c19f14e21c549518e350392018c30c89d515dd04be2e983d7211a08ec1cf8e82800f001c4c241138bc2169c18d942d15f503760518297046a36cc31d8874808316ec8354029928e107c014807b01ba2db408981c101b60104037831500ed044e014807b01ba077400b8b6d022604bc0fd8a7c825f005c0ee80dd02262db42d38c9910ba04bc1e488a1063104be00b81dd01ba044c014807b16da04bc5a28a74825f005c0ee80dd02262db47088c9282270f5c6618113196e32743848230805303740ee83d7002e2db420b841f025e08dc0148cc3196e0c7c0a48c9c805315e40fb85a71932217442a87750ebe1efc3f98867093e08f4050802903ea20ec06a83f1192e01bc0e48693092e06b43109472847b0f246db8318825f07040d180b70386065c6db88190eba04ba11bc1a315f62bb444c8af281bb005c0ee83d7046e13a4a7c841f071e2bbc05080dc846f005c0ee841f046e186c0cf8cab19260a34651423780f6101c8f440dd833e0e3c6558c9301ba29c2113c58b094609f42d041fb816e0c6c69d8c9e83bb0e3c1eb801704d6077477880a115dd07de18d8029193d077626a807b16da4b643158ca90e0a1ba420f91d1075a077421d80db14de15e405541dd833e0e3c69d8c9282931a4c0a441d787f20eaa017c02f073107567c08f8e83a3067c65483a1120233da00ec01d1f39073e290852b0abe158c2b386310ce106963dc801e8323007c4a58a2c81bb07ec06e416b9562005c554414d912a1b744bf412d8ee2007a067c1f3002e18d40c840a985120c0c00f80cf16a61e9c133832b0151033e45f85a71102127a054c289166248945af4029825e44248c6401f833e04b420f8427005230040f98c2b029a1c1c21580170196007c60d80b50b7609a48a08ad700f62942014c12d0152109c01440a9819e1c5c0b540298f921d7c2158029025a005c0548adf183204bc20f8c20815304b43e38859019e00a40d28aff14be02a20d2c0cf0856067690380ca82d7530421540cf825a00a4215801702d6075c20f8e75039e1f243af812f019d02a620f8ad4805304b420f812d00f6005c0148a5b03aa3082014cc1b033a30ac38681a10856080419e80b5034a16ec45692492982228c2d387c90f821f1c3af87fb10b243248e78b9b005200b402380a9263e154c3a687db072219042268a9e819f109c067419d8e1a04b403d842b084e4b6425b81dd016a067432f842b04020d344e881d10b4e238a0eec42b0402073c13d8c0e83ab07542138c1883ab04b400b816b085628cc4c18c2b05b20b941558bec83a310ac38688b113064eac46b890b121a2a040378064834b1c3421580b5025a01ec0cec19d298a0a22032c0b50b761c5c100833d0f921f043e3875f0ff621648648409258201942a985a50b46499c2bf8691107e0dd43ed8645072105360968017185904b6215812d01460da409680d9066a0694059819f0b7a309c38a8ab3029a1e7442e88771e2223d42f2824504862b3c615830500ed06966138203033e1c5417d929c829b309c416929d15ad050e1a194d7274a20a4412844d10de419a096c267180204b40d284b7184e2d1c0a68ad70672261c2338ff314a201bc10481431835053661391f9098e12f46168073184904b60cf8c01034a309c615812d06722d1c56b857921ee131c1e28236825b30ac0d284b7025a261c23393b2825b) (ReplayFast.packedGroup 6 0x46d45c5409b862a04fc1854093811229943f685951f5101b60cf8cab075e33e438b80aa80cf099c59d4057862a29344d040339d9612b2014c289002247fc2948b9b171500465b6813d00660e3c1018029033e019c65584bb259e209441587f50eba00440658aef0406106c64980b517362a0c8649245070a15b40318a7103ae0452008c13d071e03b40198029033e080c65592cf104a204c3fa8497086a0044650951f070a0e4c5cd8c92802304f41c78011006600a40cf820319564b3c4128813092e1fd403380cb08ba2e6c0ee4029833e0e3c00880ed0052019c06580931946015c73b8da300da106c6fa87571926128c3fa91b517360eb41c293a31c0a0c2c8944093806632ac033813d071e00cc0f78b6d012620ac3ae88250fea080c90d8aef0992328c06582030836324c86491b517362a0c03183ad20e60e142b690bd03ae179c6354093a53a2bba036c06701960e3c5b6841b192602d49228a7080cf00cc655813d071e080c0a64033871e03b419c813d0066067c577871500ce056c0654067804e1c6c4818ca2806703b419c813d0052007c198848d293e2bbc635819f030a1c548c48951104a354c3da8c892522310a008c38f005200440768339064a04f40198b6d00da024c57784bd0a06209c871801f0c920cc4415875d104a204c3fa81850196106c4988c6b033e324c19f869b25564ffc38a8b9b08d2019a049c6b10972140c412882b0f6a1d7406b80d5014204bc24e833119122b9c9488ae080db00cc24680ed002200a419c83250d6204f45b681c9039a01b406586b30a0620a441288270ed61ed487192e3093a0cc416f8ae7143a4a446448ae080db106c05a8c92806700440768339004e1c6c09e803300da072405a81c3192e2bb438a890301c101b601980ed002200a419c8325004e1c6c09e8b6d013601b4481805880db065c5798c970e2a535c90d8331191221940c38825003e31b40498c4520e61ed4a0c4033805200440768339064a04f45b6803300da026e04d819714ea01bc340409b804e1c6c48186a10196534425b850310561d7406b812f01a901b6013871b0d62026c48186a10196534425b8503105220ac3d7875d01aa0284036409b832e535c1988275191220a400f8c6d195a4054622403381da00440148339064a04f45b681c9016600cc04d819715e62eec38a8c891d963ca40d78145278d026e013871b0d62240c35080cb29a212dc2818829104e1ebc87192e300db1274198827519122b9c5788ae105ba5082019c1cd0392009c38d86b10066240c35080cb29a212dc2818829104e1dac87192e3143a0b7c24e4033832e29d438a806f03ee482a008ccab0022328c0198aef005200cc192813d03de00447148505071e01b40f084e510561d7404d903b04d6101c0d6903881374324a1683c5192501b609e81ef005200cc19280111c5214144128813239a0d941c7882721c603b432f819f14e224c442681051029019e965857d15062e6c1d9809d14d900ce1c7819f002204f45b694d7104a1fd44098033014e32e403380cb089e045c64f806d075a02ba036d2ab065e31ba033c033033e04f40768b6d0292535c415875d03de02d42be924500c602c453e4033802204f46c98b6d01da067c09e80110066019c03680b50836325a036d4d710561d74340924500c602c453a40678406032c44a85a70dba3b22019cb6d033e04f4a6b882b10b2019c101875d032a07bc0148033019622542db85b90146016406585a729ae2094409806d0136027c05783ad092a521449880fc815f42341cd95a680db169c7934033827a2db407683d70406535c415875d032a209440981a1083601b405681c9039a02bc05a919903f624ac0198a6f0c121a740584033a9ae20a43b5820300de057471a803301d221ca036c3d729ae20ac3ae882510261fd410181a10d024a8c922806300da02c445d8a6f10ca56445418b9b0766062498f40b18b5a1822033c5750b4a178202bc4d908cd00461c780a301622db4037813d01a600440f7802900ce015c06d8a6f29ae106c41380cb0fe213142d383ef2b4a0fc2033c0b116da019c036813d0406034c05b801100c603b406881a311a6535c2328829104e073405780b5100a1fc4576841b04ea032c8be8af10b4e22549c383ef07e21b842db85b90aea07fc095846c81a3064c06840d3816e02c4031813d16da0c6c57d80a700de064c0688a7c816f004409e81ef01a602dc18d8465039202d464f841b01c33ca406540d3827a00441c784c903de4a8c0e491ba8023004405140a783de02dc18d8bbf2712535a008c0b1005a018c246813d03de03b401480a7064a044c1c785091056216400891370142068c57d80d30b4e2bb49c3903b0ada00ec65795a6802304f40f78029014e0c94058838f0a1220ac42c802d091a032c20d801103462bb40698afa8023032c09e81ef0052029c19280b102260e3c284882721c62db403380ed04ae00b404c81c10202038405b85bf0992007c32480110e761f643c982511fda3fac43e83f5007613ba0e0c0a702260e3c04c80cb083602c40148325005a123409e81ef16da070464f85bb252e56449a18593077e15d483741c1883604f40f78029064a14244158859104e219c87180b116da0e3c03384c9035a4d0c4418a830b7224ac49792850b6e428c00f86490c3e))) (q (q (ReplayFast.packedGroup 6 0x1a7c14440658c2622fa020c3b1051200a451a8011172e01942138021083e028c12b832f00822e1c5198b8c80830044144942f0f8e21643e188670f921fec3af87c105fe07f402086131466169c35e8b6080831ed414480110e2e23ac4748b7b16be02d42dd91b52192010496092490832022c2c98573012a18fc8f2873c80cb28d4010801100522e5c02a828900ca2e1c519841f1719019651a801100522e5c02a8065033a0a22032c28915fe28cc20f8abc80ab109c014c021279628d40d0805507ae008403980751ebe106c294828900221c5c09c806b283a23bc47981fd238a1f1c42c87c90ff60cf40148b8b00f222b492480410b764c7c2d280650aa6024a03ac073034201d203cc289013e0d9a03ac055004228d4746865f051200440fe91c50f8e216420d8075174e0d9c47988ef00ae2e2a03ac28903fa1c5c0b283b104122e22039ca35002201b6178801e80ab004401080550dc6483a02aca35002207f40108289049a2e0c02a8ba6804328d400b806d003e0cdc008833905e2008479080731575008600882f105121c5c309802103660504050836680db0cdc19c8a35003e00441788289002e1114a1d87c90eea01b418a8075157e1c6c0648953172101d600b800280db0cdc1988a35003e00441788017088a0a24a1d87c9067201dc0368367158a2d9408680f9029e3e5a036ca35003e0cdc00882f100ee0ce4144806d02aa04344c883f280db0cdc19c8a35003e0044178881e80bb0a241f988cf119a023a02ac61313a100d603683370e4a1a24ab486072aa21c94345863d04ce015402e82db0112285c2ca80d900c651bc3778e0f006a1fb406f887d154652340fa80b301ae1f3c2de87090eae41fc16a40558e4a01546f7406d8e4a099ca3884f32a6e073c11c405d86ae337202dc1d700b1012e1d581d70475010e054833500b60364144833700ba034c02183f31592233c4668ab500962e5c036832b156d01b632182030b7a02cc38a83430d2a10642378425087e0e343ab879b0ae615bc3de959d018e035a025c04301520cd4144805b066e01741f9820301b216f4564889515fe034c55a871504220d0c392832b0a4e09b403c801d08361a2c55b8659034e2b0455e863d0d2a20f4a37806d158612dc025404380b602a419b80d300ba036404881f905121c542de8335172e034419a8043051216f4059809909924a74096959719b21e7c41285a3013a011403a90e90e82412c12c4099851202cc10d81f90e2a16f41a188f916b6190c11582290132209441590e90f6a0dd43ae885904b2220cace80d725d615cc0e240998512416c8c4404383f20a242de80db016621dc3cc879d21d21ebc416875f10a6535c94e959d01ae1ff4336866111f223dc5ad8099013a0af4021813281b70a2438a85bd01a30d1c17484050c860344412841901ab0cac1ee405d81b20174069c30300a101761b38289066a2b1405985bd0656007c5ab8289174e1c241b381f516ca3a2c8b4805d2502149c5ce40d1a20e0a22063c161222102a619b805b06561fda049c1c70e9901b62de80b319b24e9c3cf944104e236b202dc05b00da10ec00b80d9051228fc9128335143101b639481f3002e036403d9143083e12dc1448b97166a007c0368ac911e2169c3118aac80db0a240f98b970e1e007c1eb801700da0d1c11f86230d7d01b61448017244a2e6202dc729084e2a048a184b700f62bfc0f98017172e2e1c21180a900a20a0202bc0650081014609d821102ee430c16783351a99013600e81f107461b6c08c817d003e06840df8335065e015c52693e90eca07543f680891ee10076006801d009a098c0dd81bf11f60cd4008801f1c7e014402d8ecb00b1016e0da81bb04c60464006825d1a6a1ecc0a3805a80a30e8c00e804d037e0e7419a8011037623ec08c800d04c606d471f801f075200c40d0817d0b0a36e4028825d1e0253a43d9805b89f2016c0c782ef01d501461eb825704ca079429c8ee101263dc2026c00d0b0a38fc1ce809101460134a658f01257901361d1858b001a0ea40d380c70122028c20e80111c7e16142b6805108360344251804d096a1c1482987c50f8e1ebc42c806d07f612dc90786c1002209e400f833b05261594148935919fa49f4628406d801a38fc25a80110ada0eb4001806d033e47e483585bb161103462d0831d07ea166c00184ed241d031e0f980a3084e014606883a30752099c008801d020600342c5856d0062031c02c8051002e0aac0268591003e1d940ea80d311ce3e741f48a81269a07f49ac8b7b14360daa069c1a70c12446ca1440c781a2099c0638ecb083e0e8c1d4801d006200440068e3f034e16142c5801f0eca075406994e9266a1ecc266911b001250a417786b1096a1644a468f9c81a7004432991f70212238c52a83e7241d03461338011001a38fc0d3801d01e6034406980c71d96107c165871b01aa0b243d9833b0526128c1e382fd241e000a06ac01d01e60a54a74832f2155034e02c805105561a12068c129044e01442a8401d803e0ea40bc80d3001a0e8c2ec801d01a2056454080d51dc20fa47c740d5824e19d2069c3a902f215b420d8427012206ac7cb8e9b02b2094a068c68d1f2d02ee2ad84a1017502de1338d82816300640ab82d0815f3dcc7d28fa904423b8a055c06f03c5029e9fc87b2813f) (ReplayFast.packedGroup 6 0x294a8f94cb00d607946fb93c90692012a053c0a3068a0aea052c2d90006029425b88850021029600180cb002602947e791ff04d502966d1891921e10276000803b062a4b6420f918505b2005c10692d909aa1c8c14d80798196104c03c8eab1f9e3f0410a8155279900ee0008a1300761862049c001003e028c18a830b04ae097432982bf058a029c0dc80a10cfa024a047c207023205d409d811b1e560c3401d8a12811b51bc8238e931e623d0c7a08ecf1e72082c43e405b810653cc7288a2f00b621f435887cf067641fc9c0405b80b6020a03ece9d1f463e9c7ae8d45069501d67e78fcb1e7e3bac7d192751eed016ea798e51145e0fa4a1e40199532369a000c3570032000400f82d900ea040c03e80a300223b2c02087c50f520a9c15782790c364f248de826503be50a400b871b014a363c02d407d80ea040c05180110032000400f82d9062a0c340b38ecb00821f143d482a704f20254046801700b501d603a80a304ae0064000801f05b201f4010916728ee1b5c74b8e6b0f261f5c43e946b011e1b3c078933d2aa1023e01094770dae028c12b8e971cd61e4c3eb887d28d63b2c7b7839b00b501f600880410f8a1ea40518ecb23be00ec13285d12792517430d86cf04260aa413c86c080eb25e416c8011064a083c3e38859062a477c0518019096e0004765826500b616d41c281d1033e221447a8b9280330d5c05180110002007c16c80410f8a1ea400c8103055e0a9c30d827900ea0c540b3802a80eb06bc9e491bd026e0992015c0a3061a241c8a980948033028c12b8001208e0064010947728fa1b5c74b83eb0b2a39ac532878d11b206a43c28e93045a3cc200cc2d9002201043e287a90146000400f91df223e099437c86ed0dea450c00c861b055209e448381af2851006637c93c916020c34483833b052609f42a7837d01724f2a000c357003200ac03a8001024101d6051825d052e0c541868a6302ce0b1c6bf8bdd0a16076a015c3570146097414b8019005601f403a8677004e3594078887511560eac35686ab20aa15a4162851f0a1a054203ed0f3057e0eac01d830a80eb411c0518257003e394471c92bf145e020c73587930fae21f4a79803b0152459a015c2970032390c1868979058e35fc3604019844a007c16c8357002201043e287890f5202740d7833b0032040c15382af043e09e430d85f91c3a46f4a1481d311f60004010811d0492092c015803d01823f5405580c2800300041838a588033007c1ab809d035e0cec16c801100821f143d480a304ba095c14b807522ce0afc32982c51c3a028430d867d055e023c06e84270a9a02f400c80f680eb06bc1ab829729f20c1c88f9055075601d46b2854d09f501d61ab801105b246f4a1480ff00ea01f204ec2d906ae004402087c50f521e243e480a304ba0cf400f8315061a052c09d82c70166040c0628a63054e0ab40bf821f0c3617e495680b5016202fc19280c3172e027435b80c71a8a3e8a063d0f91e0e033443540c38c3602c401892ad044a092412580c11f9e3bc47d48f7b0cc60b5c044886923f21fb2060c61b01624ab406083611cda1f3c3e98849024a15c42bc88330b4621a2060c61b1f4635147d28ee304323dca05fc017084e53aa05ac0a304ba37aa059c357003e0c341638e430146095c14b84db0143411c71c8e51014202a60418e51255a369c517821d1cd602243c987e30fae21f4a79839b26023e0c1b18e010aa6011c83a873b0bea038c14191311f0902868238ead1d2639f474c80e71d4d027e1898ece813b3aa475286631d5902662da85e4812b0cec9108dd5026d024e2a684fb1b6502461ff848f0121002600480208123132c19d4023873a008a047c357042e2f72046d221018612b2045c4e9002e138a03ec885000501e60cf82f3011901d619d92dd09d901ce00e81f080db005c02c406b94ee009c619406785120b641ab801127421f143d7886d004209e485c91a316aa49f45c7400982960024133804280bb109c19280c080af028c02a8e431d9602b416c801100c6067c9d0820505ce1f1c5d183ba80ab09e416c801100c621b485c93ad2846338c056819f274208143e283a727e20dda029c07d0fc20974671869d0c1e0cea024c30d00a601fc013867d014605a40b781710676072c307800f13ee38749948ce30dea02fc60183d5009252ec0af84e4809305c447d83fb00b101061a793a1021d00a638a9232804300a419a8049146a00a4020802100aa015c5cb848305121c242c0882b10b2099c14480d911e2017202bc725060a194c00e868a80ab0154048802880ab012451a8b97090606441888f968093010402a8029066a2b12010c02100822b2419a80288083015401081a120b600840208055068e0a245d3802900922e1c46e8066809301540108041174e0d1c1449189106201245b3818311ee23e451a844500520f5c033808f076a053c3cf4049865600a2020c055005201240208366809328d402a802917260a240968223253a20ac42c875d104a43a426487090b7a01243cf959d01664444975825b0a7a15549b3878d0f0a1ccc117857f05da190c241814280ab00a419a80ce808304b406a4029946a0a2400881fd005201041d88055026a47143e388590cbe0a2421388e911d6107c02b8b7a80ab00a41d88011004228d402a8b8700da)) (q (ReplayFast.packedGroup 6 0x3ce47a18f3307d2144a000c003066a000c00580010011002e0058015023e00540008003066e052c01b801f0446011c021801b05ee0b7450b8c670646054c57285a703ea31342138c63099200a200ac001002a00b4a388020805b000c0a5822328e2010a00ac0010016048400182112236430c05b400b80160cd4001400b8002000c0058009806a0022005c0030096000400a800b006e007c0c8804305ee00b45148051124e283c088832b066e0e9453586ef1562383c3b8836c80a3073c4af402d808e144400d8a0f053e3d641218f88802b000c00a802100020cdc01a863500060054010800104460cac1ac833706b60694016841b083e0a1a00ac003044600040a580470422451c021801528e1012e11180028093025406c404384ae010a023c25700a100f612b807080773b2c06c403384ae098a016c25704a9009e13280d8804b095c6f1401b84ae4bb200cc2571c95005612b8d828027098406c40038006000401b801f0026004417780088027007c0018001006e003e13f80108007000c0008339002e1ac40c0800f064a000400880a3149a00841a782571f363e747b88ee10f9214f42ca8edd105a16aca93857907d6441c29d400f8002000c0c081790146007c0008257002209fc74d8f9b1f3a3dc47cb8ee10a7a39ac0028793073617bc3f18f911c023e52001c003003e003ca3780010022028c004825703620bbc7c7818b1f3a0a2c7b8400f8006007c000868900d60044051800904ae06c41778ef71d363e6c7ce8f711f2a39ac1cd87931f221f8c7004003803e0004001946f000b0044051827f04ae3e747b88ee102160a2c7c74003873600140ed801f0002000c00080a3149a008412b8e9b1f363e747b88ee11f2251c429e821d1cd616540168363008e154c3c781ed106e038c14182cb1efd000e0bc86350a3a00f42428002800b007c05184ff0002095c008827704fe3a6c7cd8f9d1ee23e5c77083510a7a0874735802d0f8a1e4c3d487e30fae21f47c7839b1f220d8c02385531c0207b483a8f95050601ac2f782a90a3a05e443d861f02d5000e5cb947100060a1c6b981d726ad000e1d58427213e2042000c357000600044a7806305b20094008817102d2046c03f807b0bd602b42ef84b7040a178a001c357000200940b880a30022018c00f82d900821f143d48003000a004c00a861b00a60aa400782790032009c02e4019929e0c34483911727aa1bac287846100e900564a7891705b2004402087c90ebe018c02d80670762390c10090c9001e2e22009c00305b2000400880410f8a1ea43c4801f129e00940b8811b02d2028c0318249044a004c30d82a904f2012443680331c0a02549109117002e02b403a820506f5004e16c801100821f143c4806304920894007824f129e245c012805b033e015438b857905c5001616c801100821f2400280cb0762019455f400580060b64000801100821f143d48789004a01fc00f894f02e2046c0318249044a003c002827900ae0aa467182bb0c36183c0cd86ed0676022c0b1400580020b6400880410f8a1e240318249044a003c00f894f0006245c01281690146016c024806d0129000e1d2800186ae005400f80010026001400d800300320cbc9ed4019800a004c00f80010b5a006c6dc80150672000ca9d83211da5000e00c83ab083616b46dc9563125a0ce401884270b2e0e1416c854f0d061c1401d83950a6a012ca218299033e000c29883d507f612dc442838f2ae6324a025c4270b5a00c400c8339064200ea01fc0af1f5500ee8de8db907ae197c0308ed30a5a44cc02580028037001400983d7002a00c400f80010032197c03085ad084e0b6401d861b003609e4306803f05320cbc85b403f83d2368c38b92650b65006e00a8013000216b4190801f000200140098015003200ec33b83392a7600fc2d68ed30036172c185403b811a00fc1eb80310032197c030833928de106c2d68427075606842a791bd0076000c04286eb00b20e541cb8535031a510c15c910b03ca37dc1fa809680b31154025c2d91b46221425b8c47037900ee6d392bf29e612ac4484019806216b400c84151b7224b418782b128de109c1eb854f00fa429c01d939d0b860e549ea85352885006620a85ad061e0ac4018946f0836109c1eb83ab070a0b642a7807d03a22ffc00c803b273a0a3ca2183950a6900ee7e68ea504163d9200cd3d50031005600283ab00be095c82a82c50002007c00985ad06720c5420d952f21e6076414b87b3081e06e419780a11aca129439a4013800a0eac009803b0096197c00a8059195e00c47d0828500c33f347b290e706ba3e8a00ac04b002600141d58001002e0834391841f25b218ac14d80611b7206dc8e4953b25e60054a0f4061802e0b6403c404b80260c5201dc0050756000482a81d9058a1ecc0008013062a00141d581d9052e00ec02c8caf01dd00ee1068723083e1f9c3d5952e8027000408c807b23be023c05340058736001400085ad01260dfc04d800503ae1df400085ad01260ce41be837f1bee1e0c030818d002601ac9e180970c6d004e00281d7000216b40498783062a4f2415d4005873600ec0498001062a027402c83fd000a012c01e85ef230e24b48c58123237a148c0719185002637ec17e83d31d4e3d9c7ea8eed1f7a51d410d81e680970274000803b062a) (q (ReplayFast.packedGroup 4 0x12003c0771e6e3e747c78f7101ca3b82001c35700020ea4001801f00020e8c0bd817d02060b642b6816d002200c400381a1023206d40df832f0376459ca48802125b202c415885850b2e00fc1a790a70f8a1f3c3e987890f524194424824b055e013c112803b08ee00bc7da8fb11dca423c7ba40078006001c09080010cf2040c16c801f002201043e287a9054e09e42c58091046603d40b68013018a355c0048331294606ba004c103002201043e287a9054e09e4000833b1c3a008a003c00302060b6400f8001002201043e287a9054e09e40b6817b0ada0c547298167000e00ec024802b002e12dc1928c81033d001e081801100821f143d482af0f1215b4112800704964fba001c00107460024043801f097e06840bd82d90ada459c00880210066002c13c82bf007209bc0cf95a10f8a1e243d4824f04960a9c001806900de086c0838fcf1dd63ddc21981ec80173944a7980831cae28ba004c00102f60e8c004808705b2004402087c50f521e2400f856d007a016c13c82a700160c2c01082bf049e00ec137806f094d002e0bd83a300b60b6402087c710b215b41838615033e0ffc38b80988013007c18a830d02764f14192800102f60e8c0b6808700b6390c16c8011062a15b48ef80270b6a3c8c0cf400380de00041d1809f02aa) (ReplayFast.packedGroup 3 0x20ea4000800d000a088c003801f00060004026807302060e8c19593e9006227e40c7861103aa002c0108961111a0664a478009054207ac0408fde801700041d18031000e007c08180050006052c00c80430332523c0048241054202047ab40078006007c000800b000e00840d28005044601cc2ec832b06b249dc12080bb004a3cc41528f6c800f00141118343000600041d1856d000d002e001800100e600141088173136203ec0d2400580020ea40024009806205f403b8f9d1f1e3e7c0858ee11ee204c47ad8361043a1cbc04080890fb201144844005803e0004001801d0746003c7ce800d1db6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32072 : (runProg 6 (evenMask 217) (s32072,get4 s32072 0) p32072).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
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
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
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
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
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
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h42 h84 h86 h88 h90 h94 h100 h104 h106 h108
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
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
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32072 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3699,Z7666,(R u1 Z3 1)⟩,⟨(R u15 Z766 15),(R (R Z4884 u42 42) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1990,(R (R (R Z5535 u42 42) u90 90) u106 106),Z1990,Z1990⟩,⟨(R u49 Z2930 49),(R Z6288 u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u100 Z185 100),Z3878,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1242,(R (R Z5022 u42 42) u106 106),Z1242,Z1242⟩,⟨Z2252,Z5699,Z2252,Z2252⟩,⟨Z3115,(R Z6719 u70 70),Z3115,Z3115⟩⟩,⟨⟨Z455,(R (R Z4343 u42 42) u106 106),Z455,Z455⟩,⟨Z1414,Z5159,Z1414,Z1414⟩,⟨(R Z2475 u40 40),Z5829,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3261 127),(R Z6979 u70 70),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4670 u42 42) u106 106),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u100 Z1754 100),(R Z5280 u84 84),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2678,(R Z6080 u70 70),Z2678,Z2678⟩,⟨Z3467,(R (R Z7217 u18 18) u82 82),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3746,(R Z7759 u108 108),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4914 u42 42) u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z5565 u90 90),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨Z2976,Z6555,Z2976,Z2976⟩⟩,⟨⟨Z262,Z4014,Z262,Z262⟩,⟨Z1292,Z5044,Z1292,Z1292⟩,⟨Z2329,(R (R Z5732 u42 42) u106 106),Z2329,Z2329⟩,⟨(R u127 Z3153 127),(R (R Z6756 u18 18) u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z4462,(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨(R u94 Z1479 94),Z5178,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2525 113),(R (R Z5850 u42 42) u106 106),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3295 127),(R Z7015 u70 70),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z671,Z4747,Z671,Z671⟩,⟨(R u100 Z1854 100),(R Z5303 u84 84),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R (R Z2750 u85 85) u118 118),Z6147,(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3553,(R (R Z7249 u18 18) u82 82),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z88,Z3794,(R Z7849 u118 118),Z88⟩,⟨Z978,Z4955,Z978,Z978⟩,⟨(R Z2105 u42 42),Z5599,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3024 63),Z6600,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4088,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1370,(R Z5067 u84 84),Z1370,Z1370⟩,⟨Z2357,Z5751,Z2357,Z2357⟩,⟨(R Z3203 u30 30),(R Z6827 u118 118),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u79 Z551 79),Z4546,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5224 u84 84) u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2544 49),Z5890,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3351,(R (R Z7050 u18 18) u82 82),Z3351,Z3351⟩⟩,⟨⟨(R Z719 u70 70),(R Z4780 u84 84),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1900,Z5473,Z1900,Z1900⟩,⟨(R u63 Z2826 63),(R (R Z6188 u18 18) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3614,(R (R (R Z7270 u18 18) u82 82) u118 118),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z139,Z3841,Z139,Z139⟩,⟨(R u88 Z1165 88),(R (R Z4984 u42 42) u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2193,Z5647,Z2193,Z2193⟩,⟨Z3079,(R Z6668 u118 118),Z3079,Z3079⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4186,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1398,Z5116,Z1398,Z1398⟩,⟨(R Z2395 u106 106),Z5807,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u63 Z3241 63),(R (R (R Z6905 u18 18) u70 70) u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z590,(R (R Z4650 u42 42) u106 106),Z590,Z590⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5250 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2632 113),Z6008,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3399,(R (R Z7180 u18 18) u82 82),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z749 79),Z4853,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1933,Z5503,Z1933,Z1933⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6222 u18 18) u82 82),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3647,(R Z7338 u108 108),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3725,(R Z7683 u118 118),(R u1 Z8 1)⟩,⟨(R u79 Z786 79),(R (R Z4888 u42 42) u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z2002 u40 40),(R Z5539 u90 90),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2943 113),Z6415,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3882,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1251,Z5027,Z1251,Z1251⟩,⟨(R (R Z2266 u36 36) u42 42),Z5720,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R Z3121 u108 108),(R Z6725 u70 70),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z465,(R Z4378 u90 90),Z465,Z465⟩,⟨Z1439,(R (R Z5165 u42 42) u106 106),Z1439,Z1439⟩,⟨(R Z2479 u40 40),(R (R Z5838 u42 42) u106 106),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3266 63),(R Z6993 u70 70),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z631 15),Z4698,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1785,(R (R (R Z5285 u42 42) u84 84) u106 106),Z1785,Z1785⟩,⟨(R u100 Z2685 100),(R (R Z6094 u70 70) u118 118),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3510,(R (R Z7224 u18 18) u82 82),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3760,(R Z7768 u118 118),(R u65 Z34 65)⟩,⟨Z934,Z4919,Z934,Z934⟩,⟨(R u104 (R u100 Z2068 100) 104),(R (R (R Z5569 u42 42) u90 90) u106 106),(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨(R Z2989 u42 42),(R Z6564 u118 118),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R Z272 u22 22),(R (R Z4024 u42 42) u106 106),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R (R Z1310 u18 18) u30 30),Z5052,(R (R Z1310 u18 18) u30 30),(R (R Z1310 u18 18) u30 30)⟩,⟨Z2340,(R (R Z5736 u42 42) u106 106),Z2340,Z2340⟩,⟨(R u127 Z3164 127),(R (R Z6761 u18 18) u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z512,Z4518,Z512,Z512⟩,⟨(R Z1499 u85 85),Z5187,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u113 Z2529 113),Z5854,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3300 127),(R (R Z7030 u70 70) u108 108),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z689,(R (R Z4761 u42 42) u106 106),Z689,Z689⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z5310 u84 84),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨Z2774,Z6156,Z2774,Z2774⟩,⟨Z3566,(R (R (R Z7255 u18 18) u82 82) u118 118),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3813,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z991 u18 18) u24 24),Z4964,(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨Z2121,(R (R Z5618 u42 42) u106 106),Z2121,Z2121⟩,⟨(R u63 Z3036 63),Z6615,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z349,Z4106,Z349,Z349⟩,⟨Z1381,(R Z5072 u84 84),Z1381,Z1381⟩,⟨Z2364,Z5791,Z2364,Z2364⟩,⟨Z3215,(R Z6861 u118 118),Z3215,Z3215⟩⟩,⟨⟨Z562,(R (R Z4594 u42 42) u106 106),Z562,Z562⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5229 u84 84) u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2569 113),(R Z5954 u70 70),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3357,Z7114,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4806 u42 42) u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1912,(R (R Z5481 u42 42) u106 106),Z1912,Z1912⟩,⟨(R u127 Z2841 127),(R (R Z6198 u18 18) u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3618,(R (R Z7282 u18 18) u82 82),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z149,Z3848,Z149,Z149⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R Z4995 u42 42) u106 106),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2204,Z5654,Z2204,Z2204⟩,⟨Z3088,(R (R Z6683 u108 108) u118 118),Z3088,Z3088⟩⟩,⟨⟨(R u1 Z415 1),(R Z4217 u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1402,(R (R Z5131 u42 42) u106 106),Z1402,Z1402⟩,⟨(R Z2399 u106 106),Z5813,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 Z3248 127),(R (R (R Z6911 u18 18) u70 70) u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z599,(R (R Z4656 u42 42) u106 106),Z599,Z599⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5259 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2636 113),(R Z6023 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3420,(R (R Z7185 u18 18) u82 82),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z753 79),Z4857,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1943,(R Z5515 u90 90),Z1943,Z1943⟩,⟨(R u104 Z2891 104),(R (R (R Z6228 u18 18) u82 82) u118 118),(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3663,(R (R Z7448 u85 85) u108 108),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3732,Z7733,(R u1 Z18 1)⟩,⟨(R u79 Z790 79),Z4897,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u104 Z2009 104),(R (R (R Z5552 u42 42) u90 90) u106 106),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2953 113),(R Z6474 u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z213 1),(R Z3919 u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1261,(R (R Z5036 u42 42) u106 106),Z1261,Z1261⟩,⟨Z2312,Z5724,Z2312,Z2312⟩,⟨(R u63 Z3125 63),(R Z6730 u70 70),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z476,(R (R (R Z4395 u42 42) u90 90) u106 106),Z476,Z476⟩,⟨(R (R Z1444 u84 84) u90 90),Z5169,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u49 Z2509 49),(R (R Z5842 u42 42) u106 106),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3270 63),(R (R Z6999 u70 70) u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4726,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1789 u36 36),(R (R (R Z5293 u42 42) u84 84) u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2700,Z6120,Z2700,Z2700⟩,⟨Z3522,(R (R Z7229 u18 18) u82 82),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3764,(R Z7811 u108 108),(R u1 Z39 1)⟩,⟨Z943,(R Z4926 u84 84),Z943,Z943⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z5573 u90 90),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R Z3012 u106 106),Z6579,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z305 15),Z4038,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1341,Z5056,Z1341,Z1341⟩,⟨Z2344,Z5742,Z2344,Z2344⟩,⟨Z3177,(R Z6774 u108 108),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4525 u42 42) u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u94 (R u86 Z1535 86) 94),(R Z5210 u84 84),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R u113 Z2534 113),Z5861,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3319,(R (R Z7037 u18 18) u82 82),Z3319,Z3319⟩⟩,⟨⟨(R Z695 u30 30),Z4767,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1885,(R Z5430 u90 90),Z1885,Z1885⟩,⟨(R Z2778 u22 22),(R (R Z6170 u18 18) u82 82),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3578,(R (R Z7261 u18 18) u82 82),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3823,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1044 u22 22),(R (R (R Z4972 u42 42) u90 90) u106 106),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z2130 u106 106),Z5628,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3050 127),(R Z6624 u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4134 u90 90),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1389,(R Z5104 u90 90),Z1389,Z1389⟩,⟨Z2376,(R (R Z5798 u42 42) u106 106),Z2376,Z2376⟩,⟨(R Z3224 u118 118),(R Z6885 u70 70),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z578,(R (R Z4622 u42 42) u106 106),Z578,Z578⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z5236 u84 84),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨Z2594,(R (R Z5964 u18 18) u82 82),Z2594,Z2594⟩,⟨Z3375,(R Z7150 u118 118),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z741 15),(R Z4822 u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1920,(R (R Z5488 u42 42) u106 106),Z1920,Z1920⟩,⟨(R u127 Z2850 127),(R (R Z6203 u18 18) u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3633,(R (R (R Z7286 u18 18) u82 82) u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3861,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R Z5005 u42 42) u106 106),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2235,(R (R Z5673 u42 42) u106 106),Z2235,Z2235⟩,⟨Z3094,(R Z6694 u118 118),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z437 65),(R Z4238 u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1406,Z5142,Z1406,Z1406⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5818 u42 42) u106 106),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3252 127),(R (R (R (R Z6915 u18 18) u70 70) u82 82) u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z608,(R (R Z4660 u42 42) u106 106),Z608,Z608⟩,⟨Z1712,(R Z5263 u84 84),Z1712,Z1712⟩,⟨Z2654,(R (R (R Z6035 u18 18) u70 70) u82 82),Z2654,Z2654⟩,⟨Z3452,(R (R (R Z7190 u18 18) u82 82) u85 85),Z3452,Z3452⟩⟩,⟨⟨Z758,Z4872,Z758,Z758⟩,⟨(R Z1950 u40 40),(R Z5523 u90 90),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6236 u85 85),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,⟨Z3672,Z7644,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3738,Z7744,(R u65 Z22 65)⟩,⟨Z811,(R Z4904 u84 84),Z811,Z811⟩,⟨Z2029,(R Z5558 u90 90),Z2029,Z2029⟩,⟨Z2961,Z6535,Z2961,Z2961⟩⟩,⟨⟨Z249,Z4002,Z249,Z249⟩,⟨(R Z1285 u90 90),(R (R Z5040 u42 42) u106 106),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2319,Z5728,Z2319,Z2319⟩,⟨(R u63 Z3139 63),(R (R Z6751 u18 18) u82 82),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z486,(R Z4418 u90 90),Z486,Z486⟩,⟨(R Z1468 u30 30),(R (R Z5174 u42 42) u106 106),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u49 Z2515 49),(R (R Z5846 u42 42) u106 106),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3274 63),(R Z7010 u70 70),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4740,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1817,(R (R (R Z5297 u42 42) u84 84) u106 106),Z1817,Z1817⟩,⟨(R u49 Z2717 49),Z6135,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3539,(R (R Z7234 u18 18) u82 82),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3771,(R Z7843 u108 108),(R u65 Z63 65)⟩,⟨(R Z965 u84 84),(R Z4933 u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2096,(R Z5583 u90 90),Z2096,Z2096⟩,⟨(R (R Z3016 u90 90) u106 106),Z6588,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4066 u90 90),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1362,(R Z5062 u84 84),Z1362,Z1362⟩,⟨Z2350,Z5746,Z2350,Z2350⟩,⟨(R Z3199 u30 30),Z6821,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u79 Z543 79),Z4538,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u94 (R u86 Z1546 86) 94),(R Z5218 u84 84),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u113 Z2540 113),Z5870,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3324,(R (R Z7043 u18 18) u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u94 Z707 94),(R Z4775 u84 84),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1894,(R (R Z5457 u42 42) u106 106),Z1894,Z1894⟩,⟨(R u63 Z2811 63),(R (R Z6182 u18 18) u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3593,(R (R Z7266 u18 18) u82 82),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3829,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1153 u24 24),(R Z4977 u90 90),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2135,(R (R Z5635 u42 42) u106 106),Z2135,Z2135⟩,⟨(R u127 Z3061 127),Z6659,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4162 u42 42) u106 106),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1394,(R Z5109 u90 90),Z1394,Z1394⟩,⟨Z2383,Z5802,Z2383,Z2383⟩,⟨(R u63 Z3235 63),(R (R Z6896 u70 70) u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z585,Z4638,Z585,Z585⟩,⟨(R u94 (R u88 Z1646 88) 94),(R Z5245 u84 84),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u113 Z2621 113),Z5984,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3393,(R (R Z7175 u18 18) u82 82),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z745 79),Z4838,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1929,(R (R Z5492 u42 42) u106 106),Z1929,Z1929⟩,⟨Z2860,(R (R (R Z6215 u18 18) u82 82) u108 108),Z2860,Z2860⟩,⟨Z3641,(R (R (R Z7290 u18 18) u82 82) u118 118),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3868,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1235,Z5009,Z1235,Z1235⟩,⟨(R Z2240 u108 108),(R (R Z5689 u42 42) u106 106),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3106,(R Z6703 u118 118),Z3106,Z3106⟩⟩,⟨⟨(R u65 Z447 65),(R Z4251 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1410,Z5146,Z1410,Z1410⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5822 u42 42) u106 106),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3257 127),(R Z6972 u70 70),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4664 u42 42) u106 106),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5267 u84 84),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2665,(R Z6062 u70 70),Z2665,Z2665⟩,⟨Z3460,(R (R (R Z7199 u18 18) u82 82) u85 85),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z762 15),Z4879,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 Z1961 104),(R Z5529 u90 90),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u49 Z2921 49),Z6272,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3684,Z7651,Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3703,Z7674,(R u1 Z4 1)⟩,⟨(R u15 Z767 15),(R (R Z4885 u42 42) u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1998 u40 40),(R Z5536 u90 90),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u49 Z2932 49),Z6292,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z188 u84 84),Z3879,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1245,Z5023,Z1245,Z1245⟩,⟨Z2261,Z5717,Z2261,Z2261⟩,⟨(R Z3118 u108 108),(R Z6721 u70 70),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z459,(R (R Z4344 u42 42) u106 106),Z459,Z459⟩,⟨Z1426,Z5160,Z1426,Z1426⟩,⟨(R Z2476 u40 40),Z5831,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3263 127),(R (R Z6980 u70 70) u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4672 u42 42) u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1763 u106 106),(R Z5281 u84 84),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u100 Z2679 100),(R (R Z6084 u70 70) u108 108),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3498,(R (R Z7218 u18 18) u82 82),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3756,(R (R Z7761 u108 108) u118 118),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4915,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 (R u100 Z2063 100) 104),(R (R (R Z5566 u42 42) u90 90) u106 106),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨Z2978,Z6556,Z2978,Z2978⟩⟩,⟨⟨(R Z268 u22 22),Z4018,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1298,Z5046,Z1298,Z1298⟩,⟨Z2330,(R (R Z5733 u42 42) u106 106),Z2330,Z2330⟩,⟨(R u127 Z3154 127),(R (R Z6758 u18 18) u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4482,(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨(R u94 Z1480 94),Z5179,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2526 113),(R (R Z5851 u42 42) u106 106),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3296 127),(R (R Z7025 u70 70) u118 118),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z676,Z4749,Z676,Z676⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z5307 u84 84),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨Z2755,Z6148,Z2755,Z2755⟩,⟨Z3559,(R (R (R Z7252 u18 18) u82 82) u108 108),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3799,(R Z7852 u118 118),(R u1 Z90 1)⟩,⟨Z979,(R (R Z4959 u42 42) u106 106),Z979,Z979⟩,⟨(R Z2107 u42 42),(R (R Z5601 u42 42) u106 106),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3025 63),Z6608,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4096 u42 42) u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1371,(R Z5068 u84 84),Z1371,Z1371⟩,⟨Z2358,Z5752,Z2358,Z2358⟩,⟨Z3209,Z6840,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z555 79),Z4550,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5226 u84 84) u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2546 49),Z5918,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3352,(R (R (R Z7051 u18 18) u82 82) u118 118),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z728 15),(R Z4781 u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1905,(R (R Z5474 u42 42) u106 106),Z1905,Z1905⟩,⟨(R u127 Z2834 127),(R (R Z6194 u18 18) u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3615,(R (R Z7271 u18 18) u82 82),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z141,Z3842,Z141,Z141⟩,⟨Z1174,Z4985,Z1174,Z1174⟩,⟨Z2197,Z5648,Z2197,Z2197⟩,⟨Z3085,Z6672,Z3085,Z3085⟩⟩,⟨⟨Z406,(R (R Z4198 u84 84) u90 90),Z406,Z406⟩,⟨Z1399,(R (R Z5120 u42 42) u106 106),Z1399,Z1399⟩,⟨(R Z2396 u106 106),Z5810,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u63 Z3244 63),(R (R (R Z6907 u18 18) u70 70) u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z591,(R (R Z4652 u42 42) u106 106),Z591,Z591⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5251 u42 42) u84 84) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2633 113),Z6015,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3413,(R (R Z7182 u18 18) u82 82),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z750 79),Z4854,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1934,Z5504,Z1934,Z1934⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6224 u18 18) u82 82),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3649,Z7358,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3726,Z7684,(R u1 Z9 1)⟩,⟨(R u79 Z787 79),Z4890,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 Z2004 104),(R Z5540 u90 90),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2946 113),Z6428,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3884,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1254,(R (R Z5029 u42 42) u106 106),Z1254,Z1254⟩,⟨(R (R Z2268 u36 36) u42 42),Z5721,(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨(R Z3122 u108 108),(R (R Z6726 u70 70) u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z470,(R Z4385 u90 90),Z470,Z470⟩,⟨(R (R Z1441 u84 84) u90 90),Z5166,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u104 Z2494 104),(R (R Z5839 u42 42) u106 106),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u63 Z3267 63),(R Z6995 u70 70),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4710,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1786 u36 36),(R Z5288 u84 84),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u100 Z2687 100),(R (R Z6096 u70 70) u118 118),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3517,(R (R (R Z7225 u18 18) u82 82) u118 118),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z35,Z3761,(R Z7774 u118 118),Z35⟩,⟨Z935,(R (R Z4923 u84 84) u90 90),Z935,Z935⟩,⟨(R u104 (R u100 Z2069 100) 104),(R (R (R Z5570 u42 42) u90 90) u106 106),(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨(R Z2990 u42 42),Z6568,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R Z273 u22 22),Z4026,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R Z1311 u30 30),Z5053,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2341,(R (R Z5737 u42 42) u106 106),Z2341,Z2341⟩,⟨(R u127 Z3165 127),(R (R (R Z6762 u18 18) u82 82) u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4521,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u94 (R u86 Z1528 86) 94),Z5188,(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R u113 Z2530 113),Z5857,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3316,(R (R Z7032 u70 70) u118 118),Z3316,Z3316⟩⟩,⟨⟨(R Z692 u30 30),Z4763,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R (R u100 Z1868 100) u108 108),(R Z5420 u90 90),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R Z2775 u22 22),(R Z6163 u118 118),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3569,(R (R Z7256 u18 18) u82 82),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3814,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z992 u18 18) u24 24),(R Z4966 u90 90),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨Z2122,Z5621,Z2122,Z2122⟩,⟨(R u63 Z3037 63),Z6616,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z353,Z4110,Z353,Z353⟩,⟨Z1382,(R (R Z5095 u42 42) u106 106),Z1382,Z1382⟩,⟨Z2368,Z5792,Z2368,Z2368⟩,⟨(R u94 Z3216 94),(R Z6875 u108 108),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨Z565,(R (R Z4596 u42 42) u106 106),Z565,Z565⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5230 u84 84) u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2570 113),Z5960,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3359,Z7129,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z734 15),(R Z4815 u90 90),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1917,Z5484,Z1917,Z1917⟩,⟨(R u127 Z2846 127),(R (R Z6199 u18 18) u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3619,(R (R (R Z7283 u18 18) u82 82) u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z152,Z3854,Z152,Z152⟩,⟨(R u88 (R u86 Z1212 86) 88),Z5000,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2212,(R (R Z5656 u42 42) u106 106),Z2212,Z2212⟩,⟨Z3089,(R (R Z6684 u108 108) u118 118),Z3089,Z3089⟩⟩,⟨⟨(R u1 Z424 1),(R Z4219 u84 84),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1403,Z5139,Z1403,Z1403⟩,⟨(R Z2400 u106 106),Z5814,(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u127 Z3249 127),(R (R (R (R Z6912 u18 18) u70 70) u82 82) u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z602,(R (R Z4657 u42 42) u106 106),Z602,Z602⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5260 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2645,Z6028,Z2645,Z2645⟩,⟨Z3434,(R (R (R Z7186 u18 18) u82 82) u118 118),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z754 79),Z4858,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1944,(R Z5519 u90 90),Z1944,Z1944⟩,⟨(R u88 Z2892 88),(R (R Z6230 u18 18) u82 82),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3665,(R (R Z7479 u85 85) u108 108),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3733,(R Z7739 u118 118),(R u65 Z19 65)⟩,⟨(R u79 Z791 79),Z4898,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u104 Z2010 104),(R Z5553 u90 90),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2955 113),(R Z6476 u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3974,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1274,(R (R Z5037 u42 42) u106 106),Z1274,Z1274⟩,⟨Z2313,(R (R Z5725 u42 42) u106 106),Z2313,Z2313⟩,⟨(R u63 Z3127 63),(R (R Z6731 u18 18) u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4398 u90 90),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R Z1445 u84 84),Z5171,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u49 Z2510 49),(R (R Z5843 u42 42) u106 106),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3271 63),(R Z7000 u70 70),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4733,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u100 Z1796 100),(R (R (R Z5294 u42 42) u84 84) u106 106),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2706 49),Z6124,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3524,(R (R Z7230 u18 18) u82 82),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3765,(R Z7813 u118 118),(R u1 Z40 1)⟩,⟨Z960,(R Z4928 u84 84),Z960,Z960⟩,⟨(R u104 Z2080 104),(R Z5574 u90 90),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R Z3013 u90 90),(R Z6583 u108 108),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z308 15),Z4042,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1344,(R (R Z5059 u84 84) u90 90),Z1344,Z1344⟩,⟨Z2345,Z5743,Z2345,Z2345⟩,⟨Z3182,(R Z6781 u85 85),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4526 u42 42) u106 106),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u94 Z1536 94),(R Z5211 u84 84),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2536 113),Z5862,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3320,(R (R (R Z7038 u18 18) u82 82) u85 85),Z3320,Z3320⟩⟩,⟨⟨(R Z697 u30 30),(R Z4771 u84 84),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1886,(R (R Z5436 u42 42) u106 106),Z1886,Z1886⟩,⟨(R Z2779 u22 22),(R (R Z6172 u18 18) u82 82),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3579,(R (R Z7262 u18 18) u82 82),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3826,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1046 u22 22),(R Z4973 u90 90),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2131 u106 106),(R (R Z5632 u42 42) u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3051 127),Z6628,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4145,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1390,(R Z5106 u90 90),Z1390,Z1390⟩,⟨Z2377,(R (R Z5799 u42 42) u106 106),Z2377,Z2377⟩,⟨(R u63 Z3232 63),(R Z6889 u70 70),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z579,(R (R Z4624 u42 42) u106 106),Z579,Z579⟩,⟨(R Z1629 u30 30),(R Z5238 u84 84),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2597 49),Z5968,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3378,(R Z7164 u108 108),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4831 u42 42) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1922,(R (R Z5489 u42 42) u106 106),Z1922,Z1922⟩,⟨(R u127 Z2852 127),(R (R Z6204 u18 18) u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3635,(R (R Z7287 u18 18) u82 82),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3863,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z5006,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R Z2236 u108 108),(R (R Z5680 u42 42) u106 106),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3096,(R Z6695 u118 118),Z3096,Z3096⟩⟩,⟨⟨(R u65 Z440 65),(R Z4239 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1407,Z5143,Z1407,Z1407⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5819 u42 42) u106 106),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3253 127),(R (R (R Z6916 u18 18) u70 70) u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z612,(R (R Z4661 u42 42) u106 106),Z612,Z612⟩,⟨(R (R Z1733 u36 36) u42 42),(R Z5264 u84 84),(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨Z2658,(R (R (R Z6036 u18 18) u70 70) u82 82),Z2658,Z2658⟩,⟨Z3455,(R (R (R Z7192 u18 18) u82 82) u85 85),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z759 15),Z4874,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 Z1951 104),(R Z5524 u90 90),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6244,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3677,(R Z7647 u108 108),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3739,(R Z7746 u118 118),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4907 u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R u100 Z2057 100) 104),(R (R (R Z5559 u42 42) u90 90) u106 106),(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,⟨Z2965,Z6540,Z2965,Z2965⟩⟩,⟨⟨Z251,Z4005,Z251,Z251⟩,⟨(R Z1286 u90 90),(R (R Z5041 u42 42) u106 106),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2326,Z5729,Z2326,Z2326⟩,⟨(R u63 Z3140 63),(R (R Z6752 u18 18) u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z496,(R (R Z4442 u42 42) u106 106),Z496,Z496⟩,⟨(R Z1469 u30 30),(R (R Z5175 u42 42) u106 106),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u49 Z2518 49),(R (R Z5847 u42 42) u106 106),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3291 127),(R (R Z7011 u70 70) u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4742,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z5298 u84 84),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u49 Z2719 49),Z6136,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3540,(R (R Z7235 u18 18) u82 82),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3773,(R (R Z7844 u108 108) u118 118),(R u65 Z65 65)⟩,⟨(R Z966 u84 84),(R Z4934 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2099,(R Z5585 u90 90),Z2099,Z2099⟩,⟨(R (R Z3017 u90 90) u106 106),Z6591,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z331 79),Z4077,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1364,(R Z5064 u84 84),Z1364,Z1364⟩,⟨Z2351,Z5747,Z2351,Z2351⟩,⟨(R Z3200 u30 30),Z6823,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z544 79),Z4541,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u94 (R Z1549 u90 90) 94),(R Z5221 u84 84),(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨Z2541,Z5871,Z2541,Z2541⟩,⟨Z3325,(R (R Z7044 u18 18) u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u94 Z709 94),(R Z4776 u84 84),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1896,Z5459,Z1896,Z1896⟩,⟨(R u63 Z2814 63),(R (R Z6184 u18 18) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3595,(R (R (R Z7267 u18 18) u82 82) u108 108),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3830,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1154 u24 24),(R Z4978 u90 90),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2189,(R (R Z5636 u42 42) u106 106),Z2189,Z2189⟩,⟨(R u127 Z3062 127),Z6660,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u104 Z386 104),(R (R Z4164 u42 42) u106 106),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1395,(R Z5111 u90 90),Z1395,Z1395⟩,⟨Z2384,Z5803,Z2384,Z2384⟩,⟨(R u63 Z3237 63),(R (R Z6899 u70 70) u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z586,Z4642,Z586,Z586⟩,⟨(R u94 (R u88 Z1647 88) 94),(R Z5246 u84 84),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u113 Z2622 113),Z5990,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3394,(R (R Z7176 u18 18) u82 82),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4842 u42 42) u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1930,(R (R Z5493 u42 42) u106 106),Z1930,Z1930⟩,⟨Z2870,(R (R (R Z6216 u18 18) u82 82) u108 108),Z2870,Z2870⟩,⟨Z3642,(R (R Z7291 u18 18) u82 82),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z172,Z3873,Z172,Z172⟩,⟨Z1236,Z5010,Z1236,Z1236⟩,⟨Z2241,(R (R Z5690 u42 42) u106 106),Z2241,Z2241⟩,⟨Z3108,(R Z6713 u70 70),Z3108,Z3108⟩⟩,⟨⟨(R u65 Z449 65),Z4340,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1411,Z5147,Z1411,Z1411⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5823,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3258 127),(R Z6974 u70 70),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4665 u42 42) u106 106),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R Z1737 u42 42),(R Z5277 u84 84),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R Z2668 u36 36),(R Z6064 u70 70),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3462,(R (R (R (R Z7200 u18 18) u82 82) u85 85) u118 118),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z763 15),Z4880,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z1975 u70 70) u118 118),(R Z5531 u90 90),(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨(R u49 Z2926 49),(R Z6276 u108 108),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3686,Z7656,Z3686,Z3686⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3719,(R Z7679 u108 108),(R u1 Z5 1)⟩,⟨(R u15 Z768 15),(R (R Z4886 u42 42) u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1999 u40 40),(R Z5537 u90 90),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2935,(R (R Z6332 u85 85) u108 108),Z2935,Z2935⟩⟩,⟨⟨Z194,Z3880,Z194,Z194⟩,⟨Z1247,Z5025,Z1247,Z1247⟩,⟨(R (R Z2263 u36 36) u42 42),(R (R Z5718 u42 42) u106 106),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3119,(R Z6722 u70 70),Z3119,Z3119⟩⟩,⟨⟨Z460,(R Z4370 u90 90),Z460,Z460⟩,⟨Z1427,Z5161,Z1427,Z1427⟩,⟨Z2477,Z5832,Z2477,Z2477⟩,⟨Z3264,(R Z6981 u70 70),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z622 15),Z4682,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1765,(R Z5283 u84 84),Z1765,Z1765⟩,⟨(R u100 Z2681 100),(R Z6086 u70 70),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3500,(R (R Z7221 u18 18) u82 82),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3758,(R Z7764 u118 118),(R u65 Z31 65)⟩,⟨Z917,Z4916,Z917,Z917⟩,⟨(R u104 Z2064 104),(R (R (R Z5567 u42 42) u90 90) u106 106),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2983,Z6559,Z2983,Z2983⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4022 u42 42) u106 106),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1304,Z5047,Z1304,Z1304⟩,⟨Z2338,(R (R Z5734 u42 42) u106 106),Z2338,Z2338⟩,⟨(R u127 Z3162 127),(R (R (R Z6759 u18 18) u82 82) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z4486 u42 42) u106 106),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u94 Z1483 94),Z5183,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2527 113),(R (R Z5852 u42 42) u106 106),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3297 127),(R (R Z7027 u70 70) u108 108),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z680,(R Z4751 u84 84),Z680,Z680⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z5308 u84 84),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨Z2764,(R Z6151 u108 108),Z2764,Z2764⟩,⟨Z3561,(R (R Z7253 u18 18) u82 82),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3810,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z980,Z4960,Z980,Z980⟩,⟨(R Z2108 u42 42),Z5603,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3030 63),(R Z6611 u108 108),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4098,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1375,(R Z5069 u84 84),Z1375,Z1375⟩,⟨Z2362,(R (R Z5789 u42 42) u106 106),Z2362,Z2362⟩,⟨(R u94 Z3210 94),(R Z6846 u118 118),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u79 Z556 79),Z4590,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5227 u84 84) u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2547 49),(R Z5934 u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3353,(R (R Z7052 u18 18) u82 82),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z730 15),(R Z4782 u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1906,Z5475,Z1906,Z1906⟩,⟨(R u127 Z2837 127),(R (R Z6195 u18 18) u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3616,(R (R (R Z7278 u18 18) u82 82) u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z146,Z3843,Z146,Z146⟩,⟨(R Z1181 u85 85),Z4989,(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2198,Z5650,Z2198,Z2198⟩,⟨Z3086,(R Z6675 u108 108),Z3086,Z3086⟩⟩,⟨⟨(R u1 Z408 1),(R Z4202 u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1400,Z5125,Z1400,Z1400⟩,⟨(R Z2397 u106 106),Z5811,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3245 63),(R (R (R Z6908 u18 18) u70 70) u82 82),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨Z593,(R (R Z4653 u42 42) u106 106),Z593,Z593⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5254 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2634 113),Z6016,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3417,(R (R (R Z7183 u18 18) u82 82) u108 108),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z751 79),Z4855,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1941,(R Z5510 u90 90),Z1941,Z1941⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R (R Z6226 u18 18) u82 82) u118 118),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3651,(R Z7389 u108 108),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3727,(R Z7685 u118 118),(R u1 Z12 1)⟩,⟨(R u79 Z788 79),Z4892,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 Z2006 104),(R Z5541 u90 90),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2947 113),(R Z6443 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3885,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1259,Z5030,Z1259,Z1259⟩,⟨Z2295,Z5722,Z2295,Z2295⟩,⟨(R Z3123 u108 108),(R Z6728 u70 70),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z471,(R Z4387 u90 90),Z471,Z471⟩,⟨(R (R Z1442 u84 84) u90 90),Z5167,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u104 Z2495 104),(R (R Z5840 u42 42) u106 106),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 Z3268 63),(R (R Z6996 u70 70) u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4714,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1787 u36 36),(R Z5291 u84 84),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u100 Z2690 100),(R (R Z6103 u18 18) u82 82),(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3519,(R (R Z7226 u18 18) u82 82),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3762,(R (R Z7789 u108 108) u118 118),(R u1 Z36 1)⟩,⟨Z940,(R Z4924 u84 84),Z940,Z940⟩,⟨(R u104 (R u100 Z2073 100) 104),(R (R (R Z5571 u42 42) u90 90) u106 106),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨Z2992,Z6571,Z2992,Z2992⟩⟩,⟨⟨Z300,Z4030,Z300,Z300⟩,⟨(R (R Z1313 u18 18) u30 30),Z5054,(R (R Z1313 u18 18) u30 30),(R (R Z1313 u18 18) u30 30)⟩,⟨Z2342,Z5738,Z2342,Z2342⟩,⟨(R u127 Z3166 127),(R (R Z6763 u18 18) u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4522,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u94 Z1529 94),Z5189,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 Z2531 113),Z5859,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3317,(R (R Z7034 u70 70) u118 118),Z3317,Z3317⟩⟩,⟨⟨Z693,Z4764,Z693,Z693⟩,⟨Z1871,(R (R (R Z5424 u42 42) u90 90) u106 106),Z1871,Z1871⟩,⟨(R Z2776 u22 22),(R Z6164 u118 118),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3572,(R (R Z7257 u18 18) u82 82),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3816,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z995 u24 24),(R Z4968 u90 90),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2125,Z5623,Z2125,Z2125⟩,⟨(R u127 Z3045 127),Z6619,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z354,(R Z4121 u84 84),Z354,Z354⟩,⟨Z1387,Z5100,Z1387,Z1387⟩,⟨(R Z2369 u42 42),(R (R Z5796 u42 42) u106 106),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u94 Z3219 94),(R Z6881 u118 118),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨Z569,Z4598,Z569,Z569⟩,⟨Z1606,(R (R Z5231 u84 84) u90 90),Z1606,Z1606⟩,⟨(R u113 Z2575 113),(R (R Z5962 u18 18) u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3372,(R Z7135 u118 118),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z4819 u42 42) u90 90) u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1918,Z5486,Z1918,Z1918⟩,⟨(R u127 Z2847 127),(R (R Z6200 u18 18) u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3620,(R (R (R Z7284 u18 18) u82 82) u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z153,Z3858,Z153,Z153⟩,⟨(R u88 Z1216 88),Z5003,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2215,Z5658,Z2215,Z2215⟩,⟨Z3091,(R Z6688 u108 108),Z3091,Z3091⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4226 u42 42) u84 84) u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1404,Z5140,Z1404,Z1404⟩,⟨Z2401,Z5816,Z2401,Z2401⟩,⟨(R u127 Z3250 127),(R (R (R Z6913 u18 18) u70 70) u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z603,(R (R Z4658 u42 42) u106 106),Z603,Z603⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5261 u42 42) u84 84) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2647,(R Z6032 u70 70),Z2647,Z2647⟩,⟨Z3437,(R (R Z7187 u18 18) u82 82),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z755 79),Z4868,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1945 u40 40),(R Z5520 u90 90),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R (R Z6231 u18 18) u82 82),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3666,(R (R (R Z7481 u85 85) u108 108) u118 118),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3735,Z7742,(R u65 Z20 65)⟩,⟨(R u79 Z794 79),Z4899,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u104 Z2013 104),(R Z5555 u90 90),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u113 Z2956 113),Z6482,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3978,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1282 u90 90),(R (R Z5038 u42 42) u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2316,Z5726,Z2316,Z2316⟩,⟨(R u63 Z3128 63),(R (R Z6748 u18 18) u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4406 u90 90),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5172 u42 42) u106 106),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u49 Z2511 49),(R (R Z5844 u42 42) u106 106),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3272 63),(R Z7001 u70 70),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4734 u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u100 Z1799 100),(R (R (R Z5295 u42 42) u84 84) u106 106),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2707 49),Z6131,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3525,(R (R Z7232 u18 18) u82 82),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3767,(R Z7815 u118 118),(R u1 Z42 1)⟩,⟨Z961,(R (R (R Z4930 u42 42) u84 84) u106 106),Z961,Z961⟩,⟨Z2083,(R Z5580 u90 90),Z2083,Z2083⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z6584 u108 108),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z309 15),Z4046,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1345,(R Z5060 u84 84),Z1345,Z1345⟩,⟨Z2347,Z5744,Z2347,Z2347⟩,⟨Z3194,Z6819,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z531 15),Z4530,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u94 (R u86 Z1540 86) 94),(R Z5214 u84 84),(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R u113 Z2537 113),Z5865,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3321,(R (R Z7040 u18 18) u82 82),Z3321,Z3321⟩⟩,⟨⟨(R u94 Z703 94),(R Z4772 u84 84),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1892,(R (R Z5447 u42 42) u106 106),Z1892,Z1892⟩,⟨Z2806,(R (R (R Z6174 u18 18) u82 82) u85 85),Z2806,Z2806⟩,⟨Z3589,(R (R (R Z7263 u18 18) u82 82) u118 118),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3827,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1048 u22 22),(R Z4975 u90 90),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2133 u106 106),(R (R Z5633 u42 42) u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3056 127),(R Z6655 u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4146,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1392,(R Z5107 u90 90),Z1392,Z1392⟩,⟨Z2378,(R (R Z5800 u42 42) u106 106),Z2378,Z2378⟩,⟨(R u63 Z3233 63),(R Z6891 u70 70),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z580,Z4630,Z580,Z580⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R (R Z5240 u42 42) u84 84) u106 106),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2598 49),Z5981,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3380,(R (R Z7165 u108 108) u118 118),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z743 79),Z4832,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1923,(R (R Z5490 u42 42) u106 106),Z1923,Z1923⟩,⟨Z2855,(R (R Z6212 u18 18) u82 82),Z2855,Z2855⟩,⟨Z3637,(R (R (R Z7288 u18 18) u82 82) u118 118),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3864,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z5007,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R Z2237 u108 108),Z5683,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3099,(R Z6696 u118 118),Z3099,Z3099⟩⟩,⟨⟨(R u65 Z441 65),(R Z4242 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1408,Z5144,Z1408,Z1408⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5820 u42 42) u106 106),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3254 127),(R Z6920 u70 70),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z4662 u42 42) u106 106),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R (R Z1734 u36 36) u42 42),(R Z5265 u84 84),(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨Z2660,(R Z6040 u70 70),Z2660,Z2660⟩,⟨Z3456,(R (R (R Z7193 u18 18) u82 82) u85 85),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4876 u42 42) u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 Z1952 104),(R (R (R Z5525 u42 42) u90 90) u106 106),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z2912,Z6256,Z2912,Z2912⟩,⟨Z3680,Z7648,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3741,Z7747,(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4910,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z2058 104),(R Z5562 u90 90),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z2966,Z6548,Z2966,Z2966⟩⟩,⟨⟨Z258,Z4006,Z258,Z258⟩,⟨Z1287,Z5042,Z1287,Z1287⟩,⟨Z2327,Z5730,Z2327,Z2327⟩,⟨(R u127 Z3151 127),(R (R Z6754 u18 18) u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z506 u90 90),(R (R Z4444 u42 42) u106 106),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R Z1470 u30 30),(R (R Z5176 u42 42) u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2522 49),(R (R Z5848 u42 42) u106 106),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3292 127),(R Z7012 u70 70),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4744 u42 42) u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z5299 u84 84),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u113 Z2738 113),Z6139,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3542,(R (R (R Z7236 u18 18) u82 82) u118 118),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3774,(R Z7845 u108 108),(R u65 Z70 65)⟩,⟨(R Z967 u84 84),(R Z4935 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2102,Z5589,Z2102,Z2102⟩,⟨Z3018,(R Z6595 u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z335 79),Z4078,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1366,(R Z5065 u84 84),Z1366,Z1366⟩,⟨Z2352,Z5749,Z2352,Z2352⟩,⟨(R Z3201 u30 30),(R Z6824 u108 108),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z545 79),Z4542,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5222 u84 84) u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2542 49),Z5872,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3326,(R (R Z7045 u18 18) u82 82),Z3326,Z3326⟩⟩,⟨⟨(R u94 Z713 94),(R (R (R Z4777 u42 42) u84 84) u106 106),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1897,Z5460,Z1897,Z1897⟩,⟨(R u63 Z2815 63),(R (R Z6185 u18 18) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3596,(R (R Z7268 u18 18) u82 82),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3831,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1161 88),Z4980,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2191,(R (R Z5637 u42 42) u106 106),Z2191,Z2191⟩,⟨(R u127 Z3063 127),Z6663,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4170,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1396,(R Z5112 u90 90),Z1396,Z1396⟩,⟨Z2388,Z5804,Z2388,Z2388⟩,⟨(R u63 Z3238 63),(R (R (R Z6901 u18 18) u70 70) u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z587,Z4646,Z587,Z587⟩,⟨(R u88 Z1649 88),(R Z5247 u84 84),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2623 113),Z5999,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3395,(R (R Z7178 u18 18) u82 82),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z747 79),Z4851,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1931,Z5495,Z1931,Z1931⟩,⟨(R Z2880 u40 40),(R (R Z6219 u18 18) u82 82),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3644,(R (R (R Z7292 u18 18) u82 82) u118 118),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3874,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1239,Z5011,Z1239,Z1239⟩,⟨Z2248,(R (R Z5691 u42 42) u106 106),Z2248,Z2248⟩,⟨Z3110,(R (R (R Z6714 u18 18) u70 70) u82 82),Z3110,Z3110⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4341 u42 42) u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1412,Z5157,Z1412,Z1412⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5824,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3259 127),(R (R Z6977 u70 70) u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z617 u108 108),(R (R Z4666 u42 42) u106 106),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u100 Z1750 100),(R (R (R Z5278 u42 42) u84 84) u106 106),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2670 u36 36),(R Z6068 u70 70),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3464,(R (R (R Z7201 u18 18) u82 82) u85 85),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z764 15),Z4882,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1977,(R Z5533 u90 90),Z1977,Z1977⟩,⟨(R u49 Z2927 49),Z6280,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3688,Z7663,Z3688,Z3688⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3721,(R (R Z7680 u108 108) u118 118),(R u1 Z7 1)⟩,⟨(R u79 Z785 79),(R (R Z4887 u42 42) u106 106),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z2001 u40 40),(R Z5538 u90 90),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2940 113),Z6412,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3881,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1248,Z5026,Z1248,Z1248⟩,⟨(R (R Z2264 u36 36) u42 42),Z5719,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R Z3120 u108 108),(R Z6723 u70 70),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z462,(R Z4374 u90 90),Z462,Z462⟩,⟨Z1430,Z5164,Z1430,Z1430⟩,⟨(R Z2478 u40 40),Z5834,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3265 63),(R Z6992 u70 70),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4690,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1783,(R Z5284 u84 84),Z1783,Z1783⟩,⟨Z2684,(R Z6088 u70 70),Z2684,Z2684⟩,⟨Z3505,(R (R (R Z7222 u18 18) u82 82) u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3759,(R Z7766 u118 118),(R u65 Z32 65)⟩,⟨Z922,Z4917,Z922,Z922⟩,⟨(R u104 (R u100 Z2067 100) 104),(R (R (R Z5568 u42 42) u90 90) u106 106),(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨(R Z2986 u42 42),(R Z6563 u118 118),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R Z271 u22 22),(R (R Z4023 u42 42) u106 106),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R (R Z1309 u18 18) u30 30),Z5051,(R (R Z1309 u18 18) u30 30),(R (R Z1309 u18 18) u30 30)⟩,⟨Z2339,(R (R Z5735 u42 42) u106 106),Z2339,Z2339⟩,⟨(R u127 Z3163 127),(R (R Z6760 u18 18) u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z4502,(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨Z1492,Z5186,Z1492,Z1492⟩,⟨(R u113 Z2528 113),Z5853,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3298 127),(R (R (R Z7029 u70 70) u108 108) u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z682,Z4757,Z682,Z682⟩,⟨(R u100 Z1860 100),(R Z5309 u84 84),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2767,(R Z6152 u108 108),Z2767,Z2767⟩,⟨Z3563,(R (R Z7254 u18 18) u82 82),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3811,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z990,Z4962,Z990,Z990⟩,⟨Z2109,Z5606,Z2109,Z2109⟩,⟨(R u63 Z3031 63),(R Z6612 u108 108),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4100,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1376,(R Z5071 u84 84),Z1376,Z1376⟩,⟨Z2363,Z5790,Z2363,Z2363⟩,⟨(R u94 Z3213 94),Z6860,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4593 u42 42) u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R (R Z5228 u42 42) u84 84) u90 90) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2549 49),Z5950,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3355,(R Z7066 u118 118),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z731 15),(R Z4783 u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1911,Z5477,Z1911,Z1911⟩,⟨(R u127 Z2840 127),(R (R Z6196 u18 18) u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3617,(R (R Z7280 u18 18) u82 82),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z147,Z3847,Z147,Z147⟩,⟨(R u88 (R u86 Z1210 86) 88),Z4991,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2203,Z5652,Z2203,Z2203⟩,⟨Z3087,(R Z6676 u108 108),Z3087,Z3087⟩⟩,⟨⟨(R u1 Z414 1),(R Z4210 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1401,Z5127,Z1401,Z1401⟩,⟨Z2398,Z5812,Z2398,Z2398⟩,⟨(R u63 Z3247 63),(R (R (R Z6909 u18 18) u70 70) u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z594,(R (R Z4654 u42 42) u106 106),Z594,Z594⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5257 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2635 113),Z6019,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3418,(R (R Z7184 u18 18) u82 82),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z752 79),Z4856,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1942,(R (R (R Z5514 u42 42) u90 90) u106 106),Z1942,Z1942⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R (R Z6227 u18 18) u82 82) u118 118),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3661,(R Z7433 u85 85),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3729,(R Z7687 u118 118),(R u1 Z15 1)⟩,⟨(R u79 Z789 79),Z4894,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u104 Z2007 104),(R Z5551 u90 90),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2952 113),Z6448,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3886,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1260,Z5032,Z1260,Z1260⟩,⟨Z2300,Z5723,Z2300,Z2300⟩,⟨Z3124,(R (R Z6729 u70 70) u118 118),Z3124,Z3124⟩⟩,⟨⟨Z473,(R Z4390 u90 90),Z473,Z473⟩,⟨(R Z1443 u90 90),Z5168,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R Z2503 u108 108),(R (R Z5841 u42 42) u106 106),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3269 63),(R Z6997 u70 70),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4722,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1788 u36 36),(R (R (R Z5292 u42 42) u84 84) u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2695 u84 84),(R (R Z6104 u18 18) u82 82),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3521,(R (R Z7228 u18 18) u82 82),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3763,(R Z7806 u118 118),(R u1 Z37 1)⟩,⟨Z941,(R Z4925 u84 84),Z941,Z941⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z5572 u90 90),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨Z3002,Z6572,Z3002,Z3002⟩⟩,⟨⟨(R u15 Z302 15),Z4034,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R (R Z1314 u18 18) u30 30),Z5055,(R (R Z1314 u18 18) u30 30),(R (R Z1314 u18 18) u30 30)⟩,⟨Z2343,Z5740,Z2343,Z2343⟩,⟨Z3175,Z6767,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z518 15),Z4523,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u94 (R u86 Z1534 86) 94),(R (R Z5208 u84 84) u90 90),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R u113 Z2533 113),Z5860,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3318,(R (R Z7036 u70 70) u118 118),Z3318,Z3318⟩⟩,⟨⟨(R Z694 u30 30),Z4765,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1873,(R Z5425 u90 90),Z1873,Z1873⟩,⟨(R Z2777 u22 22),Z6168,(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3575,(R (R (R Z7260 u18 18) u82 82) u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3817,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z996 u18 18) u24 24),(R Z4970 u90 90),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨Z2128,(R (R Z5625 u42 42) u106 106),Z2128,Z2128⟩,⟨(R u127 Z3049 127),(R Z6623 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z364,(R Z4123 u84 84),Z364,Z364⟩,⟨Z1388,(R Z5102 u90 90),Z1388,Z1388⟩,⟨(R Z2370 u42 42),(R (R Z5797 u42 42) u106 106),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u94 Z3222 94),(R (R (R Z6884 u18 18) u70 70) u82 82),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨Z574,Z4606,Z574,Z574⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R Z5234 u84 84) u90 90),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R Z5963 u18 18) u82 82),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3373,(R Z7147 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u15 Z739 15),(R Z4820 u90 90),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1919,Z5487,Z1919,Z1919⟩,⟨(R u127 Z2849 127),(R (R Z6202 u18 18) u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3632,(R (R (R (R Z7285 u18 18) u82 82) u108 108) u118 118),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z158,Z3860,Z158,Z158⟩,⟨(R u88 Z1217 88),Z5004,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2231,Z5662,Z2231,Z2231⟩,⟨Z3093,Z6691,Z3093,Z3093⟩⟩,⟨⟨(R u65 Z434 65),(R Z4237 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1405,(R (R Z5141 u42 42) u106 106),Z1405,Z1405⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5817 u42 42) u106 106),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3251 127),(R (R (R Z6914 u18 18) u70 70) u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z605,(R (R Z4659 u42 42) u106 106),Z605,Z605⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5262 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2652,(R (R (R Z6034 u18 18) u70 70) u82 82),Z2652,Z2652⟩,⟨Z3451,(R (R (R Z7189 u18 18) u82 82) u85 85),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4869 u42 42) u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1948 u40 40),(R Z5521 u90 90),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u88 Z2903 88),(R (R Z6232 u18 18) u82 82),(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3668,(R Z7576 u118 118),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3737,(R Z7743 u108 108),(R u65 Z21 65)⟩,⟨Z810,Z4900,Z810,Z810⟩,⟨Z2015,(R Z5556 u90 90),Z2015,Z2015⟩,⟨(R u113 Z2958 113),Z6492,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),(R Z3994 u90 90),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R Z1283 u90 90),(R (R Z5039 u42 42) u106 106),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2318,Z5727,Z2318,Z2318⟩,⟨(R u63 Z3137 63),(R (R (R Z6749 u18 18) u82 82) u85 85),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4410 u90 90),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1447,(R (R Z5173 u42 42) u106 106),Z1447,Z1447⟩,⟨(R u49 Z2514 49),(R (R Z5845 u42 42) u106 106),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3273 63),(R (R Z7007 u70 70) u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4737 u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u100 Z1800 100),(R (R (R Z5296 u42 42) u84 84) u106 106),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2712 49),Z6132,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3536,(R (R (R Z7233 u18 18) u82 82) u108 108),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3769,(R Z7817 u118 118),(R u1 Z44 1)⟩,⟨(R Z964 u84 84),(R Z4931 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2095,(R Z5581 u90 90),Z2095,Z2095⟩,⟨(R (R Z3015 u90 90) u106 106),Z6587,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z320 15),Z4050,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1351,(R Z5061 u84 84),Z1351,Z1351⟩,⟨Z2348,Z5745,Z2348,Z2348⟩,⟨Z3198,Z6820,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z539 79),Z4534,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u94 (R u86 Z1541 86) 94),(R (R (R Z5215 u42 42) u84 84) u106 106),(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R u113 Z2538 113),Z5869,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3323,(R (R Z7041 u18 18) u82 82),Z3323,Z3323⟩⟩,⟨⟨Z704,(R Z4773 u84 84),Z704,Z704⟩,⟨Z1893,Z5455,Z1893,Z1893⟩,⟨(R u63 Z2808 63),(R (R (R Z6176 u18 18) u82 82) u85 85),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3591,(R (R Z7264 u18 18) u82 82),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3828,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1129,(R Z4976 u90 90),Z1129,Z1129⟩,⟨(R Z2134 u106 106),(R (R Z5634 u42 42) u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3057 127),(R Z6656 u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4158,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1393,(R (R (R Z5108 u42 42) u90 90) u106 106),Z1393,Z1393⟩,⟨Z2382,(R (R Z5801 u42 42) u106 106),Z2382,Z2382⟩,⟨(R u63 Z3234 63),(R Z6893 u70 70),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z581,Z4634,Z581,Z581⟩,⟨(R u94 (R u88 Z1643 88) 94),(R Z5243 u84 84),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u49 Z2610 49),Z5982,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3392,(R (R (R Z7173 u18 18) u82 82) u85 85),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z744 79),Z4836,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1924,(R (R Z5491 u42 42) u106 106),Z1924,Z1924⟩,⟨Z2859,(R (R (R Z6214 u18 18) u82 82) u108 108),Z2859,Z2859⟩,⟨Z3639,(R (R Z7289 u18 18) u82 82),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3866,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5008,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2238 u108 108),(R (R Z5688 u42 42) u106 106),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3101,Z6700,Z3101,Z3101⟩⟩,⟨⟨(R u65 Z446 65),(R Z4249 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1409,Z5145,Z1409,Z1409⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5821 u42 42) u106 106),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3255 127),(R Z6929 u70 70),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4663 u42 42) u106 106),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R Z1735 u36 36),(R Z5266 u84 84),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2662,(R Z6056 u70 70),Z2662,Z2662⟩,⟨Z3458,(R (R (R (R Z7197 u18 18) u82 82) u85 85) u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z761 15),Z4877,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1955,(R Z5527 u90 90),Z1955,Z1955⟩,⟨(R u49 Z2920 49),Z6264,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3682,(R Z7650 u118 118),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3745,(R Z7757 u118 118),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4912,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R u100 Z2061 100) 104),(R Z5563 u90 90),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨Z2972,(R Z6552 u108 108),Z2972,Z2972⟩⟩,⟨⟨Z260,Z4007,Z260,Z260⟩,⟨Z1291,Z5043,Z1291,Z1291⟩,⟨Z2328,Z5731,Z2328,Z2328⟩,⟨(R u127 Z3152 127),(R (R Z6755 u18 18) u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z507 u106 106),Z4454,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R Z1471 u30 30),(R (R Z5177 u42 42) u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2524 49),(R (R Z5849 u42 42) u106 106),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3293 127),(R (R Z7014 u70 70) u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z669,Z4745,Z669,Z669⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5302 u84 84),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u113 Z2743 113),Z6140,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3543,(R (R Z7237 u18 18) u82 82),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3793,(R (R Z7848 u108 108) u118 118),(R (R Z87 u70 70) u82 82)⟩,⟨Z969,(R Z4936 u84 84),Z969,Z969⟩,⟨(R Z2104 u42 42),(R (R Z5591 u42 42) u106 106),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3019 63),(R Z6596 u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4086,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1369,(R (R (R Z5066 u42 42) u84 84) u106 106),Z1369,Z1369⟩,⟨Z2356,Z5750,Z2356,Z2356⟩,⟨(R Z3202 u30 30),Z6825,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u79 Z550 79),Z4543,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5223 u84 84) u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2543 49),(R (R Z5886 u18 18) u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3327,(R (R (R Z7048 u18 18) u82 82) u108 108),Z3327,Z3327⟩⟩,⟨⟨(R u94 Z716 94),(R Z4779 u84 84),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1899,Z5463,Z1899,Z1899⟩,⟨(R u63 Z2824 63),(R (R Z6186 u18 18) u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3613,(R (R Z7269 u18 18) u82 82),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3832,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1162 88),Z4982,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2192,Z5643,Z2192,Z2192⟩,⟨Z3071,(R Z6667 u118 118),Z3071,Z3071⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4178,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1397,(R Z5114 u90 90),Z1397,Z1397⟩,⟨Z2390,Z5805,Z2390,Z2390⟩,⟨(R u63 Z3239 63),(R (R (R Z6904 u18 18) u70 70) u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z588,(R (R Z4649 u42 42) u106 106),Z588,Z588⟩,⟨Z1659,(R Z5249 u84 84),Z1659,Z1659⟩,⟨(R u113 Z2624 113),Z6007,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3397,(R (R Z7179 u18 18) u82 82),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4852 u42 42) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1932,Z5497,Z1932,Z1932⟩,⟨(R Z2881 u24 24),(R (R Z6220 u18 18) u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3645,(R Z7294 u85 85),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3875,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1241,Z5021,Z1241,Z1241⟩,⟨Z2249,(R (R Z5692 u42 42) u106 106),Z2249,Z2249⟩,⟨Z3112,(R Z6715 u70 70),Z3112,Z3112⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4342 u42 42) u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1413,(R (R Z5158 u42 42) u106 106),Z1413,Z1413⟩,⟨Z2454,Z5828,Z2454,Z2454⟩,⟨(R u127 Z3260 127),(R Z6978 u70 70),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z618,(R (R Z4668 u42 42) u106 106),Z618,Z618⟩,⟨(R u100 Z1751 100),(R Z5279 u84 84),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R Z2671 u36 36),(R Z6072 u70 70),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3465,(R (R Z7215 u18 18) u82 82),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4883 u42 42) u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1989,(R Z5534 u90 90),Z1989,Z1989⟩,⟨(R u49 Z2929 49),Z6284,(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3697,(R Z7665 u118 118),Z3697,Z3697⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32072 ok32072)
