import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s31004 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244331) (lf 990907372917112888) (lf 57349)) (node (lf 4362346525) (lf 9297861658262689251352) (lf 4362346525) (lf 4362346525)) (node (lf 128106595147913) (lf 9150593986731289870426) (lf 128106595147913) (lf 128106595147913)) (node (lf 16712016073) (lf 7231790284410349322248) (lf 16712016073) (lf 16712016073))) (node (node (lf 110511187370119) (lf 3440993) (lf 110511187370119) (lf 110511187370119)) (node (lf 25841409253391) (lf 123155772080156) (lf 25841409253391) (lf 25841409253391)) (node (lf 1843345) (lf 1098955282677751820) (lf 1843345) (lf 1843345)) (node (lf 1990771) (lf 846753699786588172) (lf 1990771) (lf 1990771))) (node (node (lf 1187977) (lf 1116999920173121560) (lf 1187977) (lf 1187977)) (node (lf 65424633159703) (lf 131953878499386) (lf 65424633159703) (lf 65424633159703)) (node (lf 991257) (lf 105014500982822) (lf 991257) (lf 991257)) (node (lf 8389615707) (lf 9002920916466635718676) (lf 8389615707) (lf 8389615707))) (node (node (lf 3959660571) (lf 1008923975214694486) (lf 3959660571) (lf 3959660571)) (node (lf 532543) (lf 963883575726948404) (lf 532543) (lf 532543)) (node (lf 1892581) (lf 909834889686761540) (lf 1892581) (lf 1892581)) (node (lf 2105473) (lf 846770192461004842) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1204363) (lf 3359035) (lf 8560199080687033729084) (lf 1204363)) (node (lf 15100813457) (lf 927825091356950552) (lf 15100813457) (lf 15100813457)) (node (lf 13893197963) (lf 860290892048072712) (lf 13893197963) (lf 13893197963)) (node (lf 9224444023324234301610) (lf 8560090965708674318344) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10403029131) (lf 3244397) (lf 10403029131) (lf 10403029131)) (node (lf 1581201) (lf 7379535384781250838556) (lf 1581201) (lf 1581201)) (node (lf 761939) (lf 882786897200971796) (lf 761939) (lf 761939)) (node (lf 2007157) (lf 8560199054298754662412) (lf 2007157) (lf 2007157))) (node (node (lf 1220629) (lf 13423108168) (lf 1220629) (lf 1220629)) (node (lf 66524816023607) (lf 136352864600136) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956933029675162) (lf 105014769418282) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727732019293) (lf 990889780730806308) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 18143888187405) (lf 6715299469142098378768) (lf 18143888187405) (lf 18143888187405)) (node (lf 17248559265) (lf 9150512902146787754038) (lf 17248559265) (lf 17248559265)) (node (lf 7852597349) (lf 1099000917779185732) (lf 7852597349) (lf 7852597349)) (node (lf 17249018049) (lf 8560280135584721895466) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 9463472261) (lf 3293509) (lf 8117513256112264724548) (lf 9463472261)) (node (lf 1368103) (lf 7896071238244798824472) (lf 1368103) (lf 1368103)) (node (lf 1613965) (lf 1062972116733624328) (lf 1613965) (lf 1613965)) (node (lf 7584210991) (lf 9002857859474782650376) (lf 7584210991) (lf 7584210991))) (node (node (lf 10537246859) (lf 3219847) (lf 10537246859) (lf 10537246859)) (node (lf 837769598262853778) (lf 9298167905236374257692) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 7852499013) (lf 1062930883168428052) (lf 7852499013) (lf 7852499013)) (node (lf 8121147447) (lf 7453250299084138692628) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237015) (lf 109955995164724) (lf 1237015) (lf 1237015)) (node (lf 103916399648923) (lf 131956428636256) (lf 103916399648923) (lf 103916399648923)) (node (lf 139103322218715) (lf 1044940128856637490) (lf 139103322218715) (lf 139103322218715)) (node (lf 139104664527069) (lf 1062952873400696868) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 121508719763613) (lf 117657408552976) (lf 121508719763613) (lf 121508719763613)) (node (lf 56630151028807) (lf 9150485886046581620800) (lf 56630151028807) (lf 56630151028807)) (node (lf 7047274567) (lf 1044946171204460618) (lf 7047274567) (lf 7047274567)) (node (lf 3326217) (lf 8707709977384637136946) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208351879) (lf 3539279) (lf 9003002015344788996178) (lf 11208351879)) (node (lf 1400875) (lf 8265123213309972791320) (lf 1400875) (lf 1400875)) (node (lf 13893165199) (lf 1004410478438940684) (lf 13893165199) (lf 13893165199)) (node (lf 1657386792662171752) (lf 666609713080860684) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 7600842263877932630150) (lf 878287699444989976) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 33538930286613) (lf 14362001460) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076798001593970114710) (lf 108864469516324) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121131113) (lf 1098959680723943444) (lf 8121131113) (lf 8121131113))) (node (node (lf 1253401) (lf 1008913531800387648) (lf 1253401) (lf 1253401)) (node (lf 35738221977629) (lf 1080963973643681844) (lf 35738221977629) (lf 35738221977629)) (node (lf 1827035) (lf 127556167467064) (lf 1827035) (lf 1827035)) (node (lf 115457138689183988937637950) (lf 6936777503711955402790) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1319067) (lf 8265042144118633463824) (lf 1319067) (lf 1319067)) (node (lf 8486466157489704943750) (lf 8265105225299742343240) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642341) (lf 1062977068226936936) (lf 66528037642341) (lf 66528037642341)) (node (lf 3408159) (lf 990895278289027128) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 90119) (lf 3440943) (lf 1098999263142838328) (lf 90119)) (node (lf 6509830169) (lf 102264782405656) (lf 6509830169) (lf 6509830169)) (node (lf 15638012041) (lf 860264503768612872) (lf 15638012041) (lf 15638012041)) (node (lf 7315742763) (lf 846751500763168776) (lf 7315742763) (lf 7315742763))) (node (node (lf 13490004101) (lf 3539297) (lf 13490004101) (lf 13490004101)) (node (lf 11745452199) (lf 819740897712701468) (lf 11745452199) (lf 11745452199)) (node (lf 6107619411) (lf 122605478903828) (lf 6107619411) (lf 6107619411)) (node (lf 7986896947) (lf 1044912086343680012) (lf 7986896947) (lf 7986896947))) (node (node (lf 3422724115) (lf 900827138327379996) (lf 3422724115) (lf 3422724115)) (node (lf 135801968418983) (lf 113262583201856) (lf 135801968418983) (lf 135801968418983)) (node (lf 8120770585) (lf 891817740720455718) (lf 8120770585) (lf 8120770585)) (node (lf 8255135803) (lf 9003001981259928535060) (lf 8255135803) (lf 8255135803))) (node (node (lf 6107389979) (lf 1135024766928781398) (lf 6107389979) (lf 6107389979)) (node (lf 1581247) (lf 1008923970718318644) (lf 1581247) (lf 1581247)) (node (lf 1876131) (lf 945863680263340100) (lf 1876131) (lf 1876131)) (node (lf 8658034801) (lf 1044928579018096682) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1597587) (lf 3277117) (lf 8707809062073997606972) (lf 1597587)) (node (lf 303139) (lf 1116976278525083672) (lf 303139) (lf 303139)) (node (lf 129207314800843) (lf 891817738707189768) (lf 129207314800843) (lf 129207314800843)) (node (lf 1639371844329750628) (lf 891787497708126216) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 13624270987) (lf 3375473) (lf 13624270987) (lf 13624270987)) (node (lf 131954281660560) (lf 7379562406379015110684) (lf 131954281660560) (lf 131954281660560)) (node (lf 6241804357) (lf 909808494965243924) (lf 6241804357) (lf 6241804357)) (node (lf 8389566517) (lf 9003074034455920082956) (lf 8389566517) (lf 8389566517))) (node (node (lf 3556974613) (lf 14362632278) (lf 3556974613) (lf 3556974613)) (node (lf 66524279119897) (lf 131955220676686) (lf 66524279119897) (lf 66524279119897)) (node (lf 6510321755) (lf 909832139498405930) (lf 6510321755) (lf 6510321755)) (node (lf 114852675792889672658288700) (lf 108856349229092) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51131384569869) (lf 8264825971336519286800) (lf 51131384569869) (lf 51131384569869)) (node (lf 614467) (lf 9150666024534118629430) (lf 614467) (lf 614467)) (node (lf 7315693637) (lf 990900776048754758) (lf 7315693637) (lf 7315693637)) (node (lf 3187075) (lf 882803388063350834) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221601413) (lf 3227975) (lf 9003002007648207601732) (lf 13221601413)) (node (lf 10847144912192639614982) (lf 9150449835259330035736) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15906611397) (lf 666609717040283660) (lf 15906611397) (lf 15906611397)) (node (lf 16175194347) (lf 8560172030501967134728) (lf 16175194347) (lf 16175194347))) (node (node (lf 702640716170477700) (lf 3539325) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 8929061901273685835922) (lf 105564793733166) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12544308438262308438036) (lf 105014500835364) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 16712130803) (lf 7231925398996240449556) (lf 16712130803) (lf 16712130803))) (node (node (lf 3691175955) (lf 138551552344116) (lf 3691175955) (lf 3691175955)) (node (lf 7010609527555859234970) (lf 138554572243056) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 139103053766813) (lf 105015977410616) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445872513900345131228) (lf 1044942872669356068) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 121508719730829) (lf 136349106503696) (lf 121508719730829) (lf 121508719730829)) (node (lf 98531217821732469624815622) (lf 8265105220901695832128) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040927463) (lf 990907379560972370) (lf 16040927463) (lf 16040927463)) (node (lf 3293453) (lf 9002893911361545863218) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13356032135) (lf 3178841) (lf 9003074078436385194076) (lf 13356032135)) (node (lf 10994736874783047434250) (lf 9298167903037351002136) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1695945) (lf 909832137485139980) (lf 1695945) (lf 1695945)) (node (lf 132507192107241) (lf 8559955859918876213260) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1224988445433233416) (lf 13087473688) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 64325255864341) (lf 16643981364) (lf 64325255864341) (lf 64325255864341)) (node (lf 712729) (lf 122609640030244) (lf 712729) (lf 712729)) (node (lf 113643749955258445950943288) (lf 8117414150532183326740) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 3825410069) (lf 963880284506996808) (lf 3825410069) (lf 3825410069)) (node (lf 11658900736126696767516) (lf 1135009369000722484) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 8657838173) (lf 134153237332024) (lf 8657838173) (lf 8657838173)) (node (lf 2105567) (lf 882796790993584166) (lf 2105567) (lf 2105567))) (node (node (lf 1826977) (lf 9150566924451595370512) (lf 1826977) (lf 1826977)) (node (lf 40136939708425) (lf 9150593976835685220424) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282196222757368004680) (lf 1099008059235991647) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3178789) (lf 891820483057057848) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1106053) (lf 3162419) (lf 7305793462074738245692) (lf 1106053)) (node (lf 10805813401) (lf 119856968712216) (lf 10805813401) (lf 10805813401)) (node (lf 50033081278475) (lf 1004384089891045384) (lf 50033081278475) (lf 50033081278475)) (node (lf 16846266603) (lf 1098953083654012936) (lf 16846266603) (lf 16846266603))) (node (node (lf 7379382255801213173892) (lf 3309923) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16040452263) (lf 927827290380206108) (lf 16040452263) (lf 16040452263)) (node (lf 102158438020456222074355730) (lf 1004396185324437524) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846332147) (lf 8117414146134136815628) (lf 16846332147) (lf 16846332147))) (node (node (lf 10403094675) (lf 11678277678) (lf 10403094675) (lf 10403094675)) (node (lf 1107989974220161190) (lf 131954281152576) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 67626206978123) (lf 990896932522786854) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980598971) (lf 91263223513124) (lf 16980598971) (lf 16980598971))) (node (node (lf 14698127515) (lf 1080987068958376032) (lf 14698127515) (lf 14698127515)) (node (lf 1581121) (lf 7600923349557583544374) (lf 1581121) (lf 1581121)) (node (lf 1892515) (lf 1004423676336767044) (lf 1892515) (lf 1892515)) (node (lf 8657969217) (lf 7453367404769078444074) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 2483101701) (lf 3440961) (lf 9003002003250161090620) (lf 2483101701)) (node (lf 1368227) (lf 7600878297068635340824) (lf 1368227) (lf 1368227)) (node (lf 1941707) (lf 945860934235734024) (lf 1941707) (lf 1941707)) (node (lf 139104396091627) (lf 1062924286098341896) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1155085) (lf 3482023) (lf 1155085) (lf 1155085)) (node (lf 32439284424723) (lf 7600959364060951412764) (lf 32439284424723) (lf 32439284424723)) (node (lf 5570600981) (lf 1004418175557320724) (lf 5570600981) (lf 5570600981)) (node (lf 1135043461982863588) (lf 882786895388770324) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 86321931657363) (lf 15033983072) (lf 86321931657363) (lf 86321931657363)) (node (lf 11511308769138242404376) (lf 123159664394326) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 6241869853) (lf 105015306289202) (lf 6241869853) (lf 6241869853)) (node (lf 139105067245757) (lf 129749620293668) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 86322065875085) (lf 7084252365015470014480) (lf 86322065875085) (lf 86322065875085)) (node (lf 1663171) (lf 9150449853951027707962) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 1062972120894373958) (lf 6778560549) (lf 6778560549)) (node (lf 3285391) (lf 1044932977064607794) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1543577607) (lf 3195211) (lf 8560280150977884684358) (lf 1543577607)) (node (lf 15503646887) (lf 8043681219631762702360) (lf 15503646887) (lf 15503646887)) (node (lf 1062970471896088716) (lf 1004393985764278284) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16040943791) (lf 8560181037701221892104) (lf 16040943791) (lf 16040943791))) (node (node (lf 5301985295) (lf 3506559) (lf 5301985295) (lf 5301985295)) (node (lf 64325255864371) (lf 123156980039726) (lf 64325255864371) (lf 64325255864371)) (node (lf 5839052823) (lf 122607492284452) (lf 5839052823) (lf 5839052823)) (node (lf 16577880279) (lf 9002812830075578630164) (lf 16577880279) (lf 16577880279))) (node (node (lf 12282175639) (lf 1116999922186387510) (lf 12282175639) (lf 12282175639)) (node (lf 9224227823600260169882) (lf 8265042160611307880494) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16980353181) (lf 107758515421240) (lf 16980353181) (lf 16980353181)) (node (lf 9335178535360133824700) (lf 1098987168514752548) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8117414157133615939724) (lf 900799095143563280) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 127008023060679) (lf 9298167925027583557696) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911047) (lf 1062972121699680338) (lf 16040911047) (lf 16040911047)) (node (lf 3490065) (lf 9002920932959310135346) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9739988966106397196292) (lf 3490139) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 129204361715851) (lf 10469408796) (lf 129204361715851) (lf 129204361715851)) (node (lf 15101190345) (lf 1004418175020449804) (lf 15101190345) (lf 15101190345)) (node (lf 16175177961) (lf 882782497342259212) (lf 16175177961) (lf 16175177961))) (node (node (lf 9731956877) (lf 900827138058944536) (lf 9731956877) (lf 9731956877)) (node (lf 64324987297813) (lf 109963377180726) (lf 64324987297813) (lf 64324987297813)) (node (lf 8120885321) (lf 127556167467044) (lf 8120885321) (lf 8120885321)) (node (lf 1153058410315284712) (lf 7305793440084505690132) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 88520954912905) (lf 1080973872671359048) (lf 88520954912905) (lf 88520954912905)) (node (lf 139100906021021) (lf 1080969471201902644) (lf 139100906021021) (lf 139100906021021)) (node (lf 1153045214564941984) (lf 909830485197799484) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2056415) (lf 8117414160427787976742) (lf 2056415) (lf 2056415))) (node (node (lf 1826971) (lf 85772107743256) (lf 1826971) (lf 1826971)) (node (lf 7047028805) (lf 8265105228598277226574) (lf 7047028805) (lf 7047028805)) (node (lf 16712016103) (lf 630578718380752904) (lf 16712016103) (lf 16712016103)) (node (lf 3309861) (lf 1044942872669356088) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1597573) (lf 3506487) (lf 8707746011679214305340) (lf 1597573)) (node (lf 10805780625) (lf 138548666662936) (lf 10805780625) (lf 10805780625)) (node (lf 12175328519691862294538) (lf 860280996443275272) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040943787) (lf 801715504221143048) (lf 16040943787) (lf 16040943787))) (node (node (lf 5033271307) (lf 3228009) (lf 5033271307) (lf 5033271307)) (node (lf 8781505959233624260750) (lf 1134992876326256668) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 981902380672499858) (lf 860290892853379092) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577880243) (lf 8560172032700990390284) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161207443) (lf 12483584058) (lf 14161207443) (lf 14161207443)) (node (lf 35737953558581) (lf 117661166649416) (lf 35737953558581) (lf 35737953558581)) (node (lf 138003542139091) (lf 1062972118746890278) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846250171) (lf 909820588183601188) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698111115) (lf 1135043458626453624) (lf 14698111115) (lf 14698111115)) (node (lf 11806492703664705601568) (lf 9150449851752004452406) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1990851) (lf 1062957271447494724) (lf 1990851) (lf 1990851)) (node (lf 17249050849) (lf 8117477213021594533930) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4630618117) (lf 3547567) (lf 8117459212916736180292) (lf 4630618117)) (node (lf 1315106070263537698) (lf 9150404799263056248856) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 15906611403) (lf 1004423672310235144) (lf 15906611403) (lf 15906611403)) (node (lf 16980484325) (lf 7453331357280361742344) (lf 16980484325) (lf 16980484325))) (node (node (lf 1206980094371930122) (lf 3424633) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 102816619585683) (lf 7896134290838605381660) (lf 102816619585683) (lf 102816619585683)) (node (lf 761877) (lf 1044940126843371540) (lf 761877) (lf 761877)) (node (lf 138555110105316) (lf 6567788569145960087572) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 85772108734610) (lf 1008913530592428078) (lf 85772108734610) (lf 85772108734610)) (node (lf 67623924949035) (lf 123159932829786) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725987057693) (lf 882810542271004722) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224719069) (lf 909830483788398628) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 88521223348365) (lf 9664102416) (lf 88521223348365) (lf 88521223348365)) (node (lf 13490495621) (lf 8265105217603160948794) (lf 13490495621) (lf 13490495621)) (node (lf 16443613413) (lf 1004418179181199434) (lf 16443613413) (lf 16443613413)) (node (lf 3178761) (lf 7305757427780161077298) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9597689991) (lf 3342667) (lf 8560280153176907939914) (lf 9597689991)) (node (lf 1908903) (lf 8043708241229526974488) (lf 1908903) (lf 1908903)) (node (lf 13893198023) (lf 122604942196748) (lf 13893198023) (lf 13893198023)) (node (lf 8855513644349823500462) (lf 8560280116893024223240) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892706443) (lf 89619861766160) (lf 13892706443) (lf 13892706443)) (node (lf 29140480991253) (lf 12482723892) (lf 29140480991253) (lf 29140480991253)) (node (lf 1108007568553951430) (lf 122608163455012) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577650871) (lf 945837291111645204) (lf 16577650871) (lf 16577650871))) (node (node (lf 12282159239) (lf 927847087293972544) (lf 12282159239) (lf 12282159239)) (node (lf 68723839311931) (lf 900819985864507444) (lf 68723839311931) (lf 68723839311931)) (node (lf 778331) (lf 122609103093816) (lf 778331) (lf 778331)) (node (lf 1007727) (lf 1062977062656868388) (lf 1007727) (lf 1007727))) (node (node (lf 270351) (lf 8265006115321614434320) (lf 270351) (lf 270351)) (node (lf 8486466157489772093634) (lf 8043708267617806041160) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15503777959) (lf 1062970465587028060) (lf 15503777959) (lf 15503777959)) (node (lf 3473693) (lf 882808885621522488) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9740205143287027277828) (lf 3342685) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1053937981793255562) (lf 109961632350236) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1843401) (lf 1044940126306500620) (lf 1843401) (lf 1843401)) (node (lf 1974509) (lf 6936777489418304241676) (lf 1974509) (lf 1974509))) (node (node (lf 9731940489) (lf 981891931351760920) (lf 9731940489) (lf 9731940489)) (node (lf 31339772698647) (lf 136351656640566) (lf 31339772698647) (lf 31339772698647)) (node (lf 991329) (lf 134153237332004) (lf 991329) (lf 991329)) (node (lf 140754200461544) (lf 8707745989688981749780) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 84122707067016) (lf 963883583041880142) (lf 84122707067016) (lf 84122707067016)) (node (lf 1135012671898730652) (lf 963880277192015924) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 942183) (lf 1099000917242314812) (lf 942183) (lf 942183)) (node (lf 2023615) (lf 801734195918815274) (lf 2023615) (lf 2023615))) (node (node (lf 8191210140627507527822) (lf 7379400274593406222360) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 13490512069) (lf 9298167932724164952142) (lf 13490512069) (lf 13490512069)) (node (lf 16712016101) (lf 666607514057605128) (lf 16712016101) (lf 16712016101)) (node (lf 3309863) (lf 1098987168514752568) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 90117) (lf 3309867) (lf 1098993765584617528) (lf 90117)) (node (lf 6509830173) (lf 95667712540696) (lf 6509830173) (lf 6509830173)) (node (lf 15638012101) (lf 9150666047623862812768) (lf 15638012101) (lf 15638012101)) (node (lf 9150666052579048063176) (lf 9002677715489687502856) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 13490004103) (lf 3473761) (lf 13490004103) (lf 13490004103)) (node (lf 61026049810471) (lf 131951865233436) (lf 61026049810471) (lf 61026049810471)) (node (lf 16175079625) (lf 1099000914021089292) (lf 16175079625) (lf 16175079625)) (node (lf 7986913395) (lf 882782497342423052) (lf 7986913395) (lf 7986913395))) (node (node (lf 1319057) (lf 1135014318682636312) (lf 1319057) (lf 1319057)) (node (lf 93696104730989123407855638) (lf 136351925076026) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120967241) (lf 882810541465698342) (lf 8120967241) (lf 8120967241)) (node (lf 8389615675) (lf 8117513229723985657876) (lf 8389615675) (lf 8389615675))) (node (node (lf 6107144219) (lf 1008923977362178134) (lf 6107144219) (lf 6107144219)) (node (lf 516155) (lf 981897974504865844) (lf 516155) (lf 516155)) (node (lf 1925349) (lf 909834883244310596) (lf 1925349) (lf 1925349)) (node (lf 8658067569) (lf 882798990016839722) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1335435) (lf 3391803) (lf 9002920938456868274236) (lf 1335435)) (node (lf 15101075617) (lf 963853888912785432) (lf 15101075617) (lf 15101075617)) (node (lf 15772377291) (lf 882810539452432392) (lf 15772377291) (lf 15772377291)) (node (lf 1941613) (lf 9002812823478508863496) (lf 1941613) (lf 1941613))) (node (node (lf 11476770955) (lf 3309933) (lf 11476770955) (lf 11476770955)) (node (lf 1974465) (lf 8264979100320919928860) (lf 1974465) (lf 1974465)) (node (lf 680005) (lf 1004410478975811604) (lf 680005) (lf 680005)) (node (lf 8389599349) (lf 9003001976861882023948) (lf 8389599349) (lf 8389599349))) (node (node (lf 1946329107) (lf 13422362691) (lf 1946329107) (lf 1946329107)) (node (lf 66524279136281) (lf 138551887888456) (lf 66524279136281) (lf 66524279136281)) (node (lf 9224371956933029609626) (lf 882810541734133802) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727329366109) (lf 1098976173398310948) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 33537050976269) (lf 7084234350616960499728) (lf 33537050976269) (lf 33537050976269)) (node (lf 1153027620231151776) (lf 9150548930943806783542) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7047258181) (lf 909835989198389318) (lf 7047258181) (lf 7047258181)) (node (lf 17248821441) (lf 8707908131370195288106) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 10000343173) (lf 3342661) (lf 8707809066472044118084) (lf 10000343173)) (node (lf 30239724199943) (lf 8043645190834743672856) (lf 30239724199943) (lf 30239724199943)) (node (lf 1941725) (lf 1098983321566609416) (lf 1941725) (lf 1941725)) (node (lf 7449960495) (lf 7305793433487435923464) (lf 7449960495) (lf 7449960495))) (node (node (lf 86321394720901) (lf 3391869) (lf 86321394720901) (lf 86321394720901)) (node (lf 1089973376620322978) (lf 9298275991627431346204) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 6241689621) (lf 1062972117538930708) (lf 6241689621) (lf 6241689621)) (node (lf 7986896983) (lf 8560054943508725055508) (lf 7986896983) (lf 7986896983))) (node (node (lf 1677910035) (lf 117660831105076) (lf 1677910035) (lf 1677910035)) (node (lf 138001394393267) (lf 136354475212896) (lf 138001394393267) (lf 138001394393267)) (node (lf 123709890977949) (lf 1062972119552196658) (lf 123709890977949) (lf 123709890977949)) (node (lf 139104664527037) (lf 1098981670956531748) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 103914386137229) (lf 119856431841296) (lf 103914386137229) (lf 103914386137229)) (node (lf 43435608825863) (lf 9298059838636526469184) (lf 43435608825863) (lf 43435608825863)) (node (lf 7047274535) (lf 1062960569982378058) (lf 7047274535) (lf 7047274535)) (node (lf 3178765) (lf 9002857882564526833714) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13355835527) (lf 3227987) (lf 9003074072938827055186) (lf 13355835527)) (node (lf 58827831894059) (lf 8855419023669752184856) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040714383) (lf 891817738975625228) (lf 16040714383) (lf 16040714383)) (node (lf 1657395039200723052) (lf 666609714423037964) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1187857) (lf 10200834072) (lf 1187857) (lf 1187857)) (node (lf 64325524332597) (lf 14630469684) (lf 64325524332597) (lf 64325524332597)) (node (lf 794711) (lf 122608834625572) (lf 794711) (lf 794711)) (node (lf 66528306077753) (lf 7231970434992514236436) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 13745439023113) (lf 1116998271643877440) (lf 13745439023113) (lf 13745439023113)) (node (lf 68723839311925) (lf 1116992771199516724) (lf 68723839311925) (lf 68723839311925)) (node (lf 1827031) (lf 127558314950712) (lf 1827031) (lf 1827031)) (node (lf 2105595) (lf 7231925408891845099558) (lf 2105595) (lf 2105595))) (node (node (lf 1319063) (lf 9150485859658302554128) (lf 1319063) (lf 1319063)) (node (lf 1646665) (lf 9150548940839411433544) (lf 1646665) (lf 1646665)) (node (lf 66528037642313) (lf 1099005865245966440) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473695) (lf 1044938474622779448) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 155655) (lf 3457327) (lf 1062977062656868408) (lf 155655)) (node (lf 4362346513) (lf 105563317338136) (lf 4362346513) (lf 4362346513)) (node (lf 1044945627757707400) (lf 630578720997998600) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8255266891) (lf 882780298319003656) (lf 8255266891) (lf 8255266891))) (node (node (lf 10268844169) (lf 3162467) (lf 10268844169) (lf 10268844169)) (node (lf 11745452175) (lf 837755296490618908) (lf 11745452175) (lf 11745452175)) (node (lf 7718264915) (lf 860278798225293332) (lf 7718264915) (lf 7718264915)) (node (lf 8255332403) (lf 1098955282677432332) (lf 8255332403) (lf 8255332403))) (node (node (lf 5570207763) (lf 963877533110681628) (lf 5570207763) (lf 5570207763)) (node (lf 135801968418967) (lf 117660629778496) (lf 135801968418967) (lf 135801968418967)) (node (lf 12691900407449786056728) (lf 909818390569893926) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 16980599027) (lf 8707908119275567382548) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537361555) (lf 1008926176385433690) (lf 10537361555) (lf 10537361555)) (node (lf 1564859) (lf 1135024762163740724) (lf 1564859) (lf 1564859)) (node (lf 1925351) (lf 1004418178778546244) (lf 1925351) (lf 1925351)) (node (lf 8658034785) (lf 7453331375972059414570) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 9002956967253887303740) (lf 7158066364012550996100)) (node (lf 319523) (lf 1134990677303001112) (lf 319523) (lf 319523)) (node (lf 8634058124478159274122) (lf 1004411577682149384) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1639378441600868458) (lf 909801896486043656) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 11476885643) (lf 3408241) (lf 11476885643) (lf 11476885643)) (node (lf 1466419) (lf 8265006121918684200988) (lf 1466419) (lf 1466419)) (node (lf 7852499027) (lf 1004413777510744084) (lf 7852499027) (lf 7852499027)) (node (lf 139104933028083) (lf 801722100888141844) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1946329093) (lf 14362894422) (lf 1946329093) (lf 1946329093)) (node (lf 66524816023577) (lf 136353267253326) (lf 66524816023577) (lf 66524816023577)) (node (lf 68725987057755) (lf 1004418177033715754) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672121417788) (lf 115454224302116) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85837127663781805736280084) (lf 9150269686876188377104) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 680003) (lf 9298276005921082507318) (lf 680003) (lf 680003)) (node (lf 7315693605) (lf 1004423676470984774) (lf 7315693605) (lf 7315693605)) (node (lf 3195139) (lf 891810587452309554) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221666949) (lf 3293511) (lf 8707908145663846449220) (lf 13221666949)) (node (lf 12282355879) (lf 9298023787849274884120) (lf 12282355879) (lf 12282355879)) (node (lf 14832672909) (lf 1004384090159480844) (lf 14832672909) (lf 14832672909)) (node (lf 16175194343) (lf 8707745983091911983112) (lf 16175194343) (lf 16175194343))) (node (node (lf 1171471) (lf 3359103) (lf 1171471) (lf 1171471)) (node (lf 33538930286643) (lf 109962840309806) (lf 33538930286643) (lf 33538930286643)) (node (lf 1761367) (lf 122606686879780) (lf 1761367) (lf 1761367)) (node (lf 16712130791) (lf 7305712375291212873748) (lf 16712130791) (lf 16712130791))) (node (node (lf 5838921751) (lf 878307492667850806) (lf 5838921751) (lf 5838921751)) (node (lf 9224227824150620029098) (lf 138555109113976) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16980386013) (lf 122608163455032) (lf 16980386013) (lf 16980386013)) (node (lf 9445872513900345131196) (lf 1062957271447273508) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 6936696433977169445004) (lf 138548129792016) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 98531217821735768159698950) (lf 9150548936441364922432) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577798375) (lf 990907373118521426) (lf 16577798375) (lf 16577798375)) (node (lf 3326221) (lf 8560181060790966075442) (lf 3326221) (lf 3326221)))) (node (node (node (lf 7305658333200028598407) (lf 3293529) (lf 9003074085033454960744) (lf 7305658333200028598407)) (node (lf 10994736881380117200906) (lf 9150666008041444212760) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1843407) (lf 909804096918732812) (lf 1843407) (lf 1843407)) (node (lf 16175194349) (lf 9002677717688710758412) (lf 16175194349) (lf 16175194349))) (node (node (lf 1224996691971784716) (lf 878301993096364056) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 33538661720085) (lf 16912449588) (lf 33538661720085) (lf 33538661720085)) (node (lf 6510272585) (lf 120959097602084) (lf 6510272585) (lf 6510272585)) (node (lf 136905775554793) (lf 8560136008302017871892) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 31338296188937) (lf 981894683016511560) (lf 31338296188937) (lf 31338296188937)) (node (lf 11658900736126696718364) (lf 900825483422728244) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 12987084341976450695200) (lf 134155384815672) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105535) (lf 990883183661088806) (lf 2105535) (lf 2105535))) (node (node (lf 1269911) (lf 9150593946049359642640) (lf 1269911) (lf 1269911)) (node (lf 7047028807) (lf 9298167929425630068808) (lf 7047028807) (lf 7047028807)) (node (lf 13282196226605860028488) (lf 1099008066416705644) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3195173) (lf 909834881834975288) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138821) (lf 3424565) (lf 7748515319844572790844) (lf 1138821)) (node (lf 10805813393) (lf 123155503644696) (lf 10805813393) (lf 10805813393)) (node (lf 12175328519692063694914) (lf 105012487553032) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 15906726091) (lf 765686707202113544) (lf 15906726091) (lf 15906726091))) (node (node (lf 1138699) (lf 3342691) (lf 1138699) (lf 1138699)) (node (lf 16040452239) (lf 963856087936040988) (lf 16040452239) (lf 16040452239)) (node (lf 133605361377491) (lf 860285395295158292) (lf 133605361377491) (lf 133605361377491)) (node (lf 16443662547) (lf 8560136003903971360780) (lf 16443662547) (lf 16443662547))) (node (node (lf 12013707411) (lf 1335348) (lf 12013707411) (lf 12013707411)) (node (lf 1107989974220161174) (lf 136352327729216) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 51133398212635) (lf 1004423674323501094) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846315739) (lf 846767993437601828) (lf 16846315739) (lf 16846315739))) (node (node (lf 12550627475) (lf 1117015865977405536) (lf 12550627475) (lf 12550627475)) (node (lf 11806208975238779568160) (lf 8043645207327418089526) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1990891) (lf 1044942878508122180) (lf 1990891) (lf 1990891)) (node (lf 8657838145) (lf 8560172049193664806954) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4630585349) (lf 3473729) (lf 8707908141265799938108) (lf 4630585349)) (node (lf 1400995) (lf 7896026202248525037592) (lf 1400995) (lf 1400995)) (node (lf 1663117) (lf 1004418174752014344) (lf 1663117) (lf 1663117)) (node (lf 16980484331) (lf 1098953083654176776) (lf 16980484331) (lf 16980484331))) (node (node (lf 15944059559947) (lf 3506545) (lf 15944059559947) (lf 15944059559947)) (node (lf 63225878437907) (lf 8043681221830785957916) (lf 63225878437907) (lf 63225878437907)) (node (lf 7852417045) (lf 990896931314827284) (lf 7852417045) (lf 7852417045)) (node (lf 138555110105330) (lf 945837291111481364) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 86321931657349) (lf 16107462768) (lf 86321931657349) (lf 86321931657349)) (node (lf 11511308769138242387992) (lf 131955757547606) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 68725718605853) (lf 122607492333618) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067180253) (lf 134148203675684) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 103914386186389) (lf 8264843985735028801552) (lf 103914386186389) (lf 103914386186389)) (node (lf 1728707) (lf 9298059835337991585850) (lf 1728707) (lf 1728707)) (node (lf 15906709733) (lf 1098987168514957382) (lf 15906709733) (lf 15906709733)) (node (lf 3293443) (lf 1062947375842525234) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617319431) (lf 3244363) (lf 9003002008747719229510) (lf 2617319431)) (node (lf 15503515783) (lf 8265042148516679974936) (lf 15503515783) (lf 15503515783)) (node (lf 1695823) (lf 860280996711710732) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 8707754990291166740488) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731956875) (lf 3539327) (lf 9731956875) (lf 9731956875)) (node (lf 33538661834789) (lf 131953073193006) (lf 33538661834789) (lf 33538661834789)) (node (lf 135804116164807) (lf 12818251812) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880247) (lf 846758097833099284) (lf 16577880247) (lf 16577880247))) (node (node (lf 14429659287) (lf 963877535123947578) (lf 14429659287) (lf 14429659287)) (node (lf 1548349) (lf 9150485876150976970798) (lf 1548349) (lf 1548349)) (node (lf 1135030266232520860) (lf 122608700391480) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 9445872510601273245884) (lf 1098993765584617508) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 8117414155484147122316) (lf 1134986279256490000) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 118210990497927) (lf 9150666030031676768320) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911015) (lf 1099000918718709842) (lf 16040911015) (lf 16040911015)) (node (lf 3522833) (lf 9003001997752602951730) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9740205138888510980100) (lf 3539291) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 129205167022219) (lf 100066027552796) (lf 129205167022219) (lf 129205167022219)) (node (lf 16174932169) (lf 990896930777956364) (lf 16174932169) (lf 16174932169)) (node (lf 16175177961) (lf 1044912086343516172) (lf 16175177961) (lf 16175177961))) (node (node (lf 9731956873) (lf 927848735823216664) (lf 9731956873) (lf 9731956873)) (node (lf 93091568025198314593337364) (lf 117659958689846) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5839069209) (lf 127558314950692) (lf 5839069209) (lf 5839069209)) (node (lf 140754200477940) (lf 7748515297854340235284) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 720660063086346376) (lf 1080973874818842696) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 139101174472861) (lf 1116998268757737524) (lf 139101174472861) (lf 139101174472861)) (node (lf 843877) (lf 990896933999181884) (lf 843877) (lf 843877)) (node (lf 2056383) (lf 8707709970787567370278) (lf 2056383) (lf 2056383))) (node (node (lf 1237135) (lf 702645108243398680) (lf 1237135) (lf 1237135)) (node (lf 4899512329) (lf 9298122896727891165262) (lf 4899512329) (lf 4899512329)) (node (lf 15638257865) (lf 6936606350433440595976) (lf 15638257865) (lf 15638257865)) (node (lf 3326245) (lf 1062957271447273528) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1138823) (lf 3522871) (lf 9002893916859104002108) (lf 1138823)) (node (lf 12953329817) (lf 819738698689445912) (lf 12953329817) (lf 12953329817)) (node (lf 99740291233317385788735498) (lf 860285394489851912) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846250187) (lf 6936777487219280986120) (lf 16846250187) (lf 16846250187))) (node (node (lf 2885902347) (lf 3309929) (lf 2885902347) (lf 2885902347)) (node (lf 1581231) (lf 7084369465202851627036) (lf 1581231) (lf 1581231)) (node (lf 1089988771729391762) (lf 846758100181942292) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16846315731) (lf 9002893890470824935436) (lf 16846315731) (lf 16846315731))) (node (node (lf 12013756563) (lf 12886237248) (lf 12013756563) (lf 12013756563)) (node (lf 31339772813337) (lf 119860189937736) (lf 31339772813337) (lf 31339772813337)) (node (lf 121510733439131) (lf 1098983323579875366) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846119099) (lf 97860293378084) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698373275) (lf 5756068777307456864272) (lf 14698373275) (lf 14698373275)) (node (lf 11806492703664705568800) (lf 9298023804341949300790) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1990819) (lf 1062972120760156228) (lf 1990819) (lf 1990819)) (node (lf 17249050817) (lf 8560199070791429079082) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 2483200005) (lf 3178821) (lf 8560181070686570725444) (lf 2483200005)) (node (lf 1315106069256880132) (lf 9297978751853001097240) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 14832722061) (lf 1044940126038065160) (lf 14832722061) (lf 14832722061)) (node (lf 1135039063399416036) (lf 8117414143935113560072) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1206980094170578948) (lf 3449251) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 133603213631667) (lf 8265069172313467502620) (lf 133603213631667) (lf 133603213631667)) (node (lf 958533) (lf 1044916484390510612) (lf 958533) (lf 958533)) (node (lf 2023543) (lf 6936723450620822208532) (lf 2023543) (lf 2023543))) (node (node (lf 83572884127876) (lf 1116999921649516590) (lf 83572884127876) (lf 83572884127876)) (node (lf 94905178124558541550665754) (lf 131956025983066) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389369885) (lf 882803389875388466) (lf 8389369885) (lf 8389369885)) (node (lf 141304224719037) (lf 945859281344233508) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 103914654638229) (lf 105562780467216) (lf 103914654638229) (lf 103914654638229)) (node (lf 1026930679425286276) (lf 9298167921729048674362) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906676933) (lf 990902975072010314) (lf 15906676933) (lf 15906676933)) (node (lf 3211529) (lf 7748479285549995622450) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10134560903) (lf 3359055) (lf 8707908148962381332554) (lf 10134560903)) (node (lf 15637733513) (lf 9150512885654113337368) (lf 15637733513) (lf 15637733513)) (node (lf 16040714443) (lf 860290892316508172) (lf 16040714443) (lf 16040714443)) (node (lf 1974385) (lf 8707908112678497615880) (lf 1974385) (lf 1974385))) (node (node (lf 11745222791) (lf 107212047810576) (lf 11745222791) (lf 11745222791)) (node (lf 64324987412517) (lf 12885426228) (lf 64324987412517) (lf 64324987412517)) (node (lf 999917328870719638) (lf 107764957872164) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9150697582724241866934) (lf 990873288056438804) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429642887) (lf 927848738507571264) (lf 14429642887) (lf 14429642887)) (node (lf 33539064504349) (lf 927841584031383604) (lf 33539064504349) (lf 33539064504349)) (node (lf 778327) (lf 122609640030264) (lf 778327) (lf 778327)) (node (lf 1007711) (lf 1099005860212703268) (lf 1007711) (lf 1007711))) (node (node (lf 778273) (lf 9150449830861283524624) (lf 778273) (lf 778273)) (node (lf 7896134315035445444742) (lf 8265069196502723313736) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1908841) (lf 1062972122370768988) (lf 1908841) (lf 1908841)) (node (lf 3490077) (lf 891816085010481208) (lf 3490077) (lf 3490077)))) (node (node (node (lf 84122371432583) (lf 3318163) (lf 84122371432583) (lf 84122371432583)) (node (lf 1053944578863022218) (lf 113260167282716) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1974473) (lf 1044912086343999500) (lf 1974473) (lf 1974473)) (node (lf 17248952553) (lf 7231925394598193938444) (lf 17248952553) (lf 17248952553))) (node (node (lf 9731940489) (lf 1008913529116033048) (lf 9731940489) (lf 9731940489)) (node (lf 30239992635415) (lf 105565599039546) (lf 30239992635415) (lf 30239992635415)) (node (lf 794649) (lf 134148203995172) (lf 794649) (lf 794649)) (node (lf 2056315) (lf 9002893894868871446548) (lf 2056315) (lf 2056315))) (node (node (lf 87971199107208) (lf 1008919579315667022) (lf 87971199107208) (lf 87971199107208)) (node (lf 1135012671898730652) (lf 1008916274136809524) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 942187) (lf 891820491177246788) (lf 942187) (lf 942187)) (node (lf 1958111) (lf 6936777505910978658346) (lf 1958111) (lf 1958111))) (node (node (lf 1318945) (lf 8264843990133075312664) (lf 1318945) (lf 1318945)) (node (lf 110514274869385) (lf 8265123247394833252438) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638241481) (lf 6567707497755597504520) (lf 15638241481) (lf 15638241481)) (node (lf 3326247) (lf 990902974870536248) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 155653) (lf 3359023) (lf 1044956066809086008) (lf 155653)) (node (lf 2214797329) (lf 10200973336) (lf 2214797329) (lf 2214797329)) (node (lf 13490495625) (lf 9298276029010826690656) (lf 13490495625) (lf 13490495625)) (node (lf 1925227) (lf 801715503818375176) (lf 1925227) (lf 1925227))) (node (node (lf 9731907717) (lf 3490145) (lf 9731907717) (lf 9731907717)) (node (lf 11142328850567594852366) (lf 136349911810076) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15101141137) (lf 105013292859412) (lf 15101141137) (lf 15101141137)) (node (lf 7852679251) (lf 891789696731381772) (lf 7852679251) (lf 7852679251))) (node (node (lf 1204243) (lf 10940022812) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407757334) (lf 138550948364346) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510157849) (lf 882796792805621798) (lf 6510157849) (lf 6510157849)) (node (lf 8255332443) (lf 8707809040083765051412) (lf 8255332443) (lf 8255332443))) (node (node (lf 3959644179) (lf 1080981569252753494) (lf 3959644179) (lf 3959644179)) (node (lf 516151) (lf 1008919572671742004) (lf 516151) (lf 516151)) (node (lf 1990885) (lf 1004413780731969604) (lf 1990885) (lf 1990885)) (node (lf 8658067553) (lf 891806189405798442) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1597579) (lf 3473723) (lf 8117513251714218213436) (lf 1597579)) (node (lf 8265006124671490523280) (lf 1008889885857579032) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 14698504331) (lf 882780300131205128) (lf 14698504331) (lf 14698504331)) (node (lf 68727060930667) (lf 846751500763332616) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13624254603) (lf 3342701) (lf 13624254603) (lf 13624254603)) (node (lf 1974417) (lf 9150422815860589019164) (lf 1974417) (lf 1974417)) (node (lf 958547) (lf 891794096455729172) (lf 958547) (lf 958547)) (node (lf 68727597867061) (lf 8707908114877520871436) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 29139004497941) (lf 13423370312) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737953542169) (lf 117661569302606) (lf 35737953542169) (lf 35737953542169)) (node (lf 9224371956382669815962) (lf 882798991828877354) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329366077) (lf 103358120001572) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 51129237020685) (lf 7379382255796850196496) (lf 51129237020685) (lf 51129237020685)) (node (lf 565315) (lf 8855446061760190873654) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 1004418178912763974) (lf 7047258149) (lf 7047258149)) (node (lf 9482761497348356702400) (lf 9003074050948594499626) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 13221568645) (lf 3162439) (lf 9002956971651933814852) (lf 13221568645)) (node (lf 10846928735012479320070) (lf 8265006119719660945432) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1810573) (lf 1098953083654496264) (lf 1810573) (lf 1810573)) (node (lf 7449927727) (lf 7748515291257270468616) (lf 7449927727) (lf 7449927727))) (node (node (lf 10537279629) (lf 3416479) (lf 10537279629) (lf 10537279629)) (node (lf 1089971177395601554) (lf 11677368366) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 7852498965) (lf 1098983322371915796) (lf 7852498965) (lf 7852498965)) (node (lf 7986896951) (lf 801722101290909716) (lf 7986896951) (lf 7986896951))) (node (node (lf 1677910023) (lf 138546787024931) (lf 1677910023) (lf 1677910023)) (node (lf 103916399583387) (lf 138553498501216) (lf 103916399583387) (lf 103916399583387)) (node (lf 16980353243) (lf 1098983324385181746) (lf 16980353243) (lf 16980353243)) (node (lf 139104664395965) (lf 891820483057057828) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 121506572181645) (lf 123154966773776) (lf 121506572181645) (lf 121506572181645)) (node (lf 98531217821735768226848834) (lf 8265069192104676802624) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7986798631) (lf 1062972121162809418) (lf 7986798631) (lf 7986798631)) (node (lf 3195149) (lf 7305793456577180106802) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11208417415) (lf 3277139) (lf 8707908158857985982556) (lf 11208417415)) (node (lf 10994520702000933650442) (lf 8855446045267516456984) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 131405532717255) (lf 891789698409218060) (lf 131405532717255) (lf 131405532717255)) (node (lf 1657395039200723048) (lf 6936642381429482881036) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 9346855575561) (lf 10939990040) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339638464533) (lf 15033172020) (lf 31339638464533) (lf 31339638464533)) (node (lf 712777) (lf 111063492804644) (lf 712777) (lf 712777)) (node (lf 8121131065) (lf 7453331363877431509012) (lf 8121131065) (lf 8121131065))) (node (node (lf 31337759285257) (lf 1116999922857476160) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723839311901) (lf 1135007169977434164) (lf 68723839311901) (lf 68723839311901)) (node (lf 1827023) (lf 129755190755384) (lf 1827023) (lf 1827023)) (node (lf 2105591) (lf 9002812839971183280166) (lf 2105591) (lf 2105591))) (node (node (lf 1319055) (lf 8265069165716397735952) (lf 1319055) (lf 1319055)) (node (lf 4899528773) (lf 8265123239698251857992) (lf 4899528773) (lf 4899528773)) (node (lf 13282196226605860044900) (lf 1099005860212703327) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3490079) (lf 1062952873400696888) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 155659) (lf 3506479) (lf 1099005860212703288) (lf 155659)) (node (lf 6509830161) (lf 109961363914776) (lf 6509830161) (lf 6509830161)) (node (lf 1663051) (lf 860268901815189512) (lf 1663051) (lf 1663051)) (node (lf 7181262891) (lf 891787497707962376) (lf 7181262891) (lf 7181262891))) (node (node (lf 13490069641) (lf 3195235) (lf 13490069641) (lf 13490069641)) (node (lf 16040452267) (lf 864776894657495068) (lf 16040452267) (lf 16040452267)) (node (lf 63227757748243) (lf 1004393986301149204) (lf 63227757748243) (lf 63227757748243)) (node (lf 7718199347) (lf 7231970430594467725324) (lf 7718199347) (lf 7718199347))) (node (node (lf 5570453523) (lf 1080953531236483100) (lf 5570453523) (lf 5570453523)) (node (lf 135801968320663) (lf 119859653066816) (lf 135801968320663) (lf 135801968320663)) (node (lf 1794139) (lf 945860936248999974) (lf 1794139) (lf 1794139)) (node (lf 16980599019) (lf 9003056024455457079316) (lf 16980599019) (lf 16980599019))) (node (node (lf 10537361547) (lf 1080983768276009050) (lf 10537361547) (lf 10537361547)) (node (lf 1564855) (lf 1080987063388209204) (lf 1564855) (lf 1564855)) (node (lf 1990887) (lf 990899682979577924) (lf 1990887) (lf 1990887)) (node (lf 8658034753) (lf 8117414162626811232298) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 872488965) (lf 3375425) (lf 8560280145480326545468) (lf 872488965)) (node (lf 352291) (lf 7084369463003828371480) (lf 352291) (lf 352291)) (node (lf 1663173) (lf 909832137216704520) (lf 1663173) (lf 1663173)) (node (lf 1639378441399517284) (lf 990866690986672136) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 13624500363) (lf 3441009) (lf 13624500363) (lf 13624500363)) (node (lf 32439284441139) (lf 9150449837458353291292) (lf 32439284441139) (lf 32439284441139)) (node (lf 6241804309) (lf 945860935041040404) (lf 6241804309) (lf 6241804309)) (node (lf 139104933028069) (lf 81367618846740) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3557007381) (lf 14631067738) (lf 3557007381) (lf 3557007381)) (node (lf 11511308769138242404404) (lf 138552290541646) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 53332555816989) (lf 1004423674591936554) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105067245805) (lf 120952453529636) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 85837127663780156267462668) (lf 85771570872336) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1614019) (lf 7379562422871689527354) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 1044943978019749958) (lf 7852564549) (lf 7852564549)) (node (lf 3219847) (lf 945853783786061874) (lf 3219847) (lf 3219847)))) (node (node (node (lf 882786900221427845) (lf 3342663) (lf 9003056050843736145988) (lf 882786900221427845)) (node (lf 11745419399) (lf 7600959361861928157208) (lf 11745419399) (lf 11745419399)) (node (lf 15906414733) (lf 105012755988492) (lf 15906414733) (lf 15906414733)) (node (lf 16175194319) (lf 9002893888271801679880) (lf 16175194319) (lf 16175194319))) (node (node (lf 3154255887) (lf 3383707) (lf 3154255887) (lf 3154255887)) (node (lf 31339638579237) (lf 113261375242286) (lf 31339638579237) (lf 31339638579237)) (node (lf 5839151175) (lf 105014769303588) (lf 5839151175) (lf 5839151175)) (node (lf 16712130775) (lf 7748434233061047418900) (lf 16712130775) (lf 16712130775))) (node (node (lf 10268893331) (lf 900827140072210486) (lf 10268893331) (lf 10268893331)) (node (lf 9224227824150620029082) (lf 819750793317351470) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101304989) (lf 107756703440952) (lf 15101304989) (lf 15101304989)) (node (lf 9445872513900345000124) (lf 1098986069003108388) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8117288054694580748428) (lf 819734300642934800) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 118211393167559) (lf 8855446067257749012544) (lf 118211393167559) (lf 118211393167559)) (node (lf 15638257863) (lf 1004423677276291154) (lf 15638257863) (lf 15638257863)) (node (lf 3375377) (lf 9002902918560800620594) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1122313) (lf 3359067) (lf 1122313) (lf 1122313)) (node (lf 102816082649227) (lf 9298239960631389061144) (lf 102816082649227) (lf 102816082649227)) (node (lf 1974479) (lf 945860934504169484) (lf 1974479) (lf 1974479)) (node (lf 16175194345) (lf 76969572335628) (lf 16175194345) (lf 16175194345))) (node (node (lf 1224996691971784712) (lf 864780748853870616) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 64325524299813) (lf 102266795671606) (lf 64325524299813) (lf 64325524299813)) (node (lf 8120967255) (lf 120952655151140) (lf 8120967255) (lf 8120967255)) (node (lf 141303956283625) (lf 8707709960891962720276) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 3825410057) (lf 1008916278633300040) (lf 3825410057) (lf 3825410057)) (node (lf 106115557187741) (lf 963875879145439284) (lf 106115557187741) (lf 106115557187741)) (node (lf 15101304993) (lf 882810542942093372) (lf 15101304993) (lf 15101304993)) (node (lf 2056439) (lf 7231970444888118886438) (lf 2056439) (lf 2056439))) (node (node (lf 1269903) (lf 9298167898639304491024) (lf 1269903) (lf 1269903)) (node (lf 4899528713) (lf 9298276015816687157320) (lf 4899528713) (lf 4899528713)) (node (lf 136905372803303) (lf 5460866824533992112136) (lf 136905372803303) (lf 136905372803303)) (node (lf 3227941) (lf 945863679390810168) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204357) (lf 3359031) (lf 8117450201319434911804) (lf 1204357)) (node (lf 12953329821) (lf 131951596797976) (lf 12953329821) (lf 12953329821)) (node (lf 12175256455500754599946) (lf 122604673597448) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15906726059) (lf 7453250292487068925960) (lf 15906726059) (lf 15906726059))) (node (node (lf 1006739467) (lf 3178857) (lf 1006739467) (lf 1006739467)) (node (lf 96218744414351) (lf 1008892084880834588) (lf 96218744414351) (lf 96218744414351)) (node (lf 133605092909203) (lf 1004400583371014164) (lf 133605092909203) (lf 133605092909203)) (node (lf 16443662515) (lf 9002857861673805905932) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161191059) (lf 548916) (lf 14161191059) (lf 14161191059)) (node (lf 1107989974220062870) (lf 138551351017536) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 104576584825608357357961242) (lf 1044940128051331110) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846315707) (lf 93462246801444) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698111123) (lf 1135030264486920288) (lf 14698111123) (lf 14698111123)) (node (lf 11806492703664705601592) (lf 8265006136212335362102) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1925315) (lf 1044942872669577284) (lf 1925315) (lf 1925315)) (node (lf 17249050873) (lf 7453376411968333201450) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1409392645) (lf 3506497) (lf 9003056046445689634876) (lf 1409392645)) (node (lf 1466531) (lf 8264961083723387158552) (lf 1466531) (lf 1466531)) (node (lf 14832722117) (lf 990896930509520904) (lf 14832722117) (lf 14832722117)) (node (lf 139104396091621) (lf 7231970428395444469768) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 15944059559941) (lf 3539313) (lf 15944059559941) (lf 15944059559941)) (node (lf 92487031301390908245950482) (lf 8265042150715703230492) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 761925) (lf 990873288258060308) (lf 761925) (lf 761925)) (node (lf 136355885498596) (lf 1044916484390027284) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 702645114753925252) (lf 16644333688) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1531963) (lf 136353804124246) (lf 1531963) (lf 1531963)) (node (lf 8389402717) (lf 860290894866645042) (lf 8389402717) (lf 8389402717)) (node (lf 139105067180221) (lf 882808885621522468) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 121506572230805) (lf 9297861653864642740240) (lf 121506572230805) (lf 121506572230805)) (node (lf 1613893) (lf 7896134307331279798330) (lf 1613893) (lf 1613893)) (node (lf 16443580645) (lf 1099000917913403462) (lf 16443580645) (lf 16443580645)) (node (lf 3318163) (lf 1098976173398360114) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764803079) (lf 3260747) (lf 8707908146763358076998) (lf 4764803079)) (node (lf 8486322024707295297670) (lf 9150485864056349065240) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12322920488879339945998) (lf 860285394758287372) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040911023) (lf 9002902895471056437256) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956871) (lf 1335363) (lf 9731956871) (lf 9731956871)) (node (lf 33538661834773) (lf 136351119769646) (lf 33538661834773) (lf 33538661834773)) (node (lf 118211661586583) (lf 14965735460) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781975) (lf 882786895388934164) (lf 16577781975) (lf 16577781975))) (node (node (lf 12282159251) (lf 900825489529700416) (lf 12282159251) (lf 12282159251)) (node (lf 35738222026805) (lf 9150593962542034059310) (lf 35738222026805) (lf 35738222026805)) (node (lf 1826911) (lf 122608834625592) (lf 1826911) (lf 1826911)) (node (lf 1056879) (lf 1044956066809085988) (lf 1056879) (lf 1056879))) (node (node (lf 8117414157133615890572) (lf 7084369458605781860368) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 127008023109831) (lf 9298276011418640646208) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781959) (lf 1044956072647655516) (lf 16577781959) (lf 16577781959)) (node (lf 3277077) (lf 9003056040948131495986) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9740205143286557491204) (lf 3178845) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 837765199679471754) (lf 102265050841116) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 13893181585) (lf 990868890211549196) (lf 13893181585) (lf 13893181585)) (node (lf 17248952557) (lf 6936723446222775697420) (lf 17248952557) (lf 17248952557))) (node (node (lf 1187983) (lf 963859940656201752) (lf 1187983) (lf 1187983)) (node (lf 1499191) (lf 123157516910646) (lf 1499191) (lf 1499191)) (node (lf 8120885273) (lf 129755190755364) (lf 8120885273) (lf 8120885273)) (node (lf 136905708437736) (lf 8117450179329202356244) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 720660063086346376) (lf 1117002671837872200) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 105565801365660) (lf 1135012667535654964) (lf 105565801365660) (lf 105565801365660)) (node (lf 876645) (lf 990895278490615868) (lf 876645) (lf 876645)) (node (lf 2023663) (lf 9002857875967457067046) (lf 2023663) (lf 2023663))) (node (node (lf 1564823) (lf 6715317487938654404632) (lf 1564823) (lf 1564823)) (node (lf 57729259970569) (lf 8265123242996786741326) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803301) (lf 7231754255613330292744) (lf 136905372803301) (lf 136905372803301)) (node (lf 3162407) (lf 1098986069003108408) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204359) (lf 3211577) (lf 8560181066288524214332) (lf 1204359)) (node (lf 15100813465) (lf 864774695634239512) (lf 15100813465) (lf 15100813465)) (node (lf 14698537163) (lf 105012487716872) (lf 14698537163) (lf 14698537163)) (node (lf 16846250155) (lf 7231925392399170682888) (lf 16846250155) (lf 16846250155))) (node (node (lf 5033517067) (lf 3178861) (lf 5033517067) (lf 5033517067)) (node (lf 1433745) (lf 9297978754052024352796) (lf 1433745) (lf 1433745)) (node (lf 1089990970752647314) (lf 1004406080929234964) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16846315699) (lf 8560181039900245147660) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161240211) (lf 13087801408) (lf 14161240211) (lf 14161240211)) (node (lf 66524279136309) (lf 123158724870216) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956933029675210) (lf 1099000915765919782) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2072701) (lf 846774590507466788) (lf 2072701) (lf 2072701))) (node (node (lf 8043618171440365453450) (lf 83572547584016) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953559201) (lf 9150485880549023481910) (lf 12953559201) (lf 12953559201)) (node (lf 8929278100447367282850) (lf 1098986074036666436) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249018097) (lf 8707773023381373927466) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 4630683653) (lf 3195205) (lf 8707755023276515573828) (lf 4630683653)) (node (lf 10773348927598900822020) (lf 7379562404179991855128) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1810629) (lf 1044909887320743944) (lf 1810629) (lf 1810629)) (node (lf 1957999) (lf 8560136001704948105224) (lf 1957999) (lf 1957999))) (node (node (lf 1206980094371930116) (lf 3539321) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 133602945163411) (lf 8265105201110486532124) (lf 133602945163411) (lf 133602945163411)) (node (lf 565269) (lf 1044957719029415956) (lf 565269) (lf 565269)) (node (lf 8121147507) (lf 7231871355800711905300) (lf 8121147507) (lf 8121147507))) (node (node (lf 85771907383428) (lf 107215269134388) (lf 85771907383428) (lf 85771907383428)) (node (lf 94905178124558541550600218) (lf 136354072559706) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12839492374438441861148) (lf 891810589130145842) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304224653533) (lf 990895278289027108) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 121506840682645) (lf 109960827043856) (lf 121506840682645) (lf 121506840682645)) (node (lf 1630279) (lf 9298276008120105762874) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 1004423676739420234) (lf 16443547845) (lf 16443547845)) (node (lf 3227913) (lf 8117414167024857743410) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11208302727) (lf 3457359) (lf 9003056054142271029322) (lf 11208302727)) (node (lf 1908873) (lf 8265105198911463276568) (lf 1908873) (lf 1908873)) (node (lf 13893197967) (lf 882810539720867852) (lf 13893197967) (lf 13893197967)) (node (lf 62129856946281) (lf 9003056017858387312648) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13892706439) (lf 900827137522073616) (lf 13892706439) (lf 13892706439)) (node (lf 64324987412501) (lf 13422362676) (lf 64324987412501) (lf 64324987412501)) (node (lf 1108007568553951382) (lf 107758515421220) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2039929) (lf 1044916484390191124) (lf 2039929) (lf 2039929))) (node (node (lf 14429905047) (lf 963875884313002048) (lf 14429905047) (lf 14429905047)) (node (lf 68723570860085) (lf 963870381587218484) (lf 68723570860085) (lf 68723570860085)) (node (lf 778319) (lf 120952453587000) (lf 778319) (lf 778319)) (node (lf 974959) (lf 1099008059235991588) (lf 974959) (lf 974959))) (node (node (lf 778267) (lf 9298023783451228373008) (lf 778267) (lf 778267)) (node (lf 8486430125394151096454) (lf 9150512912042392404040) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642343) (lf 1098999263142862940) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522845) (lf 909830483788398648) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9731907719) (lf 3375457) (lf 9731907719) (lf 9731907719)) (node (lf 8633913991695749628042) (lf 117658213859356) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1646737) (lf 1062926485121916940) (lf 1646737) (lf 1646737)) (node (lf 1974505) (lf 8560090967907697573900) (lf 1974505) (lf 1974505))) (node (node (lf 10805715085) (lf 1080953530968047640) (lf 10805715085) (lf 10805715085)) (node (lf 65424633258023) (lf 109963645616186) (lf 65424633258023) (lf 65424633258023)) (node (lf 991305) (lf 134155384815652) (lf 991305) (lf 991305)) (node (lf 8389615731) (lf 8560181044298291658772) (lf 8389615731) (lf 8389615731))) (node (node (lf 87971199090824) (lf 1117005970372755534) (lf 87971199090824) (lf 87971199090824)) (node (lf 138551150198940) (lf 1080973869248479284) (lf 138551150198940) (lf 138551150198940)) (node (lf 942115) (lf 891820484734795844) (lf 942115) (lf 942115)) (node (lf 1958079) (lf 7453286339975785627690) (lf 1958079) (lf 1958079))) (node (node (lf 2214830105) (lf 8855139800492854706200) (lf 2214830105) (lf 2214830105)) (node (lf 15638012103) (lf 9150593984532266614870) (lf 15638012103) (lf 15638012103)) (node (lf 136905372803273) (lf 666607515399782408) (lf 136905372803273) (lf 136905372803273)) (node (lf 3162411) (lf 1044946171204288568) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 286725) (lf 3408175) (lf 1062970465587003448) (lf 286725)) (node (lf 4362346521) (lf 100065759117336) (lf 4362346521) (lf 4362346521)) (node (lf 128106595131529) (lf 122605479125012) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315742795) (lf 74770549080072) (lf 7315742795) (lf 7315742795))) (node (node (lf 10268778629) (lf 3514795) (lf 10268778629) (lf 10268778629)) (node (lf 11142328850567594819598) (lf 138548935098396) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1080987069697294480) (lf 81370236092436) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 7852679219) (lf 990868890009927692) (lf 7852679219) (lf 7852679219))) (node (node (lf 1543675923) (lf 864780749122306076) (lf 1543675923) (lf 1543675923)) (node (lf 100617327796375) (lf 109964048269376) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120967193) (lf 1004410480183771174) (lf 8120967193) (lf 8120967193)) (node (lf 8255332411) (lf 9002956945263654748180) (lf 8255332411) (lf 8255332411))) (node (node (lf 6107127827) (lf 1117010368419266646) (lf 6107127827) (lf 6107127827)) (node (lf 516143) (lf 1135020364117164084) (lf 516143) (lf 516143)) (node (lf 1876163) (lf 945863686705791044) (lf 1876163) (lf 1876163)) (node (lf 8658067521) (lf 909820588183715882) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1335443) (lf 3506491) (lf 8560235109484052758588) (lf 1335443)) (node (lf 1335331) (lf 1080947480969248792) (lf 1335331) (lf 1335331)) (node (lf 15772246155) (lf 1004410478170505224) (lf 15772246155) (lf 15772246155)) (node (lf 68727060930661) (lf 882780298319167496) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 11476787339) (lf 3285391) (lf 11476787339) (lf 11476787339)) (node (lf 16174817425) (lf 9297996768450533867548) (lf 16174817425) (lf 16174817425)) (node (lf 679957) (lf 1004411578487455764) (lf 679957) (lf 679957)) (node (lf 8121131061) (lf 9003056020057410568204) (lf 8121131061) (lf 8121131061))) (node (node (lf 1946361877) (lf 13825761358) (lf 1946361877) (lf 1946361877)) (node (lf 66524816023605) (lf 123159127523406) (lf 66524816023605) (lf 66524816023605)) (node (lf 1810525) (lf 1004410480452206634) (lf 1810525) (lf 1810525)) (node (lf 68726792364093) (lf 107756703383588) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 51131384569877) (lf 8043465042451602014224) (lf 51131384569877) (lf 51131384569877)) (node (lf 581699) (lf 9150593966940080570422) (lf 581699) (lf 581699)) (node (lf 7852630117) (lf 990900782491205702) (lf 7852630117) (lf 7852630117)) (node (lf 3162371) (lf 846774590507515954) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000375941) (lf 3211591) (lf 8560280149878373056580) (lf 10000375941)) (node (lf 10847144907794593103878) (lf 8855301930079440338968) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1941645) (lf 860268902083624972) (lf 1941645) (lf 1941645)) (node (lf 7449731119) (lf 8117450172732132589576) (lf 7449731119) (lf 7449731119))) (node (node (lf 10537246853) (lf 3506557) (lf 10537246853) (lf 10537246853)) (node (lf 1089973376418857106) (lf 100067235512366) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 7852302357) (lf 1099000914557960212) (lf 7852302357) (lf 7852302357)) (node (lf 7986667575) (lf 6936777493816350752788) (lf 7986667575) (lf 7986667575))) (node (node (lf 3691192343) (lf 138546787147828) (lf 3691192343) (lf 3691192343)) (node (lf 138001394393259) (lf 136355548954736) (lf 138001394393259) (lf 138001394393259)) (node (lf 14832853149) (lf 1099000916571226162) (lf 14832853149) (lf 14832853149)) (node (lf 139104127525053) (lf 945863679390810148) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 121508719730837) (lf 131951059927056) (lf 121508719730837) (lf 121508719730837)) (node (lf 98530627489893313900199942) (lf 9150512907644345892928) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6912794663) (lf 1098989367538212938) (lf 6912794663) (lf 6912794663)) (node (lf 3244301) (lf 8560172053591711318066) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355901063) (lf 3424597) (lf 9003056064037875679324) (lf 13355901063)) (node (lf 10994736881380318601250) (lf 9150593950447406153752) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 8781650092016033906830) (lf 1004411577950584844) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1657395039200706664) (lf 7231790286609372577804) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 10035172900632860393480) (lf 10201096216) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 64325255864357) (lf 16107044916) (lf 64325255864357) (lf 64325255864357)) (node (lf 991319) (lf 115461539381284) (lf 991319) (lf 991319)) (node (lf 8121032761) (lf 7748479269057321205780) (lf 8121032761) (lf 8121032761))) (node (node (lf 1677893641) (lf 927851487487967304) (lf 1677893641) (lf 1677893641)) (node (lf 68723570810909) (lf 900822184887795764) (lf 68723570810909) (lf 68723570810909)) (node (lf 1843297) (lf 129757338239032) (lf 1843297) (lf 1843297)) (node (lf 2105583) (lf 846767993437749286) (lf 2105583) (lf 2105583))) (node (node (lf 1564833) (lf 9150512881256066826256) (lf 1564833) (lf 1564833)) (node (lf 57729259987013) (lf 9150566955237920948296) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282160193960349040712) (lf 1099005867393450088) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3522847) (lf 1098981670956531768) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522863) (lf 1099008059235991608) (lf 77978150488493595035746308)) (node (lf 6510092321) (lf 117657945423896) (lf 6510092321) (lf 6510092321)) (node (lf 58829979639883) (lf 666607518017028104) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040960235) (lf 1044909887320260616) (lf 16040960235) (lf 16040960235))) (node (node (lf 13490135177) (lf 3228003) (lf 13490135177) (lf 13490135177)) (node (lf 11745419407) (lf 900805692213329948) (lf 11745419407) (lf 11745419407)) (node (lf 63228026183699) (lf 860280997248581652) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577896691) (lf 7748479264659274694668) (lf 16577896691) (lf 16577896691))) (node (node (lf 10134659219) (lf 1116999920441557020) (lf 10134659219) (lf 10134659219)) (node (lf 855784546461073558) (lf 123158187999296) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 51133398278219) (lf 1004418176765280294) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599003) (lf 9003074038853966594068) (lf 16980599003) (lf 16980599003))) (node (node (lf 12550643867) (lf 1117012567442522202) (lf 12550643867) (lf 12550643867)) (node (lf 1564847) (lf 7379562420672666271798) (lf 1564847) (lf 1564847)) (node (lf 1892547) (lf 990899676537126980) (lf 1892547) (lf 1892547)) (node (lf 8657969249) (lf 8560136020396645777450) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1409359877) (lf 3408193) (lf 8707854098070271393852) (lf 1409359877)) (node (lf 417827) (lf 7379517368183718068248) (lf 417827) (lf 417827)) (node (lf 1810635) (lf 909801897895477256) (lf 1810635) (lf 1810635)) (node (lf 1639378441600868452) (lf 1044909887320424456) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 7453250302387237781643) (lf 3457393) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 63225878454323) (lf 9298023790048298139676) (lf 63225878454323) (lf 63225878454323)) (node (lf 7852417093) (lf 945837291984273428) (lf 7852417093) (lf 7852417093)) (node (lf 1135043461982863588) (lf 846758097832935444) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 83417800140907063963435012) (lf 15033720928) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11511308765289750364184) (lf 119861129461846) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 8389369947) (lf 1044940128319766570) (lf 8389369947) (lf 8389369947)) (node (lf 139105067245789) (lf 127550328602660) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 85837127663781805736230924) (lf 702640710196887568) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1630403) (lf 8265006138411358617658) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 1062958376529264710) (lf 7852564517) (lf 7852564517)) (node (lf 3227907) (lf 990889780730855474) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1105927) (lf 3162443) (lf 9003074065242245660740) (lf 1105927)) (node (lf 15503581351) (lf 7896107267041817853976) (lf 15503581351) (lf 15503581351)) (node (lf 15906611341) (lf 122604942032908) (lf 15906611341) (lf 15906611341)) (node (lf 16040943823) (lf 8117459179931387346952) (lf 16040943823) (lf 16040943823))) (node (node (lf 5301739535) (lf 3473791) (lf 5301739535) (lf 5301739535)) (node (lf 31339638579221) (lf 117659421818926) (lf 31339638579221) (lf 31339638579221)) (node (lf 7986667591) (lf 105015306240036) (lf 7986667591) (lf 7986667591)) (node (lf 16712130743) (lf 8560090972305744085012) (lf 16712130743) (lf 16712130743))) (node (node (lf 10268893319) (lf 963870386754863158) (lf 10268893319) (lf 10268893319)) (node (lf 9224227824150619963546) (lf 1008901980485484590) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 139103322218653) (lf 107764957872184) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445872513899808129212) (lf 1044943972181000228) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8117414157133615939732) (lf 864770297587728400) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 113812943986823) (lf 9150593972437638709312) (lf 113812943986823) (lf 113812943986823)) (node (lf 15638257831) (lf 1044957723190165586) (lf 15638257831) (lf 15638257831)) (node (lf 3457297) (lf 8560199075189475590194) (lf 3457297) (lf 3457297)))) (node (node (node (lf 40133852274697) (lf 3391835) (lf 40133852274697) (lf 40133852274697)) (node (lf 129205167055019) (lf 95667980976156) (lf 129205167055019) (lf 129205167055019)) (node (lf 1695889) (lf 945832893937762316) (lf 1695889) (lf 1695889)) (node (lf 1974511) (lf 846753699786424332) (lf 1974511) (lf 1974511))) (node (node (lf 1224996691971768328) (lf 878307490654584856) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 64325524299797) (lf 105565330604086) (lf 64325524299797) (lf 64325524299797)) (node (lf 6510272537) (lf 122610311200804) (lf 6510272537) (lf 6510272537)) (node (lf 1153058410315284712) (lf 9002857866071852417044) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 84122774184073) (lf 1008916280780783688) (lf 84122774184073) (lf 84122774184073)) (node (lf 139101174472891) (lf 1008911876090232884) (lf 139101174472891) (lf 139101174472891)) (node (lf 17248821409) (lf 882808887433527356) (lf 17248821409) (lf 17248821409)) (node (lf 2056431) (lf 7748479278952925855782) (lf 2056431) (lf 2056431))) (node (node (lf 1564827) (lf 9298275985030361579536) (lf 1564827) (lf 1564827)) (node (lf 57729259986953) (lf 8043744299713359953998) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835915977) (lf 630578717038575624) (lf 136904835915977) (lf 136904835915977)) (node (lf 3260709) (lf 990899676335603768) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1335429) (lf 3424567) (lf 8560172059089269456956) (lf 1335429)) (node (lf 15100813469) (lf 136349643374616) (lf 15100813469) (lf 15100813469)) (node (lf 12175328513094792527882) (lf 860278797419986952) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040943819) (lf 8560054936911655288840) (lf 16040943819) (lf 16040943819))) (node (node (lf 2885787659) (lf 3211625) (lf 2885787659) (lf 2885787659)) (node (lf 131403384971431) (lf 1080949679992504348) (lf 131403384971431) (lf 131403384971431)) (node (lf 1089990970954113218) (lf 122605479067668) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577880275) (lf 7305793435686459179020) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013723795) (lf 12215148598) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 113263120072776) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510733439179) (lf 1044926379995160614) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846250203) (lf 846770192460890148) (lf 16846250203) (lf 16846250203))) (node (node (lf 12550627467) (lf 1117024662070427760) (lf 12550627467) (lf 12550627467)) (node (lf 96718788228421268288241696) (lf 8855301946572114755638) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925283) (lf 1044957722250641476) (lf 1925283) (lf 1925283)) (node (lf 17249050865) (lf 7748542331546732412970) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 2483134469) (lf 3522881) (lf 9003074060844199149628) (lf 2483134469)) (node (lf 1315079680977813508) (lf 8855256894083166552088) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 13624713357) (lf 990866691188293640) (lf 13624713357) (lf 13624713357)) (node (lf 16980517101) (lf 7305757404690416893960) (lf 16980517101) (lf 16980517101))) (node (node (lf 1206973497100812292) (lf 3252619) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 92487031319405306755432466) (lf 9298059818845317169180) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 958557) (lf 1004423673115541524) (lf 958557) (lf 958557)) (node (lf 138554908754148) (lf 1098959680723779604) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 702645114753925252) (lf 16912769148) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 33539064487979) (lf 138552827412566) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510321693) (lf 1004406082942500914) (lf 6510321693) (lf 6510321693)) (node (lf 141304224719085) (lf 891816085010481188) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 103914386186381) (lf 95667175669776) (lf 103914386186381) (lf 103914386186381)) (node (lf 11953940559313576148996) (lf 8265069188806141919290) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638241477) (lf 945866978798223434) (lf 15638241477) (lf 15638241477)) (node (lf 3350935) (lf 7231970451485188653106) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4765048839) (lf 3293515) (lf 9003074066341757288518) (lf 4765048839)) (node (lf 1368201) (lf 9298059816646293913624) (lf 1368201) (lf 1368201)) (node (lf 12322920488879339913230) (lf 105012756152332) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040714415) (lf 9002956938666584981512) (lf 16040714415) (lf 16040714415))) (node (node (lf 11745222795) (lf 10939924496) (lf 11745222795) (lf 11745222795)) (node (lf 64325524299827) (lf 12214255668) (lf 64325524299827) (lf 64325524299827)) (node (lf 135804116066455) (lf 105015977410596) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781943) (lf 909808493555810324) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429642899) (lf 900827140743299136) (lf 14429642899) (lf 14429642899)) (node (lf 35738222026781) (lf 864791188308672564) (lf 35738222026781) (lf 35738222026781)) (node (lf 794719) (lf 111057050353720) (lf 794719) (lf 794719)) (node (lf 1056863) (lf 1098999263142838308) (lf 1056863) (lf 1056863))) (node (node (lf 270363) (lf 9150404794865009737744) (lf 270363) (lf 270363)) (node (lf 118211393151111) (lf 7896134315027861192776) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577781927) (lf 1044957723861254236) (lf 16577781927) (lf 16577781927)) (node (lf 3391773) (lf 9003074055346641010738) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9740205143287027277830) (lf 3277149) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1053944579064422562) (lf 105563585773596) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 16175079631) (lf 1004423672578670604) (lf 16175079631) (lf 16175079631)) (node (lf 17248952557) (lf 7453250294686092181516) (lf 17248952557) (lf 17248952557))) (node (node (lf 88520417976457) (lf 963877532842246168) (lf 88520417976457) (lf 88520417976457)) (node (lf 31339772796967) (lf 131953610063926) (lf 31339772796967) (lf 31339772796967)) (node (lf 794697) (lf 129757338239012) (lf 794697) (lf 794697)) (node (lf 140754200477928) (lf 8560172037099036901396) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 87971199107220) (lf 1135017070347386952) (lf 87971199107220) (lf 87971199107220)) (node (lf 138551351550138) (lf 927851479636181044) (lf 138551351550138) (lf 138551351550138)) (node (lf 876647) (lf 1098983325056270396) (lf 876647) (lf 876647)) (node (lf 2023647) (lf 9003074048749571244070) (lf 2023647) (lf 2023647))) (node (node (lf 1826967) (lf 7084252369413516525592) (lf 1826967) (lf 1826967)) (node (lf 7047028745) (lf 9150593980134220103758) (lf 7047028745) (lf 7047028745)) (node (lf 136904835899593) (lf 9002641686692668473352) (lf 136904835899593) (lf 136904835899593)) (node (lf 3227943) (lf 1044943972181000248) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1335431) (lf 3277113) (lf 9002902924058358759484) (lf 1335431)) (node (lf 12953329809) (lf 900803493190074392) (lf 12953329809) (lf 12953329809)) (node (lf 15772278987) (lf 122604673761288) (lf 15772278987) (lf 15772278987)) (node (lf 15772246187) (lf 7305712368694143107080) (lf 15772246187) (lf 15772246187))) (node (node (lf 9597722763) (lf 3195245) (lf 9597722763) (lf 9597722763)) (node (lf 1974447) (lf 7084387479601361141788) (lf 1974447) (lf 1974447)) (node (lf 8929206034056095482002) (lf 882810540257738772) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16309182643) (lf 9002902897670079692812) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161436819) (lf 13422362659) (lf 14161436819) (lf 14161436819)) (node (lf 35737953558553) (lf 131954818023496) (lf 35737953558553) (lf 35737953558553)) (node (lf 8191345281055680184474) (lf 860285396771553322) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727732084845) (lf 882803388063301668) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1286173) (lf 684626311687372816) (lf 1286173) (lf 1286173)) (node (lf 17248559293) (lf 8265069186607118663734) (lf 17248559293) (lf 17248559293)) (node (lf 7315726437) (lf 1098986069003329604) (lf 7315726437) (lf 7315726437)) (node (lf 17249018081) (lf 9002920928561263624234) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4630814725) (lf 3227973) (lf 9002902928456405270596) (lf 4630814725)) (node (lf 10773348927598900822020) (lf 7600923333064909127704) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1941701) (lf 1062954524547579912) (lf 1941701) (lf 1941701)) (node (lf 7584211023) (lf 8707709954294892953608) (lf 7584211023) (lf 7584211023))) (node (node (lf 86321394720907) (lf 3187075) (lf 86321394720907) (lf 86321394720907)) (node (lf 133603213598867) (lf 9150593952646429409308) (lf 133603213598867) (lf 133603213598867)) (node (lf 958485) (lf 1062954525352886292) (lf 958485) (lf 958485)) (node (lf 8121147479) (lf 9002758786880050085908) (lf 8121147479) (lf 8121147479))) (node (node (lf 85772108734596) (lf 109955995041827) (lf 85772108734596) (lf 85772108734596)) (node (lf 103916399648939) (lf 138553095848026) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101305051) (lf 1004423675128807474) (lf 15101305051) (lf 15101305051)) (node (lf 141304224653501) (lf 1044938474622779428) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 103914654638221) (lf 113259361976336) (lf 103914654638221) (lf 103914654638221)) (node (lf 47834058006599) (lf 7896107289032050409536) (lf 47834058006599) (lf 47834058006599)) (node (lf 1099008067021611204) (lf 1044946177043005514) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3293449) (lf 8560136024794692288562) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355786375) (lf 3490127) (lf 9003074068540780544074) (lf 13355786375)) (node (lf 15570616456) (lf 9150548914451132366872) (lf 15570616456) (lf 15570616456)) (node (lf 16040714439) (lf 882782499154460684) (lf 16040714439) (lf 16040714439)) (node (lf 70926084186217) (lf 9003074032256896827400) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13892968591) (lf 963877532305375248) (lf 13892968591) (lf 13892968591)) (node (lf 33538930286629) (lf 13825065012) (lf 33538930286629) (lf 33538930286629)) (node (lf 1108007568553853078) (lf 122608700391460) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 70926621122665) (lf 1062930883168108564) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 7896026202252887867526) (lf 981890282822516800) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 68723570860061) (lf 1008906378532012084) (lf 68723570860061) (lf 68723570860061)) (node (lf 1843423) (lf 122610311200824) (lf 1843423) (lf 1843423)) (node (lf 909407) (lf 7453250308979743342630) (lf 909407) (lf 909407))) (node (node (lf 86441664369572614215221262) (lf 7896107262643771342864) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8486466154191170060422) (lf 8043744296414825070664) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500755017) (lf 1099000919389798492) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359007) (lf 945859281344233528) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10268778631) (lf 3408225) (lf 10268778631) (lf 10268778631)) (node (lf 1433647) (lf 119857237147676) (lf 1433647) (lf 1433647)) (node (lf 1974497) (lf 1098983321835044876) (lf 1974497) (lf 1974497)) (node (lf 2105585) (lf 9002812825677532119052) (lf 2105585) (lf 2105585))) (node (node (lf 1187981) (lf 1080971123154092056) (lf 1187981) (lf 1187981)) (node (lf 65424633258007) (lf 123157785346106) (lf 65424633258007) (lf 65424633258007)) (node (lf 598041) (lf 860285396503117862) (lf 598041) (lf 598041)) (node (lf 8389615723) (lf 8560199058696801173524) (lf 8389615723) (lf 8389615723))) (node (node (lf 1269787) (lf 981902379597906006) (lf 1269787) (lf 1269787)) (node (lf 138551351550108) (lf 1135017065582231604) (lf 138551351550108) (lf 138551351550108)) (node (lf 106994141370981130044981282) (lf 1004411581708681284) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445859000902036996286) (lf 9002812842170206535722) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 2214830097) (lf 9150287705672744402968) (lf 2214830097) (lf 2214830097)) (node (lf 13490512009) (lf 9298167937122211463254) (lf 13490512009) (lf 13490512009)) (node (lf 16712081641) (lf 6936642379230459625480) (lf 16712081641) (lf 16712081641)) (node (lf 3195179) (lf 1098989367538040888) (lf 3195179) (lf 3195179)))))))
set_option maxRecDepth 524288 in
private def p31004 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x127a24cc3b309310f7e1d783de89c3158c27044df8ac6137a26ec56309b90c3e1c6830e86270e3418942c9846a0b22161c23505850b1e11a82c684fb08cc13e43e1875e0f821eec3af07b90f661d783d887b70ebc1ed449d8766127226cc56309b1136e2b184da87470e241d145718abe15c2292c5610a4914862b085208a3f158428f45238ac2148a8bec3af22f9453e1d9914ea27308cc89c50b78ac642da872c23521c9430e1c690c2a30b071c09c47e18fc2077a8c1c58d0d61205e45d8816a3030a2c0538278a2ff0174034840aa2fb01a42ec83e081b7036c06b802aa2f70e343678151062545e625284bf09763bca24dc3b3093545de0c081aaa2eb12cc8205173840622240d587dd90721f728b8c1890e12122428a516f8e220d2a1ddc045077545b628084f909ce2972324c64b0c9216728b5c38d02a20c3a45cc8bb117145a677d84a72089459e7849049096241828b2c7650eda1d2224dc69f0935458e10e81768937047c24d51618a6214dc600515f881611641f0515d8762187c2ce515b808e18ba8acc55f043a1e642b8434d87160d328abc21d0ae1455608a849ca2a733bc2508ce8a2a30b24015826d032e0d3a8a7c5610ac6125a8a6c5d70ba61dfa15ac22f0569452e1088172a2930ecc08a849aa04b12c481251478e220d328a2c609045a43528a1c79b074545061d9849aa27f170402a85e900ea226e44d87bf90f61efa856c665100b42b440247b7819a0a1a2e2c5c50d120bf42bf82490f6e224a1a7c38b069d44f61c58711069d44ee0c781d0a273187c056827aa26f168c2f44265845a025c13251358caa19442ce5133845a025c13551318816117c1f0512fa10a102a5b9c50917c12d8e27a84ef09e62fa2514c45b0855286e51c8a1b14522d5c1958b6294530c7c1918b72943728e45148a1b06422872896c76d0ec61bda895c7830e5144a60a984dca24f0e2c348869506a144960f081eb02e9448e1c586910d2a0d2a890c22d013a09aa420c87b108119ee0f081eb02f519b633d866d0efd447e2dc87430d61223e3a286b2900304b40d547f787121e8c11183a28f9f1e6c3a7417f841a1e3c2ab8641070e033419a887d1106233445887df100a232c3e788af223a0a1c07580ed0cc6199413085c300a6025c01686090b3e09ac401880110f622dc3d9888f0fee003c2bf824902921b140ef876102fe1bec1a7511d8c820e1c0668284a237230c46288aaa2331e1c1cb51178aae1e3c2b551158b561824116809721a609a485487e8a22743e43ca877ea2230ebc2b2856307c1443e0b681671da9443604e8268902322fc408417d82fa16bc2d5904e82fb3d2c2d38f4c82f305e40f1817ca217047c24f4303870a0c0a884c7bb1079441e01983b6a20b00ac0c581f8a20720b4880c8cd10091f5e46287d6a1ff086c87ec15302f543ee33290ad10b543e6386870b0b3943de30b8658a1eb1c3c2a4874ea1e7190433250ef8aae083c877856b21e320d4442c887110943be107839aa1db011c841802aa1d7054410d817aa1d31c240c4833aa1cf0e2c38c86490efd439634f811f05890756347859d0d961ad20e9c1d303c2075286ac57f21aa18b211ec5a50479438e2e380570791438610c817aa1bf01cc86ec7eb0f7723043dd46f9808e070c09e46f58df21d9437a50db8f2e1d2286cc8a10fd9435e2c3858107fe0f7286ac89d117e222a869c229006e08fa868c6070c51433e3048628a19b086c0bb50cb842205da864c0c9036206e40fc50c7876e18b441f88a1916e2282860c1bf01ee03223fed0c10ff91ed642087b5218b1fc411d50c38db20574189484f909e430645f883aa17f069405d50bd909e22fc3f450bb82e205bc0fc50b98b5e0bc411f50b78db2057426e47d58fde229c3ea50b5817642ce42788bf0f8542c637586ed0efd04fe3878520827304fc00a81388c5f028c064462b8c5e15d431550ab8c0e18b2841c111021e07e23fac5e921561fd23a9c5650cae119a3a8c7510ec61d4a3fdc23521051ede3db87fa909721ec425509ba1361ff2857c7610cca232c856c8cd1151211645f884e8f531ea442250ab917e2252854c8bf0ff9429e010813ca14b211c42850a18c124282003c00700061824134486582a607e23d8c7b110c9225e2f487ad8f5a225a423c7ad108d218e42988b710c5428e1d683baa1432274316509f875a100c1dd509d8c5a213c84dc8bf113942663c18664a12f044c09e48578f6a215a84ac8bf0fe9424e45b8800a123045409e508f9106423645887ce9733055c0ad802a82b305640aa802a9493053c0a6802a8d730334076439987020e62042c113058901f603e808500551ace35c85850d6528e651c8a4906520c745164a4994722e6418d8a4894730c9c18c83251471422e118829504e9422627d84f909c6297a843c4a1096a3fb2842c3df08d20f82841c1130d2a0b12840c1e303d6074283fc21102a205ea83ec1e503da074283dd00905da3cb211dc229047541e6118858d0576095283ad07720ea41e47a182cd1f8541de83b82e305960b7c791507985a20b9c78e5075a0ea41de83b82d705da3c6a83bcf3305a63ed283acf251f4e0b6c7f3507380c201940fc507182a205e2837c047027941b625184b51e0537b68368ded005a00c47304deda0da37e401b8deca0db00bc01a803b1bdd) (ReplayFast.packedGroup 6 0x1b84373900e94a72d8c5338a5309e229725b1cb6316e62ff2933cb43163a1424509525d89f213dc52a411d823a497259fd265167e14b454352658a5614e453f411d8a0a0472931c63f111949860ae84e0a4bf1c04395525da4ba2f8c2838a4ea4bb13b42778a54823b140c2758a5e8233047408c81f8a4b7074489d818d04f549662998418a4af1c04297912aa4ab0e2c0c781f8a4a7063c1a752518322108c291524f84960a62926c1bb2105492e9189074a493012c09d521da43a0eda923c61504f147fe1b891fea333083c8cc5245831e451a921c6950d6920060c18531100149060f69181069d480e4469202a11f423c0755205a40a03aa91fc041019148de91b8195058148f62dc86b0a477014c1245237a1ca48dc16152398c3a09ea8f0c20323c1208e41181aaa46f1a7429052358086024242ec85d110548ce15690e8a463044c160522f82ba137a916c15309bd206e181881b11251cae3c2872aa4570ecc1d8851e884b10940cc8522a41318fc3e687d110b622cc9045229803a04d2913c06d01d948968af80ec90471f6c41348079046201a911c047019148860a9908490af060c28a445588ae11542e088570831487e0c2833aa43b17a490dc7ad1079486602190c90055485e2ea83dea42b05440bb52138b06164c35a51bb84f209d430f91baa42316d435a520f8fb620d2906c0cf01d501f60c5818d00f9482e0c5818d0055482622b83eb0cc9481e3499148a40b42343f152039152198a900c7a30ae147fe0c7913ca3fb16f435a51fb8eca1db43a751f98f9622928fbc7990e221d3a8fac6d10efd47ce3238454a3e31a643bf51ef8c8e0a128f6c215227547ae2f491e98f5a1faa42bc8570fc9479e38c834ea3cb1c3c2a0874ea183033432090c0a3670d948d951e38eea0a628f0c5390f0a105a8e4c3652391477e30a8276a3bb16f485148658ac621928edc8a7105d476609981310055475e42f8890a3ab083c87851d38fe6210a8e8d11d239f44043e651cd82b20c528e5c0d108ad4726100853921e1471e38d8524a38b18fc8ca51c3819e115c1f78664a38303348dfc399233603aa8dec71503260afc1a851bb8336148a3eec7dd119146768808821233a0a128dcc2b9061d46de0a883148e571cac20b51b5a3360e628d9c787073146c60c88522a35f18fc22a51ad8bb20f7a8d5d0d32353436431651a7916619928d2c41d2347066c38d85228ccf1dd426f46618cce1d5433051a18402467e3c88398a33b1d6419e519b8fa220d28ccc7930731465e058840d08a143c63c9839921e2105a8cac0cf08a9464e4578664a3231c3c291518f8c7e0efc22b518d906e22d28c5c1830e02122428a5189882e45c644288b2a2d342e4076515f90b61f328a8c647050d44fe0769119a1721992886d08d0fb1441e380851490ff07cc0bd472b8e56229c43f50efa30e423c07650c980b2016c0fc50c783be2242860c0eb0cc642e63e988b4a10b0f3426f4a29819e03b2469c11f0d3e0b1a468c011003a04f20bfc38b02fd233e11a9150919b011c86448cb8762457a462c3b11451230e1d290c68b8b08ac2e248c187de44fa45fd17922d122ee1c090ee916f15648b847b7870e1eda458c3812231221e1d2910690f718348864871807642e211ec22904791ae602090c0846f08a411b439b87020e6a142c3870509099e116826684d708b41354269845a09a220dc3a9083515ae10586b8882f155c2b543c5874e0f121e4c3a707910c161c28304849308ac12442478456091a122c22b04890a1e1c38286856f0ea420b4239845208e211fc229047d08be11782b6872f0e041cb439587020e521c9c381072520e61d79084876f0e941db43c7874e0f1a1e5c3a7079512461d5849088ab157422a47df90721f7a41bc839106d206e41c881a901f20e440747d390721f4a0efc88703bd1f6e44387da90bf221c42f482b910e21c23e8c8870fa11fce41587f28f9720ac3e547c190561f02007c87b001d21ae43d886a8f9321ec3e448af916222ba42ec8b110b9202e458880a90cf22ec43348139176204a453c8c5118521be462886e90472314411488d919a22323d9c8cd0f6521b6466886c90b7233442d4821919a208240ac8cd102921de45388769053229c414481f914e207a429c8b710a51f1e45b87c6903b230440e488b917e222a3d3c8bf0f4d1d8646787609127234c3b0489191a21d82446c8cb0ec115fe446857e9117222c2bf47e7912615fa3f2c8910afd077e3f281de8fc71f8c0ef47df8fce077a3d9c7df03bd003e3d9800e8f5f1ebc00747ab8f56003a3d3c7a7001d0e0e22c842a86770e0c19d433d87060cf228ac5590a29115e2ae8456882b0ea420a441987521062209c3a9082541b625e906ca30308cc8c0516f871645ba1ddc3ad077504fe2b0813ea2870e248a151578abe455a894c56322514576119915ca28f0e2c8a35155876645528c3c20d222d44863069120a2171a7c88550d38b56434a86bc05f21ad43a61c190e8a1c70e9c8714299871e0a62233c56508cd09d6119827484f308cc13c4277846609da28ec5610a3910ae1d8842a810b08d40424311871a0c4218ac38d06290c5e1c68316892f0ecc24b435187160d421a5c38b06950d261c5834884ab08c412a427b846609ea845c0a721150b0611a82c0858b08d4162449f8766)) (q (ReplayFast.packedGroup 6 0x169460b92c1085a10f411d8c2d0fd21fc43f68c631b46369c42287c91b5b22846d64d938a6642aa616cc1704ae35946118b9318f2169411d8d93185a30226c9cb93184631e42d2823b0fd61eb43f887bf0b820fbc02a85e70cb6364c0394c2d8fda22843f887c90fd221146bd843d085a308c5c98c790b4a30d46168dada156181c92c4d9381c634426b2cd9318462e4c63c85a5182e4b046d785c104ae30fc1f780551aca4b5c11d4d93887e35ee6118b9318f2169460b92c11b2601b411d87e90fe21fac3d487bf10821eb46d68d7b26264c3c2e092d49b27308c5c98c790b4a08ec6118b9318f2169460b92c10fe221046c992df182d375637385e89b274b6c1db4c23982e095c5c98031006e00fc6118441181131e660b8257259e30ec63c8dd5215a364c6d688430fe64b645c950ad888231e26eacb93259e4bf42d5844d1bc131e69678c791bc23754967843f25f937569678c791bc22e4c61d803104764b3c3f888411b5a10fc6c94dad972600c46d64c79a59e31e45c98c3b006216ac97d90ad1b7e026498587e90fe21fb442287c91082228420c80bb0c5a14cc6ea843d1b2636b66d683b6a6172e4c2d592d9806208ea856d2cf25f62e4c63c85ab187600c496c8d2f0476025c3f487f10fda42a43e488a104d202dc314862d0c821e0c85687b6a5f718243038d2f25b236fa5c9cc1704ae4bec5c98c13005a313297dd2fb17264c2c988528ba51600cc0168c5ca517308c01c8c0897272e4c94593118882336a97fcc5325b231a25c9d311189a33d49458cdb259e33c460b92c119c24bfc6668609085a33940f78773087a148c6758097045a167c2e0838d0712095c6098cd300aa0fbc98a87b90f86225444e92f319fe17a4855832b064614cc5c95315874e1ea444587a707921a0424681050996127c67352ffa5fe305a8fcc0bb23f242aa989cc2300aa35ea988d28b087e336a987cc2307de35ea981c8030f9233fa945d2cf19e2168c60b92c104ae4c0c1db883d0f5a338466986e7251536b69678c1725820fd41f48daca61b1a4c8a053018c0e4c0295ec7272579474e11f91d3076d4c2e01f803318254c26084810b199e4a7c6734d81812e026469192d91b014c1e173823e8ce319c430153058066210c41e87c10f5a01d419191368ffb1ff41db530387ce0fd461453018cb618a297fc38b071a0e3c95fc277257e09d297ed2fd0b4a168c66d52fd9b2616c467845e58f5a179297dc257182d4be61c5838d02260b2297bd281100a1eda97ac5b90e821aba974c03f25d208fa979c05500e935a66b48ae8a5e3164c35852ef9a72353e1668d4ea5db004400e813aa5d71d0c35b52e98fd61eb494552e785860b042c692e5803a0952971c38b071a36746648d38a5b70f9c1fa92daa5c3025c05b52df84ae308a96ec7f304754b6e12b8c289acb00c42e083ef00aa1ee43f4889500ea08f42f483291ac94b661c5838f04fb187c056827ca5af1fc43f587a90f7e1eb496ac3c900ea4b4e27a85e8a5a3182444552cf84b2305a966c60d056d4b2e2d291eb04794b2686e823aa58f157406881dea58b268419089a2a587003c3f852c1871a0e3c6f1c5d900d209526b4cd690dce1b946f14d699ac21b846b452bf8b16006c12a52bd8b5608fc86c90aaa4b3026492c80baa57703fc15452b98c5222943f98238a41f483c0d552b782da01d295ac09925671fc43e480baa56317041e252af80be0f7a956c09d0c1a1062955c09901754aa60e4837aa54f16f420283baa54b07241c5838925471d141bd52a18d261aba94fc38b071a4a7608f869f05914a1e94380b6a5372f4c1918b96a5330e3c1c492958cfa0aa2948c38b071e3422944c38b071e477a680c1c306e9332634a82c2982f305c6644b6986ae2da267fc0970175305e9448cff182e0b3468052878f8e1fb268dc693242134561f883b6953307148374a8b951a2a2c1ac8a989a13028c13a4d0387de170402a83c8982f340460b8d091a064a4457492871a2a097c371808f1a364a4e2de83baa50f07d40f39287011e05ea948d2930c024a1e2db81f503ce4a1a945c3e70b8244da688c38f07120aa2684cd09182d34362e683de9a1334043b587791a12346c37986e515d134266808d0915d21b9c68a85b50d6a1a4c2518d0c9a1307d40f3817b0ed61de4645c25d0ded305e68081f5071a1de41c48a1b25164a5430085f12522344468183f307ca305c684805f07be137425e8c8b00864a5e08a813a9a230e341c48a1b0c0216d4851804b191612e421e8d10a52b0e341c48d0114364a4e3b587790ded4a461c68389251f2d6450f831f16d54a360808090a5170e341c48d0114361dac3bc86f2a5130e2c1c682c321ca48c434a8d0d191612cc68d5285880e4a12943d0a3250a012c0b952858b6e0eea941c69322a94a063208662975b2eb45b5835916cd2eb61ae8363175949fe40a882ca4fb1e448dfc20b237d49ee5478b7f06be2d9a93cc49509c147c634e91f0a4ef1d9426f51f381a247ca93ac15302e949ce062821303a149c60cd871b0a4149be3cf86f281ab034c06a802aa4db1e7c906519ba3360e6a935c1810e060cea934c7850a56105a906c2170ae143b6106920c8fcf1fcc3f347d9915e1f625b9c0a3046643b25b1c6c106461ba2182c323028e1b041824a5d94ba402c372906a94bb) (ReplayFast.packedGroup 6 0x20446718cbd03ee1ddc12b8cf71ace0c5468c86e30ff6170c12482f71a85338e9958dd103ee1ddc0058d6704ae33dc18a8d190dc61fec6a182cd0d1a0bdc15a4c078ac6159402a80531b6245f468c4be7838e157c2b093488dc7359c65e87690eee37ac37886e305ce2ba241fc43d006e00e466f46df88862262321c61504f5182e2d292dc8bcf332c8be8ce2891f1a549714149913232ac0a4843d194600e465e85a307ce0edc2218cc3013220fc450855f0ac2123c0cf85530e3a42aa247cca3007232f42d183e726aa0eda0a4c8990292454a245c7a7091e222a0a4c899195605242b28563194e45f4646822b075232f49a985a3007215541db88410886330c30387e50d02453c2458cb08aab158c2b283e307ea0f6c02f8c108293329c0f481f101621b7c0e5843d194632f40a48c1100be2f9c8888cc70b021634123c7450d6d052601c85a30aca158c653917d191a08ac04c83a926a6301c2aa805307ea091c1db8cc7107620f49949095108a1e9c3d68cb1049210640a4810d0bd2179c982860b0f12190a36fc6df22a710f465146df997a02642d1803907e20edc41d88450832181c36f8cc297cf32f41f885650ac6329c8be8c8d26a6301c3b485550eee158435082470dc21bbc60883ff17cd1b7e2af85610aa61d0425d8cc6848f1684029802d01320fd41db883b107a425442287ad0492091c20c84150bd2179c36080d10c82182c36f91d708ad226644c9153266632da9a9c5630aca170c2e08c8d22fa329a999c4b7198d4b4e1fb83eb18224d4c65351539132454c99584a1096e374a6dad32b1b1534762b185651a3a45f46da51539132377c99584a51b9929fe689917d1b5522669948a7f1132454c6e684a31b21454e25093291b5b12d46c54c338c2a18ea44cd329197a16f402590a307c610fc20283f908f622646dc84a11b7922669949153094237446198da50b3e00b402a85c11b5a212444c83c89b5b214c6d648998f7a226496993329b5b1f1c6d6515381320ea49948dcd1bb630e46d5859f0c0e01542e084cd07922124423885308323734245857f0452454a6f3c28904a929fe99480b103d207c465b8cab039a32c4287855f0ac229fc29b8b389baf00dc11d4d9782260b1a679c5a50f6932f665e8dd719e64ca46cb4d638aa2073a679cde70ed21ddc3778d630dca33cc57450b5a16a10629aac8430f9602ea9a9c5630aca017c1fd83daa6a315842b2934f815a187c215534d82264d2e34a82c6a6931d142a953478e3a154a9a2c01b01914d0e19f8376a683158c2b0910aa67f158c2b0856507b20f6c2c5801b08554cf6089813aa6771a5435b51ef81a247ba6e7c637090d33ce1738cf29b2f12846e74cbd887a32f46cb5171a2e2105a65ed33d267632f299ed32b0946373a99dc4c70962379c9948dcea6731e4431f820b266f464c1cd53358f1e461c8b8d1710cc9464e8c98832a667157c2b2807500e24cc61f180e3090d476e8ed8728a65f4b2403c532d89ea2e22995c5630ac24c9a994c693229d4c9e08a8498a2170ecc8854c6798ce45f4628532580be0f6a2a7c7990a9e4832991c71b03360d3a8d6c06923594c863ce86f6a63f0fc42d18dd49037015c1234643848e092432186c110354c762e683dca18b1f24862531b867e44e298cc70f0a394c5e1449246a62b169411d5313a3d208ea988c453056d4c3e04c80b6a6170cd416452ff8b86014c12342b78132181c15b52a58c1244ca951c7110e9549862e1923aa13b17041f785e89beb0f941db4d9d8db24982639c0990c0e427415b4c6d806e00c46fa4c5b98aa31b41698c5a98db31b462dcc5b1b3a12d46394d9d87160e240e392a298db00fc2d8823f0fd242a44088d9d25fe211484a8b9318ae0bdc98582b50af615e4340868d049231b400492a4a6172e4c006800b021a092463685770d264a968aa850d0831367619b912118d212d42518c7318da1a4c6c6c51722a932ce3c98416992716c401f823e988f324c6238cb2998b16bc343823f056a20443f44cb398ba327c1c58389097e12e46ce930b1b19311e6498c47096a12f465992a509763312985c1c925454aee1c783890cfa4aea97ec7f325f716c401f823a9927324c6b684bd19314b8e3a092df8b721ada649cc9318ba311e25e8c4699272bb46568c93195a34e4169838b2522339c69152a985ee0cba67cc16700e9324e67c84bd192533e667c84bd25514b6e17b8ad6a5af0d6456d52a9a522323a67cc2d30716339e19b8ad8917b20dc45e4aed995a336c5768cd299af1e341cd4aed989a2bb4673838b0712335c64284c32551335e1c5838903860dea576cccf17260bdc1c5838d19ae4a44666833715d9339e6678ce719ae0b2c5c982f719d70e3456b4ce799f2339c1c5838925ae33ac0e48374a5af130c642804725ad33e625784a919f21d1467552d98b064bc296bc1c321214aa69548ceaa5ab0ff43014d87a12a091a656cd87215a12f494f838b071a332465684af198919c62d986709b0f42b494f8d87193e12cc15592e2a59f014c0b28070a5830bc497152598c1218b41af9120a15b0e2c1c692309b5f19f43014da780a601d26d1c24100da097a6bdc015003a4a326b2c0ff1a2131e61fa83b698c743643144c2d87de4bca5c9cd7b08822e4a611c629182f4b744524b939aca35ec6118b9318f2))) (q (q (ReplayFast.packedGroup 6 0xe5a532c50109f229929bbc341058d497627d925ca6eb127427053738d82051c863534580224d129b1d36315f20c64589536b9e4e4dac70353718f7e200a9b7c1b701914db63fc884b21c54d669ac8e0b07ca38329acc3ed07e63d1293fc01326b13d4670883e91ea10e5e182927f072d4dae1f48f28a6d31ea41e45367805e382a9b2c34504f54d8e18e832715dd4d868418134a6bf0084064535d84960c5205ec24b236d02e605e8003017101ce01980728803100402f931c80e701cc884d109110d4d6e04980b6915b22e44564297852e1962582d35b06c60d54582535b95f60d7458a5359803602429abc11705894d5602f83dca6a7042411752f78406497a8a7c031229d20fe2d1883ea57316ac95c48c58c2e2312461c5a911854b8e36892e2a207082c8814c5b995a316a68ac0391a2937d601c8df4998b0b6c662525f8a56497a974c64125ed48062d192e8a383082c8e0516d8b924802533d16d14cd37ae1068deaa69303e491f4d678076359a693c5b91a4d21c61148870a63f170c98f53478b5242aa963c387258d43c610690f0a31714c48c54cf78b6233da99fc031262931b601f8c6ca4f31b4493c526b86be49aa928c54724a146ce10091b2a667087487e487b845a21ea998c23504664cb61bb837f031e0d42620c5a318814c1604b860904d14bae0e3813ca5c7166c2cc8b9900560f4c26f52dda10604f2917c6d9245d4b4e2e485cb0efd4aa616692a890bb105c42e8456a5a30644290526585ca0ba4708521d80ce0f6a90dc1eb03c60732900c60f0b6616728e9c5d107b9470e3be87750ac6056c26f915380c607e2534d15317d613fc534515389ee13ec52b51038726440c3db503fa07e0b6c7e2514fa59201c262dcc5b18b923de8f882c691eb23d447b859ca26f08041058207133527fe09489fea11342240968127143942264fb812915192ff624485311e05299e8448a67211213a45fe511f8c7e033c41a88330fa2217c45791c301d94446327859c9bd70334847918691771e4c45d4d5f819e18fc22b4d59844648026a1c0a304f5319e3ca86ee98b308541d14c518c7e4cd25efc321063e299a343c6870569143e6288bdf0a1e176c62c8121029210f463b4c598bb634ac2aa4c5189422f7c2ed93291a8631c25efc4410a1f319c1de85db1a5605242aa932b18a2143c12b840a8a1f1ddc2ed87690dee0fac2b185611bd61b9c6ad8c59099a10cc2228bdf1ab2143c6af4deb8abe158c5f4cbe309c62fa26e8c4fb09f223026e2c6950d6136e60e1915a9b631a3463c4d9b8b72361630a8d269acf0b9411f4d138b72447c3a185930c75341e19f837c98a336146838d6718a2111425a8d129b0b359c2208c509acf176c6a1c1491a5734ac69bcd37097a12fc6d04d37894e34ac99484bd1b1534ae6959329087a12e42538dcc9a5712e425f843d1bbd338e21f8dda8bcf158c2b285e699870dc43a64c6799c6319a655c0ff22b5319e2ed814918ce15542b18565265632ac695917d198635fc25484451b55330e2ed8cc29a57176c2aa932b195605246338d2b1a0e12a42228d129a57112c2508d1299c712fc2538ce29a4f1d0c31d4d1d8386488a68cc3ff182d343e0e1813899c734749948caa998705242208c669957158c2b28d0f22fa3692633c5630aca319a648c0a304f1312e2dc92ea982f158c2b293248fcb1f9416682df1a6d1f966a582d31a651a16342932d14491a162768507144515560a48c4b0aaa111c66145558292312c6718cbd0d0a15549698ca28d0b32241148c91182e331c3428cbd26a616941d487e5108232ac6518cf7807e0eda655c1490882312a60bc149189632f46558c1699e700fc8e94cab8aaa33dc2de8ca2982f324465e8c890b4a305c2de8ca3007e33cc1db4c918c0e18246559351192133de1f185551946337e02490a2982f305c6448149189632f466f84411945338e2198caa99bf08a42d29353075600fc1db883b11161a0441e87ad226e1b7435a46858ac6158434286871962442c64a4c79845a167c96846e3858a0d420a4c1490dc6322260bd329196105263718149085e33bc60b842d19bd305e99584a919d1226690d9136907f0fc490e46e3829232f4371883f0b4a226401b823b0fe221041db842d1b35301e010813491330f8c99f83eb1b6115562aa83e7194d20fe41f8037197a169444c819f180d226641f8037197a169444c8c07a18a33fa44cc149107e182404b8037197a169444c8c070475226630480370b4a157c2b28c170c5218b432d8899085a364411d87f10f9221049709331076d305e01b85a5182d22662af85610a66499459c483f82924d446489351085e10b46968d2709524cac69546e38862052236fc1130269052644c81490dbe1b8c63c883f0132181c65e859f1a321c7431688a31082301c6718cf69a3322640a486df0dc632f42cf883f18f202643038c0719c6157c2b08553033e02ec3e5884319ef10f468a8cde980f157c2b087f10fda1f246034ce3997a1b8c41f859f047531e69958db9094610f46c24c4187ea221a603c8a1017618b40cf93468dc71b8c01b8cf68dc732f437188430fe6338a371c6e31882371465e8d1919ee301c04c83a9045216943d3823b020a1fc43e48d43009631e46cd4d43827a067c05d46e3997a1b8c68cc7e919c74c5467b46e3a12a) (ReplayFast.packedGroup 6 0x4dfe36c937ea4f3055c93c52518e2e4942922c3712489122e1d5848aa25f2eec8975131977644c2a23ce891d0a0f9c7414be9a88e2fa28e9c45f23a5511e27c9446a8cb138c27d8a0ea8c7017c8e945c98b9219628bcc3cd245d22fe45f9179097a128c78354618b760eea679c5b119e52afe55a84fd157d46263c791890cc550dea1b9440852f174c14b545f963a47545834f0589fe3c12a2ecb0711762c72a2dc5d108be1962a1cd439161d51668cf9437a31a50da966c09d2599515e25384b920c13c0e25f84b7094a3c0a7a9c4a31ea551562d68f5aa8a73b5477084af1db151462d2906aa89f16a42d18f58a89b16942d585b12095512ea2584c70962400aa25cff509663fb2a24c047282d511e2738be0a29f014c8a751718f1e45c20cec027046a45bc0ce4a31864228c2a22c46521ed510e524817a9caf128c25d8e56a86750cc82784a5208550ce25184bb20c5275e34f89d6a81f00ec700540d8b5608faa03c5b11c95394e2d4817c97c7394c58349fb93f62f8a8c9c79123264682729ca7906ae2bf25c8c32317212f8ea07940697bf178c3324a5f94be503428084e917c525963ba85d12786500a3becbdf28660cac51a477b8efa1dec72948ef91de2592933cf03095e3bd292ed25d24cd51063c8839aa87f16c43da541989be0472477d419065623baa1cd439150150f60b38ed2a597170c965543ba31a467aa1cc35715fd4f668b793d9228d50de3c8866297770ebc1d6840a93f7503c103820113f52a8e5dd835906ca2a8a5ddcbbb06ae2b02a1ac701030614cc28a543397be2e9a4b2c965120150c6a18835906ca2a92a18cac306ae2ef2a0ec775283950be2dc8dc4a70717449c1542d858a1664524542b83d607cc0578a4893bb27741b389cea853015c124542783c615c2a12c3cd09c12abe1ad835d155d508e2a191b0a843081c0fe89b0a83f11146ac541b96ea0c745cd510d9da63e9c16c8f2481cf443407352c5a83628f24ebc11f09390f2e02b83ca93570104048485d90ba4b14195832313a921764ed89ab063e275a3c2c78510b926d64da836306ca26ba4dac9b506c2274aa0ec45f24594b269648074a8370ca45b54aa186ba2a82a0cc8ef064223aa411c2ad104525964b2831f12a12ebe5558baf06be2f42a0bc115026d505635a8748a8271a5416254118f161e345e649ff825a27fa94dca370642291a5d4cba92535503e1078203041227da71ece3d07e20fdc71a4e3da02e0fcc71e540d949e139c52a4a5f89fe13f42728a5ea81748bc08e54098b6a4442a01c5d107b10886110857094a71604a014a1d943a27dc1b38a4a823b047452953b1a7824ec2553c35506c20d8c5535407948a07f455553f586560c9c50f4b9d864e2e725dfcbbf09ce4fd2898d1310ba2102aa02c4e709fa2f82a01c5830cb10efe193832116ba2d6c1df8b58a0a716a40395051a092419c1f39052a08f41441f49046a803028404f81f8a7ff004400980e0a7fb046c1a082c0a7f7018c1ee53f98c3209e29fbc0ab03f1470e3b38775245a470c2b853f589ca2f025dfcbcb09fa2efa8e1c5d123854fce4fd812d14494fc600d83dca7df050418b494b8c3209da477c8ef0646252a400c36110014fb627d84f714194fae18d8aeea7d32494490859ca7cf217c41a53e5803e0f729f1c08b02a243829c6c1131531192e10e84830c9619343b38775245a15c48e1d38d23852b360668acca7c316342c98658a7bf0c9457453dda7ba29c41ab8ad8a7bb0d841aa8a74a7b71ac483a53d9832e09e23eec53b0fb94ebe9d78a1709f62d0a9ebc60f0c754f56118823506214f4e30c8c90a7a314ec411d26b06be060441151118b92180a329c65322214f3e541836516913c162728a0e9df33c142518ef8a79b0d9c53b53cba76e2c642738b20a20b292488253c9a7922c8427f8a16a793140427e8a0ca78f011c09b53bf8ece1dd49df53c582a6022c87053c389ba13640ad83dca7830ecc1d784d8a77f180437b48e991ca23a42ce4931925e24c42ce53bd90be463a9ddc709031214529dcd3b9168613ac59a53b98a0613c459853b789ca13f459a53b59e9e0fa47a453b3a726281409689f0a7632e6426f53af8a024eb627c8a12a7571a4c35a51c3a6aa0f641ee9275003a470c0da813ca75303840fc53a7840626c29d2c5450a454e3e26f938f09b14e8e053827897db2fb43538b7ea7431c040c187dd8e521f740d5539f8d522ba29ced39d06560c9c502539d94160ca456d539b8a9246c29ccc33f04ed4e5e010801d01c14e560ae8316952f049c0948a96a727049c0948a70a2e745cc20b539186de0b1a5d4c32b063e2ea29c7c15709391eae3dd87aaa71b00441ee538b8a4614740ca9140a7131504291538787ea0fbc7a25385a106057a997c031265d4e0e1e68658a7030c9418f8ad68e3f1c7c44643cb8b8e0f2a86fc031267e0fbc02a90dea6ff057418a4d879b0e1fa29bbc01d012142f61b8874e8f6b00fc3da4007913a229485487f3000e08ea40dc5c7103540f608d9376916308041b288b09ca7046424e47b58f6a33da725c037218a4b8205cc037218a02e20ebc1d71ca60f9472541d787e60fb481e41afa17a10620d6c1ad03ae06ba9bec03b047507260e4837ea6df02849b7537b8a8a1d22532ca6514d613ec601537983360d421cbc78d040e)) (q (ReplayFast.packedGroup 6 0x34ac04c855f0aca052420380b701c610fc24393011bb507c60f88ddf2652128c6e641f1898e12bca5d8cb6821331dc01b82290ac6158453f81f11bbe16bc0848dbd26a234b404b823b0fd210b46c883a50f4e12bc08284991b9904260f88ddf0b5e31dc04c83a914fe00dc114855f0aca08ec3da87e90fe236443d387c90212052405b80e3298107c60f88a7f8ac61594029805514fd1ebe2668d0283e331dc3b881f1297a36f49a88d2d012e1ed46c885bd265237341d587af020a04240868d3f196d52f663b83a901321ed46c887af021252f269fcd3f00964d3434a813d069e0dc435b47af806e08a42af8565001e1ebc3f887c7267e02dc0718cbd298319f42018486a97b16f463b8cb70292012c84f47b58b6252f43da54bf8cfa121aa5ec3e30ac615941fa83e9197a06646d554bba65637329a0c0ff2445042e2d986730c75042608581091a7e4d046e651e98b620fcc3da4d878b4a4cfc8f4909c90af361c11d45318a62215aa5cc36f228d52de36684d8a96b0e3c32a877e833317341ec419583320652a46c041291935d60a9914a993735d46b784c31935471e38991c70a4552ce86194b193ae42da214c7130b3a10a429154af8d221a4c96854ab83361c5c24d94aaa95b066ca55c71b069952a610d83a2a94f232441b8398a10b1b34842549f8ab2156c6c18d8918be043424888632911471e1d885b9293d06560ca802a8927124c36893c28e2f066c8e347138e261c5c2ce54a58096428aa51c017004e04da603c013180d52862e586d10b39000e2ae85590005527e309859ca93b211c958484f8072522442783b6a93719ac3bf54998aba156404e860d0835525e2ae85590ab6155c5fd83cd17e952563f99466a92715642ab85470a9a2f92a48cc730d52434aa47c6092351000e42487a910a620ec20a8003076d52262ae855929115236052802a81ef0284a0090bb01ee26aaa45c55d0ab2181c20952b18aba156c958548981321052870c1150055061602a83c6813742a404d826b030a1e9a2f5c6e707ee17aa03dc07b21c110663038418938703444e154878d561ab43295483871a1b3c3bf45f580d252222f6c5f50bda1672839d07304a94ed6a4182f105b63b229c3d487270e4ed2a44c5d907b9521e7078e0b07ce3832a42c6d509bd48e61a39238a9073ac416e8f1ea90347c41614beda73e2fb2a3fce1f07ca38724a4d39f13321a9c4a4539f8d464e7a34bc69b0d2e1dfaa3ec6d10efe1a6c270547b8d221a3c3bf54798e220d428a8c0d122a151de2d986028faf1f5c4178392a8e71b2c364859ca1731e442b590b921e517de10585f68bfb17f4990519ba61e42cc15b45f7a33603b22f7c5ef0bed51be387870b0eda319c356938f07a243e22fbc5f721f1508e3ca8748a82b1aac63340798d9a137a03bc079000201da9f2c5b721454ef61ec9403276f17543bf5331a5a6180a8f1c5830b26478a978d12503994b0e2dd90a2a4fb1e7c2b85275826604c41c780db03f206348ec51e38e1a50528ebc231053146fe1059458a36b478c18b439ba36a0e3c1cd854d042e157c2b887650ece11ac23c8bbf026204cc8df93c102a648b489488cd01b6219492a8191031a45548ec859300d251ba8dfc2170a9a15c43cf8479279546d62a6910588fe356424082a897bf018c1ed4bbfa43605da5d6c20b07312d6e1058791164b447c1cc48058c82198c402828693971e245ef49c38c8e47cc961828692e714bc24490608fab05440b9412f807608fc3ea812e92b716e4978863a927b1a4c24b48d9a77a22ca1dfc58d0c050e6e06080c70a9a11fc10b855f1ab215c42a787630ed61e7c2358479088e10cca11839b075e233452483bf00be47640bb43bf875e030406388cd149249d41df806323b123362c893e487371d94916876b018a030406380b107364edc49088cd11b2236e56e8b0706c62c8a46cc9732885233606280c1018e032c1df947914910efe06088cd02e90e6e3b2922d0ed61d9c3b18781018a03040638bad07360efc03f806d016251dca3981f906a64cc452488db127a23648df43bf818a02c41df49598c7e516246cc1d9019e23648da80ee91b3256c4ac9104877f23641df89c3019e2c942788b2a9387272427889c0877f0efc1c091bf137e271c4e489c31382272c2ae863f231e1c0435f91d691b30d4c582818f28e50efe58584f116250e6e3c087650ec61d9c916807f01c202f403f80e103e6032c03680b1051605dc31081c30262490435982c120ea2ba446c80e90f9a42345df820b10b620cc1cd8321077e2d846af8b5a91b3236446d91d8975b02c412b82a9236e2c1ca3b947b01962eb493e547b853251cc0fc823306a6292493e947991ba033c4b3547783d606c40bb4bad86a607b414581cf069e04c41608bad0d6641dc5bf527da37e26f24b9c8dd12ae49f44b95475819e49f2a39d0bb039d24964908925005549d693a921d02e951c62c0858b0c7550b611a814d02a250b2a37c27b05314b5e56c92d715d551b6308863aa8d717d42f690f8a587217c406450f8a1e32f25d7d2c3046d233606288cc95472a8c5d74d158b463452967c02f259d37d62d48df4852f186414b544f8b62513aa24c1c52891394e3118e52a8430814a1054118f1250429c4c70f2711472e32391caa8d300c411e54678b56375a9cdc70f2735) (q (ReplayFast.packedGroup 6 0x260ca73896908fa43c446f40258a4e16642c385950b1e153c4c184fb09f223d44c38aaf12ae47542ca858f0b0e16642a7898309f623d427c8987155e255c3ca82110052009400c894306aa254c92282c5285a1b3c4b5d1a102f6096c37b491d903225ac48e4ee789c613a447d497d8b32161c2ca858f126125ae2a684e508f22422487c54d121d23be272896a90330c0c495897d048e20643fb895706ca13942a5847912ed2066123819f103200a400c83b311dd25f6181893b923a24aa477c8ef094604f4773491d8b32161c2ca858f09c624c2477c3ad076622c625384bd202520661d683af0766404c2669010902b483c5d64303848e0ebc1d883b31b3a4f0426d94ef29f21aec3b2876d0eea05040f581e303e6149423388ef11d60c0c40c8815105a543c480898f12fa544448781fd03064b1c49d891d116254344cc5511a9de53e448084fb0a9a264aa87c4f92a1e53e428088faaa1f5434a8788e1a9f214042a688e0aa1f0ecca7794f90b3200a42c383ad0032067c3578137117d254666b891c91d70ebc1d994f929de3674475850112a15436a7c94ef2a1a240427c854b11f55436a77850109f6152c4c9550b8d9e1bcaa84c7010f0e1ca2975c0990c1a09aa123c029075a00641d9824725d622fa123c5990b0e091aa83c6cf06212a9e0c7834889230b7c64941ad8ab6156424840e7835a07fc07348ef874623ba3f3c2290b56181c3f3823e95172a2c5534c23806216ac6114baf8d9e2ebaa82c5a9110d53b6320863f12fa53b449d5109a21201d2a81c76d0ec61bcaa14c5c728513b1e37889618eda1d2a4abd50312c213dc763847d12ad540e2408ec7923a0aa423f896108f63b1aa80c0cd041a03aa847c5ff0de1105e106908f082d3b1e27b89568eb33b1c3ac54ff841a46224bcc3af0766156c2ae88f329ee25e2a7ed4fd13261e3c4cb54fd8f121e2c4c8491d85362472790cf571e420b44796472b8e061caa354c12d0d521f72a7dd027205a12a480b4bbb8c022eeaa7cc3af076653de0a984daa9eb0874a79c7990a9615c2a78c21d24f953be36693c0a9db195c1d783b101be119aa75c1eb03c6073aa74c1e50531539e1d984f709fe13f427288fb1326512c4c1522b832248aa81cc3ef2071539687691cf23dd1d4e06f8752a9c70a7c13c469b8d36125a5b4c21124a92a2e1b28a8a954f2a2c5538b6885af0b5c176875885af538c75b82d71d55538e16a82ef1e455386a7085090a062892a70cb7b0a0e287aa6fc15129bb536c18a53ff88c24ffaa6dc5d50db24abaa6cc73528e1535e85d81cc8e5714e4101872aa76b175436692ae99b74ed466d54d58c1e18443bf53a9a8024ea2a69c5b9144f1a4c35b49fd952e27f40968a26a98f1e5437b4b71823e42da51bca37298e0c7c18d8b70a9a3055c9fb54cf8d261272a66c0a701521882a27c7750ece1bda7a5d44d289e3d2c2cf8f48a9971aac356859ca9931e8469c54c7944e0c6452354c5a98a3b8c25d8eeea98b12f425f901aa5471e6c9514b979fda12947fa4a3796c228dc1928b96a9873bec25b8ef4a983175436683e0a97f0024134449583864f1a1e8c3af07a2055c24a54bd8976403224ac4dd092a1672a5dcf2f0dc23ccaa54c15d07c1515673981a51d69514e46990c2a897054c9fbc6cd09b94e56101852d082d4e2e36c939491330fd444c8c4099b7336c7a645178a2e275a981d303254937562e18dd4a56f014c95b448d80aa0eac3d487a7091a340a22dc45b21ed4e162ec90c304a94d4600d801325194c0622c85f4a5df02b430f8278a5831a5c24e52258b0636ba8fac58d0b0a180a8ebc5bd0d6d3b1e16d82ed05e23b1a3acc75905b20bac7e147599dde0b4c768453189121d6429851a18d9e46da870c5371175426e1ab91a0a08718b484d9120955f1e84a544a9f8b06164c35b4a8b95162a9c5578a9e9df309740bd4ddf855a3e9a6edc56323e90b268f882c89b9b41d45744dbd86820b22535d245069a1c5435b41d9975229aa077c04321c103a607481d901dd051e1c281470fbd36ae06792251abd108e211938a9b231c443e74d818b02163435b4d6d8f4231626a7c21506e6450a69fc275014e4fda69cc6cf0ded34b6a2594529a47169411c4d018be217e42ce4c5b98b63132677d38503f1336e9da8fc905b23bea64fc5b10b4a3fc22d1c5a328a9317611991d68d4b1a941794baf8bfe4c8248ac6cf06250cde0478178856342a43f494668487336c67783371b0200dc1588c9f048632b469c424397260e3416c8c5d04862b5a158ccdb066e00dc6c08cef17260e2c1c692311a7231741218d4f15ad090e11582b1055a090c48a8bae98bb0e341c78ac5055a2b1a19bccef07160e2462e8cad188e4a4469c8d23066e34046b64cef99de327c66d838b15b20b649604cef99b60e2c1c6923125de2b62671c38b0712340265bc459080131de01a81a3017530e62d58c6328cd305e18f8a1494ff420c02192dd027606d485d49a99df212f425390428f6b081c10589a88933182431641f1845a025c3d3410999de04240f884411b2107c60f887b5187107c62d8803f03e232f411d87f110820edc1f183e7182e36aa0f8c1090abe159407d8409297d04260f88d91021210b46de410983e2364408485ab19c5042663b8109187207c46c8803704761fc43f687c91142) (ReplayFast.packedGroup 6 0x8c483a898b0d42541c4ba8917125a263c4858918931b263448c86b1126e241c48d82350462244c4c5898f2a0e245a4c7c3191bbd263611a8233154d241e48d82350466241c1b28349031e24124c5c59b046a16249ed4987846a08c4a834907920e246a4bdc6bb27dd1afe35f888c91cb00e467f46b18d62261448b46b19226166c11a80270b1208cc00b90750d621e845578c59074604d40f0834912f6443418d88e4930b08d41188311061e1d940f183a293030604354491190be472a2e2c2630b8923f610d914291db23f44978911053a23b24bfc91312320d6c482497b922624dc1ae891892f3054c03c49638f1e18fc88c90ec92bb22bc84682310c7e28a4332806d0bb6097a476c8ed12ba235c488897b124e2444107863f12f2258ca2c497992f218fc107878f12fe466441a88330fa2217c4578a291abe1994016859f1ba125fe4b1891092f32444a3a896386a6260448c895f86aa244a476c91112f623f414f848709f6244414d88ed011e257c27c896292bf08c44b9495d92220a7c49942fd86720bec17e90c692ab51e41ba490d819e17da483c359123123f6488829d12220a7c23c88fd0a9a0e6c00f8017251a08c4483825e91f7082c3c888fa920f16242c8926d0c0523f6488829b122225ec23c829f120e23f42cd85890b2e164446b89271266246c9f4893504161e24592490786a6260448d8357920a0d5c48c48fd8f3e005c01180c908f21624851897b119a0a7c2cd8027003e165c4c39141131615c4a7881fb03c207944bf928d18ba18f43b7852108561144311895526b2241c47e9459286e0b7c48948fda946166c0139141121a23f44c289791319241ea51859b004e450448388ed12ba25e44af495592e225545f19458931725ec23c829f0a96166c2c485970b22235c49389331236241449b93e913131e44105911f2365261e3668079271e078c29f85709307082ca20497f846a08cc0f081e512fe0d424c0c23504660d241a581ed12ff1dbc62e497d83e60a624acc20b12b125ee06f865718b925e60938bfc92ef03fc06449758a6654224b9c60104bd25be23c90a29217066c48546518ca20a624b4c9690946129c76a49699db212f47f649678f1a17da4abc01928d619b24a9c34d069218746484951831e0d3c3b18c58929b083c31f890092932fac55a853317c9250e2e185a50bd124ee3c391db072924e627b84e5130117b600c87150e3217b2495c4bb094a410248ec4b7096a1284822490f840608040ff89d8921708d4119871b06a1240e00c81f301b203740bd80ef02ed24063c8933691f7447ca2048f580de17da478c3ef1fd123be71483e71c5d23ae1f483f51fed23862a594f0903b119c24348198f3a423a37ec6410df91eae2b591cf0f6d1e2e40e87ea8f031dbc3a646ff8f421e7415446fd84820a1a2ccc6cf062916561b68c588b1f09e41a74587806644221d9c36f05510ec637f86fd0afd0ebe3b6874c875b1eac03a43039c8e393c1f38e58830f0d7c8bb4029830e441a012c349069607843b183a28033009400c94f929de23c2012c3af0766006426d81e3004a4f043b2857129f253bc47d8501132500660128019005253c449d40298052240c23c83030f1600a2181c4e30051091e9c89142805300a44858019004a16642c383b107660c0c4c18d59043a15c44ab927d0f021d8c3cc8201130e14744c486af12fe0d9429d86a328ae4e8209bd06d1dea129c820402980520064012926d11d6009493684e309ca091c4b74029803200a42718025245616642c383b30d6a139c4c9898f22b226644a4897280530064477839b1305006601285990b0e16542c788e1103223d44c1801924da240200cc819121616542c785870b3223d40128029075a00641d98137024e41b477a890989423bca40cc8191dcd240e27284e712e92406280898691ff2e5c25d84a3200523ae12388ea91f308440e588f383d605da478c4fb123923be27c898691d7539c4b448e18ace16642c385950b1e3b9c27d88f491bf180437a48dd8f0e17da3c5c4e7132500963c5802512f921ce3c886648f17138c3c5402588f21e2c40c8025055613942ad854b0a9a14fc4bb88df11de462c273818310e625d48bd894d090211ac1c2814b11ba259c0ff80cf0fbd237e2728908903311e427484e511e11e2e49594ef29f21e2c40c88e1121d206640c850109f223ea40cc99309f624023c5c3af27821dd41d883b309b607cc23381eb0eda149447583850d7653e4a77950d1032237c3c588f308f653f447c8993131e26644cb94ed0aae1c044488885272923e60fe83af0762119c1c285070646262c4bd8991132a15640c1863f0e024dcc44680d1105a254449c48f392de141c4ba478b91f6240447c88f312f2240c478878b0e0211ec9ca88ff24c621f240cc4791031247627c890091bf53bc46f85050a12264a46fd4f929de23ec2818900903353bc40c850109fe25d240cd4f929de240427e88f0860716642c385950b1e13ec27c84f711ea261c4b48247811e2eea012c2470606206448e890b004a237c4a989890b32161c2ca858f1286483c47a4943955e255c1b1894292a7261c27c895291bf00944c485990b0e0eb41d988df130e1abc351902ba056128c80d48df8b32161c2ca858f241e23d455788df12ad483e27d89538a9a260a46fc5270a9a))))) (q (q (q (ReplayFast.packedGroup 6 0x196c0c4827f076624da449c9130f261e0c19a818906a6235c0ff889303061c0435448939232242c49647938f260a8c49947939cb2235c48d892f124e23b40c483530f2647048cc88350fa215ac016882d2202217c8ea864723e6472c8f791511126144474e489387da06241a99199106e1e4c2ab88ed070e224c26790e31092214c29492ac9d3b47cc8e591ef22a20fb4956885910a21f0442392f309de438a73cc3e51d3939d6151837e9cb311fc49941758e4605d2727c5b50d6d391e5bc84e316f5377e2d9863a9ba3519450984e9166136f603391529a0321cc0e64cf9930e073262ec211224a072a5fecf4305ba3c7206ec0dd005526063818980977702fc0618722973308348774b9789b248bc36882c496e701ac0154b258eea1d9c3784aa785be08e2545c20500de45a44e54a4980964a5a4ccd36d2851265e0178cf8932b17449db499384b20a6200cc019299503be00c80ee93230064680498f8032471a4c6c019291910a600c84288e270064389498b803252820cac0190329261e00c920a8bdf00642f74985803251ba4bfc01928d525ee00c947292bf006493a493580324732495c019290d24a600c9442922f0064a15407d803201f2329c0190ca5241e00c916c81ab006406a48e980324762467c01916e5233600c913490e7006490c464980321922402c019119d200600c911283ab00640ea47b5803243e20acc01902b11c8e00c8a488e1300645cc402b803200aa2cec0190b391a163428ae88d7f1c8c31546b18d9a4c822d1c4b71255124e320887289130e4454542d786a60b5a23bc06927090e5e2c68492850308741404357823636f219dc70f27490ce62d885a285fb16946b3407b829e01ea17dc20f0f690a9e364941481b7006413f88ed01b50a0e1019172850350748e140078b56001a10fc4bf28ad077e1008800833b0c7c1cb418983be241c10f819d0d6223b41c382350462154431b8283050247ec2ac8189054e235c066820d05fa02c419c89270c8e43b490287cd0282440441083170f6e43a417d8916867311b40ef42fd8d6206740ef87970c6e43d4011859705fa11b421542fd83be1ac431b847b05f90a9e15281df920e087c0ce81df054e0ce419d891b122e0d5c4979199105a20849398191125a48cc48943578902077a19dc19d0aa21ac219cc1df033a031411a8231033a1ac42a89081061d0a9e15081de843f0a9c11a82330d6245bc48c819d043e15449398191125a1c24240892f0f1e155c062908111da19041c3859b004e162401185970b2211bc23e8927119a10ac9f480d105fa188c331920311661aec42f918f26ea24a217ec19d0d6215442c4801721461142153c933054a087e483895f043d0a0e3588797033a18dc87a892c843f087c48d428188fe24ba10fc2a303bf06743588d4f1315067648281df11ae12040ce41df833a1fdc11a82330d6245bc48c821f0506246c4bf819d0306156447681ff019a0e1c15387b303be0a04416880d104e245c5d6839321d21d5417b87b6854f143411a823102820a9c17cc30f122d0a9e0a0859b004e052c4948483093a11dc46684da8507087c0ce86b1125a19e4131428191da03341c3823504621ecc4168bad0f1a541c49a42638f32479210fc8ed01c625d20cec97f125e155c4828203046a08cc358916f123206041ab88ed070e08c40ce8f131e3a0a0c140821f12661e3c17e8917130a0cea10fc23504661ac48b789191e3a0ce447682311e260a04141821f122e261c2ab88ed070e08d41188793233220d441681df12f6223210fc8ed05020a0c2ab8387131d06764978905040608d411986b122de24640c0835711da008c118826305f21afc153821f1266190429b8f71100a203414380cb131a06744968b930b36009c2c485970462164424e84fb1ede23a42448865125126362a286b0900b221410191168d7f246c4769199105a44048a8898c85f3155c11a82330d6245bc48c88ed070e0a0c14086bf122e0a8448d879323320bf441a82f903bd1afe476828105420cee11a82310aae23b41c3891b233220d40ef8141061d098e4978905040608d411986b122de24640c0835711da098c011801701920cec32d88050d7e39e431b8c391f811afe476828311ae03342ab838706721afc48b898f85fa1e4c4c3c2a312351afe2ab88ed070e08d4118938b12520a8c48d87932332261c41686bf1269201632d80170046032435882311cea18dc61c8f72867723b446b80cd125e155c101823504661ac48b789190302098c38e827f046224cc154878f130a245c4c7833b100a3d842d582ad23550cee4c289170d621e6c3c788ed0c8203342ab8235046645bc48c838705fa0cec17cc2f91f4d0cee3c785570f66077c43e88a9104e461c331833b0a4e188c37d874e931f23b40668387046a08c473a8e7905f648124bfc23504661ac48b7897e86af0d5c35888ed05420a8c46b8905125e24cc88e86410f1e203488088851152461c9ca86630a4e24b4311870f0f9d0d5e497890711da0d5c152891b120a24cc84d882d220247bc4c6c46f124d0d5e11a82330d6245bc476891b120a235c1ab8181019a46648ce882c931723b44bac27f0551241e11a82330d6245bc48c482f897a3cd22e2c355131d0cf619d85c506791ac648986b1123624dc483898d120a46cc41788a7046a) (ReplayFast.packedGroup 6 0x356c40384a31aa51f0e2f9859c8f27143c2af8563144a1c862718a228e0b163435a46c58e420f8c2f38cbd0e0a30ac1f98d7e8bcf0f8c1f886c48aab00c46d3450f8aaa143c6b585e71a960bb466a45e78aaa143c6b58cd505e2325c28a81090eee1da43e18d330de6071c08987928a1f15543e18d330a2a04240fb85630eee159434a85e7197a143c12083150ff60b1400e87d319aa1d1499d85810b7a0f846a98d550fcb0f9ca1f45e78aaa1f0c69985e70b6a1a5428a81090d6e1d143e945e78aaa1f0c69981f70abe158c0f487770ff6179c18a47c38aaa1f0c1698cd48f871f0c16c855519a91f0e2aa87c3192e15543f28cd4901f004491448078a2a10f408447e585b614540848be70aaa35aa3e1c5551a95198e4d08319134515562aa88250a2a04243f28cfd05c633640e3866302261da43bb87c28fcb155441286630226145408487690eee0b9c16f8d79038e1f0e379879383ee157c2b181e9101d198e3c987c31a8d179e6e8825b02f515563bb81f70bce0c542aa82590a1d179e2aa850f0b6a1454084932903ee158c0f485650fca1f4c0bb8745100e45f412d85e7196232246538c11059a13340b683ed10c232522f3c5550a1e1f94403825b0a2a04243e9874503d207dc0bb85b52652158c17282cf19d2179c60a8cd10cc613341f688619b8a18045274807991a0b9466545558a2a042440387d3104a1d1443082e5059a155464a85b52675218640387d30a2a0424412874519120b3c66886950ed21ddc3598e4f0ded20964128cfd05d23222412c2e505ce331a403c77703ee090418a87e50ed21bcc4128806904f010c09e482583ee157c2b181e91df2299a407ca67027a010c0bd48078eee07dc12083150fca1e4c28a81090242052440382e719064e346a348078242052428a8109189e4e3466847e58a2a04243fd8be70fca33441658cd88fa71f4c4038c9705be3272403c2e505d6352a3e9ccd519120b8466c47c385ce33423c9c2d1059a33f23b8c31b17291d8602181348e430fb41f28c268e0b158c2b281988d8b0fac2b185651afe0fdc9928c268d87133487146778ed21ddc37b466382ce05a460f4597887e1d3a28ac4a10a2a4ca46d68515265216f425c8cb10096428c2018441029231c228ac7690ee2149c28a87490cee165c99584b7198e130c3314677895612a4331c43f1b41165e6e984c1087e362a2b0c051075914be3798a668a2b145429785610abe2d1228ac5150ac314a427185630ac22cba2c8d0e9100e454228ac55f0ac22ce2289c29f04e9144624e86930e161d32268c54d24d9133e33b949a892b18cc31c897a88ab140427d8bf688232f6c5ee85071499103e92181130ff6468409d43c9822612521d9cb9702ae136a19ec46d0551007e00f8469003e11ac2cd85890b2e164449084f712610c5e2ff86f486030bc476242ff8e1e4dea17cc6cd0de5089ea479466828343fc3668c8a81d71e3c332409b819a2e6200fc8ed0f26007c17c88d701360834066878f0aae1904430885b101e1f4c454911d050e03b407592810cca014c01686090b3e0fdc316889d114642a484a87bf0f924a94930807519fe06040a3409b8f260be446b8927003e0834476878f0aae19048e28d5f05fe026c8c485110a260c5a04dc8ed0766103c20883a9019a089c0a09187173237ac628887d005a01542cf85c110da18b486a889d0e0a026c2468514828323b41d9852d0a22144c19e820d11da03341de878f0aae23b43208387046a08c41e48665215e22cc45486bb099e4b1c880814106020a1a1e4c59f0b820fac855889d1146227c3d487c90f5a33fc2f4800109da0f221d9c411041a03343c78641223a53944069101110a1f44454939501da4a04332802d0b3e47e218bc3bd11da19041c3823504624ba4331920311661aec26792c702820c06180831709be253a19ec20d11da03343c785570c820e1c87692050f9a48242689101111a0a1c180899885ff235c3c982f9124e471400f88ed0f1e190419e880d1166447494086650b3e0bfa19ec8ed124e083406687d101d603b43c791c51abe02641f684e3019a190419e88a92202447414392ad214a438a19ec6412502199420c90a51a050bfe956884521410be646b801f041a1e4c3c788ed05f2430406686410cc622cc3e880ed005a22a4880885f03120d4c92f88ed1d3a249a17cc92705f208343c791e112ba220a17cc8ed0c8203343c7892705f2469c47680cd0c82083417c880d050e447431286270f1e155c19e88610fa603b4075805311aa0bfa19ec8ed019a190417c880d050e447431286270f1e155c1c38227238a357c1d4809d00ae0cf41f782ff21da37ac3e6852b0e42223422a86c50d86266219ec8ed101a44748e2809d0752357c0668641050e170c31286270f1e155c1c3822717320fac2958721255a115444888510d7a225a17fc82703120d4c4768387044e00b49818cff0e061f0c448809b06790be6312820d110a1f4442f926901da03ac01691c5013242d200fc2f9125e007c482854d1ab10be647687930cb625d200fc8d7003e1e4c1d98927126e1e0c2ae89190e0606040ff88ed019a19041c382350462257441287e30ec249ac0a082ff05f1007e3c9801f123624bc449c54b1ab1007e0c48353004e007c0118017124e24bc5ad847912490ece47687931126)) (q (ReplayFast.packedGroup 6 0x394c7ae4e9b8b6a1cc446b471586a21c5474d51bda1963c226c2c615186636144bd873f0de546ae2d9947728e21cfc39a88d6a34f0294310519d8eea1d9c37947198e2a1c644c84b7196e2430a8c7c5cd2909462e3bc81f509bd45ce3b69172a143428448d51898e8616e48bbc92d0c750d1e30e8346a2e71884862516d822e334238dc71b26f145a63658254a2a71e84526514d8c7218cc862415f8036057a1a3c34704ed44d62c0889ea233514c85b4b2f8f422cba889c10907bd441e01080e0a1f322a435a85810db543d63bb889ea1df4b9416250eda18a171a16ecf331e360b7475650e98f2a22727a2c4431ab13a5e87283b29bb7130c5cb4d37972e131c8b3477196de1dc452246118c221c542ce49cf9bb61b542ce49cd9a6e2f3a4cfc9cf133e0c7c4e64e799cf23a5c1f58e989cf30fc473c4bc997923d141f58f4897930fc41f28f4e8ac7158c27d84e9179141ce5ca9073179d11ce239917ca1cf08244d14e9fa37a0d4474dc7190b3937de74f8e9b07d237da86ac69702324502865c4bd097e12e482450c992be0f72863c37506fe1cfc6689478a18b1b5c369859c868b09fc476838f04da0d1439181f88c37186c2e350c19e4e3cbc1f38f289263084449850bb8c2a16720afc02102bd42d63a3837ea1633c9c79684c31d5942be2e38351104a1b6a852c3450156190a850c34503f1426e39a873f0b8d423e23685f4a1072e3c18e8bc0a0e70c8c5224ee782da3b9a821ce251fb20fa47ed4e859be23a0c1f48e8489af019c26b5041814e038280ec3f11fb13d867b086e70dca40d27b9cf73202e0fac8084f7387ca0fc480e4f7192f61bc27b0cfe70dc23f8a783c0a312a609d277ac0a101913bce6d3863a9dcf05a46ff4ed9a87a3892762c7950e953a768079007098a3b7a72cc1ed03ca073a6e9c76d0ec61bc26dec15f03f136d610888649b5b3f9c1788ed29b4f25ec3b44da5808226ac91f87231249368639b88a89b174f844834d7f85d23d0a6bcc5ff0f3a44b45d78d6b8eee09526add3210dea16e44bd4a27930e07e207ec113005503c607e80f103f126be2de8a26933726bc4cf812d133526be0938129135d35560c781cc9aa74d2c16181551a01352e3ca8d478f6a1d2269fc723219534de18e8b949a674d8c56b8adb06422ba2695d4e115d13466057802a97534acc11b41d997524a6c0ec4ba1978e0c7c5d04d018b320c542e586028a471dcc29146bfa8ce436435f4cfd8b5616bc7874b6d806e43146774b5d96da288c18f8b5c99e71c2426d4cef806e4c3a674c6cd278533663038c3899ab145457441af8c0e06ba668c825058910ae30d842a99971c9c3154cc78c12410a65ecb37164613ac5a24cb18e26148a297c0990a5d329e46991a32215145628a850309e22e22651d3b917d1327629c852b1565325e0cb81930055325637986c9058932362758b6c89af135c90b4c8ba5de4c8a644c38d02a207e2641c6cf0c02531a069c0d901a6121a4b5c79f043a1b3c0a8896a97fb4c8c4eb47598eb22ff4757439787b20e5c9a745418f3215042b84c7189a6146428d8c618b8e04248e94c4f843a30ae0a98176984f036c14c4c1f85124bba60ac06500c207e2608c05507de0594017807497cf4dfc24d4bdd804204ea5dfc897173306c40fc415789ba44a40ab813a926f010c49b4b97972e2e6478384c11de52e6625484ab1df52e5e9338f0896f31c441b7874c96d302ac0fc4b2f8d9e1bc253fc215031e0db40e54a4f8b724b7c54f868f0d22133c31d4a4d8d9a1bda520c3ff09bd26864d0816d02ce3ab24d0ce0702d237e24cac6af077e1a3c348866c877f0efc35749758b5608e2084c1091b79257e084899492bb042468044cf8212133a4abc10912ad253e0849480926f04249b0493382124ea2498c10929ad24b608494d4924f0424960492582122da2490c10919dd246e0848d3e859304241644919821252d207bc10901ed244e0848a7e92170424a3e48f7821223da46bc10926612356084895e919f0424a00469782121a5a454c10928f5228e08493bc913f0424839489d8212520a44bc10925b921ce08490ba90c30424969466d821219b2412c10923e1201e084924c9003042492a47d78212233a08cc10902311e4e08488728eff04248644777821245323b4c10910011b1608490b08cef042487345e78212420a2e3c1090efd07e608481f883bf08041b087d703bd15961088bbe8ac729142718a408abf25ec3794005801a001405b41f7821208c439687370c6645342ce41e9a5de468a084c1090abe0f940fb81e908121da22afc55f1a3207a22afc109076a1ddc25188248213201c084452fa1a600dc943451596f613b45bc410982121dda0a4c5c71115042628a8109100e05242228c608a1f071409c41499a56052440393291b1615940f484011afe1334287855f0ac62e2429784f71c8d14be20481e883ef201c0f4855f0ac632f42f3867714ce023c5f441e983d21b14430850f100e33cc61341e98a5e05b40fb81e902f61e4a430c52f03ee07a460a817b02da1e4a412d3291b491b1640386c4845f1a3411747d389f2139c5c447779a6e1ddc6d08cc709464cac6e947779a6e12ec2528db519451da6287855f0ac6391a297c1e903ee1f4c09081730a5e129c6ad452f8ed2157c2b18777265214ba3e9cc972656) (ReplayFast.packedGroup 6 0x25d29afc01526bd50ae9d190a0a7eb031c060872292fb233c91148f1818e03040ba46638cc6267a477c97d0b3123ae47888eb11dd4e7671983f31fe94a3e00e80e120192e3e365939c945f4a3c5178a3d06362e3a963ccd305a634c2962c1cf088a072a566ca29159a03b25e0d2ef08a129563048c6293bb2f049fa8a5515d10c765038a17063a28124dac2ed1fe926c64da89dd1361242648492c692374a4448d8d4297834b145e048f19fe223c471346359b421cb44af8634a82b1c441ba518f853e4bba519c319146538be7178ff107ee389a717c3f107e638ba51ad18f0b3a262c51a4c638b56318c11f54059c660bc46fe54018d2e125a78fcf1f05a23d329f8d3f105ce0b4470253f19c460b3470850739f523c9c16d8ff49b5b36b48398e268fa71f4c5744b73815e245c5b94a2595d213e42808a24a7df3f64a1f8f24933350c44cc4b199ffa1b847ff44e9941a13a458c513f8c7e033c3c1913ea7db10f46ac53e986661e2c11f521d8bea48729efd00d05894f6e02588969c870fdc72153cda1f2171a033c06708152eee0e1818917754f0e009813ca78308cc64553bd83ce4ee60fa817aa76f182461c487f83ca21fa9d4c5cd22254e961388298a57f4afc76a84bf1fe94e86430859ca73f431418a521da6fe0f6490e85d506294e2e32b938aa73b1b341ef44d78622135c187538b81be0a62239c47308151b6e2e3895f0db54e168628310a197432c95fc4bb097a3b82845c6190c3a1b126c2c2331b09301e9e38c070222043c0789222861b0e7c1ce8347257e252c84585c7061a42829bdc04b27c94de66a78138a6eb4b5c96f506d8d56241a714c28d27f1322e37686eb191536b61f983e51c51322e3b488a91c9d14ae29591d4978736b47924bbda01a0b1a5d8c2c521ca5342556cc8b194d2aa61ad8367177926665568bb106be2f52484c99917860d9c5544137a0da04dc25c8908a5a349c49685175a2ea432a96bc59325ad26661b18361156d13362668998895b12b480953739e9a12947a34805897612948094759a01a201216bc2d70eb120be4178eae955b50c4556536d8e6e1cb487653658312070ca514e9f83263a7a9b0c1bf036e07e28b9c77522e5414616393e111ed403608b90509bb7179c09d4d37a01a0b6c7d84b979a6e2e5c2628ddaa6b71e7c3cc86b29a731e7c69c46f18ef21dac378534f9dba3cbc16c8fb0a67716e4496872d0c7547ae2d291eb047510ae397870f0856114299bd4130d2a252608d811712920b0a968d2d106f14cc6071935aa6571adc30dd3e11151185e30b861aa627533c9fb49439286169498953298e62374a485c76921360622333c66712153fde9948ff107ca3fda994c3eb07e23fa296ec03f25b93dc63ca8f70a60701e490b52f18f2a1d32974c1e508cd43b61c690eca5cb4e3c53345498a92074a971c5370a6a2ada64ec03919394b7601b803b1ccd49ae3ca926aa5af161431d43978b1a0e5a0fbc63903ed26061ae89809207079448140f7813e03da46ac21111a945b60fa916c9b1719a46c549938b5612624c2c657132517be2f78984a4d31a7493451b982aa46e25bcc79b16f1473e202946094d70224041808d003e00aa31ac6350c620a9400f859c8eef09043bb481583fe2052354c3670d5115f60c78a6a891b15f424640f7803603da4a8c36d12a1471610892f0a37b0bac1768ee0a2eb12d48ba50cba196530a8b3c2a5003e459a8bac4bb23790c4e18993d502b141168e78231061d376e2568ddb2089420e1878315046a431249ad3d5126929561928a54973b420c18c8b9ca0e70fb47f44a358d2e13723bec77d20e51dc63b89175144a0c6451a5175863e0c945af4a2fa51e0c641928a2ea2c300643795051823607e2371c18901a9065e01081970dc530160a9922d0ef2242a55fcabf17d250148b08c05273e4142384c70909b9459e32491c49a6f459c69b9175172d4b4e2b384f717d14b1e5478b6b06ca2dfa960cb0716420c9c56e52b392f2054c200817aa5371b34a635287a73a285c9ef8b12939f273c2e3524d95d6493456d5219960a4b5a1acc35914152c5690c93cd162949e65068b210a0e2c7293ac7970e9d49ae4bd8f710e5a171a934c343058502fe05f80c3005548ae9179217a41e485c9158a12a4cf4fb450984ff1639498e4549210a4ab495458e84fd1685495627b84f9164149361b28a70a4671c448ec522ba42e13cc59852298ede1d3a1acca1906b2282290cc36306c22a1a90bd20f09d6141450743958f1a0e5259acb351686139c5984b3589f2138c59a520f941a2c742778b18a41743f4651495592aa0dfa874cb1d09c62c623bbcb930eed0a9e1c686cf12ae319c15387310d5a1924874520992be444a3f3c3a90fcd48160ca851e8a4707bc2915203893622fa1a5c34f032633441a54c5b98b6311a730c5b91cc147e6162932ca3e3201c4ae4dbd8efe36f2730c8a90d5d242e48594850b39327601e8e6092930e2c0fc43e19292327429b8ab680cf019c0a983e0a30716048c14e539ca624a28f7c7230056179c0bb51e58c3a09da48dc61d0b8d057e13a815f1235476e13b82750b164fc28ecc7970e9540fe1f983ed207d473e8628312a39b012c96151c781564d92269c4d30b8d4716310859ca38702ac13d43d1a5c60f4493c4e53808e05e22d6c5ad0b62))) (q (q (ReplayFast.packedGroup 6 0x3a16a9185370a6a2a1a2d6ce8526d6392c7c28f8307d2384a0bec5ad02f9548692682d72a4112b626184acaa4b08c4034802aaa472d1429d8a80aa4345bca5a551f8b7a5292308c1890c2154762c98d96aa3725541a451258b660a9414e85f11b163bca3eac24117261f54892889e81bb1cfc39a909b05220372382c5810e09438683a90e0a18f08641528955218e252423793e0a04b1acc15285b908de4092270cbed09c14f7e80693dea49b2c549264be394f20d845834b8d97c6451c4844ac3a6b22b0c1f28b8ca90353546194cd5a90241d466a4b6f969e47545b754819c3e02129efd3df27c233427dec2a106fd019e0338fbd04bd2bee57d835b14ed3d2670583f71e91500e8d682992716500a89ac76d0ec64cea873d0051dba06947444f59a26a097a72ac5a50dce230270fc58d0b0a180ca404e0da75232368d6825e8b4316847ac85a71eb516862d285a10b3e3d725c6ce0d1c3e0b6c72a4b6f991a2daa5a7cb4f16de2e348738a94aa2b0fdc1f58e0c967f2cfca8a50e78c82464a38fc65d0e3d0bee17d90e6a2170beca8d820513b12ab68858aad11a5546e17d90e714892bfe5408b4506be2bfa74bd22f1d2d442601985b1221151ae0fd81cd13f5439e10690e699a351ac6684af9925a2be209ac1b30269034606680d1137d1b6e34b86da8daf1b5c48c5137a26e27da518ca31147d4b1e7fa82db1f512fc62ab855b0aba2fc283dc01912f624627f0c77704a920fe373883e9d67128c7594fbd8bb2102a14ac29520813d5e79e8fbd059a3f82339c6731ab535fe83d8d7f05c60b7c7ab524b88f2299a4dac2df13692e865e18d9720e92e465c88ba09d3f492c5e14ccf999e4b1a013c0271d3d47b61b691eca74b1e7c52640d781ae4e92951c36f2545261606f8984aa33100c9bd40fd846a03f285dc233217525c600f82a512e12afe9698abea15f0e2c8574d538d2a354a87cc76521f10f462c283d09b4b007c6d242278b56089a74dc73b1d352efe0238bbe932b16d44ca498f8b72263a870cd3321c1545e1738fd8aa2b2d1459c8533150154468ef8b7918651f0e2d987c2923b468c38784250c850ece23c83b30536247492380132a2124765338a25123a2f0c83a945702710ece23c82a92a2a0a24a8b844708f210c422181d30cb2190c8d18a2520ea544453389d701120ecc1fe825eaa2b111c23c84432a2a545e09c91bcaa2b074c5338a25123a544ea2b907480d70ff40355511944a2f0c99e9074aa1f2f0c042907497230cac5c8550da9c206a40d38e62975300dc5d454fd87121e045bc879b11ed53e64c381d0a9df0aa4a76c24f05314d769ae81f3249d539e1258c26a9cb2bac538853915c938a671485c6a9c33b4c7f081a51d01043e0879044a8af044c04294570581535e3a982a89ea712ec7a954d58c2a4f648ef50e195b62b948708a70a9970b14161811b2279530e12582a8a96b4f7456d54a385260aa2a50cd97010a0544492549b8a022812a47c24b26fd46f65e18a249ddf3ccca1f8ff49aff3cf4173903097872f0c77791bd1afe3aba8dec2e305c23ada5e1cbc305df46f479982ef1d592fb63b28bec9747138c5d1548d87fa119aa3dcd9728f54e9e10693a6a0f741ec7f046118c220d3a777c2e505be0b9c777548784b2520e8bf8254a903095412f542786220c3c3b29426a8fb40243709004a8f741d490c94799ec22ba2033c06702f5247648e90c2a7fb4034160418d831a02ba934d26927fa43d2a39d03d039947168e2907d00d551be368815699e704546795453837606cc3bf5377802a4dda19cd45306723d342d08f48a8d70e2c160546580be0ffc8e954598ba24aba0e5c913039550c60188070a03f0f9c70f4b7fa036407c1f48e4096cf51640e94ac39c9a0b6c70e498b931648b2554c1e50ae12a96396873711ad1cae5bf8b7b151e1cac5b3435d95522b0c1ae8aa493cb18fc4f251c5831250c48e2502b900a40aa883c8d1112e441c09e44d38d2e134aa2cc13b0222074293dc033007a37e20bac21111d205d2812c737202b186c35a4e8fa35a42dc6f14e8da04a4052658d149264e16346584bb383da07940e54ab788c2102a550c3f307da3f1228cd27b0a322a8455b451986ce0d6c5d940dd8a32171a06cc0d901b91e063b387808593403416443af8eca0eba61dc24307e60fc461d4bdd97da1372390c4fb0e4106f60de81b503f124768c690b68cb3004c5ee45198eee1962269d1550a32134c48e4d199d1e128c74643cf879e118422c8d18a8af1a74929469b8e1e1a6aa29c3390b5e1694826491d8d2e45222d1c91d0b4519863309440a277084489d543d82a61374830c7652879412685b8a668b47168c82484a320c1510e0c8851e903b10c440e543d8eda1dd44e7543183a20634474518da31a275a89dc1d32276365a8c6d32311a519868c68660a53b50fc7644bed8eda1dd43bc89ce9293252416243e197da1acc48483e10aa640c25fecbfd25392be64af859c863b0c7418d832915f1333e16582df199d50b60d99124a837071c8b24bd58066014c8844bcba8362f525afc67d04bd14969868524939b27345748b6f06422d7a5d3c7b50e952e8e5d18319179527364e68319064e2e9a862d0c5236d452e14f8c90a1b31c8c8a54b9d973a43625b4c0a716d143665748b5906422daa4bac62b21b2) (ReplayFast.packedGroup 6 0x6362dc85b30dea19e42dd85890b0a160c1c48f45042a111c221843123da0a6c13b818d14e211a40418089076633e44c38659127247c2538c21507124ddc93f895d032229be24e85a2831b023c4d680d3031926b64d6856493e34dfc53349ad80fe23a2482c16f11a923669268f608f0b1e1425e8eb28f0b3d1c2538eb08cd31e5c2da872d0c6219a46d093a08bfb439493892368bdf097c2da85f127810cae5de82c7004224e2102c205150211e453c85fd040a2a04235820515020cac4f8847914f208743c292b30bdd1e161028a81274a17ba325d4671c0d17f627e8a848bdf139453e4205865627c400b89ad041a159c27c84e309ee2a1453e8a790d9a25e40a99085077a29ec0678205150e3a143c2863f0bfa2a0a102c32b13e2512c3668205120a1e542f7889d0b8e29c48728a7307120e2c53b8a7527ba0dd41568d348657335427f847914f1081e90e922e840b346453c88d9150a081428489f0840b23645428d1914f2140c2788a8114fa08143258a82840b23645428d1914f218f43ba89cb1166217c10389ad040a27c465884f11b4e357a102c207135a2364542863d1a3229e44e588b30fa201bc1028a8b14520334537420791b22a1468c8a790bc618f400b89f1054229dc103832b1201236668c8a790c7a37dc540866f1506383400b821d135a383c53d80cf11c22a1c3c1944f0bb64acc33288d914f9383e6fb846b150138364f88d1909fe29e26fbcd1909ee29e26d3ca7d077a48b268ccd1908f22a0268cc4f9150a1804a278a8499ab13ec5404cb194f61dd44f88cd519622a0266ac471283a29e42788a7c9963140c53c922109da29f2537ca6f0cae29ea64ec3fd26390c469ea83110d2a167260bd2391c5109ae304826a97fb184c6934be9a5ba3272249d43b092528ce5198a2297cf1e5424a863322c12eee5dd8b10977f090c62b8cd3280e34825ddc017054a305c57b43bf8b6a0efa5d1c1a517512dfe8438fef094640023b3c76724512dce6868c8c96df16cc6d394768a87150c9064b4f80fe19ea3a3c03125911b6e5a786790e861d1c5b98b4f0e861d1c5cb8b4f214a1d1c8c8873f0e6a185494482330a2a426c8768b6f092a1b6c0108753248d2dce32b951108de0aa25b7c697139e127a5a7c46d18652bee5f38bfc958715440e9494b8cf2344249cc05901c1242e1ea84de8e370fcc1f28e5082eb54540ba8e0e8dc744e4228469d802e301a30ec61d04f117462c0858521dd16b6a388c330c21109621291a28a2b1cfc39a8633139d10962e89444881f120423e8219802e499a0f4cadd140a13cc57041d783d21c6a0cecb2115e22c1c0ce8a0c836b0fb482a417587da3d3a061d3cf1621022e9ee8afb296901ee2e18248802f022c9de8017043201ec06185ad121501ee00b890b026204cc371825901160a7415280f508fa05d40c481b50b6a103c2be903f0be2322c03d867b23a6252c22d8b72836b005c0eb854d0369075e0ba8189002e145448541b58dc610949e2817508fa242ca8c80170432022c0da93a92a06110c00b819f01c63b142a3932702fa32f4874935903ae02e468c87251bed10960ba847d12161b8c07a8017054a47d4a50869d0a9a109234ec01703121456099821900f653e2212d07515d206f40a9851482eb11f448586e32a32005c15281c702ea40fc37586ed23121b8c37685f10b6a0a74152846f08a2186c87b8b7f0046322a0bac2190dc611f400b808b285a03d443293a912160e6c07a8219002e022ca168c89038e5464150869d21d2005c099808b00f624e40ba95032a32109499385a2939b27343e984f91745242e04581788dc7022c37145ad826216b2371c01702f211f4371907f0cf60a747ac46e38dc619ec00b907f04320a7412f889f0b02163438285d726e51b8e9f1829d0dc620166f1825e8e5713f457446e3802e0a8410c93e308fa43f437a839b0d3b4b4c5f489cd1b5916b65dd8bbf0df21b8a2c7c5ab2352519a00bc101002e08649dc4017820203fc0bc93db2a32086487e867b002e0ff47064017a7b611f42378481002e163c0c485b5043205ec0a881790ff60a8414e90fd0cf621fc44b80130b5a40945278d8b0be21bac48545ad854a038c5a78b8d249a4d640eb91470b5609d4a5a82df0b59163e10c817b02a205e43fd829d0cf621fc44b80130d39005e240846f08fa4f6c1508219053a176c0bd815121fa19ec0bc887f00f60a9444b8013002e2b0c2c7907516de188c2d99247088610c466a91252a3632c431994b5100a1caa5b7d07521c2540c762924d29ca2dba561c87f043205e444b801305420a740bd8151029a19ec5619247218d2b0e7de82a106ea1c441a9887f04320a740bd815121fa386c10c82a519461e54a1193df0a4e2b0c5b74e1b843243f48744b4f8bb643a49ac90431c360b3427b8b4e8d3b16d415082a51f7a1cec4aa8e9b0e6221849fc93c08b1f4ff4042869d0b26163a7acc2191eb252929edc21902f6054487e867b02f221fc9ed825f053a227c2c0858d0bae4dcc240825f1bc6102c65153738dea531c35b4b7f9c9e10ac3624805900a2dfa7a9cf5326e5549e3cc8220aa47257c1ef4e4587e60fc470744a5894a391281fd1f524212b0e9ac903f15850f8671e83e08b4316ac2d054bf80a638929b5c0990831386e7db8e1b07d23ee27c2c609297d)) (q (ReplayFast.packedGroup 6 0x8c617e816504610b5e03882571ebd01c60808241002e038c6948e1500623e1c16b8f9f00e23e442d883230f761fac6498d6705be0b3476080f502063e2c7be85e7230a504c7cc937f0952481c7cb40718062014c19687f10f7e05b4038432d865a16f466f8e7728ce10fc7ce432d806205b420183f91f3639547ca42d781c63e1c16b87f10f7e3d7c029816d28610b5e2d78031260d08c686e8076825f017c1fd809080933c8c11887f1108201247e48cf7025e0fcc711412f84621fc44208f2300923f2467b825d07e23f52024c12f00923f5c79185ab04621fb445087e9108a10b421e8fd11fa6026485581950a661062024c43f1f923ed40248f651e460b5c7ea825d1c4600fc11887f10f7e0c8e1f992b685af08c43f587ad00920b5c7b2423184623f5479183231cfe519c7eb803725f608dc7e48403239a3b441728fb486473c8c22092fb1f910b5e98f8fb484633c8c2d292fb1bae3f24097c4411cfd012602482591fa901260248fb504960a6c2ed86f51a6501260248e0f0d3a012476882591faa3c8c7da82fd02ca0b943f887ef0f7e207c6088fcd1bc611dc17a8a2309ce0cba024c2571c463ed412c8fd51e464cfc3f587ad025e196c11880e300920aa2118cf2304b23f5499f87f10f7e437c1184049809239fc12b8e2304b23f546fb82d71f9a378c23b91ad22fa2cbc23890eb14cd0b5e791933f0fe21efc3f4803704520e9c1f7805525e61e9c0b08105249250fc7e442319f9a11dc8d683e302da01da097c2591faa3c8c2d285ea809301246a2859104620b5c7e18c071da204bc0d384451fa50b5e60382d68463164483a819f04b23f54791804904ae388c2c88fc328d21fbc40f812f0362254c7da82311bc62b5c7e68d8706462812118c2f504624a1c90c86cf18cd08c61c8949b065904be12b8e2304b23f54768812f02ca3ed2024c59104b23f540b082311da20b5c024819f0d3a04be791803b0b4a51a409787f100161efc03a83f51b4d01262c8823105ae005c7e182591faa3c8c12b8e2328d21fc43f68841114231047e48049089a112c3178fd71fa63dfc39389928463005c2c88fc304b23f546a2804704623bd4911915b014a027c7bf8fd1040a34644398e229a333c8c2d2933f0fd21fb485488a124b23f5c8f48d188463386c0238fd50462351410881b1182a254c015809f19121bd474f8fb50dce2ba270dc01702624d7a707c25702f1164679182571c4616447688fb505ca0594706c1791409164612c8fd50482164434ec2571c45164602381c306a63c8c99f87e92152211434e80c922b602947bf8fd1255a4b3443d859122411a760e18d450d3937de04c80971fa2307c7bf4da788823f2268cc44d1f911796a338c390fd615dc2f247c7812e424c3e388a1254a02ec1af849899ab335472e83f11c9933561f983f7209932c64e79522991b484c35a81d50d261c225d3d4b314cd2d0e34a94a126792cf60c487950be217e45d34abf8d5626424b0c76512c12a2e39c872f11524e82543c78d0dd12a16029874695071c4485e4a81a8e6074a53cc58b0b06484c6a34a71849a0aa2537c2a9051e097a4f7c01f13d3233415449ad84f609d42c58619071e1da20cac037256a375a003c007132506366a782a880cf0f8433c80671e8a0aa40338f450b7216cc37a818d0b0a065431c837f249a3d84574950f20ea2f0c12581130ec2097a0cac067043a3d142dc85b30dea06342c284430c7215c41bf924d0eca3d8405e89ee80cf19e41f084310c72110c2dc85b3031a188c0ca89e907c219e403384870862065415487530c72110c0c685b90b6616142c0862304ae4abc9bf86f5135927a615486f50b0a097c12589ad86fe49347b089e88b774abc6464589a6fe04720caca71053619e41f08d110b66160410d819504be43ac4d641958cf20f846888067088616e42dd808700fe065410d867900ce0f842188639090e110c2dc85b30dea06342dd858914de47bc481920529ee2afa537c6f501a6119c3ba922d1945065610d84870b1216142c092af08c2054c43281770222065453749e993d227bea878ae880cf11e431c806693d7095c9c549e986a60df48d1820514f227ac4f792f713d129e60ff8b3d1686497c5a5406788d210c422185b90b661bd40c685bb0b0a29e40478067066e086c2d19155234629f61bd947a94f319e453c85b90b661bd40c683e107660a6c1bf4a7ba9761b9c3728f5a94f319e41f082a90b7216cc37a85810b764ebc04790eb290e097a378c30904a912168a085a287c3110c1508017031a04e407180ff0de2040c07a85b90b6616142c186f5053a0f841ba8bbd04ee2f0ca90947887c310c42d9810104be0a742dc86f5002e16ec2c091a307c21214205948314ce52c423b43e18b7216cc37a810107c129dea93925c87c306342dd85b30c7212041bf924d07c106362dc85b3031a005c23e848114eb1bd492e46f18b7616e42d9838d0de24a2450d8bbe94e71dac3b9874c935b19ec44f418d8b6606342dc86f5135a4ebc23c93c8935b16e42d986f512bb084487e93cb124b11e459a418d888616e42d986f50b12063423c8217241a111c3b2876b08d60e6c86b937724fe25740f584df14bd06360c686790b1229c41088087011e01fc4c3844703a207344d6863902de034c492837694e316cc2dc86f5275d) (q (ReplayFast.packedGroup 6 0x34862e083eb0bd1341e2ce87b5125a1d3a67ecd8704f130d6a6890b70589166e3ba859a87a3164c1e844ed8e8630d206bc18909d9008e01180d6835f16ac0d74cf983da341a2e4c6190b910c8e019832281ef143c07b47d78a1e1f5a30ec61d23752f7e1ff8bde825f01140974ce786de3642485c6d512152fa61da8be885f7442c2b382fa852b018414a4b998c2a460206ec2a501b9032602380c913f706e42878b98841f083c2b389fb002e4e9a671c21123891d661c78758991716d46454c638b6a354a1a5c38b069510ae396842a8ccf462c333459b8ef243e21e8c59b07a125f6287897c8c6b1e5c31a4c078a1e301a60ac5b926d928d6736943f1d05265e3cf86f71a7245a248ec189042253e244dc89b132d0f860259090868f07f40ff820113450a769448233068e078c221829d0c721e6421f843108f224741f08aad25121854119876d0ede1c2c99d8a35092e168a556c63911ae21845f343e19e8a361c06e82a8868f53cc14ec06718650376080829d07c2185413c9289155a006c1a391df046630cc6c2873f08fa11bc46b825f18c6453406e4aad853a339c30a82790042006c8ef8aad0466535416290790b1a097c5f3847d23e92ab660a8ce70c72338c221843f02ba0a74a6a8aad0b45338e30a8233053a09e48ef94d500360084671939e99cf0f846194ce3a0f2167412882c4999f5434a708e8703463b6a631c7110e7e35ac12f4c3b8c2a4a24a154c35a512368434a828d29a930566cd85b90c2a08cc60a810b25121cb439b88610b3a1a5414e94d4982b0a746cd85b9186630549219480982b08cc3ca86150e5a00643bb810104bd2eee3ca907b1ee10f7626e84db0baa0f725bac21119f1182e30582b6889f39642278bb2954b16e431d4a85a25a513c3104931982a2a9477d89311e1a2a145ba8e02907f170c41f4a8592622eec7864931950a24c47878aa51df6097461a8e030f82210ca824a85954a3bec1f983f1150930d660a825d04b2380c75f92b71dc130565528efb007e3ada5efc45926a92eee75b8aa51df62e261fa943e96eb095c75f85c3107e3b82552ceb7085a3c0421e8f09087e3c3c2208e6b19fa06be04c9467035e181c0ca85330b1d182e305885891831b9c0b688c08e8f05b43a34a859c0609747864a7f89360bdc024494b885e1d4a498c43f088645d2482d4551ea920668d6938b17be500a3fac3f30b52161a2ffd1fb0ece1da2287cd6517260904287825d16bd143e152850f10320e2c1c68ce31d3e35a2287c50f071a1fec07f825d1a224ef42ff87f48a1f143c23d8d648feb4a441c5838d0712241450d8d311a9234846678ce68a1f0e343fd87f5120a143a3fad51f071a1fec3fa80b115da50fc1214905a52207bc1c481c312a91fd612180b115da00fc94883f11a8234bc07d84331ac236fc166894b1a2218346f0865b18c5143ea8f824301622bb42d8838d0ff62e4c0f78389187612d4251850f02c22a1461a8c21038a2e32287c0470a1e4a5c6e44793854a2eea383c7f524c10ace38382b3243d0c865748b6506422dd2334c25121890d162dc8669154909ce74b849a814f09cc053833384ba05e2139c0a702f2021c10880a702ee05e490a86f5225a07cc0e585ef11f20dc490d838b289e0d143ce88a923ae4c843658527067e0d4c0a68153002e007c0b086dd0e4609cc6ad930d066e4abc1cd89691e961bfc7238bc925ba08fc3f7881f066647542728b888dff1e1417282cd1d92128c7664345814e05e404380a7042205dc90a86f5225a07cc0e585ef11f229fc00b8345055117be00b801f27e9072e0c78d44814f04cc098818f0716084400b801f0bda006c3c98905014e4684367825b0dfe1bda053c38b031e1e4c43981cb042204c409985ed013e41f48f68017003e006c48280a723fe17bc38c8197265a1a5434c86ff0de51e4e05382110716063c09881330bda072ca78801720fe383c1b685ef0bfe18043c98985090d17be37a912d224e065a053c2110716063c09881330bda072c05180a704da09cc92d91ed191224c41b88793289e1bd42f78d81113d1e4e00b85ff055117b600b801f0f2624a20e5c131031e005c00f81c7155e30542f68e0f1c2a07140e381330262063c1c58211002e007c06d826d039624a270ac0170551383e0c79457069130560998131031e0e2c1088017003e468483f8c89182a036c06c904104b644b492945ed8f3a17b41a68df78ff632522f6c5ed2259369e1548d878512097a6a2d33706a120663bc88191a21346633e908b2782117c2e4c28d0b91341e0f581ef214104d6088813499ef52fc7b34c419c660b6c70c4c11806e4b82597d44f24d52b5e1c2838115dd288e6838bc293bf00dc4a1469d97862ba22c8d34b178513b664b913c81af167446680d689cf1e84a8544a98d462baa1fdc9911ba50cbe2d5803705be1f1c3f6823e865b418426c42d783ca07cc0bb423193c6277c27689e080e70084009826d184d01c678c832f1f0e01cc76080711ebe038c12b8e1507ee08c2039cf87065a3e6c16b80731c2901de23b91ac80e700c42d280731f22012c00b80e307ee05b403b87bb0fd608fc166933d1ef901ce2548f9500e60fa41f38e1504ba3e6a039c3fb09523e5402a85b101c601ca254c47d00e23d7c23785f487f7040470a432f9f360cb603882591ebd) (ReplayFast.packedGroup 6 0x179e00285e68b8f00142e341f9800a07e2516c00521a9289e5138d87153e3242513c00504661acc84586ed132222a41468c9093273f642518fde916701047294697800a4f8434b483f9a122f023fec2cd05ca3b3c76483e71d951fd616682e51d9d1f16590832914191eee17389308f2700148288021251d1b8e6a186e28f17532c8b747078026429a343c707155e1a1a3bcc043212d1c1e3678707298e53243b9c37f0ed7029c1bb470784b24682343cbaf2342005ca614645800a4bb40708dda8af30a34a4045778c022932291c00516d247ba287c0050422289a263c00502f2021c8f744b1802a0ae41894491800a4caa1d2c4bb097a24c21c7c33526a50e3600285b30dda1bac2f8892d003245da1c4d09722764cf21bdc37b07da0f9471a437ba0220fcc71b43239d5e0dec77183231dda1104216843d1cca3b940d78ee886f70dec6ff825707110e2e2d487fd10f50e261bd8dff07120e2c757803f1d760c8c77685a91da60edc1918eed0b5220f43d68dd487170dec6ff83f107130974775437ba3d23aba1bcc00524c50c8e757832307c60de4a1f8ee286f30de48e78dfe86470de46ff94611dc63abca1f8ee306460fc477543799d5e10fc1918eeb17123b8a1a3cc1515490cf66818c2d09ea4272191c43f04ba09647718dff1d760fcc75785b11bfe014c2c3816d1da50ad61928b0684fb2f8c56e427588de0cf2122c2df05960b84755417380fe05ca121ca2b06ca27ca11ec23d04862d5c1b28b6484870d9c1b08b9a847b2a6c5448363153907d64838b2483df19bca2d41e78b861c1a0b5c07f010e325a035c40900d502de5b8952480e30b14872801d186a44c2002c005087a01c40b58005172609043b9838b0ed6079c0f7838904be011494992c30e9207d405b823d06ee074211ec16b000a01c45c9824104be0eec2c287790ed61bdc949838b071229f205bc1f5071605ac00280711726090412f92930ed61dcc02292c30e92079c0f78389039a0dec90c80b71aee131464c41f588820012038d299090201c400b816b03ea1de426e921680e308f494f824325764a6400b80050b6e05ac0f78389214610b421f8481002a148ca3594cf2576079c0f7823d039a176c3b9838b0ed60e243a4837924322f0c038867d04f9090e21e8004847b05ac9bd8004844f2e445188a5a830f16946eb416b88f611f46884165868e508489b40719726352417b8d34801b01fc043802a801716c401c823b0fe21fb445087c90fd242a4725818711c90016002800b19e22e4c6a28cb9215a35046b082f7059a33aa005c00b19a601c4121400b80160034121400b988e143c005400d807220fc5c9400b801a2bb400582e718fd002e5c985c3048632b40068aed188e00fc11e850f0fd231fc62a909505ee002a091c78b255101c61f8943e801b35a462d400582ca35ac5c9838d000a316c63f8cad18aa0b6c96d8c56800b00142da8071048600345c9824104ba30845af8c1d09221fa43f79095103e048ca1f83e323ea180c2e68c2928520bdc60d929f25f230c42588c0c8247090c36e943f17260e2c6a284ff181a4aa49a68c1a800b097400680710bb6090c5c9824116be0e341c58e9f19261fc43e487e9102230746218b93071e0e242578c31253e306c17b8b4d0d0e2d5c5b090b9000902de1c5838914e648646b94071a3d2090a006cd6b0bb6090c1c5838f06a6048c09090ad02ca00fc2d8825d00e208ec3f487f1212a20443e4929901c6005c113943f1c9602dc0498275177e05ac0068c18830f07fc0c3416b8b6200fc11d87f10f92347c0b588e503fe4b82006cb9300a60e341c482cd05ee48ec12285770af2191461c82b5001a00145d4806f232628b2113c24318b612ec63f4187a19e4c1495288e5093214ec3c181870fb243ca0b5c5b1007e08ec3f887c90fd242a468f8227254a4f444724071848635ac0918165287e16c401f823b0fd242a485683530bb62e4c0fa81e7071a0e3c1c4832318764a64071843100e2302462a8c5318ae31a48a782f70f2621ec0b5849315dd01c607185b1007e08ec3f887c91c9633bc038432387e630fa13ec38d071e0e245a68b5709262d820b2c25d048635ac626816501c64a620b2cb931826014c01c838b071e0594944827d19ea3394829919b07c60fa422991db19c1059601c8b931826333497087c519a61eec1914123824609741218b93190a304c669805302ca0e943fa8cf4874b2e4c12e8c1300a6334c6429309188e35ac9458243074a07d40f3838f18764a6466680e303e21ee49674123988e090c0fa81e7071e16c46eb87f10f92048c61d929901c610c47258cef1a51048e12185b1188e375c3f887c91ad6097494581e703ea05dc1a985db07160e3c0918c8f04ea4cc494c41238b62375c3f688a10fe21f243f490a9074a0e2472588e502464edc98292a5132619043c1853b197e199426388b30fb6038c1a381868247048c5c94cbf8b62375c3f688a10fe21f243f490a9074a2e4c4728d85024730fc65f8053024607c26c2d3b7260a4a944c986410e061e0c29d8665223644aa647cd45191d35ae0588d698a1e311a6b2c8610ded356e14c938b28c5354e5f68708834f40c40d381a31d45351625e824282930e9c0a44d31a4ba1b3490b4cc58c820a1a005ccc500160922697c5c11a4247ac44a800126d1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23043f488452912360c22c855d0aae11e459348c187f2547a156c5a70aba15642ab88c11afa547c216843d08f211a45fa8bf1234648bc9a68bb7173e34f41568b84987b15642ab81a90e4e14f2460c8c1187a304442687f3189233846cc4c11879606146084c499182311261ec8c1187a302e6058d98987b23046ca8ce12561302e6ca92b1109a1fcc2cf8cee9183169c21f951f085a100c20288691092214ca448dc1185e370c2cf802d1182355a434d2b1030a30f2305c5a70c1631244348c5f087e547c63e842d07c60fe42018c6b18ca31ec67a948a90d321a43058c490b4e12d42518c7518de4a0c2a3813890d321a425a8c7490d321a41f883f3181521a66728869108a341c2518c6e9a0f182c62485a70d263634635948b088631f2672c5a70c1631240b0855b0aae142c25186dd18de4a0c2a286b2835b1a3408681ac8c17182c25c8c748c1712f421e8c5e8b4f341c67285a70c1610f425b8c749a0f110467241858aba156c0c24ce58c16341c67284b71b1d27ee02d805913f5333605280a31999341e2d3844519ca317a67ad49d10a13116a338cdc8b4f3114305855d19ea341c25d8d8f085a33b42d38dba9a0f311430584bb087a341c2178d829a0f157466e85a7856e21643f985a7292133ee2ac855b0aae2ffc2a28bfa879715742ad83ca99eb12dc3054c45988a33946cc8c450c1612dc21e8dd899e31ea444a8d2099df375c66e4ceb87f20ff46ca4ce58976182a670c84910a6334e21894891b0533366928c81a932360a608cd0504b63092071c233003e349466e80e318213116622843f088e182c25d8c5f291221643f98cdd0b5e375a622c43f0862182c6c184c1088636ea605cc7b04ba302a427c79f05f10f9e1f392b08c1733ec3058de9199a311421f8d9f0862371c2238c8107e6213a666c60b1bd2473c6cf8443096a3772427c5b1109d182e3058cfa992700e42d483b68c17324c6cf943f0c16324c1f98d9e996f15742ad805507d20f1a649ccd308823202305cc45199a320401b85ab0eb615740ee81db0eae182c6f292851b3e32dc2178dc7056e31cc42c87cb0fe64aac3548c92996f4a146cf8ccd0c46114465b8db307ca50fa305cccd1902182c6cf8cd3887a10b46ee81af1b8d182e6668c81006e157425a8ddd085e182c6e34ccf8aba0adca4a8858999b33342208d9e999b33342198dc6999b15742ac860708264bf442c44e183a642048aa84e0953b44a4916821d0f3e2a74a784bbd90022ef265fce27287e381a65ccf511e99073e0c7836d039d32c64c193e71abd32b612e8f7299333bc41f58ef68dff1bfc4b44c8f802e007c099816f0a1d322e00b801f010e01fc2874c718e4607e238dcc7107e21c6a638cc7107da0fac7244c719c8640ea554c6c90de529060a98a4121f9265e41b8bac92e7023c4b9496f8882102a32ac74303120d122e4c5ab235208ea14bc47f08f20a5a2cbc29105510a5e2cb82970caa1d0c6388481003e153c2a588930f3215c421681e103c6428c00a89550d2a504c35a91730dee09642cc42978caa4a9c2cb865518e2120400f88930f3211e423585c9052e1e6445487310eee153c85180110b3a1ad41ba8c1d04de265a2e4c73104be2d9443085c91839165e638854b0f32165c21f874f0e1a1c4413d801312dd1ed666782048b2f1ed42a588930f32120415485970ede2aa414c45978a961e642cb47b58caa31c4240801f0a96224c3cc82a90522093c45487b503ee1d3a63fcc7f0ea1087e10f8f031261321616682e7009119566388481003e152c449879908fe11e421f87510e92351c15490a3002648e455486548603195415442dd85ba0c0449882d900910c0616d830098ff50543a44b7d93a22dac5be947516ed195632a94ec98c3095c6304c718c72152c3cc85bd0e921c443a8854f11260dd2634c205040207fc4dd4c61a36e024262dc125064500160028d64955b00145564c57800a341a62ac0051a3117b600285ec965f001459745ff800a17fa1a2c0050689314e002945296d300145b44a8b800a2a2a626c00519610cb6002832c861b0014186432b800a0caa60bc005182d1456002851496df00145b74c47800a49a2621c0052a4530fe0029014987700149e64af9800a2be2618c0051cc1057e002815e89a7001426941bd800a06f2616c005287930a60029106859300141644c21800a500231ac0050c6930760028c8a977b00145de4c1b800a4ea260cc0052115304e002900c981b00148bb4c09800a44d25f1c00520a12f0600293608c2f001430b461b800a186a5dfc00523112e6e002909a939f00144e74b93800a36f25c8c00524112e2600291ee96cb001474d4b61800a444a5abc00523552d3600290c8964b001487a4aed800a3682552c0051b692a760028c7094fb00147794a73800a35e2527c00518c103c600280f0946300145274937800a24da4cac005132907de00281f682130014084495f800a257a267c005099d255e0028956929f00144a74933800a24ca496c0051259249e0028926924300144904913800a244a47bc00511ed235e00288d6919f001446748a9800a22a2451c0051145227e002889e912f001444b4865800a2192439c00510e5218600288608cdb00143364825800a2092403c005100d046600281188eff00143bf4769800a1da2362c0050d89) (ReplayFast.packedGroup 6 0x2ce21e6c19f01c60f3421784bd030a182c0718039162e32a21e6c1db08de007c234818501c60ed42d385590aae486c228845d08b2107431a841f17ca137c03c8bed180216d4284871b191629820edc18503b610bc1d0c0e303ba0cee25a8cb483bb12f407141db8ab2155c2ae8bf50322038c1da85a72736151c42c851e830b0f342a087cb0242038c1da85a70d421d6c0ee81db0eae155c27f869322920cec354846f003e061421484510a4e0e841a99185111e25e422f84d30f42146c39488c711921f6c41b81ab07322aaa28dc1dd0eae155c56089ed102a2f421d0c7cb01c60ed421484510b4e0f3427f869322921aa4237801f030a0e8428d94ad0c06081228dd22f0ff50e861e684ff0f96038c1da85a70d264524354846f003e061419d83a1295a1fec09c86870d650e861e684ff0f96038c1da842908a2146c35484610b4e1a4c8a484d503f2117c269854108de007c0c2833b0aae180c43183a11545218e30580e300722c5c6b844298b4e13fc19d94d2830b1a4c2a3819108a216e40c2908108511aa619d85a709fe15043e580e3076a15742ab8bf90d522166a6984508d53155c2a0855d079a1d6c0ee81db0eae151c55d86a917090cee2d384ff0d2645241e687cb01c60ed4387833b0a8a07ac22885b9030a1cdc319818917da167457c94848e2f2a9409980d889ff04843e58541079a13fc38b851d0a3e1db40f584dc8e2f0f343e587170c16038c01c8603162e038c3e584a31b6d180e1e685450a4e150409085a70d421d6c0ee81db0eae155c30181ab0fb6231c3948b448c0715041e685470aae151457f44ff8e2e169c350875b03ba076c3ab855b0aae2ee43018cfb0a8e13fa301c7170aae156c5dc85a70d421d6c0ee81db0eae4c64a218bff09ff180c55e43cd8a8215642ab885917ca0f3427f8a6090b315642ab85410aba11a45fa43cd8a82155c2ac855b17f6169c941944b180215745fa94f7079a13f45f2484d90c606b22a0c5a70aba15642ad884d043a11ac2a0928317de512ca7986b28a8311e42d3884d043a2164349914910ea150435948598f96213423581210a7e1c5c1cd93190a3a21643b6912890eb1b3454e484d8aba156423c846b109a14fc43a484d8b4e4d6c426487594b213fc5ec48598b4e1a843ad855d03ba076c3ab855b15722fcc3018bb48f971f2c21785a726b621648ab813890b3169c21787cb26b64832426d20d02711f762a7915902711f2e2ab87cb0aba2c9a3e5c5a70f96107494147cb88b210bc31a85590aae1364a5b84db29ee1db40f585211802140453046358ab2156c2ab8bf1083a2fea301c35f0fb90e269a68695212e0e2499e8371014e1aca1eacb43212d06163498c4a81c7182c0c280e3085a10fc2d383e32a3e0f5429ecca91982333c64343d5887a12e46dd8ced199e3762071c18507c6182c2d3896d1b1e038c6ca85b50cfa0964682853d1b06522442a885110ee211c1e58d7d0b9a180c66e86ed0dd6242c6cc83d5125a042a29ec67d1b1e169c31a853d17fa366229ec67d0b4e16d41f185570a7a180c33a86ed003e0884497453d84b234142e68d7d079614f442646758cfa169c2da83e30c061bb4375825d0c2e30941f6859d183a35f4349846512c918d66b784311b3230f443c853d8fe631121eac5a70ab2155c38e87430a7a06a46b740e38c16038c43a8879108a1fcc6698c451b31038e0c283f7184a0fac6be94650bb60f8c2d383d501c618d433a8b7a87ab25b46c7860b0b4e366461e8d6f0f962f7c1ea87310e76257a3e5c60b131e36621eac5a71b022f7a071c18507ee30941f58d7d28ca017c2ed83e30c16169c2dc84311b06522442c87cb01c62ac45bd8b9f247a3714950868107a92e7e2d3805f28ca10c46c1948910b21f2c0718ab10b721e84a388c3326aa118423782a904ae356a5bdcc31276a1bda558c5b90e6e18cc3968c4c92db25b42218d9892db25b4305498f921633724b6ccdd085e242e6678d8287ab527c69d4185830a11e4156c4690aba155c59341858aba156c2ab818517c211ac5eb4185855a0614650860b07aa242c6c781a51561242e2ae8559121611ac29f8bd892170f542ab8185055a328455a812d16f50f56a4981850b4e15742ac855712162e7c5f28bdb12da52bc0c8845907aa263c2284b9f855a15742ac8b9e92170ab42ae855912162e7e10b81cd032230da485c1851afa0ab490d860b0b4e15742ac855717ca2f6c4b694af032210a42dc85b5181510a64858428830b0ab42d3855d0ab2156c2ab85bd030a2e7c293842d1892303c5f28bdb17c225b4a5781910852194c0e683d525d1303e293921b0b4e0fe4607846917e1303e2de8c0e9893061490d855d0ab2156c10b81cd032231241fc8471241a49dc5f74c498aba156461bc46b17b1303e26d807927552e7e156843d173d2ede19694b725b12e7e0c2819f0c1632d401a842d1b762c5ea4490b325550616305843f085a10f40c28ab1034a37646dd948910b21fcc676812d21a52ac62ae8557156211e42348aba830b2c5c21e842d087e157465a8cc1195252244288847030a32941fc8ab10a76321c2d58c72962f169c58b92a7181d2c5e21e85a7254e12e461b4ab18aba155c558846b15690ab6156855d0aae2c742358b16855b182c1568b9f0b4e23041ff8c2519d64cfc66e4b9f8b4e)) (q (ReplayFast.packedGroup 6 0x94e00b818c836f1a3c2dc86b503231ab40db872d0e8606240c8863112f6133a0c8c1b70e86062439687950322084e24a85c6832306dc3a1872d0e821aac3568795083a06343ba818915f2241c307854f002e084c0628ac324e62d9c0c8847d0096010c2708436839b0a9400f8648836f094c35686ab04e210743ba81b70e8a1cc43ca854f26e600143368601031a005c109845b27361144a8f81cd08de1dec6748dd0884f4a9c2284271836e094c3a287310d5a0f4c3ca83cb04e21594366854f1ba109c63ca889d0a9e06ec0d984ff002e04c409985ed003e25eca66887304be2c9413884270c4113fe3668dd08897112c27f450f8022006c00e85ed25d9142e08494c089ff1dc42718b5c8897158c3b8832509c628ca0dbc2530e8a1aac35681c3036e09fc20e88ed07a625ec3669251127a110409b41b784a606dc0df87310f2a112c1e5889d017e2c940c680f904bd112e12983730d561ab407f801f0c920aa220ec27f11da2332129c79504a615445414253883a094c56144378e36483a129c41d03121aac3568795085210dc00b813304a61cbc2e388cd0c920632129c1890bfe247403f85f104a6097a21bc429083a353c3ca81890d5a19644d685510ece1d3c2ff907d086e547c23e847b29dd10de21594ed04e910a62a891fa883b06243ca841d038a47ec3a7870d0d561ab455f9372883b10a407f8d4f03121ab412c80bf0552093c20e4429886e353c0c4842901fe1aac356879504be1bac4ab82a9157e233438686170c4110a621b80f903121ab421485510ece396414c818d157e02fa214c189085110de0c486ad1a8610a62c5841d8aa217fa0e6c1ed17661d140e6400380061c7a0a3c003028d106e00187e0882b000c3f1441380061eca1f3c0030fbd0f76001889087af000c44643d38e761cc42e343cda4ce15dc6e843cb8d8a0de21e3c71119850f16a0d896080b7016c91a43a18266143a19dc6330c6e17345b741dda60649720d6d0091e5a0b6c7d74185a5c62fac29d8ab481c7236c742945e81ab0f741ed40bfa25a19e43ce86ad054a007c35586490b8e2274365897b01aa10cc31080a3268a48fc05f40d58f3a0a9400f86490b8e1b2c33c80d50866459a06ac6790f3a028c2228a830a2502fe6f38b5e814b0644292402f8b6a22a42ce4003817e000c07180d5030a00bc61280a504ba33746a88d95035a0bf2017c185014a038c2d3802f067636542da85cd19ba0e846a882e501fe111c62a801f1b323494a0687e903ba211433a8c808743169c33e825a8677061466e83f7267e07762d38185014a129c6c4869302ce00bc0ee855d0ab2156c2ab87e90fe221143df886b0aaa01d42858d05001212e436e93011b1e360c97a841b0c0e36620eec18507fe33ac6128cdd267e06b63f488450675061607181850b4d029600180e30b4e02fc0528ca1194a06162de815b87f2337a052c0bf01c602940dc815b004241bc071415b81c606e40c285a7078a038c0dc81e1030a011c2d3801702e2087400f815b074200ac08a81ad2a3e10dc0ee43a1830a169c460818500d2169c0d68b5f0d2645241e983d7090d029605f818501c60e8400b801f014a0f1c0d8810911d10f1e05f83a1002e007c0718047014a1c8c4be41ad81c6011c6c4833b10aa1ec40d690971a75029607185a7013e02940508c8910ca1fec90383c7089633346c4884d1a750f1e2ae85590ab6155c28f8bef08d62fea1d0c1850b4e0e841e2c8c101c6011c94b86df1b1234ec426833a874306140718047038a4a5c1d08d890942363a1d0c8c10b4d077628f9496830b000c07180d5888235f205fc18503ba038c08a80bf01aa06e4837415b888a038a05fc0e30b4e1a4c8a480bf003e04540238003013e00ac03184b5088a36a206ac0e30b4e1a4c8a480bf01aa07ac05080c881ab038c2d386932292000c0fc886509aa512425a8da8817f04540238017282e4d940d881b9017e03540ad81f883bb038c22281dc855b0ffc02f89aa84b716d42e692d4830b038c25184b5088a372a001c185055a0ef412d871b000621a212dc185078e0e841e2825a878f096c1f383c587ca000e12d80e3088a10cc00143a18796095c68b425b830a0ab46ca83eb25622124429833a830b0ab412d833b10a2211c0c2425b81c610cc222825b07ca000e1d0884910a615742ac80030aea104a1d0c4b51b75096e07184330aba15642ad8cb707960f941e383c5001200042b983b71076211420a8c2f04b6342a19dc0e3088e10cc6cc948b1b050ab622080e2830b0f2c6828185256230446ca418587da0fac612825b1b29038e071842f0309068e18f88f4830b06141d040e3830a038c0d181dd897a0cea0d1c1a30a7e068c0c280e30c16169c0ee8ca92912128c4228caf08d6110c41d8693093a330468a8df5003a32ec64e8ca48347155c2ac8b390346110c21781850c16077429e41a3834615742ab846d164d076e2dc87370c66257c2ce41a3834615742ab846f164d068e0ed80e3076a169c2ad8557079a0ab4243841d08a216e41028b311812068c28e84290d261d0c91e863b0d9a1e844964429830a038c1da8c9a8347061430581a3035232d21e6c1db01c60ed43af855d0aae2c9c5a08b0f138a469420e943908a2188c8df41db830a169c0ed846d079a110c0e9842924a2349a214c5590aae) (ReplayFast.packedGroup 6 0xa3433c8b990536110c03384310c2a18ec119825d165e142c03980dd08f229ac04780890106064c8dc851b07661cfc24c451b8e222e6406e874300d613b48a382250eb1142e30a80670c7610fc06e82330c86470c010850b08f2023c2898c090e6e01ac60a89cf044a2e4a289c3b30a2a299a285c643003618548e180dd046649fc439915909c3373c3a98ab122e9127e14680dd0c2a08cc33c825d02160cec14e84310ea6373a24cc711051a171c30a823300ce273c4bd8925051a019c21886790e2208cc30a89cf0b8e25ec221843f1732037446b8d8709321d348e38a5f10e6455c36d8dce8933185411981d4862f1c4433c80dd0c2a08cc19f831705520a342e384430e9a16e40ea4317867e1c4418b840188861d3218bc33f0746078c30a82330b721a540fb939f0536491c01094128433049c0968a1e827f049c0948a8e81c7086c90a40c98b521fc43f687c91142239429d8498817f148409f8d810e2502960258695212e15448eb40799296121a032c4810431018603282a300c21004220846d08fe11ec33e8317017e01e4052924d06fe32b407140a5854a007c06093f509c101e62208401088a11b423d867d062e19bc064879d115202fc21982a508ca49fc149923f29d616649bb8079225a0294929849f243225a46568a2e81931e744548679054a028c07a829f29c624e441f861d1b4a19dc053801d0d9a119424f813680cb2d7c030c67d0dea110415182570cde0a7c33e867f080211ec152801f017e22a4513912d0e362ebc5398011003600740328061268a47e406490d911b628bc9f742b5856a2832270c2a5053e24e4645440188f611b42fa8b5f08024c849da8b5e899f39147a44483a5261bd223ac05908cd119693f805b246a0164064445d82e2148a22dcaa128fd10de4398225126d1096018940e870749349299218852749fc02089ab26de1ae43bf423588ba24e2110c46d127107be17287ba83171f1456e4103843a322207ac0a3247d03c64c291390ea501c632989388047088434a903d0e8a1d0c0c5807124221c1401180f1010203d43bc8103272235641ce811716e205dc533410381ea1a5481e8221031601c49088705004603c408182a9011e523c9254103844201c401180f50906095c9bf808f14cd03d634a80712422062c110840b004608d43a2873b0e8629e412f824b061207bc1e940f1811a102c08180f508ea0424a5481f8804708d43a2873b0e8601c453c818b04421a5481e873126ae008c34a82c5004217f490880f10706102a078c695058a00842fe90e526ae03c461d83ff09b503c6462845080e3088434a82930d5a062c110873b0d2a08d421b842519920dbc07886950e7608840c58437084a1cc43a186ad19920cfc038836f21ca4d5c9fb874508f60aa40478257053207942b88dd080e30b1400e90e526ae4fdc11a840b12be167403888cb0c4110963568425044110de81e808d0816040c23a850b0ded062e110874308fa062a212c6950d6a1b3c14993728443116c34a87450e621d0c21b873b113a1ab411a8649119a109485b868708ca062c110921688cb1d1439884370322116c34381390e76227434a86ad046a19244668137084b047c4698273084a127222dc4370d5a1d1434a82c5002a428c87287fb026d10de34a86b5086e1d1487287fb0b7a04da1c1c38308a110de3a2873b086e328c8ab8a5e886f1b641e9922f216e234c3a28695023e12748d18465243909c69c5827481e319244f7402381e2008a0c5c69503160b1c00a82c30b7a428c64186b48317062c00a82710b7a11ec851442984be0a7c7f04271867e16f4398823504e20f4c0ea842d0c4109c634a836f0b7a08d44f4418b86de16f434a8235031627a434a82c5067e16f411a83d3085a45ca0c5c695058a16f43a2873b0e6208d4324889d14f243b2011c6950102062c9af82c50e761cc41b7827105521b5ca6193450e8a08d4214923f131a01049bf802300e6329c3568775017a318423c90488853062c1b7827105521a54040935f058a530c9a2833f0e8a41bc21991a313ae10a4149825e88534e2c39d8731090e2d346ce873b0e621b5c3a282350ae241c40f286510032297a149c601242109c6138866f07a509c6040935f046a1a5416282710db211fc23d8ca284e302fc367895683171a54040935f058d038614980e12945020604083710d2a0b1c01082c3002a234c9a681910a9e08d469f90488103153c0c8808111a61a5416190490d2a0204163818b269a08446b140e18c9a03820dbd17924b902060c7871123fe02042da85830322153c34a8235036e09c421b825708b609b426782c521ca005453384290e11133e8dc8a6b24b9116e8ff854f192209e42a48021174e0b1221bcd4f1b0e097c15485d10f2e0c2433785c684e3044c09d8659008633f20dbc2112302322499b40818322490a035c1b70e861d0422381d3210201ac3a181890b721cb439b87410d26452457c948518ad01ae0db87430e82111c03581912102153c26e8ca280d71d0c3968737036e171c26785b908fa020420e86930d2a01aa040cc59055101ae3968737036e171c3a185b9099e15e43a0844720fa42040358191052246d414d8a1b087e2dfa035c4470e5a1cdc0db85c7099e094c32b82910e861d040c4907d2102074c1d080170a9e373c040806b04bd))) (q (q (ReplayFast.packedGroup 6 0x84400b801f0842071c2438717183601e433682a888431b44099867d02620e6c1088017003e10849fa81f901b2121a210c7390da204cc9f2867d02620e6c1088017003e184c228848701b2108463846138cfa005c00f85b31bbe30cc30989171df11ce636881330cfa04c41cd8211002e096412e825301b621942878d0d0e720dc43abc0f1090d1ce61298d0d02660e6c00b8079002e007c06087568da307b40f58c8b0d3b08440bd436186a6494c582423586c20812115c69d242503ce079823482e716ac867414f829e05ca002c6cb000905261158148861b0a2418642ef8ba20bba1e8c6d107a11c7e009871e884b0dc439c438997d20e22040c06b01010ab601f842481f703ec15644b1804212c23afc5bd27551d6e0f08cf88eb301642568e8c8eaf4204671475386a62e323a6cc85258d1cee2da8a8a8a2b18e428a466b873e0dcc2ca88f7058e19ac2c293d685d30b441748eaa859f24c402482cf05b91af63fe8bc880071a843c180028d771af41eb40038bb6000c35d86ee8e734914152808124651ca61f5891082cf059c29e47238536095238fc0210146309a1e5c76d079625820d8c4bd0a7903060608d3f042206c470d85ec8e33010407a8db913f60312252c4a51c991bf60bf9186892703341058791175a124c41685db22021bf412f4713a2d61b4c6cb470991524b7a36fc79f0bf21b142af451d8a3a31b4705802d1ce11b6e00f85e484271e5410946d7aa061794896405b82de016a35cc13d02de322a24cc01f0932063234ec13903222a7a34bc09110e6323c088813c8bfb16042c686cb26e517962f88c1c8bbf2fa41c48ded250a177c5f48389090637b22efcbe9071210146f644a998fe0dfa24ed24d06fe01621c4d2dd1ce200d475841ad8bfa06b20dec20b027506e63678934816f4dfc05b93b0834f1a5c24e4119a72e046209dc787294e5422095c5ab0bc903160c4915b014606c40dc80fd00563c1c14585e6814b02941c4407d9ec21bd434e4059880a4a4c94286f508824a149498045258601645e18ae917860c8c56e80c509522bac74a90371e8601f42a48205204610d40e9407d825614ec03e40c5887a1d4203ed037034e40d47a184350bbe178c95c90230af61f9a02cc04525264a1402c8f610dea04f40898dcc80b3062402c81b903620314060877f11d2119202cc101008a016403f843d1239016602d8045012201640de928525260114851858520fa1ae403e9377027501f60c4807d24e51ae6a508f610dea3732354c323221a0b941678f1c8d072194651467780fe2e2223ac05f08e919d600988b28cdf121c21084668cdb1fdc55792548cd305e40c488f9008234fa326c69500461ada20ac41510160a12324c741071a256a1a2c639003e1cdc3a18469086211ac1a286490ca6119c0f283a28c9318e4319801f0d561a4c1968ca2868b10c4a6b433b868a0cec47e879b003e0a6c30085f31b160ecc319802e868b0cec8a181e503c623f43fb879b003e18042f983b3068a1dd44838693284a299a1a2d48d0c2600ba19dd14303ca1fdc00f844306760e341a2433b803e1e0419d881c8c8705449ab40e38436038c31bc2d7266d18d60108073058d18c609c813f0a79187609c90890a79182e107890f1555180e9d981390a7917f66428f208ba30b8c170893080e3007c4668070872f0e5c8ae45a98b6e427a2d3c3e31a1a36b22c1cc411c0d15e60d981bb03f115de216840a8aeb00fc93d403d807a00ec9b345738b1648922b8ca9702720c8a2a3c2f103de151a06ac46101a90d0e2e3834311ed158e01d82eb2579157660487371152076a2adc86112be102a2accbc311b22ba22abc08f0cf5155615482590ca114be4ec89a30a0e276a262c0cd01da457c8f941a1887a14f40d084052526151c22084c51d0d06862028257250a473c03692930a8e10f42aa842d1d3a14f401a88710fe21f240d092ab098a3fea0d0c53d10e21fb445087e9108a0bc42d78035016206940d090e71aba3dac7fd85c30c0e14bc3f382b721a2163c3418a290cbe000c3e64555887a101494985470a7a131479645498b5606522a3c53d087a12e4804453d8a9214f421e8ed48a7b14f42a38edc8a7b09746fe83f30a79152676d85490aaa398c7568edb087e3b7c0d7842d1dad155676d84410a9312d476a454787e214f22a0c017003e16042c586688a7b50fc75641cf842a073a292ccf10f5d14861e991828a3f1bac30b802e8a3b00e4019803f1bdd086610c81ef2809086670392651bf104fe09f821913f1146e18c8a068a27007c31b914d298624d2285c72f0e72171a270c7192259127e047860112e619ec8968b24893318c433943fd855652b218bc21b02a64214959915284670784479409f8086343c07c8d1d26de027c43940dd89364dfc87240ab846619e430a80ab00ce18ea055d2470156037433c82a90c2a09dc3cd8317297108ce33c861501ba08cc144828d00ce18ec24c825f053a127c30087c309da144c144849904be019c24f83fd046618544c586790c020a7459a449980ce10c433c86150c760a24221828d053610fc5cc80dd04660974597850b00e6146c24c807f010e2e248ac817109c1126628d86790c2a019c31d8b9905360a34221843104660974597850b0a3a1e6424c451d846603746e7875300be2ac453a451b8512) (ReplayFast.packedGroup 6 0xc5e0c8867d0cf215446e990da85e704e44cd853c85d3234444b813d022a035216ed2af0cf62d820d3c7a1034d03d607c80f485570aac80f8e2085570fa41fa8fca851b19f42da828d05560efc37586ed18190aae33e86550e8606241c6428d887e19f4300847d1a26256c19d82a904ba0964035801f0c920f8c2da82ab1a360b743ba89070c1e0a3434a9385224604e4045816122b244a44e68f251c4a33dc8848fd885bb19f4300895b0e6e0de2155c67d0c02256c39b83790cfa11f400f8649120e1a4c09b42878b9a0e5a140c079104d0806100852d1965061e03c8178825f20d424987d1244d04067c68e911e7a40bc7ab911481234ddc91a8c530ec102360488475090d0126143843d20d2012425c893080930a1c942906b05ba0fac82b8a5d020204bc37a801f011a01e40c38873009205ac81b87510cda26620c3c46121ae5292024c08d050e4a1483582dd0202095c1f5905700b6537409781711eee170c52e900f085a417c1d48161003e017c1558ea91eba0a04022822910e6148c7d281870c1a1fa43f7888b103e1a04954835700910b767ae82ab1d520a1c942906b14ba095c4ef8f7685571104143d04f05560fc414342ab9eba413c01f817d076e20f43d6825d04ae403c8358dd51eed02367ae808f011a0a1e12e906a811b0234827900f0bb60ffc52e9057097a48044988c8501124cf2046d00f011a0f8c097840714ba415c83582811a4222543d4909504ae3ddc87186c32852132c53f9062850316aca2841df9dce3b620cdc2911bc505760cd846f02b9066e3ca873512be007c5f3415d83be48741408443050e4d54a31805f0baa2e6c0cd87f71436057491a812f21950a1e0fe85f504bd0a060fe85f505021cf4399895f26aa097a140c01722b2373a0cdc19b03be05746e741fd8b9a19c20efc6f50f2a0be40cc419b83121cdc2dc872d12be2d3445180110036066c94d86eb20da1da20cdc5b919190576221801714ed055e2e58670825b044c92480790279049637a8ae8818704940618b3309c62d02092c0c3166611e42728b1e818704940ab8b4127da030a092c125142a055c5a0815301861e8c6ac812d289625e418b90cd0502134a096c125142a055c5a08ae701862d1c3538d5907361fdc87f8c4f111e09743bc8043009229ec09e82cd022a23fa061c125142a0e6c58880c3168e53c43438af715ce081418c81df0a7e2cea061cb11024a285400b89c7073608140ff815d1692030c29d91b30d4620c409d881316760b74573837f025a0c9c1fe82f282bb0494a7a8a1482af055c102853702ba2c4445d819b024a28543438af706322b9a0aec1fd02ba049450a8153043613e45a38ef9298d07f6366819a82bb2d2429a815d0336055c0928a15062e2c4406191d4833713e45a3415d89ee2c7a0abc12502ae2852092c2e9024a1344195412583360494061816106fe15c2092c20515ce04940cd8b4906ce0ba411187a302c21fdc1be81fd15ce1b640ae937f218612c412082ab06860d0431e829103f22b4c0658259050e4e944048b4710260ca4352419b83362b9a195c501168d066e0cd82e989f62d020cdc161033607f657b831b0c05066e0cd8353046a1fdc588419b912605842b886d90f3208140fe8b1106ea0c941c9871103be20d42e38b3b10be18f40cd9389081a12044e3846b232a2ca216ec20516922c443c382011602260457342cf873a0aa20e8c2dd059e0b9c17441a792f61bda08cc119034d040e33d887f020506ce0c887950aa21bbc24a916482f701e419b415780f20844615413380f21592098ce570949036e0108cf280f3036c14d8133002e007c06080db00f20844098866d011e155c83f825f03a2378c21e840a82630cac06d82a31a9e01e40988133073608440d9836d0bda0e840ab907f02f643f412f83211bc60c342c086130aee52921d0c131026608440d985ed01b60a8c1cd83a102af023c0ab43a181b6071c6a7832b0d6601e4098821120fe43f412f83210b1a121218ac71306290cae06d8687155e06cc3d0829b054601e40988133073608442fe849f0bda0e840abc0d310e5036e098815700f20cac37a82110322005c0538133289e0ddc06d86b921fa19ec2878d87003e24a42fe839b053e0f3c41c840b12de10f40e843cf903219ba195c21100f2055c2fe80a70dea4d348bd8321002e0cac1cd921906ee0aa412f9321011e4a4c36693b5078b32b487443a18366227c12f432b8322319c24c83c48643227c5a7825482af055c19580790266084400b801f02f643f42cd840b018210b423d8da7122d070e1908bcb06320c9c5d541578656084487e81570d6604c4099839b0422005c00f859b0da201a48be83a101b205443e983cf03861f5ca8943cf874204cc098821102a2176400b801f00d2261c44f83cf22f91b46195807904bd0e860988133002e007c03483a122f90f3e14483ce8b370e6c65143a181b20e82195c39b011e49520abc13102660e6c1088017003e2574047807f00b623a464788d516d202a406c91ff27360cac2cd8ca302ae137c8aa858d26a9166e02d87650eda1dd45a6892709b6166c6e783c4865701fc12b808f002e31848b586d306551086108920a80f301e43008211011e1082309c6b302660e6c00b801f122e070c74f87d2884343f41cd8b3480f31b4433e81310736)) (q (ReplayFast.packedGroup 6 0x77e0ec87f7043619b404790fd166906de0ef82a103b21fdc09c8215044e289483a904904e61a7c24d918d01ba06dc26a82951779089e11390e504b741d4512422791fe40ac7a982df1449077e0ef94c5257e17440ec87f71449077e19b866c83b304a437a41d3874a336a0adc41f08cd04a63fb81290c022abc078c7a11a621bca064c08505ae2522032c065151a27cc18f8a8880cb01944fb831913e90196192831b153500be2da802f0cfa0194064818904b61ad490986930659019603280f1005e492a032c065005e19f414685b51b5e172c8fa80c904b603c44ca8a5f04c64e3a064c02f0cfa074c23e802f0cfa09640ad937f08060a340ef812901e21a842ed82fb03b203242348227179a2e942658c02844f0bec113827513ca240213ac22712024ce43ae849f17ed089e5e28a45179e2e54a088475115a2d8a064c5db01e200bc33e812903be0d4c06491d50a5e09d42348c51044d0326078802f0cfa077c53285db01e200bc33e812903be0a34201825902b64dfc0ec82fb0d420324297894d12021d7424f846913cd0326078825d0bb600bc33e812903be0a34201825902b64dfc0ec80c905f61a8423483110162258c94a822712021d7431e849f0e3e296c68e8166862315a429380f10bb600bc33e812903be0a34201825902b64dfc0ec82fb0d4211a4228840d092a089c480875d093e115452d4227947e141c5e341d98efa076442e878f08d2089c62880cf12c6149c8cb849284eb291c5e985071799056e0ad81df88f200bc33e81d396ca2652094c29b03a6077c3d1812883bf056c150867d03a6007c017825b0b6a12620e9c79b051a00bc33e825b03a6077c8a181e309be1dd41e541df805e19f43cd829b0b6a2d942348c3e83a7224c0adc02f01e2299a09dc1d30f6904a633e802f0b6a1abc1df84710c3500be33e813b003e00bc2f8825d0dd61bb407885b502b6077c94a84a509a204a20efc29b1ab21fdc3a2846b0921056e300806482771bb40788481079904a61bf924d01ff04e40ef402f805e18042b3806581e2499a017c0f1005e284c2f886eb0b6a134403280ff283e007c15484a506fd019626880651ab20dfc240801f051a1bac3768abf052e185c228406589a211ac24083530c020a3437680f10b6a1a842ed8527230a1d1421e856d0a7e177c32686db0c7a04a40b2806502b604ec5369193140104ee3c3813b0732298c4d3911f14b1056e5238a4b1486426488d925682531b741c8829b023226a437f878512d216ac9f4406594ae294409d8a3c805f04a401785f1051a16d454f81890a9617fa017c06504ea06243fb815b0be2096437586ed01e216d435085db157e2644188802f0d2a18f450283331496426445588a706f60d642be8a1c86f71fdc92b86a91486150c09c43338f220c643328a3b116a0d8c4cb406582b61fdc2f882590c021bac07885b506660c4403286628667056c3fb82590c0203c41bd83330cc50dee60c85b51a02541c0f591e718c50cce300806484eb056c3fb85f104b2180407886eb0b6a28dc6809507062207ac6318c1923cd056e0788a150c0203c4506825d0c0203241f983ed0fee06242f8828d0dd61bb407885b50d42282c13a86c50ed2147c37d84e114320d647f28fdd1fb23c947ed893b02b606bc74042758bb618f4480820b00ca2672094c0f11425049e9f9812702522a52078c67d0b6a12c407885cd1b5e09740bc807904ea512c4688b7284eb16d407884b10b9a36bc12e817910fe005c00f8693240e264487f8c190aa903c619984b1002e09d433e80f108de5022078c4b104ea096400b801f0b6a0dec86287fb01e10dee2b9870d0d8903c613a825d0cfa19ec2588017003e2afc39d8b6522b219b4078427584ba19ec03c84b10cfa09641df91a10a1e0dec13a450f84b219f41df91a10ff617c437586ed10fe19ec03c8017003e16d410d866d0bce0df438a93c3182d0dee3b787fb2a3e0dfc1a6921906f62b745838afd0b8a2bc213ac67d077e1bb44548e4e81e3451c24380f104e914067b684a31edd12c62588601002e007c2da8d1b242630b4a7a8b3489a701e44aa44cb8d82127a258c6010d651296355841d0ed1127e54388bd19ad12669508bb688eb18fc23a4495819e124e31f90fb235d00f601e8eb088eb1e2433240c9851a38c40648287887a10b471684751c5503260648e2d1c0e124c6f88e270b6200e42ed867d0476030c3f487f10fda21143e488a1085e38ac2a4930f056e4d1c0ff913e8193381c2498df10c46389c2d880390a4e114411d8cbf01920f8c1438e128927389c242c4b5088a38b223ac441087e37c471881af1c0d0a1e2da842d08ea10b41438dac88eb11d42188e30850f116414344759c4e324c42187f30c9511be00f8abf0bca193c4708486880f12142d1811522e90ff6152801f12fe1b120f3c1e70f6d0fee2218b7887d346743799503042645921f0c13913fa14f21e7c60122a50f1e5628aeb13722b6c06688dc86930d2404543b780f2425a1d0ca4900f20f821cbcc97069d0e367b993551c7907d60458711249906361b38c5a82bb06cc18b854f03221e5400f8551078e0cec978815d031a07d42c985850eae3dc20fac191003e0cec0d981f504250cee386870b07f50cae03c88f88367007c0d98191003e17e42f885511a950c9e3ca8b3d1d8d) (q (ReplayFast.packedGroup 6 0x110421f843d085a37cc71f84651c75005e2ed83b51c7a50fc70485db076a38f40b0943f0b3e161c0298f130bb605841da8e3d287e00e464988430f824bcc792859f0b0e013c41e87ad1076425485480171e6e11d42f585d904aa196c87594c284632ba4110c4f915c9080638d818480c311ec23f8060832b0aac7e38fc507de3872030c06124a9061614f80c788fe08040ca818509260e4406382a504fa278c4f0850711762694118852700f208440a981331aea233c1108bc084fb061413e8b5309f22d4213ec2a5030a124c1c880c7032a0d4c18b88350fa215ac03682010cfa1084236841104161252100c493032a0d4c23f83cd032a11fc152818509260e440638353062e20d444286790a4e19fc1bf83750952008c0eb8b1d040a080458d4195892609f40ca4317872a0e4c10589e2832b0c5c058818509260a944de8b21032a2b2a18bc18509260e4406386790cb60c5c13e8e811e4a3f949db8f8084fb2b741c8867911b609f41aa842515f90c5e977831709260e4413e8185018e19e432d8e811e4a3f9466c8fdc862f4bbc0c284930722031c33c819f093209dc8f283170cf2484c8ec4499833e4bbc0c284930722031c33c8425062f236c7408f251fca15247ee41958f1a47020c2c47f0cb625c40c29267054601e41088195014e23c462e418588fe0c5c0c28492827f04e409f41858546061448483cc830b061418bc31709270a8c583431785460c5c249849b156a2acc294849923a9126e1518499163a14dc8ea4499862e09f224ac6470726440c41a82410fa2097c0368a28892719e414f879d05fe1c3c2a286ad24ea19340eb8374892300bc9d241418f420502247d2ef12a9123633c846b1039120e017825e8903179c924446f887a11ba23ac27f260a4bfc78b82891e2511be79e846f0742128479d446f864612e479e4465835e38e221cc439202e002c224c4bd064510e60058323087a12e4816400b88723cfc224800b087e405c71e943e889310e42248441202d11261da8e3d089110e6232800b08ca016421c901688cb016480b840f08920f8c07b4449a87e3cfa21cc439096a40b221ccf3f0b623a4c6eb87e9108a3f8c33c84491f7e0b3409287410b7210e46198f8e824b3d8409244398872408495684a30a1a4a0c813444982262a64749800b1e7e00dc23290350b5e3f8c173823f0fd221142249017095e409c28b89d72042143495680ab1f1d1196247938d00173a4c0908f3f206611940058f8f015a10b480b943f1c7a3dcc0c4842f00be03bca7d400b8242002c216901688cb519c3f688a10fe21f243f488450b5600dc81081af0132181c98792ab056e4344316841903fe060c31f81ab0fb2426222ac1b925b1031602380c4872f007c020862f072d0f1e00f805b08a906ce33e846508fe4952053c0a708ea01fc152801f010e261c151821100f24b140ca92151a65065633c82a50365029e23a807f054a007c043898708da029c14f846e814f11d4108807908da023c0538c2b2649029e23a807f00f20a9400f808716ea15442178527130e084496281a10a7a023c151867d033e11fc33c806d053e51741e383771e964304a2380a7032a0bc44478ffe88fb1644097447588f611720d9c1b30ed511c601186b288df0844152801f27ea24ca232d3b52641117623f925d0cfa11fc358921688ab010c22e4415810e087433b43f5898a368c4e140f788ca01e402d80f7247d04b6025812c8203082c066810087d30e1c20a40c788fe031c65143cda3aa2c72063cb9d08da081a060c017003e031c06043cb8cb219121e2d25d180a328a181c303208e0fd481c43bf8b1a09440424237a5f608dc69180371d310eee14f8de285ab11dc8be4245a8da4cb2097c6a9048a14f417582d51e3504060978bac817f0eec02581430422237c84b917b02e2086c0f0843d29e2005c20185fd225a513c2168441087e16f400f83a1017e234402590970806097c12a827f1b0e546c310895501162eec59f81008287050c19b83bf0096050c0bd8896877f050c047887e8777547c02585a90de905162a3853c8287050c37a951f0b7a0eec0bc41438b6e52940bc92850905003e0a18145001d04fe09f8322876f41cc1f98582874b004409a41278272049c29e437b8e9e07d4191435984da305a199c86d277502be06980ae865b17c437a43119d1e136485b84db0daa07ac44f42a19a721b3c017926e852b0db470740a580960292117c10d045d00a630385c1074e167c4458055074e21143d3848d0052106207cc0f90e310a361db933c84eb0b14668879d25ad09ce2eb8b9a84b71d0c51842278a7a129c25f900282df01fc0b781710086005c12b82a903be53cc24341df802e007c06f8523271504f63ca83e8822301c435940e18c2a19cc619407182e201c4a79807102e249f421e852726b601e4021813d022a5344088802111a2225c5578687002e04849268d81153e023c5b08cad005e03848c0912d06962bf4634820515ba2bc44118b2280e301e45578071093a010c09e811529a204440b8808f03bd01c600b801f00f205c434387fb0086225c09e802102220454a6886ab0d5a01c45579147011601643ca808f0bca1b5c8748b911ee5077e9268d8116c20f120ecca9f0ce64dd20dbc1d90fee077c0db822725da196402580fd04b5089e0ec87f7237a) (ReplayFast.packedGroup 6 0x2342cb8b9b14ea19ec0bc834f2461023614d8b7925cd009e0068679003e47d412f869f0ae242dc875811c803f007c013866d0192110ca65808d29f9032600680270536007c336867928e219c412f90ef011a0b1c9918b3f08861362046cb710239009e00f800d0cf20aa401394710ce2097c2ac85710109009e31c8443299610741d7935c803f003433c903d16ae097c00f856906ea15c41bf859706021c4439f8515215d007e1ce839f0536311c1288309125a019c224400d8cf2007c96b825d001a35ec12b808d0dea009c2c482c4811b00349a8808d003e03241bf829b248e0e7c1be8d7b0cf251c412e92d70b72344c5df93d729924ed4162851f03da16c2064c08d0cf2007c96b8c4b011a003412b8d7b004e19ac138402784ba1bd4006808d01220744695400d801a01e410881770bde110c099400d801a110c046801f06fa0f7c8d28b3e801b110c0468679003e51c496b825d06fe0df40068d13073a0f1c57481ad0c8640f40bb81f90efe010c06980fc801b0e7433c86f5225a53242dc8d9b032e0324013800c803f19e4243801f011a1cd439f86330c72037c32b805f0acd007e2f386390c6619e404682cf0886021c03f83df04a61cfc3a1813d0862016c2ff84df05d2118c00f45ff8bce19e4043843104a6429a218c443011a1d0c31c8679055254442f3808700fe0b3c16b823309be111c21880ae8bcf023433c873f0e6a166c3a18a7487bf19e4243408d811a18cc31c825d0ad60f7c0eec66d24b9023633c808d090e179c0f982d708c207722f3c67900ce18ec05584870bce19b492e867927ae048c3d08c0c8bcf0aa412b8650811b010c33c843100ce4f5c33c808d0cda0f7a26ccd7f078e2ba21efc25704e319e424380ab04e10f1ea3e86e70dca419a192c4d90bce0c9418d83de81bf195c06f83c688df11bc79a45ed8d9e0e563d08394894b1b3425245798cf20aa22bac179017e102a0adc4490942056a1f3c387019a0f9a246c6790cb63fcc7c18f27276e3a0a207c57918b10f6e10d808f21f90ab610583da807b15d4156803c80f7103c03d42a5881e0a921e3c40f0919031620780c4872f103c1cb43c5881e0f1a180c40f0601007e00f83c48797103c1e54415803e1052070c01f01c1179e207866283b3007c0ec41a7803e069a006c01f00190bce20782f2827b007c09e433b803e0cea0aec40f02b90246207809081b7007c06d4119881e04621a3c01f068d0b3e20782ce811b103c04640b7803e02da109c01f0425179600f86748ba3007c36f45cb881e1a5a270c01f09c11716207860a8b6f103c9cb455f803e157a2aac40f0aa9157600f855c868b103c1a245b5881e4a5221bc40f086d03de20780f68527103c1494081881e0202289c40f0a2516c6207881c80b7103c02d45af881e2df22d4c40f18d1165e207859683b7007c0ed459d881e1e4a263c01f098d0596207816482d7007c0b5459b803e2ab22c8c01f18ad161e00f8d528afb007c64b4571881e530a2b6c40f246915ae00f8b2e8ad3103c5374567803e31322b2c40f14e1145600f85148aa3007c5f34547803e351a17dc40f05f5034620780d08a87007c9c243b3881e0eca06cc01f01b114ee00f8bdc8a5f103c6144529881e4102291c40f26bd147e00f87148a2f103c4d8450f881e4d12286c01f0ccd140600f89ce854f007c15344df803e2e2226dc01f22991366207899e89ab007c53e44cd881e3bd2265c40f121d131600f8902896b103c9ff4019803e0062077c01f01dd12c600f8990895f007c4bd44a9803e24aa253c01f1251129600f93b08943007c329449f881e4dba0eac01f03a91276207862e82b3007c0ac42a9881e0aa2243c40f090d089620782248937103c4e94499881e2742015c01f0055125620789b88927103c4e24491881e267223ac40f1375119620789c88893007c2ce4425881e26da210c40f137d104620789bc87df103c4e043df881e27521edc40f1365007e207801e83eb49340fa874e879b350c30c891a85e33c9c1788ff4872b00bc37b43558922213a17ed51f03410bde78284e8855732641f283f11df908de2c583df02b5048e207801f12f64ed40ad407b87b6313c24340018002045402c840f087201ec1f18f7307e2407402d82cd29ba0e5203dc0590246264c0218059059a01ec0c484a31f750626021828c80f716e433c85a50312404c7b68fb71baa1fec34a934d112a0bd484a84cd00f640440278c970b5a30240ed412380b20aaa000c11504ae0bf4021843900b2103c155800107c63dcc1f8901d00b6017c7b686e729ba4a3422387fb02c208dc0918fb68003264c2d286e706aa3db46ea92cb112a000484a807b05ea0bdc1cac7fb1f6d0d5601f92cb0a010bf602c8f3509463cea155d019094640a2140c44324f9045608a804305024a5a13ec03900b209f441783230872016415584491fb21b9c0b482fd0fde207c12b8f6d25523edc0558afa855712f480c427d864600e402c88b0807300e471a827d087e38fa13ec0391c6a10b471c82ab1be609f471d81af1c1109f601c843d1c6903fe0b080fe807338241558039087209f43f888411a2a37ca155ce09055600e42208e3c862f103c6d342ab888250fc71a40399c120aac01c8e34855700bc25d8e40830b061406142a58552073c684427d8b4a4cfc6eb8df28073))))) (q (q (q (ReplayFast.packedGroup 6 0x30c5b592c10932082c0369441106a1f4451489eb16ed01ae00086f515d2007c012800d1e8a19e4311806b01862b6c24a85e304161982035c001003e009437a800d1e8a00740358443284e34ca035c257004b007c13f80010dea007421f833904be361c14d824b004a335438d84cf088e4c0428e806715d208fc3f490a91a662c64370887b1f11019e64283b6804b097c12080010dea007433c80c3004a41d483b81d1033a009e33d84d2804b1bd45ce8ae916d612645ac820b288220c440b8305143e19ec0bc80790ea625547b0401f803e19e421f840b088e11a414d806700021bd400e8d8704be037c8be819b004a41d41d981250aae0cac1a440258cf21454122401f88f2000437a808f275d000612d80011e8a00bc2dc801d0cf2007c00680250f3618cc8a181e3053641140138aed0c360d140cd825e804f16e40008f45004a18cc8a181e3003e00bc2b5872d0cda11240ed94850239009621f8025000219e43d0895a804b007400085b90cf23d146198025003e19b4006802f18b2009c035871b08be1c22035c519027d009e00086791e8a121c00fca3100023d1433c8c09005e16e400e879b0c6623f48a1856b03c60a6c00f812f0d0a14349c18500803f000447e9378800316e400e8623146201ac3a1801f0c6600bc2b58027011610fc03e806d011e095c2a18a1b1e4a000413e407d9462007c0178679081615742cb825e804f16e4518801f005e18cc2b5867905521cb43a18737003a45bc1a6826d09da064c22491fd14d6156a00fc67914621d0c00e843f0e5a1cdc03585b90c66166c2b5801f0116009c15492c11ee6257c2ae86570719009e33c8a310e5a1cdc2cd874300d6007400f808b087210fc80e93ee803f18cc8b793d9069a0784a79800d1b0d007633c80d3003a0b1496b801f004e034c00e82c50b1a1e640818cd1043a0a44190401f804e034c00e82c50b0a164c2c69413058219e403e801f0b2e159426a825904ae042c128407d8cf20fec96b401f81a60074a0982c5004e096437a800d021604740bc807d011a011c00f408d81a60074a0982c50cf2009c12c86f502160474006817900f21a6416085970aca02345cd80d68217009c069801d058a1a642c2858d0582439433c8e9709ba378c0cd81eb22da0a24308873f0f49009e069801d058a16142c9858d282619e4013919d09a9009e085802701a60074162858d28260b04872867925ae110c5bc8a1b022e0ecc1b88139044d045e006867104bd042e01380d3003a0b1433c92d70207034c00e82c528261a6493784790b0a164c87294f30f32078c29d8a5e804f034c00e82c5004e0874a79807d8cf24b5a013c0d3003a0b142c9858d004e003412f86710aa2042a013c33700f2034c872801d2826110c84b83b90b4500760d6801d049e044c08b80d3004e07640bc8021002a439433c829100fa164c2c292d7104a13542c38799023901f60d6801d049e01f431c8633089101f606982c3003a06b41478c130536096408d81130cf2040c10b837f249a16b42dc807c8207034c161801d035a0a3c609829b0522008498b8113022e009c0ec817921ca089408191ad09ba30d43b2876d247a0d2c5e0801e820719e42d8401d81a606b400e86790205009e00e8679004e040e154825525ce16340fb9470804f11e412b825902260cdc00e8021002a093c148829b051e304c11281030586009c1e8844d225d040e0898337003a439415f8251186a040c1234251887e44ba0d6c1ad002a4b0c0898117035a076406990e5090622fa0ecc00d22c635ea0d6c679035a237c0178c09289e084c0ec41ad82260cdc081811301a643940d682479436089a0d6c67907660e74609829b08d216da069c67901a606b4138829b04ea091c15e8251002a008415c81b9126a1acc3b283b3073a11a42ce42bd8cf209c412c83092992019ca178c0d073e0eca128c06704ea034c23c81ad048e0b1c128859904e227c2128c679186651c40f5830b0c220e7c60642478c7218cc22482512106078c08b824684eb034c0d6829b0cf24b5c15e82bb0f3611a45f141f7888607dc5bc4271811e43aa0d6c0d30cf215c4154827504e2023c19b867b236e054434e854100ce0c5436981ad2176184213ac679055215c42dc8695090610740448635068e144c22a42718cf211e42b8937f04a7237c53341ad86ea0dfc15d87110c7218cc26d873f12321122081c5b92485034e0698253035a34e42b7846b040e297c081839b02a21de40bb4253835a34e4221846b22ae081c52f41ad854219c42a081fd1d2e297a070c67929e6377a069c447003e00342dc802f0d2a034c6e294c901bf19e42b8825e81a707dc12f401f8cf2007c37a832d233a16cc12c855109aa0384069859909ce07cc2aa40d38cf2007c196855125ae1bd48ce827521ca021400a93e5117d032612c8270811b18548c0800d0cf20aa46c391f5010a25240bc8224803f02ac0068679003e023483f80c90552523c08e40c9803e19e46a792d7019225446cb40c98cf2353c96b821508862a02046c01f001a19e40468d4f053651c496b867121de097a046c01f0cf20aa404685b304b22d5c888829928ae113a046c01f001a19e412f8597004e47fc96b93570d3a29d2013c67924620b0c4a792d70e7e2b0a00fc00d0cf2007c96b91f50e161a64221825f004e) (ReplayFast.packedGroup 6 0x451429e88a5066a1a049a687f31742348a04ac049001a3fcc3938f27006e327c7f88dd701721fc43f787ed0f9220a445080bb1996025432f85f706d60da417589b505a60cd429e934d1f51036e12b8f68809310b409b840505fa068421e80491e663cb425583a11e55012609b8405087a110417e80491d1612dc7434049826e101421e8049250a0bf406d94670fd21fac42287ad027e40141e38ffb025634842a48b6d02620ada09fc1af096e3ffa024c137239e0684202843d200e547c25b8048826f04dc1438e26806b069401a8cfe826f04dc0068e30826f0ed4242813f1c5a381c09b84c1028d04fe09f84bb1c6504fe1da86a1088a04fa0a3c4831c6504fe7198e07090604de6f88e27287e519c3f4884504b20f8c47593010bea4c44715413183fe36aa093c2cd0329040e081845b005e32141688cb8824b0b742e685d50ded048e2f886cb0ded048606b86372405003e0a3841324c2003c3fc411d80a603fe3048097005a01d41d687b90f7a42a444587c7056609aa073c4490576150a070c0110036203c10e84a68197032c070806d00021e5437986f50cfa0034a818749233a0f8c0ae817910fe23445c78157085e119a065c001001a1e54a81874901c2053c21e85270de61b2436786f505f2238417f849711fe125c1f1815d001a00641a980010e3a22fc09894330242021421b8f530962032c64286050b1e039c27b8a9481c300043ca9503233a0be41f1921700021e542a582130e91031e00086f4803300043ca832706761002000c02f01c2031c35680190002532467380ff225a069c3e7825f05360c346f18577150903fe09280e10032031c6ac81792536485a00cc12501fe038406386ab0d5a1e5400681230e6217f494d86f70032047418b893d150a10b409b4123801a031c3ca8122824b04943b694c6824b03840c881390906031c00688d10f2a1d3c011917b1fc20a6c6c3802681ff031c35586ad0f2a19e40e683fd01fe048e896874e81ff1aac35681cd08f60ff4070879526520a9c07f91dd002210a207fc6ab0d5a07341fe80e107a60a9c3668b5f077611cc10040e1827e00bc00686ab0d5a4dcc257912d032203840209349093a469a070d2a70d561ab49b986cf01fe031c00691fb095e4a6c89681910f2a1b7409183ff011e04e423c80e106de0a6c1ce815f0c4202a4516813681c3112c09c800d1e9642c40d881271fe23fa427180e082471ab43559373095e4a6c00680c70322048ca7881391af64c3409b4123890e107c21340ff818e003435586ad26e647ec01186cf25360644151806108fe0a7c953837503ae24f45bf80ff08ba109c0b5848e81ff023c22540c78d561ab40c887950e8a1cbc0a58123039a0ff444e85c70d9a03fc02c8125053e11ec06340ff81fe1b2c14f8483085243bc468812f1c19048e091813f805e513a091c1230e5e1e542e386c50d9a04fc234843d081645f4241413f8e5e1e542e386cd0246052c0c8874500b2023c09c83230e8a151449e88b08247052c39787450d5a06443ca843d02ae12a42e386c50d9a049409f819300e20b5c09141938d8a10f42e386cd024a04fc257817910fe234411b4125824a3dcc02f8e3c82971aac356814b039a12849df81578a96121a0a5c72f0e8a052c3fb8aaf0f2a13fc2e3414b8d5a1cbc3ca85c7095e1814366889d0e821d1435581910e3a055c0c9878b0c3e52ac49e814b087a05e44d480f50f0a177c2e4414b8296152c0c8872f0f2a171c366889d08961c8409341938322022a0abc19102721cbc3ca889d01ae1d140a7834d0115052e0c882350295053e0f081eb03da05dc489867a82971ab439787950b8e12bc366889d0e8a1aac0c8808b0f16098430f826f295608145648ad708ea16a45778b0b161a03340a5818308360fa44378530824b0f8c6218f72823b1b3421184ae81930b5c064411b811e06ca08bc0790cd1018e0f98062821717bc07a40f387f64a8a06dc6230b41005600a80da815302a407940498092397a081c5a70e3503861f58d2e81bf288c0e840d7822637da06ac67d0aa9034e02c8cac8193053c26340b78086172a031c06301a902ae9f8858280d71b6405b4025840607fc249401f8996083c15685c4803b0e7c1a1400d801a009400f8001003a102405588df00d641d40e893af004e02361ed8b3480d7003400088df004a08c2006c025003e16cc33c800d00d644440fe81570b6207cc43f941880d710fc000806b0f420be40468443080d023633c80012a06467410992d680d7007c0648025803e00042d9867908f209647a282a904ba0094888857301c20a74a744025aa0646742e886150ca20794140401f800200740469075003e009400e806b003a00040468025003e19e404781d101120b3c23483ca811b009423c80010dea02340478a24811b009400f801d00d710fc234840b05aa097a012c01f0cf20aa40468025003e000437a86791e8a0034167839f04be01ac695408d804a000437a808d1e8a19b4695408d803e15e2012c01f00021bd400e867920ea074401282a904be0b3c7a2839f00ee01aca05807d28e2174c139407d84aa0e9444f406b8cf219ec8758b2529b20c82012c01f0cf200347a282a8803f000400e801f004a0034035907503a2024403c8f4506fe42d48ac406b8156000437a801f004a00347a2867900d6)) (q (ReplayFast.packedGroup 6 0xdfc9268038804b11ec23680570cb60614012867d00c22d7c2fa8e7308824e1a030c65b030a009433e845d1ce6046c2208bc880af196c0c280250cfa02c402b8b5f014e11fc22e820502362f2421e809d1209015e2fa82570cb60614012867d02e9009633e867901260184752865b012a00945af809108f6061433c83ed211e4152012c47b0cfa024c33c802500c211fc02b8ea50132402c21e906501b63c2c04ed51f0dea4952012c47f00c202540538205004a01b402b8679012619f47d1860d1d4a026401b840d04525134228904b1c96375c293847b287e1fa422e90a9108a046c97592ad259a41541e083c31452122c19987cc812b024c33e86790cb6025404e904b08f6061422e811b07ca415204ec09500ae19f433c809300c23a9404c900b08f6117403f829f08da10f42949065078a036c78540958cfa024c33c8e5b16be196c236847b030a17d40da409380ae196c30392b90cfa196c02b8cd90b56024c17282cd05ce434445287f325f601847538e691cfa029474c40938c0e16ac8688c23114a1fcc97d800880af19f432d80a9087202e404e809500ae3ff475082df18720cbc14f89750c0a3e6c13b82790e3a1c9439391810026024c82e90591752067c1ea94ad08fe154a02bc095017219f405484390cb6463c02b82df1d124edc7c44057a31e19f405484390172196c95c89750c121c9c02b84351f410256219867d015210e405c85ab1ffa2a9c3f688a10129027633e80a9087202e42d5865b015a3ff477f82df154e00ec95c87f10fda295430287c911423e6c04a867d08723a8404e8c76817319f405484390cf2416c33c867d017210cc75240b98cf219f48c78fa320160b7c04b8ba9035202ea054c67d0cf202a482d842d0171036e1728ba2817710bc83240b98cfa02a433c904b289a416c151918f1f4610cc75292fb1c961fa43f890a90f9223940ff80b904ca10bc236906508fe14dc1fa8b268173067c19a8374815319f432d80a9085a10cc02b81730c12229461c87f325f63a6202bd18f0b5619f432d8f93287e4bec3f688a10c561c7423f842f1f423a140538056815b463c2d5867d0cb610bc2168433071208ec3f688a1219e3e8476184c31f2502a633e8ffd0b56196c0548eff05ca00ec6b392b914aa1fa42bd86051f36204433e829f273209dc1c78fce815319f40549059038e196c2228ea128ce1fb4450862b0e3a39d2054c6790a4e02a40308450815319f40548eff0cfa196c23d84412a3e3a8435f905c815319f47fe85ab0cb60b9401d8d67257229543f886051f361f2433e914b1d42069405d809d8126538a04ac67d0cb6433c86886291996181404a843b22963e6a04ac67d22963e82048c67d0cf2196c72d93b71c2d015e97d87ed1142433c1f98e16809f006492640359fe250fc797402b8bea4fec14c40098012097409b400980923c9c09b8ff1193e00347f9800900563fac01a8e8301b6095c7b480950a7a024401d937d04fe1fa402788572152015c43d8fe91f0603ec145810b1915025606d80f701f2023c7c183c9088a02e2048cc9f0a7a4df43f48845009e029c1548215088a3fbc15281cf0ac63e0c7ec92cd073e114c2ce404f8fda22843f48845088a08149a48fef0126052a01ac02b026e01240068ff31fd6181c0048f27193e3fc412b8dd70a9230e45b68f690fd207fc2e19095108a0adc6d58a29009e474440d402b8012012409b800d1fe63c9c64f8ff108663a0c01b802b1f06182401a80a904ae375c7b4848d0fd21fb42e182a921521f1c02791331fb23fa419a839f059e51941ff8459243a0b22027c3a7006e095c6eb8f690fd2015c0a490a9212a07c412486812266041417a930a806b00347f9860908663a0c04b8f2704fe0ac4134402b809210cc741800926363f642178fef03520252004c049026e00347f98f27193e3fc47d4809d08663a0c01b802b008614f416c90d30fe21f2401a8f83183e4bbc7b4827f0b86215c004842f217e3fba01acf2708663a0c0068ff31f5200ac021853d05b2434c3f887c9006900ae2198e831f5200347f98f27193e3fc407687e90fe2024406d87c9212a10cc74181310a7a00ac7c18035806a04aa015c4331d0600dc60f92ef015a3da413f88571036013c7f4802b07fe11646bd829f00f504c640884331d0604c413f92ef1f0604fc1d58db0827f04547f64131806e44547c18c1f227202b47b4833510ae08bc02780ef1fd902462198e8301da1fa484a8ff101b63ea40068ff31e4e327c11482d305b23f6429e81151fda0eac346888b18f218147c19181238e307c97788731ed209fc048881b07fe3fa2076c00d02623fca04ec0491f5204dc7938c9f1fd603b4741813f1f06027411d803b0a7a08e4169809f1fb1027604e80491d0600347f98f27193e1fa43f68845028e228422282051fde052e6c98418828f01247f88137001a3fcc05380c30cba197c06d860707523c9c64f82291a9a42a444591210d161a2415783d70f9a03a424a413f81f2111429e84b91fdd03b6024800d1fe63fac30383a91f523c9c64f8ff10452353401b809902621fa43f887ed108a1f2445082b726d602ec98790d10c5a033c38081ff01da197c32e8dab0f9a0f5c2e08689111504c6a338f26825710bc7f740db8b86036a05ccfd91fe63fbc3938f271fd60ea42b190ab198e) (ReplayFast.packedGroup 6 0xc0158a2104862d6a014c003005600a42358b8680531254061801b15d22b74001802b006e28ac014806f0f22082c1c880cf16b613cc6d581a317160ef4917823c80531344001401b892a030c1058391000600ac069801b09fa24fc5bb863f019e03ac0b0839b151e24248d9919312b2041441a80b501661f44415885f145246bc22b92f30f722114014853326d503ae24a80d309fa2ddc061863f127e250400d86dd0f22082c1c0839113ba287c4c1890d120232c4a1b882d0bc2177431284f51a06211c1d886bb0afd038624a8b8113122a4a00dc0d30dba12540618391000600ac5918b870a1223ec2788a2b0386006c5c540d388d6000a00dc21d216e4ccc103911900361314043857d191101ee10e879f00f625e43668a4e819744b4017950280072b9400184fb09ee281456e817b0409026600c83730409000e0658aeb01a62b9429b80c3092a026c11082030f1e445c3208883115e03ac43e91010f6e4a048469501223a2ba407087a1070e220443385c31132167c029822d10420fdc27d8099000603fc1d584c881c32b9410180c3222e067c56d91d523920d4c00c8517128e25140bf848881a72b14065829b15b608845748ae50406030c29b9117111220dc0cf80d3009e43c2069cadb2366126a065c22115d22b9410180c30a6e445c43e886d001a00643ca800101720be4065836f15c62b8445b8ad881970884574801906a62b9410180c30a6e445c444883723322b6a05cc00105fd01a6976856c80c7045409b40618bda139a02ec6ff261a074a010c02104461e8c6ac82a10fee110c222829b06aa1b741c8853f0a9a11ac21e842f08f2042c28e805d005e17e4a81919d24de22fc0be8f5311fe157c364808501c232149f4862102c214a43ad892080bb048c08586f7225a097c37a868f1fc22c9419088d106ae1bfc0f440219ab200ac3d1825d0dea1bdc34791d7289e0a84221844505360d541c8853f0a9a11ac23c8c2100c601740108d7b0b6e105202ecf4b0dea01b436e8827282601842ef86ff0f0a2b749f49393055500ae2a5800d0056441414d805d0ea21e643a7870b23f6006438285910b7a478c8fb87670a9e11ac21586e30026008438394e71a6604ea015c79900ba153c882829b03ea1d443a7870b23f6006438285910b7a1d9c1bc91f704c602c4069852320de11e4235851106f600ac23e81050eb212b4181405d801a1e648ab854f02720174000813c80bb224c0348a1b052e01743cc937f0266008ca13406986a6153c449847902720bcc318853d019612fc08c405d88f2017414b889304b204fc0a5405d852e000405c87dd0f321cc43bb854f02a6052402e824d00d223ac318821d0fa905260a480010fba054c29e87990e621ddc35083530a9e095414d915902330594318861d02320e4c3c88831106622e445781571396178c3ae86e882af27fc57441538f321cc43bb80010292054c12a829b22ae286a0a9c24d1126029a0a5c7990b7e151a0a4c24b2209049e0939386828f0fcc7f8413f849e029a099c7490d362e5a095c06d00c1045603680610012128c1f181151e5601b4a1f8008820715f41a84095a4322abc04a40ef8a9e061c12940d3a3f647dc1e640c985b63eaa031c3d9114606646c08dd2806f08743cf896b1646048c00d803726660b740a1871b02f2035c08184e5171500de10e801b07362c8c04380370192137c077806308d614bc14d80d2806f1e7c091821d02861b740b08b23004204ac16e813f0722003412e941f1e963fdc5e48e79006e4fa41728133055504fe10e879f0246008409582dd07362c8c069d24d06fe034a099c39b0e0d04ae43a81530255006e008801b00fe129a098c27f014d04761ca86f2818303040994051823a3312007c78f272a220c457908d10fa20848808889030614b410683870c8203341f38cc5223a540404d9281266a01442e18097016a167c00780fe82574c4c427407b843a1b34520401f803e01ea057c01f015d046e00f816e8233007c1f0410b803e0462061c01f0185041600f85ae81f3007c2cb40ed803e15c206dc01f0ad1034600f91f48177007c70f40b9803e2d92056c01f146d02a600f8a52814f007c15440a5803e121a04ec235040a2c4c1ad836716064a8c5a5409987ee170c029889b0bd102561ae8ae8812705641874091aa3e0e8406380bf153e1adc23c865903aa069ca3783130895013e1a9804e80c306c4004402585164cb200fc65b003e11ec0c2401f88da0a7c151802507c60184036847f014e117408d801f040a024c5848ac901222c3a049c3e301262b348468833236602540658979197902561f192548127124c27583ef12f2140c232406188da0a7c0128061084a10845af824122a21ca44064061804a01841fb813680c30f8c2368b5f0bea0a7c04980610cfa025404c8a0309e60c7c5678ac7274a48aa04cc09507c611b45af85f5053e024c4bc8acf09d611fc5684095853e024c01286e715a9024e030820b08da0a7c151802501a2024c04a8acd211a20cc04c8b5f04821eac3aa8399013a1b9c595409d88da0a8c0658b2d06c62b7a04cc8dd12ce2cb40658b2a812b0fdc0124093804a0fdc32380610f5609045af406188da0a7c151802516122b2423a847f161e08341fb80611599024623a820d00c20fdc51440618f9a216c1f591ca80af))) (q (q (ReplayFast.packedGroup 6 0x2e2012c01f080a007c047802900860094001801f00da018c12b803703123214050800300da018c4f8831c806f000c51c828d0cb2024a014c01f011e007c0368063000607bc017802505ca0b341f1825700520a6c007832908e202d47648eb9007e250a014c01f00da018c9438025803e1804014809f289e031c06586dd00da018c12b80250f42532406b8003059a007c1f1943f007500960418043014e0dfc1bb807314d603f401288068053007c047801f0c021bd4a2780c7000601b403182e5059a0b7c1f18257011200dc02080292992332494e40418162000c053837f03921c7c93681b905f60c9405680e9211a20cc8cf8104806f007c30086dd000601b403182e507c600da01dcfc71cf6277c7b14037a87e399c77b89df1d79007e001806d009203dc066804901ee095c001806d04ba00ec051807b006e14f4004869505d610e43f28fdb01f6017ca6f801f08c2190ca098c8b0a4500ee02480f700760a4c02082d7093e017410d941f0d050176024829301ee04ec01dc04901ee095c00186dd00ba028c01b853d005e00ec17584391ece40744a1405d809203dc149825d0dea031c06f87728093000c036805d00860194024951f01c9019602e804304ae016c034817100fe019433680a703be01c4067811080e3010c08b406580ca0174034807100f2028492a407980ba0974021828d00063214070943f07e252f2038c07902360dfa032c05d04ae016c065859900d2097406386f50ff601e4038837d0ee6010c03f829b016e040c54f93a280bb000c03680cd00060174051812a80bb000c09080c500ca038c16b8233043621940bb814d00b9019606280650277097412b812b00060b9469992c129be0aaa090c00303de04aa062c06504ba095c062839f025635ec001818b05ca0c74155937f29b651641a184d6818b4a1c0954065800601b403280a3006e14f4004802f05d610e480e943e80cb031412e812100ca037e3d0800301c61bdc09580df059a0b9494e406584ae0192090c0c504ba031c3b940c584ba03143d08021020f34c437b40c584ba1bd4000837706fe0314235926681cb0a3464240cd80924a4c0f740b9800601b400482df059a3eda051c2df014502d63fa934e80cb000c03281ef01ba34b2059c29b00a1026614d813c811b029c007c479001e0f6c0a38b34801f014423c813d018612443cd800d07c6284c47188e7275a285c04c80b9001e2842028c47907c604f403a8491018602cc5098a1911c6239c50b85350c8253fc0288dea80a714e4046835f00a502ce09e807508f20f3c05983530dba030c24883e3141e284c50c88e311ce04ec046820506da282438185350f1e1904a7f809b230e45c4313887d110a440408381e6811b1e3c06683870a724784029809b011a105a059c7a1018604f424880cd08f20f8c1c383a318b207ec1028a131432238c473878f0a721bf488b80530136105c090808d90fa060405a80b301ca0a0a03ac1470119014e32080cd29fe026c6f591870c4a00b443e9101198a0a14029913326e201d2046c479011901460668641230e4cd404d887d0b3e1774880882100a2447209ec13f08f204f209fc145027a029c0108ad4827b029c568813d027e051c565814109d62b3a09fc13f1405051e3008687011e20142ba413d95a213e409e8b54828b13f4565413f89f62b4209ec4f915a904ee1068209092104be201843d04b24dec017806501ba04ba099c16d02cd04be017821e824f049c16f82e31e9a0fcc708412780720fcc23782e720350486504835f14310466031803905be0b2c7024117851a034a085c12711d502960ad80a4821307bc0a24107870a1b1c1ee40e581ca104c0b181070ac104169f58a0a81ff008c9a140f5828e04da079c1bb090103ae1ac826f095d0386839874d1e3d037e9da86bd1fed034e83a8002819f00ac05240c5814a085c2a68d5481470b9419140a18056008435940958b02162c2e785d30bae069c2904081a1d604e203dc12f000501be01492e680cb07440014061837e4cda014c02906da0dbc291850f000601943d0806f278e138403d808106a20184a098c94810303d451380de80f71e8400181eb0afa0d0414d891500823f8424181d080df01943d0802906da1a1c10d85230bca1384266849d12ee0d440cb941315510196014806506da148c37c406580ca11142209174805301bc0c785950ec60d3c0518117053632442c992ef0eca1fdc6b682150052071406291b102124b92014c06f0536063c2ca8763069e32446b6802925b200da037c06f268232ac050834f0ec60e8c10d8c0680df0a6c2918037005e01bc3d083a303c2254ca64941280df00dc032c0290d6500de5e1800280531e6c1b78711001a1f3c3a5802901024912014c71106de03cc287802f072e0a6c8a181e112a644f49e98c910a16097c2c586f0803700ac3594003800611e456e801b15b6000c010872a8037000c23c801b15d2000c2688add01861254069802916b62b7a014c03702c2034c0148add092a030c1c88365152223ec2798065040e038201bc00300362ba43cf802b006e0874a78896b028601bc1a9809509c2053c03d8121069901be001801b15d200dca78853f0a4e034c0148add01861e4424a820b16b62eb45488b83106a060c0de87db105606ac2599434806f034c56e80c3092a) (ReplayFast.packedGroup 6 0x3c9a01ac0071e5d00c60038f24805b001c7984029800e3c42013c0071e65008e0038eb4803f001c7a14017800e11ba005c007001611bc7a080171cdd007600e80a7011e095c044801f08f204540638377289e01cc0dc83ff094a112a00fc01d011e4a1c08a401d803a007c0638036803f097c053824b003a031c6998d870e3a05840bc80270046001c1f181371e623c54736822d0c1200b404b88c31e4e0fe402583a11e520a3479583a700aa3c6c08683ac803b000c053825f04fe361c125800706ee0cd406d837f06a6061c00e84e10dea01640e587fb21ca070410b89a125a2284c5058a190a56284200ec00707c628e409b8f2f1e623c542cf860904ce200c3ff884b10821eb400e805f1e4d00760038f2f07f23ca484e87af14f600947954015800e04dc7978f290a4a3caa009c0071e823c5c1c58f388023361c09e40078006004400980350006004c02680070536007c1ce8015008200bc01f8482802b001c1ce80030026013414d8011003e04bc12f803b0085004e003829b0006004400f85db04be004c3fb807b007200340188029003a49246e88de30029004e00f85db04be001c14d8003073a00f40098041007f028404a801d064201f200ed0eb003900f61ce80030022007c009803b007e02aa01dc5bd2a3e02540078161249201f4115810e8027007c01d817907ee04cc00940078006004401e8007006b41d40178048800f000c01e80070022007c0538041005e120c6c380ed00b234cc07a8034809b00440e8802f016900f600380030022007c2ed85a5007a003401c933f07ee00c43f4827f1b0e42a402682df059a1d1c7e08f851ef5013602682d327dd013601c801123d23ea201cc01f00720b7c09b4031802241d403d801f0bb6097c2d28031267e1fa43f887eb0f521efc3d6833d009a0b4c1668fdb132611dc903404d8062007c2ed825f267e1fa43d487f10f7e16943f587ad067a1fbc40f804d027a004483a807b00ba0b7c373816d0bd63f047dc932f0cbe04046f182f5066101760088fab1f5211dc25192071f5900f600f85db04be16940038011007a003405380ed04fe361c0138d0f18da4c543f487f12152210402c8d331c5e28d402e805f910e04da02ecf83260a3fca02cc0c7225a4cb2026c011003e0f8c03b810a8083004400f8067287e038201ec01f0bb6097c2d280070006004401e8041262a1fc4420803b01da0fdc0bc81331416281c44383191f5100ee0208011003e04dc1728dfa800f000c008812f000e00ec024c43905be0b4c7d840438022321469b4007803e04bc12f8003002210fc01d807b20ea547c08c933f0fd242a405380ed04fe361c00382d3059a11047f28e81260a3e02003c003002201ec83a85bd009604bc0038019225a02441c18fa6800f004421f86b31a661c747d980071ef100ee00f812f002200ec02580a701b6361c013813501e6255201fd33f0fd61eb43f887bf0fd21ea401885a50022321419e803f01923fe2020c2cd05b214f201fc3f900ed00ee008800303a2007c097825f014e03e46c3803f0d1e1a441e9932c802300ec34a8011007f475c00091fc8077000c008812d021100de01593ae8053058402180a68047011c1464011804600bc008803e804700a414d8011003e097c1258003004643943fd86f5006e128c69984bb200500a60148011003e029c62c8d6d042a353c3b18023036e120c9a687fb25b20c1c9208800805300a4008803b0ff6010401fc259007d010e046866c808300ec00f825f1bc600a43fd8011014e1fdc37a871b081619b493c403f800600dc01f800d02fa007c11d87f100820b7c176939d1ddd01063df803909760fcc7ba92b71fcd00ee014801f0102029a01bc9b52a2e406a014c0110047000c051853d05d606c47ec401da9924eba009c00f1419004600e801f004600a412c828d0022004c0208037053600ec0429231052a02ec03a81388077007400f937f21d646146ac8a66806f00741468013008200a412c80dd005e008c01b803b0005010619f951d04f500de01480370bf617cc12c937f003a00bc00f80a700820aec073865110fe46142034041803e0ddc0778374806f00a412c937f0046007400f80d11b2e0cfc2da8a5f10fe02f43ba924e8053008c238801d003e097c014917f08160efc1468037073e0a6c39190eb096a0c1c2078138806f008c001803721ca00ee9b188fe8053008c238801d003e097c1df8023051a0044014872321d64f22014c029004600dc8728b9d11fd00de00f80ed04bd00a6001801f19aa0b9c7174023803a044c011802f233a00a48728cd1073e1e541bf81c70b4500a6300825926fe0a848d092168047007400f825f0dea1feca6480ec803b00a400f802f003a097c01d829b00de5324238401d80460e7c1ce801f009a00a401781790d2a40f4241829b188e53241838309248607e400e811f0b6e2adc01b401d803a036405440378622297a011c02900461acc014801f090600bc01b8695081617648bf912f01da2ec201bc02901fe1a5481e80230d66007c241804d005e05e434a8041141a007ca1f803680831c6c8d69301274a2ec4057806a8077007c241802306fe036c0768060806f443c09b81691c0100a600f8003043207bc29e91e905e100963af8001135d007e00f806d00c6000c01280a305be01641f18189287e)) (q (ReplayFast.packedGroup 5 0xbc00080431645001600387a10239000e00380050006004a002c007000600140ee4003800e001409487a1001229346b68205155e1c74001809900a2063440780cb29920104006825e8013001c0028129155e1e840834005800e002400280138e3a0264028801182c24eba004d255000b1c74004800502c202cc0034005800e0024300839f149a1c7406594c9000a001c1ce809900a2003412f8059007d0036001811506362bd42778af28013001c1cf80cb000a00240a0839d024a050c34381610186026402a800b005e120c021806d163a247c491820d0136014c29380c10409002e003839f019600140a0839d024a1bd4379825d0bf21b2443f80a48013001c1cf8107000e00bc30080f0800f000c0038009073600ac58a837f001600bc00f400b8006001c004839b00562c541bf800d002205e4005804700290046001800700120e6c0158b1506fe10e40478031002e006c1f892c080130034001800702c204c4008812f005e097412c817d02f221fc00485fb0c0200a49b1815121060c5401d80d480134954003801104ba21fc0c38259005e04c42fc919d007a002400c879500ba0dd2004c007002209740c38205005e000c0978773004a0022008c00d0046001c0bd8557003a023c098800304be0044076801326c600c458a913d0115004e003808f0262004419b817b003a0f8c063804f00ae002c00b84330025008e011800724aa061c1028179018e02fc02480088047495400dc0070dea031c34387730222019403d82d7009e084499b4009960e2c748e48b22800f001c0198601005e04bc9438026800f0024001800d279200740989287022a00c412f801101da001c00d93ae800f0034177800701a6515c04e40098006003409886f5018e513c0658009003a008c01b8115006200441b08b14804704c407695070b32120c34a804d01120562004c00d004600d4016859f24ce4e9400483f109d1008ea2786f50262000c15a803701da541c2cc8061090603fc02d815526a2008a01bc1052702146a013c0370976009a019d3c924ce0d5417b4025824e00ca00ac87f043a225a004c79f02461b7401b8009025e01b437a85bb004a0052011c06d00c61bd403d806528260b840dc8023008a0fc401c4063806a0fc40044033826e0fcc01b402987c6018c01b8bd50051007e00f84bb002d004e019801280cb0c8c25e801680c323bc09e400f84fe003a028c27f00a1017e13f808c80bb03ac09e405984fe01f202ac27f0641013631a813c800f001c53d404b84fe14ba024c007099d010e0038bc8808309fc7f0403f800e268201ec299027900ee137813c8073001c7584037800e) (q (ReplayFast.packedGroup 2 0x26400084930006001c00783cf09de0fba001c0070f42048c000849308221414248821b0282050c55782dd008600bc0054001800e000c00080990022003a001c0070002026400780030c020f3c0638b4509de2cda000d255000e000c0008019155e29a2000c0070f42000c1ce80050d9a34c409281430016) (ReplayFast.packedGroup 1 0x308f20002001c0070002088c010809900660e6c9e590ff189e021c235804a8003001c00084930132000c232850700be140c2084003800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31004 : (runProg 6 (evenMask 217) (s31004,get4 s31004 0) p31004).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h42 h44 h82 h84 h86 h88 h90 h92 h102 h104 h106
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31004 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3521,(R Z7674 u92 92),(R u1 Z3 1)⟩,⟨(R u15 Z761 15),Z4920,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1854,Z5864,Z1854,Z1854⟩,⟨(R u84 Z2693 84),Z6738,(R u84 Z2693 84),(R u84 Z2693 84)⟩⟩,⟨⟨Z176,Z3760,Z176,Z176⟩,⟨Z1141,(R (R Z5084 u22 22) u86 86),Z1141,Z1141⟩,⟨(R u104 (R u102 Z2071 102) 104),Z6099,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨Z2912,(R Z6971 u92 92),Z2912,Z2912⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4116,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1361,(R (R Z5360 u22 22) u86 86),Z1361,Z1361⟩,⟨(R u44 (R u42 Z2258 42) 44),(R Z6246 u92 92),(R u44 (R u42 Z2258 42) 44),(R u44 (R u42 Z2258 42) 44)⟩,⟨(R u63 Z3127 63),Z7151,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4678,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5560 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2525 113),Z6538,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3264,(R Z7423 u92 92),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3589,Z7709,(R u65 Z28 65)⟩,⟨(R u79 Z793 79),(R Z4971 u90 90),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u102 Z1901 102),Z5986,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2750,Z6815,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z225 65),Z3813,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z5128,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u44 (R u42 Z2137 42) 44),Z6131,(R u44 (R u42 Z2137 42) 44),(R u44 (R u42 Z2137 42) 44)⟩,⟨Z2965,Z7013,Z2965,Z2965⟩⟩,⟨⟨Z459,(R (R Z4274 u22 22) u86 86),Z459,Z459⟩,⟨Z1401,(R (R Z5380 u22 22) u86 86),Z1401,Z1401⟩,⟨Z2344,(R Z6302 u92 92),Z2344,Z2344⟩,⟨Z3185,(R Z7223 u82 82),Z3185,Z3185⟩⟩,⟨⟨Z682,Z4738,Z682,Z682⟩,⟨(R u88 Z1652 88),Z5630,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u49 Z2543 49),Z6568,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3297 127),Z7483,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3639,Z7755,(R u65 Z62 65)⟩,⟨Z917,Z5006,Z917,Z917⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6024,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u63 Z2815 63),Z6838,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u102 Z282 102),Z3868,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1282 u90 90),Z5189,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u42 Z2153 42),Z6163,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u63 Z3025 63),Z7074,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z512,(R Z4383 u90 90),Z512,Z512⟩,⟨Z1479,(R (R Z5412 u22 22) u86 86),Z1479,Z1479⟩,⟨Z2377,Z6438,Z2377,Z2377⟩,⟨Z3220,(R Z7246 u82 82),Z3220,Z3220⟩⟩,⟨⟨Z713,(R (R Z4793 u22 22) u86 86),Z713,Z713⟩,⟨Z1771,Z5715,Z1771,Z1771⟩,⟨(R u49 Z2597 49),Z6619,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3359,Z7586,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3688,Z7839,(R u65 Z126 65)⟩,⟨Z1023,Z5047,Z1023,Z1023⟩,⟨(R u104 Z2010 104),Z6064,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6884 u82 82),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z349,Z4052,Z349,Z349⟩,⟨Z1300,(R (R (R Z5334 u22 22) u86 86) u90 90),Z1300,Z1300⟩,⟨Z2241,(R Z6198 u82 82),Z2241,Z2241⟩,⟨(R u44 Z3085 44),(R Z7117 u92 92),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z565,Z4540,Z565,Z565⟩,⟨Z1512,(R Z5518 u90 90),Z1512,Z1512⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6482 u92 92),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3247 63),Z7321,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4864,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1817,Z5775,Z1817,Z1817⟩,⟨Z2658,Z6702,Z2658,Z2658⟩,⟨Z3462,(R Z7639 u92 92),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3539,(R Z7684 u92 92),(R u1 Z8 1)⟩,⟨(R u15 Z765 15),(R (R Z4940 u22 22) u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 Z1863 104),Z5954,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u49 Z2707 49),(R Z6753 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3764,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u88 Z1156 88),(R Z5102 u90 90),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u42 Z2084 42),(R Z6104 u82 82),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u49 Z2927 49),(R Z6979 u92 92),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4152,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1382,(R (R Z5365 u22 22) u86 86),Z1382,Z1382⟩,⟨(R u44 Z2262 44),Z6258,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨(R u63 Z3140 63),Z7169,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4692,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5573 u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2529 113),Z6547,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3269 63),(R Z7431 u92 92),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3602,Z7721,(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4977 u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1911,Z5994,Z1911,Z1911⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6820 u92 92),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z233 65),Z3826,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5138,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u42 Z2141 42),Z6139,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u42 Z2984 42),Z7036,(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨(R u42 Z475 42),(R (R Z4290 u22 22) u86 86),(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1410,(R (R Z5394 u22 22) u86 86),Z1410,Z1410⟩,⟨(R u42 Z2349 42),Z6318,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3200,(R (R Z7229 u82 82) u92 92),Z3200,Z3200⟩⟩,⟨⟨Z691,Z4747,Z691,Z691⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5650,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2547 49),Z6587,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3318,(R Z7568 u92 92),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3645,Z7765,(R u65 Z68 65)⟩,⟨(R Z941 u20 20),Z5010,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u102 Z1967 102),Z6031,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u127 Z2834 127),Z6845,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z294 u86 86),Z3879,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1287,(R (R Z5316 u22 22) u86 86),Z1287,Z1287⟩,⟨(R u42 Z2161 42),(R Z6170 u82 82),(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨(R u127 Z3045 127),Z7097,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4420 u90 90),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1494,(R (R Z5416 u22 22) u86 86),Z1494,Z1494⟩,⟨Z2384,(R Z6450 u92 92),Z2384,Z2384⟩,⟨Z3224,(R Z7254 u82 82),Z3224,Z3224⟩⟩,⟨⟨Z717,(R (R Z4797 u22 22) u86 86),Z717,Z717⟩,⟨Z1789,Z5739,Z1789,Z1789⟩,⟨(R u113 Z2621 113),Z6658,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3378,Z7596,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3725,Z7851,(R u65 Z130 65)⟩,⟨(R Z1046 u22 22),Z5053,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u104 (R u102 Z2057 102) 104),Z6070,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨Z2886,Z6898,Z2886,Z2886⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4060 u22 22) u86 86),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1304,(R (R (R Z5338 u22 22) u86 86) u90 90),Z1304,Z1304⟩,⟨(R u44 (R u42 Z2246 42) 44),(R Z6212 u82 82),(R u44 (R u42 Z2246 42) 44),(R u44 (R u42 Z2246 42) 44)⟩,⟨Z3093,Z7124,Z3093,Z3093⟩⟩,⟨⟨(R u44 Z581 44),Z4568,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R Z1524 u22 22),(R Z5531 u90 90),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u44 Z2466 44),(R Z6490 u92 92),(R u44 Z2466 44),(R u44 Z2466 44)⟩,⟨(R u127 Z3251 127),(R Z7333 u92 92),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4896,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1822,Z5784,Z1822,Z1822⟩,⟨(R Z2671 u20 20),Z6711,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3488,(R Z7643 u92 92),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3553,Z7688,(R u65 Z19 65)⟩,⟨(R u79 Z785 79),(R (R Z4947 u22 22) u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1886,Z5960,Z1886,Z1886⟩,⟨(R u113 Z2731 113),(R Z6763 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z189,Z3773,Z189,Z189⟩,⟨(R u88 Z1162 88),(R Z5107 u90 90),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2109,Z6112,Z2109,Z2109⟩,⟨(R u113 Z2943 113),Z6988,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4254 u22 22) u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1389 u92 92),(R (R Z5370 u22 22) u86 86),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2303,Z6278,Z2303,Z2303⟩,⟨(R u127 Z3154 127),(R (R Z7176 u82 82) u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4712,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1606,Z5600,Z1606,Z1606⟩,⟨(R u113 Z2533 113),Z6556,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3273 63),Z7445,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3616,Z7729,(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4983,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z6006,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z2781,(R Z6827 u92 92),Z2781,Z2781⟩⟩,⟨⟨Z247,Z3830,Z247,Z247⟩,⟨Z1247,Z5149,Z1247,Z1247⟩,⟨(R u42 Z2145 42),Z6148,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R Z3013 u90 90),(R Z7043 u82 82),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z486,(R (R Z4300 u22 22) u86 86),Z486,Z486⟩,⟨(R Z1419 u20 20),(R (R Z5404 u22 22) u86 86),(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨(R u42 Z2355 42),(R Z6402 u92 92),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3210,(R (R Z7236 u82 82) u92 92),Z3210,Z3210⟩⟩,⟨⟨Z702,Z4757,Z702,Z702⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5661,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2551 49),Z6596,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3324,(R Z7575 u92 92),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3663,Z7791,(R u1 Z90 1)⟩,⟨(R u84 Z952 84),Z5016,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u102 Z1975 102),Z6040,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u127 Z2847 127),Z6853,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3885,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1292,(R (R Z5323 u22 22) u86 86),Z1292,Z1292⟩,⟨(R u44 Z2198 44),(R Z6184 u82 82),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u127 Z3056 127),Z7106,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4464,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1499,Z5469,Z1499,Z1499⟩,⟨(R u102 Z2394 102),(R Z6455 u92 92),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3228,(R Z7264 u82 82),Z3228,Z3228⟩⟩,⟨⟨Z721,(R Z4816 u90 90),Z721,Z721⟩,⟨Z1799,Z5749,Z1799,Z1799⟩,⟨(R u113 Z2632 113),Z6668,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3397,Z7611,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3739,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1065,(R (R (R Z5074 u22 22) u86 86) u90 90),Z1065,Z1065⟩,⟨(R u104 Z2061 104),Z6080,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u104 Z2897 104),(R Z6907 u82 82),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u88 Z382 88),Z4084,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1308,(R (R Z5342 u22 22) u86 86),Z1308,Z1308⟩,⟨(R u44 Z2250 44),(R Z6222 u82 82),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R Z3119 u92 92),Z7128,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z602,Z4578,Z602,Z602⟩,⟨Z1536,(R Z5539 u90 90),Z1536,Z1536⟩,⟨(R Z2503 u108 108),Z6503,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3255 127),Z7349,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4905 u22 22) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u44 Z1832 44),Z5824,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u84 Z2682 84),(R Z6719 u92 92),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3495,(R Z7649 u92 92),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3578,Z7695,(R u65 Z23 65)⟩,⟨(R u79 Z789 79),(R (R Z4951 u22 22) u86 86),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z1896 u38 38),Z5970,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2739 113),(R Z6806 u92 92),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3795,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1181,(R Z5114 u90 90),Z1181,Z1181⟩,⟨(R Z2131 u106 106),Z6126,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2953 113),Z6998,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4266 u22 22) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1395,(R (R Z5376 u22 22) u86 86),Z1395,Z1395⟩,⟨Z2327,Z6288,Z2327,Z2327⟩,⟨(R u127 Z3165 127),(R Z7194 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4732,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1630 u24 24),Z5606,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2537 113),Z6563,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3293 127),Z7464,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3620,Z7737,(R u1 Z42 1)⟩,⟨(R (R Z886 u20 20) u22 22),Z4989,(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨(R u102 Z1958 102),Z6016,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u102 Z2796 102),Z6831,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3860,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1273,Z5166,Z1273,Z1273⟩,⟨(R u44 (R u42 Z2149 42) 44),Z6158,(R u44 (R u42 Z2149 42) 44),(R u44 (R u42 Z2149 42) 44)⟩,⟨(R (R Z3017 u90 90) u106 106),Z7055,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z4356,(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1465,(R (R Z5408 u22 22) u86 86),Z1465,Z1465⟩,⟨Z2364,Z6410,Z2364,Z2364⟩,⟨Z3215,(R Z7240 u82 82),Z3215,Z3215⟩⟩,⟨⟨Z708,(R (R (R Z4785 u22 22) u86 86) u90 90),Z708,Z708⟩,⟨(R u102 Z1751 102),Z5694,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2572 113),Z6608,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3351,Z7579,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3670,Z7812,(R u65 Z115 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z5031,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u104 Z2004 104),(R Z6056 u92 92),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2855,Z6878,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z341 79),(R Z3994 u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1296,(R (R (R Z5328 u22 22) u86 86) u90 90),Z1296,Z1296⟩,⟨(R Z2236 u108 108),(R Z6192 u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3063 127),(R Z7112 u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4522,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1504,(R Z5511 u90 90),Z1504,Z1504⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6464 u92 92),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3238 63),(R Z7290 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4855,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1812,Z5763,Z1812,Z1812⟩,⟨(R u113 Z2636 113),Z6695,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3455,(R Z7633 u92 92),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3749,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R Z1072 u86 86),(R (R Z5078 u22 22) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u104 (R u102 Z2067 102) 104),Z6090,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6960,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u88 Z391 88),Z4104,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1349,(R (R Z5350 u22 22) u86 86),Z1349,Z1349⟩,⟨(R u44 (R u42 Z2254 42) 44),(R Z6230 u82 82),(R u44 (R u42 Z2254 42) 44),(R u44 (R u42 Z2254 42) 44)⟩,⟨(R (R Z3123 u92 92) u108 108),Z7135,(R (R Z3123 u92 92) u108 108),(R (R Z3123 u92 92) u108 108)⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4628,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R Z1549 u90 90),(R Z5545 u90 90),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2515 49),Z6532,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3259 127),(R Z7411 u92 92),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4911,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 Z1845 104),Z5834,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u84 Z2688 84),(R Z6731 u82 82),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3505,(R Z7659 u92 92),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3524,(R Z7677 u92 92),(R u1 Z4 1)⟩,⟨(R u15 Z762 15),(R (R Z4937 u22 22) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 Z1856 104),Z5869,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2694,Z6747,Z2694,Z2694⟩⟩,⟨⟨(R u84 Z177 84),Z3761,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1142,(R (R Z5085 u22 22) u86 86),Z1142,Z1142⟩,⟨(R u104 Z2073 104),Z6100,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u49 Z2914 49),(R Z6972 u92 92),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4120,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1364,(R (R Z5361 u22 22) u86 86),Z1364,Z1364⟩,⟨(R u44 Z2259 44),Z6254,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R u63 Z3128 63),Z7159,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4680,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5561 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2526 113),Z6539,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3266 63),(R Z7424 u92 92),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3591,Z7711,(R u65 Z29 65)⟩,⟨(R u79 Z794 79),(R Z4973 u90 90),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u102 Z1905 102),Z5990,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2753,Z6817,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z226 65),Z3816,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z5134,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R u44 (R u42 Z2138 42) 44),Z6132,(R u44 (R u42 Z2138 42) 44),(R u44 (R u42 Z2138 42) 44)⟩,⟨(R u42 Z2977 42),Z7033,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R u42 Z466 42),(R (R Z4275 u22 22) u86 86),(R u42 Z466 42),(R u42 Z466 42)⟩,⟨Z1404,(R (R Z5381 u22 22) u86 86),Z1404,Z1404⟩,⟨Z2345,Z6310,Z2345,Z2345⟩,⟨Z3194,(R Z7226 u82 82),Z3194,Z3194⟩⟩,⟨⟨Z688,Z4740,Z688,Z688⟩,⟨(R Z1655 u92 92),Z5641,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u49 Z2544 49),Z6570,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3300 127),Z7486,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3641,Z7757,(R u65 Z63 65)⟩,⟨Z934,Z5007,Z934,Z934⟩,⟨(R u104 (R u102 Z1964 102) 104),Z6026,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u63 Z2821 63),Z6839,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z284,Z3874,Z284,Z284⟩,⟨(R Z1283 u90 90),Z5192,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u42 Z2154 42),Z6164,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u63 Z3030 63),Z7079,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4400 u90 90),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1480,(R (R Z5413 u22 22) u86 86),Z1480,Z1480⟩,⟨Z2378,Z6444,Z2378,Z2378⟩,⟨Z3221,(R Z7247 u82 82),Z3221,Z3221⟩⟩,⟨⟨Z714,(R (R Z4794 u22 22) u86 86),Z714,Z714⟩,⟨Z1772,Z5716,Z1772,Z1772⟩,⟨(R u49 Z2598 49),Z6623,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3372,Z7587,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3701,Z7842,(R u65 Z127 65)⟩,⟨Z1038,Z5048,Z1038,Z1038⟩,⟨(R u104 Z2013 104),Z6066,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6889 u92 92),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z353,(R (R Z4057 u22 22) u86 86),Z353,Z353⟩,⟨Z1301,(R (R (R Z5335 u22 22) u86 86) u90 90),Z1301,Z1301⟩,⟨(R u44 (R u42 Z2243 42) 44),(R Z6200 u82 82),(R u44 (R u42 Z2243 42) 44),(R u44 (R u42 Z2243 42) 44)⟩,⟨Z3086,Z7118,Z3086,Z3086⟩⟩,⟨⟨Z567,Z4546,Z567,Z567⟩,⟨Z1513,(R Z5519 u90 90),Z1513,Z1513⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6484 u92 92),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3248 127),Z7322,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4866,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1818,Z5777,Z1818,Z1818⟩,⟨Z2664,Z6706,Z2664,Z2664⟩,⟨Z3464,(R Z7640 u92 92),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3540,(R Z7685 u92 92),(R u1 Z9 1)⟩,⟨(R u15 Z766 15),(R (R Z4941 u22 22) u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1868 u108 108),Z5955,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2717 49),(R Z6754 u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u84 Z184 84),Z3765,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u88 Z1158 88),(R Z5103 u90 90),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u42 Z2089 42),Z6106,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u49 Z2930 49),(R Z6981 u92 92),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z415 1),Z4168,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1383,(R (R Z5367 u22 22) u86 86),Z1383,Z1383⟩,⟨(R u44 Z2267 44),Z6263,(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨(R u127 Z3151 127),Z7170,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4696,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5576 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2530 113),Z6548,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3270 63),Z7436,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3613,Z7722,(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4978 u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1923,Z5996,Z1923,Z1923⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6821 u92 92),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z237 65),Z3827,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1235,Z5144,Z1235,Z1235⟩,⟨(R u42 Z2142 42),Z6140,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨Z2992,(R Z7040 u82 82),Z2992,Z2992⟩⟩,⟨⟨(R u42 Z477 42),(R (R Z4292 u22 22) u86 86),(R u42 Z477 42),(R u42 Z477 42)⟩,⟨Z1413,(R (R Z5395 u22 22) u86 86),Z1413,Z1413⟩,⟨Z2351,Z6328,Z2351,Z2351⟩,⟨Z3201,(R (R Z7232 u82 82) u92 92),Z3201,Z3201⟩⟩,⟨⟨Z694,Z4749,Z694,Z694⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5652,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2548 49),Z6588,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3319,(R Z7569 u92 92),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3649,Z7766,(R u65 Z70 65)⟩,⟨(R u84 Z948 84),Z5011,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u102 Z1968 102),Z6032,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u127 Z2837 127),Z6846,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z300,Z3880,Z300,Z300⟩,⟨Z1289,(R (R Z5317 u22 22) u86 86),Z1289,Z1289⟩,⟨Z2189,(R Z6172 u82 82),Z2189,Z2189⟩,⟨(R u127 Z3049 127),Z7098,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4428,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1495,(R (R Z5417 u22 22) u86 86),Z1495,Z1495⟩,⟨(R u102 Z2388 102),(R Z6452 u92 92),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3225,(R Z7255 u82 82),Z3225,Z3225⟩⟩,⟨⟨Z718,(R (R Z4798 u22 22) u86 86),Z718,Z718⟩,⟨Z1791,Z5741,Z1791,Z1791⟩,⟨(R u113 Z2622 113),Z6659,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3380,Z7602,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z139,Z3730,Z7852,Z139⟩,⟨(R Z1048 u22 22),Z5054,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z6071,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u88 Z2889 88),Z6900,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4072,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1305,(R (R (R Z5339 u22 22) u86 86) u90 90),Z1305,Z1305⟩,⟨(R u44 Z2247 44),(R Z6218 u82 82),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3099,Z7125,Z3099,Z3099⟩⟩,⟨⟨Z582,Z4572,Z582,Z582⟩,⟨(R Z1526 u22 22),(R Z5532 u90 90),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R Z2478 u40 40),(R Z6492 u92 92),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3252 127),(R Z7339 u92 92),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4899,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u44 Z1826 44),Z5785,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R Z2673 u20 20),Z6712,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3489,(R Z7644 u92 92),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3566,Z7691,(R u65 Z20 65)⟩,⟨(R u79 Z786 79),(R (R Z4948 u22 22) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1892 u38 38),(R Z5962 u82 82),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2732 113),(R Z6781 u92 92),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z194,Z3774,Z194,Z194⟩,⟨(R u88 Z1165 88),(R Z5109 u90 90),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2121,Z6118,Z2121,Z2121⟩,⟨(R u113 Z2946 113),Z6989,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4258 u22 22) u86 86) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1390 u92 92),(R (R Z5371 u22 22) u86 86),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2304,Z6280,Z2304,Z2304⟩,⟨(R u127 Z3162 127),(R Z7177 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4716,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1627 u24 24),Z5603,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2534 113),Z6558,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3274 63),Z7450,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3617,Z7730,(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4985,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6008,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u102 Z2787 102),(R Z6828 u92 92),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨Z249,Z3831,Z249,Z249⟩,⟨Z1254,Z5152,Z1254,Z1254⟩,⟨(R u42 Z2146 42),Z6154,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z7047 u82 82),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨Z496,(R (R Z4302 u22 22) u86 86),Z496,Z496⟩,⟨(R Z1420 u20 20),(R (R Z5405 u22 22) u86 86),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨Z2358,(R Z6404 u92 92),Z2358,Z2358⟩,⟨Z3211,(R (R Z7237 u82 82) u92 92),Z3211,Z3211⟩⟩,⟨⟨Z703,Z4764,Z703,Z703⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5671,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2568 113),Z6599,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3325,(R Z7576 u92 92),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3665,Z7793,(R u1 Z91 1)⟩,⟨(R u84 Z953 84),Z5017,(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z1977,Z6042,Z1977,Z1977⟩,⟨(R u127 Z2849 127),Z6854,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3886,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1293,(R (R Z5324 u22 22) u86 86),Z1293,Z1293⟩,⟨Z2229,(R (R Z6186 u82 82) u92 92),Z2229,Z2229⟩,⟨(R u127 Z3057 127),(R Z7107 u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4492,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1500,Z5471,Z1500,Z1500⟩,⟨(R Z2397 u106 106),(R Z6456 u92 92),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3229,(R Z7282 u82 82),Z3229,Z3229⟩⟩,⟨⟨Z722,(R Z4825 u90 90),Z722,Z722⟩,⟨Z1800,Z5750,Z1800,Z1800⟩,⟨(R u113 Z2633 113),Z6672,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3399,Z7629,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3741,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1069,(R (R Z5075 u22 22) u86 86),Z1069,Z1069⟩,⟨(R u104 Z2062 104),Z6086,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u88 Z2898 88),(R Z6914 u82 82),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u104 Z386 104),Z4092,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1311,(R (R Z5346 u22 22) u86 86),Z1311,Z1311⟩,⟨(R u44 Z2251 44),(R Z6224 u82 82),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R (R Z3120 u92 92) u108 108),Z7131,(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨(R Z612 u92 92),Z4580,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1542,(R Z5540 u90 90),Z1542,Z1542⟩,⟨(R u49 Z2509 49),Z6518,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3256 127),Z7351,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4907 u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u44 Z1833 44),Z5827,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u84 Z2683 84),Z6720,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3496,(R Z7650 u92 92),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3579,Z7696,(R u65 Z24 65)⟩,⟨(R u79 Z790 79),(R Z4966 u90 90),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1897,Z5978,Z1897,Z1897⟩,⟨(R u113 Z2743 113),Z6807,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3799,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z5116,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R Z2133 u106 106),Z6127,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2955 113),Z7000,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4270 u22 22) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1397,(R (R Z5377 u22 22) u86 86),Z1397,Z1397⟩,⟨Z2328,Z6290,Z2328,Z2328⟩,⟨(R u127 Z3166 127),(R (R Z7215 u82 82) u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4733,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1631 u24 24),Z5607,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2538 113),Z6564,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3294 127),Z7465,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3632,Z7738,(R u1 Z43 1)⟩,⟨(R (R Z887 u20 20) u22 22),Z4990,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u102 Z1959 102),Z6018,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z2801 u86 86),Z6835,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3861,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1274,Z5168,Z1274,Z1274⟩,⟨(R u44 (R u42 Z2150 42) 44),Z6159,(R u44 (R u42 Z2150 42) 44),(R u44 (R u42 Z2150 42) 44)⟩,⟨Z3018,Z7057,Z3018,Z3018⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4364,(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1470,(R (R Z5409 u22 22) u86 86),Z1470,Z1470⟩,⟨(R u42 Z2367 42),Z6411,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3216,(R Z7242 u82 82),Z3216,Z3216⟩⟩,⟨⟨Z709,(R (R Z4788 u22 22) u86 86),Z709,Z709⟩,⟨(R Z1762 u106 106),Z5704,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2573 113),Z6615,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3352,Z7582,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3680,Z7815,(R u65 Z116 65)⟩,⟨(R u84 Z1006 84),Z5034,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u104 Z2006 104),Z6058,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2859,Z6881,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z343 79),(R Z3996 u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1297,(R (R (R Z5329 u22 22) u86 86) u90 90),Z1297,Z1297⟩,⟨(R Z2237 u108 108),(R Z6194 u82 82),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3068,(R Z7114 u92 92),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z556 79),Z4524,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1506,(R Z5513 u90 90),Z1506,Z1506⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6472 u92 92),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3239 63),(R Z7291 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4857,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1813,Z5764,Z1813,Z1813⟩,⟨Z2647,Z6696,Z2647,Z2647⟩,⟨Z3456,(R Z7634 u92 92),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z172,Z3756,Z172,Z172⟩,⟨(R Z1074 u86 86),(R (R Z5080 u22 22) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u104 (R u102 Z2068 102) 104),Z6091,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u88 Z2903 88),Z6961,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u104 Z392 104),Z4108,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1355,(R (R Z5352 u22 22) u86 86),Z1355,Z1355⟩,⟨(R u44 (R u42 Z2255 42) 44),(R Z6231 u82 82),(R u44 (R u42 Z2255 42) 44),(R u44 (R u42 Z2255 42) 44)⟩,⟨Z3124,Z7136,Z3124,Z3124⟩⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z4636,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨(R Z1550 u86 86),(R Z5547 u90 90),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2518 49),Z6534,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3260 127),Z7412,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z758,Z4917,Z758,Z758⟩,⟨Z1848,Z5853,Z1848,Z1848⟩,⟨(R u84 Z2689 84),Z6735,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3506,(R Z7663 u92 92),Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3536,(R Z7682 u92 92),(R u1 Z5 1)⟩,⟨(R u15 Z763 15),(R (R (R Z4938 u22 22) u86 86) u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 Z1857 104),Z5871,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2700,(R Z6751 u82 82),Z2700,Z2700⟩⟩,⟨⟨(R u84 Z179 84),Z3762,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1153 u24 24),(R (R Z5086 u22 22) u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u104 Z2074 104),(R Z6102 u82 82),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u49 Z2920 49),(R Z6973 u92 92),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z406,(R (R Z4126 u22 22) u86 86),Z406,Z406⟩,⟨Z1366,(R (R Z5362 u22 22) u86 86),Z1366,Z1366⟩,⟨(R u44 Z2260 44),Z6255,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R u63 Z3136 63),Z7161,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4682,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5562 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2527 113),Z6540,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3267 63),(R Z7425 u92 92),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3594,Z7719,(R u65 Z30 65)⟩,⟨Z810,(R Z4975 u90 90),Z810,Z810⟩,⟨(R u102 Z1906 102),Z5991,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2755,(R Z6818 u92 92),Z2755,Z2755⟩⟩,⟨⟨(R u65 Z227 65),Z3817,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z5136,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u44 (R u42 Z2139 42) 44),Z6135,(R u44 (R u42 Z2139 42) 44),(R u44 (R u42 Z2139 42) 44)⟩,⟨Z2978,Z7034,Z2978,Z2978⟩⟩,⟨⟨Z471,(R (R Z4276 u22 22) u86 86),Z471,Z471⟩,⟨Z1406,(R (R Z5391 u22 22) u86 86),Z1406,Z1406⟩,⟨Z2347,Z6311,Z2347,Z2347⟩,⟨Z3195,(R (R Z7227 u82 82) u92 92),Z3195,Z3195⟩⟩,⟨⟨Z689,Z4741,Z689,Z689⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5647,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2545 49),Z6580,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3316,Z7488,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3642,Z7758,(R u65 Z65 65)⟩,⟨(R Z938 u20 20),Z5008,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6027,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u63 Z2824 63),Z6842,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u102 Z288 102),Z3875,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1285 u90 90),(R (R (R Z5313 u22 22) u86 86) u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u42 Z2155 42),Z6166,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u63 Z3031 63),(R Z7095 u92 92),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4417 u90 90),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1481,(R (R Z5414 u22 22) u86 86),Z1481,Z1481⟩,⟨(R u102 Z2382 102),Z6446,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3222,(R Z7248 u82 82),Z3222,Z3222⟩⟩,⟨⟨Z715,(R (R Z4795 u22 22) u86 86),Z715,Z715⟩,⟨Z1786,Z5728,Z1786,Z1786⟩,⟨(R u49 Z2609 49),Z6624,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3373,Z7588,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3703,Z7849,(R u65 Z128 65)⟩,⟨(R Z1044 u22 22),Z5051,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2015,Z6067,Z2015,Z2015⟩,⟨(R (R Z2884 u24 24) u40 40),Z6890,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z354,(R (R Z4058 u22 22) u86 86),Z354,Z354⟩,⟨Z1302,(R (R (R Z5336 u22 22) u86 86) u90 90),Z1302,Z1302⟩,⟨(R u44 (R u42 Z2244 42) 44),(R Z6202 u82 82),(R u44 (R u42 Z2244 42) 44),(R u44 (R u42 Z2244 42) 44)⟩,⟨(R u44 Z3087 44),Z7120,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z579,Z4548,Z579,Z579⟩,⟨Z1516,(R Z5520 u90 90),Z1516,Z1516⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6486 u92 92),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3249 127),Z7331,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4879,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u44 Z1820 44),Z5779,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R Z2669 u20 20),Z6707,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3465,(R Z7641 u92 92),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3542,(R Z7686 u92 92),(R u1 Z12 1)⟩,⟨(R u15 Z767 15),(R (R Z4942 u22 22) u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1871,Z5958,Z1871,Z1871⟩,⟨(R u49 Z2719 49),(R Z6755 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u84 Z186 84),Z3767,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u88 Z1159 88),(R Z5104 u90 90),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2099,Z6108,Z2099,Z2099⟩,⟨(R u49 Z2932 49),Z6982,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z426 1),Z4178,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1387,(R (R Z5368 u22 22) u86 86),Z1387,Z1387⟩,⟨Z2295,Z6270,Z2295,Z2295⟩,⟨(R u127 Z3152 127),Z7171,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4698,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5581 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2531 113),Z6554,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3271 63),Z7440,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3614,Z7727,(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4980,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5998,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6825 u92 92),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z239 65),Z3828,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1236,Z5146,Z1236,Z1236⟩,⟨(R u42 Z2143 42),Z6146,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨Z3002,(R (R Z7041 u82 82) u92 92),Z3002,Z3002⟩⟩,⟨⟨(R u42 Z478 42),(R (R Z4294 u22 22) u86 86),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨(R Z1416 u20 20),(R (R Z5396 u22 22) u86 86),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨Z2352,Z6336,Z2352,Z2352⟩,⟨Z3208,(R (R Z7234 u82 82) u92 92),Z3208,Z3208⟩⟩,⟨⟨Z696,(R (R Z4752 u22 22) u86 86),Z696,Z696⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5653,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2549 49),Z6590,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3320,(R Z7572 u92 92),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3651,Z7767,(R Z87 u82 82)⟩,⟨(R u84 Z949 84),Z5013,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u102 Z1969 102),(R Z6034 u82 82),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u127 Z2840 127),Z6847,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3881,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1290,(R (R Z5319 u22 22) u86 86),Z1290,Z1290⟩,⟨(R u44 Z2191 44),(R Z6174 u82 82),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3050 127),Z7101,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4432,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1496,(R Z5418 u90 90),Z1496,Z1496⟩,⟨(R u102 Z2389 102),(R Z6453 u92 92),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3226,(R Z7256 u82 82),Z3226,Z3226⟩⟩,⟨⟨Z719,(R Z4813 u90 90),Z719,Z719⟩,⟨Z1796,Z5747,Z1796,Z1796⟩,⟨(R u113 Z2623 113),Z6660,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3392,Z7604,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z141,Z3733,Z141,Z141⟩,⟨Z1063,Z5055,Z1063,Z1063⟩,⟨(R u104 (R u102 Z2059 102) 104),Z6078,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u88 Z2892 88),(R (R Z6905 u82 82) u92 92),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4078,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1306,(R (R Z5340 u22 22) u86 86),Z1306,Z1306⟩,⟨(R u44 Z2248 44),(R Z6219 u82 82),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3108,Z7126,Z3108,Z3108⟩⟩,⟨⟨(R u44 Z585 44),Z4574,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1529,(R Z5536 u90 90),Z1529,Z1529⟩,⟨(R u104 Z2495 104),Z6494,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u127 Z3253 127),Z7343,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4900,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u44 Z1827 44),Z5788,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2678,Z6713,Z2678,Z2678⟩,⟨Z3491,(R Z7646 u92 92),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3572,Z7693,(R u65 Z21 65)⟩,⟨(R u79 Z787 79),(R (R Z4949 u22 22) u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1893 u38 38),(R Z5964 u82 82),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2733 113),Z6785,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3793,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1167,(R Z5111 u90 90),Z1167,Z1167⟩,⟨Z2125,Z6120,Z2125,Z2125⟩,⟨(R u113 Z2947 113),Z6991,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4259 u22 22) u86 86) u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1392 u92 92),(R (R Z5372 u22 22) u86 86),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2318,Z6282,Z2318,Z2318⟩,⟨(R u127 Z3163 127),(R (R Z7190 u82 82) u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4720,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1628 u24 24),Z5604,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2535 113),Z6559,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3291 127),Z7453,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3618,Z7731,(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4987,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1955 102),Z6014,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2790,Z6829,Z2790,Z2790⟩⟩,⟨⟨Z258,Z3832,Z258,Z258⟩,⟨Z1259,Z5153,Z1259,Z1259⟩,⟨(R u44 (R u42 Z2147 42) 44),Z6155,(R u44 (R u42 Z2147 42) 44),(R u44 (R u42 Z2147 42) 44)⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z7050 u82 82),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R Z506 u90 90),(R (R Z4306 u22 22) u86 86),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1447,(R (R Z5406 u22 22) u86 86),Z1447,Z1447⟩,⟨(R u42 Z2360 42),Z6406,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3212,(R Z7238 u82 82),Z3212,Z3212⟩⟩,⟨⟨Z704,Z4767,Z704,Z704⟩,⟨Z1712,Z5681,Z1712,Z1712⟩,⟨(R u113 Z2569 113),Z6600,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3326,(R Z7577 u92 92),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3666,Z7794,(R u1 Z92 1)⟩,⟨Z969,Z5019,Z969,Z969⟩,⟨(R Z2001 u40 40),Z6050,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2850 127),Z6855,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z3911 u22 22) u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1294,(R (R Z5325 u22 22) u86 86),Z1294,Z1294⟩,⟨Z2230,(R (R Z6188 u82 82) u92 92),Z2230,Z2230⟩,⟨(R u127 Z3061 127),(R Z7108 u92 92),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4514,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1501,Z5504,Z1501,Z1501⟩,⟨Z2401,(R Z6460 u92 92),Z2401,Z2401⟩,⟨(R u63 Z3234 63),(R Z7287 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z723,Z4827,Z723,Z723⟩,⟨Z1808,Z5752,Z1808,Z1808⟩,⟨(R u113 Z2634 113),Z6690,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3417,Z7631,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3742,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1070 u86 86),(R (R Z5076 u22 22) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u104 Z2063 104),Z6087,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u104 Z2899 104),Z6921,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4098,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1341,(R (R Z5348 u22 22) u86 86),Z1341,Z1341⟩,⟨(R u44 Z2252 44),(R Z6226 u82 82),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R (R Z3121 u92 92) u108 108),Z7133,(R (R Z3121 u92 92) u108 108),(R (R Z3121 u92 92) u108 108)⟩⟩,⟨⟨(R Z613 u108 108),Z4584,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5541 u90 90),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u49 Z2510 49),Z6519,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3257 127),Z7352,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4908,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1834,Z5828,Z1834,Z1834⟩,⟨Z2684,Z6721,Z2684,Z2684⟩,⟨Z3498,(R Z7651 u92 92),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3582,Z7702,(R u65 Z25 65)⟩,⟨(R u79 Z791 79),(R Z4968 u90 90),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u102 Z1899 102),(R Z5982 u92 92),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2744 113),Z6808,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3810,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z5126,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R Z2134 u106 106),Z6128,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2956 113),Z7006,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4272 u22 22) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1398,(R (R Z5378 u22 22) u86 86),Z1398,Z1398⟩,⟨Z2342,Z6292,Z2342,Z2342⟩,⟨Z3177,(R Z7216 u82 82),Z3177,Z3177⟩⟩,⟨⟨Z669,(R (R Z4735 u22 22) u86 86),Z669,Z669⟩,⟨(R u88 Z1646 88),Z5615,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2540 113),Z6566,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3295 127),Z7466,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3633,Z7739,(R u1 Z44 1)⟩,⟨(R Z888 u20 20),Z5002,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6019,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z2806,Z6836,Z2806,Z2806⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3864,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1277,Z5179,Z1277,Z1277⟩,⟨(R u44 (R u42 Z2151 42) 44),Z6160,(R u44 (R u42 Z2151 42) 44),(R u44 (R u42 Z2151 42) 44)⟩,⟨(R u63 Z3019 63),Z7058,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4380 u90 90),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1471,(R (R Z5410 u22 22) u86 86),Z1471,Z1471⟩,⟨(R Z2372 u38 38),Z6415,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3217,(R Z7244 u82 82),Z3217,Z3217⟩⟩,⟨⟨Z710,(R (R Z4789 u22 22) u86 86),Z710,Z710⟩,⟨Z1765,Z5707,Z1765,Z1765⟩,⟨(R u113 Z2575 113),Z6616,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3353,Z7584,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3684,Z7816,(R u65 Z117 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z5043,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u104 Z2007 104),Z6062,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2860,Z6882,Z2860,Z2860⟩⟩,⟨⟨(R u79 Z344 79),Z4012,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1298,(R (R (R Z5330 u22 22) u86 86) u90 90),Z1298,Z1298⟩,⟨(R Z2238 u108 108),(R Z6195 u82 82),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3071,(R Z7115 u92 92),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z557 79),Z4530,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1507,(R Z5515 u90 90),Z1507,Z1507⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6477 u92 92),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3241 63),(R Z7292 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4858,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1814,Z5766,Z1814,Z1814⟩,⟨Z2652,Z6699,Z2652,Z2652⟩,⟨Z3458,(R Z7635 u92 92),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3758,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1075,(R (R Z5082 u22 22) u86 86),Z1075,Z1075⟩,⟨(R u104 (R u102 Z2069 102) 104),Z6095,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6968,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u88 Z393 88),Z4110,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1356,(R (R Z5353 u22 22) u86 86),Z1356,Z1356⟩,⟨(R u44 (R u42 Z2256 42) 44),(R Z6232 u82 82),(R u44 (R u42 Z2256 42) 44),(R u44 (R u42 Z2256 42) 44)⟩,⟨(R u63 Z3125 63),Z7142,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z4644,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5548 u90 90),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2522 49),Z6535,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3261 127),Z7415,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4918,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 Z1850 104),Z5858,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2690,(R Z6736 u92 92),Z2690,Z2690⟩,⟨Z3517,(R Z7664 u92 92),Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3538,(R Z7683 u92 92),(R u1 Z6 1)⟩,⟨(R u15 Z764 15),(R (R Z4939 u22 22) u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1860,Z5882,Z1860,Z1860⟩,⟨(R u49 Z2706 49),(R (R Z6752 u82 82) u92 92),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u84 Z181 84),Z3763,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1154 u24 24),(R (R Z5087 u22 22) u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u104 Z2081 104),(R Z6103 u82 82),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u49 Z2921 49),(R Z6978 u92 92),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z408 1),Z4146,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1381,(R (R Z5363 u22 22) u86 86),Z1381,Z1381⟩,⟨(R u44 Z2261 44),Z6256,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u63 Z3137 63),Z7162,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z631 15),Z4688,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5565 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2528 113),Z6546,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3268 63),(R Z7426 u92 92),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3595,Z7720,(R u65 Z31 65)⟩,⟨Z811,(R Z4976 u90 90),Z811,Z811⟩,⟨(R u102 Z1907 102),Z5992,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2764,(R Z6819 u92 92),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z232 65),Z3823,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1228 88),Z5137,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u44 (R u42 Z2140 42) 44),Z6136,(R u44 (R u42 Z2140 42) 44),(R u44 (R u42 Z2140 42) 44)⟩,⟨(R u42 Z2981 42),Z7035,(R u42 Z2981 42),(R u42 Z2981 42)⟩⟩,⟨⟨(R u42 Z472 42),(R (R Z4282 u22 22) u86 86),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1407,(R (R Z5393 u22 22) u86 86),Z1407,Z1407⟩,⟨Z2348,Z6312,Z2348,Z2348⟩,⟨Z3197,(R (R Z7228 u82 82) u92 92),Z3197,Z3197⟩⟩,⟨⟨Z690,Z4746,Z690,Z690⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5648,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2546 49),Z6586,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3317,(R Z7567 u92 92),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3644,Z7763,(R u65 Z66 65)⟩,⟨(R Z940 u20 20),Z5009,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6030,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u63 Z2826 63),Z6844,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u102 Z291 102),Z3878,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1286 u90 90),(R (R Z5314 u22 22) u86 86),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u42 Z2156 42),Z6168,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u63 Z3037 63),Z7096,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4419 u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1482,(R (R Z5415 u22 22) u86 86),Z1482,Z1482⟩,⟨(R u102 Z2383 102),Z6448,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3223,(R Z7251 u82 82),Z3223,Z3223⟩⟩,⟨⟨Z716,(R (R Z4796 u22 22) u86 86),Z716,Z716⟩,⟨Z1787,Z5730,Z1787,Z1787⟩,⟨(R u49 Z2610 49),Z6627,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3375,Z7594,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3710,Z7850,(R u65 Z129 65)⟩,⟨(R Z1045 u22 22),Z5052,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2029,Z6068,Z2029,Z2029⟩,⟨(R (R Z2885 u24 24) u40 40),Z6891,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R Z375 u40 40),(R (R Z4059 u22 22) u86 86),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1303,(R (R (R Z5337 u22 22) u86 86) u90 90),Z1303,Z1303⟩,⟨(R u44 (R u42 Z2245 42) 44),(R Z6210 u82 82),(R u44 (R u42 Z2245 42) 44),(R u44 (R u42 Z2245 42) 44)⟩,⟨(R u44 Z3091 44),Z7122,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u44 Z580 44),Z4560,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1519,(R Z5522 u90 90),Z1519,Z1519⟩,⟨Z2454,(R Z6488 u92 92),Z2454,Z2454⟩,⟨(R u127 Z3250 127),(R Z7332 u92 92),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4881,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1821,Z5781,Z1821,Z1821⟩,⟨(R Z2670 u20 20),Z6708,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3467,(R Z7642 u92 92),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3543,(R Z7687 u92 92),(R u1 Z18 1)⟩,⟨(R u15 Z768 15),(R (R Z4946 u22 22) u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1885,Z5959,Z1885,Z1885⟩,⟨(R u113 Z2727 113),(R Z6761 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3769,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u88 Z1161 88),(R Z5105 u90 90),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2102,Z6110,Z2102,Z2102⟩,⟨(R u113 Z2940 113),Z6986,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4184,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1388 u92 92),(R (R Z5369 u22 22) u86 86),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2300,Z6272,Z2300,Z2300⟩,⟨(R u127 Z3153 127),Z7172,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4704,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5598,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2532 113),Z6555,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3272 63),Z7441,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3615,Z7728,(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4981,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5999,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6826 u92 92),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨Z244,Z3829,Z244,Z244⟩,⟨Z1242,Z5147,Z1242,Z1242⟩,⟨(R u42 Z2144 42),Z6147,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R Z3012 u106 106),(R Z7042 u82 82),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z480,(R (R Z4298 u22 22) u86 86),Z480,Z480⟩,⟨(R Z1418 u20 20),(R (R Z5403 u22 22) u86 86),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u42 Z2354 42),Z6338,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3209,(R (R Z7235 u82 82) u92 92),Z3209,Z3209⟩⟩,⟨⟨Z697,(R Z4754 u90 90),Z697,Z697⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5659,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2550 49),Z6594,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3321,(R Z7574 u92 92),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z88,Z3661,Z7768,Z88⟩,⟨(R u84 Z950 84),Z5015,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u102 Z1970 102),(R Z6036 u82 82),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u127 Z2846 127),Z6852,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3884,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1291,(R (R Z5321 u22 22) u86 86),Z1291,Z1291⟩,⟨(R u44 Z2197 44),(R Z6182 u82 82),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u127 Z3051 127),Z7104,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4446,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1497,(R Z5427 u90 90),Z1497,Z1497⟩,⟨Z2390,(R Z6454 u92 92),Z2390,Z2390⟩,⟨Z3227,(R Z7262 u82 82),Z3227,Z3227⟩⟩,⟨⟨Z720,(R Z4815 u90 90),Z720,Z720⟩,⟨Z1798,Z5748,Z1798,Z1798⟩,⟨(R u113 Z2624 113),Z6664,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3395,Z7609,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z159,Z3735,Z159,Z159⟩,⟨Z1064,(R (R Z5073 u22 22) u86 86),Z1064,Z1064⟩,⟨(R u104 (R u102 Z2060 102) 104),Z6079,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6906 u82 82),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4080,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1307,(R (R Z5341 u22 22) u86 86),Z1307,Z1307⟩,⟨(R u44 Z2249 44),(R Z6220 u82 82),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R Z3118 u108 108),Z7127,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z593,Z4576,Z593,Z593⟩,⟨Z1530,(R Z5538 u90 90),Z1530,Z1530⟩,⟨(R u104 Z2500 104),Z6495,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨(R u127 Z3254 127),Z7347,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4903,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1828,Z5823,Z1828,Z1828⟩,⟨Z2681,(R Z6714 u82 82),Z2681,Z2681⟩,⟨Z3493,(R Z7648 u92 92),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3575,Z7694,(R u65 Z22 65)⟩,⟨(R u79 Z788 79),(R (R Z4950 u22 22) u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1894 u38 38),Z5966,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2738 113),Z6790,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3794,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1168,(R Z5112 u90 90),Z1168,Z1168⟩,⟨(R Z2130 u106 106),(R Z6124 u92 92),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2952 113),Z6992,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4262 u22 22) u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1393,(R (R Z5374 u22 22) u86 86),Z1393,Z1393⟩,⟨Z2326,Z6283,Z2326,Z2326⟩,⟨(R u127 Z3164 127),(R Z7191 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4724,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1629,Z5605,Z1629,Z1629⟩,⟨(R u113 Z2536 113),Z6560,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3292 127),Z7462,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3619,Z7732,(R u1 Z41 1)⟩,⟨(R (R Z885 u20 20) u22 22),Z4988,(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R u102 Z1957 102),Z6015,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u102 Z2793 102),Z6830,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3854,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1260,Z5156,Z1260,Z1260⟩,⟨(R u44 (R u42 Z2148 42) 44),Z6156,(R u44 (R u42 Z2148 42) 44),(R u44 (R u42 Z2148 42) 44)⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z7052 u82 82),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R Z507 u106 106),(R (R Z4310 u22 22) u86 86),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1452,(R (R Z5407 u22 22) u86 86),Z1452,Z1452⟩,⟨(R u42 Z2361 42),Z6408,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨Z3214,(R Z7239 u82 82),Z3214,Z3214⟩⟩,⟨⟨Z705,(R (R Z4784 u22 22) u86 86),Z705,Z705⟩,⟨(R Z1735 u38 38),Z5683,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2570 113),Z6607,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3328,Z7578,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3668,Z7796,(R u1 Z104 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z5020,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R Z2002 u40 40),(R Z6054 u92 92),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2852 127),Z6873,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z3986 u22 22) u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1295,(R (R (R Z5327 u22 22) u86 86) u90 90),Z1295,Z1295⟩,⟨Z2235,(R Z6190 u82 82),Z2235,Z2235⟩,⟨(R u127 Z3062 127),(R Z7110 u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4516,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1503,(R Z5510 u90 90),Z1503,Z1503⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6463 u92 92),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3235 63),(R Z7289 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4836,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1809,Z5762,Z1809,Z1809⟩,⟨(R u113 Z2635 113),Z6692,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3452,Z7632,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3746,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1071 u86 86),(R (R Z5077 u22 22) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u104 Z2064 104),Z6088,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u88 Z2900 88),Z6938,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z390,Z4100,Z390,Z390⟩,⟨Z1343,(R (R Z5349 u22 22) u86 86),Z1343,Z1343⟩,⟨(R u44 (R u42 Z2253 42) 44),(R Z6228 u82 82),(R u44 (R u42 Z2253 42) 44),(R u44 (R u42 Z2253 42) 44)⟩,⟨(R (R Z3122 u92 92) u108 108),Z7134,(R (R Z3122 u92 92) u108 108),(R (R Z3122 u92 92) u108 108)⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z4588,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z5543 u90 90),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2514 49),Z6530,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3258 127),Z7397,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4910,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u44 Z1838 44),Z5833,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2687,Z6730,Z2687,Z2687⟩,⟨Z3501,(R Z7657 u92 92),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3585,Z7704,(R u65 Z26 65)⟩,⟨(R u79 Z792 79),(R Z4969 u90 90),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1900 102),(R Z5984 u92 92),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2745 113),Z6809,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3811,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z5127,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2135,Z6130,Z2135,Z2135⟩,⟨(R u113 Z2958 113),Z7008,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4273 u22 22) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1400,(R (R Z5379 u22 22) u86 86),Z1400,Z1400⟩,⟨Z2343,Z6298,Z2343,Z2343⟩,⟨Z3182,(R Z7217 u82 82),Z3182,Z3182⟩⟩,⟨⟨Z671,(R Z4737 u90 90),Z671,Z671⟩,⟨(R u88 Z1647 88),Z5628,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2542 49),Z6567,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3296 127),Z7467,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3635,Z7740,(R u1 Z45 1)⟩,⟨(R Z889 u22 22),Z5004,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z6022,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u63 Z2814 63),Z6837,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z275,Z3866,Z275,Z275⟩,⟨Z1280,Z5188,Z1280,Z1280⟩,⟨(R u44 (R u42 Z2152 42) 44),Z6162,(R u44 (R u42 Z2152 42) 44),(R u44 (R u42 Z2152 42) 44)⟩,⟨(R u63 Z3024 63),Z7067,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R Z4381 u90 90),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨Z1478,(R (R Z5411 u22 22) u86 86),Z1478,Z1478⟩,⟨(R u102 Z2376 102),Z6436,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3218,(R Z7245 u82 82),Z3218,Z3218⟩⟩,⟨⟨Z711,(R (R Z4791 u22 22) u86 86),Z711,Z711⟩,⟨Z1770,Z5711,Z1770,Z1770⟩,⟨(R Z2593 u82 82),Z6618,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3357,Z7585,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3686,Z7817,(R u65 Z118 65)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),Z5045,(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R u84 (R Z1020 u82 82) 84) u92 92)⟩,⟨(R u104 Z2009 104),Z6063,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2870,Z6883,Z2870,Z2870⟩⟩,⟨⟨(R u79 Z346 79),Z4028,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1299,(R (R (R Z5332 u22 22) u86 86) u90 90),Z1299,Z1299⟩,⟨(R Z2240 u108 108),(R Z6196 u82 82),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3082,(R Z7116 u92 92),Z3082,Z3082⟩⟩,⟨⟨Z562,Z4534,Z562,Z562⟩,⟨Z1510,(R Z5517 u90 90),Z1510,Z1510⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6480 u92 92),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3244 63),Z7299,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4862,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1815,Z5774,Z1815,Z1815⟩,⟨Z2655,Z6700,Z2655,Z2655⟩,⟨Z3460,(R Z7637 u92 92),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3759,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1129,(R (R Z5083 u22 22) u86 86),Z1129,Z1129⟩,⟨(R u104 (R u102 Z2070 102) 104),Z6098,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6970,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4112,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1357,(R (R Z5359 u22 22) u86 86),Z1357,Z1357⟩,⟨(R u44 (R u42 Z2257 42) 44),Z6242,(R u44 (R u42 Z2257 42) 44),(R u44 (R u42 Z2257 42) 44)⟩,⟨(R u63 Z3126 63),Z7149,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z618,Z4676,Z618,Z618⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z5550 u90 90),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u49 Z2524 49),Z6536,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3263 127),Z7422,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4919,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 Z1851 104),Z5859,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u84 Z2691 84),Z6737,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3519,(R Z7666 u92 92),Z3519,Z3519⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31004 ok31004)
