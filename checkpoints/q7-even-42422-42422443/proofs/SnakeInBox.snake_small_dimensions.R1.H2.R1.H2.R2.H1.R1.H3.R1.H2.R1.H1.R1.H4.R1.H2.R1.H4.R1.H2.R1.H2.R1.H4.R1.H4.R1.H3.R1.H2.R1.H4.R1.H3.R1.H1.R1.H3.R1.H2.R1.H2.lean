import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s32030 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342661) (lf 1098959680724041748) (lf 90117)) (node (lf 1351843) (lf 1008885487811067920) (lf 1351843) (lf 1351843)) (node (lf 57730333745221) (lf 8855446074954330406990) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315742795) (lf 1062972120894373958) (lf 7315742795) (lf 7315742795))) (node (node (lf 79174032212100) (lf 734172510832263184) (lf 8117477209723059650596) (lf 79174032212100)) (node (lf 15906349221) (lf 900822184887795736) (lf 15906349221) (lf 15906349221)) (node (lf 647185) (lf 860290892316508172) (lf 647185) (lf 647185)) (node (lf 1675403390463279156) (lf 738665110243147784) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 12013707411) (lf 109964249595944) (lf 846774592386596914) (lf 12013707411)) (node (lf 1499191) (lf 9298239962830412316700) (lf 1499191) (lf 1499191)) (node (lf 104576584825607806998102042) (lf 909832139095752740) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 139105067180253) (lf 6936642381429482881036) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 86322065875085) (lf 1080973869248479299) (lf 7453376421863937851452) (lf 86322065875085)) (node (lf 12953559197) (lf 1135017065582231604) (lf 12953559197) (lf 12953559197)) (node (lf 1990885) (lf 1099000916571226162) (lf 1990885) (lf 1990885)) (node (lf 3260681) (lf 1062926485121695756) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1204363) (lf 3359067) (lf 747687702660694052) (lf 1204363)) (node (lf 56628540203047) (lf 8855337954478412857360) (lf 56628540203047) (lf 56628540203047)) (node (lf 6107521035) (lf 127556167467103) (lf 6107521035) (lf 6107521035)) (node (lf 16175177963) (lf 1044950575089516626) (lf 16175177963) (lf 16175177963))) (node (node (lf 13624500363) (lf 1134996725959720976) (lf 6936777503711955402790) (lf 13624500363)) (node (lf 8781505959233624260750) (lf 1080977167783411736) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7584096273) (lf 990868890211549196) (lf 7584096273) (lf 7584096273)) (node (lf 16577880279) (lf 9002758780282980319240) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537312403) (lf 1080959579020197934) (lf 8707809056576439468082) (lf 10537312403)) (node (lf 9076653868811560468630) (lf 1135009369000722472) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555816989) (lf 1099000915631702052) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445872513899808129212) (lf 738667310608580620) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8117414157133615939732) (lf 1008926174237950042) (lf 9003074060844199149628) (lf 8117414157133615939732)) (node (lf 96718788228421268288241696) (lf 8855446061760190873654) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852597349) (lf 105015977476156) (lf 7852597349) (lf 7852597349)) (node (lf 3440925) (lf 8560280119092047478796) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9463472261) (lf 3211625) (lf 8117369123332002562084) (lf 9463472261)) (node (lf 31338833158153) (lf 819740897712504856) (lf 31338833158153) (lf 31338833158153)) (node (lf 6241738821) (lf 105012487815176) (lf 6241738821) (lf 6241738821)) (node (lf 16040911023) (lf 1062970465587028060) (lf 16040911023) (lf 16040911023))) (node (node (lf 3154255887) (lf 113260637044760) (lf 8707709970787567370278) (lf 3154255887)) (node (lf 92487031319405306755432466) (lf 819740897712701468) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16443400341) (lf 1004400583371014164) (lf 16443400341) (lf 16443400341)) (node (lf 140753999036600) (lf 9002839845076273135624) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 48932092846089) (lf 981884785264377910) (lf 8707709980683172020280) (lf 48932092846089)) (node (lf 32439015923739) (lf 1135024762163740712) (lf 32439015923739) (lf 32439015923739)) (node (lf 139103322218653) (lf 1062972118746890278) (lf 139103322218653) (lf 139103322218653)) (node (lf 2056415) (lf 8707628891700623392780) (lf 2056415) (lf 2056415))) (node (node (lf 1269911) (lf 927820693310210064) (lf 127550328864836) (lf 1269911)) (node (lf 1630279) (lf 8855337980866691924032) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 1099000917242314812) (lf 1892455) (lf 1892455)) (node (lf 3457321) (lf 747678906567671828) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13355835527) (lf 3219847) (lf 8560136017098110894116) (lf 13355835527)) (node (lf 8633913991695749628042) (lf 138546786926616) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1695823) (lf 1062972116733624328) (lf 1695823) (lf 1695823)) (node (lf 7852679219) (lf 8117197971152999383048) (lf 7852679219) (lf 7852679219))) (node (node (lf 1140957193) (lf 900827138327379996) (lf 6936804527508742930474) (lf 1140957193)) (node (lf 29140480991253) (lf 8855301932278463594524) (lf 29140480991253) (lf 29140480991253)) (node (lf 999917328870719638) (lf 1099000914557960212) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846119099) (lf 8560181037701221892104) (lf 16846119099) (lf 16846119099))) (node (node (lf 12550627467) (lf 927847087293972544) (lf 1044936275599753272) (lf 12550627467)) (node (lf 1548349) (lf 1135007169977434164) (lf 1548349) (lf 1548349)) (node (lf 123709958095008) (lf 1004406082942500914) (lf 123709958095008) (lf 123709958095008)) (node (lf 17249050849) (lf 9002839847275296391180) (lf 17249050849) (lf 17249050849))) (node (node (lf 6509830169) (lf 864770297587630096) (lf 9003074068540780544074) (lf 6509830169)) (node (lf 8486466154191170060422) (lf 9298086864632337252424) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870068535266164902) (lf 127558314950724) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359035) (lf 828743701202665492) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 155655) (lf 3342663) (lf 8117477200926966628372) (lf 155655)) (node (lf 1351717) (lf 8855256889685120040976) (lf 1351717) (lf 1351717)) (node (lf 5973286921) (lf 8855419057754612645974) (lf 5973286921) (lf 5973286921)) (node (lf 16846266603) (lf 122609103208522) (lf 16846266603) (lf 16846266603))) (node (node (lf 109960827576452) (lf 819744752043212816) (lf 1098968476817227812) (lf 109960827576452)) (node (lf 1433647) (lf 963875879145439256) (lf 1433647) (lf 1433647)) (node (lf 7584096335) (lf 122604942295052) (lf 7584096335) (lf 7584096335)) (node (lf 2007283) (lf 8560027915313891016712) (lf 2007283) (lf 2007283))) (node (node (lf 12013756563) (lf 119857706909736) (lf 9002857882564526833714) (lf 12013756563)) (node (lf 93696104730989123407855638) (lf 105557411659816) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003542139083) (lf 945846088077295652) (lf 138003542139083) (lf 138003542139083)) (node (lf 141304224719069) (lf 7748299120674179547148) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 121508719730843) (lf 963883580894396494) (lf 8117477222917199183932) (lf 121508719730843)) (node (lf 1135012671898730652) (lf 1135020364117164084) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990887) (lf 101161445654584) (lf 1990887) (lf 1990887)) (node (lf 3260685) (lf 9002902897670079692812) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597587) (lf 3318163) (lf 8560036937906308562980) (lf 1597587)) (node (lf 127005875364007) (lf 8855364976076177129488) (lf 127005875364007) (lf 127005875364007)) (node (lf 120410416439435) (lf 1004384089891045384) (lf 120410416439435) (lf 120410416439435)) (node (lf 16980484325) (lf 1099000918718709842) (lf 16980484325) (lf 16980484325))) (node (node (lf 1946263563) (lf 13086556184) (lf 8560090982201348735014) (lf 1946263563)) (node (lf 12953444497) (lf 1080987063388209176) (lf 12953444497) (lf 12953444497)) (node (lf 12470512453668972421186) (lf 1044957718492545036) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16577650871) (lf 9002776794681489833992) (lf 16577650871) (lf 16577650871))) (node (node (lf 3691192343) (lf 105564055535668) (lf 1098976173398622258) (lf 3691192343)) (node (lf 31339772813337) (lf 1080969471201902632) (lf 31339772813337) (lf 31339772813337)) (node (lf 8389402717) (lf 1004406082137194534) (lf 8389402717) (lf 8389402717)) (node (lf 1056863) (lf 9002749775282748817420) (lf 1056863) (lf 1056863))) (node (node (lf 270363) (lf 1135026965952036954) (lf 1044943972181000260) (lf 270363)) (node (lf 17248559293) (lf 9298023806540972556346) (lf 17248559293) (lf 17248559293)) (node (lf 7315693637) (lf 1004411581171810364) (lf 7315693637) (lf 7315693637)) (node (lf 3359007) (lf 6125057704176870785044) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11074117765) (lf 3285391) (lf 6936804524210208047140) (lf 11074117765)) (node (lf 10920940896786378440740) (lf 963856087935844376) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 6241738765) (lf 1004411577682149384) (lf 6241738765) (lf 6241738765)) (node (lf 7584211053) (lf 1062977062656868447) (lf 7584211053) (lf 7584211053))) (node (node (lf 5301723143) (lf 119859854393368) (lf 990883183661187110) (lf 5301723143)) (node (lf 837769598262853778) (lf 981870486713958428) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 134155184259220) (lf 105013293121556) (lf 134155184259220) (lf 134155184259220)) (node (lf 8389615723) (lf 8117414143935113560072) (lf 8389615723) (lf 8389615723))) (node (node (lf 1269787) (lf 1135007172595253302) (lf 945857082321043512) (lf 1269787)) (node (lf 103916399648939) (lf 1135030259721961512) (lf 103916399648939) (lf 103916399648939)) (node (lf 794719) (lf 105014769516586) (lf 794719) (lf 794719)) (node (lf 2023615) (lf 7305712370893166362636) (lf 2023615) (lf 2023615))) (node (node (lf 1237135) (lf 1080943082922508304) (lf 1062977062656868420) (lf 1237135)) (node (lf 98530627489893313900199942) (lf 8265069192104676802624) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7986798663) (lf 111057050353732) (lf 7986798663) (lf 7986798663)) (node (lf 3309867) (lf 6936777493816350752788) (lf 3309867) (lf 3309867)))) (node (node (node (lf 7305658333200028598407) (lf 3506557) (lf 909817289648930852) (lf 7305658333200028598407)) (node (lf 1941675) (lf 105557411659800) (lf 1941675) (lf 1941675)) (node (lf 131405532717255) (lf 1004384090159480844) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443662547) (lf 6051198663690790535176) (lf 16443662547) (lf 16443662547))) (node (node (lf 88520417976457) (lf 981891931620196380) (lf 891806189405896746) (lf 88520417976457)) (node (lf 33538930286613) (lf 8265042150715703230492) (lf 33538930286613) (lf 33538930286613)) (node (lf 53332287348809) (lf 860285396368900132) (lf 53332287348809) (lf 53332287348809)) (node (lf 68727732084797) (lf 9002920909869565952008) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1286173) (lf 1008913531800387648) (lf 9003002001051137835064) (lf 1286173)) (node (lf 33539064504349) (lf 1008908577555300404) (lf 33539064504349) (lf 33539064504349)) (node (lf 843877) (lf 891817741525762098) (lf 843877) (lf 843877)) (node (lf 2105537) (lf 7748479264659274694668) (lf 2105537) (lf 2105537))) (node (node (lf 10805813393) (lf 1008885487810969616) (lf 1099008059235991640) (lf 10805813393)) (node (lf 48933166964805) (lf 9298122893429356281928) (lf 48933166964805) (lf 48933166964805)) (node (lf 13282160193960349040712) (lf 134153237332036) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3350935) (lf 9002839851673342902292) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138821) (lf 3195219) (lf 1098959680724205588) (lf 1138821)) (node (lf 88255274414891845003001860) (lf 7379562399781945344016) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15570903238) (lf 8855446081551400173658) (lf 15570903238) (lf 15570903238)) (node (lf 16040943787) (lf 1044946171204460618) (lf 16040943787) (lf 16040943787))) (node (node (lf 5033517067) (lf 900827137522073616) (lf 8707908128071660404772) (lf 5033517067)) (node (lf 11142328850567594852366) (lf 927851479636181016) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 925769) (lf 1004413776973873164) (lf 925769) (lf 925769)) (node (lf 2007269) (lf 6567788562548890320904) (lf 2007269) (lf 2007269))) (node (node (lf 29139004465171) (lf 138551552344104) (lf 1098976173398458418) (lf 29139004465171)) (node (lf 135802102669491) (lf 131948911951912) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029675210) (lf 990896932388569124) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304224522429) (lf 6125057699778824273932) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 121506840682637) (lf 1080977171206242382) (lf 990895278289256508) (lf 121506840682637)) (node (lf 516143) (lf 1080987063388209204) (lf 516143) (lf 516143)) (node (lf 1925315) (lf 1004413779926663224) (lf 1925315) (lf 1925315)) (node (lf 3195157) (lf 8560199054298754662412) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483101701) (lf 3490145) (lf 765702101170208804) (lf 2483101701)) (node (lf 1035927981061849222) (lf 8855401004873196158992) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 981897982089117834) (lf 1004393985495842824) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7449731119) (lf 127556167467096) (lf 7449731119) (lf 7449731119))) (node (node (lf 86321394720907) (lf 100066497314840) (lf 828753595465138214) (lf 86321394720907)) (node (lf 131954281660560) (lf 864776894657396764) (lf 131954281660560) (lf 131954281660560)) (node (lf 16309215443) (lf 1098983321835044876) (lf 16309215443) (lf 16309215443)) (node (lf 17248985321) (lf 8707664918298619166728) (lf 17248985321) (lf 17248985321))) (node (node (lf 14429642899) (lf 123156241842228) (lf 9003074055346641010738) (lf 14429642899)) (node (lf 35737953542185) (lf 981894675969933352) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101305051) (lf 1004411579695415334) (lf 15101305051) (lf 15101305051)) (node (lf 115457138689183988937637950) (lf 6936723446222775697420) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 221199) (lf 1135030264486920288) (lf 111056580591684) (lf 221199)) (node (lf 565315) (lf 8265069188806141919290) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 1004418178241675324) (lf 6778560549) (lf 6778560549)) (node (lf 3522847) (lf 738671707312914452) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2617319431) (lf 3178869) (lf 8117396144929766834212) (lf 2617319431)) (node (lf 10994736874783047434250) (lf 100059182333976) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 565261) (lf 1004418174752014344) (lf 565261) (lf 565261)) (node (lf 16175194349) (lf 5460866824533992112136) (lf 16175194349) (lf 16175194349))) (node (node (lf 13892722831) (lf 131954482479128) (lf 8707773021182350671910) (lf 13892722831)) (node (lf 8929061901273685835922) (lf 7084369465202851627036) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1761367) (lf 1004413777510744084) (lf 1761367) (lf 1761367)) (node (lf 16980599027) (lf 891787497708224520) (lf 16980599027) (lf 16980599027))) (node (node (lf 6107144219) (lf 927843788759089210) (lf 1062950674377506872) (lf 6107144219)) (node (lf 102816351084699) (lf 8265042160611307880494) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843423) (lf 105014769680426) (lf 1843423) (lf 1843423)) (node (lf 8658067569) (lf 828739301813977100) (lf 8658067569) (lf 8658067569))) (node (node (lf 1826959) (lf 6862891436130552741904) (lf 9002920943954426413126) (lf 1826959)) (node (lf 127007486189767) (lf 8855401031261475225664) (lf 127007486189767) (lf 127007486189767)) (node (lf 16577798375) (lf 115455096930372) (lf 16577798375) (lf 16577798375)) (node (lf 3522863) (lf 801722103438393364) (lf 3522863) (lf 3522863)))) (node (node (node (lf 40133852274697) (lf 3408255) (lf 1044925280483311652) (lf 40133852274697)) (node (lf 15906201741) (lf 123151745187864) (lf 15906201741) (lf 15906201741)) (node (lf 1071978770998051014) (lf 860278797688422412) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16846315731) (lf 8559955857719852957704) (lf 16846315731) (lf 16846315731))) (node (node (lf 720655664502898824) (lf 1134996726765027356) (lf 6936804531906789441586) (lf 720655664502898824)) (node (lf 64325255864341) (lf 8265069172313467502620) (lf 64325255864341) (lf 64325255864341)) (node (lf 1549291054346977352) (lf 860290893927120932) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 114852675792889672658419772) (lf 8560280116893024223240) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 51131384569877) (lf 927851487487967304) (lf 891816085010546748) (lf 51131384569877)) (node (lf 68723839311925) (lf 927847081589604404) (lf 68723839311925) (lf 68723839311925)) (node (lf 876647) (lf 1004418177570586674) (lf 876647) (lf 876647)) (node (lf 3162371) (lf 8707709956493916209164) (lf 3162371) (lf 3162371))) (node (node (lf 15100813457) (lf 8855220860888101011472) (lf 15100813457) (lf 15100813457)) (node (lf 7047028807) (lf 8855446071655795523656) (lf 7047028807) (lf 7047028807)) (node (lf 16175145191) (lf 1004413780866187334) (lf 16175145191) (lf 16175145191)) (node (lf 3473729) (lf 8707709960891962720276) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1138823) (lf 3211609) (lf 9003074038853966594068) (lf 1138823)) (node (lf 30239724216359) (lf 9298023783451228373008) (lf 30239724216359) (lf 30239724216359)) (node (lf 127556839325832) (lf 122606687084582) (lf 127556839325832) (lf 127556839325832)) (node (lf 9224444023324234301610) (lf 1062972121162809418) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476787339) (lf 981874338628845584) (lf 6936741474914936373286) (lf 11476787339)) (node (lf 11745419407) (lf 1080973869248479256) (lf 11745419407) (lf 11745419407)) (node (lf 925713) (lf 105012756414476) (lf 925713) (lf 925713)) (node (lf 2023667) (lf 747672310840082440) (lf 2023667) (lf 2023667))) (node (node (lf 10182836931263069331474) (lf 864786796906020910) (lf 9002902918560800620594) (lf 10182836931263069331474)) (node (lf 135801968320663) (lf 900819985864507432) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956382669815962) (lf 1062954526426628132) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139104127525053) (lf 738667309266403340) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 121508719730837) (lf 1080981569252753494) (lf 8560280145480326545468) (lf 121508719730837)) (node (lf 1564847) (lf 8265042165009354391606) (lf 1564847) (lf 1564847)) (node (lf 1597603) (lf 1044940129259290680) (lf 1597603) (lf 1597603)) (node (lf 3424537) (lf 9002956940865608237068) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630618117) (lf 3228003) (lf 7305712384087305895972) (lf 4630618117)) (node (lf 57727112241189) (lf 9298167898639304491024) (lf 57727112241189) (lf 57727112241189)) (node (lf 614469) (lf 860288693024784392) (lf 614469) (lf 614469)) (node (lf 16175194287) (lf 129757338239064) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731940485) (lf 105564055535640) (lf 846767993974652966) (lf 9731940485)) (node (lf 63225878470707) (lf 1008892084880736284) (lf 63225878470707) (lf 63225878470707)) (node (lf 133605361377491) (lf 738671709124853780) (lf 133605361377491) (lf 133605361377491)) (node (lf 140753999134952) (lf 7305739390291907379208) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 963870385950048390) (lf 138551552344116) (lf 7748479288848530505784) (lf 963870385950048390)) (node (lf 12953526455) (lf 1008919572671741992) (lf 12953526455) (lf 12953526455)) (node (lf 14832853149) (lf 1004423674323501094) (lf 14832853149) (lf 14832853149)) (node (lf 2105567) (lf 8707610877302113878028) (lf 2105567) (lf 2105567))) (node (node (lf 1319063) (lf 79168327057424) (lf 1098989367538040900) (lf 1319063)) (node (lf 1630403) (lf 9298239979323086733370) (lf 1630403) (lf 1630403)) (node (lf 16443613413) (lf 1044940129527726140) (lf 16443613413) (lf 16443613413)) (node (lf 3260709) (lf 8560027921910960783380) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10134560903) (lf 3342709) (lf 846766894463025188) (lf 10134560903)) (node (lf 15772016811) (lf 117653515862040) (lf 15772016811) (lf 15772016811)) (node (lf 7315628101) (lf 1004423672310235144) (lf 7315628101) (lf 7315628101)) (node (lf 17248952553) (lf 6936606350433440595976) (lf 17248952553) (lf 17248952553))) (node (node (lf 13892706439) (lf 89620667072540) (lf 8707908129171172032550) (lf 13892706439)) (node (lf 64325255864371) (lf 8855274910680699322396) (lf 64325255864371) (lf 64325255864371)) (node (lf 135804116164807) (lf 1044940126843371540) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846315739) (lf 1044909887320522760) (lf 16846315739) (lf 16846315739))) (node (node (lf 12550643867) (lf 1080966176089964602) (lf 8707755016679445807160) (lf 12550643867)) (node (lf 9224227824150620029098) (lf 837769590141796404) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843297) (lf 1099000916034355242) (lf 1843297) (lf 1843297)) (node (lf 8657969217) (lf 828739303156154380) (lf 8657969217) (lf 8657969217))) (node (node (lf 2214830097) (lf 8264843985735028801552) (lf 8707809069770579001418) (lf 2214830097)) (node (lf 118211393151111) (lf 7896134315027861192776) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040911015) (lf 120952655151172) (lf 16040911015) (lf 16040911015)) (node (lf 3424565) (lf 6936804515414115024916) (lf 3424565) (lf 3424565)))) (node (node (node (lf 79791760605864921497911300) (lf 102265520676922) (lf 7748524313849688014884) (lf 79791760605864921497911300)) (node (lf 1548429) (lf 900819985864507416) (lf 1548429) (lf 1548429)) (node (lf 8781650092016033906830) (lf 860285394758287372) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2007157) (lf 6272631650169745866760) (lf 2007157) (lf 2007157))) (node (node (lf 5570256915) (lf 100066497314856) (lf 8560118010396182773810) (lf 5570256915)) (node (lf 64324987297813) (lf 8265123215508996046876) (lf 64324987297813) (lf 64324987297813)) (node (lf 51133398278219) (lf 122606552907812) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792886373586534460) (lf 9003074032256896827400) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 85837127663781805736280084) (lf 1008916278633300040) (lf 990895278289092668) (lf 85837127663781805736280084)) (node (lf 106115557187741) (lf 927851479636181044) (lf 106115557187741) (lf 106115557187741)) (node (lf 942187) (lf 1044940128856637490) (lf 942187) (lf 942187)) (node (lf 3293443) (lf 945832893065232396) (lf 3293443) (lf 3293443))) (node (node (lf 303139) (lf 900799095143563280) (lf 303139) (lf 303139)) (node (lf 57729259986953) (lf 8855401038958056620110) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241481) (lf 1004423676470984774) (lf 15638241481) (lf 15638241481)) (node (lf 3178821) (lf 945837291111743508) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 155653) (lf 3162439) (lf 7453376399873705295892) (lf 155653)) (node (lf 1368227) (lf 1080943082922737680) (lf 1368227) (lf 1368227)) (node (lf 48933166948361) (lf 9298167932724164952142) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315742763) (lf 1098987173548294214) (lf 7315742763) (lf 7315742763))) (node (node (lf 900799099506311300) (lf 89619861667856) (lf 8707773020082839044132) (lf 900799099506311300)) (node (lf 15906152589) (lf 1135009369000722456) (lf 15906152589) (lf 15906152589)) (node (lf 6510207049) (lf 1004406080392364044) (lf 6510207049) (lf 6510207049)) (node (lf 13724936101522781798452) (lf 7305649318299359805448) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 14161191059) (lf 113260637044776) (lf 8117414167024857743410) (lf 14161191059)) (node (lf 31339772796967) (lf 1008901980485435432) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510733439179) (lf 909817291058266148) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067180221) (lf 666609715228344332) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 103914386186389) (lf 1080973874818842696) (lf 891816086218522684) (lf 103914386186389)) (node (lf 16980123837) (lf 963883575726948404) (lf 16980123837) (lf 16980123837)) (node (lf 1876163) (lf 860290895269298232) (lf 1876163) (lf 1876163)) (node (lf 3326217) (lf 1098955282677530636) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335435) (lf 3391835) (lf 7453232293481722200100) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 9298059812248247402512) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 50033081278475) (lf 129755190755423) (lf 50033081278475) (lf 50033081278475)) (node (lf 16980484331) (lf 1044950569250971730) (lf 16980484331) (lf 16980484331))) (node (node (lf 7453250302387237781643) (lf 1135014318145765392) (lf 801731997700866086) (lf 7453250302387237781643)) (node (lf 1581231) (lf 981902372551442456) (lf 1581231) (lf 1581231)) (node (lf 12396716473472877395984) (lf 1004423672578670604) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 16577880247) (lf 6789167505832317108232) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537312389) (lf 1135002774548742190) (lf 9002956961756329164850) (lf 10537312389)) (node (lf 1515577) (lf 900825483422728232) (lf 1515577) (lf 1515577)) (node (lf 8389369947) (lf 1004396186532397094) (lf 8389369947) (lf 8389369947)) (node (lf 9335178535360133824700) (lf 8117306059743079727116) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8117414157133615939724) (lf 1008926176385433690) (lf 909835981346619460) (lf 8117414157133615939724)) (node (lf 11806492703664705601568) (lf 7379562422871689527354) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7047258181) (lf 103360468910140) (lf 7047258181) (lf 7047258181)) (node (lf 3473693) (lf 8707854071681992327180) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10000343173) (lf 3309929) (lf 8560090981101837107236) (lf 10000343173)) (node (lf 57728185999397) (lf 837755296490422296) (lf 57728185999397) (lf 57728185999397)) (node (lf 7315480645) (lf 74773166587912) (lf 7315480645) (lf 7315480645)) (node (lf 16040714415) (lf 1062972122370768988) (lf 16040714415) (lf 16040714415))) (node (node (lf 3154239499) (lf 113262784528408) (lf 9002857875967457067046) (lf 3154239499)) (node (lf 102816619585683) (lf 837755296490618908) (lf 102816619585683) (lf 102816619585683)) (node (lf 16443482261) (lf 1004403881905946644) (lf 16443482261) (lf 16443482261)) (node (lf 140753864818872) (lf 846751501300236296) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 84626873552489231146975240) (lf 981891933365026870) (lf 9002857885863061717048) (lf 84626873552489231146975240)) (node (lf 67623924949035) (lf 1008926169741606952) (lf 67623924949035) (lf 67623924949035)) (node (lf 16980353181) (lf 1099000915765919782) (lf 16980353181) (lf 16980353181)) (node (lf 2056383) (lf 6789203536828359393292) (lf 2056383) (lf 2056383))) (node (node (lf 1269903) (lf 963849490866044944) (lf 129749620555844) (lf 1269903)) (node (lf 47834058006599) (lf 9298059838636526469184) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047274567) (lf 108864469516356) (lf 7047274567) (lf 7047274567)) (node (lf 3162411) (lf 8560036929110215540756) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11208417415) (lf 3375485) (lf 8707709969688055742500) (lf 11208417415)) (node (lf 1400997) (lf 963865983540641816) (lf 1400997) (lf 1400997)) (node (lf 5302214727) (lf 1099000913752653832) (lf 5302214727) (lf 5302214727)) (node (lf 7718199347) (lf 8559919828922833928200) (lf 7718199347) (lf 7718199347))) (node (node (lf 10035172900632860393480) (lf 927831143905607708) (lf 8117396148228301717546) (lf 10035172900632860393480)) (node (lf 64324987412517) (lf 9298023790048298139676) (lf 64324987412517) (lf 64324987412517)) (node (lf 1108007568553951382) (lf 1004393987374891044) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9298289549712696230074) (lf 8707754990291166740488) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14698111115) (lf 927848738507571264) (lf 1062950674377670712) (lf 14698111115)) (node (lf 35738222026805) (lf 864793387331960884) (lf 35738222026805) (lf 35738222026805)) (node (lf 1153045214564941984) (lf 105015306387506) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249050817) (lf 846753700323491852) (lf 17249050817) (lf 17249050817))) (node (node (lf 4362346513) (lf 900799095143464976) (lf 1062964968028831826) (lf 4362346513)) (node (lf 8486466157489704943750) (lf 8043744296414825070664) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1908841) (lf 129755190755396) (lf 1908841) (lf 1908841)) (node (lf 3391803) (lf 8117396136133673811988) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 155659) (lf 3162443) (lf 8707773011286746021908) (lf 155659)) (node (lf 29139809902597) (lf 7084387473004291375120) (lf 29139809902597) (lf 29139809902597)) (node (lf 7047028745) (lf 9298140915524447191126) (lf 7047028745) (lf 7047028745)) (node (lf 15906726091) (lf 990902975072010314) (lf 15906726091) (lf 15906726091))) (node (node (lf 1138699) (lf 837759150552727568) (lf 8560280132286187012132) (lf 1138699)) (node (lf 25841409253391) (lf 1008911876090232856) (lf 25841409253391) (lf 25841409253391)) (node (lf 6510206993) (lf 891817738975625228) (lf 6510206993) (lf 6510206993)) (node (lf 16980549875) (lf 8707601867903835865096) (lf 16980549875) (lf 16980549875))) (node (node (lf 14161240211) (lf 123156241842216) (lf 891810587452407858) (lf 14161240211)) (node (lf 93696104730989123407757334) (lf 109955995041832) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733373595) (lf 1004418176631062564) (lf 121510733373595) (lf 121510733373595)) (node (lf 141304224719037) (lf 8559955859918876213260) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 88521223348365) (lf 963883583041880142) (lf 8707773033276978577468) (lf 88521223348365)) (node (lf 532543) (lf 1008923970718318644) (lf 532543) (lf 532543)) (node (lf 1892547) (lf 122607895085112) (lf 1892547) (lf 1892547)) (node (lf 3457297) (lf 7748542315054057996300) (lf 3457297) (lf 3457297)))) (node (node (node (lf 7158066364012550996100) (lf 3375457) (lf 8707610890496253411364) (lf 7158066364012550996100)) (node (lf 819750800901554310) (lf 9298086833846011674640) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129206509461643) (lf 860277697908342792) (lf 129206509461643) (lf 129206509461643)) (node (lf 1135039063399416036) (lf 120959097602136) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1946296333) (lf 95668450738200) (lf 8707664934791293583398) (lf 1946296333)) (node (lf 1581201) (lf 1135030259721961496) (lf 1581201) (lf 1581201)) (node (lf 12470512451469747699730) (lf 1062954524816015372) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577896681) (lf 6936777487219280986120) (lf 16577896681) (lf 16577896681))) (node (node (lf 5838675991) (lf 109964249595956) (lf 8707854092572713254962) (lf 5838675991)) (node (lf 35737953558569) (lf 1135012667535654952) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510321693) (lf 105014501081126) (lf 6510321693) (lf 6510321693)) (node (lf 1007727) (lf 6272640659568023879692) (lf 1007727) (lf 1007727))) (node (node (lf 270351) (lf 1080987066810892384) (lf 1062958370958917700) (lf 270351)) (node (lf 12953526433) (lf 7896107285733515526202) (lf 12953526433) (lf 12953526433)) (node (lf 7315693605) (lf 909830485197799484) (lf 7315693605) (lf 7315693605)) (node (lf 3408159) (lf 6567779561946705330196) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11074183301) (lf 3457393) (lf 828752495953510436) (lf 11074183301)) (node (lf 32438747488267) (lf 1008892084880637976) (lf 32438747488267) (lf 32438747488267)) (node (lf 7315480589) (lf 909832137216704520) (lf 7315480589) (lf 7315480589)) (node (lf 7584194665) (lf 1062977070374420584) (lf 7584194665) (lf 7584194665))) (node (node (lf 5301985295) (lf 123156241842200) (lf 1044926379994939430) (lf 5301985295)) (node (lf 1089973376620322978) (lf 1008892084880834588) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 16376283284) (lf 81370236354580) (lf 16376283284) (lf 16376283284)) (node (lf 8389615707) (lf 8560136001704948105224) (lf 8389615707) (lf 8389615707))) (node (node (lf 1946378259) (lf 864793393975787578) (lf 101160975892536) (lf 1946378259)) (node (lf 103916399648923) (lf 1135039055815114792) (lf 103916399648923) (lf 103916399648923)) (node (lf 778331) (lf 122606955561002) (lf 778331) (lf 778331)) (node (lf 1958111) (lf 8707664920497642422284) (lf 1958111) (lf 1958111))) (node (node (lf 1564823) (lf 1134986279256260624) (lf 1099005860212703300) (lf 1564823)) (node (lf 98531217785703672605851654) (lf 8855365002464456196160) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6912794663) (lf 122609103093828) (lf 6912794663) (lf 6912794663)) (node (lf 3359023) (lf 801722102096216084) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1122313) (lf 3539325) (lf 945846087204765732) (lf 1122313)) (node (lf 12684976293) (lf 109955995041816) (lf 12684976293) (lf 12684976293)) (node (lf 113813078204559) (lf 860277698176778252) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443662515) (lf 6124985639985762959368) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731940489) (lf 1008895937198424092) (lf 1062942977796112426) (lf 9731940489)) (node (lf 64325524332597) (lf 8855337961075482624028) (lf 64325524332597) (lf 64325524332597)) (node (lf 53332287348761) (lf 1004400584444756004) (lf 53332287348761) (lf 53332287348761)) (node (lf 68727329366109) (lf 8707809033486695284744) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 33537051025421) (lf 1080969474624847936) (lf 8707908139066776682552) (lf 33537051025421)) (node (lf 68723570860085) (lf 1080966172666970164) (lf 68723570860085) (lf 68723570860085)) (node (lf 876645) (lf 1004411580500721714) (lf 876645) (lf 876645)) (node (lf 17248952545) (lf 846753701665669132) (lf 17248952545) (lf 17248952545))) (node (node (lf 12953329821) (lf 1080943082922639376) (lf 8707908158857985982556) (lf 12953329821)) (node (lf 57729259987013) (lf 8265123239698251857992) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282160193960349040680) (lf 134148203995204) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3375425) (lf 846758098370002964) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204357) (lf 3277139) (lf 8707854076080038838292) (lf 1204357)) (node (lf 10773348927598900822020) (lf 7600923328666862616592) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13490503816) (lf 9298167939321234718810) (lf 13490503816) (lf 13490503816)) (node (lf 16846250187) (lf 1044957722653294666) (lf 16846250187) (lf 16846250187))) (node (node (lf 9597722763) (lf 927831143100301328) (lf 9003056033251550101540) (lf 9597722763)) (node (lf 11142328850567594819598) (lf 963880277192015896) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 598033) (lf 945860934504169484) (lf 598033) (lf 598033)) (node (lf 16980549861) (lf 6789149491433807593480) (lf 16980549861) (lf 16980549861))) (node (node (lf 29139004497941) (lf 95668450787374) (lf 7453376416366379712562) (lf 29139004497941)) (node (lf 101717107859607) (lf 138546787024936) (lf 101717107859607) (lf 101717107859607)) (node (lf 8191345281055680184474) (lf 990882084351082532) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139104664527069) (lf 6567779557548658819084) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 121508719763613) (lf 981902379597906006) (lf 1044938474623008828) (lf 121508719763613)) (node (lf 1581247) (lf 1135030259721961524) (lf 1581247) (lf 1581247)) (node (lf 1925283) (lf 1004418177973239864) (lf 1925283) (lf 1925283)) (node (lf 3277077) (lf 8707773006888699510796) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630585349) (lf 3514795) (lf 6789203550022498926628) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 8265123208911926280208) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053955576127045770) (lf 860280996443275272) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175194347) (lf 127550328922200) (lf 16175194347) (lf 16175194347))) (node (node (lf 9731940491) (lf 107214597963800) (lf 8560118003799113007142) (lf 9731940491)) (node (lf 1466419) (lf 900805692213231644) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 1098955282677751820) (lf 14430134419) (lf 14430134419)) (node (lf 17248985273) (lf 9002812823478508863496) (lf 17248985273) (lf 17248985273))) (node (node (lf 12282159239) (lf 123158389325876) (lf 846777889579302968) (lf 12282159239)) (node (lf 35737953542169) (lf 1008916274136809512) (lf 35737953542169) (lf 35737953542169)) (node (lf 139103322218715) (lf 1004413778718703654) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105595) (lf 747674508521160716) (lf 2105595) (lf 2105595))) (node (node (lf 778267) (lf 1135039058432458864) (lf 990902974870536260) (lf 778267)) (node (lf 581699) (lf 8265105217603160948794) (lf 581699) (lf 581699)) (node (lf 15906709733) (lf 105015977639996) (lf 15906709733) (lf 15906709733)) (node (lf 3178789) (lf 7305649324896429572116) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4764803079) (lf 3195253) (lf 8560118002699601379364) (lf 4764803079)) (node (lf 10994736881380117200906) (lf 102258474024984) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 893021) (lf 74773166751752) (lf 893021) (lf 893021)) (node (lf 16175194345) (lf 6051162634893771505672) (lf 16175194345) (lf 16175194345))) (node (node (lf 11745222795) (lf 138551552344088) (lf 1044926379995103270) (lf 11745222795)) (node (lf 33538930286643) (lf 7084387479601361141788) (lf 33538930286643) (lf 33538930286643)) (node (lf 48934106587207) (lf 1004418175557320724) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980599019) (lf 909801896486141960) (lf 16980599019) (lf 16980599019))) (node (node (lf 6107389979) (lf 963877535123947578) (lf 1098979471933341752) (lf 6107389979)) (node (lf 138001260109995) (lf 8855337970971087274030) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827035) (lf 1062954526829281322) (lf 1827035) (lf 1827035)) (node (lf 8658067553) (lf 7305739392490930634764) (lf 8658067553) (lf 8658067553))) (node (node (lf 8191210140627507527822) (lf 7084252365015470014480) (lf 9002956972751445442630) (lf 8191210140627507527822)) (node (lf 113812943986823) (lf 8855446067257749012544) (lf 113812943986823) (lf 113812943986823)) (node (lf 15638257863) (lf 122609640030276) (lf 15638257863) (lf 15638257863)) (node (lf 3162419) (lf 8560090972305744085012) (lf 3162419) (lf 3162419)))) (node (node (node (lf 40134926016521) (lf 3473791) (lf 1062939679261229092) (lf 40134926016521)) (node (lf 1548453) (lf 131948911951896) (lf 1548453) (lf 1548453)) (node (lf 999912930287337614) (lf 1004393985764278284) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16846315699) (lf 8707529810309797806088) (lf 16846315699) (lf 16846315699))) (node (node (lf 1204243) (lf 1135014318951071772) (lf 828760192534904882) (lf 1204243)) (node (lf 33538661720085) (lf 8855364982673246896156) (lf 33538661720085) (lf 33538661720085)) (node (lf 1549287205854838808) (lf 1004406082002976804) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 114852675792889672658288700) (lf 8707854069482969071624) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51131384569869) (lf 963880282359513160) (lf 909830483788464188) (lf 51131384569869)) (node (lf 68723839311901) (lf 1008911876090232884) (lf 68723839311901) (lf 68723839311901)) (node (lf 942183) (lf 105015306551346) (lf 942183) (lf 942183)) (node (lf 3187075) (lf 9002857861673805905932) (lf 3187075) (lf 3187075))) (node (node (lf 15101075617) (lf 819734300642934800) (lf 15101075617) (lf 15101075617)) (node (lf 4899528713) (lf 9298167929425630068808) (lf 4899528713) (lf 4899528713)) (node (lf 132506789404873) (lf 1004418178912763974) (lf 132506789404873) (lf 132506789404873)) (node (lf 3506497) (lf 9002857866071852417044) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204359) (lf 3277145) (lf 6567788577942053109796) (lf 1204359)) (node (lf 25841275035655) (lf 7600959357463881646096) (lf 25841275035655) (lf 25841275035655)) (node (lf 15570903176) (lf 122607492390962) (lf 15570903176) (lf 15570903176)) (node (lf 1941613) (lf 1099000918181838922) (lf 1941613) (lf 1941613))) (node (node (lf 13624270987) (lf 1008895936393117712) (lf 765703200681836582) (lf 13624270987)) (node (lf 16040452263) (lf 1135017065582231576) (lf 16040452263) (lf 16040452263)) (node (lf 7584096329) (lf 76972190007308) (lf 7584096329) (lf 7584096329)) (node (lf 2023655) (lf 8117315064743311228936) (lf 2023655) (lf 2023655))) (node (node (lf 10182836929063844724740) (lf 963865988708352046) (lf 8707773027779420438578) (lf 10182836929063844724740)) (node (lf 9076653869361651925158) (lf 1008906378532012072) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810525) (lf 1062939679261450276) (lf 1810525) (lf 1810525)) (node (lf 9445872513900345131228) (lf 7305649320498383061004) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 121508719730829) (lf 1080981571400237142) (lf 8707854098070271393852) (lf 121508719730829)) (node (lf 1581121) (lf 8265069186607118663734) (lf 1581121) (lf 1581121)) (node (lf 8929278100447367282850) (lf 1062954527768805432) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490073) (lf 990868890010189836) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483200005) (lf 3309923) (lf 7453286336677250744356) (lf 2483200005)) (node (lf 31338833174537) (lf 9298239956233342550032) (lf 31338833174537) (lf 31338833174537)) (node (lf 761931) (lf 1004403881100640264) (lf 761931) (lf 761931)) (node (lf 16040943823) (lf 134153237332056) (lf 16040943823) (lf 16040943823))) (node (node (lf 10537279629) (lf 109955994902552) (lf 7453331373773036159014) (lf 10537279629)) (node (lf 92484965266054652776169490) (lf 1080949679992406044) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8929206034056095482002) (lf 1004392886789505044) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1153056760913526968) (lf 828737104132898824) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 31337759285257) (lf 837769597188259894) (lf 846777890921480248) (lf 31337759285257)) (node (lf 12886417590) (lf 1080977167783411752) (lf 12886417590) (lf 12886417590)) (node (lf 139103053766813) (lf 1044957720237375526) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105535) (lf 9002758782482003574796) (lf 2105535) (lf 2105535))) (node (node (lf 1319055) (lf 819734300642705424) (lf 1062964968028782660) (lf 1319055)) (node (lf 1663171) (lf 7896107289032050409536) (lf 1663171) (lf 1663171)) (node (lf 15906676901) (lf 1062954528037240892) (lf 15906676901) (lf 15906676901)) (node (lf 3309861) (lf 8707601874500905631764) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208302727) (lf 3252619) (lf 7453331372673524531236) (lf 11208302727)) (node (lf 12550758539) (lf 119852807553048) (lf 12550758539) (lf 12550758539)) (node (lf 6241689613) (lf 1044940126038065160) (lf 6241689613) (lf 6241689613)) (node (lf 1153054011731837160) (lf 630578719186059272) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 13892968591) (lf 819744752848519196) (lf 9003056034351061729318) (lf 13892968591)) (node (lf 33538661834789) (lf 9297996768450533867548) (lf 33538661834789) (lf 33538661834789)) (node (lf 118211661586583) (lf 1062930883168428052) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846315707) (lf 1062924286098440200) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698127515) (lf 1135009371618508858) (lf 7748542339243313807416) (lf 14698127515)) (node (lf 9224227824150620029082) (lf 864791188308672564) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510321753) (lf 860288695843356722) (lf 6510321753) (lf 6510321753)) (node (lf 8657838145) (lf 8117396131735627300876) (lf 8657838145) (lf 8657838145))) (node (node (lf 4362346525) (lf 8855139796094808195088) (lf 9002956974950468698186) (lf 4362346525)) (node (lf 8486466157489772093634) (lf 8043708267617806041160) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16577781959) (lf 122610311200836) (lf 16577781959) (lf 16577781959)) (node (lf 3359031) (lf 828743699860488212) (lf 3359031) (lf 3359031)))) (node (node (node (lf 79791760605869319544422404) (lf 123156241842243) (lf 891802892078989348) (lf 79791760605869319544422404)) (node (lf 1941693) (lf 963870381587218456) (lf 1941693) (lf 1941693)) (node (lf 647241) (lf 1004400582834143244) (lf 647241) (lf 647241)) (node (lf 68727329300533) (lf 6567779555349635563528) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 5570453523) (lf 102265520603176) (lf 8707691962986127622194) (lf 5570453523)) (node (lf 93089501971846011145191444) (lf 9298140883638609985564) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 104575551798932480008470554) (lf 891817740586237988) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 139105067245805) (lf 6124985642184786214924) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 85837127663781805736280076) (lf 1008916280780783688) (lf 1044938474622844988) (lf 85837127663781805736280076)) (node (lf 12685107357) (lf 963880277192015924) (lf 12685107357) (lf 12685107357)) (node (lf 106994141370981130044981282) (lf 1062954527366152242) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178761) (lf 76971720081420) (lf 3178761) (lf 3178761))) (node (node (lf 319523) (lf 927820693310439440) (lf 319523) (lf 319523)) (node (lf 5973286981) (lf 8265123242996786741326) (lf 5973286981) (lf 5973286981)) (node (lf 16175145161) (lf 1044943978019749958) (lf 16175145161) (lf 16175145161)) (node (lf 3195205) (lf 990873288056537108) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 286725) (lf 3211591) (lf 7748542319452104507412) (lf 286725)) (node (lf 1400995) (lf 1134986279256490000) (lf 1400995) (lf 1400995)) (node (lf 57729259970569) (lf 9298239990318203011150) (lf 57729259970569) (lf 57729259970569)) (node (lf 7181262891) (lf 1099000917913403462) (lf 7181262891) (lf 7181262891))) (node (node (lf 109960357789828) (lf 783715955024183312) (lf 1044925280483475492) (lf 109960357789828)) (node (lf 15906349197) (lf 900825483422728216) (lf 15906349197) (lf 15906349197)) (node (lf 7583948873) (lf 105012756250636) (lf 7583948873) (lf 7583948873)) (node (lf 1675407238955302964) (lf 738665111585325064) (lf 1675407238955302964) (lf 1675407238955302964))) (node (node (lf 12013723795) (lf 117658683621416) (lf 8560136024794692288562) (lf 12013723795)) (node (lf 65424633258023) (lf 100059182432296) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003542139091) (lf 1004413778584485924) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067049149) (lf 7305577262904345001996) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 121506572230805) (lf 1135017068199903304) (lf 7748542341442337062972) (lf 121506572230805)) (node (lf 139101174472861) (lf 1008919572671742004) (lf 139101174472861) (lf 139101174472861)) (node (lf 1876131) (lf 1004406083345154104) (lf 1876131) (lf 1876131)) (node (lf 3178765) (lf 7453376395475658784780) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597579) (lf 3490139) (lf 747687704002871332) (lf 1597579)) (node (lf 88859811120682653817520134) (lf 8043708236831480463376) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99740291233317385788735498) (lf 860264503768612872) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175177957) (lf 1062964968028889170) (lf 16175177957) (lf 16175177957))) (node (node (lf 1155085) (lf 107212852920344) (lf 7453286337776762372134) (lf 1155085)) (node (lf 1433745) (lf 1008923970718318616) (lf 1433745) (lf 1433745)) (node (lf 1728595) (lf 1044940126306500620) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 6936741458422261956616) (lf 16577781975) (lf 16577781975))) (node (node (lf 85771907383428) (lf 100066497314868) (lf 1044932977064869938) (lf 85771907383428)) (node (lf 35737953558581) (lf 963875879145439272) (lf 35737953558581) (lf 35737953558581)) (node (lf 6241869853) (lf 1004400584578973734) (lf 6241869853) (lf 6241869853)) (node (lf 9445872510601273245884) (lf 8560027917512914272268) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 8117414155484147122316) (lf 1080983768276009050) (lf 945864778902454340) (lf 8117414155484147122316)) (node (lf 11806492703664705568800) (lf 8265006138411358617658) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7047258149) (lf 122608163520572) (lf 7047258149) (lf 7047258149)) (node (lf 3490077) (lf 8707908114877520871436) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11074084997) (lf 3342697) (lf 8707664933691781955620) (lf 11074084997)) (node (lf 57727112224777) (lf 864776894657298456) (lf 57727112224777) (lf 57727112224777)) (node (lf 5033730061) (lf 122604673859592) (lf 5033730061) (lf 5033730061)) (node (lf 8855513644349823500462) (lf 1098999268176199772) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5301723147) (lf 117658683621400) (lf 909818389160558630) (lf 5301723147)) (node (lf 133603213631667) (lf 864776894657495068) (lf 133603213631667) (lf 133603213631667)) (node (lf 16376365266) (lf 860290892853379092) (lf 16376365266) (lf 16376365266)) (node (lf 2056315) (lf 7453331357280361742344) (lf 2056315) (lf 2056315))) (node (node (lf 84628054252200188107210772) (lf 1008906383028650038) (lf 891813885987291192) (lf 84628054252200188107210772)) (node (lf 94905178124558541550665754) (lf 1135026961187029032) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1135030266232520860) (lf 846770194809847850) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2023663) (lf 6936777489418304241676) (lf 2023663) (lf 2023663))) (node (node (lf 1564827) (lf 981863889643962384) (lf 1044956066809086020) (lf 1564827)) (node (lf 47834057990151) (lf 7896134310629814681664) (lf 47834057990151) (lf 47834057990151)) (node (lf 7047274535) (lf 108858027065412) (lf 7047274535) (lf 7047274535)) (node (lf 3244331) (lf 8707610881700160389140) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13355901063) (lf 3391869) (lf 9002857874867945439268) (lf 13355901063)) (node (lf 1548459) (lf 100059182432280) (lf 1548459) (lf 1548459)) (node (lf 61028197556295) (lf 860268902083624972) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577896691) (lf 8707493781512778776584) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731956877) (lf 963877533110681628) (lf 8560136020396645777450) (lf 9731956877)) (node (lf 64324987412501) (lf 7896107269240841109532) (lf 64324987412501) (lf 64324987412501)) (node (lf 1108007568553853078) (lf 860280998322323492) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2072701) (lf 909801897425715208) (lf 2072701) (lf 2072701))) (node (node (lf 14698373275) (lf 981890282822516800) (lf 1098979471933505592) (lf 14698373275)) (node (lf 35738222026781) (lf 900822184887795764) (lf 35738222026781) (lf 35738222026781)) (node (lf 1153045214564941984) (lf 97862910771250) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105585) (lf 7305757406889440149516) (lf 2105585) (lf 2105585))) (node (node (lf 6509830161) (lf 927820693310341136) (lf 1062970465587003480) (lf 6509830161)) (node (lf 1646665) (lf 8265105225299742343240) (lf 1646665) (lf 1646665)) (node (lf 62129454243881) (lf 129749620613188) (lf 62129454243881) (lf 62129454243881)) (node (lf 3440955) (lf 8560117993903508357140) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211601) (lf 945837291514511380) (lf 77978150488493595035746308)) (node (lf 10773348927599102173218) (lf 7379535378184181071888) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 57730333745161) (lf 8855446079352376918102) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906726059) (lf 1004423676739420234) (lf 15906726059) (lf 15906726059))) (node (node (lf 2885787659) (lf 864780748316999696) (lf 8707854084876131860516) (lf 2885787659)) (node (lf 61026049810447) (lf 1080969471201902616) (lf 61026049810447) (lf 61026049810447)) (node (lf 7583948817) (lf 1004411577950584844) (lf 7583948817) (lf 7583948817)) (node (lf 16980549861) (lf 9002749773083725561864) (lf 16980549861) (lf 16980549861))) (node (node (lf 14161436819) (lf 131952334995496) (lf 945853783786160178) (lf 14161436819)) (node (lf 101717107957927) (lf 113254932578344) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003407855819) (lf 105014367027236) (lf 138003407855819) (lf 138003407855819)) (node (lf 141304224653533) (lf 8707529812508821061644) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 103914654638229) (lf 1008919577168183374) (lf 9002920938456868274236) (lf 103914654638229)) (node (lf 516155) (lf 1080981565829988404) (lf 516155) (lf 516155)) (node (lf 1892515) (lf 1004411580903374904) (lf 1892515) (lf 1892515)) (node (lf 3490065) (lf 909804096448970764) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1089541) (lf 3408225) (lf 9002758795676143108132) (lf 1089541)) (node (lf 1035927981531652258) (lf 8043744265628499492880) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 129207314768011) (lf 738665112055087112) (lf 129207314768011) (lf 129207314768011)) (node (lf 7584210991) (lf 120952655151192) (lf 7584210991) (lf 7584210991))) (node (node (lf 1946263557) (lf 10939170840) (lf 9002812839971183280166) (lf 1946263557)) (node (lf 1974465) (lf 85765396955164) (lf 1974465) (lf 1974465)) (node (lf 12470512453668770955282) (lf 1062926485121916940) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577896633) (lf 7305712368694143107080) (lf 16577896633) (lf 16577896633))) (node (node (lf 5838921751) (lf 117660831105076) (lf 9003001997752602951730) (lf 5838921751)) (node (lf 35737953558553) (lf 927851479636181032) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725987057693) (lf 91265841004582) (lf 68725987057693) (lf 68725987057693)) (node (lf 1007711) (lf 6567788564747913576460) (lf 1007711) (lf 1007711))) (node (node (lf 778273) (lf 1080987068958376032) (lf 1098987168514752580) (lf 778273)) (node (lf 17248559289) (lf 8265042167208377647162) (lf 17248559289) (lf 17248559289)) (node (lf 7852564549) (lf 1004413780195098684) (lf 7852564549) (lf 7852564549)) (node (lf 3440927) (lf 6789140490831622602772) (lf 3440927) (lf 3440927)))) (node (node (node (lf 738671712145571973) (lf 3482023) (lf 7305739405685070168100) (lf 738671712145571973)) (node (lf 58827831894059) (lf 1134992876326060056) (lf 58827831894059) (lf 58827831894059)) (node (lf 761925) (lf 909801897895477256) (lf 761925) (lf 761925)) (node (lf 13577380161132323242088) (lf 1099008059235991647) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9731956875) (lf 123158389325848) (lf 1062940778772856870) (lf 9731956875)) (node (lf 1089971177395601554) (lf 1080949679992504348) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 134155184259220) (lf 122605479165972) (lf 134155184259220) (lf 134155184259220)) (node (lf 8389615675) (lf 8707709954294892953608) (lf 8389615675) (lf 8389615675))) (node (node (lf 1946378251) (lf 900822190994817082) (lf 990893079265837112) (lf 1946378251)) (node (lf 138001394393267) (lf 837765192095268910) (lf 138001394393267) (lf 138001394393267)) (node (lf 778327) (lf 891817740988891178) (lf 778327) (lf 778327)) (node (lf 1958079) (lf 9002812825677532119052) (lf 1958079) (lf 1958079))) (node (node (lf 1826967) (lf 702640709391581200) (lf 1099008059235991620) (lf 1826967)) (node (lf 98531217821732469624815622) (lf 8043744292016778559552) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108203214782563847118569510) (lf 115454224400447) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3457327) (lf 7305712375291212873748) (lf 3457327) (lf 3457327)))) (node (node (node (lf 22541666164743) (lf 3359103) (lf 90165859614756) (lf 22541666164743)) (node (lf 11476967565) (lf 113254932578328) (lf 11476967565) (lf 11476967565)) (node (lf 131405532717199) (lf 738667311078342668) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577880275) (lf 6567707497755597504520) (lf 16577880275) (lf 16577880275))) (node (node (lf 10805715085) (lf 1008913529384468508) (lf 1062942977796276266) (lf 10805715085)) (node (lf 31339638464533) (lf 9298059818845317169180) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106505241) (lf 860288694903832612) (lf 48934106505241) (lf 48934106505241)) (node (lf 68727329366077) (lf 1044909887320686600) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 33537050976269) (lf 1080971125838446656) (lf 9003056044246666379320) (lf 33537050976269)) (node (lf 68723570860061) (lf 1135009369000722484) (lf 68723570860061) (lf 68723570860061)) (node (lf 942181) (lf 1004413779524010034) (lf 942181) (lf 942181)) (node (lf 17248952513) (lf 8117414146134136815628) (lf 17248952513) (lf 17248952513))) (node (node (lf 15100813469) (lf 1134986279256391696) (lf 9003074078436385194076) (lf 15100813469)) (node (lf 40136939708425) (lf 8855419050058031251528) (lf 40136939708425) (lf 40136939708425)) (node (lf 108807456308923179341512744) (lf 134155384815684) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3408193) (lf 846758099712180244) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1335429) (lf 3342675) (lf 8707908119275567382548) (lf 1335429)) (node (lf 125355399856260) (lf 8265006115321614434320) (lf 125355399856260) (lf 125355399856260)) (node (lf 127556839325832) (lf 9298240000213807661152) (lf 127556839325832) (lf 127556839325832)) (node (lf 16846250155) (lf 1062960575552520266) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476770955) (lf 963859940119330832) (lf 9003074047650059616292) (lf 11476770955)) (node (lf 11745452199) (lf 981894675969933336) (lf 11745452199) (lf 11745452199)) (node (lf 925793) (lf 945832893937762316) (lf 925793) (lf 925793)) (node (lf 7986798647) (lf 6936723444023752441864) (lf 7986798647) (lf 7986798647))) (node (node (lf 29139004465157) (lf 819750800632234030) (lf 7748524321546269409330) (lf 29139004465157)) (node (lf 135802102669479) (lf 837769590141796392) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029675162) (lf 1044940127917113380) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139104664527037) (lf 6789140486433576091660) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 103914386137229) (lf 1008923975214694486) (lf 1062952873400926268) (lf 103914386137229)) (node (lf 1564859) (lf 1135039055815114804) (lf 1564859) (lf 1564859)) (node (lf 1990851) (lf 105015709204536) (lf 1990851) (lf 1990851)) (node (lf 3293461) (lf 9002920912068589207564) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1409392645) (lf 3162467) (lf 6936777502612443775012) (lf 1409392645)) (node (lf 31338833174565) (lf 8855419019271705673744) (lf 31338833174565) (lf 31338833174565)) (node (lf 1053962173196812426) (lf 860285394489851912) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175194343) (lf 129755190755416) (lf 16175194343) (lf 16175194343))) (node (node (lf 10537246859) (lf 102265520603160) (lf 8707691956389057855526) (lf 10537246859)) (node (lf 32439284441139) (lf 963856087935942684) (lf 32439284441139) (lf 32439284441139)) (node (lf 16309248211) (lf 1099000914021089292) (lf 16309248211) (lf 16309248211)) (node (lf 16443580601) (lf 6936804508817045258248) (lf 16443580601) (lf 16443580601))) (node (node (lf 14429642887) (lf 131952334995508) (lf 7305757431078695960632) (lf 14429642887)) (node (lf 31339638497305) (lf 1080973869248479272) (lf 31339638497305) (lf 31339638497305)) (node (lf 123709890977949) (lf 1004418176765280294) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105591) (lf 7453232280287582666764) (lf 2105591) (lf 2105591))) (node (node (lf 86441664369572614215221262) (lf 702640708586242064) (lf 1044946171204288580) (lf 86441664369572614215221262)) (node (lf 614467) (lf 9298122885732774887482) (lf 614467) (lf 614467)) (node (lf 16443580645) (lf 122608163684412) (lf 16443580645) (lf 16443580645)) (node (lf 3195173) (lf 7748371182666264117268) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4765048839) (lf 3277173) (lf 8707691955289546227748) (lf 4765048839)) (node (lf 12550791339) (lf 105557411561496) (lf 12550791339) (lf 12550791339)) (node (lf 761869) (lf 122604674023432) (lf 761869) (lf 761869)) (node (lf 16175177961) (lf 6124949611188743929864) (lf 16175177961) (lf 16175177961))) (node (node (lf 13892706443) (lf 89620666974236) (lf 1062940778773020710) (lf 13892706443)) (node (lf 31339638579237) (lf 7379535384781250838556) (lf 31339638579237) (lf 31339638579237)) (node (lf 65426915254343) (lf 81370236518420) (lf 65426915254343) (lf 65426915254343)) (node (lf 16980599003) (lf 74772696825864) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537361555) (lf 1008908582051905594) (lf 7453376419664914595896) (lf 10537361555)) (node (lf 138001260109979) (lf 8265123225404600696878) (lf 138001260109979) (lf 138001260109979)) (node (lf 1827031) (lf 1062972119015325738) (lf 1827031) (lf 1827031)) (node (lf 8658067521) (lf 7453313345080875483148) (lf 8658067521) (lf 8658067521))) (node (node (lf 1318945) (lf 7379400270195359711248) (lf 1044943972181147718) (lf 1318945)) (node (lf 127008023060679) (lf 9298167925027583557696) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257831) (lf 6376063044) (lf 15638257831) (lf 15638257831)) (node (lf 3227955) (lf 8707664924895688933396) (lf 3227955) (lf 3227955)))) (node (node (node (lf 40134926082057) (lf 3506559) (lf 1098968476817063972) (lf 40134926082057)) (node (lf 1351821) (lf 138546787024920) (lf 1351821) (lf 1351821)) (node (lf 1071978770998050958) (lf 860280996711710732) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16309182643) (lf 9002677715489687502856) (lf 16309182643) (lf 16309182643))) (node (node (lf 3422724115) (lf 95668450738216) (lf 7453313365971596410930) (lf 3422724115)) (node (lf 64325524299813) (lf 8043744272225569259548) (lf 64325524299813) (lf 64325524299813)) (node (lf 1549291054346862616) (lf 105014366863396) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 114852675792889672121417788) (lf 8707908112678497615880) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85835946946058649289785356) (lf 963880284506996808) (lf 945859281344299068) (lf 85835946946058649289785356)) (node (lf 68723570810909) (lf 1080969471201902644) (lf 68723570810909) (lf 68723570810909)) (node (lf 843843) (lf 122607492595762) (lf 843843) (lf 843843)) (node (lf 3219847) (lf 891789696731480076) (lf 3219847) (lf 3219847))) (node (node (lf 1008911880453062800) (lf 837748699420852240) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 57730333745223) (lf 9298239987019668127816) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638257865) (lf 108858027212870) (lf 15638257865) (lf 15638257865)) (node (lf 3522881) (lf 891794094777991188) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335431) (lf 3293529) (lf 6789149506826970382372) (lf 1335431)) (node (lf 56628003282983) (lf 8043681215233716191248) (lf 56628003282983) (lf 56628003282983)) (node (lf 1663051) (lf 12818571332) (lf 1663051) (lf 1663051)) (node (lf 8389533805) (lf 115461539430482) (lf 8389533805) (lf 8389533805))) (node (node (lf 11476885643) (lf 1008913528579162128) (lf 7453250308979743342630) (lf 11476885643)) (node (lf 16040452239) (lf 963883575726948376) (lf 16040452239) (lf 16040452239)) (node (lf 6510157841) (lf 122604942458892) (lf 6510157841) (lf 6510157841)) (node (lf 2023639) (lf 8560036922513145774088) (lf 2023639) (lf 2023639))) (node (node (lf 10182836931262867980292) (lf 981880387217866798) (lf 9002920932959310135346) (lf 10182836931262867980292)) (node (lf 9076653869361651925142) (lf 864793387331960872) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321755) (lf 1062972118612672548) (lf 6510321755) (lf 6510321755)) (node (lf 9445872513900345131196) (lf 7453223273088327909388) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 6936696433977169445004) (lf 1135024764781297750) (lf 9003002003250161090620) (lf 6936696433977169445004)) (node (lf 11806208975238779568160) (lf 8265105215404137693238) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1876069) (lf 1062972119954849848) (lf 1876069) (lf 1876069)) (node (lf 3375389) (lf 1044912086343942156) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630683653) (lf 3342691) (lf 7748434241857140441124) (lf 4630683653)) (node (lf 57728185999399) (lf 85764591550488) (lf 57728185999399) (lf 57728185999399)) (node (lf 893003) (lf 860290892048072712) (lf 893003) (lf 893003)) (node (lf 16040943791) (lf 134155384815704) (lf 16040943791) (lf 16040943791))) (node (node (lf 10537246853) (lf 109962102112280) (lf 8117414160427787976742) (lf 10537246853)) (node (lf 92487031319406406334308386) (lf 1134992876326158364) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 16443482323) (lf 1004393986301149204) (lf 16443482323) (lf 16443482323)) (node (lf 140753999134904) (lf 8560117987306438590472) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 48929945329673) (lf 864791194952532022) (lf 8117414170323392626744) (lf 48929945329673)) (node (lf 1531963) (lf 1008923970718318632) (lf 1531963) (lf 1531963)) (node (lf 16980386013) (lf 1062954526560845862) (lf 16980386013) (lf 16980386013)) (node (lf 2056439) (lf 6936741460621285212172) (lf 2056439) (lf 2056439))) (node (node (lf 1564833) (lf 864770297587499024) (lf 1098993765584617540) (lf 1564833)) (node (lf 1728707) (lf 8043681241621995257920) (lf 1728707) (lf 1728707)) (node (lf 16443547813) (lf 1062972120223285308) (lf 16443547813) (lf 16443547813)) (node (lf 3326245) (lf 9002749779680795328532) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355786375) (lf 3449251) (lf 846766895805202468) (lf 13355786375)) (node (lf 15772115115) (lf 123151745089560) (lf 15772115115) (lf 15772115115)) (node (lf 7315431437) (lf 1062954524547579912) (lf 7315431437) (lf 7315431437)) (node (lf 1990771) (lf 7453115184498247565320) (lf 1990771) (lf 1990771))) (node (node (lf 7600842263877932630150) (lf 837759151358033948) (lf 6936777505910978658346) (lf 7600842263877932630150)) (node (lf 33538661834773) (lf 7379562406379015110684) (lf 33538661834773) (lf 33538661834773)) (node (lf 135804116066455) (lf 1062972117538930708) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846250203) (lf 1098953083654275080) (lf 16846250203) (lf 16846250203))) (node (node (lf 12550627475) (lf 900825489529700416) (lf 8707773031077955321912) (lf 12550627475)) (node (lf 9224227824150619963546) (lf 1008906378532012084) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 106390194929471084095537184) (lf 1004403883919212594) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2105597) (lf 8560117989505461846028) (lf 2105597) (lf 2105597))) (node (node (lf 6509830173) (lf 9297861653864642740240) (lf 1062960569982320714) (lf 6509830173)) (node (lf 7896134315035445444742) (lf 8265069196502723313736) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16577781927) (lf 127556167467076) (lf 16577781927) (lf 16577781927)) (node (lf 3424567) (lf 7305739396888977145876) (lf 3424567) (lf 3424567)))) (node (node (node (lf 110510650499207) (lf 89619861536784) (lf 7748542328248197529636) (lf 110510650499207)) (node (lf 1941645) (lf 1080963973643681816) (lf 1941645) (lf 1941645)) (node (lf 794703) (lf 860288693293219852) (lf 794703) (lf 794703)) (node (lf 1675407238955417700) (lf 6789140484234552836104) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 10134659219) (lf 105564055535656) (lf 9002839868166017318962) (lf 10134659219)) (node (lf 93091568025198314593337364) (lf 8855446047466539712540) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 104576584825608357357961242) (lf 891802892548751396) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067245789) (lf 6567707499954620760076) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 85837127663780156267462668) (lf 1080973869248479267) (lf 1062952873400762428) (lf 85837127663780156267462668)) (node (lf 16980091067) (lf 1008916274136809524) (lf 16980091067) (lf 16980091067)) (node (lf 1892581) (lf 1062972119552196658) (lf 1892581) (lf 1892581)) (node (lf 3211529) (lf 990868890010025996) (lf 3211529) (lf 3211529))) (node (node (lf 352291) (lf 963849490866274320) (lf 352291) (lf 352291)) (node (lf 7047028805) (lf 8855419053356566134862) (lf 7047028805) (lf 7047028805)) (node (lf 1080992019110461640) (lf 1044943972181205062) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3260741) (lf 1044916484390289428) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 90119) (lf 3260743) (lf 909808494495481876) (lf 90119)) (node (lf 1466531) (lf 8264961079325340647440) (lf 1466531) (lf 1466531)) (node (lf 7047159881) (lf 8265123247394833252438) (lf 7047159881) (lf 7047159881)) (node (lf 16040960235) (lf 111063492919370) (lf 16040960235) (lf 16040960235))) (node (node (lf 109960827576454) (lf 89619861766160) (lf 1062939679261392932) (lf 109960827576454)) (node (lf 1062952877562298508) (lf 927847081589604376) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 5302198289) (lf 76972189843468) (lf 5302198289) (lf 5302198289)) (node (lf 16980549875) (lf 8117306057544056471560) (lf 16980549875) (lf 16980549875))) (node (node (lf 14161207443) (lf 117660831105064) (lf 8707709977384637136946) (lf 14161207443)) (node (lf 65424633258007) (lf 102258474123304) (lf 65424633258007) (lf 65424633258007)) (node (lf 121510733439131) (lf 945860936114782244) (lf 121510733439131) (lf 121510733439131)) (node (lf 141304224719085) (lf 7453151215494289850380) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 121506572230797) (lf 1135017070347386952) (lf 909830484728037436) (lf 121506572230797)) (node (lf 16980091037) (lf 1080977167783411764) (lf 16980091037) (lf 16980091037)) (node (lf 1925351) (lf 105015709040696) (lf 1925351) (lf 1925351)) (node (lf 3244301) (lf 8707754992490189996044) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335443) (lf 3539291) (lf 8117315080136474017828) (lf 1335443)) (node (lf 100617059360903) (lf 8265069165716397735952) (lf 100617059360903) (lf 100617059360903)) (node (lf 129207314800843) (lf 1004379691844468744) (lf 129207314800843) (lf 129207314800843)) (node (lf 16980517101) (lf 1062972121699680338) (lf 16980517101) (lf 16980517101))) (node (node (lf 1140957195) (lf 10939072536) (lf 801731999043043366) (lf 1140957195)) (node (lf 1974447) (lf 1135024762163740696) (lf 1974447) (lf 1974447)) (node (lf 50033618214931) (lf 1044912086343999500) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577781943) (lf 8707628889501600137224) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237015) (lf 102265520603188) (lf 1062947375842787378) (lf 1237015)) (node (lf 31339772813353) (lf 1008911876090232872) (lf 31339772813353) (lf 31339772813353)) (node (lf 68725718605853) (lf 1004403883113906214) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056891) (lf 8707601870102859120652) (lf 1056891) (lf 1056891))) (node (node (lf 8117414157133615890572) (lf 1135026963804553306) (lf 108857557303364) (lf 8117414157133615890572)) (node (lf 12953559225) (lf 8855301948771138011194) (lf 12953559225) (lf 12953559225)) (node (lf 7852630117) (lf 891817742196850748) (lf 7852630117) (lf 7852630117)) (node (lf 3522845) (lf 9003074034455920082956) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10000375941) (lf 3244397) (lf 9002812838871671652388) (lf 10000375941)) (node (lf 57728185999369) (lf 900805692213133336) (lf 57728185999369) (lf 57728185999369)) (node (lf 7315628107) (lf 891817738707189768) (lf 7315628107) (lf 7315628107)) (node (lf 1974385) (lf 1062977068226936936) (lf 1974385) (lf 1974385))) (node (node (lf 3154239495) (lf 117660831105048) (lf 91265371242534) (lf 3154239495)) (node (lf 133603213598867) (lf 900805692213329948) (lf 133603213598867) (lf 133603213598867)) (node (lf 14765670548) (lf 1004406080929234964) (lf 14765670548) (lf 14765670548)) (node (lf 8389615731) (lf 846751502642413576) (lf 8389615731) (lf 8389615731))) (node (node (lf 84628054252200188107210760) (lf 1080963977066709046) (lf 909828284765208632) (lf 84628054252200188107210760)) (node (lf 94905178124558541550600218) (lf 1080987063388209192) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1826911) (lf 1004406082405629994) (lf 1826911) (lf 1826911)) (node (lf 2023647) (lf 801717704049704972) (lf 2023647) (lf 2023647))) (node (node (lf 1826971) (lf 1008885487810838544) (lf 1062970465587003460) (lf 1826971)) (node (lf 98531217821735768226848834) (lf 8043708263219759530048) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7449927751) (lf 122608834625604) (lf 7449927751) (lf 7449927751)) (node (lf 3260715) (lf 6789203541226405904404) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13356032135) (lf 3416479) (lf 891802890871013412) (lf 13356032135)) (node (lf 1400973) (lf 102258474123288) (lf 1400973) (lf 1400973)) (node (lf 43435743043599) (lf 666609717040283660) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846332147) (lf 9002641686692668473352) (lf 16846332147) (lf 16846332147))) (node (node (lf 9731956873) (lf 981874339434151964) (lf 9002857878166480322602) (lf 9731956873)) (node (lf 33538930286629) (lf 8043681221830785957916) (lf 33538930286629) (lf 33538930286629)) (node (lf 9076798001593970114710) (lf 1004396186398179364) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727732084845) (lf 8707773004689676255240) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 8043618171440365453450) (lf 1008911880586788928) (lf 8707854095871248138296) (lf 8043618171440365453450)) (node (lf 68723839311931) (lf 963872580610506804) (lf 68723839311931) (lf 68723839311931)) (node (lf 140752589668512) (lf 122607492431922) (lf 140752589668512) (lf 140752589668512)) (node (lf 2105569) (lf 7453331359479384997900) (lf 2105569) (lf 2105569))) (node (node (lf 6510092321) (lf 981863889644093456) (lf 1062977062656868440) (lf 6510092321)) (node (lf 4899528773) (lf 8855401035659521736776) (lf 4899528773) (lf 4899528773)) (node (lf 62129453998121) (lf 129757338239044) (lf 62129453998121) (lf 62129453998121)) (node (lf 3506491) (lf 8707691946493453205524) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1106053) (lf 3162451) (lf 990873288056700948) (lf 1106053)) (node (lf 10773348921001831055364) (lf 9297996761853464100880) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 128106595147913) (lf 9298167937122211463254) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943819) (lf 1044946177043005514) (lf 16040943819) (lf 16040943819))) (node (node (lf 5033271307) (lf 878307490117713936) (lf 9003001990056021557284) (lf 5033271307)) (node (lf 11142112669538808283150) (lf 1135012667535654936) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 794697) (lf 909832137485139980) (lf 794697) (lf 794697)) (node (lf 2072821) (lf 6272640657369000624136) (lf 2072821) (lf 2072821))) (node (node (lf 1220629) (lf 138549404860456) (lf 1062947375842623538) (lf 1220629)) (node (lf 101717107957911) (lf 123151745187880) (lf 101717107957911) (lf 101717107957911)) (node (lf 120410684874907) (lf 122606553071652) (lf 120410684874907) (lf 120410684874907)) (node (lf 141304224653501) (lf 9002677717688710758412) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 121506840682645) (lf 1008919579315667022) (lf 8707809062073997606972) (lf 121506840682645)) (node (lf 516151) (lf 1080983764853276724) (lf 516151) (lf 516151)) (node (lf 1990891) (lf 909832140437930040) (lf 1990891) (lf 1990891)) (node (lf 3178773) (lf 8117477196528920117260) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1409359877) (lf 3440993) (lf 6936741473815424745508) (lf 1409359877)) (node (lf 1035923583015338118) (lf 8265105194513416765456) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1053962173398212802) (lf 1004392885984198664) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7449927727) (lf 122610311200856) (lf 7449927727) (lf 7449927727))) (node (node (lf 9887580933094851559428) (lf 13086654488) (lf 6936804525309719674918) (lf 9887580933094851559428)) (node (lf 1974417) (lf 837755296490520604) (lf 1974417) (lf 1974417)) (node (lf 14698602707) (lf 1062972117002059788) (lf 14698602707) (lf 14698602707)) (node (lf 16577798329) (lf 7748434226463977652232) (lf 16577798329) (lf 16577798329))) (node (node (lf 12282159251) (lf 119859854393396) (lf 9003056040948131495986) (lf 12282159251)) (node (lf 31339772715033) (lf 963880277192015912) (lf 31339772715033) (lf 31339772715033)) (node (lf 8389369885) (lf 122606687125542) (lf 8389369885) (lf 8389369885)) (node (lf 909407) (lf 6789149493632830849036) (lf 909407) (lf 909407))) (node (node (lf 221207) (lf 1135030262339436640) (lf 945866977925742660) (lf 221207)) (node (lf 9445602264933595545760) (lf 9298059835337991585850) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7852564517) (lf 945859282216828988) (lf 7852564517) (lf 7852564517)) (node (lf 3490079) (lf 6936714443421567451156) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1105927) (lf 3539313) (lf 828752497295687716) (lf 1105927)) (node (lf 10994736881380318601250) (lf 3489988632) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 892997) (lf 945860934235734024) (lf 892997) (lf 892997)) (node (lf 132507192107241) (lf 1099008066416705644) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9731956871) (lf 131952334995480) (lf 1098969576328691750) (lf 9731956871)) (node (lf 1089973376418857106) (lf 1134992876326256668) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 16376365204) (lf 1004411578487455764) (lf 16376365204) (lf 16376365204)) (node (lf 8255135803) (lf 9002857859474782650376) (lf 8255135803) (lf 8255135803))) (node (node (lf 3959660571) (lf 900827140340645946) (lf 1044936275599589432) (lf 3959660571)) (node (lf 138001394393243) (lf 864786790262145070) (lf 138001394393243) (lf 138001394393243)) (node (lf 778319) (lf 1004411579963850794) (lf 778319) (lf 778319)) (node (lf 9445859000902036996286) (lf 6936804511016068513804) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1564815) (lf 702640710196887568) (lf 8707773038774536716358) (lf 1564815)) (node (lf 118211393167559) (lf 8265105220901695832128) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040927463) (lf 115461539381316) (lf 16040927463) (lf 16040927463)) (node (lf 3506479) (lf 7748434233061047418900) (lf 3506479) (lf 3506479)))) (node (node (node (lf 22541666230281) (lf 3383707) (lf 990882084149559332) (lf 22541666230281)) (node (lf 15906349227) (lf 117653515960344) (lf 15906349227) (lf 15906349227)) (node (lf 131405532684431) (lf 1004392886252634124) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577880243) (lf 666607516205088776) (lf 16577880243) (lf 16577880243))) (node (node (lf 10805715081) (lf 1080953531236483100) (lf 9003074050948594499626) (lf 10805715081)) (node (lf 64325255864357) (lf 8043708243428550230044) (lf 64325255864357) (lf 64325255864357)) (node (lf 53332287234073) (lf 1004403882979688484) (lf 53332287234073) (lf 53332287234073)) (node (lf 68727329235005) (lf 1062924286098604040) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 51129237020685) (lf 1135012670153392192) (lf 9003074058645175894072) (lf 51129237020685)) (node (lf 35738221977629) (lf 900825483422728244) (lf 35738221977629) (lf 35738221977629)) (node (lf 827427) (lf 945860937054306354) (lf 827427) (lf 827427)) (node (lf 17248821441) (lf 8560136003903971360780) (lf 17248821441) (lf 17248821441))) (node (node (lf 12953329809) (lf 8264925050528321617936) (lf 12953329809) (lf 12953329809)) (node (lf 5973286983) (lf 9298140907827865796680) (lf 5973286983) (lf 5973286983)) (node (lf 13282128667113555558440) (lf 909835989198389318) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3440961) (lf 8560136008302017871892) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1597573) (lf 3178841) (lf 9003056024455457079316) (lf 1597573)) (node (lf 1368103) (lf 8855301925681393827856) (lf 1368103) (lf 1368103)) (node (lf 127556839325832) (lf 105014367084580) (lf 127556839325832) (lf 127556839325832)) (node (lf 15772246187) (lf 1062960569982378058) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624254603) (lf 963877532305375248) (lf 6567806593440074252326) (lf 13624254603)) (node (lf 16040452267) (lf 1008916274136809496) (lf 16040452267) (lf 16040452267)) (node (lf 794641) (lf 1004418175020449804) (lf 794641) (lf 794641)) (node (lf 7986667575) (lf 747672309497905160) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182728842672787832836) (lf 837765199141748782) (lf 8560181060790966075442) (lf 10182728842672787832836)) (node (lf 100617327796375) (lf 864791188308672552) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029609626) (lf 1044925280483532836) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139104664395965) (lf 6936714439023520940044) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 121506572181645) (lf 1008923977362178134) (lf 1098981670956761148) (lf 121506572181645)) (node (lf 1564855) (lf 7379562420672666271798) (lf 1564855) (lf 1564855)) (node (lf 1990819) (lf 122607895248952) (lf 1990819) (lf 1990819)) (node (lf 3326229) (lf 8707809035685718540300) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2483134469) (lf 3195235) (lf 801730898189238308) (lf 2483134469)) (node (lf 22542605918217) (lf 8855446040869469945872) (lf 22542605918217) (lf 22542605918217)) (node (lf 8634058124478159274122) (lf 1004400582565707784) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194319) (lf 129749620613208) (lf 16175194319) (lf 16175194319))) (node (node (lf 86321394720901) (lf 107214866432024) (lf 9002839861568947552294) (lf 86321394720901)) (node (lf 32439284424723) (lf 981870486713860124) (lf 32439284424723) (lf 32439284424723)) (node (lf 14698569875) (lf 860277698713649172) (lf 14698569875) (lf 14698569875)) (node (lf 17248886969) (lf 828737102790721544) (lf 17248886969) (lf 17248886969))) (node (node (lf 14429905047) (lf 138549404860468) (lf 7453331383668640809016) (lf 14429905047)) (node (lf 35737953443865) (lf 1135017065582231592) (lf 35737953443865) (lf 35737953443865)) (node (lf 16980353243) (lf 122606687289382) (lf 16980353243) (lf 16980353243)) (node (lf 2105583) (lf 8560036924712169029644) (lf 2105583) (lf 2105583))) (node (node (lf 1319067) (lf 79167521751056) (lf 1062960569982206020) (lf 1319067)) (node (lf 680003) (lf 9298167921729048674362) (lf 680003) (lf 680003)) (node (lf 15638241445) (lf 990895278490615868) (lf 15638241445) (lf 15638241445)) (node (lf 3227941) (lf 738671708655091732) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9597689991) (lf 3309941) (lf 9002839860469435924516) (lf 9597689991)) (node (lf 11745452171) (lf 109955994943512) (lf 11745452171) (lf 11745452171)) (node (lf 892941) (lf 990896930509520904) (lf 892941) (lf 892941)) (node (lf 17248952557) (lf 6789032397843495747592) (lf 17248952557) (lf 17248952557))) (node (node (lf 11745222791) (lf 783715955829489692) (lf 8560280133385698639910) (lf 11745222791)) (node (lf 31339638579221) (lf 8264979100320919928860) (lf 31339638579221) (lf 31339638579221)) (node (lf 48934106488855) (lf 122605479329812) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980598971) (lf 990866690986770440) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537361547) (lf 1008913531397734458) (lf 891813887195267128) (lf 10537361547)) (node (lf 7010609527555859234970) (lf 8855446057362144362542) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827023) (lf 1098983323848310826) (lf 1827023) (lf 1827023)) (node (lf 8657969249) (lf 7748461250260765179916) (lf 8657969249) (lf 8657969249))) (node (node (lf 2214830105) (lf 7600761199080276983824) (lf 1062958370959065158) (lf 2214830105)) (node (lf 127008023109831) (lf 9298239982621621616704) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911047) (lf 14965997636) (lf 16040911047) (lf 16040911047)) (node (lf 3277107) (lf 9002812830075578630164) (lf 3277107) (lf 3277107)))) (node (node (node (lf 79791760533807327459983364) (lf 3539327) (lf 7453376408669798318116) (lf 79791760533807327459983364)) (node (lf 1941669) (lf 864791188308672536) (lf 1941669) (lf 1941669)) (node (lf 1071978770998018190) (lf 1004396184787566604) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 9224480056519836713138) (lf 6125057697579801018376) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5570207763) (lf 10939170856) (lf 8117396152626348228658) (lf 5570207763)) (node (lf 64325524299797) (lf 8265105201110486532124) (lf 64325524299797) (lf 64325524299797)) (node (lf 1794139) (lf 90166329376804) (lf 1794139) (lf 1794139)) (node (lf 114852565098911132447113276) (lf 9003056017858387312648) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 85837127537679366701088780) (lf 981894683016511560) (lf 103359999148092) (lf 85837127537679366701088780)) (node (lf 12953559227) (lf 1135012667535654964) (lf 12953559227) (lf 12953559227)) (node (lf 843811) (lf 990896933328093234) (lf 843811) (lf 843811)) (node (lf 3285391) (lf 909804095509397516) (lf 3285391) (lf 3285391))) (node (node (lf 1335331) (lf 864770297587728400) (lf 1335331) (lf 1335331)) (node (lf 48933166964745) (lf 8265105228598277226574) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175145189) (lf 122608834773062) (lf 16175145189) (lf 16175145189)) (node (lf 3547567) (lf 909808493555908628) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597575) (lf 3342681) (lf 6936723459416915230756) (lf 1597575)) (node (lf 30239724199943) (lf 8265042144118633463824) (lf 30239724199943) (lf 30239724199943)) (node (lf 6107553867) (lf 122609640030271) (lf 6107553867) (lf 6107553867)) (node (lf 13429788193594314408036) (lf 122609640079442) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13624369291) (lf 1080953530431176720) (lf 8707628905994274553894) (lf 13624369291)) (node (lf 96218744414351) (lf 1008919572671741976) (lf 96218744414351) (lf 96218744414351)) (node (lf 7583899665) (lf 990896930777956364) (lf 7583899665) (lf 7583899665)) (node (lf 2023607) (lf 8707610875103090622472) (lf 2023607) (lf 2023607))) (node (node (lf 10182836931263069331460) (lf 1008901984982138926) (lf 8560235103986494619698) (lf 10182836931263069331460)) (node (lf 9076653869361651826838) (lf 900822184887795752) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725987057755) (lf 1098983323445657636) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445872513900345000124) (lf 7748371178268217606156) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8117288054694580748428) (lf 1135024766928781398) (lf 8707908141265799938108) (lf 8117288054694580748428)) (node (lf 11806492703664705601592) (lf 8265123229802647207990) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7315726437) (lf 1099000916973879352) (lf 7315726437) (lf 7315726437)) (node (lf 3391773) (lf 1062926485121859596) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630814725) (lf 3539303) (lf 801730899531415588) (lf 4630814725)) (node (lf 57727112241161) (lf 85765396856856) (lf 57727112241161) (lf 57727112241161)) (node (lf 614413) (lf 1004406080123928584) (lf 614413) (lf 614413)) (node (lf 16040911055) (lf 1044956066809110620) (lf 16040911055) (lf 16040911055))) (node (node (lf 702640716170477700) (lf 109964249595928) (lf 8560136018197622521894) (lf 702640716170477700)) (node (lf 92487031301390908245950482) (lf 7379481341585722294300) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14832787605) (lf 860285395295158292) (lf 14832787605) (lf 14832787605)) (node (lf 135256306679992) (lf 8707691939896383438856) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 48932092846101) (lf 900827140072210486) (lf 8560136028093227171896) (lf 48932092846101)) (node (lf 33539064487979) (lf 1080981565829988392) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101304989) (lf 1062940778773078054) (lf 15101304989) (lf 15101304989)) (node (lf 2056431) (lf 765688907030675468) (lf 2056431) (lf 2056431))) (node (node (lf 1826977) (lf 900799095143333904) (lf 120952453791812) (lf 1826977)) (node (lf 11953940559313576148996) (lf 8265042170506912530496) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1099008067021611172) (lf 1098983325056270396) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3162407) (lf 6567788569145960087572) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208351879) (lf 3187075) (lf 8117414159328276348964) (lf 11208351879)) (node (lf 129205167055019) (lf 131948911853592) (lf 129205167055019) (lf 129205167055019)) (node (lf 7315628045) (lf 1062924286098661384) (lf 7315628045) (lf 7315628045)) (node (lf 7852679251) (lf 630578720528236552) (lf 7852679251) (lf 7852679251))) (node (node (lf 1187857) (lf 864780749122306076) (lf 9002812842170206535722) (lf 1187857)) (node (lf 64325524299827) (lf 8265006121918684200988) (lf 64325524299827) (lf 64325524299827)) (node (lf 1108007568553951430) (lf 1098983322371915796) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846250171) (lf 891787498916200456) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698111123) (lf 900827140743299136) (lf 8707809059874974351416) (lf 14698111123)) (node (lf 9224227823600260169882) (lf 1080963973643681844) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 140752589668572) (lf 860290894866645042) (lf 140752589668572) (lf 140752589668572)) (node (lf 17249050865) (lf 8707691942095406694412) (lf 17249050865) (lf 17249050865))) (node (node (lf 4362346521) (lf 79168327188496) (lf 8707908148962381332554) (lf 4362346521)) (node (lf 8486430125394151096454) (lf 8855365006862502707272) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15503777959) (lf 127550328922180) (lf 15503777959) (lf 15503777959)) (node (lf 3506487) (lf 7748461254658811691028) (lf 3506487) (lf 3506487)))) (node (node (node (lf 110510650499205) (lf 107212047581200) (lf 909817290588504100) (lf 110510650499205)) (node (lf 12684927117) (lf 864793387331960856) (lf 12684927117) (lf 12684927117)) (node (lf 925775) (lf 1004403881369075724) (lf 925775) (lf 925775)) (node (lf 1675407238955417652) (lf 6936714436824497684488) (lf 1675407238955417652) (lf 1675407238955417652))) (node (node (lf 10403094675) (lf 109962102112296) (lf 846774591044419634) (lf 10403094675)) (node (lf 93091568025198314593222676) (lf 9298167905236374257692) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 104576584825608357357895706) (lf 1004411579561197604) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067245757) (lf 6789068428839538032652) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 85837127663781805736230924) (lf 1080973872671359048) (lf 1098981670956597308) (lf 85837127663781805736230924)) (node (lf 139100906021021) (lf 1080973869248479284) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925349) (lf 1098983324385181746) (lf 1925349) (lf 1925349)) (node (lf 3227913) (lf 1044912086343778316) (lf 3227913) (lf 3227913))) (node (node (lf 417827) (lf 981863889644191760) (lf 417827) (lf 417827)) (node (lf 4899512329) (lf 9298140911126400680014) (lf 4899512329) (lf 4899512329)) (node (lf 1925227) (lf 1062958370959122502) (lf 1925227) (lf 1925227)) (node (lf 3293509) (lf 1062930883168206868) (lf 3293509) (lf 3293509)))))))
set_option maxRecDepth 524288 in
private def p32030 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4932930c3bb24c148f61d9923ca4ab154c92a5087872a421a906c53b24190a861cc82a0842b080410a44798aae11e2288c5530a2110de1dd843688630eec218442f877610ba903c207240d11ce2ab847288e3155c23844778aae11da18dc39706350c7e1cb831e86430e5c190435f872a0d7a1acc39506b10d5e1ca83568463080c118422d840608b2119c20304650b2610382c8859b081c16644bb877a12ea115c20304550f861dc83e089cf155427344e58aaa1392271c55509c50c761cb831c85a3081c16842cb840e0b2a167c207059d0986102826087c70ee41f143df87720f7a1edc3b907b50f761dc83dc88670eec2194435877610d226fc55509bd13862aa84e0875f0e4c1d745198aa6146228ac5530a29144e2a985128a2f154c28b5201877648022b0c5510ac1157e2a8855e8acb15442b240d78772035a2ccc59925814bee2de9280a44f155491341a7840e069a915c39724554876101921ca5f3010c95e8124a5ef017c93152f5828a20bc3ccc85d0f3108be2ef822ea5e700f41df52f1807a03dc08e92efa5360efa976c0f725911f7642e87dca5d705640ce52e982da3992973c22b045a003c2be8214a5cb00f4971c681077e4b863ff8856a5bf03d496452dd8bba175435d52db80b6019c20b40d780ce177c1f140d381ae034c01543bf87620efa96cc58b003e498a8fec5490eb615722b1c53d0ac52c660b091fc94f34b6453c8a57065a2c6253cc33714f14b665428b97065e2c8a96bc1db06ca053c0bc47a78fee1e9a961c1e725854b5636b8358a5a718d4319859aa5a3016c967c04301014b36221845d1f294b2e39a873d0e354b261d8803d02364a6c1df52c7877a132a962c5550d4a0f5427252c38a921d6c2ae925107454b062c5801f04610d6e1ca835aa57f005c00f8080a57b006c04052bb80b608c295cc5dd0bb21d3a15fc1ff057d4ade36b835aa56b1d8c1d74a7994f20cac54252b384061754116435d872a0d72958c15903454abe2d185eea55b190431e859aa557134c27952a983fa023412945678ed6159a953d2a723820fe48d352a7880a0fb48ea52a5880a168c1df51b388aa114421f91b2a547012c09252a18e7a1ccc360529f83fa024412947ff90521ffa3cac8290f294a7632c86530e9d4a6e40087978fd21e5a94cc45908b6399294bc5870b121b8a905c5df24154a563a1873f0e7a08a419081c905414a4e1c9876f03e60eba948c75507411c9605d80b50e4a017c015528f8b4e00c4917528d8f861eca945c7d30f1d4a26933875d0e9d4a1e1dc85570aaa0f8a93fc76f24fd4a1635786b70e9d4a0e04882508fa7217c3e952818402012c10a527f8aa207cc2b3527d81a203c293dd27b048208ec810527ba16208dc8255279a4f216bc2d591cca4f341cc2d39074a4ef043425d4309871e0c2293ac6c30ff5493e1c5924ea4e70ee403080db07c508be1018067053608ba938c30d241549be04b8430a4db056c0ab8430a4d71fac3e5c86f0f9549a60de81cf01e11e7e433879ea4cf1b4c368859aa4cb183c3225263840608ba930c0970865482e101920aa4bf0e4c13d83aea4bb1b5429d8720a4b7054427f52598c5a086414944758aae036c23a5257812e10d292ac6d9096a1452929c6130b3549463f98831906620c2927c1e70749493636781530689492e2a8853f0ac549262a983950dc21d3a923c2150096133a922c5f50d71490e347871e834f19d408682cc834b06940db81a6a4830b9407a811ca47f1694108523d8b9601541e6523b813a16342c5858704c205740155239846e48de8fc923580f21df63da86c390c21df235fc6c30e6a1afa919c24523f13d66919827d1eb148ce228914a841b07e4106523183f200dc109522f83f20bd4109484790b6211a916c6ed0d05458e8b1844f229548ae35481370639083e01c81fd0b62083a914c5af05f2084a913c6a9026e138a912c11d24471ee43c9c8490f251eae0da882310ce1eaa910c6ab0d621d3a044c6d50a29021e044800f010d487e2a88566a4330eec90c521d8baa0c4c0318230a437485c09252198c2e028421950878dbe0d62002c0050006421a90bc0ff01fa074a90ac7d310be214223ac64308e947962ab864308f11c960c0818b016a074c07e91e48e471c8c3998724a3cb080c05f802b0302062c8f25205840e4812843c661057d202e2ab84749007217c40547738ee6200a409c27d210d1f0e42f87c28eef1ddc40948418b860f2a3bac77510811f5e3bb87d6900b1dd4402521384e609dc7b847bf90be1efa3eac7d50f8b216c3e2478b909a1e2a908c131026a00aa907c133025e00aa906c6d502b61452905c067046148263f0886f10c50e8e1c583a2a40f04041665205820219ac1665203837207040d1520182ae056c21a51ffa3fe457422e9146a3ff112c2229150a3f711748b951698376070c0d15051a2d20bd48284f6d9eda3dc422d919a9edb117422c8f6ca3f307e410751f7a3f247ec8fb4f459e8a3c5c1718f72a3f747ec83282d5221147f639d873304b60d728fcd1f905d60b4c1739046a3f70b641779034a3ef47dc8fcd1f905be0bd481951f9a0ae0b6c87e51f7a09243c41719142a3eb2fc424b8a20a3e7123c249847b144d47c6248849508fe2f728f2c06303a53e6e7cd8f9f08b647927cdc45d08b23e6a8f7c1e70741) (ReplayFast.packedGroup 6 0x19ac165540d86ca2db2a05c7870f6d502620183be959f2b145618367159d501e08d9223109950161fc85c300a60f32a01c11b24460842a00c73b0e921b029ffc3eb0b864aba9fec03f27754fee2e983e0a7f3198c07d84aaa7ef04fc08d53f5907e1ee29f9c395072e0b2c164858127e3004c10a53ef8f261ee410953ed8cc21a029f5c5af27d319849f3c68110b21ef410953e5a7ca0cac1978a68a7cb293c1968b08a7c70e5c1c9833aa7c31cec3a486b8a7bf01149eec5bd04294f6e1cb839900b608aa9ecc37110c14f5e9eb8b6f06ce2d929ebc36b06e22e8a9ead3d527ae2f742468a1ea7af12842448a1aa7ab28845ef848b17e14cfe99f91f88cdf19cc33753d38d9a1bd29e8c0ab03b205ea9e7d21f0376202a306c60d0c554f360e08518a79700c412085af05de4f2603d877d04214f1e0b286e10a294f163ae868f0d794f0e3b386bca7830334067802aa60f4c1c1d253bf829e1b341a2535f83e64d7a185c767243d04b634b812d06154ef6296817a8fcb1f743f253bb8b620efa9dcc13709cd042e0f08146820f042c08381d2a3bb47747cf844523852bee294852b0a3a2bea9dbc4af09bd46fe294852b14993e6e7cd91bea76b077c1b8875506660e829d9c7550d96148c9a253b1872a05640e953af82b20d729d6c64301b611da970d2e10cf90c260968308a7574e7c8fb47e38fc61fb2982c1e726094ea623e8497091e286a95bc159256d4e9e25784e28ef31de43cc8142844b014411253a58226075c0bc5389a71205e20aac1550242067a9d1c1b106894e8615a924ca73f0404164539d826e13929cdc4af0e7a14529ccc3bd0776144a184c69706114e5e00d8124a72b0b3c18e539382be074a9c8c7330e6e4e3e28b938d8386202a9c5d33302f54e263d287e6a70f1e543e45339895e489a088c11126714e163ba87faa70306948b481a3270203c29c1c07d00554d260f69348a703010c03e9364a6ff1b7c12e835ca6b30e549ac537d808648e4015537b80864de691c8080a6ef07c42b353758ed6157a9b9c3d308e54dc6860823720c54a963b092a4a6df0f3c208524b83da1dac925536d87464dae0bd93698f4a1fca9b3d33f077d4c9e3b09326a6cb05540ab802aa6c7056c0d1536183a60c5c150535f8ede15929aec155024206829adc261050d4d6636d835b0cdf19bc3a746318c620a429abc5ef26ab1dd43da53538c2a09829a8c6df06b94d3e0f985638ec2158a9a6c14f06ca05ea994c37326514d2e3a282a0a6931dac2b253478eaa4d161d193438dea4d0642487eca67f1ef4400533da41e0c7a99dc6e10a314ce60a58178a66f02e4059802aa66b011c05f53158c3a1d4429781510d96107c37a931509fd4cce3d3886aa6631a2c38d532f82a613fa996c05b24c54cae2ea9262a6531d541d1532783da15042b2532582b6145a991c5df07c14c860f68560a63f070c078531d82a2149c98dc6cb09fd4c6628d8560a62f07b429f8560a62b1fa4434531382ca1b8428b5311879e11dc987c74509c94c360ed930b8eb20e8a984c1f1243d4c1e3c687f2a60b1d6c1d15303808a0852427c7f5109d4c061c687f8a5ff146c2af52fd808a48fa952c1f10ac54a460f685648f371e6c3f952838556021a92dc6310525491e2ea92baa48b1ddc3fe52438ffe1eb2920c04b247f16dc10a523980ae01640e94839836a20e2917c63708ed48a62d692e2a3df18dc32d4877879e139242ec6cb10b921d609b86a9244e12c4190810d059d21ce3a9852d0ab921c60868675059d21be42486f88e4b011c392486d806248e2433c201248d158e2a8856290cb00cc952486187164a4242fc605250521762a5925a90830ecc420485b807648a242ac5af245d21360fc923e906700f492048298d364912412c75d24850aee0ff82ba874b0e2c1d2429187220a42127c1fd049d094e0fe825284a307f41284425876a10921e3c3b3078d0f361d983cc86170e3c185422583f60892111c1fb04450a4e1c88292851f0e44147421183f20842109c1f904250b060ff82c0857b07fc15e47f7871647ba1d0c38b07410e7e1c5839e873b0e2c1ce44ab876e12aa1e4c3b307910f2e1d983ca89530edc25444fb8a9613ea27fc54b09fd1ea63fb87a88feb1fdc3fa47d18fee1f420dac83303691e9641987a48fd320cc412478d90661e323cdc8330f351ef63f487bc8f071fa43c1400d9052003240ec8291039212e426884a8f9b21343e647c1909a1f023ecc85d0fb1212643388649047219c41147e390ce1f8a41bc86f106d1dc64378770904321bc41047e190de1f823edc86f0fb520fe42488549037212440d478790b61e1a40cc86110312036430880c8f63217c3d8438d90be0e32407c85f101d1cc64398730907b21dc398483b90e21cc241cc8750e6120de43687308b9b20fc2e6457b907215ea41ac8370af51ec641a857a8f5f20f42bd47ad907615ea0dac7af03691ea63d881b48ef31eb40da47718f5206d2006c77900190e363b8800c868b0e341a24347871a0d1a280c54b0a0113f62a584fc895b0edc256455d8a9215728fec1e723f94b561ca92d48113154c04445678aa2159a95ac39325694aee10192baa56f0e5495b52718bbe49c2927c75b249d4a7e302929ea4db0eec936526f877649ba93bc67524ed495e1dd9256a58307b4925524d871a)) (q (ReplayFast.packedGroup 6 0x35e46ad4b4d872a06f40e2839707262d6210fc5b1007e0e540de81c5072e0e4c5a7821f1abe35fc10987bb0f721e543ff883f077e2d345accdef16b22d6c0d0854306ce2d825a6cb4d1abe2db41b6868496db357c65f81bd038a0e4c08f8b6d158a068429f8b7309de35ca5b6c3670d092d3613783951699087e2d8803f07620e541c992af19be36fc07a82130f661eec3de87950ffe04741df81711c8a087c5b1837316da14f42478b68843f05a46f7833f043e355a9edc83f058220cc1b68682a753047c09f8d72a6db16c46f1c03f042531966ee82bb0b6200fc6d3827918f2319407a82e126da32c49f78de2a6db0b84957c5b1007e4fa25a7cb4f197e0be46bf4de3872a0e4c08e81691bc50aee6ee8da7057632126f1c68f07110aee6b1826f19920aec1818d49a7c6361a15dc0f505c200ec13e8de304f2099c2d58da11a92084c19f87b30fa60aea953c5af0cc2084415f922d8fa61eca710c4431955383e0ed936c969f0b8c1708cde844303ec11047af8e2e0e22110c6630959087e13781fb072a0e641c982b906ca2d3c110821f0f5e0e342ff808b04c1380e09e807a9af31ad46b984011af137ee00582c0969b0e645a68219160d37be1ca839707262d645ad8365158137766358ddd19e937a61c6878e9bbb113c13e8d189b9f004c01080be9b870efc92284aa9b4f347c6d34db987f636526d3d415099635a61ca8397281d353632f922c9a3f0e541cb939e9a230abc2fe40798816170c02985ed00f212341e54d0787320e4c1584001867e000267dcc752876323a674c5c30bd933961cc839324d20ac266cc0f7023531c619f8d4884df31c4a13826e996f163c1304c8b81be02fa619c033077e49d403c426f98e230cc1374c5b8ee6311e3fc83be9883091c3fd8775255d30ce101839707324b9a137c26f186616942d18cf4986737742d88d1484df09bc6384c2b8b0e18aa41ac03f28391bbe377868288c3182c930426f88c220d41378cf527c250a467d8d1507d64f6c6838c2b196e343420b813d14d521369f28b04906b20d49f0484180a601ea41ac46104de50a44268841007611841379429076220d46fd8c33048a08443dd87ff10c930cea148d10906b20d41f583ed186520d633c8835188230cc672824327b64f8c61c4c4181ea347c964813d1c6130d601d813b04824f22420c46104de50a461a884100d631041f68d1f19b2072c3a484e5082e38c45bd84d309823882620c06b0cf220d413794291bf610146208d4d2852311c13d8da6988f0e5419f841716c93106138943b191611146f74841a85230cc4208d1098674f6c62d48418cf230d441a9429072a0e5c1cc83eb19ca090c420822b045a4f6c00c858704c2105c619833f16c930d6a14884d9b86377462385c3048a00c41fc884c84df50a41ca8393189e30d46e18cf51ac635a41d981f905b60b8416a8de91b422104664871527b60e2462084c1032a09bc01880531b9e32149d48d48986b4f8461a8c4f19d2341c65b82dd04f633c2683cd0d285233ec9ed8c2b00a600cc68a83eb0b8636e43fc84c10ee6341c26983cc986b380c41a82db05aa210413d8c349b7350a41df8403254d30d601f94291b72369c1f583bf287a4f6c61e4841a7b60e5c1c9884106763662420c24504f630f241acc4f285220d46bc8841048a4f6c61a4841807e2102230c4611c0719e49f04d6999ea0b8c6b14d1f807e0fac122943d077d340601f8c5699cb00fc1f58c57a6ce0842230c395072e0e642308c5719ca006c1688589045933961cb83990455315e6b1844f1af5313e1ca839707320b2c1648589003608ca41ac395072e35a4a078e0288c320d46ee8d151c8e4f6c62d846118971174652446188c2110c7074461a85237ec1f68053007e50a46fd8397073208b423088090f7a084c16d82791b7111862c385c124c211841e5483599ca20d4623d3db188120d641a93db18b920d62218c4b287620d43018d00906b110c62588350cc6311a625d3db1895311e1cb8399045608b49ed80190b0e313c21a850308b2315a420c3eb288120d622183b11a3e07fc41a880528520e5c1cc822b045a4f6c02780190b0e311c625843307d611844204d1fa8520e5c1cc85c10b8608cc02d8c469a234f6c6234d01a7b630ca672c1ff28520e541cb8399286e0914115822d19ea33ec68f8d19009e00642c385c1076210141308ce50c06110c680843308c221044028d11106950dea149437287e370c67d8405288700fca20d36723f150fea1f8cf51a32110c68085c3076607fca1d8ce50c0651043d68d118cc6341c22c84bd1a21510601983f90ffe0efaa1fc5c307f200c49ab543d80624cfaa1dc395073250e630b80a104c150de6f48e031a3e00fc20285c326af4d5c8fc5435a6aa17b2a19c6030f6150c62d082e527d950be3bb8806a85b1694426d357109950ae03d86c30f6a47e2a03c0f505c2501a9d4c08d01f647e400687baa3e74ea48f98bdd0902287aa14c3970732177c0338232a84f0e5c1cc92b2a84b00ec176813b280d508e2fd86b89a57006405f4c719a5611442278c70a8430fa41df541f828201eaa0ed3670425506e2e183c6a833140c92b541780ba0f8269ec16d023931c6638827d1a7950561ca83972827043433a82d0a823182c31547d5908e187a000c0010006094c3ea82c0a81f) (ReplayFast.packedGroup 6 0x2d62972c5690ae6514a64fc5690ae6100497242bf8b8617142b485730b8215542a98c9f1be60ef493b84c10cd25134a2584bb007a1004079801b077e4b2494387f9027a34c46248d6b0fa60afaa3fc6c30f2151f601d811a857f0afc95d5479810203ac6464c9f8ad2512c2008c9f0986513407b803d077e20043cb811d02d251e2a3dcda901ae34a2a3cc5510aa61a3c2a254778e961ce432d4c9fa89612942e185c50bc6131c08783b5188e323464f8c4098af00fc2008c56a8a700fca2954759ad6035c6924df38aaa155c69a80d71be551ce2aa855707b64a1c1f2804f00f551c62aa85571892035c6184c9f8aa6155c221926f193d51be2aa85571b1a035c6934c8d8aaa155c646546d8472091461854578aaa155ca2b546b8aaa155c7185469808e1d040e381011c2600ac04a835d032a04929e4c0512791311e1da827d188d519e07592d0a8c70ed4634946304fa3372a32c5530aae025c21b5463876a31a466685530aae110c9378cd0a8bb09d4a2e546187ea0fac6eb545d876a1ce43a38c6925f61ae2a19c1fd0b3e50ca6a5c1011a960b3aa0ec3331bc705143cd83a0988f378c64443b5876a48b462353e984e6331a623c457188d4aa62e285c3288d35561398dc0988f32a462385a31bcd311e65483b519ba1e1468e941d1c4e185c6aa93e91882154c2ab842f0bfe379c01c8c4703fa4aa2a0ec04b287a352e2c082148f0b0ed4654945d1a96115c66e8c410f0a50747134c418aaa155c2e285c318811e162a9855703f216943c292a90bfe10ba3c2c08d006e16942a985570f0a1ecc8fc9233047231846a0804325a2037c05781690862517e0108124a5530edc3e187b12552198c32f833d1afa384c72753e987ca4fa470083f51c7121b6028886c9a970ed4a2e86171aaa11746a5545da45a0ed2a1ad43523f148c617a9230a89f04040925385a70a0efaa1dd43b0ff50ed61da944f08ba112c6e552338b4a48caa2cc5a523f1513e2288de6998b15542ab805300a2310670080d71a8111262028c40876b1124a2783b5198a111413b8d04998b09dc67c43b5897e130c1da8e1b088a37b21dac451195216940fc8cc51b96374ca258d67076a198c17192310f661ec430282691a9533166548741038e4fbc08084c304ee09a413d835d28b207e42d28cc50f6611446e58ded1ba6512c6a583b50cbe516e30287b0998b00dc2d291f928b6090c11c8d9f198a350aa2dc0370b4a47e4918824304720bd41648d85061a34a2a2cccf9088a3412a2bc5c50b86515667180d719fd514e20092e2a8a3079c3ad83a524a247f2a27cccd088a3342a26c5550aae17142e18cbd01ae333a64fc5550aae17142e18d3301ae37c22b8c5790ae2327aa25c5550aae17142e194499a5e035c6e354478aaa155c69b80d71bed5116021944180b60212a1fc5550aae350c06b8e04a87b15542a98e449bf315542ab85c50b8634e406b8df8a4631694918543b8eea17a2224c449286f38342228dda8893112422d8dca9c2719ac6f0c101059d32a66f08ca90872384a97ac12b03c213ac3a992f50ab950a602e9286a83b15542a98557086210bc01094158b1e12ea3c4c7890f26045a30bc5530aae028430b8436907319ac1674467821e132a232c46708ca20e2064c4951541031606280c907194fbe2aa8553255d4fa62aa85530aae0f6c1ee8587003210da9f2c48914e518c60658630a7b74a6c08b4e4b90321fea654c5530aae49bc9168ca908ba392a9ecc759073d4ee60f3875b0d96147c1b893d91bdf4d043794de39bc64d549168def0986328a9d4c41101094d5639c87470d71391608184ba9bc731a4654803d1c8a168c1df88010f7a09ec641827718de0bcc6f15345861a0cea991c10125454c7e33080f5077e1fe440087fd0fa61e5c9ed52af877a49da945c5bb26050afe18082be991b323406b8c72a45b154c2ab92258c1610ba722c5550aae0f9420283eb184e3234718c05d07b937be220845b192136fe3a986f89b731b840b2835c90af0dcc1b68a7e800b16b442888570fa61ffc00283be9aff1d5436593449af3019c9914d778eca1b026b7d28b0581357e20085a3047a17ba111c1b7263d015602a82229ab717545ac4d57852a498a67dccfb05c60b947344cfb9cda0be473d4cdf8ba60f7a662c30d059132fe3b286b919571d1432d4c9f895600241e64c938b1208c2632c2f302da48941094b6d8c2e10d25b3d35523f12d862e183f900a60f2a5acc30d04612d3e18682cc969b1aa49dc47d787b60f8c02e841a8f8f00dc0188e5a8f5f03ec16d82c1245a084a3cac03b067e03d412987c70f861f5c3d982c1057715b4109422198f2088416d8c810f2a327c16d8c8104f6116465542218982324c07d8663057632043ca81bd0e76159464c8c9f0b6200fc10987b30f76203c3ff822109560efc28e84ed14e11e561ca839303321eba15dc5b1007e084c3d987d30982130c6498c9f0cc603ec22082c1067e33ea10fcddd1b4e0aec632821f0f2a2d3416d82e119892d362d8803f169a084c3dd87ff077e0fec6d94b4d8f2a16c401f826f04261eec3ff83bf169a0c0c6dc86b507f60ff471847958b6200fc65f8d5f05e6084c3dd87950ffe0efc0e583950e920e4c5a781711aee12f46b784e31ae603dc5ac8b6709da046a5acc36d06ca1a3c5bb4b4fa752))) (q (q (ReplayFast.packedGroup 6 0x2a5c45d83c51a4a34f406280f301ee03d46b8866b169e1b02062c3c50766045c062838d03ba054421187ab1a7231523d5c54709ae134c60f87ab09f534f62a88a970aae2a4401e83bf10021e0c25e8c591a73122c03b4d25821e15542a9851b0a42131c08b866901e612ea2f2c20f28c20f042a885550aa6178c6eb8d250bca311420b813d15262a5454b84d31ba61a3c25e8a9b0a3e376a2f2c5550aa617946e986690976004c2b8805b041e0f042f193a88bcb34946eb820f28c20f042aa85e309a64f7c67c85e508222dea692cdd7041e51842b883c10bc60ed4a318c890982374c26984c31bb63494699cbe3082d34962a885550ab62f9263bcd1d048a3182160c0f7007a0b046378cf3186234f2160c7d304d609dc13182c11ac236f46a3866328650b0607b803d1a4a198c16e82c1023a0cfc0b68c769a4b31ec22e8d7c9a47098c1ae4c7385da08425f1c04117c530c66188ceb05e63582618c2e105ba33ca5f1c05b0aeb03ac04045719a6e34bc2ba820f07ea09ac39c87470bc6168c6918be3076a5174a318c7319c607e42b88d3509821ae22b8c3b30aaa134c4b98975077e1fe43b9880f0ae20f343d8804f0cbe198c6a194691a492f8e2f18d230b46083c1fa83bf0ff61dd45f18d390aea083c1fa826b0aa215542ab85e30bd230c45ec848917c930c639c874709a634d425e86b897c7083c1fa85750aa215542a98c3117c614745f24c318a36178c691820f07ea168c1df88010f2e043c2ba85510aaa154c2698d35077a49dc69284cf01ea19a425d80130036350461881711a52353c96482e11a65353e275811316f930c607a8117027a02146184d418a36043c2a881bf038e31cc0cf816f15d213ac08b4d3384fe338a691c03d007e51746714575841e0f042ba4c9f83f2216c946885e8bcb1ce43a385e30d720b841768d2f1b16359c186866b059a004c2f24785852a0d722f2c05b061a020411582a906750afe23f8b38841f31041d8820f28e2219440087970bc617943bd945d057e00bc3c28117027a511a3c2c5e50ef6178ca2e8d230f0a05b464f4d238bca09cc3bd4c8d874e4d123bdc5550aae51522f2c20f28e209142d285550aa6178c2f294630ef637cc1de92770982514ca1f944718820b8c62b477b876e31041079471006221943bd8800988315542ab94488bcb1794a2342bf81ee03d415f8df30cea514a61ac03124651e162aa855728f517961079471006209142d285550aae103409e940728a64fbc6f9878501ee51bc2f2940305e651ea42cd22328f91e1612285a505da50940048c348bcb083ca38813d048a178c19183a70bc91dee3de92328bcb1ce42a887470aa6297452d8a550d7219e43478a4f27722982107c20f0f0a3232107c20f0ef6083c2f2827b1b5117961078785191a179467f82770ef7115c70045e58bca16242f185a50ef51e1610785e50b0e51946f8827d087a38023bdc785057e00ec63242bf8aaa154c07980f7097637ca107c5570aaa035c107877b19c5083e2ab855501ae34bc2f1885928c651ac1f285a3007a0efc400879700ba0afc2f2858b0b12154c1079277097a12eca298d39002603cc170811d02de51e2107c5570aaa035c697820f01d61144646420f8bc62164a318df301ee155c2aa80d71a5e51ac1f285a3007a0efc40087bd0bca161c6208c8d18ca34a4132874b03a2178c69182a1041e090ca3783a7056209eca3b4c41a8ca10e469948598aae155406b8d2f0bc6043c623844f1a810afe2f2858d0b16161c13585550aae178ca1f85a110b20afc06b805d28d634bc1f28d4f021e51746208ce328a600fc17192e29a9f50fc42c85550aa6518c265803d24ee4b8c172945298830ec41da945d28c632346718043020251940fc803f005634cc1df80950ff2516c69148598aaa154c32f86611be649dca2942bf8ef633fc0fc943f0b4217942c4858704d6178c15f8859076a518c646943d28ca37cc6f883b70f6218143008d4f04e2380242cd43f0ef633fc17c85a10d0221643de8c40857f168442882bf05f21a02620c1f910b60afa3bdc5e50afa4c0a2f2d4291b8e50a42f28c8d088a11746f8922d1c011796a1485530aae49bc21c8df08aef03dc9fb45758bc6104215fcd310bc60ed4a319467191909ae2f185c10b8a170c1359471285234c415f94630822511215fc5c50b8609aca3882bf0b8234c42ba945726064f7c2c0943f05e20b94a37948328a515d617082ed28a65134a37426b8b8617142e085e300d64aa4206826b048a1794a2b945d027a15d49438d31082e498c1538a988aeb517408785550aa6003c00d82150b0216f425d84ca84d74aa415f85c30b8a15d42bb85c128ea514c6208d31250e013c99f802f027a0b7417080f528e634a4a2b877b04fe0e341358c8d011a348a620c5c50b8651d4a2992a9081a0afc2f1948528ae0b841719463188e50fc62084c31bf21164a2554858aae155406b806b28ba04f420b8a56a8eb1ce43a385e30d821ce43a385e30d7219ac2e285c3267e1704a3a94839a62520618682cd00362d62a3ad2a9027a00bc2ba85c128e61e0c4009474a67f178ca2e9457006215d499f947590ca512a99fc569267d514e2aa855728e90afe2e185c5057e511a972c2450421327e13a8c8c857f170c2e285e3057e50fca258c9f25ca5174a2b544d80b6) (ReplayFast.packedGroup 6 0x5216a428320a9770704044548583820d7a417c047024920b61018207063505160eb855d105e20b43cc879f290a05129c4d32906da053c9c45235806248d461a54b9879e529a632c63f18c952de3f787d905f94fde8c593f722f9378e1998de2a96b12d49194de383be044c1b78de2a967138c26f813507bd52c61de83b909bd52be10383bd0cea166aa56c5ab23f152ae90884e4a9530acc33b54a78962137aa52c45f1ef5528e28c81c109cd528636581510de64cce9998178a93f14ec9925499826e0c82821c7370e8a1ae2700ce012932410c849544b8352512aa4ec05d08e5410e17282f9208535060f48d40a937070419054999c023ee2a4bd217027152563a6874b0e8a0c841a881d2a9270f3c32254918212074a437c86f0fd947fe8ff8f5f1ea2110c7aa548f81ee12aaa46c031186a0fe40299234a91700fc01b8f808fab04dc18f45cb8faa1eda02ac5cb00a952260dc84e4a3cf06e490f51dfa3be3e9422291c8a3af0424a24486183b60dcc4304f9da3ce3e7422e91c09dc7208c3f64e759cea3bbc77183e91db539d673a91ab07ee470a73ac3ed0806475a67dc113028506a61048cfb1cea0b84759417d82fa06a40bf5487807647e2a42c1af02f138bea2980670c8638baa41cb871406122c5c8547d93d62794a3dc48913d151e60318230a8ef21c41905475a0e63c9c2229082a8e72c2ca34ca5702262aca9ffd3ff28cf41cc2288f26a8cb10241fd8e80a8b72f4c23e8bcaa8af13ac5f3545582ca0d7a840d081210641cc220908ca8a7019c931544d88b23c62a25ccfb1d1928de514847d146d51261a582ce8f431f643d0543f897a137aa1ec0110032021283dc05b00b20c82741d07b287a3a041f48e82a87b0fdc2019066a0f73a1483683ed20f549468fe92510fed50960288c32a1034204837844720d1420622184592101337e207805d19bd501e7b384431ec5500ea01906908963c62a01c45d08863c729ffc44f08ae3c629fbc4451ee137a66f4811ca3c347348f084451f4d4f560f4819ca77f01741ef53bd8b0215f41868b5900360b42392c2030e491ebe33187ae8f2b0b743ca42219b4e088262bc5a318ad353617b8d4ca54f0b8c953539d83ba4ef2770c5cf1dc14b962d292e4a72700dc8fc4c73807631ca20bc5a3082d357e2e28d5ea5cf08049735259872249623e3c03f0f8d4ca61b693be90cb076c994485f8762219242dc1fd10bd07e60fc885a8fef1d6c3fb5381821e5172906c0d1245d34ee2a9920c8ae315c469d534da69a4e044ad836511e14e061b3837311b94d364a5896f06da237a9a4c08d0c0609429a2c5ad28114cfe2818434a5e707a49c052e381aa11ca954c6a927394a362e785d10e9d355e2ea8d56a4ef14e493b52878a6a4d2293bc4af2465390e72193d4a467056c28a4edf9dbe0ffc1f991a69dbf3b7c1f38ed4a44707040dc819e9c87390c9118487093e3002911ce43144e121451b50178c1e10da770c6070b66166a721c49d0936120c5144e2f8bae0f7a70fc06103a537e62478493092228da067c1e9019e074a6f9cdf91c3e37cc1f88ed89c3f387c6fcc3ff1bf1387e6f98ed09c03380489782f91fa5380617182e1202d37e620583f3235137ce1fe83e71dc137c61378239046a36626e1d2fb250216dc9f04221844232126a7c66f059d35062ab80d103a5231e0ef8144918b2314463859a9a7b076c0f181df136934ce699845908864622699d179088e45ca692c36306ca2b2a63bc2b505f9319631d859a98b3027c2858434988f1cdc39f871a986f1d7435c4c1f8aa64e4a54ac1eb075d2a4e0ee81789087076c9a645e585f20b94675441787d64bca1d9d22d08ae390a03cc5530aae178c2f28079076a311c1d98c9d1c72110c9378e088767105c2f1807928c61304a2e83b50bca168c1079461076631ec64b8c6f0cc603ec269803f1b850ece2f18079188e17942f1945d0766518a3d5c80f09550f0626993f88767168c10794610ae20ecc1e094450f56210c3ff8a93007e0efa549c865185d1eae2d1826b27fe17a43258c768783083c2b883c10bc634ca20bc5e300f2518c2b89205061a0f163a385e305831ce436040c58cd212ea03cc57100f2083c1e085550aa6178c06286690976004c02d93a8818b179410794610b4600f41df87fb0eea031413585e8818b031470f80f700f2179410783c10bc610442b8805b007a168c5f18085193a01146878c650c9636d413d8e38818b01e42f2820f0ae203142698be308a2325a062c5e5041e51841e085510aaa178c062841117c90316a3085a3007a0efc3fd87750ff21dcc13583c480f3179410794610b4600f41df88010f7a1e5c08783c10bc6105c06280790a36131c2aa8553077a49dc33484bb00260b0462a8d7527ba343c17092e48583154c3348555097603cc00983bd24ee154409e8c3727ba30bc170811d1a9e2dea03cc0c500f212f4717813d18b101e6062820f0782178c20b85e528c2168c01e83bf0ff61dd440087830f2e1fe43b985510aaa01e409e8c5109a61eac5f240798ee600f42d1820f18aa387c09d8d9700f215c410783b3048a343c9ee8275002609cc16088bb8cd62d3a3d5c26b09d60f162f48489078d031610783c10bc6105c2f294610b4600f41df88010f061e5c3fc85710e7215442aa87470aa6155c5498a951522)) (q (ReplayFast.packedGroup 6 0x4f5cad555b184060a82ad7d34b0641031626780c5098d0f7603083dcab5b078c1d155ab97860d8c5d755a5ab4a11c2ad4c08300ae017423b55a787b656961f080611015568e1b887551bde4ed2ad0c613085d567e399873d0d7956762a18722ab37543c9155477826e4aa491392b728ed56663478c36823f17dc2f89266823301e46544003823e000c08c55958ba6103c2fe55778c124a12ab3c0f701ea4432557c367155d54de1dc9594963b2ac4595836d16392c061b38b00a9fb54dca7e5409805e50226a6c5a71a9954e62d89576a96b186ca9c54a78d42529a9a2c03326894b9601892e4a93f1d9c98454538db252d29b0c6d5293d1f5635487d4a56f177ca29437f86fe4ada717c39926c117662ec8e2e8c9f193cab3559797e22fb42908aeaab2b175c2cd4f939f26113c22b843d1eed5646ac89593889e115c7a85591a2a211447af558f887a451a8dbc013003602127c9cf93087e11448db4f939f0210e47c954d3a9a6489aac6c015003a0212ac5c5cf0c8956262488b46a7eb4fd43424c018922123c23d8c00828f051cac3c79b0739561602d95709e3b10e478e5583a172416411c917aa6cf3ec47e082391ff9435e7998f1904723dfa864d0c920de08e48e242bfa6ce125415f501d83e249f2743ce87203a091411b90d6ab0317641164ef19de255125e8c4eb17a155fe24a896aaafb42bc75a8237209155ee2e7956f8b6e17f274fce9f20aa55bc7454e9faaf655bc11a8e9eaaf73afc11b90b4aadf090411d902a9d0b3bb474c82391d094d9e59d847d168d3bd622b843d1f1939f673e90d9212208dc77a4e7d9cfa3a2c11c8e9e9cfb091473e50b7a15e08fc89f4ef1909e550274dd4d115313a1e74d8e8704723bc2859cf25046e3cda845c241046e42da814c23b2059395672a82391cc5409e792823f1e214076845823f204d3af69b685b1007e4d9a5fcc4eb17f12666467899909d626aa74ec8a7120a13ac4854e7da05608fc8484e77a03a3a747448e77047a39f274ecebd048608d474e4ebdaade3af280ed01d048e08ec1209028a03b42cc80e823f20a542ce1228237216555e621c844f1dcd55de2d485a3212155d62d285ab0b624722ab9c43921a155c62ec9262aadf08e4749556d8b8a50b611c942ca45300cc914556ba0e2408411f8e80aad355a47658e7f04723a52ab4d56920c208fc80f5569846e091485f55678b9e55962d985fcaac72cd423f8b2ca9e30d94a785561891e12444d5555f8c76495c5d3555d88fa2f7aaadcb35092a2ccaaaccffd07fe39c2aabd5571d960ff4761555788160ffc8bd526588d24992a82c2072a09555601e9228aaa700ec73755398b5249e2a6bd53929ad550eaa19551892a12445df54f1829e383aa6bd4f129ad553e8f88bf0aa9b2ba44218bacaa97079caa4c1df1195551e0ef81db148d55163ac83a4aa872f042478bd2aa831d64326530b8eb21934427930aaa7f06e40e480f0aa7b54f4226843b22e554f68c4843922f154ee1dc8412aa7353c40ef81db149554dea9b836706e62b5aa9bcbb706ca2bfaa9ac10d099554ce12a815906f60d72a98c6cd029e4ccaa7ac6cb02a2149c27e54ed8b020b3a999d3330de953169d38544a927057ca7a486f86e221bca624a198bae524a3a5ca0b143102663a6874b0c220984a76809903a554be29b871aaa5b27ec24189f890df14bc437552b858a0e22a94ca1906ea27da5a6c8711699282e4e889d306da282aa93c61d27a554960dc8564aa470da41b58ae2aa4344cc8a08443226d1e5e3cb8844aa3f010405f551d86ea2eda0bfc11302fd27461b3837313a1546e2408c00aa33181c31555179fb243c41709048aa2b18a42cd5513892a285aa82d50500555226a44921eaa2354441b88373139d54464ee836f140901a61ec8068aa1f21c491354b98e8a52e4632550d82061312a85c8711c26131aa84c015004602fa695c00f1a554cc639f87372661528e39f87452945541e15a9388a95b00dca5654d1aa0e534454b55078936121454f54498e9a1d2c3a2832103a65124a82c74d0e960414a48425b84b6028aa81c7590741540641c94ff90e2132aa76c09d29d953f656f8ba506da2f527b5cf6b230e11148bb54fb86ce2b52a7cc5d707c553de2228ffea9eb12dc28c50459f760b9482254df8cd60b325d3c0d108e52b86a6f8b75174e0da457054f385c63f5291bc031246d12ce25984e2a9e3079c0ee81e1148953be3a6874b243553b63088260a9d7175c1ed54e38afa538aa74c2dd21f92f5e5eb8ae106da2e9aa73d1431fb20b9487854e594d229141ba8a8ea95752c4a554adb86c60dbc1b88adaa9af2a2c0eb8adea8b719aca6b417f86de53149b4817e9793516c24a847f1791538e2bf8644a9c31a4c623417583b60dbca62936902e9537ea6f8acd06ca2daaa6fc36f06c62b62a6ec36f06e22c02a6dc60f0865257e4af88e106de24aa4f2c49708fa2792a6cc00f00220372a6bd4af099553564b4847d12c5534e09b94af064153462448a90a96b14e4a5a54cf8e8a04dca678b4d07724ab410182070641533e31e86410e8a0ef4a5792ad04060c823ebc7d70821533610c812ca9971cdc3a29422a993173c2fe54c787c6104aa62c1db06de0e82a61c5890b1e1912a60c31d063604cc93154bf8ea6044c0a2c52d028952f639f8745058a) (q (ReplayFast.packedGroup 6 0x28cc3cf87ed10c928ce0d993d0903b28cc1198bdb079e153c2a5881d17fe2fbe3b095ca903b153c519823317b60f3c2a5931715de49fc5e38373103a07c451281b30e5202ac2978e0e903b153c1e7854b262e2bbc93f8bc70e5a06b42b085670ac6146c5fe8bff0c3a20725edc30b037256ea5dec3d10c7e11da519c2330ece28ca5cfc21117b528ce1198a3324fe03a42a5855f26124b0490f95cb0a362e7c0de8ae71a5a18dc40584770926151c33683bd0a96153444c8a2d09b20f5c929874e95cf152c0d98729177a2fbc5738a1d06e602ac7074d2d8a9e152c2498a24973f34b45cf8bec9a5b124c2488a3497b738cc1fd8dde946706ec90f876b0a9e152c519849117b603445cfc499143928ce2a7854b17fa2fb40688493146908ce2a5854904662fac248849318220abc5194b5581a2124c51942338a92152c4d0854f17f6153460383bd01d2204495493ad173e2d54a5c847108ee072404d80d92bc610d4119860b16860864696844f1a7d359623884730e8a072427345118a22144c39f938c9a9b059499d4d1b9b9211347054d17887210ec6ec4d139c2210e46ef4d09a94611c267bc6d90dba166a65cc637101532862488493181a326e1578a2e992b28bc24c8c0c991737f41f38dde98db034423b4c678a9e15342a48bf717ca12442498c0d241a28ba610c5470ba6176c610874e985b1d1423484e6983f0174afa46a1aac225e22e8c5d10d42166a60bc295256d207e15292b68b770fc42038df4842332cc2dd844f042215342a48dd51ba2101c40f84f0842316ec60b84071966113c074845308ae376464384bf1996084467b80490429305e2dd844f1ba9214e2a7854d0a9256dc5fb481fabe649c240ec373268d2036305859a8b77203422885bb101a207465985a1195a207cb02803f04ea346a40fc44d1c4a168472084bf19b600f460b8e36903b32cc228844d04fa1684650881f192a581401f881c903f168464d8c17007a319a40ec27704fa31b240bc6510e9d20362dd880d1bc9205601b8854901b09f46438cb31baa09dc13d8cf71b4648c440687ba9023153c2a5854d0a92301c1e78bfa901b207468442118b4200ec17c8d09102e207c40c87730f7a214c7268deb042250c46e28d89047235922dfc00b015d16ee1fe95fa89471d9432d41f98ece5722074c57f196603a465c85bb1bca115c21e8c871b92025ca0c8dd124e2205440787bd10a235342518ddf0b6e33dc0fc8ccb008e02fc075827918864a3c6d144a3996603a465c85bb1bca115c643857f087a3724a0c8dd1012e49c440788511a9a20444068c1f0a9e15242f1864b0b7e128c0248c8a8b7730b413d8da30b7633dc2d98ddf183e48c43dd881d1baa34262a6854909e1340e008808099fb114c6f24cb981d237642298de508aa30b613e8c8681d332cc0748c2d089a317e2278e40985b307c2ce85bb089a344c01f8e2d182f15342a48805ac120efa074c4511b56345c6598c1f0b0a160c2bf859d0a8e36bc684960524e200b4019803d10222014726844f0872305c2dd8cdb1bfe308c62f8e17032e581c0744c178b0a160c2bf8547182e30b465c8cfd1a0601740cb80e9812e498401580fd01d134266d58daf0afe580c2dd8d09283210e468156038a3615fc22784392c05582672584f09b5f31b42dd844f195936ae68b85e31966307c2bf859d041200fc2df960508a210e4b0582f505f258241428dab283236bab05c59d1069582664a8c67897e319a68bccb3183e345a71fc05d0821345e227859d1a2e00fcb028e3eac0f153c2a6804f00ba0f246ff4e3f889a38faaffd245077d345eaff8e490b76345a71fc451087238fab02c3bf248a49c271fc57f2c0616cc6538e3f1c22506471156039c8232b470b94191c4957fe2d985b71a35307e60f95ff2c030ff41fd8e32abff307cafecddf2bf7101c6ea55f5808a0212074c04124ae11ac04b850b03a603a405f4c1f87ca16142c1857f0afa16ccafa8c1d1bca115c229843d190e37646e480972832498492b8dd124e2203c4288d4d1baa10241f78c431b8a0104235805d282e02fc015921101d2307a6a6c1970336332c6a68da2a4e3197c2a5854d095135966b292711a5957e604b802aabef010c04255f58b660fec2278e36abe7203c40b48079036201aa0dc093012e202a726c54f0a9a506a6f5c24318e532ce6f58451089e32cc13e8e4ca84b08dca1244498b8a1122af8d3030afa4cb2af7c4a1091a2e12af6c6870d1a3192af5c3970d3e1d3a5b6c0a116d957a62fb85f10b355786af082f905c63f2a038c9df00e2293aaf3ca6b00de27e2af2c07500e626e2af1c6a509c957867d882e5206d577e33782caa7cf16bc9f355dd956601bc5235013a0263ffc220900a959314bc2918ac8abb714bc2918af48cdb19c4336874eabb31a843a7867109cd575e2ea8230abab199c332874eaba71b5c1af55d18bf6196a92dc1210246034a6cbc06f1549032e065925a9b2b365c6ca81d2ab9f1e7c3f6839cab9b1a6c34c859a82170cdc08555158c465452ae5c53d0abd572634e86b8ab8f1a7443bc3cf10ee57160e484768f3717ec6bb410b80de042c3cd924eab8717d42fc9266ab831d7438d55bf879e4eb2011c023086956f626d806507c156ee34e84e4ab730dcc70755b78ece157aadac60b086d56ce2ed874eab57) (ReplayFast.packedGroup 6 0x4e6c27344b988d61e7c0748549173612e439e873f0cce11dc1e784dd0d271a841578bb089bb03a440684dc897311ac2a384af0a2a07040e28c2d0d3a1d3a235c79f01d2152c2a3854d0a92301c4cb899515ce12e4607868b0daa1a4c632938f084e166c235847707a2176c6108be50e9e0ff460e446b8a9215343cf8997132a03a425c8c0f0d261a2c2a58c0715ce1b54632938f084e166c2a381cf08d64a342088c6689731e7c2a685490de230343728499145e034425c879f0a92153457386f10dca152c60380e9084e2e7c5d9c5b90c552e762a4854d0c7e124424c8be5145e0f4463646f195ce1e7c2a4854d0a96301c074872d036606b43948c9b15ee265c4ca8637189a514c0ad8cd50cf22e2c34d85f1249247bc5d98ccb0c360dac378886310d61f843fa834507460ad45e78b9d19b70ce454a4cd599ee166c2138516999717c4659c27b23dd326e3728ae70f3e15242a681691966326c66582ad0711332e2978db6993715242a680e90f3e152c6038637189a2b9c4ca89972626492421395cc95cf1e7c2a4854d0a96301c29b8539181e2bdc5738c9b19670dcc1568bce993703a43cf85490a9a152c60385370a722b9c57b8c0f0a3619e439681b30e521bcc43487a527a2326a573c79f0a9a15242a58c070a6e03a44ca8997181a126451780d10972109c34486912b9a3194a0884dc8f3f157c573853117de1e7a573ccb301be157c28d921f24fe4b040dc81bb19964c442988bef15cd332e2498cb38abe03a42a584bd0a62204498483cf143a021c5ed4cad8cce19a49194ca799b6113c6654ca182ca1b841ad4c8b9bde0e820bfc33302fd30266058c0910ed317e2e99416989b16e42da865a988711446564c23943e12645f844d98e7a136451644e781a2073c0e485470e9e139c1dc83d708d60f3c2a48bb10db233da273c4e70a1a11c25d8c9790926226a5cfcb9f17612ff64f48499168d13762a38b9f09ba1d3c2848bb198be376226ecc1d089e308a25cc80b09721b6431b951909b92e7e2268cfc973718fc1eb84768b7716ec6454877ac0257f2406c3bb0b722032332d5d50cd219940e584e28db303a42dc850f8972137670b84391bc912e621e844f1b9110b639b873510ed08ce2c4858d07ae314a074c0e90ece08ca1e9c5310ac108ce0748233042314c42af40e9885a137411980e90a9a152410884b907720f3c1e983d1132a33dc26284cb145a146c29b8539021e303c57b850f084e10a4234859b0db2573433b46d98a9215344ca8aa5021e1cb42a381b3035a1ca41598101271200ac5d98043008e0e54162841b17162e741ba832926664a14ac9450f8a9a15244ca81ad1a9a202c5d9874518ca52a49c444b9842210b411984b908524b8a25cc23301d2137421684130a9215344088997132a132c28786d9008612e423b922f0e8a303433b849902024e0c51744b9808612e2287c04318ca11dc25cc0d101b20202108c42d09ba08cc07485470a9a15241de8211082612bc4ca84b7096a319423884770852143c28181bb039e4df42674211877a10b426e8233042203a42a68549079e0f444ca84b518ca166c213880b01a212e4689840f167a365c6268439188512e62a68549113628bc1e784b918a5057e0af802a885b10b426e823301d2106c20985d30a92153c4c6898f19ee15345fb81ad267212bc26284cb24ee2e6c28d8537021e2bc46018b9f1a9a2ec49c482b517092e7e2a785490a6e300c4c6898f19ee15345fb927715e2043c28d9339173612bc0d692190a162e7c219858f17fa004c5c282cd06be541c5d84bfd8a9e15244c7898d0a9a2fdc9088af4973f15242a7898d131e33dc2a68bf724ee1a96008945e885b153c2a4898f131a15345fb84dd0466084407484af0996010c216840f1bbe344c22784511c921184653442d895e529c9db84e10e7a1a940e092110b3610b428c44dd8a9e152426e8bdd181615242a784dd17ba2ff42e98b9e97fb15242a784dd17ba4efc5ed44dd846613742578bfc98a731942388477084e0724af1859a9817302c6ea83e71be9302e1f783fb1b8930262e9941717b52ff62a6854917f913762a6854909ba2ff66508be497b72f6c6ea83ff18a52f6e20483fb18851376119881109ba1d1439f8469279a138a26ec23315ea072440584dd0a12131226ec23315ea07244058429026220441ec83b9042232cc26e8e2324e21ddc3fe8211196615245cf8ddf12f216b41df802d005513764088af509ba0f5c2a381cb0e9e03a43b285fc95eb1a742714a2d838611ac28c481189c2137c0e4874508ed08ce2a4854b145a26842a78bfb0a9a301c4d1823301d22bd440894b92b8a13825e6c1e924f92bd6119846715ea1524516854b17d60fec20482330a9a301c34e84e3026a132cafb8c4295eb28b42a5854904661534603869d09c604d45f58cd51baa0ffcafb8c52945b2fbc57a879f8a9a152c605879f24fe2f3498b95db14592bd61198a338d3a138c0dc830a903b4d0c1d0472fa6d20e82011c0230b3508ce2a5854d046620743978bef18151cbe119927f0a9a152c40e8bcd042232cc39781ad0f3e1dac604931715ea0dcc51986eb261528ce2a6881d0a9608cc3cf927f179a28b62a6854b262e2bd41b9876b18121cb40d6861d268d1e7e93f854d0a962f342af93092582146c5168af506e6))))) (q (q (q (ReplayFast.packedGroup 6 0x2f4a69fcb3b09162d1a696c4311f25346e619810d244d12ce34e84b29a2f1d1439b86c0990b0354642459faaea54e4839859f20e1344e343868d0b3534365c88497140534263b48b9c94ff2a3c1b58a7e97530dd45d44d038eea14ca680c195105d33f622b8f3299eb227c4c8c48113212b9e5738cf51f49332e2278cca99eb2b9c2278f7e99b70f8c2c38436999710f48da4cc98d3e0c82656c5030a89329e2a285030995328ea4985449937120459c4c998872461a64ac43908a23e32643c33f1bf6094a642c42b101531c62d88d0098d71c4c5d94c6789162a82629d49f0101313631b94f89887073cae44003a5de000a619c6a9293121de43b9074985b097436f835e8fcb0dac15a93a10fca0c22420c141108130760288c1c9847130c7e546a18d42035a5fdc05f17f5308613182a0983b08eca0f4c118c26142421a4c0d8a125682605c65f27cd302617182f505f23f225a6cb4d05c20bcc8844b4d9fe60b6c7eb4ad3829e0db40bd4acf969a48aa377c24529190a165678adb2a462b4a138c54f089e38d413b844f1c6a09ec1428d0d1b4e35cc01f85b1089e38d46d9827118161bbc19f87af097a3872138cd0d1b4e35cc6d9844f1c6a0a1401f85b11932087c1388c091aa1302e22d8e2a850b38ec22882848ddf09a46a842859a1a113c71a8c990dde0a146d946ef889e38d41388d511b4e35cc33082e3007e16c442a833f0f661ee43d787c3107e387494f8e070c1650643778e2a98130cfc26087af1c39301e2c0862a97ff133c99f84ca97f717545fbc29924c51ea61c781290f5103260648aa908fe2a7a064c47d01912f6e3aa81510a4e383a5e3c7512a4d2ec62028c32973f1da466d42bd8cc20cfc15e4b9d86722e6e34f86c09717161c2c782cf29812bbe5778fa7089e3e0a5aac45508a63e02582c43f08a241a2577c45108ae4732573c45108ae4722561c60b086908861108c6a945f525c0e94a2d945a3d4421c8f54945b114421f9146944b081410082868a33113c28c48778412578488882e12001214e2d885a5229d204601b8213281602ba3cfc457089e3dea396cef523b91ca62c985850c551bc62c885830c551b6610295b08d43489c9054693a5524adc3ea4665872e04bca4885f38d3e0c722f6d3650339153e2f6854f19ea17cc16a8d488be717b42a78cf504de0e5c9f18d87046a0c0c58245ed9b4e358a2a7cdc31992369c6b18395037a071413982750a9e36840ce8c8505ba05b4561454f84e6098c6388da08a6717142f6451988a211347d14511aa2a1c72287c1fd011a0e3226ec11b08d751fc03d43b39bb6155c1d98553087249bc70643db8032340a1ebc4a116710ece65183b3286d08ce2699404839f1a44344859a836707a405d81a2835b174c1ed40e9846649fc0e780e90cf21cb42a7854b036606b439484dd178e14442358bff07ae0c2a235c1cf01d21c4c287926f08d50f5e0f68aef03e2289428d837301560f5a288d5b70465137611984dd095e08cc0e7853110a5139e29a932089bb0f4c0db85310a2a1ccc2af40898a660222119c233039e153c2a5854917f6263c4c6854d17ee144427383d519ee137457880e90d3a12bc34493a7170a070454f81130a32145440684c3194d11ae2358c431bc9057e0b1815e8b770104afc44e78a92153c0e784e717b914460e7854f0a9215345fb869d0a9e15242a68bf70a964edc5fd44e7839e2f6c43b8cdf181511ae22b846a89bb073c2a7854b0a922fec29c80e9039e153c2a5854917f632b40ad8233131e26342a68bf709ba2e7c25c827b0346480c0f492c523e5137607481cf0a9e152c2a48bfb195a056c119854f0a92073c4c7898d0a962fec0748b9f1a2e12e42c392611a3512e667b880d0a2d11ae2278c8687af4e2c37941cf839e08ce34880e8839f073c39a846b296210b425c84dd07ae1cdc2a4823309ce1a842cd8427101603446fc8c2289cf1d940e7446b839e12e42a6854908d6139c1eb8995132e13749c884270b362e743b28c0c88d7139c2a684b90a9226544cb84dd07ae073c39b873301d212f423584270b3614446048be48a2312e40e787370a9a15241e88477082203442f98c9489cf12e426e80e90a9a15242dc8b9f098614e45c58ca715ee044c55244dd839e1d9c0e784dd0e6e152c2a487652b8e30442488bea89bb152c2a685490ece301a25cc767039d11ae2388a2d1015073e0e783d78d1203a20e7c1cf0db203a40e785b909ba0f5c25c846b0f3e15242818811079e130c29c8ca709b32ba45be8113152d073e23583d709b21e7c2a38549039e12bc40883cf0d2513661de83bb077234220e7cc650466314c67b859b084e202c0e784d90e9d0f5e25c846b0f3e03a42a585470a92268c4d084bd10220f3c1eb8beb09ba31942cd869d09c607240e5880b0c261d3a25cc46b0f3e03a42a585470a9212e44d084e70a220f5c23486650b75137626e80e88a2311ac07485110cd22042288c54b0f3e152425c89a3134211ac2888c6508ee072427380e92bc616ee4068b9e8a2303a42a585490b6a16ec2088bea89cf1e7c2a4854b097226844d1846b01d21b642738d6508e219a463244e781d21a243cf84b90db215242a589a1134631942a484b90f3e152c23583cf10162d545f544b988d612e4257851089bb16d443b44b988d61e7c25c81c308da) (ReplayFast.packedGroup 6 0x1c5c2ca858318460c8c1b085910b160d2446288d3116621ac3f2888f06ee22da1a4c2bb0fc64b1c33c871706460d843d0834891e723cc4cf811317391e8627b851b10d621bc3d084eb0a7e26c2611c32306c2146c19c888f130e21bc3d0853f177221ac46984eb13612ee646484eb1345261e1dd83bd1a9a14e41c4486b8a3613dc9dc86cb0f42568c29f88cc8f4321ac47988d31352044c0a882fd0f424e92435c86b0d9623a44648113296e2182435c7552b461bcc452886b0fea2182437c5950b0616442c588c51326267c36595a28fc70aec2ca85830b22162c3f188c507722ee4261886f1846261c62b84451ea60bb47824c5787720eec80182ed22a9261e1dc914505da3fd2437c3bb077a134c4c3886f07760ef41768f091ff211148024bb987760ef45dc8c5709a6476c7cc84452379315e1dc83bb23a23e2422291ac97730ee41dd8bb918460bbc8aa8f53088a4512611c3b90776419c83b84451e352ee61dd83bd09a6261c177886f90de41aa4c3c3bb077a456c7ab8445229124461dc83bd2246134c88c490787720ef481e84d320711f8e15d851b19164b1c33c8717120e13ac3f193170a72268c4d886cb2b460e0444747e389da322c48887e3130e2e761dc83bd1f9e134c7e64987877604fc62b491199164b1c2ca87170cf2146c01483bb077a0b3c6a68911022623a447986cb2b462e72488cc8b258e165438b8029059a1a7c33c83bb1772261c3cd86f112220cd48ff4bb98b2a00a41678361173a4ed419994b6973b0ddc447490785760d8428d859500520eec1de8907059a0b3c1cb869f177235341a6899f13261b2cad1888f0ed22e741bc88e50226075ca5087510ea6266c4cb85512539241e15d8907206e43cc88882ed1845241e15d890711ca06642288f431dfa0bb478949078052005c0b48113024a3f1c19a890685770aec645c1991c39302e01b8c0a98af3d0c22290f4925f1a7c9e147e387720ef488684d322150aee15d92c6894f1f8c9944349874e223a15dc3610a36165401483bb077a19e438b84c312720aec16682cf1a9a0d2449786cb094e0c8c19c88af111e1d540ef8c8a894f0ef41dd8d4d125e0cf46fa892d0772315c26984a7193234448268c951f6534466fa892d115e13b475e4c9987720eec8a28f7520ce43a48d18ff5027e00dc08d9387253d315e1de8c5722923fe464ac13f115d315e1dd83bd07f63af4437cf1f088a41f215dc2bb077a37d435a892d192a134c886903d223e315c122886f1d5d325635a83b9221640e488b8c57048a21bc75642bb877a326468884d3192a40dc7a38fcb21e600dcab385770f1e1e4c40787b9057612aa64acd11077632547898445207534461dc83bb2226442c2228f4899330ee41de910d207a445464ac3e91d792b6e0e3874e929f0664092492b8d3e0c6a2ccc15906ad0dfe1f383fd23a9007e2cc83e506fe007c00b80848b3324ac4a780bb0b31257e4d88523134524ae0148017077a24ac480494f877632548d8843f1ef524ae0128017077a3874263892b129e02fc4af868f07760ef4a4f82ab0a8a223c6a6893e92bf0eec64c9176929f160c2c883bb0e5a1c4c315894f12be0ab4447495f87720e6c4b1895e929f0eec7b5493f9baa2b6a495c279077609ec7c94901824a132a437c01f002e0ee435a93a88b334afc1bfc3b91dbe54ec70b837f1daa41b42cc89009027132c38b84c68b33091443791c086ff0dfc70b881286ff54ec70a892b06fe166416d8901048a21bc8c9827904f63e721bfd53b1c2e38541bf8d87048a090411b886f22c20c34869486f8b06162c688889100de22fa2ccc5830b16361c1228237224a429c2fe82a725b10dfe2ca8029059a0dfc48082370b32429a1bfc59500520b3449f892b07760ef416a82e305b60b8415a8e0706fe358c8038fe11fda40341d384f9111e403c928871712f6261c29f875511c2110c437437f927e24ac15a894f1c0e0b8416a837f130e37d44ba8e1d262e22fc4bd851f25e93876014801702490dfe2ca8029059a005c1bf81249c2f160c00b821490270eec836907f088a110c4098f209c2b0eec76a8ee508861114777827d1cbd25b639e871c92d30ee41dd8ba692c717ec208488f8772258c44794d51c2a48344b6488f92c625a424b888e9c2b0ee41dd8e1692c70ee41dd8e1512c638444b68e1789322e9c4474e15890211fc447937712d938461dc83bb1bdd38366048b4c9c1713ac6fa898a9c0f0eec1de894f1a9a25da6ffd027048a42ca1c2c1eb070a4ad26fec029002e0ef409284c69bf713ac4524df58d3a52c26f7c63708e137ae0ad93989bcb036c8f24ddf85ea40fa6edc69f06364b74a604dd9a80651d26eac37305092b6e1428adb2819374683a915305da40026e4cdc905ea2d326e4cdc91f7a0b7c7d54dc985ba0bdc82347018e1a1c043a74dc586f64baa12dc16104b5370e2448b2c9b6f312c7234db386ce4f4a6d7c45d088a38526d5c5db0d3a505a6d1c4010a9d368628684cc9b2f120c5c84877abc221da58bc33306522c5a6c4c6070c121d3a6c3c5b1288535ce1ea8d658d52534a6b1d0111f6e0b8c7e84d5185de0b9c8cb4bd78df61c042674bb98d3e4f12580c75d0d812b665eb8b0115b20dcc5dc4b0186ca2c026a4c19726412f465e890730872420a5e8c44f087a41a2546ca8d17a2)) (q (ReplayFast.packedGroup 6 0x14bc49148af923e235c48b87278a5653c237cc63d054115762ae86bf0d3e0cea37bc6f90e4e1bda454c2c306bd1a0632194da800b19840028680914b005c347873d2b8630da451c23f048a4092014c4eb005122760cb80972669225e2e285a5047217ba43fc03d10fd224634d85e0911f00f407b887fa7b60efa401c8031dbd21be2a280c490d709941af4855802e1b6c36f95e8906b23ec44580731299200e1fd840907de3b423f1c36d16ed1bc685d843f1e611ba610382050dc20d7a0ecc1db03b222322e1c4971105165624b888c8b23125c450458b9a7a0e722c1c5b30c5515e62d683be8abb1d94a11454d8e7e1c7a26bc76907022a52232c69f063d11063a9855c884b1cf438f4417a3c24b348dc844b1f050ef6699918b22fa11048cd43b983be55120b5c5a3082e170c921408f86f21662014c12b118d007e1d39568802f007c6fa8016804b0c9ca664017802e009401489972642005c6fe4029802e37f400b83bd26422334262802909da223c047897a8053005c6f583bd098a4c5c33c868f119a268c49989b10d96257cad14025802e0ef42ac84c50cf200a4012816b09d637f43478deb11a622bc5dc808f111e4ee419888a882d700a40128017077a131433c8dfd0d1e37ac4cf892d1326147c437888f011f07ac1c087690772135a014c5950b0616442c584e909de2312012c54d12e9005e6fa808f004a15e401280171bea1194047402582d6005c01488b712d200946fa808f09d612244684029916e005c0b589ad12d211fc012c98f1c16230a00bc53f0052009400b949f017d0f0e1b98bda87774aac26980fb0cc657cc25540299c2e0eec0148543077a3874265402980520f0c40143bb8052200c1dd871307870eec378816b8772258a014c02910060f0c2324029900613ac27488bf10060eec1e185830b2220d431587e310060eec2c18591106a18ac38c84250e2613a427580290dd221fc055816b05b60b7c79446e992d21ba241ac3b90822200c32a83ba8af313a42a6c4eb117d135620391a888cb25ec27688cc87870f0c40143bb87720ef426a85790776112c2328f7889ab0ee41de854d09aa11147cb84d31f0d11962698f7487770ee41dd83bd08c915e622e844310a915361dc83bd2376134c8d543c387720eec2a68e1126ee14fc298857909da229446488c310fe0f0c20f80ab1f0915e62a688350a624ddc70889770af225c4448841f015621522a6c7670a9a21ac276898326121264448486b91a24c2424c887e90ab0ee41dd83bd1f0a134c7c5483587724ddc45948039bea023a374c47d118515e629f88e0869311148c6408f8dd2239428d808f111e0d244cf853d0af10d262ca85830b22162c1b9892d118a044c9da936906911f961b993a526d24ed2047c2ab011e49fc4cb408f8b22162c2c18595118a13bc45b8974805337d4047802911ca1ba629f8579932e240423e898a89af0ebc15dc6b5082100a615d808f0af210943f2880309d61f9415d808f0af2109437488af0b2a00a426b82cd173e223c1b888d289af241c26b82f509862442401c9b112660dc444782ab055a227424c89ac8fcb023c2bc87e38a861ba66fd88ec89ab0ee41dd83bd09a915e629f88a509da23842a6d49f116d13568ec84d3239d023e6fa82bb0776023c26a87670a7a14c44cf89930a9a15e44c5841f262a3d9c4cd80ab26ee225a2bcd3091c22225c24c899a8a9b0dd449644d7973a0bcc48344d589aa023c0b48df5057614f426b888f252615341ba81690b2a00a400b8339115e049416684ed173a05b40b5454d8b2a00a400b833911a624e409282cd11e5135e1b9836f10d613b43b3816b261202ac45144d5857610963f1894311d1023e6fa851b07760ef43f2808f132e264c0ee8d4d0a6e254c4cf86cd26521d4c1b693890fc2043c43192c70cf21bca047c7e505760ee41de894f09d2023c474816b084a134c78d82f505e63e242618f04884b3c7c17a82f31f32130c784416b877a05ac2698f1f1d7a3de20b5c3b91eea3af478d408f89d20ee41dd83bd12ae05b4047816b084a3af4232d1af09a6468a212c3b907760ef483b84d320f905ae1dd83bd02d6134c83e900505ea130c8ed416b87720eec83b900305ea130c8e8408f82da13a42ca80290772023c269816b09862e747d98ff50b6220d41b782e7059a223c19c8fdc82d7134c1dc844520ce46b417a8c0a811f13a41dc83bd130e130c04791d320f2469417a8ebc811f05ac0ee854d09aa135c4d4875306ea111404783bd20d637348de80370dd221549f387b30af2200c232842493530ef4222906b237a0bd401b85af27ea21524c3c16d0b2a00a41de8b9d1ff23ed475e836f05ce0b3444783391fbd255e3f18943888a0ee41de8942929f0ee41dd83bd1346353429b895713620db43f188e9088a250e8ba84d322e124061dc83bb12022e9c44b4901894238444cd48e987720ef47b284d31ed122de1dc88b3a57e104a435c37311a51f9627b81690052005c1de85450d1e24023f1c3b907760ef48c084d323090aee6fa82ba8fb71a7c35e42bb8052005c4a782ba86930eec1de92d70612254c6a689928613076c0a8817885771f8c19182bb258e19e438b8c2306920e9c1b0888f130e264c4d4894306121f6c3f587f710c2268c29f88e88f431b2c3aa86f286930aec3f192c70cf2) (q (ReplayFast.packedGroup 6 0x408406184432045030e00b85970b0a164c2c680228003005c3018201040a186c14380a50dd20cf42cb82070b0a164c101858d0b560004851936d0f661f0c94f802321490006374801f12ca152c103820506ae05241ac86c5067a07c400084fd104e1e9c0bb8795007603d406182130f522162000c66300021eba3cec93d06e6236a20fc8fd06e623521cfc01f03e2107c1cf82190f39107e103820506ae05641ac86c5011e1ba4100893d1282107c46d439f803e0e7c3cec207040a0d5c0ac83590d8a1ba410088fd1212235420fc1db0a4e2f6c4889346873f007c3748207040a0d64362835702b2080c0db81490e66107c46f88e70eaa0cac1cf87f30fda1fa4424879d0dea4c6c22190b88f3b146c28f856511d5107e00b8203040a081c1ab81c306b21cfc36286e9003e165c2c285930b1a1e7442e88c712ca008c85d841f10162582463c1db268d2176103820506ae06dc1ac87330dd221723cec207040a0d5c0db83590e661ba43ce885d8a3614b4293856513411e76100801f0dd2081c10283570c360a1c05281490f3a2594410c7552b711e76100801f040e08141ac83570c360a1c05281c30e7e07c45ed88c70f3a1f2c41080cb10ba258420e880a918f02940a4817b03ae22e200fc2ab003d1de615a90a082a7081c1018906811f081c101820506b20d5c39e949a803f23cc47182ad003e228425089b2803f245447a82ad11e6238c48c889f003e26943748959040e233c49a806f066a0dac75588d7056a251a00fc1e503e203042a482070406007c467893500de0cd40478e93125608644a3408f926a233c0f88391040e009c10080150d6a0ce4a258947021e04940948779118e054c4ac401f840e081400f893506d60dd44ac808f11dd2466479849511c5245e0f59362922b0ab447988e31227220c250890c9223186c0528286920f0ce449549018402080c1029099046e40ba47ac01d002a0202479c76f055a4b0447448ed8c560a1a474c2010b0a164c102862b11cb542414348e3935e238c4988207040a0dac1ba8955011e23aa471c89b003a080c00a88e311c2020474a48e19136238c00e8201002a23840408e7e91c7242c03788ca91c3242c0f8801d002a086411a8237128a020446bc3391d69007e1008203003e39da469c207040624aa468c7652ba11f966d98d7f0fc9233685a916b04724152427d541109e4f621d0c1e32a8907c60f882a7054a0e842a08cf49127224c05588e29193080410188c59bfe395472948c38402080c457cf2f1e2a08dc72b488583920a823f2c8990dd2222a36cc3672b59150623f849911250e8606d86430db10d1611c8f6e83e30d1446b88c312321f944918373074207c400e82010406005415788f50a822894421c655118915061a2854103e11f960f883a1068a080410287a18c4e0a1c2a0c2af2a110e860f882af07420d1446b88850156150449188d71186244c1c487e50dd224722a0c361118624641a288d703b6234c48b8913108622bcae743a1868a235c0f8851b0a4a14ac297891d123e248c36a876b0c4e1a3c38d434583e20abc442924b092e247a0f8c92103e21e844698917068a235c1c383a11226230c48c83631192150424a891e9193081c10088aba33a417c171910287431e841a288d707424c9c48f43a18f420d1446b83870a36248428e891d02b606cc464434592260d1408988aa868b230c48c891306de076c4908759115e0e843f587e10fe61e943d088d3122e053c96b88d1068a1b14466852b123d234e103820506fa4b52468c8c31232244c1b781db12421d6445783a10fe61e943d0820704064b5c15a851b122a234448f8761119a1cf4a92832091a3081c1018c331236230c48c836f03b624843ac88af07421fbc3cc802911552336461891912260dbc0ed89210eb222bc1d087f30f4a4b5c466851b0f4207c43b0827b0e35233628d87a103e2248424a8525123e24743b086d50e3d1e860f888c31232248c3d088d706e6244c46687f30fd61e943f087e5123a1ba448b83892652234445fc10f05ca22fa3f2c8c31232054429387e51155234646189190a5e4b5a3d0c7a1122622be46188af12311e86490892311862464463891706ce4f6430e88c7122e1b34461891906ce1d643f688490dea4c5c294891e83e324840f889230cf2230c48c82070406244c1b88495123e1d9c98b88d7119a1fac3f687e110921e8448e86e90a62245c2b29329056a06e466489148f43149c3d048cd918624649da88aa918f081c102837b0b3122be19888f483e307c446688d111ae22bc1be87170e16245c4898565118e247a457c8d1124207c44618919040e080410292d511a622bc14387130e0e12542b2891e91a32344469c8c3056123461c388cd0402164c10280bb050e1c4c0d992012a7923364618919040e08141b092d511a2245a0f8c921118624641038205036e574c48b81f1123e2334468c3631225233648988cd11ae07a446448cd840e08140db95d3122e231e46388aa9193128444248c78cf2230c48c820704060ccc46387f70fde1e643ec802918ee246c619891483e3230c0f882b0918f044c48948c5810255a2461c2ab055a221449084a124fe247a45fc20704022d3483248b7a186419411b8ece8dd3059437448b383e24c62457c759014a0a9446b8917115e0d940a78e0f254a) (ReplayFast.packedGroup 6 0x80410285850b2618ac14380bb269a03ac21e84ff1d99020e0478001055e0454041820b0caa09f4157843f11ea2322105c2af1142080410282872a124a1c24b89ae8107000404782af022a13dc00f8201040a1d5417f8287014a54240b4928702960d9c10587f30fda1e3442480830a0210f49e9408386ce1d54294808327a5052e0a5895485ff000404782af022a007400a827d0caa10fc04088c8843b080410186f1068a3c5a08ac201040a243c47d88830eaa1b643f68849022a0a1c30d843b1b6504564419509250e125c485408f8002007c0f88289011e045410e856711bd087610e801f269a0e7c0f882890a9508762bd821d11f6237417f8017003e07c41448597040216142c982030b1a0ac447a9287004642ec82d82371d8915ee00f81f1051223c42b3c39f0a97492c158439f840216142c9820501760abc476421d843a0bfe10085850b26081415782ff055e13f210ec01f03e20a24158821d02f6235210ec01711ea1b343aa8597040216142c982030b1a4a1c01190bb20b63b1411b8909110656b429187f3029b1fa499741158002053410e8115135e0d9c4aa4115843a152c157839f06ce04522a5c01f03e20a24158801f269a08042c28593040a0bfe05d88ec8523243c1b388fa843b007c9a682010b0a164c1028967043a0a1c2ca82af0c5505360478001003e05344b788df1296259c294801f12de1d4c36688fd03e20a241008203040a0874143861b27a621a43f4932f12ca056c29c90bd20be06cc11c82b10caa466210ec0bb0b290536047814d11e226bc10e81e7121e07c41008205050e0e7c4d9862d0c3608042c282031366504498590bb0472416a10ec0bb0b210536047875504161fcc3f6878d1092053410e8291014a0bfc05d852904fa14060f8889b0182078c071845309ff080410193708523023c3aa820b0fda21240a6829105ff14a447542918eaa082c3f68849029a087428d82070406480c14881b31992056c0f8820305fe0864798845121710bfe4a2851f12810a461008205050e007c0f88289003a080c00a884305610876294890a84170e8c9829548829b1d540478001003e07c41448201040608140a686f50c360a1c052820b121623ac05d82b1113603040f195ad09261fcc4bc878d01c601ac2fd956884170804102861b050e4c143f987e902964cbc041950903b30abc24a88ee81070804102861b050e07c414480bb0562076404185c283b3125c29c8898810700741008203002a42f482f823704723b248cc85fb0105052e0a588dc829b080410286cd12aa23740a582870c36079c3aa8729092e0abc3f2414b8176045624b888a811f000400f81f103ee05a49a6808f03b213fc0d8814f029a052c4a588fb10f22554432852d0fde1fcc3f587ed0fb21e943e588490a021cac36486c705260a4410c821d0436094c49d87c90f8a234c006857b0646249c105867b022a0bfa280c755040e080410288c70de6186c33c8287014a05f4087856689ff007c0008169269a023c0ec80270402005427f87e70fe621a4432894b12ce1b3499487530a5a1bcc280892905c6152a280c2e5125113fe3d2801f000205a49a6808f03b213fc4b38501273913fe3d282070402081443287ed109213fc4aa852d273a2a4c052810f050e186c6df86790acf249c60488bf2069152e0928fae83b3023c000816903b213f227fc52f083d13f6a4f88e883b3007c0b4934d03b223ec157817a83b3007c27e81d90a0214bc27f88fc8a03007c1008205014a1e5414341d9803e0abc0ec44ff95a61e8c3c5816903e2080410182af111a542406080e31e6208dc78b44fd8ed64bfc20fc8650fda21243aa814f040208146d989111c1d023e00f800102d24d34047895a873f0abc2c8408f811e05a41cf82af029e007c4b782010b0a164c10289b30eb2383c05288ec873f07c400f82890562243c0bdc201040623d4ab48201040a1954472408f8a36023c4a4817b0a5626ba0bdc207040615840dc83210e6a157a047c14f003e25bc0ed890f03e2081c101820504320cac84c90a1073a0d0c3f787f30fba1fa4096899d011e05ec4d385210a0226bc2528a3282f706e40bbc4af15e9023e28d852b0ac226ba000c01f040e0814374835906ae023c3628733029206dc0ac800112de243c4a489a711e20cac0ed817702f6107c27f417b904e1fd49279545135e159c4d9417783e20004487808f1292086400f896f0656081c102835702b223c40a48201073e0a1c052817b06de10f40bb441f8a3614842b289ae82f7076c101839d21821fcc3d2844702f50e7e000890f011e2524103820506ae056447881f10432080c13e841f073e3cc220fc001003e25bc103820506ae0564478836f126d0e7e2c285930c560abc05588a08003007c103820506ae05641cf800111be0dc446c400183e2007c103820506ae05641cf841f011e1e7410c86e9067a0804101837306ea000427e82870186152c3ca8f108a970dd410187a70a961f0c3d9936d1e651e9e1b987958b0a164c31580ab055e22322a5c203040a3cac94f8f3489fb09f40bbc6e9067a080410182052056427c06190d1253e1f0c3d9936d21990006374801f06e625942938375011e081c102835702b21e740bb800103b20abc30e896a82ef1ba410182050186426c221909c8003080437482030002)))) (q (q (ReplayFast.packedGroup 6 0x52e0a58205040e000496a81b50182081c102800125aa0abc993820a849b443c22b8f468187030c000820501820abc155820725aa4c9c0a9820b06c607da10ec0d11015082e4ac849512a907de49a84951261079e00b80010182165c2c285930b1a480401181d98a7606ca0bcc0c102f20002094c207040604a409588f918662412061c1e703b2000406080c3092e4c9c4b340c38186125c0f340c381860d8c49880c1264e00020f3c1d9018622341b188868187030c0a5c0c102d2081c102800125aa08043138287264e052a0ecc2ad0187030c103820500024b540dac88b09322562061c001018204541c280c303b224340da8b9f128d06d60f88207003a080410180150369076608a800101820e1406181f1040e00741008203002a126444181ab111206d615a821920360bd485686b5215209140408e9083572e7c0604179892a4c9c48540c3910e126449a40c183e20a24060829101860ac2060c001254a030208ac1f105120ac2061c001269e0306103820500024b540608115092a0a440608207040a000496a8959018623ba0a9c96b092a259a08ac955083a23aa061c36912690306103820500024b5410081530186030449d88db022a24f43ad81790ebe189c14380a529e2146c29087210daa25020bcc495128d045615582ad111212844a340c18186081c102800125aa05e40d580c112960aac156839c8183081c102800125aa07c4060821911f50306103820500024b5408a8207040a000496a81f1055e222c06081f68357081c102800125aa07c4100862d0f4225620bcc0c30356152410e800103e20e441038201040608140f390a106820ad40bc862d051a076498287f3036a04a43d088ce83b324d4000862703b105e6103820303ce428415a821d06860d040f880c3035615241c8820b049a0a4c3e7828b036a05e409482ad11710a2e3e787cd036a0c1c398424d818600040f880c1049a189c1458495113d0a2e155957e849b030c0ecc201040a0a1ca8482ab03b1082e103820303ce428415a821d0682030c10082050eb6082c14390c1014a54241578453092a383c477420b8002189c24a893483ef4c14935829283cf030c0fb81e703e20864000820b0c4e0bfa105c75b0402081414380a50e4e23520fbc1f104320aac156891283cf07c410c88fc8357079c0f281dd11be0aac44041798eae24d2061c153128a08740f88207040a000496a89550496030c0bc824d10f61b9400e82010406005413e890b0432428480f90c105720adc15a81ab0aea3a520d5c5ab03e208640fb82450062084c3d987b7071a1ec442380c700a618bc34a861f24b21f442e6417983e2080c79882191215030e00081f104060294485821908aa1bc485e85370185054e102800103e208040a9817912ce23ac0ed81ab11360abc4d5862d0eb2082c05282870c364c2c2f1869f2b31082e103820500024b544aa94f10a3614944d086d5104906ae0bc82050002080406f9509050e189c24c89aa82f305e424b820b029e06aa105c207040a000496a820a82f3054c0f8828f018205e444681d9855e55fa0bcc1f1051e03040bc81ab83b222020bcc1f1043a0a3c98287f30f4a1d6c10182010516407c10390a103560004102852b092a383c0bc80a505c20a1c31389348417082c445428f82a600040f88289040208141cf828f05610e7e2a48153040e080c0f88391055e55fc0f393050fe606d40938cc8868f244c485421d843a0ab410e83471216243415584a111050d1e10e8207040a000496a82ab068e2554475839f083b0da4498439f840608144709098868f0874103820500024b541558347073b2564250888a868f007400a808103e208041018205073a3a3c73c8ea5043208d47518339068d0e760f88207040608144808153068e086484b82b5110e01bc456434791b60da4492421d843a259c148957e843b08741a3836306ca23621a3c21d03e20a241008203040a4264817839f11d6242c0a781db120208d411c8ea5073a1fac3f08291068e0ac44d5872b01d64c2c22b8f3c873f0814100902f040e4374101909903e20a2414882b105fe240411a82391d4a438487280eb0d6a3cf48738037068b0b8c9f542ff892a2432148c20504021e84000428f8c4e239210ec207040a000496a8955040e081400092d5043a252c0f882890562081c102800125aa23ec0f8888b018223740ee82010ebe189c14380a50916254431b8291051e086449d82ff0fe61e34071806f11690bfe1038203249e0c8c495429183e2222c06087cf0f1a038cae88834843b081c102800125aa082e1578115892a2562047c967111a122c4b040838a4e4e9200fd54b12ce078445c4001811e000400f8083022a23f448788fb12120a44291841f11aa0e7c44181e3087a4eca08ac08f0002082c15781148417007c0f882890562082c450849702f626bc925934c8417007c105934d043a0d9c4468497262e259a10ec88b092e4c5c4aa420b83e20a24158817b883a10fc21e843902f609f48be417b8402081414386550439020e0008083003e23f40f8828904162234158849712ce4a1c9a6817a8417007c10085850b260814157896b0c5612541438967017613f2041c08f0002007c0f88289040216142c9820501060ac4315828701764d3408a890f11f6235421d841e822b007c0f882890562) (ReplayFast.packedGroup 6 0x51842aa85571bae371c2068e31188920de1da8836800700f400148579a5208dc61f485189a648f2427c03727cd211e17182f51ac10fce1f383f31889210e2a985550bca4abc3d48cd2906f09e463746178cbe198441b8d0a8c0318043018d050c2e339a41dc5550aa635f49578e26906f4fbc6754835987e04f46da47a18f422bb2413c4eb09de2fa2411d46b1bed205e13282a08fcf365462a813b19ad1f9609e813f18751f4e10b946d047e30ba3e8c03b285915060ef85408f9f35c42698d6a8f9b32d41718c7a8f8b38a41718d708f6f35d41708d0e8f5338a417c8d0a8bcb17946708cbb05c633022f2c5e51b020b8469047a78f4e10ec3d447a7a45a1e9a3d4c7a908aa09f4648420f80a2014c10747af8cbe19846e993ef1acd1ea6229843b1c311e9e2a9855724de114c22a8cae8f4714246d042b79be20ada3d0d4fb15b91e7642b8a4306ce29123ccc657102d1e5682282f929e51e3602093788f171d5429780ab02951de695b92a88d072f642758a908b4f19842d386ed0c061a0c42887c30fa6321a398c1011a011cae78a8f6105c63d0a392c2f91f8d1bde34e86bc8a8304aca0e408382a2020a1a3c541002a07c414482b124fe0d1a2a0c0150a8200043b28cb30bf6220c24988fe8de31d9c9e746e98376487a2a0c7250a821cc4240927f12c11506392854113221ba4392924b0e611ba639286f109161ba2378c7270e4a1cac37b876b0902224c4608bef0abe1bc428d875502951cc6240849713191cae00a88d48e4f00544854725802a220a37bc01511ed1bc600a890e8dd30054481406580ca387a36cc5f90bea07da367c391033d1b1e16791f68abb17ec2ae4695a0ca0b9481a467b81b200aa14fc35f03a60a7c97b4671895e4e9c29b94ba8b8f1234a3d43c98d960f341e485c708c620ec411931a8c5f0a9ca1c44ad81ee12b230fceef07fe470a1a7c34f071117b63a287370d7517469de8214841b0b9c10640298baa080c01445cd805e380a2e1c5d72b65005e00b8d128b77005ca8a459b802e310a0e7c017039d12e600b84b88b2f005c2dd4511802e1442011c0170045165600b8cd48b27005c67b4591802e17420afc01702bd15ee00b85ec8acf005c92d454b802e4d922a4c0172b85047e00b811e8a77005cae64527802e4cf2290c0172bd9140600b95e889ff005ca8244fd802e52e227bc01718c9107e00b92f2883b005c770439f802e4f021cec01725590e4600b937c870b005c99b4343802e4b4a1a0c0170e490c1e00b9288860b005c93342ff802e483a15ec017242100ae00b802a83ef005c2cd415386e621849a086f682171a7ca3b408f8ce2141425d4029802e488430a81ce803f3cb422b90aa802b000413c827b002a080c00f8f39089e3cca00fc451000209ec00a820308ae433200ac00103e20a2417f83a7060a005400f82b10ed6479c146401fa93e005600082ff074e005400f82af02a5007e00082ff074e005413d81f105120ac44b3888d0eca023c24e91ef0bf6257200ac203040e0c14619800105fe0c8c15e8361003e005444d8887112a4c143ad87ef0fe61e64418887d051a04ac27580291bc647f408788810a36488a00ac001074e07c414482b104f6005424e848b0406081c619828d024e0c1c08581f6860f07dc2758973003a26220fbc8bd1182007631b88d0802b00041b083230406081c619801d002a265404088cb00de04ac0a384ed12f217ec20d401f860a0bfc19182bd051a007c09382af00020d84a9f806b028e0d04467401f80020bfc19183a7003e0c141578203040e30cc13d82bd03e226643168759060e3bc422b8341092a114c30e81f7029626bc1c388ea868312544654307840208e43259466860b000415c82ff83e20864469892505fe22241828331127a0ab424c8946860b234c0f8821905fe000413d82bd111200741008203002a22c4040806f1d3e230c22e8eb685ff234c0f88219055e251ca4f849512890af613c8000828f077c0a342b9874e0cea15bc26f1a2a08f467642919e5e08e47ae428f838a2b6a146c207040633220bdc58102f50a2e1cd893e84970d846e4420b85be0af20f3c6d52a5d06d60ae88a8835718ec64240d3802e0a240f880d282ff0db4a98417b8b12516a0bccc012a9d0536aaf8c6c8297077c0bf411586ea52fa061c245246903061b19522800300040608543002e052c08a800101824c9c48585970b1a16142c9875f0c4e497401180c302f605e20a5c001022a1d7c060862724ba0ab4157814b018606ac367851d092e223444193050fe605ec0a641ab892e22620bcc0c32316114c8c4411582f204540f380c3040606ac06080bb0de106ae10080c3035604540f3905b018202ec21f8f168357030408a80bb04020814143861b036a06ac06182350472082c0f8893d128e18b4427420b8182000410382030d3e0c842a19202836b052c0f881b50496045406f80c3018205a400082070402080c05d81790432428480f8f31056a20442d7868f218505e60bc890c836b06ac08a814b0186030400081f10722081c1018205213243746a28219060a0c0c47e890d27b2079c31687590fd64d8441b86cf121106ae15581158416052c06181f1040e080c4868935022a06d44a3411583560452105c4990296045406181f1040e080c44181ab110e22240dac2190ef1)) (q (ReplayFast.packedGroup 6 0x31ba136c16b044a342c71482f51b6108963d383b3094a12f425f884282d700e43d383b302d6089425e93ef1b0108960b58039044a36042de8039042a359c0248c7b0aa6155c22e8d7d244a11146b6422582d61d040e385530aae098c1ae82250b6e0854008801300920b3c41c858f196a37b421b84451c3508963a081c704c60d740b5822528ba00d41408ca904da38a46ac8c631bda0edc07b81fd011a083c980885e85034f7c94588071bd908960b5822527be22e2112c741038e098c1ae816b195209ac13f826d1c5232d46ac8c631bda0edc024828310be174472787f91a861efca19823f044a197418082ca84db16f4331416b910615542a982a9255e0a04a2e82f7078e320c1368d4703fa154c2aa888305524abc140945d05ee0f1c64182831b7a36c432f83b7195209ac16094330ff205ac1e28c3e82d7154c2aa888305524abc140945d05ee36c432f83b719524c0c6d2857d02d650a46d443c78aa6155444182a9255e0a04a2e82f71b6203dc32f83b719521684135803504c6351c0fe808d05821eb4006820f187e4a2c6d2845d1b790b062a985570c0618146de92251b590aa601c8d6105ee3302140c5b7042a003c450804925fa220c458828105ee36c461f8da5190636a443483b701ee16b402983bf0ff2143c1318d46850316dc10a804911063334634845d04ee337213fc2a904fe367c1408d8505ea0bdc67786cb19850a06154827904f631fc6ce845d1b1509fe3a382c10552154c2aa80391aba4abc6c988bf1986071c0e881cd037e365407b87470aae4f146c5803d04fe33bc1408cdf1b1a134c1f493bb0ff21ff43b9880f103612ac278857308fa0f1a140c5b10f4e0ecc2a8855318761f94201888f02d2151213fc2a91b1600e46ae86f30f6209fc140889e8f631d040e38d228de716d4331d3f1107100e6154803905be0b7416d86f30cc6330c97d8cee8de7338469087cd2701198e35a86018f4e0ecc0ffc4c328c500e615982a900720b940ff8d85186237049ef8c3f005e1ad46548119047e01446da8835081a01ec3c18801078b217c6d241ff80720b8417282b3055207440e681bf038e1d1c0ff831d1b3e33bc2de83c5195236543008d2707eb0fd4aeb460185524bf461d87a7076612f46c9860105a63632300c5bd11420fd6007821485a70fdc44c41ff80720b8408782b303fe1e9c1d982d3195209cc2f284bd02321edc685866307ea180461787d300a210342e687831002217c67c460199fe1e9c1d984bd1a160edc13585550aae38c467c83e5007a168c1df87f90f62180444043f587ea2262169c273021e0acc379403985660aa416980391986518c13986f38d6a179201cc7a70766130c37987c50f9a066425f92411a16343c13c8c6f19f216b401c88371142211c67f4837801e4e5a3e6d2411a411f163d383b30332130c25f82b305c61f1471e8ded0b6200fc41b87cd105e006c4508e05108f0fa4aff83c0906f1e9c1d984c31bda06642a885530a8a1c64403c45d1c9d1bce1da87a70766130c15986f304f21f32379d381106d0b4e66382d3108e33cc365d24128b90b4e45f8cc685530aa436592fb04e61bcc16b82d3198d1bce15488cf0b6e085400986cb04e61d040e3826306ba20e497d8d6105d23302365c2a9119e1b2c17882eb24824fa2365c2a9119e490467082e91aa90aa6464888d11a622fc3d383b311a612f415488070d961dec17685550aae232c06b8cd309a6333a365c557047a08ec11a8ca91a1630bc2698cdf19fd0aa64038327066a0c8c0e685550e8e0aa410b831f14f50aa64698679100e0cc419a83230f4e0ecc2a885550aa6155c46488ad06c21c5c5528aa3153a2a2455386cb0ea61bcc43187cb0916032c4e182a914c51dee68584d30ef5201e40388d38646234639c87470d79201e40387a7076612f42aa88d305da343c685877b027e2342469c7a70766234c2618cba91a715542ab83230e8e0734469831f01ae1e9c1d984c319ae333c66683e91b0d234e40381190f4e0ecc25e85550aae22fc46580d7248e234c66b8cd3199e30a4269814114b1234e4038119117e232c92387a707660c8c25e855505da343c685877b0fca23462698a58919732f41768ce2900f0c8c3d383b3039a1d1c10b831f1192232c25e880705da0b54a318cd719a6330433582cd0036333445085b1007e333c1f48c5b10a1201e1918747039a085c18f88c90f4e0ecc46584bd1a1e342c65d813f05ae33ac33582cd003633e446788a1100e33fa467c3230e8e0b02465c8cb1a420bc465d48cb85da0bbc67048c98646231e3a388bf0e721af2403c3e910a2201c95548c39bda361c1f283e910f23812460c047032e513a45fc7a709860eca45ed2db046122e613a8cb4916b0b9496f48b1916200f40198c28916333340178c44915b22b44588cc305ce331a458c2ed05e63612456ccef19760ba467948a99a16336465d48a18aaa155c44d489f98fe11746ce489b8ba60f8a44cc4d310a250bc9fc4895855e021a449c893066a0cc4542489394ae0ccc59147e783a207340df81c70fcd223668782ed19ad222e0218124908f211c6e082db1b0121ae4358388911317542fe488797e6209c54d4883a4824e02440c27b1a3921f635a8ca890f70fbc6e348798aaa155c0d64869987e0fb46d4485d88160fc44118c5490b3) (q (ReplayFast.packedGroup 6 0x6740b68a3e82d701e465487a7076603e426188b101e600e40b5820f00a208ec1128cd70fce03dc26e42258072154c2ab8c1d0f021e0c3c988010aee0efc2d48cdd244a10e4668420f81e61e9c1d984c3116201e465480f902d6083c1db80390aa6155c66b87e7288e03dc9648053023615bc2b685690b521e3c71c8773101e0e3491283cb095a108c704420f828207fe01c87470aae29ac536879b08fe29ca0b5c7a70766130c01c8ccd1bae04ec2bb87910d86206460e92ab188101e63d383b3097a03cc01c85e300f251749c0816b1bae362c4588c451ba604fc1418577047a083c235416b80f21e9c1d984bd03a207340df81c702d6083c202885f047e200422487830b9a36520b5c03d007230ec6288c551abe1e5c2bb40f384ee09d40b587390e8e1ae49ee801101e5066e50889d1144503e61f2887901f105ae2db88830f4e0ecc3a087390aa206fc0e38553042a012413b8273033a1ad438e854481f30fcc2878df681e7154c2ab8d2c807305ac13983c501f205ac01c87a70766043c0cc883701e633ac67f8731078d03ce079828101f205ac3d383b30a1e066441b819b03fe318c62284670b5e00fc9c241ff81e60a0407c816b0f4e0ecc2878199106e09fc01c8225114235ac6e38d5b03fe34c2112c19b26a903e614080f3044a066c0b5827f00721e9c1d9857301f235c442187a918a2066441b873107ee374c64b83b51ab607fc69a40f981e60fcc07982810ae6168411280f9046605ac3d383b3079a06641e44233995208cc62243cd8b420a04428822501e615cc07c827f00720f3441b8d671ab634ba1e6c5a105020894079857301f20f260cd8ded05f2333207cc19b09960fa4428816b0f4e0ecc0cc88370b7a0fa4269803f27761fe4407865f095600241e6826b195203e425487fd103620fc42885b104fe00e42788d5b18360f342e487a70a8e0f22278c3e9079a17243d3854718320f26278867d0ea60f222dec19b04fe00e46c08c631a8608cc6ad8ca88b4315cc14080f30ee61fe42d085bd007e16c4a1045a190121e0c14084d30ae603cc0cd85510aaa155c2f285a119c2318c09e802f00a60fdc5528d39153916860b5827f05f216bc61485a1191a32f22d0c03110121ef42d045bd90121ef40cd816b04fe00e43d383b3021e066441b8ded188a359c2d780310e6232241da8d5b1a5e168611b91f88ae733e414080f3185e0fdc1128d0b09a600e4675819b1a42185c0b5827f0f4e0ecc9a287f90ee6203c4288233291e338c6548cbb1ab6066441b450f87ca0a0c65488791892100c6e34467a8e23124450889719510f1e63788a1076901ee018807b27750a0601c8d750502335c080816b0f4e0ecc0cc80f318aa343c13f8837105e32746eb83b51142356c6fb8d3707e607fe11b8d8681e705ac01c87a7076607fc0798d7519ae04040cc888a81e70f1c112819b099608940cd816b00721e9c1d985550aae06640218125289e03cc6c08ceb1ae2359c32f85af007e12ac3bb87fd077e0f941f48e311ad50f1e112816b00721e9c1d985550aa6155c1e3819900860494a278837004235d46b387cf19b610e46b643c783fe335c0cd85571086518c2698cdf199d0f16112819b09950a060cd8e3d05f2343a0ffc19b044a119a0cdc16b04fe07fc0cd82810d6a32a413583c519f200f42d183bf0ff61dd42f4864b11010f16139816a850309fc140887d05070f9420088588503066c13f8d0f1bae1ad49ef83c51951066e1408ca90506066c1f2885908020f162028c5483370a040cd803902d607fc6548119050609ec11c85a5078a0f1c6138c9d027a502403dd27500f50f1e11c85a508ba20ec6308e39198a04f45d880ab111d0f166228c891bae379c09e94ad05831df403d428385060a0465482c1023208e42d2826b03fe00ec9ab42c187ca2162141c28119520a0c1f294610802208a141c281023232a4136c2391b0d066e0b587a70766066c2a985510e2e15120ffc7a70766130c13f86b528c505ae3d383b304da0a0c0b582c105e607fa160c26d05060464654816b047236d46d282a98802361a0b5c16b0aa6155c67c82a91a3a489421c8d04855305ac2278cf8850709b4140c6b504fd09b6140816b1a4237041548e3d00723604136827f0aae37b401f88c30506318c66f8e0507d24eec3fc877310a20f146a14283850205ac6908dc105520bcc67080391b0209fc3a081c7046e0a0c6a142a985e600e46c08ce10f4e0ecc1da88c119690a061408db505020aa401c8d6102d633cc17c8cc704da09fc3d383b30aae0b040218cdf289e36a40cb8c831b4a00dc1f493bb0ff21dcc4288d29078b016c6ad42c185023694140816b19e630fc20180391ac209fc1e2830d05810f16140816b19e60be46638c3f080600e46b0810104fe0b3419d8589054608b4160c8571b0d01ee0188051046e01ea154c0391ac205ac67982f9198e04043d383b3076a0aa4641428182d600e43d383b305ea0bdc6758cbb02020a041da8c6f0553065c417428182d60bd467c82f7197600e4675827f1a1e0a043fc87730582338c6ad800f05510a0601c8ceb0f4e0ecc9a28c2f00860a02160c16b05ea0bdc687826d19760aa40078043114233fc741885085530bd40b58cf905ee32ec01c8ceb0f4e0ecc140d44f032e0a02141c30d25661e149cf428188a2) (ReplayFast.packedGroup 6 0x1af2272c5d32bc5072e3a481cb09c9187e30f840907f63b6a41dc40907f63ada40cc73d103120d629d86b8906710e47c74823820e12ea40cc6190d451b863709454901f18cc0e794ca8273006409c480980ca0f82403c5730455067e0f4819e8e231c1438847ff8d46074a3fdd05720660b947d647e78eba0f2a3f2c28304611f4e18a81d28fa3182436d81f68f9f1b7c0fb47cd8732137493947118e22074a3e2d4f720151eee7818f0d08863c1a353c4dd07bd1a8e35386a303ed1eb624a87ac8f6f0a240f886410c7a1ec60e790428f5f184c0e947ad892e28da3d5c6ad0d66074a09cc02102711c3e1e29206837f06fc5df47038e061c3c0e947a98ce61b8a3d3c53b0d751e6690c8f928f2f1d7438e47918462152c17f81cc8f1b1d6c0a547858e7a1ccc35d47838f063a0420590708f070ff41ff8e888efb06440c381cc8ef704e40e64777a2860be47ec42c7858e07da3a9c53b04651d3e83084051cfd1d1e00986648e830bc483247399aee1afc2dc853a8e63152c0e6472f820200aa380c0ed01ca0732379c05729391b3e41c82cb025e1192365c75d060a1c6a21bc593086d1b0e12e86188d531a74a594695839e05aa33ec4e909d6295a337d52d140119b61a58351050d19961e282cc8cbf1cec3a486bc890b1214602849b1805121624284831829185e2e88617090a365a30bc5d1170e126c5c2460589da303a300c653299110de30984368a2f164c28b45e9872a21540e945e590e24c4c95745d196fe2de42448b7c8b9b05840ae802a8b93027c21a45c38b6650422dece0d0d2a3eba2d0cc6d2b5115de2bb85a113c62ccc6368dc28b43126c24289e918da2ce22bbcb35168e27ac2418c6d167515d606982a08ae7018c02f81cc8ae3070c93692010c7611da2b4c489138d04360868675169d155e419929b0af11556021820e8aa7076c1998cfa86f307ac0ac83790339154617c8ebc8a8f1a74360429f8d5204dca3b8d1b00560e7c0b081cc805f00bc14f4065805e0192287c02f26f113c6017878c805300bc01444dd805e170a269c02f0d9d12b60178798895700bcaef44a9805e3622235c02f0e01119e0178a2e88c700bc3324449805e5762211c02f1a9d1086017866c87e700bcaea43cd805e55da1e5c02f2bd5033e01780ce879300bc94643c7805e4a721e2c02f0cdd0ed601793b0820f00bc0834391805e0e421d9c02f26f50d060178e2e860f00bc9ac42c1805e48e2141c02f25710a06017834084d700bc9424233805e0c1a112c02f2441083e017921a83ff00bc90b41d3805e1d3a0e6c02f03a5071e0ed83650e5e4b5a0b5c53b0d79014e0208574807300bc0c0921a805f014c22881cd02d632a40e3805307fa00e42b88be3005d05ae029802f0aae337c0b583e707f637da0b5c16b038f09d40e341cd80a6154c2ab81cd195e489421c8c90839b113c02941c780a610e422785530aae34749128d0482d707fc029403980a600e411c8c708277016c995405380a6375a08dc2af23e504665bf8079855e27e2029c0530aae155401783e51c6221ea029c05300f103e62c485810bf901e601c816a80a701e401c85510aae2e14029802f0e7203e46e38829285103e62318dcb245a08cc6f38457191101e623e80390aaa155c53684eb1705014e3d383b3097a374c01780390aaa155c2618dd7199a014c66f86b51b8e362c269813f14dd014e6eb8ca9050609ac08c802f00721f449ef8cf8805f00bc622802f02763152017c0f900f200bc1208039038e05042048c711bda03e40178241007231c42d793cb0236014c62041c781f200bc1208039041e31c46eb407980f2083c07c802f048200e46388dd700f31e9c1d984bd01f200bc12080310072102445f8c710072374c03c8ccd0f021e4c2bb4079983a2104620402f80f21e9c1d9802f1976130c03c8c2f1a1e10240e3402f80f230bc68784090f4e0ecc087802f097a4fbc0e68d20805f01e461780f91a1e050467c802f021e102401c8d0b115203dc97682250f1e15b43bd87aa8467154c2ab926e81f303e4119427f8f6a1dd4674423380f2343c11987bb1bae00e49b6423380f2343c62a820f00621ffc9dd8dd6841f0f94107885d1951083e1f2887907e637da07cc0f9188a04ee09d83e90a1d04ee03c81ff185d03e607c813a83a30a5414341cd99d632ec67c813d01e503e6204803901f21ad40e6803103a207fc3d793e683a300e475e8dec839b102403c81c78072348430b922919f103e620480790e721d1c35c8601027a1e9c1d984bd195200e407c8cf91a1618042d192ec82d705ac53541bf977613ac542416b807215442aa8b7b09d62df209dc1d1039a1ce40df81c70e8e30ec09d83e51b2a0fdc36088791b1904ee09d807919de05ac3f281c703a207340df8d9483ff00e475e416b9b1600e43d383b30b624bb46c984bd27de367c0798d5c8277231c661411b806208dc9e440f9807232a408c82c125c903ce2d688b480f303cc468807919521e9c1d980f3098603e408d8c3b1852315409f81fe823701e465487a7076603e426188b1097a03cc01c81d1039a06fc0e385530aae04ec6c98d8b1b2a330c1db87e501ee046c964878f0ade15b42d4880f291e12b46ce84d3244a51bc6c8805108420e3209dc7a70766130c0df84bd0072071c0b58cd3027609d41398c971b62)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcec3b38a778d3e1ae252aca51064a2952537c15b0a72067a536cfe520a60b8487c47c5866a2c5a3ddc7bb0f8a112c22e8ff693fb28044dc84eb13f929ae5c88a7309d62e32448c2291121298e19081611071296e25489c294b31ebc2174a4d8996133c5ff85032829292ea6f866b113f0424082889f0595141e28384ba948721c42624a2f8f5e10d2512c4cf0a7a25944b049fb97fe132c2c784270975277e19a8331064e29da4e8c60f0c2609aa478d3e514d91d8e3b188f093871a3c5d947af8c1e1eba3d8c60f0c7e1ec2241ce9b29a22a842418aa8938313dc63649b397fa125c24a89ea9363520caf789fb091228024d7c1cf0bd9250e0f48dc488fb2e4423e8b86926f24dc449894316dd26b63f3833a93571bfc4b947e587961f924d4c489150e13ac5e2470384661c0c00049a7820254d214fc29f040e30ca2b4c9c90ad227024bcc087008a48fc4bc43b3831a0eca4d2c6150c221eaa4d1c963262e222a4d0d0430ece1afc4b983cb0675267e1cb869f095126762be8c2a92a71acc4a94449a61e11224cdc47d17f1266663e845d1b350d1631487a6803f25dc1a2801e92ef00fc4bb49978a562bb24cac49108f62cea4c9c9830b0526463ae871e8fff0e5c3ff498fa75a1e624c6d4db086610c436e87aa9317536c60881d293130d4465b82d0930f0f6ca5549838b0e15fc2fe497b81922f2419b82be92f338fc0404977806e00ec781497582b224224b9c73d0e661ae24b8cb6d194250e24b7c7450e7e19dc27b496b811e09aa4b4c3731745171e57989db09162bf21ebd47d1a7e51f42e383d692cf13dc23b49658b1e301a4b1c0132579258626784cb0a6212ea4afc95f05e60b6c7e9495fa20a0b847f745a38b4650ec1df49538d5a12a40e743b392a6060c1d945e9837206722d3c7650bd115ee16f85a68aaf00042bd403d807a155a0bdc58f02f524060258d4a90e719cc48041dd83ba21ca464c673119125762078c5e896704c42594283842e0a0a4adc60b17fd25666b992a8879b181c1e6441f8002107a4abc475256d2556862843f1e6506460c8818709e1254e44580ff076525464ef84811619236e8df88db0a5614a419b8abc929f0bcc17a8fe88f3f1e7c8e184511f3d24ee227843922b90b1e0ae82c6925324ec494494d84ba52ba49ad07b118524ce499893506e20dcc565494b85ea0b7c8204949866a2dca4a3c94515162dcc19a8b26928b2514199833114b925165388337161d250e19b8a6a92830c7441682fe927f1b841c4483388aa11347b1443b887620ca49eca8502262b7249dc44d08a6454249cc01924c524de4498b0a926b2dcc1ba8ade92672bfc5ea836f1725249e2a285070995149e416852690270df4438881287ef0fdc8a248a19142249c22a8f5092631084271492da282113c89942c780020b1c1ae4929a2ce113c8a64923821207323a3c747042924864918920924f22848a64925924a249c5b983691749249e692836f16d1249656f8d2515ad248e58e837306ca2c82490cabd155e2ac248fc8d906b124760ed881d8eaa207248dd36902f9246654584ed179d245652584ed15ed244e2c98676858f0974163835a8fc71f8c5b140c181822ea242bc365175d047e08f88569223243c72e84431cc9243e22e84451dcd242604e8260811f023c2674907958e2dbc1b98b8091b714a42958ae29067236c8d98832920b047c13549038a765662480c34d0595027e04f843091f715cc93148f9816202dc01548f7887a3b4a47ac34d084523ce1e8859491e31b540e947218e7e1c82398c1e901ce01f403f873091473a1445190d3046e421211dc8f1048208ec80f48f19cfe08d474a48ef91de23c483082411d9523c612182471cfd23be89f9049048a3ad246ac8d52092407c11e906091ab23541218235217d0a7e1cb829e91db113c22b8f6291d709bc61e823719e118ce32d86330c6a073a474d27b1d6d2396a7088e491cf085c116828384de0a0a472d3310685238e29c843090f31d9432986af0bd11e8e0e984210f4621e23bcc7791865238604f802a91bf1ccc39f865a91bb196c407c635101d236e8d98f7c91b30b1419d4437a4c6006421b48d7966e2ccc2968ab291ab42bc11c913e91a700040d181a50086152a468d05f1d9209148cc48cf8382028c17f48cb8a3a14ac55b43ef8a520fba464c35502120b42463c35d02ba19941ac42218442087a461c39705fe00ac0e681090641057e0af85c891532c144548f18918310e47c848bf9d0e115422690d68877115421d844d1eed22e626784cb0312141c2a2477b85821dea26acb430a4a2ae21f8d547268d0fbe2978ab886ff0fbc1bf91a707e247021f7c3fb07de1352224c4492bc607da45ad21527d922c6858904b0472453a456c23d04864082454cb051e39228622684511eb50a461488f14913f0e540e648998002005c38e488d947a298452a83c314b5220e39a8caa910307fc08384ca90fb161c1f1487baae6433243cc6130dc521a619688f890bb2174a034863813a00aa42fcb3314ae13ac59740f381e6468242ec44b23f503ce8be8ff101e6441a047c08f099521663ce8a4c90af1d7c38e467d94ba19f452c48558d460c8225ac4b50a891b6e36f86db0db11e462ea85730f21211e2d685b1296a42523e7c35f0db61f3a421c3f30842132a420c7450e6e) (ReplayFast.packedGroup 6 0xcec95480e701de01f403f80a1020e0cec1918361293e049c34f802301d600dc3ae8c37070e1ebc36c855502be19740e6830f028d00de01b802301d61e7a01bc33b00fe0c8c0508361293e049c07380ef00fa041c157826502520e24215802301d600141f2841113a21b6432e81b5006e4ffc57782e30a32093201bca6b27fe2bbc01b84951d7a213ca458b930dd63df20dac199028f051c0cfc87715de113c3ca4147a7fe25dc01b4129860204a41af81b511c104a636d8972820f02841b080e7000a0c8c239833b293e049c34f807f01de039c07582af054a09944678107186e04ec2a4826b29865122093c06b0406081c00a88fd114e30cc0948e9d028d041e132807f00fa03bc07380eb119e1cc40e6838902ba096c01540a180fe01f407780e70002041c19d869f10c6067c0e682ff0142039c083802301d60014093419f83820c8414a923b2659050e24a847f1709049e2398798820f008c075828681f7161c95d86f8804709ec134807f00fa000407780e701d6008c2ab81ff0056107c2a580050146104430582af0a86160a011c27b04d2008a017c0050821008e002800108220abc1e686d90cba1abc2fa85f9293e01fc07780e701d60f9431585490e06247ca77817b0496007c2de89771d7a4f9c8bf401f95c21254492400580ba001400f802307b60204020802f079e022e4c68f92805f103c002801f0d66008c017808b0676258c1bd883904ca01741a386ad01f60ac456387ab252a0d2c3eb402f811609940458023003e0014083833b0d66103c1ea92270cd200bc09389ab0d1a533c3d54127868e0e2435987b70b361b7c3d5402f868e103c0174107803e022c19d805d0046258c1a386b3081e001407d82b1158e1eac4d5834f11ea0e2494a8c2d039d03ee626865a81170174011808100824b3c00f86b30d5a0014207808b050e096412a82970f560fccacc86e31f26143428484c681170d1c359802f91ba0ac2011c01f0d5a017407380ef00fe0cec0118137244e0a34083802b103e022a011c2a500ba007c07580e701de03ec2ce8361067610aca4f807f055e1acc3568005081e0c8c03592b70642049c0e0802f033e043c34486911f26008c3cf851908aa050c74e88f282872f2406481df2b0e050a011c7af00460f4452c402f870e0dec132949f0d661ab428d84c3005e233c3d7872690231b8c3d547278d1229bc34881cf252e54dc3ff459d80fe155c261841e81f70a9407d434b88ea1ebc0e740fb8676527c03f80ef01ce007c356805d256e03ec1a58207061e022c461434b84ca4adc2aa833b0d5a0c84097834b0d1e24fc062434b84ca1c5c105c3890dc21512017c323002a1c9c47e8e9d28a1007e002840f197e007c1588973005e54cc02e808100824b3c821833b0d3e082c1898c1705320a1c0c484ce8417017404080410562082ca7f8320841707040dc81c9102e0672017c05d003e00142078cbf259e410c4b9833b0fce26840fa820b07120d2c189830d0bbe22e4017434b80ba0204020840f1f26329c1a5420b881e007c02e8005197e4b3c105434b8a3211544d9420b856201740408041050e09641ed8bff1f2505a64fe84a114d5007e07780e701d6103c4b9904306761f9c34f80050b3e0f9415292b702d20994105834b071210ac5738aef27fe007c4bb823916ce225a215c207061e1cc21a5d48506030c3c1a581cc841705a415292b701de0cec02e807f053e039c075840f1342001465f8555030606640e6830f0f3e2bbc9ff851908aa082c171824c841729ac24a8b0e82d30a9407dd2b701de0cec02e807f01ce03ac0028001050e2adc461403795de4f9c9ff400581f60cec01b80048117008453181cc806f0abc4aa4005881e0cec34f8c370d72410c18080fb00fe03bc07380eb055e037c13d800100ba0f9413482a5256e0a7c461808b00422c644ce87d7043a10ac214815f282207342ce8581061e12ec265855502d200141058f4508a200da105c20b15b20bd416d91108417082c17a82db08a23d32105c45115710016002820b006f00dc82c420b8416204479f8f4721ae0cfc583420ba06e41d481888b50415001675e84511e5200147894ad9a0ea0b7c81b4ab99e520b7c7894951a9fa125456c45bd9f5e4164aaa906481f709ec207805d07b6258c04092cf008209a407d89510561092e12585bc92a30cec4aa89a112a1255634f86b314b5254634f904312e630dc4ce895512a221dc12584511e8925464a889b092ab0c3415081c324e60d74a874951879e168e4fd847481f701740408041005a4b3c1ed827b0002103c1f286470eca19443108625054e15741f981f7256e17041e8898d1152168c56d80fb12a20bcc7fb843f1e05168e2d188c188a2230207dc955157222a201bd17521fe45fcac18f6301f600dc9534adba2e610fc7b144dda52e137222ad0c908aa435a569c7070df61ffa563c64329f12ae686b8239087e46d255bc0a11f25218e187892310c6073227dc15109f517a60e085e88313064c0c481cc955f123cac4499b88e631b431d8c588a0f133c28384ca8907120c8f8899b02f12a962b484a118cd230e34f88c2934b26941304aa38d3e0c84a76930295430bcc9b648198e8a206254ec2cf2986108a549ca3b182a122c6024923820a248a2f0c6350bc12a468b682e321f12a1e3b38b9a94f7)) (q (ReplayFast.packedGroup 6 0x2496249848f13d1233e0e488ce9233026c0e643e187c2246422d845d22cd24667af84591eb523ce7b68f6322fa117c8bc48e985be0bdc7e348e182420604032802a896f12dc91948dd80c20abc1a388c38caa188439c41bf837e246427784e9151112aea8b8d83095522d68a78eb7048a412a437c2a7256d20ee6e7882e80c301843b6c7651a2e196a21bc4051b0d0f868a8914d08be3d420d6c92b0bb9018603084370bf60a9c15692b7100624da030c0610ed6487c0dc84650bf610dc03082ad14f2200c3b5921f037a06ec960855f0ca60a9c2f885f7055e0d1c34a88b50a62163c1f081ad0032006c40584bb1822089441b84ca886f17c42fb80610ed60abc1a382a70ca6487c0dd876d256e4acc23b83cb086e21da3b6c0610ed64b042af82ad0bf62fbc298883b2b22029413a876d1185158e2b1886e91872cc45598b2307862cda2c8c4e503ee1644498483b9076458a45cc44f1d85223651e80ab1119216681b82d920e9184e879904b05c6454a2a5c25d03ed0fde2a583f71d6d019e03385268093012491f44b18962132a030c2af068e0a9c15685fb0bee17c432c86950b1e194c42c827122c624dc45a8803035a0f840d5801b00c2202c30984270f3e089425d8d2b13f6065c2624859854e0ab42fd85f110b224dc40192b7116a097c1f0800f247e5194120823507f63a5a45ac6930bb921661578347054e17ec2fb85f10cb21a5441d872710b2509c959869f0f5e21da426c91515d1177619585dd109922be4f28c9b13d1172e2e591f8912f09d4ac848779276563c8a84859ab2209d43b6479d8f3a216454783651505059e00d816690df14c494b486393c62cb42468b348dc71854371485f84620a82427c53d0e4513766c3913288ab137422a48238ba62022408d3ad1c851f3672b8f5d048a3c523e2c1d30c8b0f24322479981ae1f3437c477988ee036499547779d3e115c457476d9d3e113c4744731879207da351c6a3063d1bae32186ea8e4f278c24b8b328e071c0c77683fd1da91c0e20583ff23811bae06d82a08cfb4d440fb425f90be19f427784ed1679049e12f812682cf00640b385728d1b530495946858db2184430a82248cff08dc857456d8d0a15b433f466d92ae035a2eec7c514a90cae4ef85dd14d20cac53245dd866e0cbc5ad45d1928a252454545bda116415a2d0c4f7043916762b9932a8aaf4cac00d8b8a8aab482ca3c95ba89c3489c90584df09c21774a3c454b88060fa475c45198eca0f2a287c69304564adc11681352bc5141e2e985fc8a0704241ae44dd9aa241741759088899b1ddc82444af8eda2a5222ad04f22760bd48b2442b92460b3a1eacdb924ad0aee3b48a9483df07bc3b483ae853f126424a8a008323151441184cc82b306440ac42018996140c2674159857603bc157800527be05648db95f500ba016416095bb0402490407c8506840300140ac95f500b20114a2091b704c609cc1008db915460cea100c005008a0aec0ac95f500ba4f7c82185a101de0b0413a8277013e3e4a0acc2bb00fa03bc18582a501ce0abc002827527be0114139827704020cec34f923f2be21ae461b829f11862c640ac88ed06be484a0acc3d50f3e2a34215849502b110ae24a8b7287ab1e7c1ea836306e22a0c5db84eb17690f56535849516d20d9c5c943b38db60d621afc45122f90c061af8bc306ea2b7215dc979000b00140c8c3970675022e17090fe80471acc1f98810800b001404380ef01ce03ac8db943d2b1a008c0c886ad0576022c0219445126a0cea045c005236e021c07580e701de008c0c882bb0d661ab4152943d2b1a1a243478691067641ec3bc83b3134a0a1c1c48a6f0602259c04543b3810e0a943bc949f01d646dc4a1824d10dd0d7e1b8836f15d90d2e9118320860313741f042bba9be20e4187866d039906460118005010e0a9407780e701d646dca1e958d06761a7c0c880430aaa0e44a2282ff076a060c49a82cf196e0a1a0c8c33b0046001404382a501de039c07591b7287a132c15d84af02161de44a1819085770014043802301d646dca1e8300849b1b841328ca083230c3c0e6866d02cd008e01186ad0d6612a40028087055e270a011c005010e0abca1e802300ba36ac04280430322256c4ce8993277e410c10e41918c52565461b4159974a0dac5ea402fa7ae56ac5c04023800a021c07780e7236e50f4ac6833b0d3e008c0218555072251140c28159148624d2011c005010e527c19d869f04f609a4157943d004636e4017895b09962e9c438899306fe092c2e8402f8eba18a461b86d50c02074a011c005010e527c19d92a904f60abca1e895b09962e9c957824b0c2d001601180050575008e2ae800500460ac4017833b25521a7c4b183db082217e42fa824d03220a1c18092cf076620da180ca4d1f2506464b1804100a62f8c069907b0df252bc26284cb032220da126c6b70d3e0d1c12a8259052e108c36c884320f64b3a017c55d000a0cec954802312c600bc4d18a24805f00bc2fc83cd00460d1c2fa81f70d6e001415893ad04f606d4126825ba59e00dc41b424d82f6092c4d841b58b06152438f41298a3204a20afc45108723e520a3c4992a3504a65aa91c708ae3df2093c0d30df1041e254858281432a4c0508a39091a300a050c489094228aa01bc043031e06142874023800a) (ReplayFast.packedGroup 6 0x2bcc1b98bca938749cc06b82a093430a6419049698562055e23a81468147055c05149519016051a465c8cb13bd24865ca847f171121367298e5105f2399a32ec65d109a2b942758a46850b11d495b8284923f057c27b880a922b2c6401547a19bf21e8247fc01511fd2426009885b969e16245ac47bf831a060c160447b892211ec2498a2880ab1f0c3df885b21d2015484d490386220d340e948eb82be11da470cfeb05f245fa465c8cb140612745c848cb893e126c5004891872a0b221a7c389072a0d3a2cbc15f0b2e11ca07fc0ff0181059e0b39262869f07341a781d28fc713143f184ba90c7062c47048578a4a304a41ac6db06b51f8ea8684ce8f5b153c6c38ddc8cf7003c91f43698cf6465c80882dd225106d60da83692a391e868fa8499092a287a33dc67b05ee0b94880467b9fa20b7c7f645df802208522ddc767106915e60d192b1121111e60dd830a838f1d540e3417982f21254aae446b92ca26742dc880d2a3211e205ec0b5017a00aa07fc047105e513c07f8356850b11cc23880d92ae1051e3d6814681fb4c8c95180fd0641063e0e181bb0339007e0d384ca800b001400f818f0af215a4142428f861e0c441aa828f03990d8e1b1846a8af31d9c1e693091a0d0a16142818f003e001493f841b262e0c021b6c7a110ae25a419e836d0f41120e5e08bf506e62baa235c2f5082b3bdc11b90da86c70bd4145c24504723a82142c01f000a09dc13d8285079a09ec13b8005031e0a2c142876713b10a2e0c7927f14f50a164758a66836729fc1b183711505063e002827d19ca063c00f83cc831f00142b4827b04ee00140c782ab083609f4134801f19ca0eac1d682a3067206cc145828486d708e4735428b93f227644b99043118e28341b58920850b55a423541b3a416201cac08415038619ea0c7c005031e0f940d98a75100506ce0c780050ad1063e13e800519ca007c1e6818e818316ec142828b0181063e00f800504f609a413e818f090615e4111841b060200bc0d993d506ba130c4b94579883615e2241c18f04fa09ec1348005003e106c241822306760c341ab802e8907001420d818f04fa09ec134801f19ca000415887b70bbe25cc3f1920b0905177e4a9833b0bbe22423f1c30d06b200ba241c2a51021063e13e827b04ee0014672818f05620cec20d84832ad2556a241d2b7061a4aa424186b313b11c0e5fa8bf309122f82241c41b208631b430b84831385063e002841b04fa339413d800104d209dc15287b7031e1c0c114830d12a6277c7a2845114b51c0e158818f24160a6433dc4771c85197648a84ef09d229222ddc28b0fc60a122bcc9a1056115a6431870288d7278c59984a116690d262b48a9f091a2aa20a3c147144e11fc51b422f9b7225420afc0d50cf5007e5f7801f04f6000431186290a761a3c002827d19ca057ca9f822f01f218042fe84e504d611ac5eb86d51c8a1312117c0010c4618a4481415f84fa0014672801f04f6000431186290a761a3cacc8a7501f21804135846b17ae1b542628103097656ec0e489671c85007e13d80010c4618a429d875d0d1e1b94002826904fa0f944528829104a16ec29b85430cba104c672822f0ea615e40af82ab2a7e247c19d8321134e05ec092802d003e0d220afc9b304f6000445288250a6e001420986290c461d74347882904fa33943a98579045e16ec32e83e50dca09dc0af457988d248920afc8a90f8e0d2414f88a905ea057c515434995b615e41a4454d8e6e153226ac8cb09a9109639a842493af12244eb4a0d941a125c5d6434986923dca2bcc5790b5a4b8253ac5b30a0d218e20483fb080e3b620c7c6eb10c506160c78185039927e65bf849913f129ae74b82391db129a6248849313d5299e2a78d8719e1299605182bc845f482c11787fe94c746d421f8f7e94bb000431483050e3d296e82c90ff05c645fa52ac673275d0d560e683550855290e17f83209243288c24c8bf490c755a4431485790ae2f0a0cdc79d124201d4037819a92f325e41584a3994ce29d41b38a688a27056c28948c9989e2322515d0751dba08dc867494b9daa431c11b906c9157252c45548c9845a201c4648282944b3a34849823f205927f674682df1cf527ee1d583ad243d0016002927f02b1001600289e9867205624f2c24b053d00de9418158800b09dc01b82ab00090f361e6858293bf2dfc5be84a113f106d657f836b15ad00de0438159075a0e4c4b1827b000227644ef888b259e00dc02e8411079a06d24efc15907260eb44ec827b04ee274c14f49d98d5a296a4e9c4cb034e092a4a5c94b211e0b6c89649c39386274c16f8dde93a744a416d90889387465c88082e320b926ae2e389d9091a2bc24d2cb9315960db45b445c98c16172244fc89f0599268e9d6920b0dd526863758e4292f31bac9058de492ef2b345ca836d16d50a7e14f8d0c92b7394c1238f2492af4a6476d845f1cb525565838aad06ca2c224a4c44f087a45ca33ec67d05e20b647e4467d9fe60b5c8844307860e152c183867c928b040421148858cd624aa1fbc88508c9018613e806087db0fdc75d83ed2295250e58d8b0f06522972319c2af068e18ca49fc3530dc524ee3b282af068e169c2114069826a01a249ac45d1dad24c60cb933487db0fb48ab406981b201a2483d5112a52274a180c301120d))) (q (q (ReplayFast.packedGroup 6 0xabc134832301ce210432f959f035a1774491869f08ca1f9c0e0858306ba2e2a04fc2af01920cdc5e44027864603bc07380eb02523e4c56f85b5013e04ec355943f09c211dc4cd85cf0c76009c322c82d063619ac0fb402781de039c3a685b5055e532431d86b106461dec01381a489c31ac435582af181a138432287c587261772322c7af0f8913861cb83cb0f5e191204fcf9302520c8c1cc93ad131e12f404f84e1039a303414481f1073216d435586b1044a262c14d839d027219ac18d4adf864603bc185884118da0abc15f80c9066a050a2a4c5490f2d2b6e1d3815895b3180c12944e189c24d2c26f4ad78a9e10e46c74acb85560562253c4a710c92b266d78e21191d116622c8f9a8deb1d5437a47218e6e1c82563c42d2b8e18fc27e863b0b3717e42cd445988b252948e1445988b611647cf45358a6a4a422e4c47108ee07242e44ab9806250aa55bc6270009210e4218960871f0e3c1c58b96903b2adc4f089ed1a7a207255bc9ed0a5e273255ac31504592abe42b82451bb12a8e1578a99092a2a5a470c8e120b12a7e0f482230339175e2eb9264952b2f045758bed07862fd2546c2af151924fe1e2893f03a51eee3dd872c840308045b64a9382da3e023ddc857027a1eea547c7370e7e1c7220bc41710ba0bdc3dd4a8b8a925702488c1e31d0d215e48888569513014475a4a8386062c5253fc24304823b620e2c7130389299e36b87968f2b1e54898909505c24062423c84724f12996a7194c88fa70a6c3e94a6395d612545744a5b85e63af2524cef905ee39ca51bcfff05ee47324fec9fd05b60bd47594a2b8ad24fec401408b81164162514c5b5108125e615789788a1708d4865409f8a16027a513c5450fc52806452879690fb006443e49e39af20a8437594ea90bb21749fb4979a4fa05e24b5c96b1efe3e9422c8fa092d725ac8e4845b23d525ae22f845d238925a62c086008b5f1ad44b5447d8b5e48da0a1c14308f92546575852f17e9253e557955a925f0734491809c92430e14078491d968e18745a4455d855a1572489d2490622328247bd17f21fe0b947f548ed91da0d7a461c44f1cc9230647b8eda86bf0d7c7b848a9a1d602347c0489ba02a117478548919f8a117477d444388b2110c80448579db63b4c2258e5a8ccb224433240dd81260372378d15305c643ca07dc27b01f505fe297817e8b8f171cadd4695956a2c9448e8b4087df0fbc34a8abc83c7215c57d8aff0a462be2071c1e3260e038a34ac52b169115960908280896b151425a89128a8f226c20945038f3a01bc3a540fb81f6140c15680048a0703ec00286550973056420d44ab945a22a412188c114c5069629d86c10bea1a5207dc5030b720d1c46180fb07261da494983af0376069431186fb002e14ec1e48b00834b16e4a8c941112a1055e32a873881f7140c34782b10732140c2dc827704fa09a45d989652a325044304822501f6253c0ab8547133e177446384ab12f203043cc9317031e24ba0abc5030b720ac4a08876702ad03ee28185b92a320ac41cc8bb30c120894a088965133a09f41348347129e03ec0d2829f0ece2a1c37885650bba231c0db80c10972248489e40fb8a0616e4a8c82b107322ecc30482252822267413484bd08ea1f5c20d8af5244e072407d494f8a0616e4a8c82b107322ecc3048225141524be1a38967028d1e9e06095168a07140c32b86250c4219543d3485f9402253c17582e7211d1f4647a89d723ee0e541e247a7868e1e9a2e1c3d112cd026e04d89668a070d1c28187690b86188c314816a8b87140c3b4929304ee2594420959f07961f42281c3470a06188c314875d02d5140e28185c3099d1f464eb829e8b870d1c4b286bf0db22104281899d056209a42e18767264215944cf88370376217a2e1c6bf0bf250444b4450392ca267413b827d04d20d1c35f959f0bf21b642e18a2713c636e43e890870a8a24bc28149e3899a0ac41448a290bba278c0609317053d28a6266869f27860a7a513c6bf0b860d1c4b286d90bf2567c420899d05620e645138db90fa20d748438545106e070428187670fca1192513cde1144e17745164a27908248ac2f9892b039204cc968880b298d26265838b1306ce2c2248ac2c312290d164678464838b188c38683448073071401c48f5a75613320bccc0102f1215e2958856813b02744c441d982b60762399c73311e9287e06c9372896f14e425b4a198ece151a3b1c3930ec51cbe103872e92ff0d1c157897e921b0d1c157890c8f23080c3c846cf8cd61b3a3a3d3f30e8d00e60db8038897316e425c45118002144247ac73f11e922663ae889893af133490391f68fa31f449d749aba4124ca22e3c1c1039229920b9c5c7135612844eb417182de05cc0b88efe93af171c4eb89aa941f048c090802a8a070b3428182ca82df3f6489e816f1e9d2836080920714aa0b224fcc15f1015246624b95128b93172448c8ac28503085c1378280929f417c177919c899b13343a0c9f9129e1d047d7494f85d60ba47de44cd899a253c82b82f71f59282e208841b00ba4b3a501d0491d7a44ca26ec4dd20912806828913c93f30bb417382ef1fe5278e8248fd921c2450c64f91368cfb19f4a7349df81a60ac24eeca1909bd215e29788568e971d2c5058a0f06ca2772490cac91241276624c8481180a) (ReplayFast.packedGroup 6 0x121e10b826f1a56017c031877c88d719bc243849d17090f766bc86eb07ba278a231c7650d790b4e89d90f11d6a42bc89c82d32269068e39d81a30e924f8c35e41a384ea068c9f182b7072e0e4c05285dd1b3209c46d187ac83471ad40d1802701be09c413780a50a9e377423184471871118e2d8840310d9111e1cb87c483470e641c986b50346237415841a392c6340402381a3087734ac04041a3887603ac0d1443b88764bec04380fb050e062c0c084f10e761d34ae88d06887709a413384c30251068e26182af0252130c021802b010a01748b48001084a11ac261802b03d2068c0ad943d2b6a10ea206c46f0821101e28e852316910fe645688b087e30a5cac543eb951242ba1e2c27d055e00143ae83c487a300aca9f43c5868a09ec00086230b6600ac52e93090e3e175436b827707a2162400083c501a2170a1e8d53f0d450f1615788f502850d1638686290e32000431181d903490a3e20d802b959600aa077ca931ffd039e1e2828e80ff0b8cab6402b80fe03ac015959080ff03ac015802711420abc516860b18d61afa03ed3ff04862b9a015c2ab00560c8c1018207002a229c47e892b10d100ae19180270bba01fc03e80ef01ce118c01580eb054a1a4c35f834518a610443cf83eb07a206ac0e743eb855e0afc2e883eb13522a321f5c2af066e0cc4478409f813e0afa1a2c27b04d20fac191802707e20d142dc86be868b000403f832301d60abca0883450bb90fc613d80010646188c314875d03490fae15292b7004e1042128c007009e0944144926285071cf439a828315690f9e39a83110cc90d9e3b483390fb506f69508d170fc9008e32a82af068e188439c83230c4a16ec29d876b0c4e487c0de81b7258249fc28d861b12a614c425e8635146609dc0e98023010e0cec13d82690d8a0d5c2b4830d060255a440e869506ce2c8c1f88b3686cf13b4446420d919e206418f41d9855e001203dc609044900ee44f904703b242b401d912f00f63acc205805112da3d3407080c280f700ec897807b080e44a203dc89f208e01ec01f911080f7227c823803b225e076485682390b8a1694a1a889f007644bc32591310faa01ec13d91f680f70764856803b225e171444f942d208d00ee01d80df2222227c82381d9215a083475983ff0b62509201dc03b00f64442106d1110076009c03dc44d08721144896911d113a3d3201dc03b00f63acc013840f010d01ee88881d9215a227c8238fd707fe01ec09e9128807700ec32a895c80774464888889f208e3f5c01d81d9215a16c41f383bf10021ef41b390fd07d608dc75980270faa083489843eb807616c41df88010f7a521a1b3c23518e5083644f90471fae00ec2d883bf0ff21f0c0ec90ad1b0e3af411a824b21fa09e41d38f4d0562099447441d9841a076489785d5054e0a944ae824f81f655920ecc367113e411c1f58eb3048a0834152840d03b244c413d80fb23ee2c2a0ecc3eb1d66083414a90df0512227c8238c350f661f0c1518367048a180c469824f1e9a0cf413c910923ee26240ec895486cf227c82383eb1d660914018820d052a437c14482a7054630d400287b322621f0c30188d3049e3d3413c91090c962ca41b3844687d7178c1fc91310faa1afa106c923225e17ac2468eb3265a4adc2e091191316227c82385a50faa09ec87e910923ee090c10687b50eea17bc58583eb222117be1f285ee891b17ac491912f113e411c4408c350f661dcc377848d16c1262e32591308bd7248c897889f208e17ac759827f11034adc88c45eb924644bc44f9047110243f412185a5265a2f8c2e08f4d27261ed43ba85ea9103248c897889f208e4adc88c827f1d661f5489883f997c6220213fc5a5048a30d41fc827e9247248c7a6896d84fa2576898844f2221248e99580630baa08b422b91310caa00142f948d385120a54469467b8cf64caa474c28911a74d2486f440d881a44a244fc277113d000e09e84030005227e89882751103115c7a647d5806e2b2c07d4039906e015c007803903160b022e5c5cb06ea0dcc58445cb955a0dc455841d983b2172a3c8c8e929d23fa21c3c7d5256e2b3a0ecc89f0f22189c1c39327287a021c13e81e903b22b0c0bc86f31101227e99386270f221e840f480bb070e150c8b480f09103150c469479181f602ec1c38543083d1cc639a896c8a9300042a4470985321e42212c3870a861a3cace8425156e4f1237ec7090dfa0fcc398477b810e237232dc75f0cb5172e1c3959c888f16ac2e54443a026110c7fd84471fed1bb67588eab0dda3aca374c50112e5197e861901f05c64282147c28f113d171e2c0857d2901151e2a385c68b9f0ce434945c7879e10b437484768a8f0f3c39b8745291113865f89451178106b62a3841a81473e042018e64804f009c2078037004e103c66f895d07b2021402182af2b2a16d44c1943d10822ffc10e40278146009c0758acb2b21058e67e90cc81470abc01380eb01461d742d9800504f6188c45080010a7631ac35e40a381de0c2c2d982af04d2009c07380eb0e52160c4b2899328225464304807f00fa001415285c702760d140518ad70449028e32f888100561dec0518163144d009e013827b00020a9409d82ab09c21ac435585b306460abc0d685dd0cd60e5c4cf841d15a6041a270c0ef054a04ec013827b0556)) (q (ReplayFast.packedGroup 6 0x49f41588339034e481c04e80f9143e03cc4ee846681ff00cc329893a81ef00cc12a8297128903d6019802702b24b3c4f483ab013a0b02079c46f082503be095875b09d6378a070c5c7042901ee32a80330e2616d403d40af8c6e4eb43bc407f9fd601fc2278ff0814f03ec043407f80fe09f478040a385364caa03fc4511fd501ee635951900f501a6019807f01820d840348db90e7e0d740b090170e6e1d140838f9280ff09f41b080c100d201246dc873f06ba058480b815d00fe2764483407fa93e20bc2a2844321020bcc0a1406984aa0974ac540518c6e190c158802700661cdc3a28637020e190c31d873f01820d8415880d100fe012413380b9016603b46dc805106b203fc27f828500d2287ca6480f90b6a527c0c8407f8066190c31b87370e8a041c7c985d71006104c180405187aa0a1a01ec9952ac500d62d585b0806700d401e803304e6014410f81a3194900ce01e854f00fe00cc13d827101c21004136826e806702bc03f80330726087c0d18159184901fe139803c806700f4139854f006600d413780a31b4e029c6ee821f034632946588c79080a01fa051c54f006a00f4051827b01de038622e8d188147029413d8db6807b00d405180e1007903be21b826e81c309bc0288ddd043e068c2d28ca480a311442a7403d807a153c13e805108a23092028c54f006a028c2238051056e33b46cc82a904e102be01a9400814709dc01ec0350a9e00f40518e47015e09d462540af8a9e391c22e80a6814700f42a783950732028c6b493e304c609d4057826304ea266422e8dbb1aa635ec19f826f072a0e5c11e8a82815f09bc1ca8397190231e463a8c7d06060cfc11e8b148147029c05280a3050d029e11081a3043d028ea1c8ac8807b4f8401ad3e3006a0e641c9803d00ef01dc158408d855e01de46e85fb010d01461c98158807b009c9344035814a068c13a821e8017509c2ce40098baa1a32003c05b288a00ac967400384e61ad41318003248245f451b91cd00923e04077800b247e00b4009800f0b6e4bf487588a9000e00d48874007a1d607f48be8a371db6216c8668051000e21c400486df23864ebc09e8a3e800f001c8dd400990e2069c33a94af1b720c3c27284ba800f0edc07b8de8800703bc005923f0026004402492410b6e4bf40018c5d1cca098c1398ea71d9a116c77986b51df229242d680351d62243c1f38c1113a20f1c99f879f25e23baa001c03d01de002c91f802d00061ad48f480e1000d000e13180ef007a002492093e30762002c91f802d00220124139800321aa43b48ca81fb00a2023417b8de908b21cb407b89d1267e478a001c5ad0cf2000c38782f7231e105c1728f6c807b03bc00580491f3e484c35a8fa70b5a0bdc001400981de002c91f800f00924bf46ad80091f3e028c7a5803d0d6a3e9a004d23f001e4cac9f180ef001600b40088049014e001c22c872d18221a041354007827a100c0798077000e00243c480ae81e71e043bf87930f0e16fc08b40a7a5fa16dc91f800f005a002c077845b088a356c2ea93e307620044053816d01e604f407a887f022e15ac2b785ad0f1e0e343e1825104c61ad487740f581ea03dc895911b22420b964e8933e81e7356c893803d01e505b673a886f0f3d03ce35a91e881df4904077400ba482002c077c0491e1a11447ff400ba47e00b4024924125fa1ed400582b3067a19e4077827301e60d7a077c2e502da03bc05187ac86bf4ba4766400b80160cf602482730d6a46840b68fa680171ed491f8013001e012492085b725fa0d7c1b0816d01de0bdc3a68e6501464d142d6885b027a1fe496492ed0f86002c7cb81a710e219d4187833d04c63d046dc8253097617fc2728d6486bf0124139835e8f6b01247cf816d04e646523d6c5ad263d1e7e1f285fd0ba639d23bac2af14bd03ce8be813d080603ca048c33f01222b623a6d10702da3d2a3a4cc21056119860f5819c823b1d0c208403582da00d407a8661067e35bc08e4743808a017460f808180560202205d5dd13a90ff6aac840b07f91cee22b8efc8e730b04afa47338d1e280238fc0010a8a229434783450f2d1c66058818105fe1c0223ec62d05250fae75a9049215e0fac8a1823708f91c3e201813d111d1c3668f870e87e318441f84039834600e21aac74306a91c0e015841287cf1d141f346ef80be2fda04ec10901391b163a187328d47009c04346958c4a001207fc36101fd155e2ab92b28b2f01042cb4673808e218a183c001060d11261ca88c68397072c2244617800220d21aac67306a90ece00083b2891712642408bde82332df424b8495023101e65be8b790c2e122c03c46938c6e0abc07d91f2813710d404d842e8b9708ecabe41718b962cac589836f157905be0b8816f1eb605b47f143c58d6a0f122a0c1130a8119be15682ab0c5349fc3d04485890a1c0a301d5030c05186e01582af02f1180e3fb8bf08aa7077c1b795870aa517be34885f90d7d0ff673883fd1cdd17ae54b89bf09422a62285c50b20e117463a594fd093a0db22e0c2f9239516ee80085bb0b8117162db88888b77400413e85ba8b870af4a2b45c1889e40622ddc4511e1d16c60a08241157110de11f84368b4b102c2d28031047e014406194590f6a1264681452385aa00ea276c4ed0a5e14a457444ed932e2fca246c1b31471) (q (ReplayFast.packedGroup 6 0x80c255833d0c1204bc031921d017a47fa0cec5b50406175418c816d060a12ac0ce81c1062e30b40c68063243a4cac15182a711120f9437e46ff84f2564237ec3890182280a0c6c2030baa018c118831703824cac14a921d025e06740c686fd0b6a1f3c34782a3017a09e441787a68dfb11a468091f6831b4874031932b031a067478a85d5054a0a9c12784ac833b018c995829b052a17541188317063248740dc81c1040616dc13a92410f9e0a8c1398191033a030435dd13308a23d3a0c6c5d500c64cac0e482030536063415282a70d6216bc40581b907c30c2c0a3418da43a17540318231062e0824234812f23ee34040e0932b06320a6c92091f705460f840c6924123ee0adcacf886a87c347dc0cc818d84f60f820c1c183031a05822ced29703f9079e3ae81e689d32a9c2748aaa80e35794038423381d608ca203c4070b3a2d12353c2c914aa0b32346c16d069a087a073c0e709991a2e17982f50b751a1649287268ceb09e4391452385de148a339c7610e26157a328c767261203ea12cc2590561111e223868b12c918967ed84511dfe09f42278fe68bff0a6cac245c98e0e05b22dfc52f123621922d8c01b059d16be355833d095516b62db80d8823f0abc1a38655023d165692a841b0bf217d42ca459b8afa15fc2cd401d855e03ec00e45ab8caa111a2d2c2650dd5019e00c80668b3b14a45a14591898a08143f140dd80be03722b9c6bb0f0a1a7c473456f82da164c1c840318062554a235c53d23e503de17680f680f311ac03c447d8f961f849d1847c8587008416182608ad70df470988128a9f16d40fe85fc840f081c48a43fd87fa1e0c179955686870abc1a38342873b0a240f8839c81d303a43b8450b81d220f2221c70b0dfe05b21ded08108860bcc1de45078f0a264227fc49512fd12be01785990601039e073824a895716d40ff81f6888f111c38a845900021072223c729133a111a22cc6fb0309111e20e85b503ee0f56304818486571d9c37b416385464b9a03ec5f30bb9002e00592fd00f9002e005827927fe08d403bc45902c5002e03e800b06460aec03b407d864601f41398279052101f603e8323095e002c043879b0d3e0caa03ec00b05620e0419182ba8017002c015943d236e03ac013801503d20c8c03e82770956182c90081d304f64f5203ec00b005603ac0f4807d0e86111c2b88f9280fb0c8c00580eb004e01f2005c00b05560caa005c0bb03d213fc152800b04e609dc33d85070a1608542be857f24020f52285c04b153d002e152842509fe02ec19181e9055e03c411186ef0016267403e450790ae091c27844ff864602eca9f846489e3332c8ef44d38536068a256d04b08ba4152254c26504ce25d40ce446f8e7e3044405429185220fe2231c0f90d32118a236c16d0daa0c0a234c7fb08d216ec170c2e1007511a6171872488cf044c03f43f987f222c222cc451089e3ce21fcc3f90a150a46148845908ce1174848823d2055119e792823d1e210a46466845d0521116611a82431e6e117486c407d80fa5642019c0330e31111e0198738888b00cc6a0443780661efa215c0330df906f601981bc884700cc384442180661722073c03301cd105e0198842880300cc3e9425b8066096a1f9c03312050f5601988fa879b00cc2d741678066059a1e4c0330ce50f1e01983cc876f00cc49d43b1806625121ccc0330b210e5e019877c872b00cc21543938066208a1c8c033145d06260198188871b00cc4e8435f80662a7219ec0330f5d0c0e0198a5885cb00cc4c642df80661f9216ac03312090b0601987a2856f00cc38842a980661a9a138c0330f5509be019880684db00cc3a9426b806615ca128c0330e0101960198064846700cc2784029806600a2112c03309a5083e019820e844300cc254421f8066108a102c033084107fe01983f2819f00cc06741fd80660f220fdc033078d074e0198390839b00cc16041a3806609aa0c8c03304650616019822482f300cc0ff416d8066074a0b0c0330399057607d8286826f222c97c802b236d046e019875f0daa0f2208cc033040a1a1208bc2d505da3f4a083c2ed1ff903de17785ba81eb4adcab88c6c813f0abc04f40d98ad2141c40140d585ba0b7c2dd40a784f609f406a818f014e09dc32b8651054e195415780fb0c4a188415680d908ee03d206cd2b70066063c2f482af068e237419d885501ce07b42b482af02321c9cab488c508a255ac179936681ab00cc05382770ca20a9c32a827d04d209ec31382af01f618943108347055a035429d84ad01ea32e423b9201256e237419d80f7262e036207bc0330372480c1878137101214242cc929681b300cc15781850ad222fc39340d5855e03ec1a3924b01e6036406a8a0e814f0abc05340f5a49603ce08d8178813b0f6ca8f405182020f9c07f8265020e0fc435b80f701ea014407c80f3022e06e404e4117806618440ae8117125d057601981b707560ac446c8d410d4a0982028c03304ca09a435a8107151e04041f380ff07e21adc07b82671bc2481c1a8830f06ce0ac46a0805111d9027608083e701fe099408383f10d6e03dc07a809d08d211b4209811701f2481a083c0330d6e09ac4a286d7020d045e187830d292a0262083c03302020f9c3868945122624fa04ec0330d6e03dc07a826702020f9c07f861107e2) (ReplayFast.packedGroup 6 0xafe1558b28826310dc486841f09d62cfc2ac8131057d10de59a84ef083f0c141998b10802f005c9614419883e106459f949f121a2b1c15f441fa93e253a20cc3230eea527c5a384eb03d651420e3cb37163e2acc0e38b22882b003c00c82270a4d101e5f982af092a2fd2057d2b7015d0f562c782c504c10f1e15783470d5e169a1e2c07b01f50d161a2849d093e2aa21a2c9c90936271a147c043010210dc41b426d84da1a8c13680370d7d09b6136909504ea2bba136c28f04da45ba147c28f01ee0f9475e91cc851f473401583db15de113449891ec84db2bbc56d805304da00cc41b426da34247341f28a5b0b75050e4a7901d007901ee147807b078a01ec15783c680f709b403d827704f600042d982af0ca21aac29d86990d3e182c4eb821d028509b613d80010e6e181c0d2407b868a01ec157826d0b660d14a08821d04ee00ac13d800104d218ac4b286090ca20f540f480bb153e54fc11180f1019e033450743d5855e1c7c6518db90d8e050a1a2c2a5068a182c10e83d504f6105413682ab0b6619444338406882b02ec20f440780560abc203850f265600242f288370991101e0a1845510be156c4bd82bf126655f21a2c26d055e160a136c623068a09ec15782a504da00042a685212b1509b6311827b000216cc2fa826c87df060c41b43c992b6090c1208e6281c30384007890885df230c72d4225861a21cc269406588d20194177822483db07b433e439f882a2892154c53b0d8108164a4918b087245f20f5c205084a07ac15489b3055222bc00e868483d74c5c10241a183d6056c48b803303410aa615788b305522d2424a8b4a855322cc20382050a3614a4157894f055e242c0ad8595057d081610283ef0a3656da102cbef0a36135436a820500cd09ae157894e840b09ec41241d7875a05620cbc8651dc64c7209cc52f10c20dcc9b540ff903e1062049c9570a3900ce0ca8001032e06040c5804726ba024c01980bb067602d44ef839f02c102d63b2827d0c6632fa04ac4131c8500ce04986af0676011c0ca818b032e4d740008181006602d42b282ff1486058407f85670561024e0ca8001012a024c1e480470316065c9ae815f030208cc6a4841301e503765cf8051141902560ca8b9f031606040b080950466065c6a484c501ba02c404b813909b6104c0eb40dd832a1da40c5818102c2025411981971a92000402383c9057a104c15580dd05561da410286530f41081626280010b22068c23b82050dba140472140dd831606041198413032e06546a48001208625cc35c84730b224c9423088831c8502560c58181046606540cb935d1a92000402384c101ba05845cf87690d1e1a2434886b50d5a481420d82ab012a283c1e4826b0d6a0004239841b0a5502560008019012e025409c8513123e166426f86a9252e0aa21cfc0b505fd03760c581810466065400080930792104c023819726ba0e7c2b3815f01ba35243b4852b8a561784721452b8d5a00040e7833d03ad147673089351de513fe14380a7000912de9b382f32b0512d636f86c281070dd4041448b8b0a166a175c493091507b6175879083cf0004399415583da0552033c68f03cd00fe0078066806300fc01843f18ca60fc2215c589096910a629186f085b30ccc2a942d78b6a10aa11ec3e5145506962f781a4844b0b641788faa8237189408d8243047a3ea208dcfb9046a3f0a032c5bb00760b5c23440178ab2005c1578065091e14ac5314065802e0abc112855901e6034428e851b02b61ca4214806518da1cfc25b80bb023508962ac956109fd019628e855901e6146c00b80d10e5210a40ad844503d2019438586d51a7612dcade858d04491c2e2ac80f30a36147400b80d10e5207a40ad806508520abc38595610e351c2e28d855901e6147400b80d10e521c2c392472990161cfc992472583d2056c03280f308521c6e50780bb14dd1c2e2948984844b23e408dc1e9044a2f3200bc51d0ab203cc28d87a10e161b5431b938f0e36109c1a380170236189c392471b8ebe189c38d470b892e14a42478a228a3b123c24b84950a3a28741578bec8a3f1cac291870b1e51110628f844080e301c4af38b0a8cff1a4433f841a826300ac0689311026204d41184595805616520e6c1cd01011c9e29895b68ce31a74338472591ca196a38ec0f318da1e8204ec0eb01391c6631282f322811c5617682e700fd1c4e17882ef1f751c46503849b1411185625085768c23184430a81a28e1f1a2408c470b85b23c4a384c36101821c1e12a82868e031c7465345e18d3617c42f046fda08618ec31f81ce8c7318e431a86371272536a28cc80f0a311bee34f85268cff1a2427b81848c3b10bc43e843083af1e846f791f282ff2c2c59a8a57166e2acc58f946903ae1d4430e817e856b293c5308a51147a294c29782b513562f1a2e4d2b72b0211da239c4730f6211da29fc07f2a2e0bb416b9034810b27542508aea8103020404243e98df6172211dc209047619fc75a43c187d20f0492293fc8a0f0a8c130815c895725bc4fc438583b203ea1a4c4650bb9055629f815486331cd439e8745275e087a175c2eb05d216ea18bc68f0a0d0c167ac916284630e14a9f419d954a0d220c6d21d033a1754031823106324f0c99582a5054e063414f419d80c6575c03180a30d62067418c816d0baa))))) (q (q (q (ReplayFast.packedGroup 6 0x36435a86ab082a0a240f885f5012a036c0c286b5070a014cacd81ac81b7036c40540d98052036403b85f5012a057c1e2828903e216d433581190db20e7414384b50cc5057e35a85f5012a1aac20a815e81b300a42fa80950d6a1aac20a827900ee03640afc31b24561bbc14d880b0359036613282a30d6216d4355828903e217d40ce827b012a1ad433586d9073a1a348eb84b500260084a858389041a064c2114095851207c435586b10d6a16d42d7833d05361912014c28903e21ad404a80290db60362014c0770051036615f8184805316d4355828903e202542fa819d054a057c35882a301b20a6c01495d70aaa06140ff801b0b260b4425d95d7241617d4a3c86ef0d6a0f942ee8305017e066c312813d091a06cc1c48189098d06ce89c9135077643c20cdc83707de15940ae40d9812a0a240f885f5054a1c3c0e786eb0df206ec1f040958b6a1a8c30088890bfa0a942e980d9102e169404a40d98d4616d42fe85d3054a222430080d904aa1064150809583760c2c04a40d98d6a16d444486cf0d6a1a8c15186b102be1aac06c93c50d6a0c1435180bf054616d42fe85d3054a22242ce819b0c4a01c409e81b30a7d066e08783ed102214d40cd957d03d6071a06cc5b501b229e20afc28903e21ac435a85b504e64bec13a827704c60a9415193df02be55ec44485fd0a9e260c3a485d3038606ec0e4818f03961d1c1ab834903e21ac435a80bf053a0b5c13f85090b390a76182856102de197213fc19b1e9e44dc225914082bf098c9ef82a304ee09d497d8273051207c435586b10d6a16d42fa819d04fe057c0e181c9031e0a7418382d50c4a0c1405f813d0f3a3d3c22b914085ab1ad41a4427f8b6a0fd20afc28903e21ad40af4205860a44e48789133226a0f048244035a27a46448cd803520bd0676343839d0321026e1a3809a831b06e40e4812f124105ce1568158814326c40b980a1086e06720b3c20524de23b204dc147275a0ac42388763013502fe09d8ebf00c7113c75b400980124cac00d80192566113421288370bee17e4085806314ca2934142406380c600249958425106e006c959844d02160f32004c5810afe080c36c80bf054a0a9c14d80630eba002418a82b70abe1e8205fc00900c60e0c19d4063840616042bf86d900120e0c22685b30b02175403182af05aa1bbc43782a70ca611dc99592b300360b3c0c6846b2595018e3ae85b300c64b2c35e40638012110c3ae8705017e0a9403140bfa41617641e5406380c6204422140638b6614f496593c2801300240b38062801316042268425001202fc16740098b6e11342c085b3151e1cc422a842500120a9c1528295062e0a1c1f2818d1a56575a0b3c295054a0a9c2e385b70b660a1c212884f10762792031c581089a16cc547873108aa1754212932b2566006c03182cf063a09fc0b386d5135909fe2d987310b02113499585b70afe00641308287151e115439180ed04fd11562ea842505461d8c99592b302ce006c03183ab272909fe13f8019090e4d6a0c6c5810afe080c18e818d0db224da05fc5b70b66004c010801b2656355c15280bf050d11362bf837d0b66175436b8898888716042ea875d26564acc6ed801b059e1b5c1be8510862f0a9418b4421aaf2230216ac3e505aa0e5e157877a85ab0abc1a3865305a90e1636d92a082e3077c1b981970786112c0b8427f85624cacab8865a84d7110c1c4422b85620e9c1434171832e53d427c8d7e814f221c27488270c09008e54284a71501001600282ad04f619543138171014e1dac323838502b20a9c2af92c104ee4adc011837f06023b1c82e919304fe460a0b8c0a70ed60e1431381590abe4b0413b802311460e140538a7b02e2130cab4955728e601fa0ecc3ab03e9029e0ec80fb04d607643d08655014e076404340a783b21e843138693055a09ec05382a70cae09f413b82690c4203cc34a834703ea08ac142805f10de0c343ff84210dc214242e8883311a108aeab483971b7208aa135c26b0d09111e1919293088e113425089f3065e26e2226ca71065e2d72223ca73065e2d7a21cc7d113ae25a42f6443786ea119a18bc1c52b3e1e5a0e2c75d038a5594327869b08b21af20e2c34704f6071418b441984aa1baa207c02b24f90f6e32486e70a150e5e3a5849306d908ae2a2891080bf08ac02f85c885531da415441d38ed205aa09dc655088d034e0758041130d01de09d804100ee49fc013896307b6020415880d3017e01641cb93208277009c1ed86a3081e01dc93f802705624eb40e9805b0bfe04ec21984310dba1d9c16f413b82763e4a0e9c13b1f261a8c207807724fe009c15893ad0d02486423c82a082bf0afc150413b804e03ec002841880ef009c0a387a1081e4eb409d81d302be10dc07d8077136608d497e93fe82bf074c01381470f42103c9d6813b0082051c1a389b312c60f6c040827d02be547c02c800b072e24a20e9c027028e1e84207834702b2258c1d581d30b2e34ac11985710de5074e0ac83ab004e0f6c4b18adb03ae1e841e283471f2604a41c68c1118b21ad40e986610e0110de07d9590883f531426744199306160cab284470eba1a6c35e42bf8c7a210432081ce82630afc09889b2857f0afc98b8aba857f2fbc5a58b11026227ac93f8b290f16297a098c2bf293e1dd45a384190261) (ReplayFast.packedGroup 6 0x47bc079418183160604119419d805210420abc621000a0abc1a3815683370d142f541938e22127424f8ba081f703ec3d0412d865a04b20c4d3ad00bd00d601080110069061611a8ea082ff03b412882ff04dd033e067883682df066410541698712030403f415f861e292a0a0c93d16dd04ee21784310afe177a099c37d14cd04be201813d2812392c2794121a11a3c8c22e906e82334234793845b20e50376543869f00524f0a06dcaaf09e1036619d953f0641035635a80050e7e194c4b783f10cee0e7411540bf87aa152c167409b861a0eac1d688c881230e9c00f408d800a1d941e391ee809f013c32e830480930fa45d9403187921f3200fc01f00520d9a00fc2ad003e07bc94980310ed200a404688cb099a07b42db957b0e8d00c600f82a3078a00c43b483af036e185c014808d0bf20aec94980012b3e210426781d300921c0430c4049a872099c7c94031805200c4024836728250126014808d099500c600f80290bf217d43b483af036e023400086db06ba2534265401f85560014014801f0a9217e42fd86af067202343b480310546012414393030996069c1d98f930582175c209407191ee03540384049803e17ec014808d067201244e9927f053d00c6014801f0002184436c808d054600142a485f90d5e0eac26784a9000205ec93f842a803f0ce40468029003e0aac04680290ed20eac15680bf006101c601d82f71f9500c64c18001099e00c412585b7247e55bcabd801303fa0f341cc81c106ae158c3d04031899e132c07c89830d461abc002800100e200c42db923f2ade55ec00985d303fa0f341cc850503820d5c94b8563013500c642382872832024406c80311cfe3a2c73d857b1cf100c6018821281b316ec7678edd15423a32048c7b30f721f0c41f80d91df23b3c01d8ea901223ba206cd3ed0dda15b205fc2ab0d460014046802904c6099c12580710402215a051d0290b790256019882e811b490401482ab011a49fc156829e811b02343b48001012a0aec1d78837036e06e405182a326fe4cac0d284650871028e9cf83b10146119204ac10101ba20bc0028051050d02368fb82ab011a00cc41d408d8cde47dc00285490bf20eac15182ad055649fc3578001050e184436c808d0d4a141c36d824d03c619dc25f88aa811b000409181210af2514c0a38b6d097e12aa034c069011a16ec17a8e68811b0bcc17b8e8c80d301fc45b82f91cfd013e0278ac5147e0cb4560404f809e29141928a40809f0ccc1948ad08047008c54d403584ae15d2017c01900220202014c0290d6a0232014c6b5005e0aac027929300d200a44e38499155100a60348029005e1ad40279293006a0254197833516b9025635a9293128501a62da86b5005e0aac0279293012a01a430085fd0ba603640148035017d036630a813080d3025401486b1005e1ad402783af03764a4c1558347006a1aac0d2833d00d20f5c05fc335088d0256014802f055600d404a80bf14fa0c9c53940bf805e0aac04a8035005212844dd83271371025609884a1136d01a631d880a80531ad418286b1005e013c1d781b9252600a426b82ab006a4acc35585b500d21a8c2fe80bf0ba61394038865d278a1ad4182825f0b6a180435180a706ea55f497d82750e8e05bc25e82d280d31ad4017804f09ae0aac1e2870f00d2189497d883b050d01a635886ab0d6a00bc15583470bea069419e868f009e0ebc0db929309ae16d4034851b0a2e078a034c0350d6a00bc155834709ae013c94986b1075e06dc1e2870f0d1e0694355833d26fe503c034809501b243dc87182dd067e25dc25089f481b300d435a802f05560d1c26b804f25261ac41d781b7078a1a3c0d286ab067a4dfca078069012a0c140dc84bd09c605a416e82f321e643ec819845d04ea3d0a034c069012b1ad4a904069836a2692027c02f06ee09ec13c838304e60d8435a84d705560d1c01a86ab0d62013c03b8629034a0cf46ec88570e5a09040a082b50261013e017802906ee09ec13c838304e61ad426b82ab006a4acc1a386ab0d621ad403b80bf009e01a43bb817e809f069419e91fe805f00bc13c827b006a1ad42ee9590805f013c01780010d6217d439f85af006a17741e286b510ed013e01482b1005e013c1e28185004e1ad420985d710ed013e01a85dc805f00d42ee86b10a9e00d401482b1009e16d42fe80952566009c2e986b5017e01a436a813b0d9e00bc1699141097a143469940958d561ac435a93c50b39013e01482b10b6a013c30085fd0ba6527c38e40698d6a1024182404f800200a415880350b6a17d436d82c7030a537c1ac835b04ce0fc40db840e806b00a435586b10d6a16d4416809507ca17d4a60866b02321b64110833d01b20ac4013949f0b4204bc36d84b501b64dfc9d78db90382119433d9263009e1c7c347806903c600d206dc6b50d5600a404a85f5298220b433586d901b2036a097c35f0aae04bc18f40db8562036c95b870281b709e41e8831e81b31aac35a94c10cd61ac406c831f037207241d783770729036635586b10d6a155c1bb83af036e4dfa01ac0351d91025635586b50b6a222418f812f026606e449586a30d62180441680290d1a0ebc11882b080531aac35a85b50052036404a888912560c7c0e482a104aa1b3a04ac5b50d6a00a404a80d9873a0a6c44240958052)) (q (ReplayFast.packedGroup 6 0xc245d6810b0a36493462382b318da35e406c4083804e012424a8017055601ec19d8bcd15d22a5c08982a516a218b4599806d0646535c5df95450fe2212c3f587cb0fe61e943ac8bf301062fac99c8be5025616fc276845705b24e9432681b1047e0a4a03dc49516f901b657482ab177e0dbc5be404f8d1e04ca024c8ff016602e400b82ab2aa20c8c55183b90fde1f7424a80a5055e017c024807b054a2d44316827504f209444a7804f0b9a05941ec814c809f0abc53182ab2aa22a8c24a8027175a013c1b2806d015501ee02f849517ca01ec1528b5080f718b4551812b055e298c00b82ab2aa20c8c1dc87eb0716077c24a80a5000a09d413c8251029203a409c80c717e6013c36b868f0f2d013e1578a63002e0aacaa8832315460ee43f987a503be1254002802701be2eb4aa6836508a602ac98580c320c5012615782bd05fe0a945f28b9916a2013c4a7402b892a2c0a011c1c3048e02aa00bc2ab002e00ac15782ab002e1244a4f848f15520f94011954280570c141fd80d0802f00ac13a802b0092005c03d80b30172009c2ee86fb01fe527c05980b90bba1bec10180bb0d3e2504a2782af128e125446d80a5054a09e40bf80290e8205245668b9510422dd203dc02b0092005c03d80bb293e0abc494827904ce1514117892c8057005c013953f014e527c2ee809f06920a34015828518da1cdc30781a4816f207c38140ada0960be48a940a780f6564202fc02701762f32024c0490eba177434f86bd00521b02027c2190259012600b807b03ce005c03d86fe802f527c15780172a860124157949f001a1d6405d8a631546029424a8b7d09b205d40a5862502a2053c28d882f17d62eb408193c680930abcaa18aa300470cdc4a74017a93e009c00b81e912f1005e49b80b7004e527c06f8017103e008c180804907d6172c7a7867916462acc59b88d708ae054a024c937019d008e00b8937016e0124347875d0dee009c40f82af1cee260c53a93fb0ba6029c0338019086a569a00bc023126e02dc152949f055e005c347875d009e017c38e80a7855e03e447f841d2b21017ea4f8027055e037c2f68e770aed013e9598572802f527c49b8023004e23fc15282232a7e0abc027822d00be162400b8484809f0c04a4f89370196008c1c780b7004e23fc157800d060a013c0df825f014e4c343ac85cb1cee028c3fa827b01f23a7c05683db17ca1a5c5cc40cf84f65642065c0272a7e56ea011c937004e23fc15282232a7e0abc34f84650056008c5808009911200a400440238be60acc23282af293e003401182c5060256ec00b8bf315362e045768bc3014e2fa43ab8540802f56ec1808217293e0abc006875101c61f2c075801709b22d4431280cb019e03d45ee4017802e02b6157800d09121a0c63689c1145202b2075cbbf15ba2a140a081bf0289038ea6b82af10561fac3018bbf15ba06fc0ee4023a93e535c157802306da550c10b82af293e00343ac83a50fd6101c0718bad15aa2d941c380ef1755038e3f086cd265211f455f40b7926e09dcac840a39cee00a40518ec1030a3a32051d08b01450116022832a816305e404a40ad8c7618fc4d74087804e021a055cec311723b34228827d1cb102a68b782e321f501060548029008102a60208279023d0106054804101560abc21d40a9883602a429e875f031502ae2a180a98152055c33a40a982ae09e439080290cb501160148a18801b02b4055800d01522f04058959715d62a640138bf117da02dc052843f2a7e04c419b8045249e13ac3f98be70fd22bd425284fa816f2a6400680b115d602a4acb8bf10f1a2dfa058c027015207a405d8978815b0aac055c7a1015300345f6931715d656dc28d853d17ea00f493f8bc0807b076c1e1819706e6112c6bf400d807a00345f78bf4801b02a40558bc1001a2a62055c03d0a624d7a054d317007b00f424b8bf0807b28841558bc101522fd4952803c815328845bf8a99001a056c1b884e703d22a64013897f17e203cc4bc8017088a02dc05885c2807b14dc36a803d06c2209201ec2ab178200f400b8bf0807b2a645f884eb0ce22f9a006c1df0eaa1b941cd848307461fcc3d2883115d625fc0068a95007a2fc40ee852d273a13ac0be81b117ce04fc09e84b302ee038c09a8a21004e08c201ec00d07361b943938a94801b03ac0ef80a50eaa1b941cd848307461fb442487eb0f961fcc3d28aeb12fa260422b8951015602a405686f527a628843648027054a40745a98bdf007a18c4065821b04a61f245bf8111001903ae05281df0eaa1b941cd848307461fcc4188aeb17e207742758be701d62fb40bb87a1004e54fa075c7e902e10346013830508123ada024c027055e050a022d59709c100ae34f803f105a009c40f818d08c9009e565802b004e1afa011c023148d00ae075802b293e186a015cacb005607ac021804500920344a4f81e281a30abc3058c6b098d01260138d17043900ae015958d0cd2012406885b9101a1682068c4bd02510126334802b2b1a00bc06882af0afa161c31f89670b424cfc2ed8049025107ae013808100ba345c63641e381d600ac01382af2b222b9c9ff8243129d072e32581c2838f04f403f41c3a2f6071c22881c2838f45ec227919e838709f47b741b7912a06d60ab85fb0ed9047697e811c8367055c441418b82ae) (q (ReplayFast.packedGroup 6 0xb9453b417380f24f7491f8141855a0cec3b28a7680f301e446e40b5838a25aa03cc1ff010e06cc3cd4041808201e40db40b19c7e014a03cc173008302d40fb82a7016a010405780f3016a010499581a126e90106156804080c30cec2fb83c7297a0d0a020c27900c202d40a08061016a1abc2f885f70eca06d4020865303f60cec03c838d10ea02c208fc033289e0632058d5a501e501e608f86b504ea1ea46b28321038206e40e48393016211dc0738078836b018405a876b243e06e432986af0d6a0cec19089a7076d04e603181390d4606d403b413980c607cc04383c502722f8cac84139a29e0f148a8864b07ca412c42990b107f214cc22b88451ea21ef4a438877125204e431241f384ee225a0f4c2f90c49018e031807d1d7d07160498247114106fe12290ca81c706fc5ba849901c506fe07181bf09262dba0dfc0e3003a12045b8418d8d4a06420b2c1650d1e07143cb86d10da606344b9959f01220cec0f4842503b21c8c36b8a8f0e621d740df89a7043d06fe00480ed064230cc0e08393275a06fa0f4c68f109e071600281570389079e1e5816d0892097408841a78e9e416201ec5250079023631b808c83170f142a4417982ae128a0a5c033029505961e281e6821309b477c4003800a000a082c15711bd02fe2c08178811307a405f800c80fb0f140448277020a055c03e800504f647dc0b24105820a01f40ab80050ca24f0c34d9564820b01f400286be80fb01f40f980fa80fb01f433980fa80fb16e40448157000a03ec4b2860d078a1d9c2d58a1902120f7418581b90abe0dfc03e84bd020904260ab80ec820b0f14044800504ee09a413d84af040902261058089059a1624a6f8157000a062c35f4089811216e44d3408981f60424010820b034e055c0828ac3011250420f9c1f3041904161e28105010e006c10581a70436200c10985688437001407d927f078a082c53c827d1459084e57a93fa8417082c07d420d800a1dbc92f420b800a0372101c22901d903ee0ab80fa8313482c0c4420181ee37441788fb083ff4bf446e40d18cce1b7c06840cd88fe03320fec2c90596006c64941f7805215720fac87b089e10f4862406f95362cdc03780c283e30a6c07640bf85d611fc05f419b85b63f2a042c41b02b50006000808481f7000407d40d58002066a00bc01700020352050c001014107be00b82be81a7005c06941eb802e0aa20e9c01703a507a6000847a83c7000411541d9800207620e2c0010389077e00b851883bb005c33f41938002064a0edc0170df905ae00b816a839f000412c41bf800211aa0d8c0170add02f600b80bc82bb00040ae4079800201e20d2c0010815068600084868323005c521418d802e1ba20c5c001049d061600b86ca82ff000412d417d8002140a0bcc017085505de00b8a0e82eb00045054171800224620b2c0011195056e00087a082a7005c475414f80020a7a0a6c00114d1052e000883a8293000448341478002051a0a2c00112c5050e00089b28283005c43c413f802e1b6a09ec0170db104e6000889c826b005c452413380024cd2096c0010b1504ae00b81ce823f005c2c94113802e159a088c0170a75042e00b850082070004a6c40ff800234aa07ac01709f903c60008dce81df005c0c840ed80020ac2075c00103e903a600089c881cb000450240e3800227da06fc0011399036600089e081a3005c0fb40cf800227ba066c0011425032e00089ca818f000450840c38002288a05fc001143502ee0008a308173000450b40b78002273a059c001138d029e00089ec814b00044ed409f800226d2041c001141101ee0008a3a80db00044f84067800226f202fc0011429013e0008a34809300044ff402b8002279a013c0011389005e1a380018002017c00080bb000207a400b8005004e03c40948f93019a238a00ac539034100060338001103e00aa000c0170d6a005407280b901da083c155833b0166012400082ff04a21a7ca4f800506420d543cb8927099d012613c80148057009c401841300910056152949f002e005415594d700ce0abc09885e3009e0c8c015862d092a2c9c48e8ef0802b0aac0368027002a005c033807b247e49042db84130d5e17d440f800f0026036404183cf02f613dc1e64083804e104c00b80670d6a013ca9f949f083e0f8a03dc08300da005403d801700ce1ad426584cf002e013ca4f8005195a3e4a03dc027054a019c20985d3002e001435a953f055e0cec35286b70d5e17e419089a7017e0a1c03d868c810702dc036c02700ce0abc02485ad100601b420483ff103e252a036c049004e005c002861f002e0014013845705dd019e013841b0ad20122027c06d002e019c15c869f2b32009ca9f828d002e001435a8a8b009d01b6033806d002e0ae4041804f804e013c152810b0d3e54fc15780f90092002411e85b10641020e0138067002e0ae4152869f056e0014157841300f7175c7c9406d80ce1c5c00b82b90d3e30da033c75d009e0aac1528017000a0cec033868f151e1e5c10f86d300260b0c143923f12e5019e013801705560cec34f953f000a0abc190868f0f2e25cc2a48008809f005c002804e80930abc006949f01e601240138bcd092a01b400b83230556535c5df95450fd61f843f987a515d22a5c00282a500f6044c19d869f0106019c3478beb0266) (ReplayFast.packedGroup 6 0x6401a804906f606640ca8273098a21c428f845101c5006601f803500ee0994014884103e600442fc83c5003203b41c1876903a61bdc30c801b106e06b200cc03f003201dc1518413007e00d41328279005221040f985f5078a270c23a89a30d3e1f9c00d813d025254ac05f401b8b1e006a01fc03500ee09940f980290bf249fc3b380dd008a03b40b5841313461e6201ac077082600a40578035016e09d40304035815e007c07681f32a6600a44208011078a040492080cb006a0b2434f803e81970a040e840af802202bc9208029108207cc00f80ed00ee17e41e288370196074490582df008e081c397887128361a82065c0ed02ca0f1401a872f008e0a1c38481c10b9604449e18142815f00a4057801080c300a400f80110bf20184057d241016d018607681f32a6621041e2890103a20a1c01a81c1022200fe0808177007e0b2200dc427144d0066adf8146802300640148841009217e41e295c70022019c03082792b22113c1004011805209cc10a801f0022004c2d180ec803300640228146803301dc2098029015e21040d680d7001e006400d86fb0cca1d9c0a340af815e09cc0654035806a03b20a6c1a104c606d4150412b9342060a05ec267017a1a9c18c84148213135c49b402386ea008a078c0730299036624f802680e701cc03a8026819b042473982f91d15031e53f88b48173493c010405f804e13ac05d402182e200840ab849900bd025e076801d039e074420080d104d5008601080970922126406340978042003424980b880430f1406c876702a64c5c010827501e203fc066855f0616014c0dd812b012e04cc20d8413149a19b40a84097a836025c0ed828502a104ae5de81dd025606ac23740cd819a05e2010d31702a61d9c39383c502ce0c2c7c981bb16da03b45de89a30c861a7c1c8833d00421a94095841682cf054c3b38727078a059c4148f930fae187403b841282cf0f147c9861d0339054e39381530d3a1d9c2a38303078a3e4a0a9d31701e2011404a8279008a03b40a9872701b21a743b3854706060f140b38049077a12f451941678ece122c0ac869d0a8e0c0c5f783c503f212c409e839d096a10840be816682a74c5c08e869d0e4e1d9c2a38303078a122c13a827325022fbc42e87bb29c9054603b842117a208dc0fa409392d6091404940cd8932033209dc499004d0366098849901b103a60e880ec81c7184c2148858819707b402440b7a3ee0122054c52301510186030905503d245ba059c57d0b0e17540f540af80ca012204fc5e71d11019e2668048804f03a40578bef019649fc05b80270166027c01e8066816f03a439380ae816703a498b80af892a02ca024c04903f6038a024c0b703ee01240578bef02a606341b981fd0fe61e9429793d102a21c9c09d41fd815e2fbc0a981f7031a0dcc3aa95ad009107ee93f80ae83ef4c5c05741f3a54200a4acf41f18072018a072c0630072021a05bc499009302bc5f7927f2b6e4c5c07280e30a62012405b40f5ab8e10b424580f4809300f402441e3870605920efc3750349057e90290430e1904e600286eb0389047608e808682431d1414b94848103048422f944c808707240af4039810200e41e2813903be010c13c87188087010c04041df878a564209cc06b03c5020608e80811e2a014c02e81de810304741e284ac807301ac0f1803880870f940358ebd027100e6182806b027204741e283e520aa4ff43fc87730072010c0038081098242d402e915f10a2456201cc3e500d604e41e2811d20aa4ff440087bd22de010c040828f228200e440a8f5e83c7113c09c41df80ee10420d7c5c11ff905e60bc8481017101be0378a9a81870a24076406f80de2e0419a8b3680df01bc5c081df17e61d9c061800d03c62f0c1d087f30f4a4b04adb8aed0602146c16c81af2749078e0ef927f17e5077e06184a10019007600e81f0839f00741014001803a0002004c01d0011003600e800c81ab007406a40a1803a028203bc01d00ed071600e81e2826300740984193803a064a0e0c01d039d022600e8088836f0074ab741b5803a17120b8c01d02e1032600e80c883670074444414d803a053207cc01d01f1051e00e814683630074a6e4143803a050a0d0c01d2af503b600e80ec81d30074074418d803a2b320bcc01d1795056e00e8afc8177007405d40b9803a02e2052c01d0149055e00e8bd281070074041407b803a01ea036c01d00d9054e00e8b94829f00745ab4141803a3052027c01d009d04ee00e8b8e824b007404880ec82170c340fe4105803a056a057c01d029d021600e8084811b03ac107403b85b600ea03cc019044e0982030c0f70e264252020ca2505160e7a00ec01d0082055c7c9401d80c201e400e839680c301e431b8179055a01e432c82a7015e0184046862e80c301e431b801d067601842f886af0bee21d40d88011003200849fd815280f301e41cb85fb03661e6c03cc2ad06761d9434f8303067a10cc008802100f2049498b945301e6042c08281de80f30ab43b2833b0d3e0cf421980210606010490c807902ae0a1c09d8141079611b4924868d181a0d2c1c44141855a1d9419d869f067a18d40958653028105ce4fe80aa82770a9c141813b0eca0cf209dc2a708660064995863902f101e61568079027605cc00884330dba536c19d87650346)))) (q (q (ReplayFast.packedGroup 6 0x9e403380570385003e004801b0092019402a8025098602d2004c0490056009c00d8209001200ec0a58287007a1ad4308803502e608dc32f82951aae175490e80e90dde4acc007807907560ed4107403d841200ec0a58287004e006c01e82a312e2036a01ec03b0412052c07681d100d6017a004c027074e03b401e807706761abc35b8009033204ac948831300f5002603b803d0d6e1abc1d38279004e1a940048bef071209341c88f9280131adc35783a7067603b40ec807b243a0a6400e8401069e04d40044077807a09e40158077098601fa03bc03d074e099413c802b004e29ec4b99043135a05bc03f406b8036082473e845d118900f603586b5007901ae015801b00d64c5c042406b80d61ab4359868f074e0cec348807680ff006c049407b8b4a051a03bc3a701da099413c802704120e2404b948500eb4a54068403d804e0824125803d0f2a09e42dd82e30e7500ee0138e0d00761ad4122895e80d7009c00d82091c0209140d440578482015a032c01b048609140314025804e082403280290049019e00d80ab05ce018a030c0270412147c054845d01c5015e16d90f880ab009c2918a908077009c00d80ab05e60b6c7364035804e0bd401d4031838e02aa013c02b006a009c02b8055006a00c4013807d041207440148067020215944174057806200d403e80490052082402b80610202014404a828680c3006c104868b00fe0be445b40578036082411d82f5014501562e3810b09a604fc0d94041a62e258418581b901fe56ec27283de806b010401382a30056012400280270062006c104833b061a55a41798363006a040470980950e0d00d600d820900690106013803104120104080807d0d7e384c12a8287017a20ba013c055000a0824013810100ae014404a81c480af015401380ed075a015a02fc05f046e06fa02fc01b14d5015e684815e804f0154092805501da026c02480310036082402b805f05e6009c6c38035806a09141b54027804e00aa02fc01b041255a401540578062012400d820907f9015602a80ed00ae48140148d0880af00c4076801f0d7d0156018820900ce00a4020c01b00921c54031862505e644cc0e18405041223bc26e403180820ae4020830f074e03b4018805500ae010401883a701da0c342d281010d8a006c35b83cb106e18f402f85f912b206b202fc041074e03b418685a50111015e00d841b006201240208323021e0d8415983a7004204b43f787d905fa19e4076830d0b4a29dc3b380f280ab044c0c140418062040402083a906ee384c420821e808300c402a9205240e162402b80110412006c45e804080af118c35f405580aa004402a80ed0062099407c8de123ae03740f7837b07ee0a64075834080ab006c20d80310d7e1304913866b23ae384c1a684c30a2a006c1bd856b0cf2012403e82090b3e03b4144802104f21f1c132810f06c20acc1ee8df3001a01bc3ac805505320a6c1a081d507461fbc3ec889305f9015600d82091cee47e46c38ab316621ecc02a8196808339dc0154031808200c435a801b083600c415c8031041201041d3826504f20c3409c86ad0d6603b435a856b0f6e0fcc346838902aa03ca018c279008200a400d8209005600c42288056808309e4030805f009200141d3807707ca0104076806b1b0e08dc112807480ef017c0308049000a0104015806b046e01d42e381b280eb224417c84511e75010603b805f00c20124002806b1b0e091411b80750036082402085511f8501de02f806100920014015807300d7006c10480cd08ba2132030c05f00560e9c0248061048a08dc07681af044a01aa03ac10d099501ae86782f91f81018600d8e6f05f23b7202fc209009203dc31282f9015a11447b0405780360824063403d85f20b82012c209022e29b200dc02b00d60824024801b004a013c34580f711c22b6c0724025809e00a400d804900d600940728243020d0096014801b009205141048adb004e22ec01282f3011500960cd807e803701240438145004a01ac104803d06c20b9c17982db01ca05640eb83ab009e1a2c014805700360f9c021883902ba0166043835306a205b40b0840d052e040c0e6401b8036257a02bc087078a051445d8efd08ba3f52027c08700ee05d201ec087078a009401e828f02fe23ca01ec049010e0f14012806b00ee00f4072824305da226a01ec087078a009456d88ec804b021c029805d033a0092013c209096d0096012806b010e07c413c814502b2014c1d5805900ae02740c083b504120124a80824a804b021c191827917c601dc12181c305ce08241f28ebd07f1006601380ed00c200fc00c802b092e017c05d81e300ea01ec182803d067202940248083070200943ef801510621104027407580560cd4024406180c200fc2ac802b014e021c079800d00ea13bc07685cf0326062410c8e98814f156407a814680c3156406a80c926de04940084027892e009a015c02b028500f61918115009100ae93f806102864c5c0108143015e029c06f8767042200f401540af97de050a036c2a3007d018624c8130808b011408e827900b649fc07d829080b71da402d81bc808b0a8c1398e771a1202cc116403f808a1264076927f007d0116076927f019e1254036403f892e053a01acfb91f8608dc738401b84723efa00cc1e503c2009a008c0290022) (ReplayFast.packedGroup 5 0x14402b86af0676048c0c8400f800e000c357800f002e011c08f833a802f001c35a800b0316030c0019241078a019c012400f800e002c0019241078a052c074400b8006001c1e2924104f2002c0cc80268017001c01080c304f2000c02483612482043c35a8323078a04b43f787d900960acc35785f50bf2002c39f801d002e0ae425f8077030a0e22005c5f90bea1abc07781a3027e0e22001c0070d6a0f94018800b005e09d40c785e906761adc13180c30006003c02e40038092030c35b923f005a004c19d802b00061ad419185e3042e0384030804f06d201c43e085a90fe202e440284d1011d00c6003802f00ea012491f802d0026098c00186b50016062c35b83e5001e0da403883b30b520efc06081690ffa02ac018881b025e13d42688559079a00ec050402f800e1ad400586b70092092c03a800f800e17e40bd89a72a02019409f81e6801709cc00386b50bf217d402483c500ea09e40cf804d06760c3426589a72a02017ca574007878a00dc022800f083601e401c806d0056001c005400f808a106c1e2800f000e00ac017811d02660a42022c079083600e408e8049006e016c015811b008a0ba446a4079878a003a01bc3c5006d00fe0a6803e80ef048401f407585120492035c419007d019e384803e80cb0e7401f400b8512002a030c401007d017e093803e80bb56bc01f4059852e00fa02bc257007d00260048f1480ab0024824405380124152027c0090491012e00482fa80870024744403d84aa00fa01dc643007d00de20d800d0072012401ac021066200aa013c00901020462006c00f006e003200cc02705460062006c00f001a0412000c37500022ba2006c9fb001a003c082400da62e012401d81650042003407880ab0292127c0d8400d806a0cec34f80ed001a4bec02580fd14f60a64046400d801e00ec0b28049060202ac0d2806f001a10dc09d4035801200ec0b28049006a069c0048021005603c404f81b0806b002401d8165006900ee007810517de0e24132876701da0cec53d87b707960fcc3488074806b003c00683010396418a00ac00927fd003e20d80490972003c02783a7028a00541d5803500a608cc02e8187018a1a740694035874e00bc08e83790bd2063c1d683ab074e0a8c1439353013209c4073400f883604dc20d80b1083612e41d683ab074e04740248035038a00ec00781450086537c1888059107100ee0a2811d0496274c1889501061e016201ac2a30971009e0a0837502b50096004905920c6117478b401b801200c482e400f801225c46ec400980fa012400480270412003c01491f704f20182007c02b009200240138065001e)) (q (ReplayFast.packedGroup 3 0x1cc004816500aa0dc40374009800a012401a807d00a609e422b8008800b000c002800d0122030c0059241247e06840db803f0026174c0e495bb0799002e002800d0d5e024419d800f001600440198047023e2fec046400b801e052c0078005001a000c005816501220cec35780c301f203a4143805100b200f419081a303720f4c371400f800a0034001800b02ca0244024833b005605640618021005203e4125830d00d203c403784cb134e0dc4438801b007a01ac00780d48023001400a400f80820a1a005c005000f09e400a4003800e00440018091000d000e0ac800b000e0f1400192410186003c01984ff01d2) (q (ReplayFast.packedGroup 2 0x4139811d000a000c01580070092224c19a810903c6007c523802300dd001e015800104e60474002807302ca02ac0248035066a135c93f80d900310006024802b0006021c002800909ae078c93f8007003e23bc00c800b000201ba005c0730bce010a003c07d000d0026024802b000a000c010803501ca) (ReplayFast.packedGroup 1 0x20474002800700c609d41398003005603c40b2804900de002400f84d703be42dc6848162801300841b886ba800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32030 : (runProg 6 (evenMask 217) (s32030,get4 s32030 0) p32030).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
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
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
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
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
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
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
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
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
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
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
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
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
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
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h38 h40 h76 h84 h86 h88 h90 h98 h104 h106 h108 h124
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u102 := (R u38 Z1924 38)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32030 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3641,(R Z7136 u98 98),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4822 u90 90),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1832,Z5832,Z1832,Z1832⟩,⟨(R u49 Z2706 49),Z6596,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3978,Z7268,(R (R Z188 u76 76) u84 84)⟩,⟨(R u86 Z1120 86),(R Z4992 u76 76),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R u40 (R u38 Z2034 38) 40),Z6058,(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,⟨(R (R Z2989 u42 42) u60 60),(R Z6754 u98 98),(R (R Z2989 u42 42) u60 60),(R (R Z2989 u42 42) u60 60)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4216 u84 84),(R Z7583 u108 108),(R u65 Z440 65)⟩,⟨Z1341,Z5191,Z1341,Z1341⟩,⟨Z2321,Z6202,Z2321,Z2321⟩,⟨Z3211,Z6890,Z3211,Z3211⟩⟩,⟨⟨Z702,Z4579,Z7697,Z702⟩,⟨(R u86 Z1540 86),(R Z5550 u90 90),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2527 113),Z6448,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3355,(R Z6999 u98 98),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3733,(R Z7178 u98 98),(R u65 Z28 65)⟩,⟨Z935,Z4865,Z935,Z935⟩,⟨(R u38 Z1880 38),Z5943,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u86 Z2783 86),Z6662,(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R u65 Z239 65),Z4046,Z7321,(R u65 Z239 65)⟩,⟨Z1181,(R Z5033 u76 76),Z1181,Z1181⟩,⟨(R u40 Z2050 40),Z6087,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u127 Z3056 127),Z6778,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u106 Z492 106),Z4358,Z7621,(R u106 Z492 106)⟩,⟨Z1393,(R Z5257 u84 84),Z1393,Z1393⟩,⟨Z2352,Z6232,Z2352,Z2352⟩,⟨Z3227,(R Z6912 u108 108),Z3227,Z3227⟩⟩,⟨⟨Z720,Z4694,Z7732,Z720⟩,⟨Z1629,Z5647,Z1629,Z1629⟩,⟨(R u49 Z2543 49),(R Z6494 u98 98),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3454,Z7031,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3794,Z7223,(R u65 Z62 65)⟩,⟨Z984,(R Z4908 u76 76),Z984,Z984⟩,⟨(R u38 Z1929 38),(R Z5990 u98 98),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u127 Z2850 127),Z6695,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4090 u76 76),Z7351,(R u15 Z308 15)⟩,⟨Z1260,(R Z5102 u90 90),Z1260,Z1260⟩,⟨(R u106 Z2172 106),Z6120,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u124 (R Z3122 u108 108) 124),Z6828,(R u124 (R Z3122 u108 108) 124),(R u124 (R Z3122 u108 108) 124)⟩⟩,⟨⟨Z585,Z4450,Z7641,Z585⟩,⟨Z1464,(R Z5302 u84 84),Z1464,Z1464⟩,⟨Z2390,Z6288,Z2390,Z2390⟩,⟨(R u127 Z3255 127),Z6944,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4743 u76 76),(R (R Z7760 u98 98) u108 108),(R u79 Z747 79)⟩,⟨Z1765,Z5714,Z1765,Z1765⟩,⟨Z2594,Z6532,Z2594,Z2594⟩,⟨Z3512,(R Z7058 u98 98),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3868,Z7245,(R u65 Z127 65)⟩,⟨Z1075,(R (R Z4936 u76 76) u84 84),Z1075,Z1075⟩,⟨Z1977,Z6024,Z1977,Z1977⟩,⟨(R u49 Z2921 49),Z6727,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u40 Z366 40),Z4152,Z7423,(R u40 Z366 40)⟩,⟨Z1296,Z5145,Z1296,Z1296⟩,⟨(R Z2237 u108 108),Z6168,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3166 127),Z6853,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4522,(R Z7679 u108 108),(R u79 Z658 79)⟩,⟨Z1500,(R Z5520 u90 90),Z1500,Z1500⟩,⟨(R (R Z2502 u104 104) u108 108),Z6408,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u127 Z3293 127),Z6981,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4773 u84 84),Z7817,(R u15 Z765 15)⟩,⟨Z1815,Z5767,Z1815,Z1815⟩,⟨Z2645,(R Z6560 u98 98),Z2645,Z2645⟩,⟨Z3589,(R Z7113 u108 108),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3651,Z7148,(R u1 Z9 1)⟩,⟨Z864,Z4835,Z864,Z864⟩,⟨(R u40 Z1836 40),Z5854,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u113 Z2731 113),(R Z6612 u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3998,(R Z7286 u108 108),(R (R Z193 u76 76) u84 84)⟩,⟨Z1129,(R Z5006 u76 76),Z1129,Z1129⟩,⟨(R u40 Z2038 40),(R Z6064 u98 98),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u124 (R u106 Z2994 106) 124),Z6761,(R u124 (R u106 Z2994 106) 124),(R u124 (R u106 Z2994 106) 124)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4234 u84 84),Z7587,(R u65 Z449 65)⟩,⟨Z1364,(R (R Z5224 u84 84) u90 90),Z1364,Z1364⟩,⟨Z2329,Z6211,Z2329,Z2329⟩,⟨Z3215,Z6895,Z3215,Z3215⟩⟩,⟨⟨Z707,Z4626,Z7708,Z707⟩,⟨(R Z1549 u90 90),(R Z5565 u90 90),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2531 113),(R Z6455 u98 98),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3376,Z7008,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3756,Z7185,(R u65 Z32 65)⟩,⟨Z961,Z4880,Z961,Z961⟩,⟨Z1912,Z5960,Z1912,Z1912⟩,⟨(R u86 Z2797 86),Z6672,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u38 Z256 38),(R (R Z4056 u76 76) u84 84),Z7329,(R u38 Z256 38)⟩,⟨(R u88 Z1216 88),(R Z5051 u76 76),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z2104 u42 42),Z6092,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3063 127),Z6792,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4378 u90 90),(R Z7626 u108 108),(R u15 Z518 15)⟩,⟨Z1397,(R Z5265 u84 84),Z1397,Z1397⟩,⟨(R u38 Z2362 38),Z6252,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3235 63),Z6916,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4708,(R Z7738 u98 98),(R u15 Z726 15)⟩,⟨(R u88 Z1647 88),Z5662,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2547 49),Z6500,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3460,Z7037,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3823,Z7227,(R u65 Z67 65)⟩,⟨(R Z992 u24 24),(R Z4915 u76 76),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R u38 Z1933 38),Z5996,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u40 Z2862 40),Z6703,(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4104 u76 76),(R Z7358 u98 98),(R u15 Z318 15)⟩,⟨(R Z1282 u90 90),(R Z5110 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z6130 u98 98),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u63 Z3126 63),Z6835,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z618,Z4466,(R Z7646 u98 98),Z618⟩,⟨Z1478,(R Z5309 u84 84),Z1478,Z1478⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6310 u98 98),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3259 127),Z6962,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4748 u76 76),(R Z7766 u98 98),(R u79 Z751 79)⟩,⟨Z1787,Z5728,Z1787,Z1787⟩,⟨(R u49 Z2608 49),(R Z6539 u98 98),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3524,Z7096,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z139,Z3878,(R Z7249 u98 98),Z139⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R Z4968 u76 76) u90 90),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2015,Z6032,Z2015,Z2015⟩,⟨(R u113 Z2946 113),Z6731,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z390,Z4172,(R Z7444 u98 98),Z390⟩,⟨Z1300,Z5153,Z1300,Z1300⟩,⟨Z2247,Z6182,Z2247,Z2247⟩,⟨Z3184,Z6862,Z3184,Z3184⟩⟩,⟨⟨Z671,Z4540,Z7684,Z671⟩,⟨Z1506,(R Z5528 u90 90),Z1506,Z1506⟩,⟨(R u49 Z2509 49),Z6414,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 (R u124 Z3297 124) 127),Z6986,(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4780 u84 84),(R Z7848 u108 108),(R u79 Z786 79)⟩,⟨Z1820,Z5778,Z1820,Z1820⟩,⟨(R Z2668 u60 60),(R Z6566 u98 98),(R Z2668 u60 60),(R Z2668 u60 60)⟩,⟨Z3613,Z7117,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3699,(R Z7166 u108 108),(R u65 Z20 65)⟩,⟨Z888,Z4849,Z888,Z888⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z5863,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨(R u113 Z2739 113),Z6619,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z213 1),Z4012,Z7290,(R u1 Z213 1)⟩,⟨(R Z1153 u24 24),(R Z5013 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u40 (R u38 Z2042 38) 40),Z6072,(R u40 (R u38 Z2042 38) 40),(R u40 (R u38 Z2042 38) 40)⟩,⟨(R u124 (R u106 Z3005 106) 124),Z6766,(R u124 (R u106 Z3005 106) 124),(R u124 (R u106 Z3005 106) 124)⟩⟩,⟨⟨Z465,(R Z4252 u84 84),(R Z7596 u98 98),Z465⟩,⟨Z1371,(R (R Z5232 u84 84) u90 90),Z1371,Z1371⟩,⟨Z2342,Z6218,Z2342,Z2342⟩,⟨Z3219,Z6901,Z3219,Z3219⟩⟩,⟨⟨Z712,Z4638,(R Z7723 u108 108),Z712⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5581 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2535 113),Z6464,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3413,Z7013,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3762,(R Z7192 u98 98),(R u1 Z38 1)⟩,⟨(R Z967 u84 84),Z4891,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1919 u102 102),Z5968,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2826 63),(R Z6678 u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z275,(R Z4070 u76 76),(R Z7333 u98 98),Z275⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5062 u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u106 Z2112 106),Z6098,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u124 Z3108 124),Z6816,(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4406 u90 90),Z7632,(R u79 Z551 79)⟩,⟨Z1405,(R Z5272 u84 84),Z1405,Z1405⟩,⟨(R u106 Z2375 106),Z6260,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u63 Z3247 63),Z6921,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4720,(R (R Z7743 u98 98) u108 108),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5683,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2551 49),Z6512,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3467,(R Z7043 u98 98),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3842,Z7234,(R u1 Z91 1)⟩,⟨(R Z1046 u22 22),(R (R Z4924 u76 76) u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u40 (R u38 Z1937 38) 40),Z6008,(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,⟨(R u88 Z2889 88),Z6713,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4112 u76 76),Z7375,(R u79 Z335 79)⟩,⟨Z1287,Z5116,Z1287,Z1287⟩,⟨Z2189,Z6140,Z2189,Z2189⟩,⟨(R u127 Z3151 127),(R Z6839 u98 98),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4482,(R Z7650 u98 98),(R u15 Z622 15)⟩,⟨Z1490,Z5469,Z1490,Z1490⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6330 u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3266 63),(R Z6972 u98 98),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4756,Z7775,(R u79 Z755 79)⟩,⟨Z1797,Z5740,Z1797,Z1797⟩,⟨(R u113 Z2622 113),(R Z6547 u98 98),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3543,(R Z7102 u108 108),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z159,Z3882,(R Z7254 u98 98),Z159⟩,⟨(R u86 Z1112 86),(R (R Z4975 u76 76) u90 90),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R Z2024 u104 104),Z6038,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2955 113),Z6745,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z401 u104 104),Z4186,Z7567,(R Z401 u104 104)⟩,⟨Z1304,Z5168,Z1304,Z1304⟩,⟨(R (R Z2263 u42 42) u60 60),Z6190,(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩,⟨Z3199,Z6878,Z3199,Z3199⟩⟩,⟨⟨Z690,Z4560,(R Z7688 u98 98),Z690⟩,⟨Z1513,(R Z5534 u90 90),Z1513,Z1513⟩,⟨(R u49 Z2514 49),Z6428,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3317,Z6990,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z793 79),Z4810,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u40 Z1824 40),Z5783,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u124 Z2678 124),Z6572,(R u124 Z2678 124),(R u124 Z2678 124)⟩,⟨Z3617,Z7126,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3726,Z7172,(R u65 Z24 65)⟩,⟨Z922,Z4858,Z922,Z922⟩,⟨(R (R Z1869 u104 104) u108 108),Z5890,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2750,Z6624,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z232 65),Z4030,Z7296,(R u65 Z232 65)⟩,⟨(R u88 Z1161 88),(R Z5018 u76 76),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u40 (R u38 Z2046 38) 40),(R Z6082 u108 108),(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z6774 u108 108),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R Z482 u42 42),Z4326,Z7604,(R Z482 u42 42)⟩,⟨Z1387,(R Z5237 u84 84),Z1387,Z1387⟩,⟨Z2347,Z6226,Z2347,Z2347⟩,⟨Z3223,(R Z6907 u98 98),Z3223,Z3223⟩⟩,⟨⟨Z716,Z4682,Z7727,Z716⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5613,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2539 113),Z6482,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3434,Z7026,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3769,Z7218,(R u1 Z42 1)⟩,⟨Z974,Z4900,Z974,Z974⟩,⟨(R u40 (R u38 Z1925 38) 40),Z5982,(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨(R u127 Z2841 127),(R Z6684 u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u86 Z285 86),(R Z4078 u76 76),(R Z7343 u98 98),(R u86 Z285 86)⟩,⟨Z1248,(R Z5069 u84 84),Z1248,Z1248⟩,⟨Z2121,Z6103,Z2121,Z2121⟩,⟨(R u124 (R Z3118 u108 108) 124),Z6820,(R u124 (R Z3118 u108 108) 124),(R u124 (R Z3118 u108 108) 124)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4420 u90 90),Z7637,(R Z562 u76 76)⟩,⟨(R u124 Z1427 124),(R Z5288 u84 84),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R u106 Z2381 106),Z6280,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3251 127),Z6930,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4737 u76 76) u90 90),(R Z7747 u98 98),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5706,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2572 113),Z6522,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3493,Z7050,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3849,(R Z7238 u98 98),(R u65 Z116 65)⟩,⟨(R u86 Z1053 86),(R (R Z4931 u76 76) u84 84),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u38 Z1941 38),Z6016,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u88 Z2903 88),Z6720,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4134 u90 90),Z7395,(R u79 Z344 79)⟩,⟨Z1292,Z5135,Z1292,Z1292⟩,⟨Z2229,Z6158,Z2229,Z2229⟩,⟨(R u127 Z3162 127),(R Z6845 u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4502,Z7658,(R u79 Z647 79)⟩,⟨Z1495,(R Z5509 u90 90),Z1495,Z1495⟩,⟨Z2454,Z6348,Z2454,Z2454⟩,⟨(R u63 Z3273 63),(R Z6977 u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4764,Z7806,(R u15 Z760 15)⟩,⟨Z1809,Z5762,Z1809,Z1809⟩,⟨(R u113 Z2633 113),(R Z6555 u98 98),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3566,Z7107,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z164,Z3927,Z7259,Z164⟩,⟨(R u88 (R u86 Z1116 86) 88),(R Z4981 u76 76),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2029,Z6050,Z2029,Z2029⟩,⟨Z2965,Z6749,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z424 1),(R Z4202 u84 84),Z7575,(R u1 Z424 1)⟩,⟨Z1308,Z5183,Z1308,Z1308⟩,⟨Z2300,(R Z6196 u98 98),Z2300,Z2300⟩,⟨Z3203,Z6883,Z3203,Z3203⟩⟩,⟨⟨Z694,Z4574,(R Z7693 u98 98),Z694⟩,⟨Z1529,(R Z5543 u90 90),Z1529,Z1529⟩,⟨(R u49 Z2518 49),Z6438,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3325,(R Z6995 u98 98),Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4816 u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1828,Z5825,Z1828,Z1828⟩,⟨(R u124 Z2687 124),Z6588,(R u124 Z2687 124),(R u124 Z2687 124)⟩,⟨Z3632,(R Z7131 u98 98),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3642,Z7137,(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4823 u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1833,Z5834,Z1833,Z1833⟩,⟨(R u49 Z2707 49),Z6598,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z190 u84 84),(R Z3982 u84 84),Z7270,(R Z190 u84 84)⟩,⟨(R u86 Z1121 86),(R Z5001 u76 76),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u40 Z2035 40),Z6060,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R Z2990 u42 42),Z6755,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4222 u84 84),Z7584,(R u65 Z441 65)⟩,⟨Z1343,(R Z5218 u84 84),Z1343,Z1343⟩,⟨Z2326,Z6203,Z2326,Z2326⟩,⟨Z3212,(R Z6891 u98 98),Z3212,Z3212⟩⟩,⟨⟨Z703,Z4580,(R Z7700 u108 108),Z703⟩,⟨(R u86 Z1541 86),(R Z5560 u90 90),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2528 113),Z6450,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3359,(R Z7000 u98 98),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3735,Z7180,(R u65 Z29 65)⟩,⟨Z940,Z4867,Z940,Z940⟩,⟨Z1886,Z5947,Z1886,Z1886⟩,⟨(R u86 Z2788 86),Z6663,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨Z244,Z4048,(R Z7322 u98 98),Z244⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z5042 u76 76),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u40 Z2055 40),Z6088,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R u127 Z3057 127),Z6781,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u106 Z503 106),Z4366,Z7622,(R u106 Z503 106)⟩,⟨Z1394,(R Z5258 u84 84),Z1394,Z1394⟩,⟨(R u38 Z2356 38),Z6236,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3228,Z6913,Z3228,Z3228⟩⟩,⟨⟨Z721,Z4696,(R Z7733 u98 98),Z721⟩,⟨(R Z1630 u24 24),Z5653,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2544 49),(R Z6495 u98 98),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3455,Z7032,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3799,Z7224,(R u65 Z63 65)⟩,⟨Z985,(R Z4909 u76 76),Z985,Z985⟩,⟨(R u38 Z1930 38),(R Z5991 u98 98),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u127 Z2852 127),Z6696,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4092 u76 76),Z7352,(R u15 Z314 15)⟩,⟨Z1273,(R Z5103 u90 90),Z1273,Z1273⟩,⟨(R u106 Z2181 106),Z6124,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u124 (R Z3123 u108 108) 124),(R Z6829 u98 98),(R u124 (R Z3123 u108 108) 124),(R u124 (R Z3123 u108 108) 124)⟩⟩,⟨⟨Z586,Z4452,Z7642,Z586⟩,⟨Z1465,(R Z5303 u84 84),Z1465,Z1465⟩,⟨(R u106 Z2393 106),Z6292,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3256 127),Z6959,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4745 u76 76),(R (R Z7761 u98 98) u108 108),(R u79 Z748 79)⟩,⟨Z1770,Z5716,Z1770,Z1770⟩,⟨(R u49 Z2597 49),(R Z6534 u98 98),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3517,Z7065,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3873,Z7246,(R u65 Z128 65)⟩,⟨(R u88 (R u86 Z1103 86) 88),(R Z4960 u76 76),(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨(R u40 Z1978 40),Z6028,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u49 Z2932 49),Z6728,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z374 u24 24),Z4158,Z7430,(R Z374 u24 24)⟩,⟨Z1297,Z5147,Z1297,Z1297⟩,⟨(R Z2238 u108 108),Z6172,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3175,Z6854,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z659 79),Z4524,(R Z7680 u108 108),(R u79 Z659 79)⟩,⟨Z1501,(R Z5521 u90 90),Z1501,Z1501⟩,⟨(R Z2503 u108 108),(R Z6410 u98 98),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3294 127),(R Z6982 u98 98),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4774 u84 84),(R Z7835 u108 108),(R u15 Z766 15)⟩,⟨Z1817,Z5774,Z1817,Z1817⟩,⟨Z2647,(R Z6562 u98 98),Z2647,Z2647⟩,⟨Z3591,Z7114,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3661,Z7150,(R u1 Z12 1)⟩,⟨Z878,Z4838,Z878,Z878⟩,⟨(R u40 Z1837 40),Z5856,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u113 Z2732 113),Z6615,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z194,Z4002,Z7287,Z194⟩,⟨Z1141,(R Z5008 u76 76),Z1141,Z1141⟩,⟨(R u40 Z2039 40),Z6066,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u106 Z2997 106),Z6762,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4238 u84 84),(R Z7588 u98 98),(R u65 Z450 65)⟩,⟨Z1366,(R (R Z5225 u84 84) u90 90),Z1366,Z1366⟩,⟨Z2330,Z6212,Z2330,Z2330⟩,⟨Z3216,Z6898,Z3216,Z3216⟩⟩,⟨⟨Z708,Z4628,Z7710,Z708⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5573 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2532 113),(R Z6456 u98 98),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3395,Z7010,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3758,Z7186,(R u65 Z34 65)⟩,⟨(R Z964 u84 84),Z4882,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1913,Z5962,Z1913,Z1913⟩,⟨(R Z2800 u102 102),(R Z6674 u108 108),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4062 u76 76),Z7330,(R u38 Z262 38)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z5053 u76 76),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R Z2107 u42 42),Z6094,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u124 Z3099 124),Z6807,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4384 u90 90),Z7628,(R u15 Z519 15)⟩,⟨Z1399,(R Z5267 u84 84),Z1399,Z1399⟩,⟨(R u38 Z2363 38),(R Z6254 u98 98),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3238 63),Z6917,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4710,(R Z7739 u98 98),(R u15 Z728 15)⟩,⟨(R u88 Z1649 88),Z5666,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2548 49),Z6503,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3462,Z7040,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3829,(R Z7228 u98 98),(R u65 Z69 65)⟩,⟨Z1037,(R Z4917 u76 76),Z1037,Z1037⟩,⟨(R u38 Z1934 38),Z5998,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u40 Z2871 40),Z6704,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4106 u76 76),(R Z7359 u98 98),(R u15 Z320 15)⟩,⟨(R Z1283 u90 90),(R Z5111 u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),(R Z6131 u98 98),(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨(R u63 Z3127 63),Z6836,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4470,(R (R Z7647 u98 98) u108 108),(R u15 Z619 15)⟩,⟨Z1479,(R Z5311 u84 84),Z1479,Z1479⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6312 u98 98),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3260 127),Z6969,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4750 u76 76),(R Z7767 u98 98),(R u79 Z752 79)⟩,⟨Z1788,Z5729,Z1788,Z1788⟩,⟨(R u49 Z2610 49),(R Z6540 u98 98),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3536,(R Z7097 u98 98),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z141,Z3879,(R Z7251 u98 98),Z141⟩,⟨(R u86 Z1107 86),(R (R Z4969 u76 76) u90 90),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z2016,Z6034,Z2016,Z2016⟩,⟨(R u113 Z2947 113),Z6732,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u88 Z391 88),Z4174,(R Z7451 u98 98),(R u88 Z391 88)⟩,⟨Z1301,Z5154,Z1301,Z1301⟩,⟨Z2249,Z6184,Z2249,Z2249⟩,⟨Z3194,Z6872,Z3194,Z3194⟩⟩,⟨⟨Z679,Z4542,Z7685,Z679⟩,⟨Z1507,(R Z5529 u90 90),Z1507,Z1507⟩,⟨(R u49 Z2510 49),Z6416,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3298 127),(R Z6987 u108 108),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z787 79),(R Z4781 u84 84),Z7849,(R u79 Z787 79)⟩,⟨Z1821,Z5779,Z1821,Z1821⟩,⟨(R Z2669 u60 60),(R Z6567 u98 98),(R Z2669 u60 60),(R Z2669 u60 60)⟩,⟨Z3614,(R Z7118 u98 98),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3703,Z7168,(R u65 Z21 65)⟩,⟨(R Z889 u22 22),Z4851,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),Z5865,(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨(R u113 Z2743 113),Z6620,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4018,Z7291,(R u65 Z221 65)⟩,⟨(R Z1154 u24 24),(R Z5015 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u40 (R u38 Z2043 38) 40),Z6078,(R u40 (R u38 Z2043 38) 40),(R u40 (R u38 Z2043 38) 40)⟩,⟨(R u106 Z3008 106),Z6767,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z471,(R Z4314 u90 90),Z7597,Z471⟩,⟨Z1375,(R (R Z5234 u84 84) u90 90),Z1375,Z1375⟩,⟨Z2343,Z6219,Z2343,Z2343⟩,⟨Z3220,Z6904,Z3220,Z3220⟩⟩,⟨⟨Z713,Z4676,(R Z7724 u108 108),Z713⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5583 u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2536 113),Z6472,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3417,Z7014,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3763,Z7215,(R u1 Z39 1)⟩,⟨Z969,Z4894,Z969,Z969⟩,⟨(R Z1920 u102 102),Z5970,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2834 127),(R Z6679 u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u86 Z276 86),(R Z4072 u76 76),Z7340,(R u86 Z276 86)⟩,⟨Z1235,(R Z5063 u84 84),Z1235,Z1235⟩,⟨(R u106 Z2113 106),Z6099,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u124 Z3110 124),Z6817,(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4408 u90 90),(R Z7633 u98 98),(R u79 Z555 79)⟩,⟨Z1406,(R Z5273 u84 84),Z1406,Z1406⟩,⟨Z2377,Z6264,Z2377,Z2377⟩,⟨(R u127 Z3248 127),(R Z6922 u98 98),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4726,(R Z7744 u98 98),(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5694,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2568 113),(R Z6514 u108 108),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3488,Z7044,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3843,Z7235,(R u1 Z92 1)⟩,⟨(R Z1048 u22 22),(R (R Z4925 u76 76) u84 84),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u40 (R u38 Z1938 38) 40),(R Z6011 u108 108),(R u40 (R u38 Z1938 38) 40),(R u40 (R u38 Z1938 38) 40)⟩,⟨(R u88 Z2892 88),Z6714,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4120 u76 76),(R Z7389 u108 108),(R u79 Z340 79)⟩,⟨Z1289,Z5127,Z1289,Z1289⟩,⟨Z2191,Z6148,Z2191,Z2191⟩,⟨(R u127 Z3152 127),(R Z6840 u98 98),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4492,(R Z7651 u98 98),(R u15 Z634 15)⟩,⟨Z1491,Z5470,Z1491,Z1491⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6342,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3267 63),Z6973,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4757,Z7786,(R u79 Z757 79)⟩,⟨Z1798,Z5747,Z1798,Z1798⟩,⟨(R u113 Z2623 113),(R Z6548 u98 98),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3553,Z7104,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z160,Z3884,(R Z7255 u98 98),Z160⟩,⟨(R u88 (R u86 Z1113 86) 88),(R (R Z4976 u76 76) u90 90),(R u88 (R u86 Z1113 86) 88),(R u88 (R u86 Z1113 86) 88)⟩,⟨(R Z2025 u104 104),Z6040,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2956 113),Z6746,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z406,Z4188,(R Z7568 u98 98),Z406⟩,⟨Z1305,Z5169,Z1305,Z1305⟩,⟨(R (R Z2266 u42 42) u60 60),Z6192,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨Z3200,Z6879,Z3200,Z3200⟩⟩,⟨⟨Z691,Z4566,(R Z7689 u98 98),Z691⟩,⟨Z1516,(R Z5538 u90 90),Z1516,Z1516⟩,⟨(R u49 Z2515 49),(R Z6430 u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3318,Z6991,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z794 79),(R Z4813 u90 90),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u40 Z1825 40),Z5785,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2679,Z6580,Z2679,Z2679⟩,⟨Z3618,Z7127,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3729,Z7175,(R u65 Z25 65)⟩,⟨Z923,Z4860,Z923,Z923⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),Z5902,(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨Z2753,Z6628,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z233 65),Z4034,(R Z7297 u98 98),(R u65 Z233 65)⟩,⟨(R u88 Z1162 88),(R Z5020 u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u40 Z2047 40),(R Z6083 u108 108),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u127 (R u124 Z3049 124) 127),Z6775,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R Z483 u42 42),Z4346,Z7610,(R Z483 u42 42)⟩,⟨Z1389,(R Z5243 u84 84),Z1389,Z1389⟩,⟨Z2348,Z6227,Z2348,Z2348⟩,⟨Z3224,Z6908,Z3224,Z3224⟩⟩,⟨⟨Z717,Z4684,Z7728,Z717⟩,⟨Z1606,Z5628,Z1606,Z1606⟩,⟨(R u113 Z2540 113),Z6486,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3437,(R Z7027 u108 108),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3773,Z7219,(R u1 Z43 1)⟩,⟨Z978,Z4902,Z978,Z978⟩,⟨(R u40 (R u38 Z1926 38) 40),Z5984,(R u40 (R u38 Z1926 38) 40),(R u40 (R u38 Z1926 38) 40)⟩,⟨(R u127 Z2846 127),(R Z6686 u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u86 Z287 86),(R Z4081 u76 76),Z7345,(R u86 Z287 86)⟩,⟨Z1256,(R Z5070 u84 84),Z1256,Z1256⟩,⟨Z2135,Z6104,Z2135,Z2135⟩,⟨(R u124 Z3119 124),(R Z6824 u108 108),(R u124 Z3119 124),(R u124 Z3119 124)⟩⟩,⟨⟨Z579,Z4422,(R Z7638 u108 108),Z579⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5289 u84 84),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2384,Z6284,Z2384,Z2384⟩,⟨(R u127 Z3252 127),Z6931,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4738 u76 76),(R Z7757 u98 98),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5711,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2574 113),Z6526,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3495,Z7051,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3854,Z7240,(R u65 Z117 65)⟩,⟨(R u86 Z1057 86),(R (R Z4932 u76 76) u84 84),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u38 Z1942 38),Z6018,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R Z2906 u104 104),(R Z6721 u98 98),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u79 Z346 79),Z4138,Z7396,(R u79 Z346 79)⟩,⟨Z1293,Z5137,Z1293,Z1293⟩,⟨Z2230,Z6163,Z2230,Z2230⟩,⟨(R u127 Z3163 127),(R Z6846 u98 98),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4510,Z7661,(R u79 Z648 79)⟩,⟨Z1496,(R Z5510 u90 90),Z1496,Z1496⟩,⟨(R u40 Z2465 40),Z6402,(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨(R u63 Z3274 63),Z6978,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4765,Z7807,(R u15 Z761 15)⟩,⟨Z1812,Z5763,Z1812,Z1812⟩,⟨(R u113 Z2634 113),(R Z6556 u98 98),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3572,(R Z7108 u98 98),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z165,Z3959,(R Z7260 u108 108),Z165⟩,⟨(R u88 (R u86 Z1117 86) 88),(R Z4985 u76 76),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R u40 (R u38 Z2031 38) 40),Z6052,(R u40 (R u38 Z2031 38) 40),(R u40 (R u38 Z2031 38) 40)⟩,⟨Z2983,Z6751,Z2983,Z2983⟩⟩,⟨⟨(R u1 Z426 1),(R Z4206 u84 84),Z7576,(R u1 Z426 1)⟩,⟨Z1309,Z5186,Z1309,Z1309⟩,⟨Z2317,Z6198,Z2317,Z2317⟩,⟨Z3208,Z6885,Z3208,Z3208⟩⟩,⟨⟨Z695,Z4576,(R Z7694 u98 98),Z695⟩,⟨(R u86 Z1534 86),(R Z5545 u90 90),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2524 49),Z6442,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3351,(R (R Z6996 u98 98) u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4818 u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u40 Z1829 40),Z5828,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u124 Z2690 124),Z6590,(R u124 Z2690 124),(R u124 Z2690 124)⟩,⟨Z3633,(R Z7133 u98 98),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3644,Z7146,(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4825 u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1834,Z5836,Z1834,Z1834⟩,⟨(R u49 Z2719 49),Z6600,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3990,(R Z7284 u108 108),(R (R Z191 u76 76) u84 84)⟩,⟨(R u86 Z1122 86),(R Z5002 u76 76),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u40 Z2036 40),(R Z6062 u98 98),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R (R Z2991 u42 42) u60 60),(R Z6759 u108 108),(R (R Z2991 u42 42) u60 60),(R (R Z2991 u42 42) u60 60)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4230 u84 84),Z7585,(R u65 Z446 65)⟩,⟨Z1356,(R (R Z5222 u84 84) u90 90),Z1356,Z1356⟩,⟨Z2327,Z6204,Z2327,Z2327⟩,⟨Z3213,Z6892,Z3213,Z3213⟩⟩,⟨⟨Z704,Z4586,Z7706,Z704⟩,⟨Z1542,(R Z5562 u90 90),Z1542,Z1542⟩,⟨(R u113 Z2529 113),Z6452,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3372,Z7001,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3739,(R Z7183 u108 108),(R u65 Z30 65)⟩,⟨Z941,Z4878,Z941,Z941⟩,⟨Z1897,Z5954,Z1897,Z1897⟩,⟨(R u86 Z2792 86),Z6667,(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨Z247,(R Z4052 u76 76),Z7324,Z247⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z5043 u76 76),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2083,Z6090,Z2083,Z2083⟩,⟨(R u127 Z3061 127),Z6782,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4370 u90 90),(R Z7624 u108 108),(R (R Z506 u76 76) u90 90)⟩,⟨Z1395,(R Z5262 u84 84),Z1395,Z1395⟩,⟨(R u38 Z2357 38),Z6244,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3229,Z6914,Z3229,Z3229⟩⟩,⟨⟨Z722,Z4698,(R Z7735 u98 98),Z722⟩,⟨(R Z1631 u24 24),Z5659,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2545 49),(R Z6496 u98 98),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3456,Z7034,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3800,Z7225,(R u65 Z64 65)⟩,⟨Z986,(R Z4910 u76 76),Z986,Z986⟩,⟨(R u38 Z1931 38),(R Z5992 u98 98),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2855,Z6698,Z2855,Z2855⟩⟩,⟨⟨(R u15 Z315 15),(R Z4098 u76 76),(R Z7354 u98 98),(R u15 Z315 15)⟩,⟨Z1274,(R Z5104 u90 90),Z1274,Z1274⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),Z6126,(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,⟨Z3124,Z6831,Z3124,Z3124⟩⟩,⟨⟨Z588,Z4454,(R Z7643 u98 98),Z588⟩,⟨Z1470,(R Z5306 u84 84),Z1470,Z1470⟩,⟨(R Z2398 u102 102),Z6307,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3257 127),Z6960,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4746 u76 76),(R Z7763 u98 98),(R u79 Z749 79)⟩,⟨Z1783,Z5726,Z1783,Z1783⟩,⟨(R u49 Z2598 49),(R Z6535 u98 98),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3521,Z7066,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3874,Z7247,(R u65 Z129 65)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R (R Z4966 u76 76) u90 90),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨Z1989,Z6030,Z1989,Z1989⟩,⟨(R u113 Z2940 113),Z6729,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u88 Z382 88),Z4168,Z7441,(R u88 Z382 88)⟩,⟨Z1298,Z5151,Z1298,Z1298⟩,⟨(R Z2240 u108 108),Z6174,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3177,(R Z6858 u108 108),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z660 79),Z4534,(R Z7681 u108 108),(R u79 Z660 79)⟩,⟨Z1503,(R Z5522 u90 90),Z1503,Z1503⟩,⟨(R Z2504 u104 104),(R Z6411 u98 98),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 (R u124 Z3295 124) 127),Z6983,(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4776 u84 84),(R Z7844 u108 108),(R u15 Z767 15)⟩,⟨Z1818,Z5775,Z1818,Z1818⟩,⟨Z2654,(R Z6563 u98 98),Z2654,Z2654⟩,⟨Z3593,Z7115,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3690,(R Z7158 u108 108),(R u1 Z18 1)⟩,⟨(R Z886 u22 22),Z4839,(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z1838,Z5857,Z1838,Z1838⟩,⟨(R u113 Z2733 113),Z6616,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4006,Z7288,(R u1 Z200 1)⟩,⟨Z1145,(R Z5009 u76 76),Z1145,Z1145⟩,⟨(R u40 Z2040 40),Z6068,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u124 Z3002 124),Z6763,(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4242 u84 84),(R Z7591 u98 98),(R u65 Z452 65)⟩,⟨Z1369,(R (R Z5227 u84 84) u90 90),Z1369,Z1369⟩,⟨Z2338,(R Z6214 u108 108),Z2338,Z2338⟩,⟨Z3217,Z6899,Z3217,Z3217⟩⟩,⟨⟨Z709,Z4634,Z7711,Z709⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5574 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2533 113),Z6460,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3397,(R Z7011 u108 108),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z35,Z3759,Z7187,Z35⟩,⟨(R Z965 u84 84),Z4889,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1917,Z5963,Z1917,Z1917⟩,⟨(R u63 Z2815 63),(R Z6675 u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u38 Z265 38),(R (R Z4066 u76 76) u90 90),Z7331,(R u38 Z265 38)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R Z5059 u84 84) u90 90),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R Z2108 u42 42),Z6095,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u124 Z3101 124),Z6809,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4400 u90 90),Z7629,(R u15 Z531 15)⟩,⟨Z1400,(R Z5269 u84 84),Z1400,Z1400⟩,⟨Z2364,(R Z6255 u98 98),Z2364,Z2364⟩,⟨(R u63 Z3239 63),Z6919,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4712,(R Z7740 u98 98),(R u15 Z730 15)⟩,⟨(R u88 Z1650 88),Z5668,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2549 49),Z6504,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3463,Z7041,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3830,Z7229,(R Z87 u98 98)⟩,⟨Z1038,(R Z4920 u76 76),Z1038,Z1038⟩,⟨(R u40 (R u38 Z1935 38) 40),Z5999,(R u40 (R u38 Z1935 38) 40),(R u40 (R u38 Z1935 38) 40)⟩,⟨(R Z2881 u24 24),Z6711,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4108 u76 76),(R Z7360 u98 98),(R u79 Z328 79)⟩,⟨(R Z1285 u90 90),(R Z5112 u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u106 (R Z2187 u98 98) 106),(R Z6132 u98 98),(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨(R u63 Z3128 63),Z6837,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z620 15),Z4474,(R Z7648 u98 98),(R u15 Z620 15)⟩,⟨Z1480,(R Z5419 u90 90),Z1480,Z1480⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6314,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3261 127),Z6970,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4751 u84 84),(R Z7768 u98 98),(R u79 Z753 79)⟩,⟨Z1789,Z5738,Z1789,Z1789⟩,⟨Z2619,(R Z6545 u98 98),Z2619,Z2619⟩,⟨Z3540,Z7098,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z149,Z3880,(R (R Z7252 u98 98) u108 108),Z149⟩,⟨(R u86 Z1108 86),(R (R Z4971 u76 76) u90 90),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2019,Z6035,Z2019,Z2019⟩,⟨(R u113 Z2952 113),Z6735,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u88 Z393 88),Z4176,(R Z7481 u108 108),(R u88 Z393 88)⟩,⟨Z1302,Z5156,Z1302,Z1302⟩,⟨Z2251,Z6186,Z2251,Z2251⟩,⟨Z3195,(R Z6875 u108 108),Z3195,Z3195⟩⟩,⟨⟨Z688,Z4544,Z7686,Z688⟩,⟨Z1510,(R Z5531 u90 90),Z1510,Z1510⟩,⟨(R u49 Z2511 49),Z6420,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3299 127),Z6988,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z788 79),(R Z4783 u84 84),Z7851,(R u79 Z788 79)⟩,⟨Z1822,Z5780,Z1822,Z1822⟩,⟨Z2670,(R Z6568 u98 98),Z2670,Z2670⟩,⟨Z3615,(R Z7123 u108 108),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3706,Z7170,(R u65 Z22 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z4855,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1867 u98 98) u104 104),Z5870,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R u113 Z2744 113),Z6622,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4026,Z7292,(R u65 Z226 65)⟩,⟨(R u88 Z1156 88),(R Z5016 u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u40 (R u38 Z2044 38) 40),Z6079,(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,⟨(R u63 Z3036 63),Z6768,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z476,Z4318,Z7599,Z476⟩,⟨Z1376,(R Z5235 u84 84),Z1376,Z1376⟩,⟨Z2344,Z6222,Z2344,Z2344⟩,⟨Z3221,Z6905,Z3221,Z3221⟩⟩,⟨⟨Z714,Z4678,(R Z7725 u108 108),Z714⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5585 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2537 113),(R Z6474 u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3418,Z7015,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3765,Z7216,(R u1 Z40 1)⟩,⟨Z972,Z4895,Z972,Z972⟩,⟨(R Z1922 u102 102),Z5978,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2837 127),(R Z6682 u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4074 u76 76),Z7341,(R u86 Z281 86)⟩,⟨Z1236,(R Z5067 u84 84),Z1236,Z1236⟩,⟨(R u106 Z2115 106),Z6100,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u124 Z3112 124),Z6818,(R u124 Z3112 124),(R u124 Z3112 124)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4410 u90 90),Z7634,(R u79 Z556 79)⟩,⟨Z1408,(R Z5274 u84 84),Z1408,Z1408⟩,⟨Z2378,Z6272,Z2378,Z2378⟩,⟨(R u127 Z3249 127),Z6924,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4733 u76 76),(R Z7745 u98 98),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5697,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2569 113),(R Z6516 u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3489,Z7047,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3847,Z7236,(R u1 Z104 1)⟩,⟨(R u86 Z1051 86),(R (R Z4926 u76 76) u84 84),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u40 (R u38 Z1939 38) 40),(R Z6012 u108 108),(R u40 (R u38 Z1939 38) 40),(R u40 (R u38 Z1939 38) 40)⟩,⟨(R u88 Z2898 88),Z6715,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4122 u84 84),(R Z7390 u108 108),(R u79 Z341 79)⟩,⟨Z1290,Z5128,Z1290,Z1290⟩,⟨Z2197,(R Z6151 u108 108),Z2197,Z2197⟩,⟨(R u127 Z3153 127),(R (R Z6843 u98 98) u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4498,Z7652,(R u79 Z645 79)⟩,⟨Z1492,Z5499,Z1492,Z1492⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6344,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3268 63),Z6974,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z758,Z4758,(R Z7788 u108 108),Z758⟩,⟨Z1799,Z5749,Z1799,Z1799⟩,⟨(R u113 Z2624 113),(R (R Z6551 u98 98) u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3557,Z7105,Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z161,Z3885,(R Z7256 u98 98),Z161⟩,⟨(R u88 (R u86 Z1114 86) 88),(R (R Z4978 u76 76) u90 90),(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨(R Z2027 u104 104),Z6042,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2958 113),Z6747,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4194 u84 84),Z7570,(R u1 Z414 1)⟩,⟨Z1306,Z5178,Z1306,Z1306⟩,⟨(R (R Z2268 u42 42) u60 60),(R Z6194 u98 98),(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,⟨Z3201,Z6881,Z3201,Z3201⟩⟩,⟨⟨Z692,Z4568,(R Z7691 u98 98),Z692⟩,⟨Z1519,(R Z5539 u90 90),Z1519,Z1519⟩,⟨(R u49 Z2516 49),(R Z6432 u108 108),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3320,(R Z6992 u98 98),Z3320,Z3320⟩⟩,⟨⟨(R Z810 u76 76),(R Z4814 u90 90),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1826,Z5787,Z1826,Z1826⟩,⟨(R u124 Z2681 124),(R Z6583 u108 108),(R u124 Z2681 124),(R u124 Z2681 124)⟩,⟨Z3619,(R Z7128 u98 98),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3730,Z7176,(R u65 Z26 65)⟩,⟨Z924,Z4863,Z924,Z924⟩,⟨Z1871,(R Z5915 u98 98),Z1871,Z1871⟩,⟨(R u38 Z2767 38),(R Z6654 u108 108),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u65 Z237 65),Z4036,Z7299,(R u65 Z237 65)⟩,⟨(R u88 Z1165 88),(R Z5030 u76 76),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u40 Z2048 40),(R Z6084 u108 108),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u127 (R u124 Z3050 124) 127),Z6776,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R Z484 u42 42),Z4350,Z7611,(R Z484 u42 42)⟩,⟨Z1390,(R Z5247 u84 84),Z1390,Z1390⟩,⟨(R u38 Z2350 38),Z6228,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3225,Z6909,Z3225,Z3225⟩⟩,⟨⟨Z718,Z4690,Z7729,Z718⟩,⟨(R Z1627 u24 24),Z5639,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2541,Z6488,Z2541,Z2541⟩,⟨Z3451,(R Z7028 u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3774,Z7221,(R u1 Z44 1)⟩,⟨Z979,(R (R Z4904 u76 76) u84 84),Z979,Z979⟩,⟨(R u40 (R u38 Z1927 38) 40),Z5986,(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,⟨(R u127 Z2847 127),(R Z6688 u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4082 u76 76),Z7349,(R u86 Z290 86)⟩,⟨Z1257,(R Z5072 u84 84),Z1257,Z1257⟩,⟨(R u106 Z2168 106),Z6108,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u124 (R Z3120 u108 108) 124),Z6826,(R u124 (R Z3120 u108 108) 124),(R u124 (R Z3120 u108 108) 124)⟩⟩,⟨⟨Z580,Z4426,Z7639,Z580⟩,⟨Z1447,(R Z5299 u84 84),Z1447,Z1447⟩,⟨(R u106 Z2386 106),Z6286,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3253 127),Z6935,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4740 u76 76),(R Z7758 u98 98),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5712,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2576 113),Z6528,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3496,Z7052,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3861,(R Z7243 u108 108),(R u65 Z118 65)⟩,⟨(R u86 Z1058 86),(R (R Z4933 u76 76) u84 84),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u38 Z1943 38),Z6022,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2912,Z6723,Z2912,Z2912⟩⟩,⟨⟨Z349,Z4142,Z7412,Z349⟩,⟨Z1294,Z5138,Z1294,Z1294⟩,⟨Z2235,Z6164,Z2235,Z2235⟩,⟨(R u127 Z3164 127),(R Z6847 u98 98),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4514,Z7665,(R u79 Z656 79)⟩,⟨Z1497,(R Z5517 u90 90),Z1497,Z1497⟩,⟨Z2477,Z6404,Z2477,Z2477⟩,⟨(R u127 (R u124 Z3291 124) 127),Z6979,(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4767,(R Z7810 u108 108),(R u15 Z762 15)⟩,⟨Z1813,Z5764,Z1813,Z1813⟩,⟨(R u113 Z2635 113),(R Z6558 u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3575,Z7109,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z174,(R Z3974 u76 76),Z7266,Z174⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z4988 u76 76),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u40 (R u38 Z2032 38) 40),Z6054,(R u40 (R u38 Z2032 38) 40),(R u40 (R u38 Z2032 38) 40)⟩,⟨(R (R Z2986 u42 42) u60 60),Z6752,(R (R Z2986 u42 42) u60 60),(R (R Z2986 u42 42) u60 60)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4210 u84 84),Z7577,(R u65 Z434 65)⟩,⟨Z1311,Z5187,Z1311,Z1311⟩,⟨Z2318,Z6199,Z2318,Z2318⟩,⟨Z3209,Z6888,Z3209,Z3209⟩⟩,⟨⟨Z696,Z4577,(R Z7695 u98 98),Z696⟩,⟨(R u86 Z1535 86),(R Z5547 u90 90),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2525 113),Z6444,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3352,(R Z6997 u98 98),Z3352,Z3352⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4820 u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u40 Z1830 40),Z5829,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R Z2696 u84 84),Z6591,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3637,(R Z7134 u98 98),Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3647,(R Z7147 u108 108),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4834,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u40 Z1835 40),Z5853,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u113 Z2727 113),(R Z6610 u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z3994 u90 90),(R Z7285 u108 108),(R (R Z192 u76 76) u84 84)⟩,⟨(R u86 Z1127 86),(R Z5004 u76 76),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u40 Z2037 40),(R Z6063 u98 98),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u124 Z2992 124),Z6760,(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4232 u84 84),Z7586,(R u65 Z447 65)⟩,⟨Z1357,(R (R Z5223 u84 84) u90 90),Z1357,Z1357⟩,⟨Z2328,Z6210,Z2328,Z2328⟩,⟨Z3214,Z6893,Z3214,Z3214⟩⟩,⟨⟨Z706,Z4588,(R Z7707 u108 108),Z706⟩,⟨(R u86 Z1546 86),(R Z5563 u90 90),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2530 113),(R Z6454 u98 98),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3375,Z7007,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3741,Z7184,(R u65 Z31 65)⟩,⟨Z960,Z4879,Z960,Z960⟩,⟨Z1911,Z5956,Z1911,Z1911⟩,⟨(R u86 Z2794 86),Z6668,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u38 Z251 38),(R (R Z4054 u76 76) u84 84),(R Z7327 u108 108),(R u38 Z251 38)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z5046 u76 76),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2096,Z6091,Z2096,Z2096⟩,⟨(R u127 Z3062 127),Z6791,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z512,(R Z4374 u90 90),(R Z7625 u108 108),Z512⟩,⟨Z1396,(R Z5264 u84 84),Z1396,Z1396⟩,⟨Z2358,Z6248,Z2358,Z2358⟩,⟨(R u63 Z3232 63),Z6915,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z723,Z4706,(R (R Z7736 u98 98) u108 108),Z723⟩,⟨(R u88 Z1643 88),Z5660,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2546 49),Z6498,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3458,Z7036,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3813,Z7226,(R u65 Z66 65)⟩,⟨Z990,(R Z4911 u76 76),Z990,Z990⟩,⟨(R u38 Z1932 38),Z5994,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2859,Z6702,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z317 15),(R Z4100 u76 76),(R (R Z7357 u98 98) u108 108),(R u15 Z317 15)⟩,⟨Z1280,(R Z5105 u90 90),Z1280,Z1280⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),Z6128,(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,⟨(R u63 Z3125 63),(R Z6834 u108 108),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z590,Z4458,(R Z7644 u98 98),Z590⟩,⟨Z1471,(R Z5307 u84 84),Z1471,Z1471⟩,⟨Z2401,Z6308,Z2401,Z2401⟩,⟨(R u127 Z3258 127),(R Z6961 u98 98),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4747 u76 76),(R Z7764 u98 98),(R u79 Z750 79)⟩,⟨Z1786,Z5727,Z1786,Z1786⟩,⟨(R u49 Z2606 49),(R Z6536 u98 98),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3522,Z7095,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3875,(R Z7248 u98 98),(R u65 Z130 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z4967 u76 76) u90 90),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z1990,Z6031,Z1990,Z1990⟩,⟨(R u113 Z2943 113),Z6730,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u88 Z385 88),Z4170,Z7443,(R u88 Z385 88)⟩,⟨Z1299,Z5152,Z1299,Z1299⟩,⟨Z2241,Z6176,Z2241,Z2241⟩,⟨Z3182,Z6861,Z3182,Z3182⟩⟩,⟨⟨Z669,Z4538,Z7683,Z669⟩,⟨Z1504,(R Z5526 u90 90),Z1504,Z1504⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z6412 u98 98),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u127 (R u124 Z3296 124) 127),Z6984,(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4779 u84 84),(R Z7846 u108 108),(R u15 Z768 15)⟩,⟨(R u40 Z1819 40),Z5776,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2666,(R Z6564 u98 98),Z2666,Z2666⟩,⟨Z3595,Z7116,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3697,(R Z7163 u108 108),(R u65 Z19 65)⟩,⟨(R Z887 u22 22),Z4848,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1854,Z5859,Z1854,Z1854⟩,⟨(R u113 Z2738 113),Z6618,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z201 1),Z4008,Z7289,(R u1 Z201 1)⟩,⟨(R Z1150 u24 24),(R Z5011 u76 76),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u40 (R u38 Z2041 38) 40),Z6070,(R u40 (R u38 Z2041 38) 40),(R u40 (R u38 Z2041 38) 40)⟩,⟨(R u124 (R u106 Z3003 106) 124),Z6764,(R u124 (R u106 Z3003 106) 124),(R u124 (R u106 Z3003 106) 124)⟩⟩,⟨⟨Z459,(R Z4250 u84 84),(R Z7595 u98 98),Z459⟩,⟨Z1370,(R (R Z5231 u84 84) u90 90),Z1370,Z1370⟩,⟨Z2339,(R Z6216 u108 108),Z2339,Z2339⟩,⟨Z3218,Z6900,Z3218,Z3218⟩⟩,⟨⟨Z710,Z4636,Z7721,Z710⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5578 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2534 113),Z6462,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3412,Z7012,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3760,Z7191,(R u1 Z37 1)⟩,⟨(R Z966 u84 84),Z4890,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1918 u102 102),Z5964,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z2824 63),(R Z6676 u108 108),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4068 u76 76) u90 90),Z7332,(R Z268 u22 22)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z5061 u84 84),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u106 Z2110 106),Z6096,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u124 Z3106 124),Z6812,(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4404 u90 90),Z7631,(R u79 Z550 79)⟩,⟨Z1402,(R Z5271 u84 84),Z1402,Z1402⟩,⟨(R u38 Z2368 38),(R Z6256 u98 98),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3244 63),Z6920,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4718,(R Z7742 u98 98),(R u15 Z731 15)⟩,⟨Z1655,Z5671,Z1655,Z1655⟩,⟨(R u49 Z2550 49),Z6511,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3465,Z7042,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z88,Z3832,(R Z7233 u108 108),Z88⟩,⟨(R Z1045 u22 22),(R (R (R Z4923 u76 76) u84 84) u90 90),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u40 (R u38 Z1936 38) 40),Z6006,(R u40 (R u38 Z1936 38) 40),(R u40 (R u38 Z1936 38) 40)⟩,⟨Z2886,Z6712,Z2886,Z2886⟩⟩,⟨⟨(R u79 Z331 79),(R Z4110 u76 76),(R Z7361 u98 98),(R u79 Z331 79)⟩,⟨(R Z1286 u90 90),(R Z5114 u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),Z6136,(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,⟨(R u63 Z3140 63),Z6838,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4476,(R Z7649 u98 98),(R u15 Z621 15)⟩,⟨Z1483,(R Z5420 u90 90),Z1483,Z1483⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6316,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3263 127),Z6971,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4754 u90 90),Z7774,(R u79 Z754 79)⟩,⟨Z1796,Z5739,Z1796,Z1796⟩,⟨(R u113 Z2621 113),(R Z6546 u98 98),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3542,Z7101,Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z158,Z3881,(R Z7253 u98 98),Z158⟩,⟨(R u86 Z1111 86),(R (R Z4973 u76 76) u90 90),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2022,Z6036,Z2022,Z2022⟩,⟨(R u113 Z2953 113),(R Z6738 u98 98),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u88 Z396 88),Z4178,Z7488,(R u88 Z396 88)⟩,⟨Z1303,Z5167,Z1303,Z1303⟩,⟨Z2260,Z6188,Z2260,Z2260⟩,⟨Z3196,(R Z6876 u108 108),Z3196,Z3196⟩⟩,⟨⟨Z689,Z4550,Z7687,Z689⟩,⟨Z1512,(R Z5532 u90 90),Z1512,Z1512⟩,⟨(R u49 Z2513 49),Z6426,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨(R u127 Z3300 127),Z6989,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z792 79),Z4809,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u40 Z1823 40),Z5782,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R Z2671 u60 60),Z6570,(R Z2671 u60 60),(R Z2671 u60 60)⟩,⟨Z3616,Z7125,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3725,Z7171,(R u65 Z23 65)⟩,⟨Z917,Z4856,Z917,Z917⟩,⟨(R (R Z1868 u98 98) u108 108),Z5887,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u113 Z2745 113),Z6623,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4028,Z7294,(R u65 Z227 65)⟩,⟨(R u88 Z1159 88),(R Z5017 u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u40 (R u38 Z2045 38) 40),Z6080,(R u40 (R u38 Z2045 38) 40),(R u40 (R u38 Z2045 38) 40)⟩,⟨(R u63 Z3037 63),(R Z6769 u98 98),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z481 u42 42),Z4322,Z7602,(R Z481 u42 42)⟩,⟨Z1381,(R Z5236 u84 84),Z1381,Z1381⟩,⟨Z2345,Z6223,Z2345,Z2345⟩,⟨Z3222,Z6906,Z3222,Z3222⟩⟩,⟨⟨Z715,Z4680,(R Z7726 u108 108),Z715⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5598,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2538 113),(R Z6476 u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3420,Z7025,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3767,(R Z7217 u98 98),(R u1 Z41 1)⟩,⟨Z973,Z4898,Z973,Z973⟩,⟨Z1923,Z5980,Z1923,Z1923⟩,⟨(R u127 Z2840 127),(R Z6683 u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z284,(R Z4076 u76 76),Z7342,Z284⟩,⟨Z1247,(R Z5068 u84 84),Z1247,Z1247⟩,⟨(R u106 Z2116 106),Z6102,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u124 Z3115 124),(R Z6819 u98 98),(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4418 u90 90),Z7635,(R u79 Z557 79)⟩,⟨Z1411,(R Z5276 u84 84),Z1411,Z1411⟩,⟨(R u106 Z2380 106),(R Z6276 u108 108),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3250 127),Z6929,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4734 u76 76) u84 84),(R Z7746 u98 98),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5704,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2571 113),Z6519,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3491,(R Z7048 u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3848,Z7237,(R u65 Z115 65)⟩,⟨(R u86 Z1052 86),(R (R Z4927 u76 76) u84 84),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u40 (R u38 Z1940 38) 40),Z6014,(R u40 (R u38 Z1940 38) 40),(R u40 (R u38 Z1940 38) 40)⟩,⟨(R u88 Z2900 88),Z6719,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u79 Z343 79),Z4130,Z7392,(R u79 Z343 79)⟩,⟨Z1291,Z5134,Z1291,Z1291⟩,⟨Z2198,(R Z6152 u108 108),Z2198,Z2198⟩,⟨(R u127 Z3154 127),(R Z6844 u98 98),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4500,(R Z7655 u108 108),(R u79 Z646 79)⟩,⟨Z1494,Z5503,Z1494,Z1494⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6346,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3272 63),Z6976,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z759 15),Z4760,(R Z7789 u108 108),(R u15 Z759 15)⟩,⟨Z1808,Z5751,Z1808,Z1808⟩,⟨(R u113 Z2632 113),(R (R Z6552 u98 98) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3559,Z7106,Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z163,Z3886,Z7257,Z163⟩,⟨(R u88 (R u86 Z1115 86) 88),(R Z4980 u76 76),(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨(R Z2028 u104 104),Z6044,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2961,Z6748,Z2961,Z2961⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4198 u84 84) u90 90),Z7574,(R u1 Z415 1)⟩,⟨Z1307,Z5179,Z1307,Z1307⟩,⟨Z2295,(R Z6195 u98 98),Z2295,Z2295⟩,⟨Z3202,Z6882,Z3202,Z3202⟩⟩,⟨⟨Z693,Z4572,(R (R Z7692 u98 98) u108 108),Z693⟩,⟨(R u86 Z1528 86),(R Z5541 u90 90),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u49 Z2517 49),Z6434,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3324,(R Z6993 u98 98),Z3324,Z3324⟩⟩,⟨⟨Z811,(R Z4815 u90 90),Z811,Z811⟩,⟨Z1827,Z5824,Z1827,Z1827⟩,⟨(R u124 Z2684 124),(R Z6584 u108 108),(R u124 Z2684 124),(R u124 Z2684 124)⟩,⟨Z3620,(R Z7129 u98 98),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3732,Z7177,(R u65 Z27 65)⟩,⟨Z934,Z4864,Z934,Z934⟩,⟨(R u38 Z1873 38),Z5930,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R Z2775 u22 22),(R Z6656 u108 108),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u65 Z238 65),Z4038,Z7305,(R u65 Z238 65)⟩,⟨Z1167,(R Z5032 u76 76),Z1167,Z1167⟩,⟨(R u40 Z2049 40),Z6086,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u127 (R u124 Z3051 124) 127),Z6777,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R Z485 u42 42),Z4354,Z7620,(R Z485 u42 42)⟩,⟨Z1392,(R Z5248 u84 84),Z1392,Z1392⟩,⟨Z2351,Z6230,Z2351,Z2351⟩,⟨Z3226,Z6911,Z3226,Z3226⟩⟩,⟨⟨Z719,Z4692,Z7730,Z719⟩,⟨(R Z1628 u24 24),Z5643,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2542 49),Z6492,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3452,(R Z7029 u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3792,(R Z7222 u108 108),(R u1 Z45 1)⟩,⟨Z980,(R (R Z4907 u76 76) u90 90),Z980,Z980⟩,⟨(R u40 (R u38 Z1928 38) 40),Z5988,(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,⟨(R u127 Z2849 127),Z6691,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4084 u76 76),Z7350,(R Z295 u102 102)⟩,⟨Z1259,Z5092,Z1259,Z1259⟩,⟨(R u106 Z2169 106),Z6118,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u124 (R Z3121 u108 108) 124),Z6827,(R u124 (R Z3121 u108 108) 124),(R u124 (R Z3121 u108 108) 124)⟩⟩,⟨⟨Z581,Z4432,Z7640,Z581⟩,⟨Z1452,(R Z5300 u84 84),Z1452,Z1452⟩,⟨(R u106 Z2387 106),Z6287,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3254 127),(R Z6936 u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4741 u76 76),(R (R Z7759 u98 98) u108 108),(R u79 Z746 79)⟩,⟨(R Z1736 u42 42),Z5713,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2593 u98 98),Z6530,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3498,Z7055,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3866,Z7244,(R u65 Z126 65)⟩,⟨Z1064,(R (R Z4934 u76 76) u84 84),Z1064,Z1064⟩,⟨(R u38 Z1944 38),Z6023,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u49 Z2920 49),(R Z6726 u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z353,Z4146,Z7422,Z353⟩,⟨Z1295,Z5144,Z1295,Z1295⟩,⟨(R Z2236 u108 108),Z6166,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3165 127),(R Z6851 u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4516,Z7676,(R u79 Z657 79)⟩,⟨Z1499,(R Z5518 u90 90),Z1499,Z1499⟩,⟨(R (R Z2501 u104 104) u108 108),Z6406,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u127 Z3292 127),Z6980,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4770 u84 84) u90 90),Z7815,(R u15 Z764 15)⟩,⟨Z1814,Z5765,Z1814,Z1814⟩,⟨(R u113 Z2636 113),(R Z6559 u98 98),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3578,Z7112,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z180,(R Z3976 u76 76),(R Z7267 u108 108),Z180⟩,⟨(R u86 Z1119 86),(R Z4991 u76 76),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u40 (R u38 Z2033 38) 40),Z6056,(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,⟨(R (R Z2988 u42 42) u60 60),Z6753,(R (R Z2988 u42 42) u60 60),(R (R Z2988 u42 42) u60 60)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4214 u84 84),(R Z7578 u98 98),(R u65 Z437 65)⟩,⟨Z1314,Z5189,Z1314,Z1314⟩,⟨Z2319,Z6200,Z2319,Z2319⟩,⟨Z3210,Z6889,Z3210,Z3210⟩⟩,⟨⟨Z697,Z4578,(R Z7696 u98 98),Z697⟩,⟨Z1536,(R Z5548 u90 90),Z1536,Z1536⟩,⟨(R u113 Z2526 113),Z6446,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3353,(R Z6998 u98 98),Z3353,Z3353⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4821 u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u40 Z1831 40),Z5831,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2700,Z6595,Z2700,Z2700⟩,⟨Z3639,(R Z7135 u98 98),Z3639,Z3639⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32030 ok32030)
