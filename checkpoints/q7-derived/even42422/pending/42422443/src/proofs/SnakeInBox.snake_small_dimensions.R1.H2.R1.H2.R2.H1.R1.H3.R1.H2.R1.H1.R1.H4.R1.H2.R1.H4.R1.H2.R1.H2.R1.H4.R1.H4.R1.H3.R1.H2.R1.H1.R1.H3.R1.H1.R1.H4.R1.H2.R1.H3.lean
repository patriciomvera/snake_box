import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s30233 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211591) (lf 828739301008506892) (lf 57349)) (node (lf 1564823) (lf 85767007764508) (lf 7674755365147364638780) (lf 1564823)) (node (lf 138551150198940) (lf 1135023662652096564) (lf 138551150198940) (lf 138551150198940)) (node (lf 1135030266232520860) (lf 105015977410596) (lf 1135030266232520860) (lf 1135030266232520860))) (node (node (lf 1138699) (lf 3277173) (lf 936830091722522644) (lf 1138699)) (node (lf 11342758024) (lf 1080956277062271016) (lf 11342758024) (lf 11342758024)) (node (lf 99740291179273090748661770) (lf 1080987063388209216) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194319) (lf 945860937054306354) (lf 16175194319) (lf 16175194319))) (node (node (lf 5570453523) (lf 837764092583575568) (lf 93466273333284) (lf 5570453523)) (node (lf 4362412049) (lf 1008900880973856812) (lf 4362412049) (lf 4362412049)) (node (lf 62128917192721) (lf 9298140914424935563348) (lf 62128917192721) (lf 62128917192721)) (node (lf 68727329235005) (lf 1004417079401119814) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 6107127819) (lf 113254932774928) (lf 891806189405896746) (lf 6107127819)) (node (lf 35737953558569) (lf 95661807009838) (lf 35737953558569) (lf 35737953558569)) (node (lf 15101255893) (lf 860290892316508172) (lf 15101255893) (lf 15101255893)) (node (lf 3244301) (lf 666607519426314248) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1089541) (lf 3359055) (lf 765688907030675468) (lf 1089541)) (node (lf 352291) (lf 1134992876326453276) (lf 108859436351556) (lf 352291)) (node (lf 680003) (lf 1080963973643862070) (lf 680003) (lf 680003)) (node (lf 12986944728738600452128) (lf 122609640030244) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 24740152582155) (lf 3506557) (lf 6936804515414115024916) (lf 24740152582155)) (node (lf 837765199746654346) (lf 1080956277062369320) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 44535388872717) (lf 1008922871206674504) (lf 44535388872717) (lf 44535388872717)) (node (lf 111830139851395719213236274) (lf 936849883938816056) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 46732801187861) (lf 95662612267024) (lf 891816085010481188) (lf 46732801187861)) (node (lf 12483739827) (lf 927836086473326636) (lf 12483739827) (lf 12483739827)) (node (lf 63228026200147) (lf 122608834625599) (lf 63228026200147) (lf 63228026200147)) (node (lf 1056863) (lf 1004423676739420234) (lf 1056863) (lf 1056863))) (node (node (lf 51131384569877) (lf 1008923970718318608) (lf 7674692309255023198258) (lf 51131384569877)) (node (lf 67624059232307) (lf 1080959575597252654) (lf 67624059232307) (lf 67624059232307)) (node (lf 104576584825608357357895706) (lf 122604942589964) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3522847) (lf 6936741458422261956616) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1006706695) (lf 3408215) (lf 846753700323491852) (lf 1006706695)) (node (lf 96218610196615) (lf 774711499179786280) (lf 8117477228414757322822) (lf 96218610196615)) (node (lf 98530627489893313900199942) (lf 1080966172667117626) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449944167) (lf 1004411579695415334) (lf 7449944167) (lf 7449944167))) (node (node (lf 94568470126730) (lf 136347495432227) (lf 846758101591228436) (lf 94568470126730)) (node (lf 12684992683) (lf 8265096200508301541416) (lf 12684992683) (lf 12684992683)) (node (lf 114912858300559) (lf 963883575726948428) (lf 114912858300559) (lf 114912858300559)) (node (lf 7986667575) (lf 1004418178241675324) (lf 7986667575) (lf 7986667575))) (node (node (lf 5838659591) (lf 136347495333904) (lf 108859436351524) (lf 5838659591)) (node (lf 64325524332597) (lf 1135001672419442732) (lf 64325524332597) (lf 64325524332597)) (node (lf 64327672045651) (lf 1004403881100640264) (lf 64327672045651) (lf 64327672045651)) (node (lf 1958111) (lf 1004423677276291154) (lf 1958111) (lf 1958111))) (node (node (lf 121508719763613) (lf 6862963500321660567580) (lf 909828284765208632) (lf 121508719763613)) (node (lf 9224227824150620029098) (lf 837769590141796404) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725987057755) (lf 1004406080929234964) (lf 68725987057755) (lf 68725987057755)) (node (lf 3162419) (lf 8117414143935113560072) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11208417415) (lf 3539297) (lf 8117459182130410602508) (lf 11208417415)) (node (lf 31338833174537) (lf 7822203205952626606120) (lf 120954064535644) (lf 31338833174537)) (node (lf 44535120437257) (lf 119852807848000) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449960523) (lf 909820589593149482) (lf 7449960523) (lf 7449960523))) (node (node (lf 1140973581) (lf 92362466721808) (lf 990873288862040084) (lf 1140973581)) (node (lf 3154485289) (lf 783720898263105580) (lf 3154485289) (lf 3154485289)) (node (lf 44535523155985) (lf 1117012562409111628) (lf 44535523155985) (lf 44535523155985)) (node (lf 17249018041) (lf 114355585286212) (lf 17249018041) (lf 17249018041))) (node (node (lf 1515671) (lf 116553870213136) (lf 846767996390572070) (lf 1515671)) (node (lf 101717107957911) (lf 8265096202707324796972) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832803989) (lf 122604674154504) (lf 14832803989) (lf 14832803989)) (node (lf 17249018081) (lf 630578717038575624) (lf 17249018081) (lf 17249018081))) (node (node (lf 221199) (lf 9297942725255005323292) (lf 8117513249515194957880) (lf 221199)) (node (lf 68723839311925) (lf 136347495432244) (lf 68723839311925) (lf 68723839311925)) (node (lf 68725718556701) (lf 1004423673115541524) (lf 68725718556701) (lf 68725718556701)) (node (lf 3522875) (lf 936823497069035528) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 548869) (lf 3375433) (lf 909804095509135372) (lf 548869)) (node (lf 8191210140627507527822) (lf 1134992876326354972) (lf 8117504244514963456060) (lf 8191210140627507527822)) (node (lf 532543) (lf 1135039055815114804) (lf 532543) (lf 532543)) (node (lf 794719) (lf 14965833764) (lf 794719) (lf 794719))) (node (node (lf 5033517067) (lf 3408249) (lf 81371645378580) (lf 5033517067)) (node (lf 1400875) (lf 7822239234749645635624) (lf 1400875) (lf 1400875)) (node (lf 14631420107) (lf 1135043453861691456) (lf 14631420107) (lf 14631420107)) (node (lf 1974385) (lf 122607492726834) (lf 1974385) (lf 1974385))) (node (node (lf 14161191059) (lf 927836086473162768) (lf 891810587452260388) (lf 14161191059)) (node (lf 11215908652483279650832) (lf 819749694476828716) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 101553901350691461298454544) (lf 9150666041026793046100) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 14020102025499227422780) (lf 1004423676470984774) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 12550643867) (lf 123151745384464) (lf 7674737340853250474026) (lf 12550643867)) (node (lf 66524816023605) (lf 1080959575597154350) (lf 66524816023605) (lf 66524816023605)) (node (lf 1843415) (lf 122604942295052) (lf 1843415) (lf 1843415)) (node (lf 3490065) (lf 828737101985251336) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630585349) (lf 3490127) (lf 765688910251900940) (lf 4630585349)) (node (lf 10773132750418941878306) (lf 8855392004271011168284) (lf 111058459639876) (lf 10773132750418941878306)) (node (lf 97926090784102505085681668) (lf 9150666024534118629430) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101305041) (lf 12818645028) (lf 15101305041) (lf 15101305041))) (node (node (lf 42333143965709) (lf 3441023) (lf 7674674278363839266836) (lf 42333143965709)) (node (lf 102266259726474) (lf 954855485617012776) (lf 102266259726474) (lf 102266259726474)) (node (lf 100344237589254090412032012) (lf 981902372551442504) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 66528305913909) (lf 101162049855544) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10182981059645083369476) (lf 1008901980485435408) (lf 990895278289027108) (lf 10182981059645083369476)) (node (lf 33538930286643) (lf 1008900880973955116) (lf 33538930286643) (lf 33538930286643)) (node (lf 102157552558725185994768402) (lf 12818645087) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2105595) (lf 111063493148746) (lf 2105595) (lf 2105595))) (node (node (lf 85837127663781805736280076) (lf 1117024657037197328) (lf 909824989048946738) (lf 85837127663781805736280076)) (node (lf 94905178124558541550600218) (lf 1080959575597318190) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 121510733373595) (lf 105013292859412) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260709) (lf 801715507442368520) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2617368583) (lf 3539287) (lf 8117414146134136815628) (lf 2617368583)) (node (lf 100067236446375) (lf 7895981175048344272936) (lf 990900777458040902) (lf 100067236446375)) (node (lf 14362984647) (lf 9298167921729048674362) (lf 14362984647) (lf 14362984647)) (node (lf 6912794663) (lf 105014501376038) (lf 6912794663) (lf 6912794663))) (node (node (lf 1140973579) (lf 783712100156669968) (lf 945837291111743508) (lf 1140973579)) (node (lf 1433647) (lf 8855401018067335692328) (lf 1433647) (lf 1433647)) (node (lf 113813078204559) (lf 1117005965339246668) (lf 113813078204559) (lf 113813078204559)) (node (lf 136356019486902) (lf 122608163815484) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 1499287) (lf 100060658843664) (lf 990906273405468708) (lf 1499287)) (node (lf 33538661720085) (lf 981879282807177260) (lf 33538661720085) (lf 33538661720085)) (node (lf 64327135158293) (lf 122604673859592) (lf 64327135158293) (lf 64327135158293)) (node (lf 8658067553) (lf 115456506323026) (lf 8658067553) (lf 8658067553))) (node (node (lf 121508719730829) (lf 7822194192156302082076) (lf 101162049634360) (lf 121508719730829)) (node (lf 1548349) (lf 1080963973643681844) (lf 1548349) (lf 1548349)) (node (lf 51133398294557) (lf 891817739512496148) (lf 51133398294557) (lf 51133398294557)) (node (lf 3424565) (lf 936823494653018120) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1122313) (lf 3342691) (lf 909804097522712588) (lf 1122313)) (node (lf 2751766537) (lf 9150368779262130241576) (lf 2751766537) (lf 2751766537)) (node (lf 12101424440460528091144) (lf 138546787221568) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 7181262891) (lf 105014769811498) (lf 7181262891) (lf 7181262891))) (node (node (lf 2214731789) (lf 92363808899088) (lf 846767993437601828) (lf 2214731789)) (node (lf 4362461225) (lf 8855220876281263800364) (lf 4362461225) (lf 4362461225)) (node (lf 62128917192783) (lf 1135030259721961548) (lf 62128917192783) (lf 62128917192783)) (node (lf 8389615723) (lf 120959097602116) (lf 8389615723) (lf 8389615723))) (node (node (lf 12416360585) (lf 131948912050192) (lf 91266444984358) (lf 12416360585)) (node (lf 100617327796375) (lf 8265105209906579554348) (lf 100617327796375) (lf 100617327796375)) (node (lf 47834326425623) (lf 860268902083624972) (lf 47834326425623) (lf 47834326425623)) (node (lf 3195139) (lf 7305541231908302716936) (lf 3195139) (lf 3195139))) (node (node (lf 778263) (lf 85766739230748) (lf 990893080876646456) (lf 778263)) (node (lf 33538661785629) (lf 117653516124212) (lf 33538661785629) (lf 33538661785629)) (node (lf 105181121531399715726983196) (lf 105013293514772) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 3408193) (lf 990866692597579784) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195211) (lf 76972793561100) (lf 77978150488493595035746308)) (node (lf 4362346513) (lf 1116978477548503068) (lf 945859283626115132) (lf 4362346513)) (node (lf 1564859) (lf 954863182198341686) (lf 1564859) (lf 1564859)) (node (lf 1843423) (lf 111063492804644) (lf 1843423) (lf 1843423))) (node (node (lf 13624254603) (lf 3506553) (lf 6789203541226405904404) (lf 13624254603)) (node (lf 58827026554891) (lf 8855274917277769089064) (lf 58827026554891) (lf 58827026554891)) (node (lf 119860593516682) (lf 119852807848008) (lf 119860593516682) (lf 119860593516682)) (node (lf 16175194321) (lf 1004406083345154104) (lf 16175194321) (lf 16175194321))) (node (node (lf 14161240211) (lf 1080958476085461008) (lf 846777889042399268) (lf 14161240211)) (node (lf 1466419) (lf 8855256905078282829868) (lf 1466419) (lf 1466419)) (node (lf 16107839694) (lf 9298239994716249522262) (lf 16107839694) (lf 16107839694)) (node (lf 16980598973) (lf 108864469893190) (lf 16980598973) (lf 16980598973))) (node (node (lf 12550627467) (lf 954876376337989648) (lf 936842187961401386) (lf 12550627467)) (node (lf 11511308765289750364200) (lf 837765192497971246) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 2040021) (lf 1004413776973873164) (lf 2040021) (lf 2040021)) (node (lf 3293461) (lf 936823494652755976) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2483200005) (lf 3293521) (lf 828739301813977100) (lf 2483200005)) (node (lf 1368103) (lf 8265123215508996046876) (lf 114356994572356) (lf 1368103)) (node (lf 1630279) (lf 1008908577555349562) (lf 1630279) (lf 1630279)) (node (lf 17248821457) (lf 7785406500) (lf 17248821457) (lf 17248821457))) (node (node (lf 81000833945388945089052676) (lf 92363473453096) (lf 828743703081713684) (lf 81000833945388945089052676)) (node (lf 3020251149) (lf 1080956277062434856) (lf 3020251149) (lf 3020251149)) (node (lf 44535523139655) (lf 1117012562409111624) (lf 44535523139655) (lf 44535523139655)) (node (lf 13724918087124272185396) (lf 105015977476156) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 14295408787) (lf 100059182432272) (lf 111055641018404) (lf 14295408787)) (node (lf 33538661834789) (lf 94563100852268) (lf 33538661834789) (lf 33538661834789)) (node (lf 120410819158163) (lf 860268901815189512) (lf 120410819158163) (lf 120410819158163)) (node (lf 2105535) (lf 1004418179583852624) (lf 2105535) (lf 2105535))) (node (node (lf 103914386186389) (lf 6420223628153316507676) (lf 97864320352306) (lf 103914386186389)) (node (lf 138001394393267) (lf 1116988373153185838) (lf 138001394393267) (lf 138001394393267)) (node (lf 9224371956933029675210) (lf 1004393986301149204) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211559) (lf 7305739390291907379208) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4765048839) (lf 3342685) (lf 909804095509397516) (lf 4765048839)) (node (lf 1384489) (lf 9297933724652820332584) (lf 936859780952752202) (lf 1384489)) (node (lf 117661570228358) (lf 117653516124224) (lf 117661570228358) (lf 117661570228358)) (node (lf 66528037642313) (lf 122606687518758) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5301985295) (lf 85767007469584) (lf 7674737328758622568468) (lf 5301985295)) (node (lf 131403384971431) (lf 9298167911833444024360) (lf 131403384971431) (lf 131403384971431)) (node (lf 8191291231262545068174) (lf 1080980466318344268) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 66528306077753) (lf 108864469516356) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12282159239) (lf 102258876825616) (lf 115456506216484) (lf 12282159239)) (node (lf 93089501971846011145191444) (lf 1135001672419475500) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 64327135043605) (lf 1004413776705437704) (lf 64327135043605) (lf 64327135043605)) (node (lf 8658034753) (lf 122610311299164) (lf 8658034753) (lf 8658034753))) (node (node (lf 8117414157133615939724) (lf 8855211860285916020764) (lf 891813888269008952) (lf 8117414157133615939724)) (node (lf 68723839311931) (lf 954865381221548084) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332555767885) (lf 1004413777510744084) (lf 53332555767885) (lf 53332555767885)) (node (lf 3506487) (lf 74774575874056) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9740061023700435124228) (lf 3285391) (lf 936825696092291084) (lf 9740061023700435124228)) (node (lf 57727112224777) (lf 92363272126504) (lf 57727112224777) (lf 57727112224777)) (node (lf 50033081294923) (lf 981901273039798336) (lf 50033081294923) (lf 50033081294923)) (node (lf 2072749) (lf 860288695843356722) (lf 2072749) (lf 2072749))) (node (node (lf 1204243) (lf 981877083783626768) (lf 91266444738596) (lf 1204243)) (node (lf 7583834159) (lf 837764092583641132) (lf 7583834159) (lf 7583834159)) (node (lf 62127843418185) (lf 8855392031758801862734) (lf 62127843418185) (lf 62127843418185)) (node (lf 8255135803) (lf 6980100164) (lf 8255135803) (lf 8255135803))) (node (node (lf 1319049) (lf 113254932742160) (lf 801734199945347114) (lf 1319049)) (node (lf 9076653869361651925158) (lf 8855446056262632734764) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12618104422856248573974) (lf 76972189581324) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3293443) (lf 6567707497755597504520) (lf 3293443) (lf 3293443))) (node (node (lf 1319055) (lf 1134992876326256668) (lf 936852081955340348) (lf 1319055)) (node (lf 95507501207548606221221916) (lf 138546787188788) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 121510733455517) (lf 122606686879780) (lf 121510733455517) (lf 121510733455517)) (node (lf 3547567) (lf 6936642381429482881036) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3342667) (lf 7674593209172499939340) (lf 1138823)) (node (lf 15100813469) (lf 963856087936237596) (lf 936857579513495620) (lf 15100813469)) (node (lf 96718788228421268288241696) (lf 1008906378532159542) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1843297) (lf 114355585286180) (lf 1843297) (lf 1843297))) (node (node (lf 13624369291) (lf 3375485) (lf 7674647256766074994708) (lf 13624369291)) (node (lf 102816082665643) (lf 927833887450071080) (lf 102816082665643) (lf 102816082665643)) (node (lf 51132458688581) (lf 138546787221576) (lf 51132458688581) (lf 51132458688581)) (node (lf 7852679219) (lf 891817741928415288) (lf 7852679219) (lf 7852679219))) (node (node (lf 29139004465171) (lf 819750793317302288) (lf 990893079265738788) (lf 29139004465171)) (node (lf 92487031301390908245950482) (lf 7822257251347178405932) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1728595) (lf 14965792804) (lf 1728595) (lf 1728595)) (node (lf 1153060609606779068) (lf 1004417079669555274) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 51129237069837) (lf 1117005965339246608) (lf 828760192534904882) (lf 51129237069837)) (node (lf 16711622825) (lf 954858784151830574) (lf 16711622825) (lf 16711622825)) (node (lf 51133398278219) (lf 1004418175020449804) (lf 51133398278219) (lf 51133398278219)) (node (lf 3522845) (lf 6789149491433807593480) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10000343173) (lf 3342675) (lf 7748461250260765179916) (lf 10000343173)) (node (lf 88858040197222780681601030) (lf 6420241649148895789096) (lf 120953259130948) (lf 88858040197222780681601030)) (node (lf 56630687899719) (lf 1008908577555415098) (lf 56630687899719) (lf 56630687899719)) (node (lf 942183) (lf 860288695038050342) (lf 942183) (lf 942183))) (node (node (lf 95118293049477) (lf 94563100622883) (lf 7674692292762348781588) (lf 95118293049477)) (node (lf 3020201997) (lf 1008898681950797864) (lf 3020201997) (lf 3020201997)) (node (lf 100949364644900102929432590) (lf 1117024657037197384) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8121147507) (lf 909830485197799484) (lf 8121147507) (lf 8121147507))) (node (node (lf 954848892909928580) (lf 113254932578320) (lf 6979878948) (lf 954848892909928580)) (node (lf 64324987412517) (lf 981879282807144492) (lf 64324987412517) (lf 64324987412517)) (node (lf 119860996235410) (lf 122604673597448) (lf 119860996235410) (lf 119860996235410)) (node (lf 2056383) (lf 114356189388880) (lf 2056383) (lf 2056383))) (node (node (lf 121508719730843) (lf 9150341751067296202780) (lf 8117414170323392626744) (lf 121508719730843)) (node (lf 102816351084699) (lf 8855446057362144362542) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956382669815962) (lf 1004400583371014164) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326251) (lf 846751501300236296) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11208302727) (lf 3440993) (lf 76972793823244) (lf 11208302727)) (node (lf 57727112241189) (lf 783718698434543656) (lf 114356994768976) (lf 57727112241189)) (node (lf 57729796874311) (lf 138546787188800) (lf 57729796874311) (lf 57729796874311)) (node (lf 13282196226605860044840) (lf 105014769516586) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 13892706439) (lf 1116978477548142608) (lf 936830093333495828) (lf 13892706439)) (node (lf 1071961176664260774) (lf 783720896652492844) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1712209) (lf 1008923970718318668) (lf 1712209) (lf 1712209)) (node (lf 13872496543863466164280) (lf 111057050353732) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12416376981) (lf 1080966172666970128) (lf 801732000922091558) (lf 12416376981)) (node (lf 93696104730989123407855638) (lf 8265069181109560524844) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12544308438262509764628) (lf 990866691188293640) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 17249050873) (lf 12818743400) (lf 17249050873) (lf 17249050873))) (node (node (lf 270359) (lf 783712101364776988) (lf 7748569360841078079544) (lf 270359)) (node (lf 33539064438813) (lf 5100798004) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332555702301) (lf 945837291984273428) (lf 53332555702301) (lf 53332555702301)) (node (lf 3359035) (lf 891787500795248648) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9740205152083120300036) (lf 3482023) (lf 828743699055018004) (lf 9740205152083120300036)) (node (lf 57728185999369) (lf 954855485616848936) (lf 57728185999369) (lf 57728185999369)) (node (lf 50032947060747) (lf 1135023662652096576) (lf 50032947060747) (lf 50032947060747)) (node (lf 7584211023) (lf 122607492431922) (lf 7584211023) (lf 7584211023))) (node (node (lf 5570207763) (lf 1134999473395925008) (lf 93463052107812) (lf 5570207763)) (node (lf 7583670313) (lf 927836086473228332) (lf 7583670313) (lf 7583670313)) (node (lf 62127843418129) (lf 9150593980134220103758) (lf 62127843418129) (lf 62127843418129)) (node (lf 138555311210682) (lf 14966227012) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 1269787) (lf 123151745351696) (lf 7453331375972059414570) (lf 1269787)) (node (lf 1515577) (lf 9298239971626505338924) (lf 1515577) (lf 1515577)) (node (lf 16577650887) (lf 801717705861644300) (lf 16577650887) (lf 16577650887)) (node (lf 3178761) (lf 7305577260705321746440) (lf 3178761) (lf 3178761))) (node (node (lf 1269903) (lf 837755297698627612) (lf 103361878196284) (lf 1269903)) (node (lf 139100906021021) (lf 131948912148532) (lf 139100906021021) (lf 139100906021021)) (node (lf 139103053717661) (lf 122607492284452) (lf 139103053717661) (lf 139103053717661)) (node (lf 3260741) (lf 666609718449569804) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 90117) (lf 3227975) (lf 846753699786424332) (lf 90117)) (node (lf 1826967) (lf 954848888547180572) (lf 8117477222917199183932) (lf 1826967)) (node (lf 1135011022429847708) (lf 1080987063388209204) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1135028616763703452) (lf 122608163455012) (lf 1135028616763703452) (lf 1135028616763703452))) (node (node (lf 2885787659) (lf 3309941) (lf 945837291111481364) (lf 2885787659)) (node (lf 101166412513416) (lf 1134999473396023336) (lf 101166412513416) (lf 101166412513416)) (node (lf 99740291233316286277107722) (lf 1135030259721961536) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16175194287) (lf 1004418177570586674) (lf 16175194287) (lf 16175194287))) (node (node (lf 10134659219) (lf 94562295316496) (lf 828760191729549348) (lf 10134659219)) (node (lf 7583834153) (lf 1080958476085526572) (lf 7583834153) (lf 7583834153)) (node (lf 101553901350691461298487368) (lf 8855446078252865290324) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 14020102025499227619420) (lf 945864779774967878) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 6107389979) (lf 116553870311440) (lf 936842186350690346) (lf 6107389979)) (node (lf 66524816023607) (lf 95662343880750) (lf 66524816023607) (lf 66524816023607)) (node (lf 16711868629) (lf 846753702135431180) (lf 16711868629) (lf 16711868629)) (node (lf 3293453) (lf 747672307484622856) (lf 3293453) (lf 3293453)))) (node (node (node (lf 872488965) (lf 3408207) (lf 7305676342096147333132) (lf 872488965)) (node (lf 417827) (lf 7896134290838605381660) (lf 936859778536783940) (lf 417827)) (node (lf 46734412161093) (lf 8855392018564662329398) (lf 46734412161093) (lf 46734412161093)) (node (lf 12987084341976450695200) (lf 120959097602084) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 42332338626571) (lf 3539325) (lf 828743699860488212) (lf 42332338626571)) (node (lf 102266259734699) (lf 1116985074618204200) (lf 102266259734699) (lf 102266259734699)) (node (lf 51132727140365) (lf 1080980466318344264) (lf 51132727140365) (lf 51132727140365)) (node (lf 66528306159701) (lf 990893079467360312) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10182836931262867980292) (lf 927837185984806928) (lf 909830483788398628) (lf 10182836931262867980292)) (node (lf 12215279762) (lf 954857684640202796) (lf 12215279762) (lf 12215279762)) (node (lf 63228026216531) (lf 122609103093823) (lf 63228026216531) (lf 63228026216531)) (node (lf 1007735) (lf 111063493050442) (lf 1007735) (lf 1007735))) (node (node (lf 51131384569869) (lf 1080981565829988368) (lf 846774594265645106) (lf 51131384569869)) (node (lf 94902964506261946789871642) (lf 1116988373153087534) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 121510733439179) (lf 105012756643852) (lf 121510733439179) (lf 121510733439179)) (node (lf 3178789) (lf 765686708007419912) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1543577607) (lf 3424599) (lf 7305757406889440149516) (lf 1543577607)) (node (lf 100616656707719) (lf 774711499716657192) (lf 936857581124190278) (lf 100616656707719)) (node (lf 98531217785703672605851654) (lf 1135009369000869946) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986815079) (lf 1004413778718703654) (lf 7986815079) (lf 7986815079))) (node (node (lf 774704907278172292) (lf 136347495456832) (lf 891794094777991188) (lf 774704907278172292)) (node (lf 11611234445) (lf 8855392010868080934952) (lf 11611234445) (lf 11611234445)) (node (lf 131405666967751) (lf 981897974504865868) (lf 131405666967751) (lf 131405666967751)) (node (lf 16712130775) (lf 990895278490615868) (lf 16712130775) (lf 16712130775))) (node (node (lf 5838921751) (lf 138546787024912) (lf 936859778536783908) (lf 5838921751)) (node (lf 31339638464533) (lf 927836086473424940) (lf 31339638464533) (lf 31339638464533)) (node (lf 51132995624981) (lf 1004406080123928584) (lf 51132995624981) (lf 51132995624981)) (node (lf 1958079) (lf 115455701016658) (lf 1958079) (lf 1958079))) (node (node (lf 103914386137229) (lf 774704902110019612) (lf 936849882932084792) (lf 103914386137229)) (node (lf 9224227824150620029082) (lf 100059853537332) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332555816989) (lf 105013293121556) (lf 53332555816989) (lf 53332555816989)) (node (lf 3195187) (lf 846751503716155400) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13355901063) (lf 3162467) (lf 891789699013197836) (lf 13355901063)) (node (lf 57728185999399) (lf 8043564134837543878696) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729259970569) (lf 123151745384512) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449960491) (lf 936842187357421610) (lf 7449960491) (lf 7449960491))) (node (node (lf 18143082815497) (lf 819747494782369808) (lf 990873289667346452) (lf 18143082815497)) (node (lf 4362461229) (lf 7600842279266732589100) (lf 4362461229) (lf 4362461229)) (node (lf 53331750412361) (lf 1135026961187029068) (lf 53331750412361) (lf 53331750412361)) (node (lf 140754200477880) (lf 122609505796164) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10805747849) (lf 117653516058640) (lf 846767997195878438) (lf 10805747849)) (node (lf 135802102669491) (lf 8855392013067104190508) (lf 135802102669491) (lf 135802102669491)) (node (lf 120960574963860) (lf 105012488208392) (lf 120960574963860) (lf 120960574963860)) (node (lf 17248952545) (lf 6789032397843495747592) (lf 17248952545) (lf 17248952545))) (node (node (lf 778267) (lf 819740897712701468) (lf 945857083797553208) (lf 778267)) (node (lf 35738221912093) (lf 138546787123252) (lf 35738221912093) (lf 35738221912093)) (node (lf 68725718491165) (lf 105013293416468) (lf 68725718491165) (lf 68725718491165)) (node (lf 3277117) (lf 8117513223126915891208) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 90119) (lf 3424585) (lf 936825693676011532) (lf 90119)) (node (lf 2214830097) (lf 85767007830044) (lf 936852083566051388) (lf 2214830097)) (node (lf 516155) (lf 7822257256844736544822) (lf 516155) (lf 516155)) (node (lf 778331) (lf 108864469516324) (lf 778331) (lf 778331))) (node (node (lf 9597722763) (lf 3424633) (lf 6936723450620822208532) (lf 9597722763)) (node (lf 32438747504683) (lf 9150404808059149271080) (lf 32438747504683) (lf 32438747504683)) (node (lf 119860593516682) (lf 113254932774984) (lf 119860593516682) (lf 119860593516682)) (node (lf 8657969257) (lf 105015306780722) (lf 8657969257) (lf 8657969257))) (node (node (lf 12013723795) (lf 954857684640038928) (lf 936846584397053988) (lf 12013723795)) (node (lf 11216124835161132335144) (lf 819749695013699628) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 132506252353743) (lf 9298239993616737894484) (lf 132506252353743) (lf 132506252353743)) (node (lf 14020088513050675216444) (lf 108864469794886) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 14698127515) (lf 131948912148496) (lf 891806191687614506) (lf 14698127515)) (node (lf 66524279119913) (lf 819750793988456494) (lf 66524279119913) (lf 66524279119913)) (node (lf 2040023) (lf 891789698409218060) (lf 2040023) (lf 2040023)) (node (lf 3178773) (lf 846751500763168776) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1409392645) (lf 3539279) (lf 6936777489418304241676) (lf 1409392645)) (node (lf 10773096719422698307588) (lf 9298113862040845713436) (lf 945870276460675140) (lf 10773096719422698307588)) (node (lf 11953832472922519257092) (lf 102259413745722) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 17248821469) (lf 6980100132) (lf 17248821469) (lf 17248821469))) (node (node (lf 42334217707533) (lf 3506559) (lf 7748461254658811691028) (lf 42334217707533)) (node (lf 1417261) (lf 963862685005971496) (lf 1417261) (lf 1417261)) (node (lf 12249052440094493458444) (lf 1008923970718318664) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 68727329169461) (lf 122607895380024) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 83418980840616371454885892) (lf 1080959575597105168) (lf 103361072824356) (lf 83418980840616371454885892)) (node (lf 31339638579237) (lf 1080958476085624876) (lf 31339638579237) (lf 31339638579237)) (node (lf 102158438002440724053245970) (lf 860264503768612872) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2105591) (lf 111058459811914) (lf 2105591) (lf 2105591))) (node (node (lf 85837127663780156267462668) (lf 1135039055815114768) (lf 936846586813218866) (lf 85837127663780156267462668)) (node (lf 94905178124557991190806554) (lf 981880382318805038) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 138003407855819) (lf 81370236092436) (lf 138003407855819) (lf 138003407855819)) (node (lf 3309861) (lf 801715508247674888) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764852231) (lf 3359067) (lf 846753702739410956) (lf 4764852231)) (node (lf 95668787273862) (lf 8264916056523206393896) (lf 108859436630086) (lf 95668787273862)) (node (lf 117661570228358) (lf 5100863552) (lf 117661570228358) (lf 117661570228358)) (node (lf 66527500755017) (lf 122606687420454) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 3154255887) (lf 85765396856848) (lf 990873288056537108) (lf 3154255887)) (node (lf 3154468903) (lf 8855419032465845207080) (lf 3154468903) (lf 3154468903)) (node (lf 131405532717199) (lf 963886874261880908) (lf 131405532717199) (lf 131405532717199)) (node (lf 2039929) (lf 105015977869372) (lf 2039929) (lf 2039929))) (node (node (lf 1761431) (lf 954863182198259728) (lf 114356189265956) (lf 1761431)) (node (lf 64325524299813) (lf 1008900880974053420) (lf 64325524299813) (lf 64325524299813)) (node (lf 64327672045637) (lf 891817738707189768) (lf 64327672045637) (lf 64327672045637)) (node (lf 8658067521) (lf 122609640308818) (lf 8658067521) (lf 8658067521))) (node (node (lf 6936696433977169445004) (lf 7895981168451274506268) (lf 101162854940728) (lf 6936696433977169445004)) (node (lf 35738222026805) (lf 102258876825652) (lf 35738222026805) (lf 35738222026805)) (node (lf 68725718605901) (lf 1004411578487455764) (lf 68725718605901) (lf 68725718605901)) (node (lf 3359031) (lf 945830694041976840) (lf 3359031) (lf 3359031)))) (node (node (node (lf 40133315338247) (lf 3178857) (lf 7748569336651822268428) (lf 40133315338247)) (node (lf 7046766629) (lf 9297942731852075089960) (lf 7046766629) (lf 7046766629)) (node (lf 12101532530700077023240) (lf 1080977167783411776) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 2072817) (lf 93465468461098) (lf 2072817) (lf 2072817))) (node (node (lf 5435957261) (lf 92364077334544) (lf 91264028819492) (lf 5435957261)) (node (lf 3154452497) (lf 9150368781461153497132) (lf 3154452497) (lf 3154452497)) (node (lf 53331750412305) (lf 1117024657037197388) (lf 53331750412305) (lf 53331750412305)) (node (lf 8389615707) (lf 120952655151172) (lf 8389615707) (lf 8389615707))) (node (node (lf 1220745) (lf 136347495432208) (lf 7674755353052736733222) (lf 1220745)) (node (lf 135801968418983) (lf 8855401020266358947884) (lf 135801968418983) (lf 135801968418983)) (node (lf 12618104422856248672326) (lf 666609717040283660) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3219847) (lf 7674476113383164837896) (lf 3219847) (lf 3219847))) (node (node (lf 86441664369572614215221262) (lf 85767007666204) (lf 101162855235640) (lf 86441664369572614215221262)) (node (lf 68723570810925) (lf 119852807815220) (lf 68723570810925) (lf 68723570810925)) (node (lf 123709890978005) (lf 81371645861908) (lf 123709890978005) (lf 123709890978005)) (node (lf 3440961) (lf 74774576168968) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1106053) (lf 3244363) (lf 76973598867468) (lf 1106053)) (node (lf 6509830161) (lf 1134992876326420508) (lf 990895279094595644) (lf 6509830161)) (node (lf 1564855) (lf 1080963973643763766) (lf 1564855) (lf 1564855)) (node (lf 1827035) (lf 111057050353700) (lf 1827035) (lf 1827035))) (node (node (lf 11476787339) (lf 3539321) (lf 6936777493816350752788) (lf 11476787339)) (node (lf 90067113590792198824411146) (lf 9150422822457658785832) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921925) (lf 123151745384520) (lf 44535388921925) (lf 44535388921925)) (node (lf 17248952529) (lf 105015709040696) (lf 17248952529) (lf 17248952529))) (node (node (lf 14161436819) (lf 1116987273641295888) (lf 101159633616932) (lf 14161436819)) (node (lf 32439284441139) (lf 9150404810258172526636) (lf 32439284441139) (lf 32439284441139)) (node (lf 131956429430990) (lf 9298167939321234718810) (lf 131956429430990) (lf 131956429430990)) (node (lf 17249050845) (lf 108859436556358) (lf 17249050845) (lf 17249050845))) (node (node (lf 14698111115) (lf 963883575726948368) (lf 936842188766707754) (lf 14698111115)) (node (lf 12416639145) (lf 95662343979054) (lf 12416639145) (lf 12416639145)) (node (lf 2040033) (lf 936825694683004940) (lf 2040033) (lf 2040033)) (node (lf 3326229) (lf 990866690986508296) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630683653) (lf 3342673) (lf 7305739392490930634764) (lf 4630683653)) (node (lf 30239724216359) (lf 9298140883638609985564) (lf 990907372917112900) (lf 30239724216359)) (node (lf 47834058006599) (lf 1080966172667019322) (lf 47834058006599) (lf 47834058006599)) (node (lf 15101206689) (lf 14966226980) (lf 15101206689) (lf 15101206689))) (node (node (lf 81000834017446539126980612) (lf 94561490010147) (lf 846758098370002964) (lf 81000834017446539126980612)) (node (lf 33538124898341) (lf 1116985074618269736) (lf 33538124898341) (lf 33538124898341)) (node (lf 43435743043599) (lf 1080987063388209224) (lf 43435743043599) (lf 43435743043599)) (node (lf 13724936101522781667380) (lf 103360468910140) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 10537312389) (lf 4295393296) (lf 114354578554916) (lf 10537312389)) (node (lf 33538661834773) (lf 927836086473392172) (lf 33538661834773) (lf 33538661834773)) (node (lf 119861130461395) (lf 1004384089891045384) (lf 119861130461395) (lf 119861130461395)) (node (lf 2056439) (lf 990906273606893648) (lf 2056439) (lf 2056439))) (node (node (lf 121506572230805) (lf 756690503600504860) (lf 846777889579302968) (lf 121506572230805)) (node (lf 103916399583387) (lf 9150512897748741242926) (lf 103916399583387) (lf 103916399583387)) (node (lf 8191345281055680184474) (lf 860280997248581652) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3309863) (lf 7674674271766769500168) (lf 3309863) (lf 3309863)))) (node (node (node (lf 79187223900077411688054791) (lf 3318163) (lf 936825693676273676) (lf 79187223900077411688054791)) (node (lf 2751782949) (lf 783718697629237288) (lf 990902975675990090) (lf 2751782949)) (node (lf 44535120453701) (lf 123151745351744) (lf 44535120453701) (lf 44535120453701)) (node (lf 66528037642281) (lf 860285396771553322) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11745222795) (lf 954848888546885648) (lf 891794097059708948) (lf 11745222795)) (node (lf 131403384971407) (lf 9150666016837537234984) (lf 131403384971407) (lf 131403384971407)) (node (lf 8781650092566125297806) (lf 1117009263874179148) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13872528070710259515496) (lf 108858027065412) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14429642887) (lf 102259413696528) (lf 120953259130916) (lf 14429642887)) (node (lf 1499191) (lf 7822347323339725979692) (lf 1499191) (lf 1499191)) (node (lf 12544308438262509879364) (lf 936823495659749384) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8657969249) (lf 120959097798748) (lf 8657969249) (lf 8657969249))) (node (node (lf 8117414155484147122316) (lf 9150359765465805717532) (lf 891813889074315320) (lf 8117414155484147122316)) (node (lf 33539064504365) (lf 1008908577555300404) (lf 33539064504365) (lf 33539064504365)) (node (lf 68725987057749) (lf 936830092729516052) (lf 68725987057749) (lf 68725987057749)) (node (lf 3522871) (lf 7674737322161552801800) (lf 3522871) (lf 3522871)))) (node (node (node (lf 79791760605864921497911300) (lf 3408241) (lf 945832895347048460) (lf 79791760605864921497911300)) (node (lf 3825541129) (lf 92363808997416) (lf 3825541129) (lf 3825541129)) (node (lf 58829174317131) (lf 1008922871206674496) (lf 58829174317131) (lf 58829174317131)) (node (lf 16913399980) (lf 860290894866645042) (lf 16913399980) (lf 16913399980))) (node (node (lf 1543675923) (lf 1008898681950502928) (lf 91267250044964) (lf 1543675923)) (node (lf 7583686673) (lf 94562295382060) (lf 7583686673) (lf 7583686673)) (node (lf 44535388905489) (lf 8265105228598277226574) (lf 44535388905489) (lf 44535388905489)) (node (lf 16980599003) (lf 14966128708) (lf 16980599003) (lf 16980599003))) (node (node (lf 1515681) (lf 116553870278672) (lf 7674674290458467172394) (lf 1515681)) (node (lf 9076653869361651925142) (lf 9150593961442522431532) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14430134471) (lf 1004393985764278284) (lf 14430134471) (lf 14430134471)) (node (lf 3318163) (lf 6789068426640514777096) (lf 3318163) (lf 3318163))) (node (node (lf 1564833) (lf 819740898383806492) (lf 945859281344299068) (lf 1564833)) (node (lf 95509714830349899516968988) (lf 116553870311476) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 139103053766813) (lf 105014769303588) (lf 139103053766813) (lf 139103053766813)) (node (lf 3178821) (lf 666609715228344332) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204359) (lf 3391821) (lf 747674510937079820) (lf 1204359)) (node (lf 1843361) (lf 981870486714155036) (lf 945864778902454340) (lf 1843361)) (node (lf 565315) (lf 1080963973643829302) (lf 565315) (lf 565315)) (node (lf 53332555735073) (lf 122609505796132) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 13624500363) (lf 3391869) (lf 7748434233061047418900) (lf 13624500363)) (node (lf 96218878664843) (lf 954855485616947240) (lf 96218878664843) (lf 96218878664843)) (node (lf 42336231399437) (lf 1008919572671742024) (lf 42336231399437) (lf 42336231399437)) (node (lf 8255332435) (lf 891813887665029176) (lf 8255332435) (lf 8255332435))) (node (node (lf 46731190509587) (lf 837765192095219728) (lf 101162049536036) (lf 46731190509587)) (node (lf 92487031319405306755432466) (lf 8855274919476792344620) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 50033618231379) (lf 122606687084582) (lf 50033618231379) (lf 50033618231379)) (node (lf 1056891) (lf 945866978798223434) (lf 1056891) (lf 1056891))) (node (node (lf 51129505521677) (lf 1080980466318344208) (lf 7305739413381651562546) (lf 51129505521677)) (node (lf 136351858475176) (lf 963865983540789294) (lf 136351858475176) (lf 136351858475176)) (node (lf 51133398278171) (lf 990868890211549196) (lf 51133398278171) (lf 51133398278171)) (node (lf 3359007) (lf 6936723444023752441864) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10000375941) (lf 3391829) (lf 8117396131735627300876) (lf 10000375941)) (node (lf 88859811120685952419553314) (lf 774711498374479912) (lf 120954064437316) (lf 88859811120685952419553314)) (node (lf 47833655336967) (lf 1080966172667084858) (lf 47833655336967) (lf 47833655336967)) (node (lf 942187) (lf 1004403883113906214) (lf 942187) (lf 942187))) (node (node (lf 774704907278172292) (lf 94563100811308) (lf 7748479269057321205780) (lf 774704907278172292)) (node (lf 4094009357) (lf 1080956277062467624) (lf 4094009357) (lf 4094009357)) (node (lf 100949364644899552838074382) (lf 1135039055815114824) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8121147495) (lf 1004413780195098684) (lf 8121147495) (lf 8121147495))) (node (node (lf 1237015) (lf 116553870114832) (lf 7785185316) (lf 1237015)) (node (lf 64324987412501) (lf 1008900880974020652) (lf 64324987412501) (lf 64324987412501)) (node (lf 119861130453138) (lf 860278797419986952) (lf 119861130453138) (lf 119861130453138)) (node (lf 2023663) (lf 122609505992784) (lf 2023663) (lf 2023663))) (node (node (lf 88521223348365) (lf 6420241642551826022428) (lf 846777891995222072) (lf 88521223348365)) (node (lf 138001260109995) (lf 9150666020136072118318) (lf 138001260109995) (lf 138001260109995)) (node (lf 1810525) (lf 860288693830090772) (lf 1810525) (lf 1810525)) (node (lf 3359023) (lf 7305757404690416893960) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355786375) (lf 3473761) (lf 76973599129612) (lf 13355786375)) (node (lf 3825541159) (lf 783718698971414568) (lf 990907373722501202) (lf 3825541159)) (node (lf 44535120453641) (lf 113254932774976) (lf 44535120453641) (lf 44535120453641)) (node (lf 13282160193960348811304) (lf 93464864260138) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 13892968591) (lf 1134992876326060048) (lf 936830094138802196) (lf 13892968591)) (node (lf 1071961176664260750) (lf 6862972516317008347180) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 44535523156041) (lf 1080981565829988428) (lf 44535523156041) (lf 44535523156041)) (node (lf 13872528070710259417144) (lf 122609103093828) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1237141) (lf 4832362512) (lf 7674674288259443916838) (lf 1237141)) (node (lf 93696104730989123407757334) (lf 8855364991469339918380) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14832804051) (lf 1004423672310235144) (lf 14832804051) (lf 14832804051)) (node (lf 17249050865) (lf 7785480287) (lf 17249050865) (lf 17249050865))) (node (node (lf 270351) (lf 783712102170083356) (lf 8117504242315940200504) (lf 270351)) (node (lf 68723570860061) (lf 116553870213172) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725987057693) (lf 1004418175557320724) (lf 68725987057693) (lf 68725987057693)) (node (lf 3391803) (lf 7674755336560062316552) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11342520455) (lf 3424627) (lf 846758097832935444) (lf 11342520455)) (node (lf 101716168335497) (lf 963862685005807656) (lf 101716168335497) (lf 101716168335497)) (node (lf 58829979639883) (lf 1080981565829988416) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584210991) (lf 891817741525762098) (lf 7584210991) (lf 7584210991))) (node (node (lf 5570224147) (lf 783720896249823248) (lf 891806189405683748) (lf 5570224147)) (node (lf 4362444817) (lf 954857684640104492) (lf 4362444817) (lf 4362444817)) (node (lf 62128917192777) (lf 8855401042256591503444) (lf 62128917192777) (lf 62128917192777)) (node (lf 2072701) (lf 909835982755938374) (lf 2072701) (lf 2072701))) (node (node (lf 1946378251) (lf 131948912115728) (lf 7674692304856976687146) (lf 1946378251)) (node (lf 35737953558581) (lf 9298276000423524368428) (lf 35737953558581) (lf 35737953558581)) (node (lf 14430036119) (lf 1004400582834143244) (lf 14430036119) (lf 14430036119)) (node (lf 3211529) (lf 7674512142180183867400) (lf 3211529) (lf 3211529))) (node (node (lf 1564827) (lf 8855274910680699322396) (lf 7674737350748855124028) (lf 1564827)) (node (lf 139100905906333) (lf 138546787221556) (lf 139100905906333) (lf 139100905906333)) (node (lf 1135030266232520916) (lf 105015708942372) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3293509) (lf 747674506507878412) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 155653) (lf 3293511) (lf 76970377641996) (lf 155653)) (node (lf 1564815) (lf 1080949679992602652) (lf 909830485801779260) (lf 1564815)) (node (lf 138551150084252) (lf 1135030259721961524) (lf 138551150084252) (lf 138551150084252)) (node (lf 1135030266232471708) (lf 12818350116) (lf 1135030266232471708) (lf 1135030266232471708))) (node (node (lf 5033271307) (lf 3252619) (lf 990873288056274964) (lf 5033271307)) (node (lf 101166412513416) (lf 819747495453573160) (lf 101166412513416) (lf 101166412513416)) (node (lf 99740291233317385788735498) (lf 1117024657037197376) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040714415) (lf 990896933328093234) (lf 16040714415) (lf 16040714415))) (node (node (lf 10403094675) (lf 94562832187408) (lf 846774590507466788) (lf 10403094675)) (node (lf 7583637521) (lf 1116987273641361452) (lf 7583637521) (lf 7583637521)) (node (lf 101553310987325458780586000) (lf 9150593983432754987092) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 14020102025499227619388) (lf 1004418178912763974) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 10537361555) (lf 117653516156944) (lf 93465468239914) (lf 10537361555)) (node (lf 66524279136297) (lf 954858784151732270) (lf 66524279136297) (lf 66524279136297)) (node (lf 1761493) (lf 105012756250636) (lf 1761493) (lf 1761493)) (node (lf 3326221) (lf 765686706262540296) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1409359877) (lf 3440975) (lf 7674611223571009454092) (lf 1409359877)) (node (lf 29140078370853) (lf 8043735265026314502172) (lf 990902974870536260) (lf 29140078370853)) (node (lf 42336097181701) (lf 9150539923744552026166) (lf 42336097181701) (lf 42336097181701)) (node (lf 106390194929471084095471648) (lf 120952655151140) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 42332338626565) (lf 3359103) (lf 7305739396888977145876) (lf 42332338626565)) (node (lf 95669055742090) (lf 1134999473396121640) (lf 95669055742090) (lf 95669055742090)) (node (lf 51132458639373) (lf 1117009263874179144) (lf 51132458639373) (lf 51132458639373)) (node (lf 68727597867093) (lf 1004423675531460664) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10182981046450943836164) (lf 954858784151683088) (lf 936852081955274788) (lf 10182981046450943836164)) (node (lf 12483715218) (lf 963864884029161516) (lf 12483715218) (lf 12483715218)) (node (lf 50033618214931) (lf 111063492976714) (lf 50033618214931) (lf 50033618214931)) (node (lf 1007711) (lf 111057654505546) (lf 1007711) (lf 1007711))) (node (node (lf 85835946946058649289785356) (lf 1080987063388209168) (lf 97864320057394) (lf 85835946946058649289785356)) (node (lf 94905178124558541550665770) (lf 1135002771931004974) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 138003542139091) (lf 76973599350796) (lf 138003542139091) (lf 138003542139091)) (node (lf 3195173) (lf 7305676339897124077576) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617319431) (lf 3473751) (lf 7674692288364302270476) (lf 2617319431)) (node (lf 100617059360903) (lf 774711499985092648) (lf 936857581929496646) (lf 100617059360903)) (node (lf 98531217821732469624815622) (lf 8855392020763685584954) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274567) (lf 1004418176765280294) (lf 7047274567) (lf 7047274567))) (node (node (lf 94568470126724) (lf 756690501989793808) (lf 909808493555908628) (lf 94568470126724)) (node (lf 12684992653) (lf 9150539916047970631720) (lf 12684992653) (lf 12684992653)) (node (lf 114912858267791) (lf 1008919572671742028) (lf 114912858267791) (lf 114912858267791)) (node (lf 16712130743) (lf 105015977771068) (lf 16712130743) (lf 16712130743))) (node (node (lf 1237139) (lf 100059853537296) (lf 990902974870536228) (lf 1237139)) (node (lf 64325255864357) (lf 954857684640301100) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327135158341) (lf 105012487815176) (lf 64327135158341) (lf 64327135158341)) (node (lf 9445859000902036996286) (lf 122609640210514) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 121506572181645) (lf 774704902646890524) (lf 945857082321043512) (lf 121506572181645)) (node (lf 9224227824150619963546) (lf 100060390408244) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 51133398294605) (lf 81370236354580) (lf 51133398294605) (lf 51133398294605)) (node (lf 3277107) (lf 846751504521461768) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13356032135) (lf 3260771) (lf 7674755338759085572108) (lf 13356032135)) (node (lf 57727112241161) (lf 8264925063722461151272) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874249) (lf 131948912148544) (lf 57729796874249) (lf 57729796874249)) (node (lf 8255266891) (lf 945849386612178986) (lf 8255266891) (lf 8255266891))) (node (node (lf 1140957193) (lf 837761893560287248) (lf 81371645935636) (lf 1140957193)) (node (lf 3154485265) (lf 7822203208151649861676) (lf 3154485265) (lf 3154485265)) (node (lf 62127843434569) (lf 1080987063388209228) (lf 62127843434569) (lf 62127843434569)) (node (lf 2056315) (lf 115455096930372) (lf 2056315) (lf 2056315))) (node (node (lf 12416458901) (lf 119852807749648) (lf 909818389160558630) (lf 12416458901)) (node (lf 101717107859607) (lf 9150539918246993887276) (lf 101717107859607) (lf 101717107859607)) (node (lf 1761367) (lf 74774576095240) (lf 1761367) (lf 1761367)) (node (lf 3162371) (lf 6936606350433440595976) (lf 3162371) (lf 3162371))) (node (node (lf 188431) (lf 837755296490618908) (lf 945857084602859576) (lf 188431)) (node (lf 68723839311917) (lf 5100863540) (lf 68723839311917) (lf 68723839311917)) (node (lf 105181121531399715726983244) (lf 81370840555540) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 3350935) (lf 945830696323792904) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155655) (lf 3457353) (lf 945832893064970252) (lf 155655)) (node (lf 4362346525) (lf 1008892084880998428) (lf 936852084371357756) (lf 4362346525)) (node (lf 516151) (lf 100060390490166) (lf 516151) (lf 516151)) (node (lf 778327) (lf 108858027065380) (lf 778327) (lf 778327))) (node (node (lf 10403029131) (lf 3449251) (lf 747678909788897300) (lf 10403029131)) (node (lf 32438747488267) (lf 837761893963087912) (lf 32438747488267) (lf 32438747488267)) (node (lf 13826089098) (lf 116553870311496) (lf 13826089098) (lf 13826089098)) (node (lf 7584161873) (lf 97864320278578) (lf 7584161873) (lf 7584161873))) (node (node (lf 14161207443) (lf 963864884028997648) (lf 97863514603556) (lf 14161207443)) (node (lf 11216124825265393434640) (lf 819749695282135084) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 131956429430990) (lf 9150566962934502342742) (lf 131956429430990) (lf 131956429430990)) (node (lf 14020102025498824769596) (lf 108858631249990) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 12550627475) (lf 136347495530512) (lf 909820591002435626) (lf 12550627475)) (node (lf 66524816023593) (lf 7822239238048180518958) (lf 66524816023593) (lf 66524816023593)) (node (lf 16711950549) (lf 1004411577950584844) (lf 16711950549) (lf 16711950549)) (node (lf 3195157) (lf 74771354386440) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483134469) (lf 3211601) (lf 801717707270930444) (lf 2483134469)) (node (lf 10773132748219717271556) (lf 8043744272225569259548) (lf 990906273405468740) (lf 10773132748219717271556)) (node (lf 11953868501719538221060) (lf 102259682181178) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15101304993) (lf 14966128676) (lf 15101304993) (lf 15101304993))) (node (node (lf 42334217805837) (lf 3539327) (lf 8117396136133673811988) (lf 42334217805837)) (node (lf 3020251173) (lf 981877083783888936) (lf 3020251173) (lf 3020251173)) (node (lf 12249052440094493409292) (lf 1080981565829988424) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 13724936103172250681428) (lf 105015709433912) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 10182981059645553156100) (lf 1116988373152940048) (lf 103361878130724) (lf 10182981059645553156100)) (node (lf 31339638579221) (lf 1116987273641459756) (lf 31339638579221) (lf 31339638579221)) (node (lf 102158438020455122562727954) (lf 630578720997998600) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2105583) (lf 122609103437898) (lf 2105583) (lf 2105583))) (node (node (lf 85837127663781805736230924) (lf 1135043453861691408) (lf 945853786067976242) (lf 85837127663781805736230924)) (node (lf 103916399648939) (lf 1008901980485681198) (lf 103916399648939) (lf 103916399648939)) (node (lf 120410684874907) (lf 122605478903828) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326245) (lf 6936804508817045258248) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2617434119) (lf 3391835) (lf 846753703544717324) (lf 2617434119)) (node (lf 100066833784966) (lf 8855211866882985787432) (lf 8117504252211544850506) (lf 100066833784966)) (node (lf 13826056326) (lf 113254932742208) (lf 13826056326) (lf 13826056326)) (node (lf 66527500754985) (lf 105014501474342) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 5301739535) (lf 85766202163216) (lf 81370840334356) (lf 5301739535)) (node (lf 91277957943849737030778894) (lf 8855446054063609479208) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 131405532684431) (lf 981901273039798348) (lf 131405532684431) (lf 131405532684431)) (node (lf 66528440393833) (lf 103361878417468) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12282159251) (lf 1080963973643681808) (lf 114356994572324) (lf 12282159251)) (node (lf 64325524299797) (lf 1080958476085723180) (lf 64325524299797) (lf 64325524299797)) (node (lf 51132995510293) (lf 1004411577682149384) (lf 51132995510293) (lf 51132995510293)) (node (lf 8658034801) (lf 120959097700444) (lf 8658034801) (lf 8658034801))) (node (node (lf 8117288054694580748428) (lf 8043555121041219354652) (lf 7674737348549831868472) (lf 8117288054694580748428)) (node (lf 35738222026797) (lf 102259413696564) (lf 35738222026797) (lf 35738222026797)) (node (lf 51133398229021) (lf 909832138022010900) (lf 51133398229021) (lf 51133398229021)) (node (lf 3408183) (lf 990866690986770440) (lf 3408183) (lf 3408183)))) (node (node (node (lf 40133315338245) (lf 3211625) (lf 8117504218126684389388) (lf 40133315338245)) (node (lf 31338833158153) (lf 819747494782468136) (lf 31338833158153) (lf 31338833158153)) (node (lf 12101532530700077006856) (lf 1117005965339246656) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1974445) (lf 105014769909802) (lf 1974445) (lf 1974445))) (node (node (lf 5435957257) (lf 927833887449874448) (lf 909818389160312868) (lf 5435957257)) (node (lf 7583686697) (lf 9297942734051098345516) (lf 7583686697) (lf 7583686697)) (node (lf 62127843434513) (lf 1135039055815114828) (lf 62127843434513) (lf 62127843434513)) (node (lf 8389615675) (lf 122610311200836) (lf 8389615675) (lf 8389615675))) (node (node (lf 1515669) (lf 138546787123216) (lf 909818391173873702) (lf 1515669)) (node (lf 135801968320663) (lf 9150548925446248644652) (lf 135801968320663) (lf 135801968320663)) (node (lf 12617996332616565440534) (lf 1004384090159480844) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 3227907) (lf 630578721601978376) (lf 3227907) (lf 3227907))) (node (node (lf 1319067) (lf 954848888547082268) (lf 891816085010546748) (lf 1319067)) (node (lf 68723570810909) (lf 123151745351732) (lf 68723570810909) (lf 68723570810909)) (node (lf 139103322218715) (lf 122605479559188) (lf 139103322218715) (lf 139103322218715)) (node (lf 3506497) (lf 666609713080860684) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1138821) (lf 3260747) (lf 6936723446222775697420) (lf 1138821)) (node (lf 6510092321) (lf 927827290380402716) (lf 990895279899902012) (lf 6510092321)) (node (lf 1564847) (lf 1116992771199598646) (lf 1564847) (lf 1564847)) (node (lf 1827031) (lf 122609103093796) (lf 1827031) (lf 1827031))) (node (node (lf 13624270987) (lf 3187075) (lf 801722102096216084) (lf 13624270987)) (node (lf 90068884478223274941366282) (lf 92363809095720) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 51132727140427) (lf 131948912148552) (lf 51132727140427) (lf 51132727140427)) (node (lf 140753663541456) (lf 101161445654584) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 7748434236364146507923) (lf 1135001672419213328) (lf 891813885987192868) (lf 7748434236364146507923)) (node (lf 32439284424723) (lf 837764092986343468) (lf 32439284424723) (lf 32439284424723)) (node (lf 131956429430990) (lf 9298276037806919712880) (lf 131956429430990) (lf 131956429430990)) (node (lf 17249050813) (lf 122608835002438) (lf 17249050813) (lf 17249050813))) (node (node (lf 14698373275) (lf 1008919572671741968) (lf 990885384295252010) (lf 14698373275)) (node (lf 136901614297257) (lf 95662612414510) (lf 136901614297257) (lf 136901614297257)) (node (lf 136354475983060) (lf 1004417075508805644) (lf 136354475983060) (lf 136354475983060)) (node (lf 3391773) (lf 74773770305544) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630814725) (lf 3162451) (lf 7453313345080875483148) (lf 4630814725)) (node (lf 30239724199943) (lf 9298167905236374257692) (lf 115455700910148) (lf 30239724199943)) (node (lf 56630151028807) (lf 1135009369000771642) (lf 56630151028807) (lf 56630151028807)) (node (lf 9445746397716005126304) (lf 860285396503117862) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 81000834017453136196747268) (lf 94562496708652) (lf 7305757411287486660628) (lf 81000834017453136196747268)) (node (lf 24741897609229) (lf 927833887450169384) (lf 24741897609229) (lf 24741897609229)) (node (lf 100948774286038799349235726) (lf 1117015860944044104) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13724936103172250435636) (lf 122608163520572) (lf 13724936103172250435636) (lf 13724936103172250435636))) (node (node (lf 14295474325) (lf 4832264208) (lf 115454224400420) (lf 14295474325)) (node (lf 64325524299827) (lf 954857684640268332) (lf 64325524299827) (lf 64325524299827)) (node (lf 981902380739747986) (lf 105012487553032) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 2056431) (lf 1004423677142073424) (lf 2056431) (lf 2056431))) (node (node (lf 103914386186381) (lf 756690504405811228) (lf 7305757431078695960632) (lf 103914386186381)) (node (lf 138001394393259) (lf 8855392014166615818286) (lf 138001394393259) (lf 138001394393259)) (node (lf 9224371956933029675162) (lf 1004396185324437524) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162411) (lf 8117396129536604045320) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9597689991) (lf 3375457) (lf 945832893065232396) (lf 9597689991)) (node (lf 31338833174565) (lf 6715398561528040243240) (lf 945870277937086544) (lf 31338833174565)) (node (lf 57729259987013) (lf 131948912115776) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129453998121) (lf 860288695306485802) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 13892706443) (lf 1008892084880637968) (lf 891794097865015316) (lf 13892706443)) (node (lf 131403384938639) (lf 9298239969427482083368) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781650092566125265038) (lf 1135023662652096588) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 113643749955258445950943288) (lf 122608834625604) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14429905047) (lf 102259682131984) (lf 120954064437284) (lf 14429905047)) (node (lf 31339772796967) (lf 7896134299634698403884) (lf 31339772796967) (lf 31339772796967)) (node (lf 12544200348022960848916) (lf 1004417075240370184) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 8657969217) (lf 120954064461916) (lf 8657969217) (lf 8657969217))) (node (node (lf 8117414157133615890572) (lf 9297933718055750565916) (lf 7674755362948341383224) (lf 8117414157133615890572)) (node (lf 33539064504349) (lf 1135009369000722484) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332555767837) (lf 1004417076045676564) (lf 53332555767837) (lf 53332555767837)) (node (lf 3211577) (lf 8117459179931387346952) (lf 3211577) (lf 3211577)))) (node (node (node (lf 9740205152082650513412) (lf 3441009) (lf 990868890815528972) (lf 9740205152082650513412)) (node (lf 7046897705) (lf 92364077432872) (lf 7046897705) (lf 7046897705)) (node (lf 43435877294091) (lf 1080980466318344256) (lf 43435877294091) (lf 43435877294091)) (node (lf 1957999) (lf 105015306387506) (lf 1957999) (lf 1957999))) (node (node (lf 1812111379) (lf 1080956277062172688) (lf 828755793682972708) (lf 1812111379)) (node (lf 4362444841) (lf 94562832252972) (lf 4362444841) (lf 4362444841)) (node (lf 62128917192781) (lf 9150566958536455831630) (lf 62128917192781) (lf 62128917192781)) (node (lf 16980598971) (lf 12818743364) (lf 16980598971) (lf 16980598971))) (node (node (lf 1515657) (lf 117653516124176) (lf 846770192997908522) (lf 1515657)) (node (lf 9076653869361651826838) (lf 9298167914032467279916) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16577650899) (lf 860280996711710732) (lf 16577650899) (lf 16577650899)) (node (lf 3326211) (lf 6936642379230459625480) (lf 3326211) (lf 3326211))) (node (node (lf 1826977) (lf 837755296893321244) (lf 990895278289092668) (lf 1826977)) (node (lf 103916399599773) (lf 119852807847988) (lf 103916399599773) (lf 103916399599773)) (node (lf 139103322218709) (lf 122606955348004) (lf 139103322218709) (lf 139103322218709)) (node (lf 3195205) (lf 7674512144379207122956) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204363) (lf 3457357) (lf 6789167508031340363788) (lf 1204363)) (node (lf 303139) (lf 1008892084881031196) (lf 990900775847247940) (lf 303139)) (node (lf 581699) (lf 1116992771199664182) (lf 581699) (lf 581699)) (node (lf 70925010313249) (lf 115461539381284) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 1155085) (lf 3416479) (lf 801722104512135188) (lf 1155085)) (node (lf 102815948431499) (lf 981877083783823400) (lf 102815948431499) (lf 102815948431499)) (node (lf 51132458688525) (lf 1080977167783411784) (lf 51132458688525) (lf 51132458688525)) (node (lf 8255332403) (lf 1004411580903374904) (lf 8255332403) (lf 8255332403))) (node (node (lf 29139004465157) (lf 95661806960656) (lf 101162854842404) (lf 29139004465157)) (node (lf 102816619585683) (lf 94562832351276) (lf 102816619585683) (lf 102816619585683)) (node (lf 63227757764691) (lf 14965833791) (lf 63227757764691) (lf 63227757764691)) (node (lf 1056887) (lf 1004418179181199434) (lf 1056887) (lf 1056887))) (node (node (lf 33537050976269) (lf 1117009263874179088) (lf 7674674294856513683506) (lf 33537050976269)) (node (lf 1531963) (lf 981880382318706734) (lf 1531963) (lf 1531963)) (node (lf 67626206978123) (lf 105012756545548) (lf 67626206978123) (lf 67626206978123)) (node (lf 3440927) (lf 7674593206973476683784) (lf 3440927) (lf 3440927)))) (node (node (node (lf 81373256810629) (lf 3424597) (lf 828739304229896204) (lf 81373256810629)) (node (lf 88859811084653856798556166) (lf 6715389554328785485864) (lf 7785480260) (lf 88859811084653856798556166)) (node (lf 47834057990151) (lf 1135009369000837178) (lf 47834057990151) (lf 47834057990151)) (node (lf 876579) (lf 105014501081126) (lf 876579) (lf 876579))) (node (node (lf 85771370446980) (lf 1080958476085461027) (lf 8117414150532183326740) (lf 85771370446980)) (node (lf 33538124849165) (lf 1116985074618302504) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912858300615) (lf 1135043453861691464) (lf 114912858300615) (lf 114912858300615)) (node (lf 8121147479) (lf 936852082962071612) (lf 8121147479) (lf 8121147479))) (node (node (lf 5838659603) (lf 123151745187856) (lf 936857579513495588) (lf 5838659603)) (node (lf 33538930286629) (lf 1080958476085690412) (lf 33538930286629) (lf 33538930286629)) (node (lf 1744981) (lf 1004393985495842824) (lf 1744981) (lf 1744981)) (node (lf 2023647) (lf 114356994695248) (lf 2023647) (lf 2023647))) (node (node (lf 103914654638221) (lf 774704901304713244) (lf 846777892800528440) (lf 103914654638221)) (node (lf 138001260109979) (lf 9298239972726016966702) (lf 138001260109979) (lf 138001260109979)) (node (lf 53332555817045) (lf 1004403881905946644) (lf 53332555817045) (lf 53332555817045)) (node (lf 3211569) (lf 7674692286165279014920) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11208351879) (lf 3490145) (lf 7453376395475658784780) (lf 11208351879)) (node (lf 2751782921) (lf 783718699239850024) (lf 990907374527807570) (lf 2751782921)) (node (lf 57729259986953) (lf 116553870311488) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282196222757367775272) (lf 122606955561002) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 927837190347636870) (lf 774711497837576208) (lf 8117513229723985657876) (lf 927837190347636870)) (node (lf 1071961176664227982) (lf 783720897457799212) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53331750412365) (lf 1008926169741606988) (lf 53331750412365) (lf 53331750412365)) (node (lf 13872528070710125199416) (lf 114354578554943) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 12416376969) (lf 5100797968) (lf 828753597881057318) (lf 12416376969)) (node (lf 93696104730988573316399126) (lf 9150512896649229615148) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14295916693) (lf 105012488110088) (lf 14295916693) (lf 14295916693)) (node (lf 17249050849) (lf 14966227048) (lf 17249050849) (lf 17249050849))) (node (node (lf 778273) (lf 8855220867485170778140) (lf 936849884542795832) (lf 778273)) (node (lf 35738221977645) (lf 123151745286196) (lf 35738221977645) (lf 35738221977645)) (node (lf 68725718556749) (lf 990896931314827284) (lf 68725718556749) (lf 68725718556749)) (node (lf 3440955) (lf 8117504215927661133832) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11342520453) (lf 3178869) (lf 81368424153108) (lf 11342520453)) (node (lf 101166412513416) (lf 981877083783725096) (lf 101166412513416) (lf 101166412513416)) (node (lf 99740291233317385855918146) (lf 1117010363385823296) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7449960527) (lf 1004411580500721714) (lf 7449960527) (lf 7449960527))) (node (node (lf 3422773267) (lf 94561490010128) (lf 936842186350477348) (lf 3422773267)) (node (lf 7583834157) (lf 963864884029063212) (lf 7583834157) (lf 7583834157)) (node (lf 53331750363153) (lf 8265123246295321624660) (lf 53331750363153) (lf 53331750363153)) (node (lf 68727732084829) (lf 1004413780866187334) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 3959660571) (lf 136347495497744) (lf 8117414162626811232298) (lf 3959660571)) (node (lf 31339772813353) (lf 819750793317351470) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804116164807) (lf 860288693293219852) (lf 135804116164807) (lf 135804116164807)) (node (lf 3293449) (lf 7748299118475156291592) (lf 3293449) (lf 3293449))) (node (node (lf 1826971) (lf 9297996768450533867548) (lf 8117459208518689669180) (lf 1826971)) (node (lf 103916332482716) (lf 1080977167783411764) (lf 103916332482716) (lf 103916332482716)) (node (lf 1008927827197329564) (lf 101161445556260) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3342661) (lf 765688905285795852) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 286725) (lf 3342663) (lf 891789696731217932) (lf 286725)) (node (lf 1826959) (lf 1116978477548437532) (lf 909830486607085628) (lf 1826959)) (node (lf 1564735) (lf 1117024657037197364) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 6375899172) (lf 1826911) (lf 1826911))) (node (node (lf 5033385995) (lf 3375481) (lf 81370840072212) (lf 5033385995)) (node (lf 12349415560) (lf 819747495990444072) (lf 12349415560) (lf 12349415560)) (node (lf 120410416439435) (lf 1135039055815114816) (lf 120410416439435) (lf 120410416439435)) (node (lf 131957436039342) (lf 105015306682418) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 12013707411) (lf 94563100622864) (lf 97861098684452) (lf 12013707411)) (node (lf 7583834129) (lf 1135001672419278892) (lf 7583834129) (lf 7583834129)) (node (lf 101553901283135817486237712) (lf 9298167936022699835476) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 114852675792889672658288700) (lf 990900776048754758) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10537361547) (lf 119852807847952) (lf 93466273546282) (lf 10537361547)) (node (lf 35737953542185) (lf 1008901980485484590) (lf 35737953542185) (lf 35737953542185)) (node (lf 16711950551) (lf 76972189843468) (lf 16711950551) (lf 16711950551)) (node (lf 3457297) (lf 801715503818375176) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2483101701) (lf 3457359) (lf 765688909446594572) (lf 2483101701)) (node (lf 88253503491431971867082756) (lf 8265096193911231774748) (lf 111057654333508) (lf 88253503491431971867082756)) (node (lf 11953868503918762827842) (lf 8855401025763917086774) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 12987084341976450596896) (lf 122610311200804) (lf 12987084341976450596896) (lf 12987084341976450596896))) (node (node (lf 24740957921293) (lf 3383707) (lf 7453313349478921994260) (lf 24740957921293)) (node (lf 102266125508746) (lf 92364077596712) (lf 102266125508746) (lf 102266125508746)) (node (lf 12249052440094493458500) (lf 1135023662652096584) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 68727597867061) (lf 105015709335608) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10182981059645553156114) (lf 963865983540641808) (lf 945859281344233508) (lf 10182981059645553156114)) (node (lf 102266796662930) (lf 981879282807078956) (lf 102266796662930) (lf 102266796662930)) (node (lf 102158438020456222141603906) (lf 122609640030271) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 115457138689183988937637950) (lf 122609103339594) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85837127663781805736280084) (lf 1117015860944044048) (lf 891810590539431986) (lf 85837127663781805736280084)) (node (lf 94905178124558541550665754) (lf 95662612480046) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138003542139083) (lf 122604942688268) (lf 138003542139083) (lf 138003542139083)) (node (lf 3227941) (lf 765686710423339016) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4764803079) (lf 3490135) (lf 7748479264659274694668) (lf 4764803079)) (node (lf 819750800968704134) (lf 7822194198753371848744) (lf 990900776652734534) (lf 819750800968704134)) (node (lf 98531217821735768159698950) (lf 9298113878533520130106) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047274535) (lf 1004423674323501094) (lf 7047274535) (lf 7047274535))) (node (node (lf 1171471) (lf 774704900767711248) (lf 936830091722784788) (lf 1171471)) (node (lf 103365704237196) (lf 9298113868637915480104) (lf 103365704237196) (lf 103365704237196)) (node (lf 131405532717255) (lf 1080977167783411788) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577650871) (lf 103361073111100) (lf 16577650871) (lf 16577650871))) (node (node (lf 1237127) (lf 100060390408208) (lf 111057654333476) (lf 1237127)) (node (lf 64325255864341) (lf 963864884029259820) (lf 64325255864341) (lf 64325255864341)) (node (lf 46734814781461) (lf 74773166587912) (lf 46734814781461) (lf 46734814781461)) (node (lf 8658067577) (lf 115461539659858) (lf 8658067577) (lf 8658067577))) (node (node (lf 121508719730837) (lf 774704902915325980) (lf 990893079265837112) (lf 121508719730837)) (node (lf 9224227823600260169882) (lf 954863182198259764) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718605909) (lf 122605479165972) (lf 68725718605909) (lf 68725718605909)) (node (lf 3326259) (lf 891787497708224520) (lf 3326259) (lf 3326259)))) (node (node (node (lf 7305658333200028598407) (lf 3309923) (lf 8117477196528920117260) (lf 7305658333200028598407)) (node (lf 3825541157) (lf 8855220874082240544808) (lf 3825541157) (lf 3825541157)) (node (lf 12101532530700077023300) (lf 136347495530560) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 8255266859) (lf 990885382885965866) (lf 8255266859) (lf 8255266859))) (node (node (lf 44531361882121) (lf 92363272028176) (lf 828753594659684388) (lf 44531361882121)) (node (lf 7583686701) (lf 8264925065921484406828) (lf 7583686701) (lf 7583686701)) (node (lf 44535523123217) (lf 1117015860944044108) (lf 44535523123217) (lf 44535523123217)) (node (lf 8389615731) (lf 122609640030276) (lf 8389615731) (lf 8389615731))) (node (node (lf 1319061) (lf 123151745286160) (lf 936839987327434790) (lf 1319061)) (node (lf 135802102669479) (lf 9298113870836938735660) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426781003847) (lf 122604674252808) (lf 65426781003847) (lf 65426781003847)) (node (lf 3187075) (lf 630578719186059272) (lf 3187075) (lf 3187075))) (node (node (lf 516119) (lf 85766202359836) (lf 990893080071340088) (lf 516119)) (node (lf 68723839311901) (lf 116553870278708) (lf 68723839311901) (lf 68723839311901)) (node (lf 105180088500219139439820828) (lf 122605479460884) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3375425) (lf 990866691792273416) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 155659) (lf 3162443) (lf 990868890009763852) (lf 155659)) (node (lf 6509830173) (lf 1080949679992668188) (lf 945859282820808764) (lf 6509830173)) (node (lf 516143) (lf 100060658925622) (lf 516143) (lf 516143)) (node (lf 778319) (lf 122608834625572) (lf 778319) (lf 778319))) (node (node (lf 11476770955) (lf 3473785) (lf 6936741465019331723284) (lf 11476770955)) (node (lf 58827831894059) (lf 837761894499958824) (lf 58827831894059) (lf 58827831894059)) (node (lf 14631395466) (lf 117653516157000) (lf 14631395466) (lf 14631395466)) (node (lf 13577380161132323209296) (lf 122607492825138) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 12013756563) (lf 1008900880973791248) (lf 97864319909924) (lf 12013756563)) (node (lf 11216124835160998084624) (lf 7822239236948668891180) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 15034097870) (lf 9150666042126304673878) (lf 15034097870) (lf 15034097870)) (node (lf 16980599005) (lf 122608834904134) (lf 16980599005) (lf 16980599005))) (node (node (lf 14698111123) (lf 138546787221520) (lf 7748569353144496685098) (lf 14698111123)) (node (lf 11511056563710617616424) (lf 8855256906177794457646) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1843413) (lf 909804096918732812) (lf 1843413) (lf 1843413)) (node (lf 3277077) (lf 891787497707962376) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630618117) (lf 3244369) (lf 6936804511016068513804) (lf 4630618117)) (node (lf 10773132750418740527108) (lf 8265105201110486532124) (lf 114356189265988) (lf 10773132750418740527108)) (node (lf 11953868503918561476612) (lf 954865381221597242) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 123709890896033) (lf 12818743332) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 80999653353768227677749252) (lf 92362466721827) (lf 828743702276407316) (lf 80999653353768227677749252)) (node (lf 4094009387) (lf 1008898681950765096) (lf 4094009387) (lf 4094009387)) (node (lf 1695823) (lf 1080983764853276744) (lf 1695823) (lf 1695823)) (node (lf 13724936103172250681396) (lf 122607895478328) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 10537312403) (lf 1135002771930857488) (lf 108856349327396) (lf 10537312403)) (node (lf 64325255864371) (lf 1135001672419377196) (lf 64325255864371) (lf 64325255864371)) (node (lf 120410953392339) (lf 1004379691844468744) (lf 120410953392339) (lf 120410953392339)) (node (lf 2105567) (lf 945870277333106768) (lf 2105567) (lf 2105567))) (node (node (lf 86322065875085) (lf 6346436651858344083484) (lf 990889782341763122) (lf 86322065875085)) (node (lf 103916399648923) (lf 1080959575597350958) (lf 103916399648923) (lf 103916399648923)) (node (lf 138003407855771) (lf 860278798225293332) (lf 138003407855771) (lf 138003407855771)) (node (lf 3162407) (lf 828737102790721544) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4764917767) (lf 3277149) (lf 891789696731480076) (lf 4764917767)) (node (lf 100067236438150) (lf 9150359772062875484200) (lf 936859780147445834) (lf 100067236438150)) (node (lf 14362927238) (lf 116553870278720) (lf 14362927238) (lf 14362927238)) (node (lf 57731273269289) (lf 91267250511910) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 5301723147) (lf 85766739034128) (lf 81371645640724) (lf 5301723147)) (node (lf 96218744414351) (lf 9150593959243499175976) (lf 96218744414351) (lf 96218744414351)) (node (lf 8781650092566125297862) (lf 1008922871206674508) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 70926621122665) (lf 122608163913788) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14429642899) (lf 1116992771199516688) (lf 990907372917112868) (lf 14429642899)) (node (lf 64324987297813) (lf 1116987273641558060) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327672045589) (lf 909801897895477256) (lf 64327672045589) (lf 64327672045589)) (node (lf 8658034785) (lf 120953259155548) (lf 8658034785) (lf 8658034785))) (node (node (lf 8117414157133615939732) (lf 8264916049926136627228) (lf 8117459206319666413624) (lf 8117414157133615939732)) (node (lf 35738222026781) (lf 102259682132020) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725718605853) (lf 909808494965243924) (lf 68725718605853) (lf 68725718605853)) (node (lf 3424567) (lf 74773770567688) (lf 3424567) (lf 3424567)))) (node (node (node (lf 40134926016521) (lf 3309929) (lf 936825695286984716) (lf 40134926016521)) (node (lf 57728185999397) (lf 837761893560385576) (lf 57728185999397) (lf 57728185999397)) (node (lf 1663051) (lf 963886874261880896) (lf 1663051) (lf 1663051)) (node (lf 16980517037) (lf 93466273767466) (lf 16980517037) (lf 16980517037))) (node (node (lf 82209907356971112272592904) (lf 954855485616750608) (lf 936839987327189028) (lf 82209907356971112272592904)) (node (lf 4362461201) (lf 819749693805723692) (lf 4362461201) (lf 4362461201)) (node (lf 53331750395977) (lf 1135043453861691468) (lf 53331750395977) (lf 53331750395977)) (node (lf 8255266907) (lf 12818645060) (lf 8255266907) (lf 8255266907))) (node (node (lf 12416458889) (lf 5100863504) (lf 936839988938145830) (lf 12416458889)) (node (lf 7010591510958326464662) (lf 8265123224305089069100) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12618104422856248672278) (lf 105012755988492) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3285391) (lf 666607514057605128) (lf 3285391) (lf 3285391))) (node (node (lf 1319063) (lf 1080949679992504348) (lf 909830483788464188) (lf 1319063)) (node (lf 68723570745373) (lf 131948912115764) (lf 68723570745373) (lf 68723570745373)) (node (lf 123709890977949) (lf 105014500835364) (lf 123709890977949) (lf 123709890977949)) (node (lf 3522881) (lf 6789068428839538032652) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204357) (lf 3293515) (lf 747674508521160716) (lf 1204357)) (node (lf 1319069) (lf 954848888547278876) (lf 103361878491196) (lf 1319069)) (node (lf 4362575929) (lf 100060658991158) (lf 4362575929) (lf 4362575929)) (node (lf 1827023) (lf 114362027737124) (lf 1827023) (lf 1827023))) (node (node (lf 11476885643) (lf 3219847) (lf 7305712375291212873748) (lf 11476885643)) (node (lf 90068884532266470469812234) (lf 92364077531176) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 44535388921869) (lf 136347495530568) (lf 44535388921869) (lf 44535388921869)) (node (lf 7852679251) (lf 122607895085112) (lf 7852679251) (lf 7852679251))) (node (node (lf 1220629) (lf 95661001654288) (lf 936849882931986468) (lf 1220629)) (node (lf 63225878470707) (lf 837764093523214380) (lf 63225878470707) (lf 63225878470707)) (node (lf 16107962577) (lf 122605479125012) (lf 16107962577) (lf 16107962577)) (node (lf 16980353213) (lf 936859779543466058) (lf 16980353213) (lf 16980353213))) (node (node (lf 1286173) (lf 1080977167783411728) (lf 6936804531906789441586) (lf 1286173)) (node (lf 16711622839) (lf 927837185984954414) (lf 16711622839) (lf 16711622839)) (node (lf 1794139) (lf 945832893937762316) (lf 1794139) (lf 1794139)) (node (lf 3490077) (lf 74774575611912) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9463472261) (lf 3277139) (lf 7674674273965792755724) (lf 9463472261)) (node (lf 56628540203047) (lf 9298239962830412316700) (lf 115456506216516) (lf 56628540203047)) (node (lf 43435608825863) (lf 102259682246714) (lf 43435608825863) (lf 43435608825863)) (node (lf 876647) (lf 1004400584578973734) (lf 876647) (lf 876647))) (node (node (lf 95118293049483) (lf 94562295316515) (lf 7453331363877431509012) (lf 95118293049483)) (node (lf 4094009381) (lf 954855485617045544) (lf 4094009381) (lf 4094009381)) (node (lf 100949364644900102929465358) (lf 1135030259721961544) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2023543) (lf 891816086688284732) (lf 2023543) (lf 2023543))) (node (node (lf 14295408773) (lf 5100699664) (lf 120952453627940) (lf 14295408773)) (node (lf 29140480991253) (lf 963864884029227052) (lf 29140480991253) (lf 29140480991253)) (node (lf 117661972979858) (lf 74773166325768) (lf 117661972979858) (lf 117661972979858)) (node (lf 2056415) (lf 114362027933776) (lf 2056415) (lf 2056415))) (node (node (lf 121506572230797) (lf 8855193845887406506012) (lf 7674692312553558081592) (lf 121506572230797)) (node (lf 138001394393243) (lf 8855401021365870575662) (lf 138001394393243) (lf 138001394393243)) (node (lf 9224371956933029609626) (lf 860285395295158292) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195179) (lf 828737105206640648) (lf 3195179) (lf 3195179)))) (node (node (node (lf 10134560903) (lf 3408225) (lf 990868890010025996) (lf 10134560903)) (node (lf 22542605918217) (lf 6862972514117985091624) (lf 990906274210873424) (lf 22542605918217)) (node (lf 40136939708425) (lf 136347495497792) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500509225) (lf 860290894329774122) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 11745222791) (lf 1080949679992307728) (lf 909808496374530068) (lf 11745222791)) (node (lf 855780147877691534) (lf 9298275998224501112872) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8781650092016033906830) (lf 981902372551442508) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13872528070710259515448) (lf 111063492804676) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10134659209) (lf 954865381221548048) (lf 7785480228) (lf 10134659209)) (node (lf 93696104730989123407855654) (lf 8043708252224643252268) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12544308438262509879316) (lf 1004418174752014344) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8657838145) (lf 122610311397468) (lf 8657838145) (lf 8657838145))) (node (node (lf 270363) (lf 6862972507520915324956) (lf 8117477220718175928376) (lf 270363)) (node (lf 68723570860085) (lf 4832362548) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725987057741) (lf 945860935041040404) (lf 68725987057741) (lf 68725987057741)) (node (lf 3277113) (lf 891787499989942280) (lf 3277113) (lf 3277113)))) (node (node (node (lf 9740205152083120300038) (lf 3457393) (lf 801722100888141844) (lf 9740205152083120300038)) (node (lf 7046766601) (lf 927833887449972776) (lf 7046766601) (lf 7046766601)) (node (lf 58829979623499) (lf 1117009263874179136) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584211051) (lf 97862910771250) (lf 7584211051) (lf 7584211051))) (node (node (lf 3422724115) (lf 1116985074618007568) (lf 846770192460890148) (lf 3422724115)) (node (lf 3020234769) (lf 94563100688428) (lf 3020234769) (lf 3020234769)) (node (lf 53331750395921) (lf 8855446074954330406990) (lf 53331750395921) (lf 53331750395921)) (node (lf 16846119099) (lf 7785406532) (lf 16846119099) (lf 16846119099))) (node (node (lf 828750302433935496) (lf 119852807815184) (lf 7305757423382114566186) (lf 828750302433935496)) (node (lf 9076653868811560468630) (lf 9150666019036560490540) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14430134423) (lf 860285394758287372) (lf 14430134423) (lf 14430134423)) (node (lf 3457287) (lf 666607516205088776) (lf 3457287) (lf 3457287))) (node (node (lf 1269911) (lf 837755297430192156) (lf 103361072889916) (lf 1269911)) (node (lf 139100906021037) (lf 123151745384500) (lf 139100906021037) (lf 139100906021037)) (node (lf 139103322218653) (lf 105015306240036) (lf 139103322218653) (lf 139103322218653)) (node (lf 3227973) (lf 7748299120674179547148) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 80273610948740) (lf 3490125) (lf 6936741460621285212172) (lf 80273610948740)) (node (lf 319523) (lf 1080949679992700956) (lf 108858631045188) (lf 319523)) (node (lf 614467) (lf 1008906378532192310) (lf 614467) (lf 614467)) (node (lf 12987084341976450695248) (lf 115455096930340) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 15944059559947) (lf 3473789) (lf 801722105317441556) (lf 15944059559947)) (node (lf 102816082649227) (lf 1008898681950699560) (lf 102816082649227) (lf 102816082649227)) (node (lf 51132727140421) (lf 981901273039798344) (lf 51132727140421) (lf 51132727140421)) (node (lf 7718199347) (lf 909828286174543928) (lf 7718199347) (lf 7718199347))) (node (node (lf 46731190509573) (lf 95662343831568) (lf 103358656905252) (lf 46731190509573)) (node (lf 102266796662930) (lf 94563100786732) (lf 102266796662930) (lf 102266796662930)) (node (lf 47834460741651) (lf 12818571332) (lf 47834460741651) (lf 47834460741651)) (node (lf 1056879) (lf 990902975072010314) (lf 1056879) (lf 1056879))) (node (node (lf 51129237020685) (lf 1135023662652096528) (lf 828760195756130354) (lf 51129237020685)) (node (lf 33539064487979) (lf 1008901980485582894) (lf 33539064487979) (lf 33539064487979)) (node (lf 104576584825608357357961242) (lf 76972794044428) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3490079) (lf 747672311913824264) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1105927) (lf 3359063) (lf 828739305035202572) (lf 1105927)) (node (lf 100617059377319) (lf 6862963506918730334248) (lf 7674755370644922777670) (lf 100617059377319)) (node (lf 98531217821735768226848834) (lf 1008908577555447866) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13060808272824844697634) (lf 122606687125542) (lf 13060808272824844697634) (lf 13060808272824844697634))) (node (node (lf 94567463469188) (lf 1080958476085649452) (lf 846758100785922068) (lf 94567463469188)) (node (lf 103915460059277) (lf 9150512894450206359592) (lf 103915460059277) (lf 103915460059277)) (node (lf 131405666967755) (lf 954876376337989708) (lf 131405666967755) (lf 131405666967755)) (node (lf 8121147447) (lf 945859282216828988) (lf 8121147447) (lf 8121147447))) (node (node (lf 3691175943) (lf 131948911951888) (lf 108858631045156) (lf 3691175943)) (node (lf 33538930286613) (lf 1116987273641525292) (lf 33538930286613) (lf 33538930286613)) (node (lf 51132995625029) (lf 860288693024784392) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023615) (lf 990907373118521426) (lf 2023615) (lf 2023615))) (node (node (lf 121506840682637) (lf 6715389547731715719196) (lf 891813885987291192) (lf 121506840682637)) (node (lf 7010609527555859234970) (lf 9298276001523035996206) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 53332555817037) (lf 860290892853379092) (lf 53332555817037) (lf 53332555817037)) (node (lf 3244337) (lf 7748479262460251439112) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13355835527) (lf 3514795) (lf 7674737324360576057356) (lf 13355835527)) (node (lf 7046766631) (lf 7600842277067709333544) (lf 115456506396754) (lf 7046766631)) (node (lf 57729796874309) (lf 117653516156992) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282196226605859799080) (lf 891806191083634730) (lf 13282196226605859799080) (lf 13282196226605859799080))) (node (node (lf 9346855575561) (lf 783718697226534928) (lf 945837293393559572) (lf 9346855575561)) (node (lf 8781505959233624260750) (lf 783720897994670124) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843434573) (lf 1080983764853276748) (lf 62127843434573) (lf 62127843434573)) (node (lf 16712130745) (lf 114362027737156) (lf 16712130745) (lf 16712130745))) (node (node (lf 1237129) (lf 113254932676624) (lf 846767993974652966) (lf 1237129)) (node (lf 101717107957927) (lf 9298086849239174463532) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510330785941) (lf 74773770788872) (lf 121510330785941) (lf 121510330785941)) (node (lf 17249018097) (lf 5460866824533992112136) (lf 17249018097) (lf 17249018097))) (node (node (lf 221207) (lf 9150368772665060474908) (lf 936849885348102200) (lf 221207)) (node (lf 35738221977629) (lf 131948912050228) (lf 35738221977629) (lf 35738221977629)) (node (lf 51132995575837) (lf 990873288258060308) (lf 51132995575837) (lf 51132995575837)) (node (lf 3506491) (lf 936823496263729160) (lf 3506491) (lf 3506491)))) (node (node (node (lf 92368171745412) (lf 3195253) (lf 891794094777729044) (lf 92368171745412)) (node (lf 12349415590) (lf 1008898681950601256) (lf 12349415590) (lf 12349415590)) (node (lf 99739700883462732043010058) (lf 1117012562409111616) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449731119) (lf 1004413779524010034) (lf 7449731119) (lf 7449731119))) (node (node (lf 5570256915) (lf 819749693805658128) (lf 93465468026916) (lf 5570256915)) (node (lf 7583670289) (lf 981879282806980652) (lf 7583670289) (lf 7583670289)) (node (lf 62127843385361) (lf 8855419056655101018196) (lf 62127843385361) (lf 62127843385361)) (node (lf 70926889558109) (lf 936857580520210502) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 6107144219) (lf 138546787188752) (lf 846770195413827626) (lf 6107144219)) (node (lf 66524279136309) (lf 837765192095268910) (lf 66524279136309) (lf 66524279136309)) (node (lf 9076798001593970114710) (lf 828739303625916428) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326217) (lf 666607518621007880) (lf 3326217) (lf 3326217))) (node (node (lf 1237135) (lf 85766739329052) (lf 891816087292264508) (lf 1237135)) (node (lf 138551150198956) (lf 1080980466318344244) (lf 138551150198956) (lf 138551150198956)) (node (lf 9298167940976811344028) (lf 122607894986788) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3162439) (lf 801717702841630732) (lf 3162439) (lf 3162439)))))))
set_option maxRecDepth 524288 in
private def p30233 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d9644a8764906b225441a4727915a1c9a433c8ab0e4d2196454872690c7229439346a190f61a8231fc8650c7d1e86431863e8f3f21a431f479d90ce18fa0f5c79f03d51e6e3d081ea8eef1e740f547758f3607aa029c77700a500463ba80108ee31dc4008476d8eda00423b4c76900211d963b280108757102c1d543a388160e8a1d3c40b074d0ea620583a88b3f182c2cf456b8c1a15aa2b7c60d0add15b6306856c8ae318342b844b58c1e12d225dc60f097512e630784b888ff107c23f4483883e120a23ec41f08f914b6210852ca6a71824311461f8c12187a310c6090c414cd63099334a65f085499748378c2620da983c411260d4b7610992dca5d719a4975529b88364a6a9a8c05b08994b0e20592c2a57b107495e528d882a4a32940c5f325010b6620a82d885bf105416f44d78c2e135a2d8c6130b61134630b84d0899f185c26744d58c2e13521b8c41306e10dd6209837486ef104c1bb43c788220f1a1e0c41107810efe20883be8aff18542bf436f88260dba1b9c41306e516e630985b88b6b184c2da45b38c2616ca2dbc6130b6d18d63088634a6630e5c998529f88264a7a9a7c6830d294d360d88208a69700cc2165349a5c610b29a3c0f926414d163e8884790be211a3e7c88d0f9d4d0e02e8208a68306240e5533f8d624cf621687fb11054cee07b9320a6731e44441533780ba4ccc1255335832620da16ac74505aa0822228c06508a14cce06b80d3003d10b620d842ca663104c362814906e54cbe30487570c454cb617b82f912d14cae10683cf02fa069a919c54924651e663f88798a653060c378851b0b3d4c16982913520fa150c89b46278c12189a993c6150c221652992c41302920dba991c85911172234445525da1c648ec2a3925ca643106c019812925c610b298fc187016e072a98ecded1e96151c77c5211a18248442a391f8a637044c29b5319a08e3fc42a39040878710441e141ed83da07dc0bb47b98fca1ee298bd30d262b085c0fb81cea627042429c53118c261854299530f85320f0218cc22306314c3610b8176a6170bcc5d15309821214da983c6f507854c1698290830a7e4212982c54d0a8e453a981c645008e197403a930190de1df6429877ca5ff05241ba5229a44248a42589230878b10441e252fd88221bd41e252fb8312074297cc09b054d4bde2fb8516a5eb1d1c353870685bb105416e42938442020c1494429883610a2979c22101060a5a978c96f1416029c59852ef88c610b2976c4a30942125c91252eb8442022414b47fb90a61fea974c0f900620d3c2a4929725cf4a3c094479190a61e42972c41b094a067c94d92bf25c71ff43c9c7e50f253f8e7f18fe90a8a3f32970c121034d4b7e3a58418a5bb18243a985010c4949a605b926900ba007a96dc7b50f454b6630b861508a14b5e0448294a5ab0a6c24747c1912a1f02176c2ed06062472969c1130a750d662068358a5a31dec3fa52cf805210aa966c0910915053e30a814f003e061410447bb914e1eea965c8570f2b22743ca40c58b862d22060c0c1002a0312964c0910919134e30b80db09a54b1e048848ea58b1fb442ec85f10b94b0e3788183074d4b0630984110dee1d120eac1130645074e0e981ed03a94afe19d855101ee04aa95ec64900a2111295dc257257308ac95bc073256b1e943bdc8970ef54ace0238074a5631bd43a252af8392030a956c27104554aae3b387f2a5531c5c33952a784d60ab411552a5843a0d2c159822ea54702ec0d781bb04114a861d98208a53f1b1c0aa8372901f203c44a87f2a53b058c0ab8208a53700cc2a8842ea533152407c812aa52f0d3c1175295841e07ac311879b114e2152949c4210d2e03e4296529182564a3e3d4878f90e21e3a946c68305b920de37985b4820b026c2464103820a040c10447af906e1eba269c68509a50b6e20a82daa517185c34284d6a4d306bc0dd80b70412040c05e801f035e06ec93452898c2e134a402c85310091ffe44a880e8ecf1d9c3ff4007800e0004323823c90db1ffc41bc89510d5207643c881c8f6b22543da4801829608223b7c76f106d002600480010c8a110a3b5c76b10d91f163b787c48f871dac40047b18f62225c3e14817912e1ec216bc41505ad1dce3b98816a50f22543d752858212157409c478790b6054e43c8786829f053c0a9801e829b05440a6801ea507051c0a2801ea5031bcc0c585b4982b01941264a8b820e0c8a542ca8507120dec1c38a8a950b2a1460a837d15452a161bf838b1509475e94091c70936475a940c49d094a470293ec1870316123a93bc1f103f20742937c54b0a7e4792115c21d0455468693c927d24ed0ca693791a106520cf488551a1a3420cac892502ba056400c19c904ca4fb49f4896832b234549e693c834106520cf4887527f8e621ca40c483c2a4fb0cbc1a29104a4ef49dc93cd279066a0d2c8815279a23a0cc48cf491b85e20c1c48d5277a222465c19c91bca4e349dc938927924f7324c280896ea4f313ec2728cc4a4ef49dc672898b09fa325293bd27324eb32cc27b897aa4e713bc27984db132949c627884f509be326a937d19d222e0cc48db526d8e621cbc935c05d24d30184104526785e20c1c4965265807604e27afd2651ebe008c0138fec9ebf49947b7802d1ebd4996012802b00623d82931c2150831) (ReplayFast.packedGroup 6 0x2f5c1e88bcca8a30f5c1f08c2aa89f0f440a186c106260dec1ac8881289b1f2c3f3544ba70208aaa24c6bf06260dfc1ab5447a152477c1a79116a88b0e2435391dea88718a428753d7803e4ccc9eb54418062089aa1fc0a9041606a29f9c6bd0da54eae06893aa907f084c06693f30c4d1c7e0668845107e209c42a84b90e3e50baa1ec02704da0d14a1dc075256a08b2a1cc045005201d49688428a86f065437b85b4a7d71d249f554358dda0e9aa19c3f725f950c63ab942ea4db1cb493682dca85f084c27e8626a85b1b040a1835aa857176c0d447dd8f9e1f72451c5e3114550a695f870c91470f6c4515427a84e09dc134911aa84f3edc1358f88a84b1af4088889110ba211c31381d90add508e0aa857e82231af436b410d8222043410454218a621802a0fc65508d550762eb85d90b7e28caa0dc1d125f6061c15354198bae17642e88a2a99f3004c00c80c2933333e44d384dd133133e627b84e119f1505e2088189041150562f78634a82706241e254118e521a52a07c96b09d631b2a06c68501b613529f0c14327c1502e9f691a0a8131f6c3f45407811e0a929d9c3f92765501626e84f709de25c2983c189260d253e1bd894ea80705fc2e492e0a76f06249db52d58d0a4ba406d82dd25aa090422784d6a803050c36081eb0fa20d6209bc0d7048a0b72098c131026e007a05dc03701754ffe162935ea7fb04d40e753fb8a224f8e34293e2a7f30b049fbd2e90a214fd63758708a7e712dc9f8c82710b54fbe18992c2a7d3050c9f453ed820e0c7a9f5d353257e1c1a9f4c60d08161b0418983590fa61c9a5d9c0cd01962eca9f3c53b0ac54f9699982dca7c7036c16e53e18d820d6297cc4d325f24ba29c5d38b104920ae3cd882aa7bf063c10453dd8e561cb49ea53db8f3206a29ecc7970fbd228e0be86ed114606a29ebc29b05b54f4e11f82d905ae1cec9e953d5847e0b749e9c1ff06e94f4614c92e981b64ba29e7c7850ff94f363b587f4a04b086481253cb8072015c00f53c9a57e4d4a9e3c18b0bde07429e2c84d10ad4f0e3cb87eca7834e0421653678eba4d9a9dfc21703954ef63b18694a7771cd49b753b9829615fa9dbc29925f94e560be9394a76b06140c3801ea72b0f6c9ca4823909a208a9d9c18925f94ec609781cea75f1bb41e88708a75b11c49d5c67f096d4ea632e93a78ed61e929ccc18927314e9601780b4a7470a649b781f925f94e8642c880b08d54e7e16180c0a73b176c3a48480a7370a64394872d078a07e49b7539985324dbc9cbc73507894e5637683a8a04b1d8c31a4c0785724092582c2150eae189a400c61510012506582894097c321c43f44b0597c20bec6038b04a727203442d5391826604bc00f538f847e0dd40ff928ca71b21949c5c8430ae14e26450885d0c3d4e1e15382d6a70b05f40d4879510ae18829c1c22d27031eb43fe537f83fe05da9bec6f108e216820a6c14d06e94dee06884b8a6f3086c31a53778dee16e29bac43326e71b040a18570a6e305241b94c078cda301a9b7c29905b5301e6038be1060e25029b6c1950b6d228e38487998f32228a9b5c0c704114da602c824aa5774aec3f45367843217dc31a5365831616da9b1c54924554d8637585a0a6bf085c09a81cca6bb065437b85b6a6b71fb442e8626a6b34b1424053578122030a9aac1a925961202996c679086612e2994c15b04114c3e3768708a607015c03f52ff82fe1bac28d859ea5df1a0c16d52e98d0a0b6a972c76f0ff14b7e375859ea5af126c89952cf90b2210c2b752bf90e2215a95dc8710e114a8e06a82088f731ee43cf405780aa015c104529783d6219a94ac7490bb64d4a934c68305b1498e0898324915b004c00d8138915700ec93442d5882a0b52454c03b2545229e3049294914b104c97f489d88ba4c0a44dc0272575188e3a78622912f0bd499648958c164ca2446c02925dd221620a930e85db0c14176488188124b7a43dc21d25d121e620d92ce90bf00cc97248538cd24b5a414c031252d189601992be844f0874113429784420a5a14ac2210529121620f848489031824312443f883a10fa222c41d08890d6e206835a8477087c11d423d843e08f211cc21f0471103e20f848086bb10341ae4357881a0d5a1d2c40b07490b3620782cc845b08741164229843a08a2117c21d045d0c6e111831a8fe31024931441988121062215c41b0855109e20d8426885f106c217452b884214aa220c41d0881110e20e8442888f107422345278842149a294c4210a51168630585a0896f183c25b479b8fe21e6a3f7c7f10fdd1f863f887e08fa71fc43e941eb90be07aa3cbc85f0f2d207e42f881e8fcb217c414478990be1e22008c7e500211eb63f287ac8f0b1f943c2477f8fca1dfa3e3c7e50f8d1dc642987709063214c418478390a61e0a029c87900a521de43c8876904f21e4413480d90f22032350c88d0d4120f6446883c8f9322343e44843911a210a405c88d101521c644e889a909b2274426483b913a20ea40dc89d10351f6e44e87da90c7229c4314775914e1dd2425c8a7109520fe453883e9043229c41047d9914e1f623e5c8a70f9521a64388880909f21c442747e390e21f8a3ebc8710fad20be442882e9027221440947bf910a1efa3c0c8850f0120b644b882c8fab225c3ea47bd912e1ef23d0c8950f41)) (q (ReplayFast.packedGroup 6 0x224c6fbcdb70aa23a2a449c8931ade1544a634da98f561e440914d6fa96236ca449c331073e10445e7842317990c663f78892838751646fb8d6f03860c646d48e0106661abc2088415296237cc5bec39f16f90c66a2c831902da37ea5bec2cb16fd1f1e18d87c70f3d070ea2c8df71c0a0c646fd8d6f08222df46d481c317830b141fe4b7d9ade2df407b8e11110638bc34c833b1c3a2f02708c7911c5e10443128e1d032e0ff25e0c03308221acc37d8403032e07240958e230f1e1fe4216842f093e126470b8e11012238a42468455178138761628d6e978312f47054b7d9782387429e8b7d1c46072471785511b5204249324bc18a8e05b46d44b7d8a9a36a401d8b7c93c710442098bc117860f3c4f14b7d83864a1218ccdf7297a1abc1aa8413082a2f0c5be82ef126108ee11d86390631536e1658b7ca9b312f4a2154d7a50e08f2a6ac1970259534e00c80bea9a3094c35754cfa5ca14aaa66c4611e150a3e208841327d908de11b828f0f41532e129822ca9931b443584dbb806a1abc12c822d0f5221a435886d102ea36eaa63d4b11cd9531625e8510a963104420a94b0a987166424154c18c8a1164a5ac68d0cb5528e2c985149a5734ac01480231b0934ae6a2802f1a55518e17282fb1741515e1c1894ca87b191432d53cf8822105473d533b882e2bca975c629039d4b3e0e280bc9e6f020c0428e5929523b5a788c34504593c2e014842d25a201ca73dc2a9058d39c620b89328f7319a43dc92ea9abb528c437489d91fa2b641778af28d5f1abc44e4d4b882a2e0e51c82ef14811cfe18382f317311cc61c08c248d5f39c43578e052922382c714845528b237dc717873f12821b446fd816d0e611cfea2c8df71c5e52447058e2908aa518c398cd3f1b511abe73894910e621cfc3578f0b1da23c4420d803517061b8ca608d4b04e208b43d587fb111a15440b68dc897075244a2c8e7b12821b4474c94c102da352c6e484631a7d1abea2c8413082a4f3c5c18f591d0e1abc79b8251048e515c1cd803f1aba3a9c22b943c9e6f00d411687ab0f221df43fd8f3708ae35740b58de30aa203dc0944f37885a15446f1816b25663572357cb831eb251647438699006a1cc439f86cb0dc653046ae804708ae4b3c128822d0f561ea43be87fb10d201cc21686af01da039429e854b0aa21bec79b8d9d1e9a378c0e28e34a59f3d64a338de31a7f154499d4b8388aa2e0ca608d3f0d96529413892cea94b00d4a5a822ca59f104c2c9858b0b2205b45eb8bc517da2fa45f38d310d82050c9674d3f88aa00d4209839b04a208b43d5877d0ff610b49598d630aa252925c1c4550c8a00d4398873f0dc625045c18d3f008e50ea69fcd630da234fa5c1c03528ae094411687a50ed6196c344841517062f5a9e7c7310e7e3bbc77a93cf1a8a530474994bf8dc652ee3688940a87709c4a1d54a582da34c29e7c271004e1174023943a9ce3516473894bb1de939c6a2c94911ce238a47058df708aa52f46fd94c11a6a00a40238e2f06760cd46d48e0128ce09449e787171c46152ca52842ca79f104420083ff032e071c0e182ab0582388c6b78df30a9612949e7842ca97b0cbc71753cfa79e38e2738ce71297a0cdc19594bea98309eca2b54bf9bd205b475654bda8b23a2a738c03528b2524419c834f068a39c473d8e871b6e1154a338251297a1eac3d287fb0ed610b43549472a97b08ac95382ab1bde394aa33c41328cd52ee70294b9867239d2a5bd3a70cb152d63d2876b28e552ce9e0822ca963023c15454af810602caa56c6290a2d528e02394a2a957117402394a4a953104420a94a781360aa2a52c7fd0efe01d2a4bd4970455528e3be8074a9430c1c1798b94a93f1d94a4ec7a30459526e4ae892105e2262aa4cd3a90459525e95a8074a92b4ad4115549381ee0cdca3547718ee21eaa64dd40524e6326c2708978a923104c20a948f80ca093aa46c019049d522e00c80bca91302143d587830169521e25e8104887f191421f54858b464b1aa41c5732903016c227547f832e1bec201547d8f5221a435754778c5217f2a2fc113064d516e1138daf016539364b582e517453926208841528ed37be20884150545227644e8dee9c7b070c1fe4b8997be0bbc5c44bd5879e2f5271cc083016938d631486049b5f1e043d3489da8b238d4a2d889c9a77517c116489d9c7222741288e491c7a00d411687ab0ff636bc23181751a7536be2168e4d0aa205b46d7547b838a49929a2d345285951e64f389e507a227c2a3bc08f054151d622e8645008e111271cce391c7951c6018946a9c7322741288035045a1eac3c894711b5e38e409485511c9951ce22a86450cb951c644e946f82d609f2a36c57326112e0e5c182f117dd51ae973822ca8d308bca2fc6b128bb21a43d4489d9bde517c209889d178629b420a945ca8cf518c1cd545d85d22df271cc411082603c407b831f1c692276a3383791bde38e4365945d02da05d42c58daf1c9234ec0188271113a29ec3608143285a4d142b854679c721cc439f86e2a59f15342a392cf265d519652982ef11c138e6a2e841312820e6c71c8383070a29c2a31c7310e7e51860b686e2a8bf5164a2d8e34a8bb516471a8def28b70ce472654598822104c19054578826105402c8246a8ab0f84440545388161bb44315451a8a2) (ReplayFast.packedGroup 6 0x368430886131eba1a5c2d88f510bf617f47398ef30df6065c0e28ec90a8a379c1a68033134204b22d8cf5d1d023c9c30985990a82333424c8ef2857b3d742d88f510f023aac15e8d61a92a358215ececb1e8a3bcc2a28e811e4e38b401682bd1d5b126c21742bd805a3b2c7a286970c22184c3fe87f90f5a21a411786b3057a1bec7568ec8a92b0d147164eab8ac21e06a3f8de71d561e044c9547f813a4f3e30881f503fa184c2fe8e7303953c3e07c834702513aae7408f2709363bca3c0c6110c26065c0ce86010e2e3b222d8c7810b6135860b68eaa8f0300bc77945b19eba185430993cf0b623d14084853a8b633d74779854b1ee21ff43bf87f30ffe3a04793849d010a1e04309859908fe16c40b6816b0b223aac6b094231e1e10cc9598cb107162faaa11c6150c2e11222d8ce811e4e3d74779854b0e6e16c29e7cde71de6153c0cf8e811e4e127442f929b1d121ff497387931e8a03e409253cd8df618024c9c53d0ac2156c6f38ef31e8a3d74019929b01f2264a99cc88b0db54b9e30a861325a54ac61d683fca4cb00d4a25842e9ee312942174cc18252268699c86b293274b8c09247818c22185c3c0850f1e751e0630886150c2e1e044d0898509ba264a3c0c6150c2e1e0427584f719811e0630886150c2e33cc2708cd88edb1e043b64f53860e2c927a3c02301ca0ae4a4a80789d9718543098eca9e5315446d34ecb821214d2756c1c70bfd38461a7822c9b1b196c70880729ae736342288d729d0b15847394e818c26185c2444e738c22184c38b85fa9cdb016c2254e538e921c32724c6f7032a0f12717c2c50181388e032844e8c4718242e986a50c46387699186d69c2f1d6c9584df787260dd26eed3cd0cb5375e28586949b9b014411e4dc9810a1274a6147db8fb60e9a6dfcdbf06720cec7b74dbf9ee20d3c7c34dbb86be0b72222c52b001a11122d8c5190b7616c26dbc34d033a4a622d8c5b10b3212746664db38b3233326d1d3a7045535de0b98161041135be2fd818b0c0935a62fd8605031616e26b1c00d00e9302e322845d008e110a5c2c35f04992df61af832296331b1ca114b0f897a113400c848c93c700d411747c182020cc418d8b85045d0c5e01d8139003a030a159c253045508de2d193128467070ca2c8233062e08dc01a853d161e0acc3e08d6f0f561e447398db70a7a04a40968db701f23a040d08b188f8314f43578411082a1f046df94b116fa36ca3e0c03501ee4b9c6b742b3961e00d46bb8d691b020acc6d180f7045e1a643d187ab0f521f043c8886905170c6c31283db0d6508de18b82330a7a070ca2c82370a7a2c3c14587ab0f2200d420882c513c653541fe428b806a35ba11bcd771ad2368c34c833701ee00d411b82ab051508de11b86ae97831d4420c83190dad278e5878db71bd21a644f18de285170a2c1174b198ab63a12587cb0f1b6e0d3c74543178466070ca2c8316846f094c11b43179cea370c19b80311ade39d46e180f7066e00c429e92e684670c5c1198b191b852e3600e80be970b1f043d1423ba93a4a1c3e0823a9633070c58c8d851dea153c77481c917812c666c28b1928b239d419b841517092c6658c828d9cb20b2c35742378062302c1164233862e070ca2c82371ad22e34a2c8d77051a35d407b8337006a106c3578413082a2f1c5c28233045a385c3d1428d81ee0cdc5c6828c9a631dd43f3428d8d5e10442098415178e2f441468b84971b15446d14237846e37dc11b8b8d1a62358c2a68de29ac708dc5c68dbb0aa23d4c2a8854701ee0cdc5c6803508361abc10f94d1045a1e8c7a38dc902ea358c0228765011252147944dc98d5e104c20a8ead06aa536a6ddc6af1bba2c3c6f482530a8a375c01a86af045a38743d186370c921ffc6e485730892113c257801b0a6a165c2d18dcd01121212698c6af04b2191c6988dbb1bba37a470ec03508361abc10f8699067215141168dd70f461e8433494851b9936ee2a58de89a631abc12c8035066e03dc11687ab0f222f040cb8122978310445e04b8d963236cc2a88e6c846f2c6411b8db31632394c19b82c51719302e20887ab0f521e44434812b28fe1aca5c6c41517b62e141718afa96330afc7244237846e1abc6db8e8b069e10541658b84851703dc9734237961e00d420d8237055a0a2a4f1c0350d5e09649c18b8c85170a2c3578411082a2c645728315051b0a344f14b8d883622346dd8d30961f0ce419b8de893c700d420d821f046608d4a4f428b8822104c20a8c0b171a0a2c5874237855608da449c101112508de11782370f45224e34f852c862f070ca2c88931d62360401a8e731b7e0cdc6b787a3083652c472b82370aa23b2a11bc6af043e10442098415178e2f445c28317046d224e0e1945903e607ec4498d851aee35a40e5803506620acc11787a30f561e444f14e178d5e087c20884151c45278e07b841b13c6385c70e9265073e38bc6ba526588361abc10f8411082a2dfc11a876501024f3a717c6af043e104420a83cf1702388e11a876501020aa270ec0f70245385e2088af115e60f3c4de42b385560acc6f78d749127070ca2c889328b239d419886af08221054a588b7d1cb13846179823c9adf532c35748938822224c7088db706622f441cf8d6e9c2300d4208834917a22f6c1e683cf045e1eac3c8812c9127))) (q (q (ReplayFast.packedGroup 6 0x1b36143824c8d63185430b8d4d08a234f233ec6150c2e3a742288e3a8ccb185430b8d728cc300d4a59465d82da033a07fc6150c2e03fa31ec77f100d186e29f84991b65033e15e861b019d18761af83208c3702c46e340cf9bce37b40078d6d057a36b46ea80cf1b8d167613594b4819f167430992c71ba2107c10e80cf006a124c21587f30ffa1e843d686691b6a0b0c04782a704d608b419c834b1b720eb46e0459d8c2a184c34b86991bb64b4c6dc459b838a184430985258ac217f225dc323078d12de3548d0a89671a5c35840df808a226a058c0b108aa372a007ce81001e037c2b08780890700b415c826b045511ee2868ee2888b143478c443d98660bcc5c8422388c621e20f5c647008a099411e41db8856066e231845508be3c042d88d548333157c76540ff8c8e191407dcdf108a2383a071c4550859037e6e880df1bce0af46ea84970962116430b8c8a81bf371c007947f057a372c0588dd1093600bc30b861508a236c4067853d085e1fd43b5825f0b6234cc0228f0b1d56039c6ea40b18c2a185c231844b00b634ca007c2bd0c2a185c0078de11ba237b46e3802f0a963dc43fe877f0162372c22885b11b6234cc022846304ca01d2058cded1bc2371c2a5802f1ee21fcc3ff849d010a02740fa81fd039a02c424186650cc218f431d847f083e185430984550966038c654854b005e3dc43f9843d01be1d92071cded1bc2371c2a5849d0c2614642b18ccc81bf04f42a5802f1ee21fe442788691a2e185430386131bb64b4c6dc80fd01be1af435883391b59037e2b7884910861e6c432819b0c3a179a058c0cf0a9600bc7b887f910d21ff43c287f30ece1274042841f1a2e185430386130b3216746ed92d31b72088c34c80b10d9a1b3c3d0866108f6219c42380df0ad615bc22a804f0885037e30886150c2e33cc2e18a22819f185430b86470c8a36c42288dca81631a6435686fb0e02173c6e080b505561012007c525057a264c37e841b005e129400780b11e3a3cb429f8697085e1fcc06787a1043a3852067c6150c2e191c3228e4308a23bf2058c4a5005e0af420d89930c2a185c0678f4b0162152c231888d0ffa1dfc13b92b31e0a1144a1c8e44819f1294017853f1b92203c21740b193263c9a007c5250dfa0af44c98637001e3c747a580850cc21994793899301ca12942a580cf005e10bc3fe878501c6118c3fa876b1a4e181c05881991c4209c432e8f0b0d9a1b3c0219296819f118c02080df1e1609c4710400f8c76149437e84a5005e0af4303853f085e1fcc3fe88350f0a1e746918f2d02d6354423180cf0a5a003c00680fb01fe38b433e81db01c607ac06f8f0b04e238520f5c82b096d038e252802f0336038c05841db81ce25ba067c463094a00bc29f842f0fe61d9c30a8617019e302c77e84511c860994a1c40cf88c6348c2528607196219f42cd86ef094a00bc29f842f0ff221a43fe87850fe620d43b3863b0b821ab436686cf10c6219c42a87e5019e12ec0f585690889033e0ed80cf10fe189a0f5c7e503d6186c25b4cb18c22324a222c63b0c6e111243fc4a5005e170c27580b08f3b149437e84a5005e0af429f842f0fe620d431d85990a5a00343ce8e3310fe05ac6b3487f8ffa1dfc017887e8f3b18ec29286fd0a7e129401782bd085e1fcc41a85990a5a00343fc88690f3a05ac67a86b1068a32c232ec46304e21972658c2bd0e5e1cf4309816d0dc635042318cb099eb10bc3fe877f0da205b46a0887f88c609c403a479d82d6149437e84a5057a16643098d3908c6324237ec2bd1db63be437e86d102da3a5a3b9c6150c2e191c32286ff9c7e114476a46fd9df2264c77385410d2e0af468e860719ea343473c81071c12087437e86370cd2397437f887f0ed609ac32e46ff8e82081c35686b10e020d1475a8e97075a0b0418f8dbb05451bf62a085990d2e107c6e488150ee621a43b7879d0d5a149c29686410c86191437e86ff027a4e32686c5410d2e3b2441a887d0d620ce47044cf593263b9c2cc872f0e7a518430a86130c2e33d4686843328463b526adc6150c2e39442288f148a4b149479082bd1eae389c776849b0a7a10bc3fa876b1ab61b440b68ea49d57184430b865b0d12144a6adc2bd1dda3aac784865d02d609dc6ad4eab88c63cea292c5251c4f00bc77645259eae3b2c7a08f21010a389c77685450936185430986171996333465f842f0a4a11ec75587f28f031cbc39e87809c4f08747134f098c2a185c32386451c8e11447844f3b82d6356a755c7ff083e103c3b2803f087a3aaa779c6110c2617247794f2782d6355a779c5d519b93b262cc88929d574b647844e89820e0c92739c6130c2e4b32716c6130c2e330a698cd310831268634b89a12531379e30886170a1d368699186da9ac3184c94c86b317eb065c9e6477790861dda4c9c55d1d951e060b686e3264d16c630a86171cd90af615e85b11ea215842d88f51057a156c6f385b11ea23bcc7408f270c2e3d1407c87810926510c79d47818b623d4477980331eba0af429e86110c26264c94d81970ffa18043c9871702520d3476445b19de616ec15e8e811e4e184430984990b6204d43c08bf713d6170c5fa47819ac23d722d8cef31eba14f430a86131bce158c019929b25a61ff4744879301ee0cec09442bd857a4c447a242bd857a) (ReplayFast.packedGroup 6 0x23c16b488f842a4a5a43bc877111d3c9e79388fca55b4cbc96287f0a52f1d5c9ad87f0a5234c04039528f965a4a061838912a4e7194457a4b6795f62d9c3538b64a4db49b417982f1120549b656e830711f549ae0e480c0a4870c1c48a521f9b42189a84ec23f1bed426635f86da9fa700a47e9509785f60bdc5504fd79fae240c18188dc9faf0c141838a409fa701cc96888789f8f4c8c3134f718e9a1afc34786db1ebb222c43a4aed95b20f845764f5790b621de43b868e9ea30f845bc4f478d4e0e248de4f4597020fac5d24f41868252ea79dc08f017d0c5e0e2831696f71aac3548b7a9e4f0c1c5794f2182160c8a78ec037017d3c6622a90429e1312fc9644f0594a228ec1f08a409e0300a43fe877f00f137766ee842a9dfb0c045954d8d808a1fcc3fe87f5250e1dfc3b58d8c9de70bcc32d4ed580320a92765c35f170a006c1934ec9830a04524d0c54913411f0634f87c08f73107c3dc4eb58c1a5002756c735282120ae2de882a8a77050c29d464f806a193a31cc0330c713aae1348f468c471d1c311471f89ce1c7a41fc4eb107d3a96107942a9d3b043c192479d8b861e72356c0310d5939f60178eac9c2f104470b4db7805636da73cc02f1ee1397606b926c9ca303449d64e4b87ea4e62723c18326f93916272932c8b93172497f424382a2090a721c027255939062ef8ef29bef05246fb4e3f8aba51b271dc3f7276d38de10c9414911b08649e34853841e4e7220dc41b1119088611088529053087441447f18eae1fc2716c2c3280d389e309928081f703ec7254df1806a10aa6f0c2b7055a45fa6e4c2b7055a45ea6ddc45908be44ba6dac40503120f1a55cd42704ce09d47ca4ab5956a13ac55c4db38b46123a6d8c103027134f62f88d3c9ae71afc1ac4d6187ea356e14c8e489aab17bc8124d4d811e022c16d4d3d8a5e34ee0c585b499ef07dc0f781cc932b34ec4ca84e709fe33da4cacd3b132a13944d24d3b89fa13ec27189969a4f017c1044d23a4e634844c484e71989348627e84e31301347668e84fd09f613bc4c54d1d9a3a269427889889a3b13fc2798ce48487090c1ba4d1b84e6509a658c2ff060e2c72654c54b0aa24382517cd1b145e32c422e8ca8945f346c5178fc908b23f3a68dcd1d1962346c6544d1d945e3f1a68dccb108ca4862654cca9245d32c62308cb09a2f115422f913c9a1b343422a845324b13436925845f248908f6323823c99eb33d419b834f235533d686d8339213133ce6798339066e4352679d097069e469a66bccd723620d3c84e4cd786720cdc8724cb188c6115c9214ca988ca116c90f4a2f945e3f7c22a8fd2945f117c2298fd6945b49ac1264a19813617cc2474993813216a4247489b811e0a9a432c61327bd1e760bf879c905722549e286208f3b083c0d4478585fa0c1c48747818e9e04423bbc34f067637e23b9c45526951bfe30a86130bb2170c66b46fd8c2218543098a19145a16fc51746ef858602fa367c031252208b2358c16b019d1ab61a1822c81f703ec0678df10d5a003c728816d1c7609bc36894a51c7d1ab6728834502da38ea07dc643001e38fc22a86ad085a1fe443487fd0f2603ec72286b11c8e3944367834f1be11b3e34b86111ac11ac60078e3f08aa03ec72286b10c26166424c8c908d633a0472140fb8c86003c71f84551c7e185430992d31c6e1ac407d8e508d63185430980f901ee39149698e368d5b00d46f8467d843a20a496d88528ccb0a64a1946438a7a190c77c854926223b9a321c53d022e1544988931c81ff20143d5400f801e010a07dc33b2641010e30a861701f5003e3218d5b00861bf400786b1004e09c43c080cf01fe0d3c2a4946a8c87356c00786b1004e190c511834f068a197433e46438a7a010c37e8421001e1ac43d587fb111a190a021c6150c264b4c02186650d5a14f498846ad801e1ac41388027292519964c980ce8c9b0fe438c46438c2a185c37f456d820e04e229dd3450ad90496947879c81ff185430980f101f214ec37e400f8b62003c70740b1868e52ea007c0ff0086049433e800f068a356a007c5b11daa03fc02181250cfa09bc97386fd0b6200d411687ab0ff602c4332800f0c723a0477e40b1806a16c430886130c2e02c49668efd0926143c78040b181fe010c97386fd085e10ac2a3816b016118e62a38eac81ff16c40ba867d1c1e0cac367407584d616749d3822c8083191c32280410d6216c407f80cf0c72010c03a816d0cf918e6323864500821ac465481258b62219207fc6470c8a010435886ef1c8203fc19b8343008620ac33e40758dde0cac07f40419962197432286471ab61dcc23180290dde226c32186390c22181c3098551067610b43f987fd0ff220d43c9877f10d2010c97386fd01f214ac092852d032e05fc020864d0d5a1bec2e786011e11010e30a86170f09010603c80750416010c02087770ae132c63228647195319f46ad86ef068a03fa377c6ef0ee5288e138822c8ddf191432386ef144615446ad4a238c8a191c6ad86ef0066193c07f489b8c2a185c69084511a35193e31c864e8ddf1974377464f8c9e4cfc216864d2705193e31c864b0c9e34ea43fd45d04592196720882b84f601645c2479d806204a23c2ce7d08a238da37ec6150c2e39142288f048ddf191c32286cf8cfa1cbc39e94bf1ab5)) (q (ReplayFast.packedGroup 6 0x13745985509963a0ba456f54e596422c7c26d8b1ca2df54248b754d58d4a5354a728110aa17138c5a1516fa296094c8b7550984d6097c877550784ee097413490f0aa0b28bc9a28280aa070e844ae868112be256c26d89610d4a108ca8054d58e8e1a94a6a44ad884612b2a80c691246153fe2199244a9fb176c2e985c1119a258469e8964a9f7257c26e895ca9f3259c1718928a9ef17cc9b254f5963e0bbc57054f196520bbc57354dda9ca1c324ccc9991319524e484890709ba243aa3fc6bf28a5515e3a783eb0d4e175c38654398e9e189aa18c0a9138950ae27384f3168550a627584f716854eb65c1935b27174e2c17a82e112394e2e48182e911f54d6e5c188dd11be0b8c4734b8397060bdc18082eb15b92e0e5c182fb05ca2962988c15506ed45ce3488fdea22b0fb4a154ab58c3213dc55a510da792394a885ccd719e611740eb5101828615ba87ac5db10a60fb4a14499789f6265a84bd453287141fe11f827ea03b44041589012917b09dc13488bc99af335c45ed07f117a455a67accf5229a420419d910a9faf18f403941d783ae4eb27b8c7050e461b5a7aec8711ca531ae83786d120e12d6e5ad9001055a40725adc2b9056243d2574c2b12009265e3288f70932b3dac837846320a50be698882f91fad22fe3478f5d0db922f619d834f22191ece22991388f0b13eca6e469d8f6619221d0c3a11df914ee3a485d326a50e86396873b29de4d6c1d082e70d0a4d443c2873b0d3a4e3484b88bd05f6265c84e894d070605d40b585890b1e09fc4d1899b046210cc29d91d30a92429245ec6850cea1cec6358969213a03342738c130d7e162463d843302861f1e9c584b88d3b0b9c342935100d21cec9c690970a2a265433382b705721a7417d89a5213a0854a2b92968d3b26546408c6b12d21d3c0668dcc8ccf345c8a543a18f0a2cac9ad891105de2ba434293510e764274588868516b62cf41d085930cce0e0c5bb466782ea05ac2c4827f16d608c4219853b23a6445443d90a487431cec84e8b1112222cf43428b5b09ce03343078211081222fc45e86750a2a2dc43ab943110b2215442187cf10424dd425c8b6b086a05d40b5858b04fe2ddc11882d107061afc1ab9173252e511c85488630d3a0e8407b86670f8d4cb622a90d4a51f176c1f392aca4db17e438c47859dfa1cb439d878505fa53c43c2926d0eaa0bf43428675265a524c328868f10ea222c947947f07064262947c73b21391e16396873b29de1e149c6932c8f0b49b434287850ce614449b380c1251e0bfca03895f12ba233432884e5015a41ba947c0c129262c7c481928f13861944054906ea4db0b9c93654f3884611b2a6bc4230bbe415a3c2d35b0e5a1cec3c294d729de501aa6bc2ff05fa259c173868512be13a49c685150ca2452c0ba82ad04fe0b448c85189a31211548c14785a4da1a1439686750e764cb493894f30f0a535ca7854f3a65a1cb433a873b1652240c10994dd29e34a3ca77c3990dc553b668692309a2f345c899535ba6b63bf2a75c59316ed3f3e89c82691f9d3f7e7ef827704d63e427efd14b04d23f7aa6bc651042a535aa73c5d929cd53a63ab94e7a6b21fc29add4c305020904342844d26b64df49c654e590e22222843c7530c4d41fe66b908699e733cc83f535ba986539c140824126b61a14a728b3ca9cf530c14086850482539c28883070d0a539448254e7a9860a043428241120614443428cb129cb113451754e387be223aa70c1e50971530e173926d298544be231845d225d537e7c8913308c6452aa6ec65129ad4b6e96d8208a9b700d421743b987720822a6bc7531eae189aa6ac5dd0e1953360878208a9970f7c95654c7832a063429c54c392222ba41778b2aa97b05541ba54b382ea09faa58c0ed120952be01a822ca93f535c3d1549d860e241aa4ac4fd0e9e37328c7c545231d524ea498b3309da24129fac03527e9373610986270f0f1e1c07746498c923732a49c4ff09ca2422a3fcb09060e23fa3dec7bd0f4a08aaa36c20d07ce22029fad44b1be14f6e01694af1b5e08aa6dfc17f27b64fd20ebcdbf1f020cdc7d541ab824206ac0eb81aca8d700c411554638b122432a30c0a9148950e644c8704a857176c42992cb03593f5e52182ff11d13bf644b8fd7149a3bf44885427889a035c16b5423a78e0194342844ca82b25141bf8932a8230bf417f8960a80f0bf417f896aa7bf00dc9ef80371e760b5a9c3c27504b643c2173d38705fa0bfc173891ca28344247db825f1f31442613b825d22b941fe8a0907f067644229c6d38d05fa0bfc4ad5401812202fa84bc9a905f6321244bd097112e0bf417f88e6a7bf034c05f53cd832a0f1a9e3c06504954ede7c1825f1f294b1606992c48f5f191c0f587af0cb54eb66df8f969c3b1a9c70e8626896f1a9c25b52db83f24b6c16b4fd99fb23fac22a8fd0a73b018c2bd844ea7332ac417b897aa7270bec49f538d92f60bec62a5387a8c625a4171892aa12f425c44b88f4a707433465490e4a6fb144451752d18e8e1a9c36b52bda29a0cbc8854805a5a22c4c1bd8b2c8f671ecc40292bca6b71a14288534b89864d16032844ca67302340da80c2a65b32c4482531194860c144825301a726189a97fc0ed29994b6e1d98097270d487e3a7921ea5b3106499c87eaa5a30dfc1c48b08a58b) (ReplayFast.packedGroup 6 0x1aec59648b587be2c72459c5e12a4121de1278284907f052c2ca46d58e9a1a9c43b86d4904b05f41ea92e085c34c8c17047e5a3be18a48f447b995ca0bc459147b18e8e1a9436b471d87da270a36ec24100cd1b661bd94e286371ec418d459f917a075a2aac6f10306167a1d0d13f08ae44e2170c6dd0e3a1b62166cd1b1571046e1d086830d020b3408d843705c20bec171892309b62482170c3a1059a13641708683023610dc340950526a24f24691858f0b2619ac3dc82e512d615544b647b9aa3a2e9221bc43705c62e9a21bcb9305ca256a170c11b059a0e84340868305c20bd41718a5e85c30e84341811b0d025434166951305c2548c54c411b859a136408d83a10d021a0c33584730b26539435186bb0b12163ca1584491216245435293c8859b0e843418437059a0b8c17d811b29f224845d38681124616242c78449124e249421984230d224862166c43702360e8434193ad08e60b3435146bb92260bbc57542cd84a21a04341873b0d2216242c784492a0a0b34333807b02d605d413f91cd049e0d141a9937104524c6c3d487d707221b4486c887b24a91a8e56f82ef120911cea78890e886f0e84341811b08e61a8c21b85931c9910de1d08473086e20fc1d0868305ca1f9221bc473086e15561d0868302361a8c2c79502886f11cc1d0868305ca15543418b93086e2e02351d4f905ca2e7a2aacb832716239a239c11b165211cc2c98b2c88e70e84341890317061aec5798b1d086f1a9c166c6810d2234349a8950482370e843408683059a11cc166811b07421a04396873b086e53bca07443787421a041668683170653ea166c3a1086e0b342aa82e305f6046c1d086830e5a1cec9ad94ef12591556166811b07421a0c396873b26b6155417294ef12d51a862e987b88aab1cb439d94ef17450b361d08437059912e61c39454859b0b3408d83a10d061cb439d935b09720bbca77891289731cb439d94ef15d50b3608d83a10d021a0c39686750e762b745908b2d059a2904a8484b926f6209442186e3072e162c5849375164912e621984758b162c92166c72d0e7653ba08dc3a10d021a0c08d82cd08e7391c171891c859b0e84340811b08e60b343418b8105ca53ea239cb2109c62c7221bc2510d2245ba08dc43702360b8c17d82cd07421a0c48b443782360b341d0868317020b9449944358b0a2c9208fc18b0399046e166874f07421a0434187350cea1cec579821515ea2b6457c88b511662bdc313885910aa215c41e888b104221c49d5937b15ce11bc2398475086210d421b843315fa052c2bf85850a322bec25c85d108462c1c2a9855529ee1a8c4de879f0236047c00844b98e9e1a942e9855308aa1b7436984170e461c1a166c3a10d021a0c166825109721a8417a82e12a1a138c5cb46a18c32542457184e305d22c8225cc3a10d060b341c587350d420bd417084b90fcb19ac5d246a187421a0c166838b0d420ba4447866b15d91a8616683a10d061a04a84865707162b7459086a10d7719ac59746a18e9e1cd433a86a70dba224442e87e510a6187c9bd89c30ba617042198b23164e34f459244b98e9e1a9c1f595250b76174c2ed85c10bae31845008c5d1a7a34ec35d8c5e859b12e41d08681059a0b94171895f12b6138c350883f8cd625b2350c2e505c61a844ae47bb81ba08223dcc61f1eba215a35dc51928491ae610788cc8d431d3c2eb9388859b0e84341935b097218643409501074219ac3a786cb07421a0433a873b0d760de41c488051642240c5978b1d116e37dc9b8824301a2084c35382310622113441f862710b221543dd8821059a4dec21a8433164a2c6428c9263073a1ee437386b90d411aee1d086810d760bbc48a83e1111d1aee3a786750e762c844818b2f116e034410986a7107e189c42c885511161eec41086d70f024dec35f86b90d762c942188b0916320e4c6fb937124c608c41ce87b90599394e1e5888e9c8f18647234d218bae0f849ac8880897354ac1d086810d06247433584b8974f2e4c17d891e923b50146908ba689731d3c39a867529260e247a28b97123a2e945c980cd0d4e50bc42a8857104221c425c84331736161472985d31731524e3a7952f05f654b47a28ba517261a9ca1788592926222c2e985c10f022e64a888b9caa5f24bca8b891caa5b1d3c17d8f45174a2e4c4ec86a7285e176ca49552b87421a043418add0cd60e2430c8aed15be2b8c44754e7842a0f7ca7345578d5604842ab55298b0a29eaa93c6a90d4e2b1aa92c74f0d4e187ca49c85910ae222c43886d728531c8c97a4e47a852524a65ec0930549329e65e8ca70d522fc257fc6a917f5208e72388231ca12b9e57c8e5115fd2b8e57184e315cd1f1e0a187c6a9ab1d1ca6a552389b62a5aa90c7072a3f1e640d35513972e136ca89551d97461a945cc447188e24802a8dc6ab128153763a394dd0db9297e52f8a5d09b6296aa8cc6a70d4a29e2a8bc3e5111d545637683a4aa272e5417a8a5ca793543c686530fa7924c3aa2bc88b10e23dc29c4d38928ad3dc63538f70aa2334f45cd47c788661b043e3550daa1a0bd41708b92aa1b296c1718a94a2e70f84956516f8d0645bc9b49172aa1709ac1298f9eaa035434a808b5909b62d2aa80c4ef2a1547368ee91cd08aa470a686cd0d2a01543e686923d08b24882a86cb3b1666)))) (q (q (q (ReplayFast.packedGroup 6 0x22fc347838910e6233443883ed0bc61c324d6cb9b1241253e1a490da8ed31cfc3b48c749187221c9684853928a0bbc5de476985de2ed20ecc96113360bc4492417b842650e208cc1190cda046a08cc1190e9e027408d87430e8207643b4817b017202dc10b877b25062ebc034807b003e37340c2936a82f71da45d787690426076408c874f013a189c429885b02a62e2446183891742032c0bd80ee91871da40ec8853042604643a7862710b6054c5c488610fde0274143806901de032c5d08adf13b9214e3b48119042619d43c28ba88ed3076408c861902361d0c3a08769017202dc10b92830ef601ec5cf801f2722061410480dd099a347430c8517173e2ee4429896907124732429c517173e2ee4429865121b20d0c8a5477b817202dc94187430e821dea3b4c7690232230c4b483891771230e08c86b90cea1e145cf47698c321da435c81190e9e189c43087ef280a04640ec861910a72e7c28b865123b9076608c811b06f20e4c0ec8b890a5e1afc109872d0e9e1cd44298baf0c4e2164445909925a21b5c35488c3129e31d44a285f913330fec38c494f84261cd439682ef252e2ed45de83c924d9214e5d782130e9e0274313885910b6222c0a990991186253c5d080cb01de01a4429494f85de1b644ee48c3860e0bcc3288b9283b3076430c87699a3a2e7a0ecc1190236253c5dc83790e6a07644b48215252e1da41e482c3282507661c9891917720de43a7873511862244443885d0f96421c0ec82151ae60c44189895103120fd41e148c3872624641bc88c2925f24bc4b6494f82321ae41c9891906f21d3c3138861129e1fbca02494f90b2222c461d099118319445cf4853a71634323cec3d718651da694b83cb12362562381c8710e0514be4a78307171d046608d8bbb0d02046405c80b7042e14bc3b4811c8ef74c2c9868285003622aa3b4c73b04864dc406e92db003d14be08d8bbb0cde0e4c1bc811917761a0410b8941013a14bc1098bb319922efc5d887490bae1e1c240806910aa218441087ef28aa2e8c6368e5118fe062c9a182808a5f18644b589ad131a266410a87571a410476143827f00f6093a08cca0717761a0404e811906f204741098bb31992277c5df87490bb61e1c0bdc069050d04764a086810c3225ac46c89ad0eae266457c834721e904665dd89410d02027412887350cea4e241098bb31992277c5df8af910a61d241f685db0242046408e885510ae21843c388210f2a1fbc3ce8ea528aa31fc0bc817b11822e8c4618c6d18ee4dec9d5804708de1da42dc877b0a5e4acc2198c7ca71318644b589ad271208543ab94550fda21744cc8480a6871d0c3a08c27984e4d0c1274cc989ee13ac6644c898eae539a5d8cc6705de2ec2503cbbb0cde046a4efca0705de277a3c3c78709012efe5df82ef19111f1e3a787c6a61702dc643d3912619232617888c89827044c29c4b8b89fe13cc632494f9716304a498c931282a25aa498c94f07120e0c498494f929e25025d2cc9b1a4625ba5c8ca05129b0bcc4ec48a385e62e544518b90928b321c1798ba49233251448c894c97170bcc5c55267a4ce0f841f388caa4cf236c1ef8942a2e71d443a68968971f0bbc5c7491985e224625dccbb9122d2e265c4830705e62e0263dcba113ba2ef44918bb4977324fc1788932975f13dc28089ab975e0bbc632492f925e0bc44d54ba9a7322ea25dbc3e722e52e7e4ad926712f5258e4d1892792c6249a5cdc2f112b924a65cd89289347268c17982ef18f52e6e5dc8307173d268e5cd8307176d24a649489a492c7258c17889a2977332041778bb8a4cf0bc448f4bbba792499c64282ef1775499e933930aa7934f244d4540592d224fc56f88d6973f0bcc5cf46b9842a1ae2494c92905e2259a9e4d26712d54e6618382f317254e2e009948a97532ea41778c54a713269c4d685db11b14d6e22a943ca6b31154679535589321294834530f87aa30aa980c5db261d4b6e3a187410216533296cc75508314ae6980846aa5431d4420c516f8b86318245fc6510e9a22fa7aed16f0b7127be4f78da11eb9491e3a78751190145ce3a892d8a2df16dc2988604a22b011c01392b8984f01841274c098d7a1afc6134beb97e22fb42e08bea93df27bc5ef83e718113d7664383ed140927f61e583df07c227f260ec38918393d1e3a8875519713d16352923a9c9b178c2e78cdc9c8f0f847a34dc9841a0f7c56f93c3034921de0a3816110ed368651b82f107be0f844f04a3787be0f8451b4d3da476498422a92489a37491c22b92389a1b0a1c1408393049d2ad63a1874111db0234045820889bb2ad426e88ec974f1d0c3a082d105a64b6a17cc2f927312e5e3a18741054632f495044dd89ba23aa1d7c10f075e0c7a5c1c05f08992c9e35e843329c215c2590c31327c12bf604b820895f3083c88a4af182e20822576d47f0fcd24b66e49125055e43f2171c2e3125a0bec5d142e385ca0b8c4b54aeb8fba0e8a0d3c6eb0b9e05fc0d348a78b8605fc4534ae78bb24d523e3d4390d7a3682271c59316e1034606884e30f8d2b8ea7a890695bf08341ef84188d471a8c58e4ab9aa1e53b252fc5d322e5257e1c494ca924708341f3888106321ec23ccc2cb15c1069e0d3879925e9247648e89bd079e2bc248ec3df0796270245ec5d7169922de2ec8b4c8d77) (ReplayFast.packedGroup 6 0x98607c85472641095613082551f2a3e0c1318f8884ab27ec13782551f3d27ee4fd8fb684c3442413c826104da43c24fdc2591f3127be4f785510a8e47924f7d1cb0a9247124efc9df1eee3df42a28f8093bf277c2a885471fc9277e7e885491f9526b62a391509113095c44449a38d2e1aca4ccc9991f863e2c12c8f9a93332664895826521d1266612b827122c1256689a907d0a9244ea498d3b90b292306498895911823e424acc26104da43ba498d15b222e095c7d948c184aa3e72449d1c31f66118c8ee489191223f0c7dc845f1f792246448846508c647c2448d1f708c2482a444c045004e4adc11648879e0221e243ac0330aa24cfa429c083056a516a423cdaf044d20fe01380788fb71f6c4ff8b1d07b230aa40fc20f27091f862e18ccc8fb71f6c1f183cf162d1f6e4e283cd13ed1e7641f81768e4f473422f8459237d14be29789d1079a27ea382d0dd0a8a432a373c6bf06ad1b5622b90628ceb1e5c0d2452f87c60f3c58d44c7856a4f6a21ec6bd0ad5107620e849f092a47ba20ed203092647d2121c29903120fd41e241e9aa3e1c220d5c18f1eb9046608d866d023619c45dd84c702321cec343858912c61af430681ab043605241c9937104861b640f486750d721d1c5c486a70d1e10f437683d7212d046608d866d0356131c08c811b177614bc338841c8c7f05d4140441d97121ae4353874706fe1afc33a8ba90b12258c30681110d1e221c20e945310a610f220ec6b90d4e0dfc34786750e4e2e443a386bf081a18340a181111122221c44488470f96218c43885710ade50b46b986eb0dce1ba4386841d0872087c31f85e10ede224a0d5c11b0cda06aa205c943126a24ec3528ab8835706ac1c9873b26e20c441218149098e086c08d8bbb0d0e1b645dc81e90fb6256420591730cea1a9c37683d70e0a22643ec83a703c6218c35e89ac83d31d0c3a0831d003e064495141ab823619b408d8671023624c45dc8bbb22e6046433a892f0d4e07a43ed8853103e1f8436a887515be501434681ab29b907a65dc86ed07ae07a236ac92f12622ee45dd852f0d7e45cc33a87e1280a230436a44c7823619b426346d980fa0a1a263c11b0cea1b64263867117121ae45dd86a71252084c3a78ba9285e1e1442c88570f3a222c4388f710e0a0e24376843c932f126c8ea44c78db2046c26389598ce224ba36cc7430e821cec36c839302924dc4121831d0d0e0a1c03e801f0322035457846d98a5e2eec36c892917120dfc10986bf02362ea427e89190ce21ae236cc52f12622ee44948bbb0232046c33a8b9f132e25a4429881f1a3a1b624a2c6ab27d50c6618c9454924f1afc1bf89198e9e38723e6c74f1f8e1e02393c6b91b420fb45c841e9977645cc5dc89310a5e0c4c39381e903c61f346b947e197762ee449786a722e61fac44589188e4f102c35f837f06261c9c3e987e1123735cc0ef83a690a71cd43a0873b042e06241fa941303960f0c14e8133025e4e44941891b282d1ae642983071289131e3ed8bb912522eec08c86b907ae1bb44ac84c711324bd42dd85d30b8225844b2818b26bd131e5dc87db13321bb41eb874f0c121cd433a873b0fb2514c35e86bf124e14bc0a5937104860c4493192c3074e15fc4b28179089a131c2dc49998dda0f5c3a786090e6a19d41bc83930a5e1afc9f49453124e2264a7e92f492b31f6c3768bb907ae1a9c1c4821528aa22fc3f581d911161e042c28926923701746fb83228d732eec35389290e9e1ae440f85db07da443248ccbbb12621b5c35f852e903f207c46b4877842621da45fc6a50ba64faa3edc7db12b1228e1eb8c2c91434afc97a487781522b9a18cc31925a121d6933887392da0fb4499479d87c21e7240fc8c911991f6e48d89508f9b1f6c3e6452f8a5e246208cc11b0cda04623bdc3d507ae282239fc5ef26c917ae5ee82ef170d133601b80bc834f0fb40d344ab8bc617342ef8d0088d70a1c1b28280835725742f188cc823304643a187410e5a06ac26c8bbb1252086c31a85890b1e12ac2359367036e0824266873f0bd62e245d484b715711cfe4978bb9173e1a9c55c44cd899a11222f5c30705e613e45ca41ab8232046c39a872d125206ac23585f7133111ae08c8929043611ac55a84ab8292057c43b446ba71612ac05e41ab823224a45dd81ab0bd62eec5c488530d4e2ea42c4858f12c61a3c6328c750bba11aa347c6a70e8e08441c49455063204422f5cb89060e25143538ba90e9a19d4328868f10ea222c9f98589134506ae08c8929177624bc5dc86a70356262c2c7899b0bba2e7c235c423035b48c4314923a835724bc0d58bbb17721a9c5cf8bbb22e6046c05b80b90cea1cec32888bf0d1e0de449888750ef64dc4121880b111601a400f93f308d6044c4938431163106ae08c8929043621cc5c48bbb013a1cd49c581ad095602f455a81490a5e0dfc0d544ab80fa34320d5c1191252163c5dd811912522e2442986a70e8e27bc04e858912c61af40888c7b11220bbc3cb8a0518ca31d42f181aa835b0c1c3a682f3128a2e445ca86a704160fb42f188a31b7e1c345ce88a10f2e207c0d684ab024211bc39f85eb26d926b62c4892690e72ee45dd9173125e21cc46b89ef12d2262c2f18389280a1fac3f4888b10e250a4968487397762ee449791730cea26b45cf86a70ca2)) (q (ReplayFast.packedGroup 6 0x12840178f4908561fcc3b387ff087e141470f8e0d1c2607162d185730ab614ca001c62d0a523a346b880030a8a3d24293802900661dbc3fc8427092634dc6d58e13038a1f02001c5291d1a00fc3168d710c1e182c70f94851c26124c2ad8ccb1c1a10fc401876710261fcc23f80030855332e3068e3f0ae636ac2a88cca8c5b00fc2948e8d006a3d248ad8cbf09264604316834b069e39ac1628eb9290a3afa316d1810ce20aac65f8493006a3d244f189fb0f4614f42a88767087e34a478781c50c0a18b401d8607017a0244045808d1a4a4ca28c0ccbf092600d47a491810182065c0e28f0f006a154421687fd0f2621e28c0c0351e92365c6c791739b66168c00e855b0a7132fe3468cbea2b73a3425080eb22e51416307860b230900fe294803f0a0939ae6cb8e6b1ad53c3e6e794851bb139ae11b8d8e9a53365c6b58c9f9c7e362a43cc551069e0012282ce8d1abe21e47a7849f0a9603b428248799d1a00a47a48f4310f2157c6f285510ab6327a43cc60f0c1618242d18f25092621e43f987f50ffe20b423f8503010a02243448d9f1cd60b0c06085f30ce500fe2948e8d007d327e3058c9e8abf157c98942378abe08da01fce2b006a3d247879173197e38ac6f887f30ece1ff43d6860f0c1a456c6f28d29007e016c2208f0c9a5300d47a48f43021200e46948df10fe61ffc307860b0c0e007c040847f1e4a026404a929ca2b70bfc4144f0f893e3c3a7a4c5451e913c3e25084931e1d3d2621692e50a4d3c3e6cf8f4f1e4a52147a145278c16183434b85268a0b183c30485050fee109a746ce8d08c2117c2298d5f1e1a52042b98f430c1a1a5c30585450a4e20e43c9816b02ea379475480331e1d3a36778845908ca3b4c6f5cd471a0b52042b98ee50c1205ac0ba858b0b0a16246e28e950a921b4468247c1806e3a32294d18122b61f046f5860b0c1a3bdc01984a1093e124c6d28f551e5652147a480f90a8e14a43b787f90859456e8ad8ef6a3ab01cc3bf8832887f183c306843ea2b73d6c8c086090c1e1f046f5803308561fd4416915aa39b09bc3565185810a11fa8c0cef708be3d6a8aec19f0bcd456e34685028f833bdc307860d02d635948ad87c11e26011c22087670fe621e4250849f092636947aa8f2b1d9b00ec0e28e8d812202f23e0ce3102d635948ad87c101da45ca3e0ce3102d635948ae8e4f00ca00d4250849f092636947aa8f2b0076071404892c726ae007c2d182ab058a0b0c0838f491d9a39bc3e08e8ca2e7183c3048df10fee141265fc60f0c1232fa8aed15b04ae011407692ff01be3f4c29e82ab0572127c6d283171ea9456e2328f5aa29f008c0394c9b842a53a25d2cba51936324c2758c8aa26b104c3628744a25f1a0c09651098136123a86ec6c30dc540a608d8694a03b407415c82ad20512e3600b8b8ca12b43741a7833921293e8e8c0918508ba3e8a883d10711fa02b44655107815202ac4de4f8f815650c21d0cf8f225e0e827c7cf951f1a11547c750f18b121b22877cb4115ea1a9c59f50dda0fa0cec8834ca782fa4e549ec943e994b329c8558be70d4e3292855c6a52a3542760bf943ea12f150489a50858a96420e2a2914ea0cb0d3c36750638a961544842505599aa2fcc3538cd29fff0b149354fe5891a041406982da8f7b0ae43de430b8572120c13587a70f7e0c2a65fcdf10fee140a417cc8d197e10cc66547bd8f7a0c2a3fbc82f0fed0e96a0483a49f8f0e5c4524fbf8d8a42727cfc50b0d024ef27cec7531f39121e24384d69f3b084c28086269f373fb419d8ffe80f3073404e823280ef01e400080768ed33e6453388f505de2a820ecc76903b13df6a938f7c987b08640b581cc9773514461e4b9f97522e7a5c4cb8917713e667cc830705e2237a7ccca5905e6239a7cbce2305ba1a142244f898a7e152c92f4f87826604bc20a93330412061c9c84f83803e4ccc02c82dc9efb250456286ab15ad2b4e55188f7060e2b4a7b8c65115013dbe129826722b91b7603d86dc9edb0f5c1f08c2e987b31641e58c3c9ed305240bb4f27a3e6483c2318fbe9a43348486c4da9806236a41164f019e4e2c0a728cf011ca23d8e18382fb16c53c06780896099634e344828cb116793d763aa87511eaf26a417d8b769e03266c17e890a9d4b194436d4e519646504463a4e1d965a501c6424df79b7e2bd458e83e1168136fe6df8bd707ca2fc26dfc3dd07d631626d0cda117be0bfc4994da185fa4e4a503c05b00fd04b63af8694824f151c07c947080e3039415c8a0700e100160968005024d35ce10e8257008a1dc41134d21a18e11548684727a39a1c9c8e4845323a134363a692469447009c5114d018de653da67ec6c7297933261fc930698ff1a5c07c94ce955f129424f9036954f2ac455784f5154d31f6229845f23fd31ee24c906498db17342ec8cfc977f449c2a2912c977b152482a4bb3a016124c80449ad976226b48444bb18a8a15448414baf8066154499e86b495130e0c5444b9d8ea63d5c240468789861a1a5cdcf6308c640c25c8c215041e26ca5c7cf6908aa3db242fc85f1f252e1e231845724952c5e2978b2a8f830e7c3e04af9a23e126c8914af1a66a1232573c54b0a7e3f9242fcf971f1a3d847b7885f1f0d2ad6a83950b276d281e95a822693f7278c01a93c084c7428c85885452155) (ReplayFast.packedGroup 6 0x3a36250802f085539e69d384829ceb39d417582e912c139d65cc8301124939aea1086049cb306ac3004e4582360b7271ec2c10549387e04280b29c0b0b149574dc39b8643ac12f91389b8709ac129916897432e84135825322d92e868a3825f21d924ae12f901085db0bb45d0892a9b5f0c14632492186020ba44904ba185d60ba44b4492b92560c045d04d85806610aa6b9d0010942445a6a2cd2b21ce097c88d4d358eb61a52698ca45163e0c044834d2b84d63dba68fc6830231013615d804c987b0a9c151809305b92f860668e4527e23e725e1c2c311352dfe1c28bc295ff13ec9d0908695fb13eca0f4aeda692001256cc6c7262108be117913a8fbb0f5c18993ef0fba4f8252acf8f120928e625e934493e70254260848a93df20d429649e181461d924ecc4af1815275e19c834b069e424a198c331066e0d248d14331a1820cc484f4997847e0b7246fd2150aa247d2461c6c51f8d21de35e8ea4835305f41ed81a890771624a404817860e24ea3e5c7cb11f20c1c55247cb86060c144b647b7a8f227f43bd89f48a63152c73c43a38626465a0c7c17d074504e60c785310b65040e081813902b64d3239ccbe10e7213f427d899a8e7325cc2808ca284bb1abc12e8d348ab34d4c2ac857f9076215a203c481278a16821bac723074d0d5627b8876863f0f5c3e542a18542024c57e426393de098a18ad51915050a5657f905485270a4c96b91428527125c2509130851b1cec9b48374847747dc8f8845923d908e6399857e846b08d48189037092640d211ac2352386125c8e042358942265a117d095234a0cdc8674227805a08bc6d780ae816b4ed40e540718a164092026c02b033a02d2024cb0d163e0e0c5a740078822105400380491bde396414682af15ba2b6c1e58ad88093001c20884151c0a012414682c305523614026807106963bd2038ce05005a007435782530556089c3d187ab0f060a5473a823502d235140228070846b1054208828d294e3b5c042841f05560f24357821f03e6104c6e1931f033a03dc057876505de08d44f9404d88221054024828d05520b0c6c28e050556001c1e481f31d26105c19e804d1b864c7c0ce89e6809b1abc7028253005a001c749833d044e1eac3c184170822105414694a71dae021402680af0166065c0d184971dd23b7c11d82391ce908ee39c841103f6104ca2f85b90ac251da11cc6af08260d545e1404d81ca05ac6a240498d5e381412982ab000e08c4208841500923964a5382c31dae0aa46c2841f010a013411c8e93082e51bc52c404d805a1abc12982ab079210440f984151b864c7c1a4819d044e27644eb83d1009a2784183866f13b908e66c2802d003a1abc12982951cea0cc4149822704761e8c006928704710a562088413063d0a4e6c28411082a0cc45bf86af005a0cc418a8d7302d23512026c7a70f7e1eac3c18309079e02ba024ce0508221054a2c8e75073e0cc45bf40078d5e3ac43318e59051a001c6a2804504ba0a5415582c51b0a34ac48d8e04800f3ac4331828d1cb21abc1188d1f080e3bbc12f8007052a0aac1628d851c0a09fc79b802d09060de446187a30f561e9c028804d00921ed43c187bf1da208841498ed70f6e19bc40b8309061a02bc345820d02fa34c240bc0eb298a3b7a3dbcd851e6e10440fd8401032e02bc0758edf097a143c24485ef18790a5675882951d62198c14684151cb20ac47028ef50f6e370c1a78ad88f6f1044209841515b24fb4a5c42958822361471e8232800f1abc777825f1d62198c1468e59082a001c6c282c51c0a0ab451c40078d5e3bbc12f8eb10cc60a3472c82951dae0ac411087b70f6a205c3d18e05000e4a9a331c2c11bdd0a5679b86af1dde097c3238d1f0822104c20a94a91cb20a341588a3914ae2954702802d254e1e8c3d287b50ed60a543318a590ed2237c7cc866f01d2196453583830ea22bb495048c39cb21abc146825311852e9650b8cd50bb6333a440cde71dda184430b8f35174a066c15e487f90fe268a3f4c74b071222043f594570fd137ae3a4910c9b5703e42a48d378d2e14b2682cd05213e151484d4d058aa2151c8d6491b8106230e11588c30f4618dc3da82949187527c11547cb86fe0c4c35f86ed11861f2c3ec891a99434f1c06d9344991f062c10c85ef039d21362e38894908321344204193832634125f0cc8f19411c1e3838be12541248e1c189229a531814a1b4d25832a1bdc1e14d05831e007a677d2bb0831332e9e18418997f06549bb4c8f9a0613c46674aff95fe42ac6774aff8d4a2bfa41fc681251120ce1788bac90630264247464f9a462e922f3c0f128e114a62418e068a13213c2f3448580764b3a213c02f0a0a203c21540898c1e182c0448669090901d62b98f1a807f09bc788400380063bc400185291c0e3a3430786090d1a09ac01f94c11da634146a380ed0a1220cc3bf883e807f1a34746860f0c1221ac4378767106210fc2848ed301da37aa001c529007e000c74684d9084e128424f84931c4a3c7c6cd803525923d2479f8c8f1c7e377c2a8834f0c9e01d2647c0351e0e503421f8e2d100e399c316c7ad254d109e74684270fe61d9c21f862c884f37c4213854b1c4918b6746862d197e3832316ce8d0c5a32fc8428e1f0a4e4b94213462d8ae618346474003807e14a4746862d0006))) (q (q (ReplayFast.packedGroup 6 0x1d3443b44278936109a159c03505651b7606b86dc972f2e9c5cb5247831a491a936c03504550976a68825c932f1a0c4cb4dd38006374a770c0031dc1354e0018d529e73000c79c4f3380063cca750c0031d41398e0018e629c33000c70c4d938006364a78bc0031e2d3cbe0018f2e9e7b000c79e4eff80063bfa3c3c2130f0d43d63a4930090a700b442942f985560be26ddc74921e9345e6dd8d169d6b103475a4c6d8bbe31b23bdc3cb0ef5497e28593668ee31dc451143a387960dec1d14371872a0dc275ec0031d79492e0c5821727f9407e3a593ae9c7300bc71c48958e92189a420c84111292136360884c8e37400c15890f68e1b0ab415c901e86eb1bcc38c435986ea0d62385c70d0e361c2a923c31d078d480e3a79098a3cb1a1424651e38ae6388a363ce230d8e22928e8c68305193bbe28084f5120d3b462c885fa9d630ce4a344daf87b62f8a3b4c20f0bb213dc054878685db0bb43b449ed93da0f841ef8a2a93db30041f389ec92c33b44758896111dd26966d78eef134947068e08fb908ba47da8e0c45708aa3f0a8d6c45d237d465e117935919ad462e81e84552065034633f80d09f633ec422a8fb6a30b115c23191d0a1371b0484d51818b26145a412c5d5104945b63af86e2a2d31cd438c515b88c6462a8a3c74926a51ec635f837f0f61450e2b781df25bd446e35f83830dad44368eb903aa1db48e482c849d244d43ae9d792bf265d213684d884110993f368298fcd20d5426e28d9100a0ab02a47f3c62929ad3f5605490529f9b15148384fb59f9a3f5422a8fe69f3b0464267478186f21e027ccc5f90ac539ee1f083890fe11c0e3818856973b13a433c8b9c9ca7126c9034669997e180214bc085056a19a414b4a6383fa1d121b8c6c506e10e3e2068409071d27f653189fc914f1d24453491b805a246a4ebc0ab095917262ed820f0e9217249e293528663275c1984deb8e9e187a6e6d155066e46ba69ac2c105b506a605481a89167048435588b28e3f10cc38f93749a1b479c2318fb499431a042674bd588ba48725c8c0db25152bfe2eb92ac95fb30549f14a97952e23ca553ca41149e0e2451d4a6b842e505a404c90506022c721d5c9c30602231a1b4c175200101c62d8807126a24f8c60a86c707564ba44a880db10120a9c0aa841506d205d41b9436982e20da2532c1752375298e1f387b693fb1edc4fe8bd4875719b41d54a5d89fa13dc625411f842e047a52bc5e1143926c68ef914d067a48324a8ce2327c639b2404c015140d0e9637683a4875701c402d88090756388c0389423194201a4218858912a1269669a8aba92a325942c5895092cb347455349519dfa4dbc4a88acd11e60c1c54f49519dae25444d2896511d2239c10a9054934b2a8454883891ca52596109830720aa2a524a8c8e1150229cc4a0821320a90cce199834b06610cce1999089066a41da199c333069a443a404d3e3089916ae3a285ab0a711fde389870f0e891ce63fb8506875701c46a2934525d20a247118c1502aa1b1c65084150b6201a4218816b02ea162c2c481710ae616149b8820906220da476b8d0d0756269439c43ab82f20c0c182865312b625444b38aff15fa083c40488cd0fb2062c1d586f112c9269668689a5136225a44bd838d0cae42bc8e4854723c526c6180821318aa13f47cc47398e72340c4cd8d091946084c7cc4921a256097c874407180e24f1c6a248f192422e54175895c80e33cdc03888e394d223dc1778aa280e34eb4034843100e220ec47187690cde29ac4788a5d14b6298c52b84171361295e27b874f14ad26c617789b094c7175c5c8874f09ee120443087ef10ae21c4531870c94b72a541778a5a94c713dc5c8874f25721b443f88a5794b226cc06580a91b9923c65c8874f11d2231447388eb07ce176c94784ef1bd61b4495c48e594ba23aa471c8e511e501c63b4805b00fe00e401b8015042e424c73d83c907f629ac47181cd031623c40388f9c91e3295c47988f10b82426a52bc8e514ae170454e82ef14c5238e9e385bb2136238c41d88e594ca0bbc54f48e380b601fc00b88e111ca0c7c47181490d8e0c941bb509b94ae238447383892559295e1098a570dda426c1778a5b14a613f4873c389111d426e53886a727d5295e54682ef14ad29ae53588f8a1270fd49a046c78d8e5202842d29d039941563a986512571406e1a181269f8f161454d4f9d8b1239b27ccc65725713e3e2ee842324593dbe36194809a8b05d4695cd2b270e3512495cf6f04a624aa7b7d01b04d63fea563c5d70ba22b1a7abc42308d13cde2c594809e6b16ac2b14f118d024d42117d095045d2a5e17d8a9e94bb2a5c1778a5c94d729ac1778aa49e1f4a3c46247bb91da1eea76fd46514e126c694789b09a6b1a246d7830711d532063418d3491fb2bcc47e830114752f7e6408bdf1dbe24fa640cc8112660c145384c8186060c1c4704a45948a0bec54b4961860625824d2c9a5060232021dcc96b11ee0bd4489436986d20ee277ad3e309193bbe1818301131536be4ae8daf152d277646b82ef13b93bb601a944b08593ba66a680ba9dbf0c045404ed795a63b5c182830312d53b5e4d483011909387670e8f57280e4a02768c99b15860c0463a4eb1860a0c1c54d4ea5882a034c04c8208986b0fb461a49ab9356262a749c2ab017d) (ReplayFast.packedGroup 6 0x220469c86110c261bec30081c9056e350a217c183110235241488d33084234e401286110c2617f40cb81c91a8610bc3d582b713c510be0128791000910862a88d66847b08f401282bd1c82379c7718e1b006a118ca1d42918306166c4404261804a382423182611c424b9c719850d1bf108f626c87410e5e184430b869524e1087e3d2876b287906665fa89a281f700941348660819f07d410180cf022e05da067cdff1a82060c44086110c2a36f42b085950d96009c01282bd008209c4a4c84631d2d02860128dd51e624d1c771404383064f3c44040258a4a05b42de8025069e033a012cded006210bc07c821d004a10c4210819908f614940c188810b324c740ba85cf0aba011c21687f30eca09a47768f0b055602849358da6804b066430a8617004a181c22885b101f60af406785cf04ae01041a780310b324c742e14025885e108423d8e330752383c0218dad0b62152407c82bd1a7209947208025043e1fcc20d8e08843f087c3b280810082087c94387a10eca08f414882c91c7a37d2303cdcb069e3c522e7cd67069e34ca2cccef9069e371a23dc47b1c663b3c1a485cf1bd911ee23d8e03069e16622e7c16d0a4911ee1a5834d08f506660c188810a32066421745c388c6363420d45258a4a3abc2e18e91069637fa2e1c525030622047578dff069e3a146de447b8a4a11ea2cccdc10a4a05b4748455d9ace3be422b8f148a4b060c44086110c2615742cc8e330682380c0e385248b3315741a2833d1d9e060c74288808abb157471983471b5915761a183451bd9143619d8d3e888b05a41404429806604ac9718428885f184c30a877725a636e46ed43a98d2e1a6471092e71bf10bf6019842e85e352bc9c094da840f0e3439841fd842a1af418c418383061cdc103872f0b761c620c1c207030611142dd81f503fa184c50a93fd0a19081e17e855d03060bf42228741040e184c2e7861b0cde0b0416d83a90b86287c17889da8753337c1788baa8307060c1d482fd0abb0fec28685bb03fa4ffa1d4c4450c22318c17e8741040e173c0c1866f0582339416d8832830718442228c6317ee0ea461f83cb0306184c66e86171d8216642448eba8753184422283a9175a318c177898887530bf439b81fd04860a64a1985ce830718442228c630c2211149738b27187e2fdc30a8cd90812286c1e5855d19ce1af43a881830fce208420c41838c22184c66e81830de2185c66282070c0e1f6443183a90cf219fc1448ce525de2eb22aed2e7143611143088b27187e2fdc2dd87370e5e307c67487190c22111417e8bf725ce2c9c61f8a1b183e33a4740861319ba0fec2ae86fc983f18443098cdd0c2a33643ee9331183d2c9e17e873703fa0f0c1fb83f50b9d286e22282030c221cf41bc8373183e0dec5fb455d94361ddc2ae8b270b323cb419c8e7e964f3d2c19c8e82943738542cc8e2125ce15743bb447b88f636b2410c21113111a7e1cc916c8c3745bc50042fd9e6a0bf22e3c50f0d2916f630886170c9e143c70d44e9803201fa23dc16d1bfd0bf6222861305fa065c23d86fd198613a434f85c319be19e410786130b223384843885910aa210c4108b271921143622286110c26286c66e8ce90b8e333a17ec61b0a1a1114661813518c216f45a28cd105fa3172630c4450c26333422286130b7a337c5a482fd18c1330e3088ce518c6184417e8b4a9437286c2e985bd19c5286e66a85c11999186e22289c71436287a286c4450b7607d40fe861b039a14344e38a1f088a286e17e8a008a1b16ec0fe81f50c36073450d8613088a11ec27480cf0c22185c0cf850d1b29286e2dd81fd03ea186c0e680cf088a1844309861719ba28740cf84891b22369c2cc8d9925ce35ec19d8bf68b9f11143088613142a33a466e85cf143928563f08a210b82286a3f0c5c30bb6338a30dc6130c2e4b342228615142a1ddc96987e10c3636e46618f2d069e38526dccf4b069e3882661c5990a86333230dc6131ba2376c30d8dc68eef1ddc6f68dad067236e250acbf915ee0bf45ec47778eee3a3c19b8e328fc316ec2b144e989d2287c2e18cde8dfb111430986fd142a17543f04a15943616f450b447b888a18443098617198633142e18a14888b3a0479a86110c2e111424a849908f5111679a86110c2e3b6c24f84449e6b1d043978de70d2939060228047001d31b656886a7159d1bfe00994d28dfb184430986fd144e28742e28a308dfb18443098e4118da333a34fc6ff0df90c6e36093e1220215c434f831b0c91169e2d38f34a2031b0488052d187a24ab2967c5d719354afe06a80d902614aee07c85470a5542460ea8cbe9a4f13f444747cd869e42420fdc5010f9906a610585e3035101e60fd81f300f1018e0318d26a573065437b943726360f0a95bd3b503994ad604d82a4a55f44b419d9104a54f036400f48bf842622fa951c2fb11d1492e2f8924aa52f134c9a246ef811e1bba114c04701da4a44a604129868a09bca64945d04510006000800d02514a3e07c852c876f0edc200528b8dd617044318855228d4a0639d872d0dc543f619e82289083210484d431987120c621acc7eb0fce1f3c3ec8358980f43f41568c06a1fb43f4158900a9f373e6c8094eb18d323ac2531c1fb14c543ae3a590eaa1eb083c87a4825841e20925d3c3f727450cce1e4833290ef)) (q (ReplayFast.packedGroup 6 0xae482088a704d609ec81788a908aa410c0b594831c463fc482385650d5a1e8c41a850d209922a601a826b0d124134368803f274e197a453c26b05720adc453887508c63d92453c26b05720adc03890432082115443ad2a3152916be2d7920c9067482424c92008e0b09ac1348fc285f31c3415b815d05561c1441993e30a221fdc140889105f120ce15587050e1a2f0c0ae8efd047e19cc0608b8d0646332205dc03701761eee94183a88e0b0ae415b9041056e0ae4825883305561eec13f8705196120ce15c82b720960ae415b883320811d168268745205520ce15c82b7055632c422a845f08c6410c8228f651c4605aca419319104339442c085168f770ae415b82f908aa118c82180711ec91d161a78a8b1fe11c3615682b702ba4ba4386874524d24d148bb8de10d1245d401a92c922f209ac32284551bba124c24c917b288645f23a2c2b7055a45d40ae92e9055614444968de108be32c238dc0351aba50f2258d12309624482378c3ef18b115ee2bd844a855f1c6c15782bb1ff9057621b87450de20aac3dd809d1c5a070c419815d02de0abc87f84631f0905be89584631f15057678e816f02ba0a423ddc74510421eec43a82bb1ec22206231900490eb1d147c58463223d20ce88f82af21f1208689582bb20211eee0ba86f085cb0114323827700520b923a2c7bb055a0adc716917f22ea10dc23187451f411eee15b82b92082412c37884370e0b118c38247778726523a382c1751ec90b963d7865b05ca4a421afc35f291d1bc638282870de11d0689085791c451c1615587050f7638043bb87408f770aac3a087bb0fef00dc79d47bb85561c143a082b91b021dde1528093012e1bf23b8c34722591d0637882870ee21c1487b82b1200600dc70087408ee31c1437882870e8b0ab438680371cae1d0615587408e0b1bc415582af056e1c146f982bb1ffa0a1c01b874182e21cf60af8737852202fa398c49309620024215472f855619ca382c2ab054a025c0498def0de20a1c37ec17102be0282378c2ab27591ace9da80a08d63041c00f467f928e25f41c1895a8cbb20145778af30c870e0c4a04125824a5102312c90311fe0e0c489461b832616d230bc343068e453230ac2eb06022e02309c0311c2118460168e1e8c0f247c4ad82e911d116be1a790b88abb16bc53141638322063400f40578076055c0b182910aba02f40d780568bff0f8c5f145fd83e24dfa2e7c413029202822e1cdb5078116f61ca93d28b6310540a58217054620040bb807d2769039e7e280e7241916ae19892af20f5166e14f8191272e0b6a2ccc3ad24c51576148803b272202f216fd33305bd0186030805d0141038e2a880e28a4b044c5be450d8d2e4aea281d32519fa4c6a23dc5512692189222dc45b08f6437c2a590c888f714fc2a090ce88b71c148714443812e0282031ca8514da25041c18a7080030004031442f80023a92214c0010f7510860009084883f00042d543a9800229aa16ac0010fed040e0008102857b00046bb42a180020a82151c0011f0d0a4600088ec84c30004613423d80024c0a10ec001226908260008db08407000494e41f5800228b20edc0011c2d07260009416821b0004086419b80024f2a02bc00100ad066600082d48307000445440fb800222aa067c0010e8902860008208809f08341e78ccb2655010e22d80428097134c15240438962011c8ea850680830004031844c804b507450a400f85820a8c95a935c80030004358804280033a040cd8001057a060c12f8d190142136407d8033057a06640ed87f5105a1fe443487f30ffe1d9c0208183019e00940078643096238cc22183a900160034027804b10ea1acc23f84290ca6229c28140018142136407d8033057a06640ed87fd0f261fcc3b380410306033c0128259001e190c25880010885066e70a82bd0142136407d80330332076c3fa876b0082033c2ce419981f60af402080cf00660284321842d0fea1dac2ce81988307033c07d8033014213640c182bd03b63a3421684931e5215447398f2c8333028407d84930c26185c2448e1483071fd43b580cf01420af402094b4819f033c07d40a181f60284067c2bd1bce066a050c043030622043088615019e379c2ca816b0a7a156c05040cf81f6010c0b580cf0a3206642a38de70141033e021816b0b221b2c30a86130a66033a0cccde71ba9033e07d80250306220430886131e96376c5d780330aa21bec0678aec81f7010c77c81751d2e0094397873d297e0af2021c04306f2060c440820303ea03ec2b0817681f7010c1bc872f0c22185439e86e30b29033e0cb85fe8087010c69c80cf057a05b41308dac8087072402180fb0332087401293270a7a0ae44fd40fb8086072407d819988c60af207dc199019e0724021816d1ada3ca407d421d804e009436582bd008209c423194988087033c32e81c9004e08740cc80250306220430986170912362476d841f010a010c2ad8ee701f20af472087708087066408b80428393352411e81991a5e009421081c90ffa1eb415c89e2847b033c0b68d32839339f47408d50833300940c188810c22184c11e8d391a9200d41488d33084210bc2ad8d671aae03e40e487ab0f521e4443481990255072611e818311020a44699842f0ab6355c07c8d670d2e35242108d39006a00944f18cc10306) (q (ReplayFast.packedGroup 6 0x4c540e48bc280430084004815d0556060e08d8d4d1e39038e39987290dc50086004804302ba0aac15d86890d0635341b480211f16447c892912b005203b413b822922424d1425784d305fe4b1c24f80bf0b2e44a401d9485225a41ec8938551085a03e49728d368043010c00483690576057434186950ec6353464082ab05ca060c05f8013004200ec258940d0c9e44cc7c8914b227a4204a5580e3229912c620a844f268a4be406d840f831222aa1b4d4df06d23e34232913886d3117c2308f9485cb0b9437889fe85cb0f941f18a128577002402182ab0ce603049b38cb11a3a537a0edc1bf036e0282095c1db258217ea006c00d02550abe30b908080e74ba4289400980e60aec021901100123d84440804300e60aec802804300e60aec80880091ec20aac1578ffb19621a2417242af808601cc15d901100123d8413b82ab19621a248098369200e0abca1e43698052388c2b291e3201a1a5c2a2841b0fe61ff441a877f1ac614aa157c02910d621bc3b387fb28ea106c07185650a7a15147f6930920190026157804300e60aec808815d055600248028455200e25440b585731fda40342a38fed202205d4800833f10421a4c80990dd297500260218073057640440ae82c9055600249f18ffb125632c432386890cb621ac943864926a2401a004c04300e60aec808900505560da48038cb10d12060ca1e886b10de1d9c3fd9013081e12bc00480e302d63fb2207c04300e60aec15582af06d232c48098689202240148038183287a21bc3fd816b28863fb4831877286d30abc0218073057640440ae807112a209ec8008417271a1a4c80990dd0da2315a157c04300e60aec808900b055e117c80242af808601cc15d901120161a340ae82af1ec203b44bd8c8112fe0f944ad42ff8e72088a157c04300e60aec8028043055e057403982bb2022103c803940d20160bfc15d827506d10bfea60886b10de1d9c3fd873105fd103e0ae840f27c64d42207c15d00860abc03982bb00e2402c168827b2002105c9c686950ec6256c52e8c5285ff041480440738086103c283840f008644ac88f84552242016c0ae807327c6112c2b2804305fe0abca439123200605ac2b9907b224e18e43f988350a1a44b217fc40f00860bfc895440f808601cc874912b0c8e24840ae93e320060abc155840f223d0cc63b1864e80e701cc021912b0662448422a911e8663010c895833100e6388c2b284b10a0f05bc88f44b180860abca439003225a447c57c816b290641ec8938bb118fe4a6a198c07300860bfe892845f223d0be62c28e2280e7010c157900305f2447c7c580e5225609dc17f912500e64484a438af912dd01ce011804700e63f4c3bc8af90ece276408242ff81ca09dc250888685f3010c88f804322560abc0ae82d1059e400c155802f05f244940c183312242191420784d70136442417f896f015a129446791290be236cc5df8972881f00bc65886891bba041457c4331805e521c9a2912315f212bc042842b0fe61ffc20786371bba1a2465842ff85fe02ac6ee42f98d1a03ac2508e8d0fea1dac4168507095e0be4a1e934522410be6257825100e2041425842b790ea060e17a82f712b5010e38686ad05f2057415580430306030479d803b251a07e49f1871b0a1d060e155815d082a1c3417c86ad059e0adc0478f1d0e0a0cc48fb91f90d9e47048f6939d23c603040c18f27032e42cc2a480f920c91b3e344808f1e3a3ee401380c11e76065c01d90b3069e184c3d587a50f221dac94c943d23e6478c8f643318e1a0adc15586ad011e3c7438286cf066120ce8ff84631f751b3e8e080c11e76065c01d883308c6485c85f86cf23fd20ce8e08f751f8a3eec367c551069e1b3c8f180f91e4d0f0e2a888ec86630be4335870d02ba0b3c15b82ab0d5a023c0218f1d0e0a13645e180c1171a3cec0c4803b0e3621d44cb828706f20c8c1e183310dee2fac5f68c9b17ad1c6e10c92ea8187313c17d897280871c343568bc302ba0be43418689056e0b241558c810d2a1d7c3b18043251a4f8c0fc81f12592030479d803b006e073c4cc828111221c6c061915f0f5e3ee238dcfc322c2482c90b80ed1112137463640c39e7600dc448803b004203040cb8b8d018614f42fd8cbf0a6e15cc38d40c3885a1ff43fa87930ed6196c323916310f2422a021c2f902ba1a0c34a87290e1a1ab40478bc30d120adc15580c30fee224448f8fc323ee482c90b802701da010c9638597032a0f0c419849f2426521490785450d2e10b497f87f3001a27ba021cfc3004e482c8fb9205252e124c02191fe923f320434186950fee22443b1875f123e47c47dc91f901da25f44ad897912fe25bc3688afe923f2f0c34186950fee224404780c30ec61a2448f940d0e37193c7de871b23f5247e20a8bc3059e4a5c96381951f2e22ac06048ed869e1982455c2171001229e8de834f214120ce5c68b7d050e29144754745883a20ca061c25104ce09ac38291bb006e01645c2927f01851ab615b82b90d5a4054129815d05f24f8c164904b0e8a229c454cf6508c64102453d04126a23c623a2c6470d12196c3d7886b1eca4a1c324935120851ab615b82b9209609ac386815d059e0be43449041114e265c3568f6508c61d148268a230cc21e942a885450ed63fc4823943d1c7e410a356c2f9056e) (ReplayFast.packedGroup 6 0x1da415682b92041019e0218437050e019c1c9837682ab0ecc15682b9204d019e021800905020a1c11886af02aa019c1fe81bd036a09820aac28104621abc14380431c5a0b9c00482ab080a0ffc0de81b5086e0cc49a2835f1c46523c1e381551d5a131405044dd98b22f5c3538c56884330e460c887917d90ff61558cf9008600241408287080a019c12743b58002113a173c04305cd0dde0218281291e0e8415c822480cf002415580668663010c1d082ad1c5a144a033c7110e2a019a15bc6bf1245019e11886af06ce046c06740438012010c1bb83b500ce1a0c014807f006e19ac01c92ef03e207e403892e905560adc210833108090dde0218377076b010c44b4377856e019c3a2926886e71ccc1d8837285ef0b6416d805d049900a600c802885eb4474881833b20f108963dd8b8f08c61b520fac6050c02156c65f40678086019c155819b8cd63bf2033c2ab00121c6c021841507fe10141d6829f00ce0bd417b893312da2574112821703364cc40fa8ef5156a34ac6e18ba11e3a05a424d8f9a833724cc4b5838b0d4e455c88e825f073643cc16785ce80cf010c15580090e3610141ff829f0ce61a0c1d68415042e0ddc3b18695056e142c02083b5232e4e44097819b01ae01840a38066876b29c417d88e086ef002415584050e360ffc1d680430ce6085c54b83b50e561d7c3498e5d06ee0aac00483ff053e10149c8839b00c609349f18e4509ba17f43fb83fc876b010c15580090e3610141ff8673075a085c34184150d2a0ed499886ce876b136415586730d0600241ff83b5082a033c35b871b080a2a5c10b8875075a23b42e782cf264a0de4a8b88e7154629c4109891891db105410b86cf83ea1b3a1bbc5cf02920b3c1bb4889a01619848294875954a0bec47c47bba09e416422e8f668ed32ba487c40bba00e0ac487d4043808602ec00482ab0cd60ffa398c54d08b5170e22d855124b90cc6a2181cc808702ec33580bb0e6249a4977805d01a607c40fc92e90d060024155804300fa02fc2029391039a510c34a8331180d010e05d873124d208fc977805d01a64ba4341841500120aac20293910bfa0e6402183b10b861a4c287858902c9170e05d873124d208fc97486830d2a1d8c32787450f75010e39892e9017649a4977805d01a600241558405272217f41cc85c31d5a1bdc24887452886143c2c785890a66030c9828875055a250444487690d4a010a43ac22f260a116c19b8d048ed32f8c17d89428e631cc433580ba8053004c01441e183c21da23ddc009079221d433f82fb18a6316462b8c0d0426249a33fc95b0cfe223c4bc47318e620024155840507fe01f43dd94b29153335c117845f19e922265ec82fb126d221e231845d243648842a0921c8c47084c45f87230c4522061da83fe90f30c7c65a4875926a0bec5eb486f933e24ec4ce894b063e255a398c2ab00120a04167828701761a0c3984833a0b61b4482c482d8a8e15448394821821a14da3bfcff31ff215147fb47398e7215342a791ca8e73471c2a891e88e5f152c856415982b243347bf845721a505660ac846308aa3de20accf7708ba430a05dc0bb0efe09fc155811b02b21cbc03e88210b261ce2410c2db01a63a4a397c2ab082a002438d82cf0df910866038421055a0ae4813845f2041108668b83b287fb40dc15c911681771dfc13f8241047e05649c6807d0556046c20a80090e5e1c4438a8717019e368405d92e905b64d140f881ff08420ff419082a3232d108620a800905560fe40b28ee90b121ce205dc4150e360b3c10180bb10420ff410b842090430a7c1d692831f0604548cb857d12a102ee1678d4d01762f0a3ddc2cf053e1eea3fad05f20a61154837477f82ea05623bcc0370ddd05661408241050e4e340ac841500121de43bf4745a5d24d143a2477f855619cc38886e08ef30b44342844d0e8b0e84156851282b30a1c1408241271a00241558e1d1b4205643a28739203a163c3548e508e8b105400482ab0e360b3c15e415982b24ba49a2937c82b30b3c5e183ad02b208bc0eb846319ad1d0661e82d88e734ba49388515180d0ece87f82b12021059636480ce82b310540ac8165054602841d983fc8e63105416d82bd0e370ecc386c097054d1c161d980a08de31c4438a80ce8dc31b7c37080ce8d9f4f8c28746ad981a0dfc62b465b9152412a31cca0507b230ca11dc23b18fa482c22a91fa8b2f46248c845139f46144c8ad8fa48a27115422b8fa68a0f02b405588ce8963056c0b380a088f7470441991ec883b31ac81b42ff973640f215dc6c905a9060e04c848c82df1b14371414f837e053a0aec41d0e8a47c2021d187231a12648ca402980363e0a010c5831c450026004804302ba0aac01093e3258a4f7c05f801305020adc22683a0804300240ae82ab03060024010804302ba0aac15d86831a9a0bfc7c5911f225605bc05f80c1007600a4258440f83f207c40e740298086002488f80210556057401480c1032e1a0c6a680bf007641ec349841517860624896871b0aa210b423d850f0fe6441425787670776302c3a080ce85ff00240ae8043082a0aac06082ff0742388c9a292e901b6103c5e142ff85fe0aea258d2e925de07e40f89443039d0bfe3358dbe85770024010815d0556046c6a686730a2e144405f80c1043217dc97480db0076)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c9e0858322962f3bb48d949ed93da46721d1ca41147a28ec1d18a3e95fb113c7cb8ed49083210462b838b17ad24ae420892b15e515762ae80a0918b02b405588c494274a7c60a49f1869646da4f6d1df0672445a4f3c1b100c1229e4539110935b042c192460193ce18048e148a3914631a24c8cbd307a230124acc3cb07c2310a3a3c9ed0e8e2f6a4a7c94f18b20fb44ff465398ae194c62a494f87c20f7c50943d798620f5c6414667a8a22ee45f845af8696253a24ac5af22490ab64d6895883830ab424a81c115f9137e26f84f9132116ae4ae84ed18b50cce19985aa8c73128433345c3a3de47c424b90408383129463d41b9838206e405045b99ade48b20c9c1930b7106f60de81b50141042e08589f08a5f14bc31c8b168a873bf494693ac88b7170c22d854f0a852ba6538888f14fd2ab68eb910d15d2126481a46558caa2ab24b5d3a9045517fe004826b1dd915762ae896a821f043c08585ff06412c8e4a08aab14e6194c5f74aab8cae3dc2371c7590dc529ae9c18aab14d52bfe928849b20e12bf6829849d244524e657e84f909be24e257ec93f09c22ff2229c45321a52be608d82d4953b48bc54e924e95db08741264a9995324ad2574d1d720612a5e01a8a96955f176450946558cae19546424aad8caa2a82555d3831952153493047b38f662c72554c4bd26a12a3677a8a8c953b126c8374a9b95fa50324edc9db2032126c8b542e385c648ac2a092308b5b16b42b14a99a81a0412330c02f0cc12a5e01680311fe52a3e5a68eef16952a368848d25294d2a264369472925b26dc56a8acd125a2a42543d1b5237611548d94a85826e4f5a32ac6550ca22a8a535d23d0a9e48e24d9c9b3125a2a3248ec0091a61246e48d891d226e1274802491d8932126c807491ba01244c425291448aaf17842ab43c5856a246a151c21705450ab626c82ac85cf0f1448e427985ce09e21e2c3dd07891f862ec87e094c31d4488d47af8bc61eba491c0091a950c260048308861f0024187430d80120c3212dc25b1245297610792948b37034c2cd4a59806a10b2159c00905651b760a386dc948b0b0438d48b387da22ca3dec02d0f791ebe1ed8ca684cb09943d74a279646291c180890a93b7459c8b28497202d23c636789db144d239647888e4870b0d241a590b0840f081c608838518ed23be73a88ef15350abe157944691df23bc1778a60945b470c854855123bd181e30382eb06022e4a274c01509d1136e54e8a59151a136c54c473193fa1cc2411cc8318c617746394731a8a23162251c4a3093e410224ac2ad249a41b424d922c855b125415645438a861cc491b44db89b6208a511cfb304d2445a501cd7322251d1e63c83ed14051c1e3a387068d5b1ab41bd8c1c93cf18044f384a32061288635f83189437276c51a85dd144d28565628a891535282630b80a093e3043c050425b84b61aba491c9230d5d12ee00e8191097527be2ed8c9893cf18048e349e597ca325c61b8c99063e305a4edc5df0bc6341a4ecc20d0e9633ba210c421196d267e6d78bca8ef71dec61a499d8ba631a24ccc0970551170e92e85c32466116a367c61928321b3a4b6c9e917ae0f9c5f8496b821a14e2367cba50ba6175451042ad8d9e4bb415649578bae174463c49519fba48b4231925692972c7459f838915e9250e22a91e690f32c7443c8704927734045b747f7966a161459b471d960e1fdc579427984f21c74597492d87b643d23f4c3e10fd124ae1c588411659248e1298dfa92430ec4190491f8132122a48cc3b106491eee0c587ba91db2bec8cb8b34912f16942fd489387ce223a43cc9c507be2bd219ac6bf0f9e222c1ab83350dad21d684c8b0890830e1c1c689408fef0f9c4de47bb94c6062437c47b396820f9c4e2427987c20f7c4ea426d8f6609e4895826d1f8509e613782791f151ece8dd911104e23eb23b4c5510a9247ca201d3b508051d16a1b931b02a91c1658e888f16751b565478a87155a2aac4208aa88d9f48b497690568b4f44a47e0827124250f6617389e707ca27c21e6c3d913cd0f161e683e313c90f062d392c6831b0f140c683230781185e0c9883085270a4c30b90048ccf124c83444958946125424f90508cc300cc7f6461785262eca300caaf23b6128481d45ff88220282031ca8500c515ee2c584488a1b224c286846508c24722286cfaf08be3eda201c163080510de1a2866087fb29cc54a837b150d034653d8a6d14a629fc0688a768033006412343ef800215ec050406380c625041c68b7e8767025c15382a5031a1a0c7c1435f87de17fa173c3dd07d20fac50442af855e185c1a290da85c706b49b190c6808705ac02142a1806e01fa0e1c0db1f2e02ee28b940c808705b413e40098556010c00493ac80cf1c1415040098556019c05d803700124ce402181c28573470c368923083873c74045817102ea173c08e40bb808610dc02180bb05c6019c15580090086070c15c817506bd02ee03382ab0012010c0e180bb05731c6c65e86fc8177019c79b80ba83870aac6f781c2856342a48ec91df23864a6c972850c855b124c83341c385720ab415881c2857337cc15c8d7482ab1bdc9e640bb82aa0b9c22a80bb055a0ae481143779a2e199c3d9913e80cf010c155806727590d7e80e81550da22d6a198c1b5052210a400980be85cf) (ReplayFast.packedGroup 6 0xa044fe934502da3d7c2c7858902c21b240eb861d075e248498d84bb03321234315885e83af075c66b8cf5045233ca171c9b9015223da156c62908b505765cf8303050219c41cc839304a20b240ea82ab060a0b0c97492c90a224d140b6858f0b1232940ae8c8f0a6626b44ef82ad004e1494171922912e1057639c85af02ba2bf2182c393082a075410d82c7059e2c9c18242e393be149407682e28a4b08ac77687ab13be1df403b92b301da1492182c16d0609266613b826b1f19217e22d81c119191dfe4ef80e50efd19f649b830717b1170e5d691f883a3074497d89988b5f16bc182c33313f90c0e558830512f60c0c4ad45a7a5d244245c8452595c6491491f867d21a1128e4b78c95060e312a0eacb9f03aa128c28b8be3072e2a6a251c39903ab128c33881d505320b0c16082ab10be3b2c292853d0cce267c0b683328a4b0de40b68bb103a61492251c1d505020b3c11f82510ce20a6420a82c305820aac28b84a30a7a279433382bd0b86264c2d344a38a2e27943338ca51762128c90a49b385020e54a47492d97ba0c1c601481797fe205c5ed48f384820af40b6803d0c2d1f2e05b80b9003d07560ea82c50a2e05b43e5485f956a2ac23e5cbbd24e210a44fe4777979a2f5c1e789e88cff1ddc140424b89a20364125452592c229ac29288f3125a0c1c3e589b3153d1496135827710bd075616383c903aa05b45e98a09050226b45cf92e924e22e7c11f83990cfe27ec67a8525055a1dfc75589de97a701cc5cf4a0985da4ba45f14305860a0c0462a48898e8e1dec504845a885f152c8594421a18215348fc41d58ce216440b682ab0a2e0b1c1e481d507ea2ef41bc8be324e20e4c190842119ea223c5eb41d588022e7c0b9816d02c24ba45f1839303aa07d421791e51fc9075629e856303aa145c4448bbda5d22e7a444cbe324e2094467a8bbd17a627a40cf888893cf07e40f881ca848f08c412386af13cd2f8e558851524e23f7a4f3c9e71159298e99982da877b0254246436186c20d8c1de8a630141267e591899e93fb24d44fdcbd7060e2fba4cfd12b13f647da3dbcfd108ca48f23bdc99f0f6e27f43bd499f93fa267c3db4bd3a18e3bb48404bc781aa4a9a500cbd914020f5461649f7879627da5e2cd1d24f632525dfd2592462118c7f045a78946169a5ded22d1dda4522193c72d22d1042e08583269773302461486c11a1d2bc6578848897672dfc1a583a0976318146b7816d277d2ebe8d4849b20592eb6729904c92e713e44b945c385263bb42e14baba45e49542a29258892f489c24b9058935b313c651830712e50ef605083bd13592bf614a8afc970f0c841994afda25a4fd48fc453f95fa14fc5c34ba5841a1fa2251cbad094612948f84ba19f8247d423192128b4f169c8948eed23e928ce7c48a3297372fc42f089e8970f425c89d4a33a46a150491e45c58bba177c2e28a3295fb4554841913695cf498491c854524b52a9e5738fcb0a823f4250ac49d094a47ba4c8cf6d18f20f2c62343d793220f5c1f083cb189126464c88bdc9413392460994c7077d237e46f90bc933b48e483a849b24a524ae2e8899c8b67062c2d948f191e22e9229fc54b0a7e4542301cff1093642da2d7c6031c920c822a1c02f2015043e0878322892b13045044429892a16bc8a6834d21010ff609a930c874724ac55341bb83761cda12ac1bf036e10a20c6c66b0cda06341ff8a1511860634190828504aa0e8a0c6c66d082206343358405042e06241428a150b16150c461825507fa2bf41da8a2e95fb28542c98ba0831b19ac50a858b0a86230c071818d04aa0a0c1fe83e508f6224422484c515f92dfe7ec8b872442117491e48e5884623922a1c66d050a28542c5914117564eb49f18542942b19b450a43159efa0c544a04a158cd628521d1c0090745291e0048a46942b09541418b7e905b28545cd838906f63092061c0c316691dfe416877e942b2e6c608837f18ed20b64168bbd20b5081e1038a14840b07e410283b4975b4104822849f20912eae0048a428a870a144a793ad0a86035c2254ba18a1e4f8c9d64b7f80122dfa52bc90f0152273a4d3c6cf14ae33a24b3c9670712269a369c74f0da52e6e4a08bdb07062f1a5c9c09309612e3e10d8f68970313cc2118fd48d4700243514b7f9482293c46e8a3b14a208443f44ae3a306463c8c94a8da57e17f24dad28326191ab635689b48887024c22149b5936a250252ac4ef09e6243a4dacbc507062f5a033ccbd00cd261e0aa92b5197d141e28392f0930b15e40b2496d894a34323edd2fd0fb640ba3d9d1df207e12848e542e585ca1eca4a7cb7f230a3ec2283c50714a921364c7898312aa25244c2884d130d23e60048ae2883f15d420f47038036037408543e587ca3c1237cc7490e06451a1ddc3bb0df123ae69285fa918b23144da80a711d5026e04d8a8c91e7239c4798f0f11f121ce933887311991ce64a7896c8e5f1ce4851872f21612dfe8e491ad1f5d0cee19d9198954b025405043e587ca2a941ee8a8296fb270c054890294b7392424443eb8ac218121f2c3eb07ca29c2148c2910179181e3038a5a950b1a0c5424a5b94b623a2534caa305de29a25adc26704e63e4250bc68327c921064208a9514e60e2455948d3942e02b405588d2942f285c0538982956323a454a83071561)) (q (ReplayFast.packedGroup 6 0x4d9c31985f709be073c0fc81d300f20c9c37f84d7137b162422744dfa6ce497c03c8d01137617dc1fd89bd030a137a4dec633039a2e3426fc4df0a72116c728407993764d9c31985f724fa073496392c91c4e130403c80a10b1e15da4ddc67102da19ac0b582871df92686016948913ed247e1a2947d0459242e966891f0399231e4858b4482af055c151436186c2043a44ac00916611a7e01989a0832301f402c82310d5e0c7400f8bc703221bf21adc35b04624f8a1d5caa5075619ac4ea43ab8756273c2c483ab139e1a7c2c989d28d3f272c4e188c70d1e26f21d5c619144a270c4dd88c7042627344ea889510c21fbc42c884315ce27444ea83ab15f2274a1d5c3ab137e275430c869f0d86272c4e385d721d627042c889c89377231c08d89c3160e274c1cb86c507560bbc9ea89ba960f270c4638213139a275444a88610fde2be673d89bc939b2b9c33589d093932724880909b0a3234a44e64ae7918e0c1c4e14a25939e271c27b88c6908f05743394661952e1982057c02d108e02ba170c6a505c214ea1b1c0cf06c60c824fbc02d045527660139496938b04cc097801f276a2e4a4d7c61d17210b9617289c51682276458e48e5992a25bc2768c8a8c0f2394303499f802e006c03f40dd8cde057202ac05501b9239647288ee875700241d540198b4e006424743ab875626ba443c99f110e18e24acce2309ad172e5b1865116c90f4e2e584ab14490f362ec85cc85cf0b9c1e98959079915de2bb882087770eec06748eb963e326c5a547b980121ee23bbccc911d516b63bb85ad07be27da54ed5270d4a2a0a4cec99d26aa43b22a3d0a92386151c8ec4a3588b60ccc54d4a31a1562dec58347b98f722d8a1c3c2310d5e3da40f6826086fb0e1c1be8b08916b18742d345ada61e27fa2d4d1090b5216b21afc27906bd0fa61f488b513890fa61ee83e913fd28761bd83891851190e3218bc88e3b388c140435f86be1c722dbc4bf0b6d26664a783a1068a2dfa4accb1507aa270a1e9c3d3079921e623d88788b9b2dbc2e68b4a8ca750dc15346158caa194a068c0d114e504560ff8115178d0ba630a82e892af17c40e948a392b2228a499c9991f9d1aee00486ba837f03040df873687b308fc9f1435f86be0f62495c3ff170d208e411895718ba24ac411491794ae2df49678914913b002444e47bb9fca523424641bb818200ec0dd46c995f2116a24bc6c90f750ebe24b8a9c83c307841aa42eb85d62e8a012c3af004a287451a85cb1461185630a8ede85d3238449982e9122d28ce09780fa8c7328cc57344978c72125a511cb5b14452c9e5378a8307a229c2301c60321652c5e1c28e8923411f86a058384875f1f841d74a5b820a296a18dc14306350dfe305928a866b0dfc19a4afd965e490c5bc49f5870a2a2c8d041a195c6068c0d08fee87a70fa417383d313e92b8e85091b9033e40ba558d26f23952a9e58f949d16992a964e189d1060e231a2e6c5cd139d242e054890a951f046c16c94c293cb27945474985921e2dc41838b288e1f1c4c387898505a90f361738bcb079a2bca1bac75d0bda0dd254fc0091e01029e0538af69537002457d48cb8156232a535c2d3197928264188aa5091d27c61c98f6893cb279477784f71221279648784f916e1229e11f8cfc848b04dc122873b029903ee11886af01f51dc65fd8bd907a22f3a1c2c385067f26cc19f877120f50cfe1a0833f21110e164538385223a0d3483c49b193ca26c41a08345224927964d889f1222d277e58b911093670d0c19e834521810ae615c922e933f2a9c7f14283a91e0a0a1d7ce4d075d16ae2d58c64840b07c410240e781ce41324c7c98f18d20c1c676494d9b9a438a334c669080124be6a682db081e02f2490c307129923ce60a8b910491092e26993c70495075668e81d490bf09049eb442f8a9e10ba3dbd1fd242611548fa445388be114a2aec5770aea157236bc2d905ba0b0c4f343b186c60ec406744d5978e135235cc80b08d11a1e343893f09fa300a343c4ff09f624f2235c29b045105760ba815c876f17cc96343658a4a523a1a4d22524a61154920415d86920b040ae8365145e14941db89b305d90ede0ae834905820d94517852505da05741a482c106ca28bc29282810232523ca4883670de20edc33f4365a302057433883650d722dfc1dbcbbb17121a9c31543658d720bb428884c50a2e1ae4343867106920a04a47949106ca0d9c31986310142033c23583b68d734fe41a4467f977e16be3db845f08c23faa1a4c3490b5e0bb2315c6b9125d16be1a485af171205745d9847a88d70a049a2948f29224d2c262846b06ce1eec05045af869219fa292d2e90a490d261a485af02ba18ac51745afa7ee05741a486710e721b5c161888d0a224f8c2d785a68e730a649fb46d78ef611ec315c5890c3b3e5c06b80db089516be2c48e228693145c1a482ed02ba19fc517434982ba145c2d78369058622445178d1d0c562f7c0b683490c3918ae20a8281059e0b449a288f32511187686390d908c63dea2d7d2e90a2a28bc292d345284d13d686b849b1ff1137e2c093e68977137c4cd84e119e10ebe67485cd1a250c16848832084534ccc16b41d784ee09ac7c941d5978a49d427c84f512f106663a786d682bb2e7c18181d502ba0b0497485110b260b1410d82510726) (ReplayFast.packedGroup 6 0x2e4497485a90141048e09a83fd027615c42188158814b1e8423b84a680d7065c008853d000a1e2c07c8a7511c203ac1098a8300d61a6c9f583c9249629f4036c5232a5101ae41a852d0dd61be2008ca7900d6250403685190b1629ec28d851d14fa389c008406d80d6250453a88e109e6084c075862110b2210c03680a50b1629ea052c56522024c6c9988a6c80db29d453c842311c213cc10980eb0c4221640358941108618642c58a7b220229b41cb86c5245645b428b401180d6250453a8a7908462384279821301d6188442c88430b1629ec008937314da230c1cb86c51c4645b48c09218802329e403589410b1629ec28f8a830e9229d421188e109e6084c075862110ae206c42c880b10ba186430488b1115e10c421d84330872159c53b806d0146048c0528765002211b4435879f0cb21ba434486770a2e3b74433412381ca2382036ca7514f2108c47084f3095211bc5c882e880d718640a78a7914ea2384279821301d6188442b881b155601ac54e84f30cde275c51d406b8d9629d453c842311c213cc10980eb0c42216441e8619042e154c28c800700d629f40c58e27246248ec2ca850f0296200426084c5047235a2035ca7511c213cc10980eb0c42216441e8a790846154c28c874f0ab203e4445880b042e065c45888af0a36148453d806b1eae10c458c8a7114c229b2035c1170c961b2c27982130c422154425885911161864034806b00da1e7409183790f1606643d087650e4611dc0c085a0829f1b2c53a8a79084623842798a7f042603ac31088551096216441e880b029e119c21881670b2a24c458c86b700c6487a0b3ca790a32154c54e85f314fa304c2aa8cc914dd053e53a80eb029e29e42119238829f29d447080eb0e9e50bc42c888b032e14f409a858521c229ec00293f30f1e1ea43099152827b14642b7856b03ca04f40a0845713c25252075c5d70b7e17445418a7d14f2492c1fd80091475037e53a84f315d20ba41e48b2707ca1a0c14c939b25d2171a059d3bb1109027e500809f13f20f2c4f5409f879e0f7c5e7409b8dfe0954060408185821b5a039c00905c900c600e8015053e0b7a013c16702b60a42007d10f00e6456400791ab2362096432380311f56009c2328076806346c400791ab0062117c8d240318102443c016902d0062427c7458056810301cc8ac91b10c8e443c12c800f235601de0048da30b39003e887807322b2469415987a3250e003c12991b100ee3eac01b81750dde09fc8b88071059619248d340778c8e0acc3d2876b0f464a1c129800908c607ac77980de801f003c816807322b2443c12991a505662ebc25287a5235e1dac31494430a2e12f434491a726b646c2007d10f205a00b4039915904a6002400791a50566131c3d591710f0602cc308808101363bd471e400fa21e01cc8ac80e51f564694129800924ca003c0b58d04801f443c0399159234a0acc3d5878304a6002403b8e39274a26848b880812352123c77a809b1b66003a03bd10f00e645640728fab234a0acc3d5878304a60024932853d032e027c0b5909f0a9a01348d791a30e2e38d2039c14f236203ac34691ab00ee01cc81680e51f5646948878175233e016424187a50ed60c1c344826b0012145c13882fd234e521c2278baf0b0e4fd43288c6685fb1154a3983030d9608fc3564271a36203ac03b80730d1a46ac8d28689060e0bcc5d48b9508aa2ebc51c91a6829f46c4075868d235601dc039902d234a443c24187a30f6a0bcc344800922e208848d48a390a22469c9748455173d01ce8d880eb0d1a46ac03b830705e61a24004814f00e60b1428891a302ba4ba493c8b8880e7030433984df00e62b720a7c2c317860304664867281d701dc88791b104d600248d2803524da1eac3fd814f235603ac22f902d0bfe10ac24f8493235e46a476694851a09053e8d8910f04d64694004926d0f4a1dac9ad91a70f561fec0a781751c464a7c51c83650ef22ebc17e414fa362443c13591a5001249b43d2876b26b6469c03287ab0ff601dc7458fab01ca118c20d8223205a14f49a2844f147213148d48499235e3ffc138814f15ea0c5c199414f82ba03742858605017202dc0a749cba78e290c4e4c2c30a4909c61438a1280ef469413880771f5646c4887826b001249b43d587fb05fb05ac17e427180ee3eac02c8e8b234a27248d784a50932127c81691a9235600dc964861704e1272603b8fab1d16272481689cb011a022c37e49cb80ee3eac01b8175233e38148d191a11ce1272603b8fab234a3a2c04e84a1175e46ac4c9944304e3130437e4077a36209c488791b10012390c3d5877d04d601da4e3c04708ae453a308d02d221e46a45d7861093870164150427188c6469210fc2711c86117410f49c1843e51aa4dfc27108ba011c4ec49bb898a1bf2491c5a322110bf684f82fd1b0a341422a9483234d1136004868d1679026604c86fc86db046c9d68d4d06da0a9c974844c86db002408d88dd12464eb434a836d0a1611321b6c6951a9a02fc01d8f1d06da143a226d3ad0236353405f803b1e3a1bfc0048a43089a2dfc1d08159069e28ea1b6c0c103121bfc9f180db115622d4960824d06ce0db49864257825e3b22022c04504ae276239ed3450319006e00b801b171a4ada2fbc633006e1cf226fc66b26ce144403cc6711376))) (q (q (ReplayFast.packedGroup 6 0x76c03890891bd20024932853d29664d148f1866b0a16131422d8d6f0df9076e872826b21110546867821f02a243520dfc1db052105460a88ff90942079c86d415180b637a401b815121c6113c0a5866d037d087e84490cf21ca1a24102c035001209ac11593a726b507ae13b8c0b10da4d6a0f3c49b161e435a0dbd0e500121a2410f8e4302ce43543d587fb21ca37a4867841b0a7a28e49a28e2321ae1314285866b093612647fc90e30c0a06dc45541df8376079c0ef81d50942124c24f8ff921ae438c16282c3258e430472485ed191e1cc20f3c1bb089a43920efc2ab03764224872826b27e906ee22f90e48333120c3d587fb1d1a433a03fc02900fd064626481db0f81060601b940082cf423400490cf008b118c02241598656003a0a8c49f0932436c86b814f897a4b220a0c5a31b66007429c413d827a178c2eb8a0c827b2abc65b413b86be2242095cf6b1f92126c7ed40c5875617341e680c482471dec14c8b88823b1cd469d8490821f05441b740f981f22ac48f440f981f247842a291c681f349bc2a091c480af010c02b40eb940a248446640d1a93652844d5404381a21abc118841500860bb206fc25d02d2096a068c6af0462034422286af046251ba068c6af0462519c0b5818c819305b40c640a389be24ea04dc763269d01b644d870d039500460088a7280bb062454583be8037062420885930b16164400d812f026612c45e3806d038e1ddc52d931b197e17ec9d989c500ba230c191406d8b26006c0978189082212c40998bc70a1e4ccc0b6815b02d6085c03681bb24ee0fe404d88c300c24e4404a81c111f1026e3398261031901b62c9801b025e062420884b102662f1c327850f266605b40b5858b042e0fd497d80fb11860fd419188c1065209f4068401b8b22164c0c48411042e006c28b850f0ebe1a0403682bd07321b7c06d812b275a0fd40e7406d842e10440c485910036164c28b850f0ebe1a0403686fd01b60354260809b1e3a073409586c5054a4ecc2fd830502a9026e2c9801b0cda145a036c01b0b26145c0c6930d028e085c7b486cc803716442c58593042e01b404d801b0192028c66485fb130e029630e940c814701b404d80a5281a028c3af94c2814716442c980c9042e01b404d80a5014617ec37b940d01be230c1cb81491ed208740c8828c81bf10442c885930192085c036809b014a028c2fd86f7281a162c00d8cbf021e3c8419184cb0dc24c3408e899e814706241fc85f32766072c96380a2814b162c0c482170149032610b85930b161644036809b0036062420881cd039e50dc1fc83b5258e328433940a588220ed200dc18926363324052801b0a6d029698d8411112e17ec2d183c7076a028e2678a6b09a1026e03685910b16164c10b809b263602940518776814b4c6c0c481cd00361bfc29a844b0dee055454c9364814701b404d80c903fe162c2c8931b1992164c0c48411042e225c1e38443172e1b849868055225e029405140c98b16164420882171041026e03681890822085c04d86fd07de28bc051409b80da16442c581890822085c0ff809b039a1bfc39b844b006e28bc22d80c2813701b404d83f90b2616442fd83bd197d026e0ff85910b2606242088217039e072c52d81bf013632fc01b85fb0bfa1bd49d982d30dc101b62c8858b0b26062410b83f52126073c3bb931b00da296c65f85fb276638ec716406d842e0fd498f909301724a0c1d4858b0b2206240e785930eee4c6c20880db178e0c74064806d0bf61bdc370866d13ea2e22036c5f3258e01b2064c735099619c46b440a58b2649c42c58e6d02ea34843938a9f068e2ae2051c11b025a32c2036c205099d01ae20684091611004653a88e109e6004453f84df0b1e2a0c53c85dd0846164c85581ac802300440358a830bf2048a035c06b002229d447084f3042603ac31088551096216442185911282161453d86bd228629f42f8812280d700440358591128101ae53a80eb0022037c05280f9032e14f4002878b106a01ac036852a80d729d447080eb0022037c05288b1115e028c03540a58a32065c29e80050f1620d4470821314fa4a4c947924b1c4e1a6c1e493eb1505028e0a081df03ca1d3c07c81970a7a00143c888830f1613cc109862110b6054c42a884b10b2222c05284250eca028c23c80ef26c2118c34f93f2814b15a409d86bd0e9e188442c888b101614f42348069027a268c3c083fc80d7004428c81351f32065c008853d01be00143c58835014a4a4c03540a594ea2384279821301d6188442c88430d7a15c421c843b0e9e004406f80f9032e14f4002878f0ff21e343ea878b10ae206c44588610c1222c44578523014a10943b987650db603240c0838f0f3504f631088591086215442591430a461bac40581df03ce15a4203837f08ce11dc32087a08247065c29e80df000a1e2c53a858f14fe03ac09a8123032e14f4002878f0f5248ec30991368247161453d859112821af447084f30426188442c8843116222bc212813d0ac5037e09a8a7511c213cc2c785910b0a29fc4a08a7b02f62164421888b02460de40ba887715020564218843d0a323e6406f412394ea2384279858f14fe16444a0817b10b2210c2c28a7b0d7a04d410b812302be053c21886c726e629b20a7ca7511c213cc690850f14e20bbc529841501b6) (ReplayFast.packedGroup 6 0x2d44a4185c10bb62d242d983aa8467037c44a41f381be002459881050ec642cc9bc81918a1642fc0c884551eea4d4485a4105820a42e406f81bb0945041606f810503e6145c28880d110762e420f9cf752166037c251819188c642fa082d0b301be04147ba8511097a42d422b84a2820b42f406f89a501a209449fd827b03e5037e0828f75216608cc06f90bd094a126424f8ff1216e42e496387c1191e145a06fc1910ce208cc85f8285217201e406f907a850b42fc0dd844c846719ac0c8c1051eea42cc0c890bd094a126424f8ff1216e42e401b86ef029e3c2449790b5217e115411c4191a0f642fc0c886890d1a52b485c40df84d604147ba90b30012180c55490b502a2115406f4191a17e42cc10290b503223fc430184a129b242e20c8c007020a3dd411990b3050a42e424990b725924e740c84285800e18a4a218d6f137508ce85f80090a7a156c85d81510d2e04a40ba90a0820b041413b90be820b0414859800920f649b43d5877d04663fc430180e5094212944e390b9217a536485a4233801208cc85c8461296108ce004907b24da1e8c3b38233217a126485b92c9029e12bc14790b48467136403480090c5201e4349836d217e0a1c23183790e0904168598105058608cc85c8461092642dc96492e9047108ce161908f001241ec93687a30ece08cc85a8457050a42dc96484af051f302c85f42858f6a00241108253859208e2119c14f216e126485e82018cda52b2082c009216641ec93687ab0efa3fc4163860301ca12844e38105217212f485a41f3a16641ec0a88385085e0bc206fd0b327ea3bb4301853d0a8a050485d40b387d22bd45eb83e313d1027e03d8176813b234c46383aa810b0a641df81f90165014651687b8809b28bc11c4043890a0542006c57329b218a407186e31ad1001e04e80070086003435782310822105413f84e90551001e0ba86af0462104c00382810735001e35782310502001c20a8050801b001c357823108261054006804d05020e6c028c5910c0d01360ba800d80a20034357825f046209fc0218e551afa37ec03882cb0099014600686af04be001c118841506f20ccc13f804300e20bb411c845506c239e4705404d878a014474c40438d5e08c420a8285031a0bb2006c007082210540068043009a02746ce849b1e46529c163404d801a3b1420887430d5e08c461e84151cd200241658adb073e51647434043801a010c734809d1b3a105420894a71e463b14004804d01be38a44d08197013d01360068043082a104473494a71e4602746ce80851d8a001c3578de3009a1e0c3d582b31c51027604e83328087010c144800d0d5e10541198009013a0b1c3cc40dd80f601f400f400d8d5e08c420a800d051e3a1c714816d04fe3a9c19582e8801b0ccc00386af082238a415987ab0ff600347ac85311e9a1c5c1ff400d9eb21abc0038e2905661eac3c882531bc60ccc0178231040210440f98415069e1544174827f00ce037473484010596065c00683c486c31a2435786470826196436580628667010c119431b8c7a271a0e4cebd1d86536475c406d839201b207bc55101ed0a2e3b4921081ef03dc34c828a862f0dec1898350860b00244048a428497092c93842578d1252b20a2c14504ad0bf606a848685e719b40ae42e58792222216fc31b28590b4e20f853684fb228c3b8427189f2138464e425d8ec6375a12dc09d0f0d09662c98c5284ab0dec4a342398d4619b45cf4223918a0eaca3088dc843f15e430e41a183422b8c81d819d2159019e160866300cd077e96c87f11965076e0048a26837f314c2808c54837742cc22f90be83332ad41408a4282cf39b42c4927082a3433c0a880092112076c0cc815d21ca06ec86d816708c611547c090d500e209fc8f181df037e49920efd0cf21ca059c22a90d50376436c0a8819902ba118c7c0807104fe28e486b8499295a438a0b3c1bb21b643940a8819902ba42c48679089006a00240ed822b0f4a1dac0b390d5173e144417e93e282cf002486781db21124fd40dd90db21ca05440cc815d03be3e041438167139628e427a41dfa19e422401a800903b608ac3d587fb14b206ec86d815103320574038827f23c606fea56845a837743940a8819902ba42c48679089006a00240ed822b0f561fec0dd868d1d1a3fe4162833f17dd0666867815103be436c0cc8079036e3fe20ccc199037e09fc867815121ca046c0048de908aa435471191e30af219cc37182d50d92158c2e541bf837e43940ed8009219e01c49968a42837f43940cc81db0012433c7c08287037d06660a881991df906fe2318a42833309440a8819921b601e47fc81b7037e00240a88907169a03941798f8115c209ec9fd41bf82a201e47fc811b0012433c6f4849b094a108c33985170a22435c871875d0bea18bc25e84c106c223b20ccd0890012433c0dd819927e901e633985110a2e01e406041b78ce6144428b80790a0d066686781510942124c24f86731ff2435c87183b70181054633690e5001205447c090890332436c23294b08333439400481511f02390c3d587fb036e088c867415182a2087c86a415182a2433c0ed908921ca37a40cc8ff9006e08e422f8a0721b605d40b8815f04fe00249a291e324ca13140df845a847342240f3c00927e9066684490e503ce436c0dd819883cf)) (q (ReplayFast.packedGroup 6 0x142c26f884680bf085c31a872d137a000402f814d24fa4a220a6c5890891043e2c7844281cf16242c9858f09be085c0ad816b02da04cc1bf81b3035e06240c381b103164ed41db8e23031a043c31a84650e560a5413e814d01ce2132087ce230312137c318851109863a240878496876f05b41bf81b1031206bc0d9816b0b26163c26f8049076e085c0ad837f03160fba1dbcaad08ce2dfc4ce8f4108f50dfe099812f0b12085c1db8bc708720dfa233cca50cce170a1bfc16b06fe18a40978133076e4ccc026446587de07021bfc58f025e04cc1db933309be164c232902506fe0122232c12f02660edc5e3816d02d6144439e8133025e4ccc0b6816b059a08e41438999002111367f49155137e4922219c41b08660bbc437443ba6660a6c21d444580fa01ec1b0444398ba33441838982887b131402d836088774a0c050443388662f6a21cc001089510ce63c8c6f18e230bc3ee8c108837106c0048ae48837106c3368bb488571b148b6441f9a3e1a5220dcb99060e249220acbff096e3422209cc0b008e3f5a19cc6d1123d0cde08d82db29850bd617a833902a20cdc007433986721f32208c3ab041a082c4814027971208e466b8cf308b233d2003c007004d02660038098881b001c2214331800e0cc2203c0070bed0d8e00383628577001c15d43fd800e15da1ddc00707750ec600383b087df001c50443e9800e1c3a1f1c0070ab90a460038290879b001c24a410b800e042a169c00705a5059600381648373001c0dc41bd800e06f21dfc0070de10ed600383b4876f001c25843b3800e1bf21cfc0071155018600380608083001c0204001800e000216ac00705a9040e0038102857b001c15e4261800e098211ec007047908260038208872f001c4004203800e080a086c0070219033e00380ce8143001c050438f800e20821bfc2390c5607645dd84230bba3d12082c54d02090cce09086a902a10bc61a281508567001c192801d0e050aa60038443055108ce5208c9b149506ae1cb86c522da3bf47df94c282af0c0448a41538bd624f205acda30cb1021e2c98ed080d7185432a8a948093012405a82328093002405a8087169e002405a8907163e0844024837915ee19ac5a894550fd6222c0358b0d0d4e298207ec015066503461fa8084816b19b405a40c5800e1b8205ac15d0091021e0248399056501ae15983930091014e11f93d305360532024c2b3050e0bc433582f10cda034415980c5032e0bc413f823120fe01a400488b91176241c58f8b3100d62c34108804901363e7c2c484d916862d1c30780cd0d8210cc9ba8143108a21240a9880d104e014c3e9879b01de11a425a835d010e03f4017876d2749012600482b31662241c068807b018a055c178907f00fa2d2c27e804906fe02d2024c00905662cc406882f120fe4ba4292850f225e012439340c585660344178907f00fa00241c780db26660ef41cf850f0c9e44bc7568c811cb206ac33680c50092476a1cfc2f10cd603441c7858f05e2026c06d8b83001219b458f8b3116a20eac5a283e70bc2101431487b6871f0acc06882f100fa4bbc336800707661bf21bfc00700fa01ec897850f0b16057c0b88495135d0d8600382170d6502d658f8f3b00922d2c5a8888f11260f2405a83aa85e30bc40b5828705650cce00e846a85e308cc15980d106c2086c178851125d20a6c19981770db24a0a199c2f106661442178c36101a2162430e84a305e2164c2c780d1281a263c14a837f071e317c2d594ff18b50e3e1838bf919d61a3c66d437f9316257449b898d069e51121b0c51705e2263c15980d1094607541bf8361071e31945ec8c5d1046318c96e83b710b2229c4458c0f0f62162c633438f856603441838bf919ca0f848738ceb111e3efc1bd8c2086c30acc068895d126e26241f090e7131a223c7df836086ff0754178898f071e19f41bf895d13120f84873859113190e3e178898f18ca2fe41f0838e86ff128c18383bf18c50bc6178858f073e0dfc4ae8c630946145c1dfc585076f034462f861d17c2503462d437f873e19f411980d1060e0dfc1ef83cb11a238ec4aa437f85e2163c1cf8307131219f42c8837f13190e7e178858f046603446328bf9071e0f7c1e58a1f1c7631021c7cce518ca1644675837f83aa439a178c2b305e20a1a1b0c37b12910bc625182f10666144433e82af069f13fc272898086670acc03e807b04660344974868505363e0c9418171000e036c34280a110ca185c45a92890b12145a178c007056601f411980d118ca2fe466882f1198e4ba434283d901b60a6c7c18c2106f6098c0b8810c85e333445fc8c6513160acc25180d1095e139c28882f11f7e08fc2818ceb0712151a178ccd117f230841bd8a2c8597217c9f242b3934a19b448e40d181a219b447c428f897a1122142c5cf0499087e0038171047907ce003817102be08f40c482908377001c39b40b5842e02d20c8cd45156904162a5815081bf115c88a400d801a06ec85c400da16604140f980df00122cc41198191217e115485a815129b2143c26c85bb001223ac47c83790da226bc10f8b4f0b060032119c009154d07ce0dd90b9040204120ddd0b30376037c004896f18960c049fa907a820b04143368105216642f406f800903e608cc0dd90b9217e2d2c287846308aa3dd485a84bd0cd6) (q (ReplayFast.packedGroup 6 0x394113885303d2108c4bf41058e2e012424d810f028204146ec410f8e2e373c082c1c71c69039e75f81410092126c75c40a385120f24163408f88aa10b4955843e8097028c16282ab011e012c001860d0c1205740828e631c323b844d889e30f461ffc0448f1725924ba40738928820b145c28892e901cf16244b140c38c16182424c85e48147023c025867301464b2497494c281470024060860b0c12028a05bc54b0aa2377a047c08f0096182400480b70a1e4ba43368472816f0024336808f0a164b24022860f0c1618340608b5716aa34042c0858716be2d4c3528b5c811f023c3b19029011e3b840258e63008a0b1470c8ebd006a4a943d187ff01123c5c7cf92c8811f3b840258e63008a182404782c51c323af401a834b254a1e8c3ff80891e2e4b249748152811f0024307860916b24ba4239404b80120b0c304804b130a0b0c048939e809700247168bc30586183c305804b0182023c28592c9020a2d5a047c1890012183c306860916b22da406d839e80970b0c05b8009011e183c3048ee101862d6402581811aa6118c79c40c3813638b205bc11b0012183c3048b3304ba2cea022c60f0c16182479e80e71aca01146d28ef70012030c3448f5b08c607ac789814f016e0b0c5e1939f16762ce4082c6f70e7d030e79e80451b4a030c05bce6f1c623cf40228da500123bdc0738d6504d202dc9368f130f46053c3ff80891e55030e1618078808b38c477b81051e563cf40228e6f290e3c4c07380b71ac9011615a81051e56039c6b28ef70186039c6b28f3d1472393c0228f5a81cf043c7ad80e71e563bdc71880350ef239bc044862d1031043e6d280e71e56041677b80ff89360122073c0e7161e3cf2073ce311eb63c4c77b8455087e200c3b388130fe637c452c80e71e56109c0448da50ef239ba073cef701ce3d54252810500ae3692073cf3d1326510c26083b2818702dc78940478c1e183402384570881026600482690455025604a8098816f002401a860f0c1a09a40238457045603fc220405f880a04ea026c6e30ce500f622784c9072d009e013858f0b12013429980e7055a030c013858f0b12013401e850b00be4b540ec405f8186039c013858f0b120134299803d0a1602dc02f810f171e02e410f82a103e6016474e9324821f163c1c982ad12c1017e0138217009a18a407381cd1062039c01382170c52030c0e681f9016e052401e850b00be2e4426b815d171e111414640b7804e00f428582170b1e162402685330c52039c2c984df016e073493e82ad105a043c4238aac816f030c013803d0a16163c2c4804d0a6618a402f80e7017202dc96392831722051408a840f088a0bb208ac0b9037a06d41fa83210229051601e8027018602dc05c850b01ce05744da40c3804e00f4285809189be19ca01ec03d004e1444061868301220134314805f01ce16242c9858f042e0b6c0a281490b9e0ea45228bc303a50516485853309be0ab4103839b028a2ab416181da807b009c2c78589009a14cc07382ad0b1e009c28880c301224bbc4cb805f0dba18a402680e7042e242c2c9882d030e05840ba83a906c22f0c01e418780922ab43bc82868187009c314804d01ce085c2c785890a66164c26f80c3039a06240c3837902ea07dc4f882ad086507de07380270b1e16240268533055a163c477418781ce009c31480c319ee085c0e68091009a163c2c48533030e07b20a2c295105e2adc6698bf30716474a061c091004e0134073858f0b1214cc06181f7028a061e22282ad11dd05162c780c3004e06d40c4804d01ce1624299805f09be0ab40a2847b047105164c88bdb17a20f4460040c38122009c07382170a220ecc15e81868123009c31480e7042e07e40ff840f039a024416283308123039c0138629081e085c0fc81cd03fe163c28885890c620134299805f09be1a0c0488407171a4c341ff82ad01862a6c88583b10645024607380270c52085c0fc81cd058a103a026c02701ce18a408f8c8f09be024431485890b1e0132048c0270c52039c08f82c5191d01365c683ff0a6e50da013c0e7042e02440af80270bde323c08f8037058a06ea013c4df0b1e164c2c480e700be01340488175004e085c0af8037037601241628533070a250420589fb15721c9c27986d11756205a013c049042e02440af83ef042e02440af824909be164c0ba804d01ce08d43399093004e267c5918841064a22a2013c21701ce013426f858f012219cc84985890a66057c2c9817500be111403e822f004e41fc99983210289009e159802684930fbc1d7422f8b4e3e72048c04d00be039c2c485930b1e137c12485ef0316323c71b811f07921ca4517873f0b6a024498d8673017226d4652804906f208bc4a08bf117d253545f3422f99ea08bc24f894c8493017c51785930472017c2d384df0b1e01341818ca501ce085c4f886ad00921624423853304c612ec8ef404d80be092404d804c849305d42c7815f204a16ec3b18d5500be162404d86951f3e04648e884e9049201540c883a903721b54393823b0092105c26d41198ec61a5404d85930231061e1c3818c829b1b44a5b803e80bf162410b83b500be17bc10b81f707de039c0fb821700be162426f844f00b605dc314844903f220fc423405f8b12085c1da85890892039c0fb821700be1624227805b02ee) (ReplayFast.packedGroup 6 0x114002802f00163b846c38dc5008e00cc044869100ea1584984855f0aea1694067408980163b84022802f0096361c0028dc5295a011a03ac0490006002c7708045005e012c6c380051b8a011c31485610c1200240518a5716c2389c0878b74808f3bac24e8505102a20443b787c3008e3b942a08526808f38fc7698047087e3bc2023c16b1de211746a3400b805e03fc0258d93008a000c01780051ad6002c2a58d9b0c5218246cf816b1a5a118c0048b3a8017364c304800b1b3618a42b0800916c1002e307860b0c1a126402387f30ece1ffc41a847f08fa149c00586371b2e111c64f40478932536c6b840338d261c4c339402f800a041402580451b1e3b646e780471df63c5c0198f1f005e18a4792807508c6022203ac60d0c123d2403a8caa808f041478b80450006012c6c78ed9000a373c0198f1f0c1218a4792845519262cec0558978806714c43f9876700663bec023808982d6353a019c54b0a621fcc41a85271c7e3c6a002c1050006012c022860b0c12045407380330056001476c8551011e3bec0448f1f0a62129409440898b76045c314808903920674004860b0c122dbc5b0895707550226a2184c50c5218249ce8009009206e452b4005808a012c00181050066045430686090212001429e85490a9e3b94775862901124aa438b86910d26225c06780090aea2da2044c0450096000c082803302123acc1a68115000a153c77586290c1203da002c0e70066042400287a90a51001608a803301ce042408b860b0c121e3c3b7884f1b563b9405b8eeb018620640448e5b000a3acc2cc90950c5203de0048b00800b06741a6800481871eb40848528816f182c304849d22b900ce07381151b0e363c01987a9001220a46b840338aa200cc0478d8b0c161834304876f1b56365c06186910d26002402480a30932366c2d280cf0afa02dc22440c38c161dbc6d58d97109e1f143c788690aa200cc0478d8b0ce61bec0618d9b2552360c1a680f71af2044c2ad85730a6d039e6cf813b01ce3c92094c1290ff104ee2a88ef081cf039c7784129833e142208acd931e2e3b84084c55101cd04160258045020a364c7708f39005e04547998e190252023c77f81090f52120a094c5510a8a374c11b8f2e82131dbc2938108822b14c43fe87ad09063862082c0030012041488489f301460cda082c003161e046c004860d020a19cc37981150c6218a40678129098204ec4868f5316d504ee08d82fd0de618c406786290aea194c19b41298c1e18345aa857515e1045628b810580060024022860d0c1219ac0828b6916ea043c5b0858316e61a9c580410f8d562c02082c0030012183c306850b0c662d540c183bd072d02de2858b688147183c305860916ae142c5b74003816e3ce405b80030096364c770804501ce3c5c01782f31d42023c77f804901460414084c1c51e5d0416155869702523862073c49b0a0a203c73e40b785e6011408780e7016e012424d8141020a3a7c08a8eb8820b0504073810f000602dc024849b094a00bc1798109020a3b1c04781c91d6d0426754808f027504160a080450006043c0738341021245cc7a1852710721e4c6db8de5020a53647864105820a05ac6af41098282011400180e704ea1b4408494d9028a45cc78141458a4e1a5c41a887d29910506073810f008a02dc024849b094a0bcc0258f4f1d463c7c13a86d102123c1ca4382c6816f039c08782f300060124252849b016e3a8c6fe8e9f1d5217fc22a813ba9b23a6a05bc0e7021e012424d84a500060aac022813b1e9e3c9471580b70f4620d429391731e8504ee073810f0092126c25282c10792000c155804504ea1b44084813b1c263894a6c8e0c827709d436881090092126c252802f0e4a078c3908345016e04a475887a30f5218ec34b87b510d21ad438488990fb20e9c9798e671cca39840e28e5e81cf043c1798003055601147788e950da2039c1608e071cb600b405b81291d621e8c31d86971cee1ed49798ee5073a498a073c0450006043c1798e951d66039c77581158682105c304862917b9039e30586090e02068c07388510bd1043e022804b0556000c6c382f31afe367c13a86d10212362c6b884370252118c34b8d2d2906365a084c455151210fa051cd931e661294770400385e6011402580a31dc204240248d870a7a0aac74a80031d66105c08780a91c0e099c05b87a70f7e095c187410f808a012c0518e07008a012c0518e950a7a361c08480031d660d0420b8ee10556182405b87a90fc604541f886fb073a18a41eb4003809216ec15580030e4a1c841e482c11c0e396c0168267016e1e8c3ff80891db2129c0a0881d1dca227c77886970e120ce2084c04b008a028c6c38ee10a7a0aac775854f0a8237147728109009217742ef849d1db2043c0ae8e951c0e099c1a280b70f521f8c08a8eb30582396c04180af01ca05ac6a34115882e0fca073c2ab0f5a381c05bc26713ed028e2a580a31b3601242a585451e7e02dc0848f330a7a126c78f80e7021f1a4434982d281cf3ccc24d8f1f01ce3c1c0ae8ea3020a05ac6ac410584e6039418d804681cf15cc14740a3814608046c940a38a8a028c1008e631e5e012424d89231e2d028e2a285510a9614f415580030e4a078c0ee87210106028c0738717020a38646e9816d02d6288c7508d53068a))))) (q (q (q (ReplayFast.packedGroup 6 0xe14343894123be47748e191d9222e0ac432b842510fd061e3358516830b08d402441838dc619ac8c087271ede14320c0c73328260c920b2c3ab033e01da0acc0f9016a14fa0abc38917fd053e14487ae8253246406740df958e2b442ee8ac0816b0d140ac40a384d602d204cc5910b1614da03bd0a320f2028c7f780771ee602648548009009203940a7849b01be429c58790a4814701dc094804702820a1c33680a2825301dc7b990af08c60a1c18140ed894a012205bc1290ce5026685180990d1a42ba04cd079006a01dc7b9846101da053c04c87a70f7e094c18640798942012203bc04900ee428c03c80b7215101e685780790d1201dc024806f214641e413f8205214a28e4853849b00ea3fba03cc04900ee428c3398079011a3fbc24d84a5214e42b45548717214a428422a80b2816f12842498fef0302429a03bd0a300ee02dc85290af0d12081483c40b780b64d44a4080710296162403e8157016e3c4433782390a4a036c9b782c106c21cc4850415780e2428c03e94810b12052c9a890af08be42a4554843d02e201dc2c2804905222ab4337860480ef01dc85294810b1202da03bd0af20f2191413590a308aa00d42ff8077215202dc314872e816f145c0ea90a880df066c03781db0b22028a037c0a3001201bc0ab8593016d055e0378757042a059405184d90012189c42b881b02ae237452885d3060a060c07284ad0091060e2e98757042a1364313885710e21d5c004901f147e006c1d583e70345055e0378757042a059426c862710c21fbc051800902ae0c042e98183035623fa0c1c38128da4b441d5801b120101be051816509b200245978a411206060c59487490426174c240885910161f3c182806f030a2c240c3827504be50b423a418789b2061a0c2c0091206084c08d8efd0ebe087437285d300121be435588fc8307002448181651dfa028c0238049060a002482a80270755028e0b284d90012028c0c18b2d165e1a940c28b29004e012418283ab0846177c0d641858012060c59780a300122cb448182130a7621644058a4102ca13640c2827504e60c140c3d4f30091061600489030426290417086570609060e0518009030a293c528800911ba08440c38183016d061e0b28009004e01240608223060a3f9c1d54183830614ea0c2c185071a0c040ab8009030e02dc0dd9462830f06141c681570146002452f88fc814700240518186834707840244187830e076c0b284d9001206d45278a510372068c1d541b9801229442c281b9149106d60c381db001206140ab8301036a161448641b5801206d40ddc6bd0012009c18283ab0822195c5db41b9804e06d605b81fd11f9068e449858f016d061e0ed8009165a068c18280091206009c59482131482059426c8186834700240ed81a30b1e2ca20d1c16509b200242088b2d1482076c18281878cae028c3e3843482af00240ab8b2e830b00241dc8301165905960b28efd275a0024182809b14aa01220c1c8610fde39ec47e41659dfa4eb4640816500923bf49d6809b0012028c7ef8a4b14a20f942eb823282cb046c9d680291dfa002447e816b19ea10a415783ff170a0eb4934415389f6421a0a7c26904e641e200cc01911e505161088bc0828319bc094413d863a1f2a09dc4d909e613bc20f8763127904a604680c0822b0d0c1784113808a1332087c92111910426534830105d504162bc816481ef2c945948b2d120607ec59540e786ee36a469040c3a62e4c5420784448007000c3ba40938006218a047c16d011d0236338866b011a530a047c16b050d023604982170186023404783fb0db20c9c16581852761024e0498217018606249d983f9053e039c0e78e5d2721024e049811b01ed03fe10b81cd19ee07e422281ec81ef085c061808d011e1d0416d824103f207fc06982a3190e073403e81ba8127085c061808d011e2f0c049941b0e360734101828681cf1bd432640c38186320406180e709a619c438b808d09be49c44d88a9e81cf17cc50c92e90911030e33592f6811b05b406180e70e2e33dc33583fb042e073404681f9066d039e061816d03a6137c335815d25ee039a061c66b02da057407b80c30e2a103c98a833707522f0a07bc66b02ba05b426f871700f2039e0ea8429153d030e335815d02da030c20787190dea2f0c19b40c38cd605740b684df07f21c44061836300f2075467a8a9e818719ac0ae811a817f04cc1b040a38746028c0d5837d14820dec51e409381260a9a046c3f9011902de48783011495028e5798a3b07460e040d58aee811f19c40cd408d881a0a9a045c42f084102262eb8048809704f4649813d13de04f450540478cda011c04480bf00760234047804b0c52161c319858d071e116c0ed404b811e02343368047011202fc01d86910dfe01d402580c50ebe143c1b681911266022c02483050846076a047c08d0cda011c047850f01b64eb2047c08d0cda011c04480bf00761a4437f8075009603145c680c10c52161c2c6840f0a6e246422d8a470b3e2a6a046c66d008e01d434886ff0732012a045c3c10b062562044c0470d2219b437f80750096022c04682bc8097038c0254075808a3c72025c75f050e2bb40c640478cda046c0964045811602341d9403384a2270c0c8402f81520122005c027115900162f7818b04320732001c0030096) (ReplayFast.packedGroup 6 0x53aa027c0b516e22cac48882ef01920eac1068b1102ee163c2c4859316c62dac5bb8bb91eba0adc5bc875d017e2f04354804e817f0f2429786f5014d013e0a1820d08322f043f588430f9e15bc05f85410a92013a064c0b5004e2dc205acb2b160602d41c4837b16ee06ac58840b5816a032445b83aa8193023445e8b78816b02d458140bfa7c2440408082de816b4ab47a892ad011a051a053c0510e3101fe0c39107014d01ae4f680b52579003e17a800f068a04da032c6cf1436080a01dc03b0a661cd42db4061818e096c4f3405d86f200240ee8b4115ea1aac6fb8b350b1a1c1200cc11b025a0772008c217026604bc047805d019205b405f8181004e0194035806101f60b0421d8a850d0601fc0c5883127da00640f4850f0652288c0084061830204cc097808f01924cdc030406b811e04bc099806b26660bb2035c133019201940b6818100ba023c0978027042e040c09a843b05820b440c5808d00fe169c244851703aa066c035413581920604030ca33058e023c10b81b100c20a12081c181019228cc05f808f026a085c07d82c70362173c12340fb858203ea064c08f0266085c0d781b1047a032410b8133035e06041fd83c9025e04d401381e1020506be0d7808f025e04cc0d9822905d906ce0d78181058e015c06441af817e06040978133004e085c0d9843b053606bc0c58a1727c6122c28a81f68367060416080bf0302085c07dc2c303a102fe02e8181025e04cc10b81b3017e10ec0ad82a8817f060409a81c7025e51ec163405d82da006c0c48181011e04d40998217011a08f4166831500ba0a749c8800116fe07ea02ec18107ea04bc163805d01f602fa0c0c08f00dd052e177841a817f04bc992818111490196711814b025e04cc0329345178e02fa0f0d333178e49c45c4862b03b224a435587490d41051e1ef83dd0755004e0098244813f051c04f41d389e609c2015c661005504f60ff813c82ef09440374151857619ca0a7c00908e50526736871c80770f8c1c740078076001a09ec1ef07f904c6098806e826f0cbc1a39076801f0544007832d05e904c6098899f02d619b428b86290b1e162429b845b12c104c6098816b00e219b41818377022a2f7a098c99f02d605d409882c5058600dc1c289c304520ba2098c16b02ea01dc27482ab0092180411a8a030f6636cc43d91d9238a128481c41098cda01ba053c0a7126d034e03186a9220d018e0558913015a2362021ced700c62b3c02180271371010e47b8009149e034c56b8abd11c61a0c0848063159e163c0214109a6de0b6c0a78a9281a700243378a4e80c701bc03189b901a62a4c0be813715ae0f6c3a4810911ed034e471813715ae1d2403189b905322a8c56983e711ee4ba49778abf03e207fc06b80d309d6224c1bc8043026205dc55e806903c104de76b866f00dd04261aa8abc80c701bc76b821d011a2b5c47b8aa3157a042434181d3259e085c031813702920a8c10f8a9301a204f4849421f957a175c87541d39546074c56b421d91ee13dc55e4043958a08744dc8ab301a6012421182e30bc2250485581212476010c82d421d956623dc06d8abf09ce2b14037808d15462b5c02485dd004e2b3c28790eb1f1e2a4c6b085fa843317141e98a2a840f185c1d94203934e23c2100c93504aa256a0b7ca1d0c8504a63b0816e807305b401c866d040101ae4d88b27112229ca01cc03900d6081c1818bdf0a1a0da41a2867e80d7081c1018201007200ec10c8129253e4c94711866d06062f7c76b82cd129e0e84112832b071201ac47380e51f5104a61038201007204a41818bdf05da3a2414c8525133104a61018201007200ec00b818d06d63a24348866f0d2604a496083bb058d086610c842b04050866101820704020bb439c8e892661081e01c8286840705b401c828702da004c01c8203049a0632101c013049a0c0c176820102ba00e49f182030a4a253c51794a300c5080e176820102ba2f7c14c82c10fc108060b68039050e01ba0fdc06f053208e20fbc1c1009102d605a89ec805b07dc01a802d20a507de2a1913283e70364227402b952e4014015907c83d723941a78cc709ce262a0f4c4d903aa328432741e38676472a0eec1dd00122bd459f8b41120a009c59d8df7163a252c31181fd0fed077600490ef15ea2d041d583ed080a0304283904c83b70d7c43c41d387c2250207bc06f01ee0e6470e40f7953e03dc0e981b881ef07241bc80f703b60f843f882150fda217429d85851ca1076e0e480091206084c595850100de0e4c4938b0883a701bc54f8393001206ec0e48379011a0eac2088cb113ca189c42c886111161fbc56f8b091656194490140f78d96072400486a701ee07f4486830716d503de481821301ed07260048984818b046c06241c5866a21620dec75921ba388a0ddc7510e9a2caa0dcc00915f906d65188b66834719144b5419b8322092c7ef40ab815202ac1d54185a0fe19ac33894c280a319c4028418392fa32e41838c5680a3023433594ad033619ac02881d50305014602880c10309014638b837500a24b1c4c991090fb5066e028808d0a0d061e02488cb0755060e060903680a319c4028862900a21c9c41d850c80a3061c393850d26a219ac0c381830e2e1bec393850d290652042b2857905aa1a140cd816b1a3a01420cdc53d0ac2)) (q (ReplayFast.packedGroup 6 0x6240f88b8302d23c740e6944300520062001c04b00c2021c13d800280974ba406d82f3007a004410b8161012e01b201ec0870cda021c335817500be026c043835f080a030434884d900c20a0401e8f9f268a012423d87bb00ba170a01ec08700be1a443498083019e1b941af8405018213641bc804b0cb600f4024404b809601ca041c0830e66017c04d8087080a1a4434984d906f2002436f810503b5026e1c9806080bf021c0ba805f00310266008856c810f021c0ae80f6812f291415e40578792015c38c409183a607aa043c087108e1d74179806107320e4c9bc858902360542043c847010e0dd43ae82f300c218a438c86f50726163c2c4816d064214cc51a408785e6046c42383bf02ea020e030828106ce1b7c878408181ca23a2030c10902ba01ba02bc2e70dea0d7a02ac3f71109011e0488516802b00cc11c4003808e000c327816d0d12005411c868319024d3c00c82391fca0b240248fdf00ae0a4c0958eab00aa3fd202bc2390012015c11c82c52736199c90591f1224a08148fd4057a68a14940cc8081273d015600483af052609944e08eab13b64d1482f4015802a011c020c4490065005600a875b008e000c3278ead0092161401993450ae601046b48d6f077a0af2020c19112a20a0406f401582e6011c001864f00921a549a7811b0cde00542bd93450892010420f81910b0a037c30385b8802b1a5400a811a8007026c11c85890892000a023c16d06f2143c0138049001216242c78593008e19bc0a0841100aa02cc58e8b37167e2bd459a86bd019101562248b7f044a034c04e404780920154202835f008e077202ad4430a1e1a4426c80490012015471782c108023d7c1ce8745091214cc05a899d12360ab40eb822b0f461ed402b8061062a05241128349052e144a030c1ad08c63fa202bcca50bfe06b202ad443009201540238ca5047247e490a8fe50932481a02ac77b10e60b943a392b9058614cc3bf4047a8862e8423d8b0f089628549c5865a807b02ac01e80ad122d00f646688d5259e236a000c0010079010e02a8ac3008e26dc0138acd00c22b2c47a8aa100ae2b543758083008622fc1f08a808107011c4db801b1522018456588f5004e2b34109805515862594415858b1591015e023805680c32a8447a8047136e009c5668011042e023456a818b010625940e5874900aa2b0c2e982ef05f6299c5268d5b263e02e4548928307a2028464d806101ae0de40348c86810701545618047136e009c566808d15aa174c47a8213079201bc1768d6115222a043768944808f021c564804700861af402a8ac311ea082c54086a915420f7c1c48bc0808f2a0402380551586021c5648593159a065c04b8ad50b92020c56585191a51025e02380551586164c56685d511ea082c550932f00120f7c42b8a4d0f2a0bb497081790cc9011e02a8ac30b262b342ea8a91150204840238aa0810f162402a8ac3159a1754540858b0086257c550408394ba15fc2ab40558b22010c02a8ad50b1e2b345508a8103fa1614564405580aa2aea02cc3df21cd0156540805900aa2a8202cca810b1e2b344b2808d136e32245504057811a26da02ac3890b22010a023d32b25964cba019c01500525034a618681025a1aec0048f9f00ae28bc03e84d501e205d40b5804704a2012452a82af05720ddc21181248053015c1288033145e01643448003059232049a78683013644bc3958029017e05ac00480150e4e4e3c0238d23100a1894043837700fa1ef420b823b08060ecc99980f10bce03ec5c080488007016402b8251006628bc004816b008e005408d812d012e02fc35d8727017a4ef40cb9501029e057c07f8445010e165c2dd80c700aa020c6f5809506ee03ec42a8099068602bc07980f51342126c0748edd000502f602c801502361a543ad8a2f02d6011c00480bd1a46021c1d5819d080a08ea04bccbd054a025c1d940bd8232015a00ec01d01d50266927923f08aa488a02cc057145e0ddc02c827b0e4e026400a8a9e813328bc1a1816b008d021e01987f480b3015c05f827e80af005403740479a42114c023403380660122023cd2121861164866401d821e277200ac0490cda02fc3938377006628bc098816b04fe01640238015003a02540e083af02be05c42068ab9022a0b1c36887171282021c07180990325011e51780bf026209fc02c803302d60ddc39382671572045403e801f01e2011ca068b88808f1c9c246893903820ebc69080e70162065c2c985910ce21812019ca2f006605d40624033945e00dc02280bd032e015c01982a1003e05d401380f10e4e03ec27981d509de011c4b3813a81f70ddc690834301cd0316517805904fe04c205fc175145d02d62558218809f01bc0278393298601bc027823f02360b740ff836f016a2dc4595891104224f5439986b727a64f7458180bf16ee0e2418c8b7909be4ac405340bf816a138a027c06f009e0e6405f80fb0dea02d45b88b2b09be2c0c0a380c481f72ddc05a8b71017e137c1d58b2b041a013c1bc8b110a5e2c6c9508b030fd61f9c18987cf0fb21b9c0c7823105122a3a062c11b016a2dc405f875d019e1adc58184df075608340278379018a2ddc2c78b6301931aa45e040bf9606013c037839916f22cac1f0837916222ddc35f86a7028a2442027cb11016a2dc4595804f0706) (ReplayFast.packedGroup 6 0x8442c58cad16423ad43e880e10ce9020e189817d07be0dec181825104720b240c18f470d7e4a846e487eb0fce0d643e787d9027e0d5c1e2818e808727f41ef80910641004e11f8393264a03f40098043010502b618883cf02fa50d43ef879703520122048ccb106060c1c10882390532027c2de8c1b012232bc0ca804b0cca27f41888cbb06f61d2c20c87eb0f9e4f840504091812201a404f8cb1060e084411c817f015a02141fb89fd19761d2c37588b30b2226b2056c09100d205fc1838303196208e414c809f0b7a306c9e88c9d019a084418889fd06f6029e75a80a18b1632b2048c307047232c49e88c9d07ea35842cd8491195e0124288809108e1027e1838bef030608e4658829906060c1c108838900064f4c60d8a21197602765d386f507ee1cb4053409b87260c0a04bd3e325d208c41448aeb0dcd025661583071875020e00c89fd196208e40418399012a0fdc1c24095a0fe003a041c003009208e40418095050e023408940198cda19ac0048af5163a08e400c81dd1bee1364001827f047e2c2c1bd85930e0902560288022810f251c4be893512a60c7c4bf408184c60204004933a81030a2c006407388021dec006406d8eaa06ec596404380721ac200ac06d0cda48bc00a843100da002403982c90102414c02180032386149430e8275058247c4899841721fa1e9c3df830901ca0b2413a8417001243f43d387bf06120cf420b8bd70d1619444a08587125a50bc35c88588087000c0398015245e020482985250c3a010c16491c3114e44cc143827f06160b3c20b91f1010e01b400a852500b60a6430e85b10801021e0de816e810301cc00a89c900d9010e00a8071008609dc7e44073a266000c8e18b89068a48c200ac015281a0b2490c8009226601cc91789bf1f92000c8e1808102d6431a040d22f00da00248e687a30f6a0b0c96491830442488a003c011000d01ce001803300e644cc8e1826720a6021c0408fc8810f04c4039c073238600cc041d07f0d5901ce89991c304ce00b400486cb243248bc01981a280db060400191c32266431c1a1806d00e6020ca618cb10b1600cc052845081070024027922f24e63872039c06f000648bc8e19133218e47343d2876b00da0944004868900e648ac15c865f23c600ca039c87b246101b60378061800609fa023c01101fd008e0238005004625b417f4047808e00141434047800a2ab4300802306061a240c68a3900c10016556805f155a180425e8047000a01b48c584a51286473a036c0470c022ab426084bf00da32c469a823880db2ab43008095091e011c28b888d02d60684034ca0f119e0c1c4ff40478c021a2455684bd008e018603084a5200240cc102903c80c344648e7820523cd011e336816b2062471c09880ff00c1001602f84c1097e471c81885170c660254002804700c305ac0048164800b123c098903102d601dc002819f003a0b6c83f93d10582042c8d981e306ea048a02fc0950919008e556860120623ebc011805f031a1a4451c80e5129e01847f2823880c33ebc8e484af097a46fc4a782770825017e7d791c90a2212f402f894f100e06dc3d682ab1c86444a02fc4af097a302c8df405d80060a1a025c29902a900f662a84ed12b500ee108820d11ad003e190800e806322b404f402f92c231d401780830062162c67d40318062106c177899a806300c46818565005e020c4cd8fbf1846328c30e871f017633c2018c02f0b26020a017c05d1a12012c3f6885d007a0174684804b0fda1e5c3f5888b0ea200c467d803b1452266c0888bff082a0f7c01785bb0bda017a02ec03b14522ffc1ef899b1946164c6938d028063162c684804b0fda21743a8805d0061017e67f909d009101764cd942f1945012e3a8803b14522b7c5ff403b9336012c0468d0b18ea08443a580270076340c2dd848110c21fbc02e945517fd017602e8c750b16020a02ec99b18ea08440468d0b0e96009c681804b007616ec24088610fde017402184b917fd01760138d03194633ec4cd8c7500ba308c38f8cf10386052a02ec0270b2a3efc0ec403b98ea266c0138d030022012427b803b19fe16fc0468d0b12c2017c64d83790186017407f405f811a342c1f08bfe807701240138d030022085c0c5811f039e0174685803b1a0101761e4899b09ee0bbc20d92cf06f23d8c4b082bf17fe4f4c1bd8c22809701744cd403b809200ec0c5819514523114030805f1a0600bc63a403b809220dc0258d0304361d742c486350a22130401d404b8096266c02f8c4518ea00245b186650295017e2ec899b0152017c40f806187aa2ffa01ecd0313360184582402f9336009c514802f1ca21d7410d863509b2266c03682ef0836328c2c98d090b1233ec35e83010086009c51482110c3a020c20c87eb0fda1f3c3cb878900e600f41fb80ef188a2ffc034817d16420694611811713e101ce26c80728107055c684407393361fac3f687cf0f1200f4077806908f500f64cd81e5019a00f46788c23105a0d6a036c7570ea2340c2c98d0880bf017c4cd406189ee012202fc4f31945017665184f30091012e0468a28807b032c066841b07b233c2018c5891a0500a6008930c800700f403083930022000c179803d011a2274030892b042e0624130863e80070bcc01e808d0096021c341806100061d0416e82810062))) (q (q (ReplayFast.packedGroup 6 0x17bc0ea4029a256482c001826d23ee2244014800927ea127c2499213240a3b3400683c3242d00a6905889123ee000c136912b209612840f3402580f2412a00dc049000202dc16185110a2e4ba400884230b1e076200cc0010032000c81b4019a0a6402c016802504a241c41a2822d0f4a1dac3d487d706f2006c837841d28e60e4482f8353050640dc805906f083a0062012c2ed0037004c00d8071132a004200dd05320160944008861d0ae641ac0019037132a05ac80d8ff48033414c8388035068a00fc13794a50f52417c434948320e241ac7e684b2800b19cc000c00109b200f2000c66b000a1a04000801b09ae000c01e850b002200a400c866d00e9006601280050d02000400d84d701aa000c01e850b002200a409880dd02d607c406c81ff1722279c033866d000609fc12783ff0032491a012c0050d02000400d84d701aa000c01e850b002200a409880dd02d601245c884cd004a39ac0fa86690ef601cc54385c30cda0d1c44e4025800a00f434080010036135c06a80030a16004401484cd026203740b580490096008c4ce80430b2204e40128d3d0162432a021c005007a1a04000801b09ae0354001850b002200a426680490046012c0b580651a7a415c86583470cda01fa014c1ff005217f454683eb00ca010a00dc005007a0424260800300360a1a015c07d040d006e36c807b040d001600880010066006c33680010d12000c098816b00ea510c128805f0056014c0248005133a246c287804700120eac02a921d0c8a05340d6405580122674000868900aa413c32288330145015624e819f2189014ea21805f00ea0004024804b933a012c22a834909364182025c99d094a126422a905c80873ed468d846317a900f60098001800600049a2818d26a20006336801b0262010c01e8ead1c463e7c9ce91e300b619ac03a804900fa05c42c280010c361192000cd6f1ad205c4000403d8cda006c0218e230d261a0401e939d23c605ac335800300960e1404080090b0a2bea025c01911020d92021c01b00c204c201ec0cf0af2520200dc05d021100661b983fe802700cc008c01100320422008c01b0306004402a8c0d12b632c411c89fd0d5a004c62981bf0426249c0bd8c5910b2215c04680830f9e1e540348c2b1642209462885851359004e008801b047232c402a86ad13fa256c0c1802700d2010c04184dd18b2004c01e80030b1e26b42f087e48087082c01386ad181a30ac2d6831302fa025c6268589019a3ad4628403d89f2012200dc30307320c0c02a801b13fa023c007401b8006004411c8cb106064f44626803d0086090400d86d90b2227f40348163135a199462c86ab1b760962021c303073209fc181401398aa00466588303047227f4009801100ee010c14c85bd128e0804041897f07c251543f587ed0f9e1e5c00d85910b1601a44d6897528064f844bb83110095010e008807712f6004c4fe83030472254c1e580430b7a251c10092d90fd61f3c590858b12e9010e00889530512010c4a3820100a601de10a820d12f2009c467405393fa0c4c1e5801112f6021496c897f0fce02343ec818f00d1010e11c80131f7e0c0a008c01313fa0c0c11c8211060e0044021809500a60a247df83cb18360dec189808519760234001806900ee063c09087d9135a1f9c2c781de810b0c4c1bd83cb074a5152029c9fd00860254183821100260c0c11c92e90b7a327460d80cd06f6014c507808d1976513c050405398360c4c0be80a680870c1c4fe8cb10472024420b8084802732c4181823900a6010c11f80130532024416b82d9079207e49cb401384720c0c021823f00a60c1c4fe8183002632ec0438ad90d1e32b2043c9fd03060e240298211060e004c65d86a7012a0f2c37687070b764a843f387d9196208e41818043047e03f41ec831124c602b49619515141e32bc14485b3023a0b62009c2390606010c0098cb08087014c183821113fa060c1c4830304a208e41648c1b010e02541e58313063e4a8465d87eb0fce023400187cf0fb201a4a248b21031e010c34e82890a4a466a043c09f00a5021604183e11975014e001818313fa08e4658838900a6020c4bf8e4707ea2e94034408380060272029c18300aa251c02989fd071208e44a9808707960c4c046800300d201dc0be8121012e26b42c7851524e20c848ce4055860608e404d907e80a700e408b8cb1060608e44fe86ad00a6015418386e50e6a251c1658107010a060c35f83071e8e32c411c840915be1fac3f387c90126020c33c895327a225c202acf47030600e408b8cb1047227f43568053060e251c02a8311020e4fb4999829904860b5c034823115be51343734055928e1ab44fe8cb104720154042c8cf011a034404340559e8e060c6588239041a2b7c3f587c90106254c025805512ee069c4bf408387be0834041831680a71ab44fe8183022e32c411c897b18360844029808501224a8404a87eb06260c7c3e48cbb06a20234041806880a725ec01c8cb10472010c08393ed141e4ccc7254011807227f44bd8cb1060608e4008810726660b2c39d805327da024472583df00d1014e1ca805280230c0c11c8011047e0dc2008c97b047232c44fe80850122025460d8313015e05f4008408587920f2c0428c3a815f02bc008c011141d02be4bd8091012a27f460d837b022e) (ReplayFast.packedGroup 5 0x1bc2c78e510d52004413f8651047e19748f5401b839200240368e1d153e00444f2801b2646054a00dc06f0012004413f90e70ca208fc32e8874801b2a7c004804f00363874007802704f200a4006401b803607240dc80890012013c3a983c9002e01bc008827f13ca08c411f861f10b2215c3e7887100462c4c01881b50b0a2db43608143285a0cbc1ae403187921c2a011c7530c3e216444586a70ca2008c39186d2805319440084023914237aa00bc00129850016007802d006a18cc3148029000a0aac001858f004e1624018844f0046005c01b816b26120264010863902b232945cd844c806f00ac3198629055a14cc09e83cd26ba10043bd8012802f005c01c85370559008e014802b005a00042c78023105a0f640ec4023806a18cc3148029007a001415580030b1e009c2c4803700621d1c024844f00460b1454389de806b00ec0158001000600fc5c4858f006900fe2c480a48053000401580290d0a036c002800305b64dbc1608b1717bd00f6001825102620b3201dc03d001e164c01f80110082010c0008a370076163c2c480450fd226a42798cea808b344468a86bd071212dc5e04043808200045c58968808313c4024403f80220004012893709fe2fe201ec027001d00de397930901f100be01180488057003c2c4802b00820042016c593001d00ae00085108043221c0b582ac8027022c46f400f801e0014007800100060234010801303aa145c06080490012046c0088019009e0eac52b80630156176410786510f0a2e7492b867b121206141f4802f11f5004e001802104fe003c0008517009a1b0c7118012804301bc007c0010a2e00440078001000607540248015084600840ec827f05f200ca010c00f000609fc01993450482036c269802b050d003e0078001000604c400880291dae2f7c01681d5009200cc511850d002a18741c484231f8d003e010800e806b01ac157803901310086001827f002200040ea8517009200cc00a8021268a108c0ec852527a20b0458b8816805f000405d402d8002145a014c00105d9003e00082ed0006003c00081290b16187428b8012801f01bc0719281001e00e4014800117be0bdc1608b168053090c14c802914c6058c08383c6801f4a04037800f05320bda007c001001e2f7a014c5911159009627984f1127d007e017804909e225ca00dc0270809003600091f7001a145c314801b242647dc076904a801b482c8fb8025001200a4532912b04ce00a401b91f72256482c0168033008a016c0b5801f001a05d40b891bb000226cc0b38127241e15cc0f9810c805b44ac01491f724164fd424f84930002484c90287c1258e)) (q (ReplayFast.packedGroup 3 0xb442080170d590006000801d03b22eec1998b88801705b4003c0010022001c2c7800b1379001e2c780070a22086c013862900724a1410480db00420762003c00726f21d7400240078b1e164c0b58007003e012400a8011004a13c427986a9135100562d78010800f001c00a85ed000900560ad821b07dd001e003859302d6009c0248019002a08d424d924f002a00640958aff08c61b4450880a912f9006e16092e90055005e0018184801b000c0284009800600b40008009009e008c0068017011a0eac20881c9001201b470e8a9f00de004413f89e500b2054c118823f0036071458440239c3a2a7c004804f002e) (q (ReplayFast.packedGroup 1 0x137c00180c10016015c0178013067e2a6a000c58f09be0024005801b0b260002003c0030eba086c2c49379000e003401983b5290207b2006c005001a) (ReplayFast.packedGroup 0 0x3c00280070c5219c4000858f0eba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30233 : (runProg 6 (evenMask 217) (s30233,get4 s30233 0) p30233).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5923 := (m.poolC false [36] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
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
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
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
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h72 h76 h88 h90 h96 h100 h102 h108 h114 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u115 := (R u114 (R u113 Z2525 113) 114)
  have u117 := (R u114 (R u113 Z2526 113) 114)
  have u121 := (R u114 (R u113 Z2527 113) 114)
  have u97 := (R u114 (R u113 Z2528 113) 114)
  have u81 := (R u114 (R u113 Z2529 113) 114)
  have u50 := (R u114 Z2541 114)
  have u116 := (R u118 (R u114 (R u113 Z2568 113) 114) 118)
  have u122 := (R u118 (R u114 (R u113 Z2572 113) 114) 118)
  have u98 := (R u118 (R u114 (R u113 Z2573 113) 114) 118)
  have u82 := (R u118 (R u114 (R u113 Z2574 113) 114) 118)
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30233 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3644,(R Z6905 u82 82),(R u1 Z3 1)⟩,⟨(R u79 Z752 79),(R (R Z5139 u96 96) u102 102),Z7705,(R u79 Z752 79)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5571 u90 90),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R Z2398 u102 102),(R Z6190 u82 82),(R Z2398 u102 102),(R Z2398 u102 102)⟩⟩,⟨⟨Z194,Z3847,(R Z7046 u82 82),Z194⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R Z5232 u90 90),(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨Z1894,(R Z5747 u96 96),Z1894,Z1894⟩,⟨(R u127 Z2840 127),Z6426,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4787 u72 72),(R (R Z7201 u82 82) u122 122),(R u1 Z426 1)⟩,⟨(R u24 Z1199 24),(R Z5336 u90 90),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2050,Z5846,Z2050,Z2050⟩,⟨Z3196,Z6576,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z4868 u72 72) u102 102),(R Z7444 u98 98),(R u15 Z633 15)⟩,⟨Z1399,(R (R Z5420 u90 90) u96 96),Z1399,Z1399⟩,⟨(R u108 Z2269 108),Z6058,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3375,(R Z6747 u122 122),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z35,Z3680,(R Z6936 u98 98),Z35⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5164 u102 102),(R (R Z7740 u98 98) u122 122),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5622 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2476 u44 44),(R Z6212 u82 82),(R Z2476 u44 44),(R Z2476 u44 44)⟩⟩,⟨⟨Z250,Z3878,Z7107,Z250⟩,⟨(R Z1070 u81 81),(R Z5265 u96 96),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z1937,(R Z5770 u100 100),Z1937,Z1937⟩,⟨Z2935,Z6467,Z2935,Z2935⟩⟩,⟨⟨Z478,(R (R Z4804 u72 72) u102 102),(R Z7239 u82 82),Z478⟩,⟨(R (R (R Z1283 u81 81) u90 90) u121 121),(R Z5365 u96 96),(R (R (R Z1283 u81 81) u90 90) u121 121),(R (R (R Z1283 u81 81) u90 90) u121 121)⟩,⟨Z2089,Z5918,Z2089,Z2089⟩,⟨(R u63 Z3235 63),Z6616,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z690,(R Z4890 u72 72),Z7581,Z690⟩,⟨Z1454,(R Z5461 u96 96),Z1454,Z1454⟩,⟨Z2319,(R Z6092 u116 116),Z2319,Z2319⟩,⟨Z3467,Z6782,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3718,(R Z6982 u98 98),(R u1 Z89 1)⟩,⟨Z949,(R Z5197 u96 96),Z7772,Z949⟩,⟨Z1787,(R Z5677 u102 102),Z1787,Z1787⟩,⟨(R u49 Z2595 49),Z6260,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R Z4545 u96 96),(R Z7127 u122 122),(R (R Z297 u72 72) u102 102)⟩,⟨(R u118 Z1111 118),Z5294,(R u118 Z1111 118),(R u118 Z1111 118)⟩,⟨Z2007,(R Z5790 u102 102),Z2007,Z2007⟩,⟨(R u63 Z3037 63),Z6512,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4824 u72 72) u90 90),(R (R Z7264 u82 82) u122 122),(R u15 Z530 15)⟩,⟨Z1301,(R Z5381 u100 100),Z1301,Z1301⟩,⟨Z2142,Z5984,Z2142,Z2142⟩,⟨(R u127 Z3260 127),Z6660,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z713,Z5076,(R Z7644 u98 98),Z713⟩,⟨Z1495,(R Z5509 u90 90),Z1495,Z1495⟩,⟨Z2351,Z6128,Z2351,Z2351⟩,⟨Z3553,Z6835,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3764,Z7005,(R u65 Z128 65)⟩,⟨Z978,Z5215,(R (R Z7850 u116 116) u122 122),Z978⟩,⟨Z1831,(R (R Z5720 u96 96) u102 102),Z1831,Z1831⟩,⟨(R u49 Z2712 49),Z6319,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u24 Z356 24),(R (R Z4770 u72 72) u90 90),(R Z7167 u116 116),(R u24 Z356 24)⟩,⟨(R u24 Z1183 24),(R Z5318 u102 102),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2034,(R Z5809 u102 102),Z2034,Z2034⟩,⟨(R u108 Z3116 108),(R Z6543 u98 98),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R (R Z4852 u72 72) u96 96),(R Z7350 u116 116),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1370,Z5399,Z1370,Z1370⟩,⟨(R u108 Z2175 108),(R Z6020 u116 116),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u127 Z3296 127),(R Z6714 u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z732 15),Z5101,Z7674,(R u15 Z732 15)⟩,⟨Z1513,(R (R Z5540 u90 90) u96 96),Z1513,Z1513⟩,⟨Z2367,Z6156,Z2367,Z2367⟩,⟨Z3596,(R Z6868 u122 122),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3652,(R Z6909 u82 82),(R u1 Z7 1)⟩,⟨(R u79 Z757 79),(R Z5147 u96 96),Z7714,(R u79 Z757 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5585 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6196 u82 82) u98 98),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3859,(R (R Z7052 u82 82) u122 122),(R u1 Z213 1)⟩,⟨Z1023,Z5240,Z1023,Z1023⟩,⟨(R (R (R Z1918 u97 97) u102 102) u117 117),(R Z5752 u96 96),(R (R (R Z1918 u97 97) u102 102) u117 117),(R (R (R Z1918 u97 97) u102 102) u117 117)⟩,⟨Z2859,(R Z6440 u116 116),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z441 65),(R Z4791 u72 72),(R Z7218 u82 82),(R u65 Z441 65)⟩,⟨(R u24 Z1203 24),(R Z5341 u96 96),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2055,Z5850,Z2055,Z2055⟩,⟨(R Z3201 u54 54),Z6588,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4872 u72 72) u102 102),Z7454,(R u79 Z647 79)⟩,⟨Z1407,(R Z5428 u90 90),Z1407,Z1407⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z6064 u98 98),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3397,(R Z6752 u82 82),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3686,(R Z6945 u122 122),(R u1 Z39 1)⟩,⟨(R Z886 u50 50),Z5175,(R (R Z7747 u98 98) u122 122),(R Z886 u50 50)⟩,⟨Z1734,Z5650,Z1734,Z1734⟩,⟨(R u108 Z2491 108),(R (R Z6222 u82 82) u116 116),(R u108 Z2491 108),(R u108 Z2491 108)⟩⟩,⟨⟨Z262,Z3883,Z7111,Z262⟩,⟨(R (R Z1075 u81 81) u117 117),(R Z5270 u100 100),(R (R Z1075 u81 81) u117 117),(R (R Z1075 u81 81) u117 117)⟩,⟨Z1946,(R Z5774 u100 100),Z1946,Z1946⟩,⟨Z2981,(R Z6483 u116 116),Z2981,Z2981⟩⟩,⟨⟨(R Z483 u12 12),(R Z4809 u72 72),(R Z7244 u82 82),(R Z483 u12 12)⟩,⟨Z1289,(R Z5369 u96 96),Z1289,Z1289⟩,⟨Z2105,(R Z5943 u116 116),Z2105,Z2105⟩,⟨(R u127 Z3248 127),(R Z6626 u122 122),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z695,(R Z4901 u72 72),(R Z7611 u122 122),Z695⟩,⟨Z1471,(R Z5470 u100 100),Z1471,Z1471⟩,⟨Z2330,(R Z6102 u82 82),Z2330,Z2330⟩,⟨Z3493,(R Z6815 u116 116),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3724,Z6988,(R u1 Z100 1)⟩,⟨(R (R Z965 u81 81) u115 115),Z5202,(R Z7793 u122 122),(R (R Z965 u81 81) u115 115)⟩,⟨(R (R (R Z1812 u97 97) u100 100) u115 115),Z5704,(R (R (R Z1812 u97 97) u100 100) u115 115),(R (R (R Z1812 u97 97) u100 100) u115 115)⟩,⟨(R u49 Z2610 49),(R Z6282 u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4753 u72 72),(R Z7131 u98 98),(R u15 Z302 15)⟩,⟨Z1129,Z5300,Z1129,Z1129⟩,⟨Z2016,(R Z5794 u102 102),Z2016,Z2016⟩,⟨(R (R Z3068 u115 115) u121 121),(R Z6524 u116 116),(R (R Z3068 u115 115) u121 121),(R (R Z3068 u115 115) u121 121)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z4829 u72 72) u102 102),(R Z7274 u82 82),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1305,(R Z5385 u102 102),Z1305,Z1305⟩,⟨Z2146,(R Z5992 u98 98),Z2146,Z2146⟩,⟨(R u63 Z3267 63),(R Z6671 u122 122),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z717,Z5081,(R (R Z7649 u98 98) u116 116),Z717⟩,⟨Z1500,(R Z5518 u90 90),Z1500,Z1500⟩,⟨Z2355,Z6134,Z2355,Z2355⟩,⟨Z3566,(R Z6841 u98 98),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z141,Z3774,(R Z7013 u116 116),Z141⟩,⟨(R u24 Z982 24),Z5220,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R Z1840 u44 44),(R (R Z5724 u96 96) u102 102),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u49 Z2719 49),(R Z6338 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u24 Z367 24),(R (R Z4774 u72 72) u100 100),(R Z7177 u82 82),(R u24 Z367 24)⟩,⟨(R u24 Z1187 24),Z5324,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2038,(R Z5813 u102 102),Z2038,Z2038⟩,⟨(R u63 Z3126 63),(R Z6554 u98 98),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z4856 u72 72) u96 96),(R (R Z7359 u98 98) u116 116),(R u76 Z605 76)⟩,⟨Z1381,Z5404,Z1381,Z1381⟩,⟨Z2204,Z6030,Z2204,Z2204⟩,⟨Z3319,Z6722,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z5105 u90 90) u100 100),(R Z7684 u122 122),(R u15 Z737 15)⟩,⟨Z1517,(R (R Z5545 u90 90) u100 100),Z1517,Z1517⟩,⟨Z2371,(R Z6166 u122 122),Z2371,Z2371⟩,⟨Z3615,(R Z6880 u122 122),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3663,(R (R Z6914 u82 82) u116 116),(R u1 Z18 1)⟩,⟨(R u15 Z766 15),(R Z5155 u100 100),(R Z7722 u122 122),(R u15 Z766 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5601 u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6202 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3863,Z7095,(R u65 Z227 65)⟩,⟨Z1039,Z5255,Z1039,Z1039⟩,⟨(R (R Z1923 u97 97) u117 117),(R (R Z5756 u100 100) u102 102),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R u118 Z2888 118),Z6452,(R u118 Z2888 118),(R u118 Z2888 118)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4796 u72 72),(R Z7227 u82 82),(R u65 Z450 65)⟩,⟨Z1235,Z5349,Z1235,Z1235⟩,⟨(R (R (R Z2079 u72 72) u100 100) u102 102),Z5861,(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102)⟩,⟨(R u118 Z3212 118),(R Z6598 u122 122),(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4876 u72 72),(R Z7471 u116 116),(R u79 Z658 79)⟩,⟨(R Z1418 u12 12),(R Z5443 u96 96),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R u108 (R u76 Z2284 76) 108),Z6072,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3418,(R Z6757 u82 82),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3694,(R Z6972 u98 98),(R u1 Z43 1)⟩,⟨Z917,Z5183,(R (R Z7753 u98 98) u122 122),Z917⟩,⟨Z1765,(R Z5659 u96 96),Z1765,Z1765⟩,⟨(R u108 Z2497 108),(R (R Z6231 u82 82) u122 122),(R u108 Z2497 108),(R u108 Z2497 108)⟩⟩,⟨⟨Z269,(R Z4199 u90 90),(R Z7117 u122 122),Z269⟩,⟨(R u24 Z1079 24),(R Z5274 u100 100),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z1978,(R Z5781 u100 100),Z1978,Z1978⟩,⟨(R Z2989 u50 50),(R Z6494 u98 98),(R Z2989 u50 50),(R Z2989 u50 50)⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4813 u72 72) u90 90),(R (R Z7249 u82 82) u98 98),(R u76 Z489 76)⟩,⟨Z1293,(R (R Z5373 u100 100) u102 102),Z1293,Z1293⟩,⟨Z2116,Z5958,Z2116,Z2116⟩,⟨(R u127 Z3252 127),Z6632,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z703,Z5058,(R (R Z7631 u116 116) u122 122),Z703⟩,⟨Z1480,(R Z5479 u102 102),Z1480,Z1480⟩,⟨Z2342,Z6108,Z2342,Z2342⟩,⟨Z3500,Z6820,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3749,(R Z6993 u98 98),(R u1 Z104 1)⟩,⟨Z970,Z5207,(R Z7802 u122 122),Z970⟩,⟨(R (R Z1817 u97 97) u115 115),(R (R Z5711 u96 96) u100 100),(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,⟨Z2664,(R Z6292 u122 122),Z2664,Z2664⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4759 u72 72) u102 102),Z7138,(R u15 Z320 15)⟩,⟨Z1168,Z5309,Z1168,Z1168⟩,⟨Z2025,(R Z5799 u102 102),Z2025,Z2025⟩,⟨Z3086,(R Z6534 u98 98),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4838 u72 72) u96 96),(R (R Z7282 u82 82) u122 122),(R u79 Z555 79)⟩,⟨Z1309,(R Z5389 u102 102),Z1309,Z1309⟩,⟨Z2156,Z6000,Z2156,Z2156⟩,⟨(R u63 Z3271 63),(R Z6692 u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z721,Z5085,(R Z7657 u116 116),Z721⟩,⟨Z1504,(R Z5525 u90 90),Z1504,Z1504⟩,⟨Z2359,Z6140,Z2359,Z2359⟩,⟨Z3578,(R (R Z6847 u98 98) u122 122),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3823,(R Z7021 u122 122),(R Z162 u12 12)⟩,⟨Z986,(R (R Z5224 u90 90) u96 96),Z986,Z986⟩,⟨Z1873,(R Z5733 u96 96),Z1873,Z1873⟩,⟨(R u118 (R u114 Z2797 114) 118),Z6402,(R u118 (R u114 Z2797 114) 118),(R u118 (R u114 Z2797 114) 118)⟩⟩,⟨⟨Z406,(R Z4779 u72 72),(R (R Z7185 u82 82) u116 116),Z406⟩,⟨(R u24 Z1191 24),(R Z5328 u90 90),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2042,Z5820,Z2042,Z2042⟩,⟨(R u63 Z3140 63),(R (R Z6559 u98 98) u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),(R (R Z4860 u72 72) u100 100),(R Z7422 u122 122),(R u108 (R u76 Z609 76) 108)⟩,⟨Z1389,Z5412,Z1389,Z1389⟩,⟨(R Z2214 u44 44),(R Z6035 u82 82),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3325,Z6735,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z744 79),(R Z5114 u90 90),(R Z7690 u98 98),(R u79 Z744 79)⟩,⟨Z1521,(R (R Z5550 u90 90) u100 100),Z1521,Z1521⟩,⟨Z2381,(R Z6172 u82 82),Z2381,Z2381⟩,⟨Z3620,Z6890,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3670,Z6925,(R u65 Z24 65)⟩,⟨(R u79 Z788 79),(R Z5159 u102 102),(R Z7734 u98 98),(R u79 Z788 79)⟩,⟨Z1629,(R Z5613 u100 100),Z1629,Z1629⟩,⟨Z2454,(R Z6207 u82 82),Z2454,Z2454⟩⟩,⟨⟨(R u65 Z238 65),Z3873,Z7100,(R u65 Z238 65)⟩,⟨Z1051,(R Z5260 u96 96),Z1051,Z1051⟩,⟨Z1929,(R (R Z5760 u100 100) u102 102),Z1929,Z1929⟩,⟨(R u49 Z2921 49),Z6458,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z465,(R Z4800 u72 72),(R Z7234 u82 82),Z465⟩,⟨Z1259,Z5356,Z1259,Z1259⟩,⟨Z2083,(R Z5886 u82 82),Z2083,Z2083⟩,⟨(R Z3226 u122 122),Z6604,(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨Z680,(R Z4881 u72 72),(R Z7568 u98 98),Z680⟩,⟨(R u76 Z1440 76),(R Z5457 u96 96),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2300,Z6080,Z2300,Z2300⟩,⟨Z3458,Z6767,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3706,Z6976,(R u65 Z63 65)⟩,⟨Z938,Z5193,(R (R Z7763 u98 98) u116 116),Z938⟩,⟨Z1773,(R Z5668 u100 100),Z1773,Z1773⟩,⟨(R u49 Z2515 49),Z6246,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨Z290,(R Z4277 u102 102),Z7121,Z290⟩,⟨(R u24 Z1088 24),(R Z5281 u102 102),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2002,(R Z5786 u100 100),Z2002,Z2002⟩,⟨(R u63 Z3019 63),Z6503,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4818 u72 72) u90 90),(R (R (R Z7254 u82 82) u98 98) u116 116),(R Z510 u90 90)⟩,⟨Z1297,(R Z5377 u100 100),Z1297,Z1297⟩,⟨(R (R Z2134 u97 97) u121 121),(R Z5964 u82 82),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨(R u127 Z3256 127),(R Z6643 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z707,Z5071,Z7639,Z707⟩,⟨Z1490,Z5503,Z1490,Z1490⟩,⟨Z2347,Z6120,Z2347,Z2347⟩,⟨Z3525,(R Z6829 u98 98),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3760,(R (R Z6998 u98 98) u116 116),(R u65 Z117 65)⟩,⟨Z974,(R Z5211 u96 96),(R (R Z7831 u116 116) u122 122),Z974⟩,⟨Z1824,(R (R Z5716 u96 96) u100 100),Z1824,Z1824⟩,⟨(R Z2669 u50 50),(R Z6310 u98 98),(R Z2669 u50 50),(R Z2669 u50 50)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4766 u72 72),(R Z7155 u116 116),(R u79 Z344 79)⟩,⟨(R Z1177 u88 88),(R Z5313 u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2030,(R Z5803 u102 102),Z2030,Z2030⟩,⟨(R Z3095 u44 44),(R Z6539 u98 98),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4846 u72 72),(R Z7331 u122 122),(R u76 Z594 76)⟩,⟨Z1364,Z5393,Z1364,Z1364⟩,⟨(R Z2162 u44 44),Z6015,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 Z3291 127),(R (R Z6706 u116 116) u122 122),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z5091 u96 96),Z7667,(R u15 Z727 15)⟩,⟨Z1508,(R (R (R Z5533 u90 90) u96 96) u102 102),Z1508,Z1508⟩,⟨Z2363,Z6147,Z2363,Z2363⟩,⟨Z3589,(R Z6855 u122 122),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3830,(R Z7041 u82 82),(R Z167 u12 12)⟩,⟨Z990,(R Z5228 u90 90),Z990,Z990⟩,⟨Z1880,(R Z5737 u96 96),Z1880,Z1880⟩,⟨(R u63 Z2814 63),(R Z6412 u98 98),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4783 u72 72),(R (R Z7192 u82 82) u98 98),(R u1 Z415 1)⟩,⟨(R u24 Z1195 24),(R Z5332 u90 90),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2046,Z5833,Z2046,Z2046⟩,⟨(R (R Z3175 u117 117) u121 121),(R (R Z6568 u98 98) u122 122),(R (R Z3175 u117 117) u121 121),(R (R Z3175 u117 117) u121 121)⟩⟩,⟨⟨Z618,(R (R Z4864 u72 72) u100 100),Z7436,Z618⟩,⟨Z1394,Z5416,Z1394,Z1394⟩,⟨(R u108 Z2223 108),Z6051,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3351,Z6739,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z748 79),(R Z5129 u102 102),(R (R Z7696 u98 98) u122 122),(R u79 Z748 79)⟩,⟨Z1536,(R (R Z5556 u90 90) u102 102),Z1536,Z1536⟩,⟨Z2393,(R Z6184 u82 82),Z2393,Z2393⟩,⟨Z3637,(R Z6900 u122 122),Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3645,(R Z6906 u82 82),(R u1 Z4 1)⟩,⟨(R u79 Z753 79),(R Z5141 u96 96),Z7708,(R u79 Z753 79)⟩,⟨(R Z1550 u96 96),(R Z5581 u90 90),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R Z2399 u102 102),(R Z6192 u82 82),(R Z2399 u102 102),(R Z2399 u102 102)⟩⟩,⟨⟨(R u1 Z200 1),Z3848,(R Z7047 u82 82),(R u1 Z200 1)⟩,⟨(R (R Z1020 u82 82) u116 116),(R Z5234 u90 90),(R (R Z1020 u82 82) u116 116),(R (R Z1020 u82 82) u116 116)⟩,⟨Z1896,(R Z5749 u96 96),Z1896,Z1896⟩,⟨(R u127 Z2841 127),Z6428,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4788 u72 72) u96 96),(R Z7215 u82 82),(R u65 Z434 65)⟩,⟨(R u24 Z1200 24),(R Z5337 u90 90),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2051,Z5847,Z2051,Z2051⟩,⟨(R Z3198 u54 54),Z6579,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4869 u72 72) u102 102),(R Z7446 u98 98),(R u15 Z634 15)⟩,⟨Z1401,(R (R Z5421 u90 90) u100 100),Z1401,Z1401⟩,⟨(R u108 Z2271 108),Z6059,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3378,(R Z6748 u82 82),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3682,Z6937,(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5166,(R Z7741 u98 98),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1723,Z5635,Z1723,Z1723⟩,⟨(R Z2477 u44 44),(R Z6218 u82 82),(R Z2477 u44 44),(R Z2477 u44 44)⟩⟩,⟨⟨Z251,Z3879,(R Z7108 u98 98),Z251⟩,⟨(R (R Z1071 u81 81) u117 117),(R Z5266 u96 96),(R (R Z1071 u81 81) u117 117),(R (R Z1071 u81 81) u117 117)⟩,⟨Z1939,(R Z5771 u100 100),Z1939,Z1939⟩,⟨Z2968,Z6479,Z2968,Z2968⟩⟩,⟨⟨(R Z480 u12 12),(R Z4805 u72 72),(R Z7240 u82 82),(R Z480 u12 12)⟩,⟨(R (R (R Z1285 u81 81) u90 90) u121 121),(R Z5366 u96 96),(R (R (R Z1285 u81 81) u90 90) u121 121),(R (R (R Z1285 u81 81) u90 90) u121 121)⟩,⟨Z2095,Z5922,Z2095,Z2095⟩,⟨(R u63 Z3237 63),(R Z6618 u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z691,(R Z4891 u72 72),(R Z7587 u122 122),Z691⟩,⟨Z1468,(R Z5462 u96 96),Z1468,Z1468⟩,⟨Z2326,(R Z6098 u122 122),Z2326,Z2326⟩,⟨Z3488,(R Z6783 u98 98),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3719,Z6983,(R u1 Z90 1)⟩,⟨Z951,(R Z5198 u100 100),(R Z7779 u116 116),Z951⟩,⟨Z1788,(R Z5679 u102 102),Z1788,Z1788⟩,⟨(R u49 Z2596 49),Z6264,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4547 u96 96),(R Z7128 u98 98),(R Z298 u102 102)⟩,⟨(R u118 Z1112 118),Z5295,(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨Z2009,(R Z5791 u102 102),Z2009,Z2009⟩,⟨(R u127 Z3050 127),Z6519,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4825 u72 72) u90 90),(R Z7265 u82 82),(R u15 Z531 15)⟩,⟨Z1302,(R Z5382 u102 102),Z1302,Z1302⟩,⟨Z2143,Z5988,Z2143,Z2143⟩,⟨(R u127 Z3261 127),(R Z6663 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z714,(R Z5077 u96 96),(R Z7645 u98 98),Z714⟩,⟨Z1496,(R (R Z5510 u90 90) u96 96),Z1496,Z1496⟩,⟨Z2352,(R Z6130 u98 98),Z2352,Z2352⟩,⟨Z3555,(R Z6836 u116 116),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3765,(R Z7006 u116 116),(R u65 Z129 65)⟩,⟨Z979,Z5217,Z979,Z979⟩,⟨Z1834,(R (R Z5721 u96 96) u102 102),Z1834,Z1834⟩,⟨(R u49 Z2713 49),Z6323,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨Z364,(R Z4771 u72 72),(R Z7169 u122 122),Z364⟩,⟨(R u24 Z1184 24),Z5319,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2035,(R Z5810 u102 102),Z2035,Z2035⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z6544 u98 98),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u76 Z602 76),(R (R Z4853 u72 72) u96 96),(R Z7352 u122 122),(R u76 Z602 76)⟩,⟨Z1371,Z5400,Z1371,Z1371⟩,⟨(R (R Z2187 u98 98) u122 122),(R Z6026 u122 122),(R (R Z2187 u98 98) u122 122),(R (R Z2187 u98 98) u122 122)⟩,⟨(R u127 Z3298 127),Z6719,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z5102 u90 90),(R Z7675 u116 116),(R u15 Z734 15)⟩,⟨Z1514,(R (R Z5541 u90 90) u96 96),Z1514,Z1514⟩,⟨Z2368,(R Z6158 u116 116),Z2368,Z2368⟩,⟨Z3602,Z6870,Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3654,(R Z6910 u82 82),(R u1 Z8 1)⟩,⟨(R u15 Z760 15),(R (R Z5148 u100 100) u102 102),(R Z7715 u116 116),(R u15 Z760 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5591,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6198 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩⟩,⟨⟨(R u65 Z221 65),Z3860,Z7057,(R u65 Z221 65)⟩,⟨Z1025,Z5245,Z1025,Z1025⟩,⟨(R (R Z1919 u97 97) u102 102),(R (R Z5753 u100 100) u102 102),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R u24 Z2877 24),(R Z6446 u122 122),(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4792 u72 72),(R Z7220 u82 82),(R u65 Z446 65)⟩,⟨(R u24 Z1204 24),(R Z5342 u100 100),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2064,Z5851,Z2064,Z2064⟩,⟨(R Z3202 u54 54),(R Z6590 u116 116),(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4873 u72 72) u102 102),(R Z7458 u116 116),(R u79 Z648 79)⟩,⟨Z1409,(R Z5432 u96 96),Z1409,Z1409⟩,⟨(R u108 (R u76 Z2278 76) 108),Z6067,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3412,(R Z6753 u82 82),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3688,Z6960,(R u1 Z40 1)⟩,⟨(R Z887 u50 50),Z5177,(R Z7748 u98 98),(R Z887 u50 50)⟩,⟨(R Z1735 u50 50),(R (R Z5653 u96 96) u100 100),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u108 Z2492 108),(R (R Z6223 u82 82) u116 116),(R u108 Z2492 108),(R u108 Z2492 108)⟩⟩,⟨⟨Z263,Z3885,Z7112,Z263⟩,⟨Z1076,(R Z5271 u100 100),Z1076,Z1076⟩,⟨(R Z1948 u54 54),(R Z5775 u100 100),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2984,(R Z6484 u116 116),Z2984,Z2984⟩⟩,⟨⟨Z484,(R Z4810 u72 72),(R (R Z7245 u82 82) u116 116),Z484⟩,⟨Z1290,(R Z5370 u96 96),Z1290,Z1290⟩,⟨Z2107,Z5954,Z2107,Z2107⟩,⟨(R u127 Z3249 127),(R Z6627 u122 122),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z696,(R Z4902 u72 72),(R Z7617 u122 122),Z696⟩,⟨Z1473,(R Z5476 u102 102),Z1473,Z1473⟩,⟨Z2338,(R Z6103 u82 82),Z2338,Z2338⟩,⟨Z3495,(R Z6817 u122 122),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3733,(R Z6989 u116 116),(R u1 Z101 1)⟩,⟨(R (R Z966 u81 81) u115 115),Z5204,(R (R Z7795 u116 116) u122 122),(R (R Z966 u81 81) u115 115)⟩,⟨(R (R Z1813 u97 97) u100 100),(R (R (R Z5708 u96 96) u100 100) u102 102),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨Z2655,(R Z6284 u116 116),Z2655,Z2655⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4754 u72 72) u90 90),(R Z7133 u98 98),(R u15 Z308 15)⟩,⟨(R u24 Z1130 24),Z5304,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2019,(R Z5796 u102 102),Z2019,Z2019⟩,⟨Z3071,(R Z6530 u122 122),Z3071,Z3071⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4831 u72 72),(R (R Z7275 u82 82) u116 116),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1306,(R Z5386 u102 102),Z1306,Z1306⟩,⟨Z2153,Z5994,Z2153,Z2153⟩,⟨(R u63 Z3268 63),(R Z6672 u122 122),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z718,Z5082,(R (R Z7651 u98 98) u122 122),Z718⟩,⟨Z1501,(R (R Z5521 u90 90) u96 96),Z1501,Z1501⟩,⟨Z2356,Z6136,Z2356,Z2356⟩,⟨Z3572,(R Z6842 u98 98),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z148,Z3793,Z7016,Z148⟩,⟨(R u24 Z983 24),Z5221,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R Z1843 u44 44),(R Z5729 u96 96),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u118 (R u114 Z2790 114) 118),(R Z6339 u116 116),(R u118 (R u114 Z2790 114) 118),(R u118 (R u114 Z2790 114) 118)⟩⟩,⟨⟨(R u24 Z369 24),(R (R Z4775 u72 72) u102 102),(R (R Z7178 u82 82) u98 98),(R u24 Z369 24)⟩,⟨(R u24 Z1188 24),Z5325,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2039,(R Z5814 u102 102),Z2039,Z2039⟩,⟨(R u63 Z3127 63),(R Z6555 u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R (R Z4857 u72 72) u96 96),Z7370,(R u108 (R u76 Z606 76) 108)⟩,⟨Z1382,Z5405,Z1382,Z1382⟩,⟨(R Z2210 u44 44),Z6031,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3320,Z6724,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5106 u90 90) u102 102),(R (R Z7686 u116 116) u122 122),(R u15 Z741 15)⟩,⟨Z1518,(R (R Z5546 u90 90) u100 100),Z1518,Z1518⟩,⟨Z2375,(R Z6167 u122 122),Z2375,Z2375⟩,⟨Z3616,(R (R Z6882 u116 116) u122 122),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3665,(R (R Z6916 u82 82) u122 122),(R u65 Z19 65)⟩,⟨(R u15 Z767 15),(R Z5156 u100 100),(R Z7727 u116 116),(R u15 Z767 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5605 u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6203 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3864,Z7096,(R u65 Z232 65)⟩,⟨Z1044,Z5256,Z1044,Z1044⟩,⟨Z1925,(R (R Z5757 u100 100) u102 102),Z1925,Z1925⟩,⟨(R u118 Z2899 118),(R Z6454 u98 98),(R u118 Z2899 118),(R u118 Z2899 118)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4797 u72 72),(R (R Z7228 u82 82) u98 98),(R u65 Z452 65)⟩,⟨Z1236,Z5350,Z1236,Z1236⟩,⟨(R (R Z2080 u72 72) u102 102),Z5865,(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R u118 Z3217 118),(R Z6599 u122 122),(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4877 u72 72),(R Z7473 u122 122),(R u79 Z659 79)⟩,⟨(R u76 Z1428 76),(R (R Z5454 u96 96) u100 100),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u108 (R u76 Z2287 76) 108),Z6075,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3420,(R Z6760 u82 82),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3696,Z6973,(R u1 Z44 1)⟩,⟨Z922,Z5186,(R Z7755 u98 98),Z922⟩,⟨Z1770,(R Z5660 u96 96),Z1770,Z1770⟩,⟨(R u108 Z2498 108),(R (R Z6232 u82 82) u122 122),(R u108 Z2498 108),(R u108 Z2498 108)⟩⟩,⟨⟨Z270,(R Z4257 u90 90),(R Z7118 u98 98),Z270⟩,⟨Z1081,(R Z5275 u100 100),Z1081,Z1081⟩,⟨Z1990,(R Z5783 u100 100),Z1990,Z1990⟩,⟨(R Z2990 u50 50),(R Z6495 u98 98),(R Z2990 u50 50),(R Z2990 u50 50)⟩⟩,⟨⟨(R u76 Z496 76),(R (R (R Z4815 u72 72) u90 90) u96 96),(R (R Z7250 u82 82) u98 98),(R u76 Z496 76)⟩,⟨Z1294,(R Z5374 u100 100),Z1294,Z1294⟩,⟨(R (R Z2130 u97 97) u121 121),Z5960,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨(R u127 Z3253 127),Z6639,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z704,(R Z5062 u96 96),(R Z7633 u98 98),Z704⟩,⟨Z1481,Z5486,Z1481,Z1481⟩,⟨Z2343,Z6110,Z2343,Z2343⟩,⟨Z3505,Z6822,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z113,Z3756,(R Z6994 u98 98),Z113⟩,⟨(R u24 Z971 24),(R Z5208 u90 90),(R Z7812 u116 116),(R u24 Z971 24)⟩,⟨Z1819,(R (R Z5713 u96 96) u100 100),Z1819,Z1819⟩,⟨Z2665,Z6298,Z2665,Z2665⟩⟩,⟨⟨(R u79 Z340 79),(R Z4761 u72 72),(R Z7142 u116 116),(R u79 Z340 79)⟩,⟨Z1171,Z5310,Z1171,Z1171⟩,⟨Z2027,(R Z5800 u102 102),Z2027,Z2027⟩,⟨(R Z3092 u44 44),(R Z6535 u98 98),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4839 u72 72) u100 100),(R (R Z7287 u82 82) u116 116),(R u79 Z556 79)⟩,⟨Z1341,Z5390,Z1341,Z1341⟩,⟨(R Z2157 u44 44),Z6003,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u63 Z3272 63),(R Z6698 u122 122),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z722,Z5086,(R Z7659 u122 122),Z722⟩,⟨Z1505,(R Z5528 u90 90),Z1505,Z1505⟩,⟨Z2360,Z6143,Z2360,Z2360⟩,⟨Z3579,Z6849,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z164,Z3827,(R Z7026 u122 122),Z164⟩,⟨(R u24 Z987 24),(R (R Z5225 u90 90) u100 100),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z1874,(R Z5734 u96 96),Z1874,Z1874⟩,⟨(R u118 (R (R Z2803 u102 102) u117 117) 118),Z6406,(R u118 (R (R Z2803 u102 102) u117 117) 118),(R u118 (R (R Z2803 u102 102) u117 117) 118)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4780 u72 72),(R (R Z7187 u82 82) u122 122),(R u1 Z408 1)⟩,⟨(R u24 Z1192 24),(R (R Z5329 u90 90) u96 96),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2043,Z5824,Z2043,Z2043⟩,⟨(R u127 Z3153 127),(R (R Z6560 u98 98) u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),(R (R Z4861 u72 72) u100 100),Z7427,(R u108 (R u76 Z610 76) 108)⟩,⟨Z1390,Z5413,Z1390,Z1390⟩,⟨(R u108 Z2217 108),Z6040,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3326,Z6736,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z745 79),(R Z5116 u96 96),(R Z7691 u98 98),(R u79 Z745 79)⟩,⟨Z1526,(R (R Z5552 u90 90) u102 102),Z1526,Z1526⟩,⟨Z2384,(R Z6174 u82 82),Z2384,Z2384⟩,⟨Z3632,(R Z6891 u98 98),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3672,(R Z6929 u116 116),(R u65 Z25 65)⟩,⟨(R u79 (R u76 Z791 76) 79),(R Z5160 u102 102),(R Z7735 u98 98),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5614 u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2469,(R Z6208 u82 82),Z2469,Z2469⟩⟩,⟨⟨(R u65 Z239 65),Z3874,Z7101,(R u65 Z239 65)⟩,⟨Z1052,(R Z5261 u96 96),Z1052,Z1052⟩,⟨Z1931,(R Z5764 u100 100),Z1931,Z1931⟩,⟨(R u49 Z2929 49),Z6459,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z466,(R Z4801 u72 72),(R (R Z7235 u82 82) u116 116),Z466⟩,⟨Z1260,Z5360,Z1260,Z1260⟩,⟨Z2084,Z5890,Z2084,Z2084⟩,⟨(R u63 Z3232 63),Z6607,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z686,(R Z4886 u72 72),Z7569,Z686⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z5458 u96 96),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2302,Z6087,Z2302,Z2302⟩,⟨Z3460,Z6768,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3708,Z6978,(R u65 Z66 65)⟩,⟨Z939,(R Z5194 u90 90),(R (R Z7765 u98 98) u122 122),Z939⟩,⟨Z1774,(R Z5669 u100 100),Z1774,Z1774⟩,⟨(R u49 Z2518 49),Z6248,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4279 u102 102),Z7122,(R Z294 u72 72)⟩,⟨(R u24 Z1090 24),(R Z5282 u102 102),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2003,(R Z5787 u100 100),Z2003,Z2003⟩,⟨(R u63 Z3023 63),Z6504,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z512,(R (R Z4819 u72 72) u90 90),(R (R (R Z7256 u82 82) u98 98) u122 122),Z512⟩,⟨Z1298,(R Z5378 u100 100),Z1298,Z1298⟩,⟨(R (R Z2135 u97 97) u121 121),Z5966,(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨(R u127 Z3257 127),(R Z6644 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z708,Z5073,(R Z7640 u116 116),Z708⟩,⟨Z1491,Z5506,Z1491,Z1491⟩,⟨Z2348,Z6122,Z2348,Z2348⟩,⟨Z3536,Z6830,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3761,(R (R Z7000 u98 98) u122 122),(R u65 Z118 65)⟩,⟨(R u24 Z975 24),(R Z5212 u100 100),(R Z7837 u116 116),(R u24 Z975 24)⟩,⟨Z1825,(R (R Z5717 u96 96) u102 102),Z1825,Z1825⟩,⟨(R Z2670 u50 50),(R Z6311 u98 98),(R Z2670 u50 50),(R Z2670 u50 50)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4767 u72 72),(R Z7157 u122 122),(R u79 Z346 79)⟩,⟨(R Z1179 u88 88),Z5315,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2031,(R Z5804 u102 102),Z2031,Z2031⟩,⟨(R Z3096 u44 44),(R Z6540 u98 98),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R (R (R Z4849 u72 72) u96 96) u100 100),Z7336,(R u108 (R u76 Z595 76) 108)⟩,⟨Z1366,Z5394,Z1366,Z1366⟩,⟨(R u108 Z2163 108),Z6016,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u127 Z3292 127),(R (R Z6707 u116 116) u122 122),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z5093 u102 102),Z7669,(R u15 Z728 15)⟩,⟨Z1510,(R (R Z5535 u90 90) u96 96),Z1510,Z1510⟩,⟨Z2364,Z6148,Z2364,Z2364⟩,⟨Z3591,Z6856,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3837,(R Z7042 u82 82),(R u76 Z175 76)⟩,⟨Z1004,(R Z5229 u90 90),Z1004,Z1004⟩,⟨Z1885,(R Z5740 u96 96),Z1885,Z1885⟩,⟨(R u63 Z2815 63),Z6414,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4784 u72 72),(R Z7193 u82 82),(R u1 Z421 1)⟩,⟨(R u24 Z1196 24),(R Z5333 u90 90),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2047,Z5840,Z2047,Z2047⟩,⟨Z3177,Z6571,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4865 u72 72) u100 100),Z7437,(R u15 Z620 15)⟩,⟨Z1395,Z5417,Z1395,Z1395⟩,⟨(R u108 Z2224 108),Z6052,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3352,Z6741,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z749 79),Z5135,Z7698,(R u79 Z749 79)⟩,⟨Z1546,(R (R Z5558 u90 90) u102 102),Z1546,Z1546⟩,⟨(R Z2395 u102 102),(R Z6186 u82 82),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3639,(R Z6901 u82 82),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3649,(R (R Z6907 u82 82) u98 98),(R u1 Z5 1)⟩,⟨(R u79 Z754 79),(R Z5145 u96 96),(R Z7709 u116 116),(R u79 Z754 79)⟩,⟨(R (R Z1552 u90 90) u96 96),(R Z5583 u90 90),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R Z2400 u102 102),(R (R Z6194 u82 82) u98 98),(R Z2400 u102 102),(R Z2400 u102 102)⟩⟩,⟨⟨(R u1 Z201 1),Z3854,(R Z7049 u82 82),(R u1 Z201 1)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z5236 u96 96),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z1897,(R Z5750 u96 96),Z1897,Z1897⟩,⟨(R u127 Z2852 127),Z6434,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4789 u72 72) u100 100),(R Z7216 u82 82),(R u65 Z437 65)⟩,⟨(R u24 Z1201 24),(R Z5338 u90 90),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2052,Z5848,Z2052,Z2052⟩,⟨(R Z3199 u54 54),Z6580,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4870 u72 72) u102 102),(R (R Z7450 u98 98) u116 116),(R u79 Z645 79)⟩,⟨Z1403,(R Z5424 u90 90),Z1403,Z1403⟩,⟨(R u108 (R u76 Z2272 76) 108),(R Z6062 u98 98),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3380,(R Z6749 u82 82),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3683,Z6939,(R u1 Z37 1)⟩,⟨Z875,Z5173,(R Z7744 u98 98),Z875⟩,⟨Z1725,Z5636,Z1725,Z1725⟩,⟨Z2478,(R Z6219 u82 82),Z2478,Z2478⟩⟩,⟨⟨Z260,Z3880,Z7109,Z260⟩,⟨(R (R Z1072 u81 81) u117 117),(R Z5267 u96 96),(R (R Z1072 u81 81) u117 117),(R (R Z1072 u81 81) u117 117)⟩,⟨Z1942,(R Z5772 u100 100),Z1942,Z1942⟩,⟨Z2977,Z6480,Z2977,Z2977⟩⟩,⟨⟨(R Z481 u12 12),(R Z4806 u72 72),(R Z7241 u82 82),(R Z481 u12 12)⟩,⟨(R (R (R Z1286 u81 81) u90 90) u121 121),(R Z5367 u96 96),(R (R (R Z1286 u81 81) u90 90) u121 121),(R (R (R Z1286 u81 81) u90 90) u121 121)⟩,⟨Z2096,Z5923,Z2096,Z2096⟩,⟨(R u63 Z3239 63),(R Z6619 u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z692,(R Z4898 u72 72),(R (R Z7596 u98 98) u122 122),Z692⟩,⟨Z1469,(R Z5463 u96 96),Z1469,Z1469⟩,⟨Z2327,(R Z6099 u122 122),Z2327,Z2327⟩,⟨Z3489,Z6784,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3721,Z6985,(R u1 Z91 1)⟩,⟨Z960,(R Z5199 u102 102),(R Z7781 u122 122),Z960⟩,⟨Z1789,Z5690,Z1789,Z1789⟩,⟨(R u49 Z2597 49),Z6272,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R Z4751 u72 72),(R Z7129 u98 98),(R (R Z299 u72 72) u102 102)⟩,⟨(R u118 Z1122 118),Z5296,(R u118 Z1122 118),(R u118 Z1122 118)⟩,⟨Z2010,(R Z5792 u102 102),Z2010,Z2010⟩,⟨(R u127 Z3051 127),(R Z6522 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4827 u72 72) u96 96),(R Z7268 u82 82),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1303,(R Z5383 u102 102),Z1303,Z1303⟩,⟨Z2144,(R Z5990 u98 98),Z2144,Z2144⟩,⟨(R u127 Z3263 127),(R Z6664 u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z715,(R Z5078 u100 100),(R Z7646 u98 98),Z715⟩,⟨Z1497,(R (R Z5511 u90 90) u100 100),Z1497,Z1497⟩,⟨Z2353,(R Z6131 u98 98),Z2353,Z2353⟩,⟨Z3559,(R Z6838 u122 122),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3771,Z7009,(R u65 Z130 65)⟩,⟨Z980,Z5218,Z980,Z980⟩,⟨Z1837,(R (R Z5722 u96 96) u102 102),Z1837,Z1837⟩,⟨(R u49 Z2717 49),Z6327,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4772 u72 72),(R (R Z7171 u116 116) u122 122),(R u24 Z365 24)⟩,⟨(R u24 Z1185 24),Z5320,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2036,(R Z5811 u102 102),Z2036,Z2036⟩,⟨Z3124,(R Z6547 u98 98),Z3124,Z3124⟩⟩,⟨⟨(R u76 Z603 76),(R (R Z4854 u72 72) u96 96),(R Z7354 u98 98),(R u76 Z603 76)⟩,⟨Z1375,Z5401,Z1375,Z1375⟩,⟨Z2189,(R Z6027 u122 122),Z2189,Z2189⟩,⟨Z3317,Z6720,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z735 15),(R Z5103 u90 90),(R Z7677 u122 122),(R u15 Z735 15)⟩,⟨Z1515,(R (R (R Z5542 u90 90) u100 100) u102 102),Z1515,Z1515⟩,⟨Z2369,(R Z6159 u116 116),Z2369,Z2369⟩,⟨Z3613,(R Z6873 u122 122),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3656,(R Z6911 u82 82),(R u1 Z9 1)⟩,⟨(R u15 Z761 15),(R Z5153 u100 100),(R Z7717 u122 122),(R u15 Z761 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5598 u96 96) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6199 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩⟩,⟨⟨(R u65 Z225 65),Z3861,(R Z7067 u122 122),(R u65 Z225 65)⟩,⟨Z1037,(R Z5247 u96 96),Z1037,Z1037⟩,⟨(R (R (R Z1920 u97 97) u102 102) u117 117),(R (R Z5754 u100 100) u102 102),(R (R (R Z1920 u97 97) u102 102) u117 117),(R (R (R Z1920 u97 97) u102 102) u117 117)⟩,⟨(R u24 Z2878 24),(R Z6447 u122 122),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4793 u72 72),(R (R Z7224 u82 82) u116 116),(R u65 Z447 65)⟩,⟨(R u24 Z1205 24),(R Z5343 u102 102),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R (R Z2077 u100 100) u102 102),Z5855,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R Z3203 u54 54),(R Z6591 u116 116),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4874 u72 72) u102 102),(R Z7467 u122 122),(R u79 Z656 79)⟩,⟨Z1412,Z5436,Z1412,Z1412⟩,⟨(R u108 Z2280 108),Z6068,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3413,(R (R Z6754 u82 82) u98 98),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3690,(R Z6970 u122 122),(R u1 Z41 1)⟩,⟨(R Z888 u50 50),Z5178,(R Z7750 u98 98),(R Z888 u50 50)⟩,⟨(R Z1736 u50 50),(R (R Z5654 u96 96) u102 102),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u108 Z2493 108),(R (R Z6224 u82 82) u116 116),(R u108 Z2493 108),(R u108 Z2493 108)⟩⟩,⟨⟨Z267,Z3886,Z7114,Z267⟩,⟨(R u24 Z1077 24),(R Z5272 u100 100),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R Z1950 u54 54),(R Z5776 u100 100),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R Z2986 u50 50),(R Z6490 u122 122),(R Z2986 u50 50),(R Z2986 u50 50)⟩⟩,⟨⟨(R Z485 u12 12),(R Z4811 u72 72),(R (R Z7247 u82 82) u122 122),(R Z485 u12 12)⟩,⟨Z1291,(R Z5371 u96 96),Z1291,Z1291⟩,⟨Z2108,Z5955,Z2108,Z2108⟩,⟨(R u127 Z3250 127),(R Z6628 u122 122),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z697,(R Z4903 u72 72),(R Z7622 u122 122),Z697⟩,⟨Z1478,(R Z5477 u102 102),Z1478,Z1478⟩,⟨Z2339,(R Z6104 u82 82),Z2339,Z2339⟩,⟨Z3496,Z6818,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3735,(R Z6991 u122 122),(R u1 Z102 1)⟩,⟨(R (R Z967 u81 81) u115 115),Z5205,Z7799,(R (R Z967 u81 81) u115 115)⟩,⟨(R (R (R Z1814 u97 97) u100 100) u115 115),(R (R Z5709 u96 96) u100 100),(R (R (R Z1814 u97 97) u100 100) u115 115),(R (R (R Z1814 u97 97) u100 100) u115 115)⟩,⟨Z2656,(R Z6290 u122 122),Z2656,Z2656⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4757 u72 72) u96 96),(R (R Z7134 u98 98) u116 116),(R u15 Z309 15)⟩,⟨Z1155,Z5307,Z1155,Z1155⟩,⟨Z2022,(R Z5797 u102 102),Z2022,Z2022⟩,⟨Z3073,(R Z6531 u122 122),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z550 79),(R Z4835 u72 72),(R (R Z7277 u82 82) u122 122),(R u79 Z550 79)⟩,⟨Z1307,(R Z5387 u102 102),Z1307,Z1307⟩,⟨Z2154,Z5996,Z2154,Z2154⟩,⟨(R u63 Z3269 63),(R Z6690 u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z719,Z5083,Z7653,Z719⟩,⟨Z1502,(R (R Z5522 u90 90) u100 100),Z1502,Z1502⟩,⟨Z2357,Z6138,Z2357,Z2357⟩,⟨Z3574,(R Z6844 u98 98),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z154,Z3794,Z7018,Z154⟩,⟨Z984,(R Z5222 u90 90),Z984,Z984⟩,⟨(R Z1844 u44 44),(R Z5730 u96 96),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u118 (R u114 Z2792 114) 118),(R Z6346 u122 122),(R u118 (R u114 Z2792 114) 118),(R u118 (R u114 Z2792 114) 118)⟩⟩,⟨⟨(R u24 Z372 24),(R Z4776 u72 72),(R Z7180 u82 82),(R u24 Z372 24)⟩,⟨(R u24 Z1189 24),Z5326,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2040,(R Z5815 u102 102),Z2040,Z2040⟩,⟨(R u63 Z3128 63),(R Z6556 u98 98),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R (R Z4858 u72 72) u96 96),(R Z7374 u116 116),(R u108 (R u76 Z607 76) 108)⟩,⟨Z1387,Z5406,Z1387,Z1387⟩,⟨(R Z2211 u44 44),Z6032,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3321,(R Z6728 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z742 79),(R Z5108 u90 90),(R Z7688 u98 98),(R u79 Z742 79)⟩,⟨Z1519,(R (R Z5547 u90 90) u100 100),Z1519,Z1519⟩,⟨Z2377,(R Z6168 u122 122),Z2377,Z2377⟩,⟨Z3618,(R Z6884 u82 82),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3666,Z6921,(R u65 Z20 65)⟩,⟨(R u15 Z768 15),(R Z5157 u102 102),(R Z7729 u122 122),(R u15 Z768 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5606 u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6204 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3866,(R Z7097 u98 98),(R u65 Z233 65)⟩,⟨Z1046,(R (R Z5258 u96 96) u100 100),Z1046,Z1046⟩,⟨Z1926,(R (R Z5758 u100 100) u102 102),Z1926,Z1926⟩,⟨(R (R Z2910 u88 88) u116 116),(R Z6455 u98 98),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨Z455,(R Z4798 u72 72),(R Z7229 u82 82),Z455⟩,⟨Z1247,(R Z5352 u96 96),Z1247,Z1247⟩,⟨(R (R Z2081 u72 72) u100 100),Z5872,(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,⟨(R u118 Z3218 118),(R Z6600 u122 122),(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4879 u72 72),(R Z7485 u122 122),(R u79 Z660 79)⟩,⟨Z1429,(R (R Z5455 u96 96) u102 102),Z1429,Z1429⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6076,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3452,(R (R Z6761 u82 82) u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3697,Z6974,(R u1 Z45 1)⟩,⟨Z934,Z5189,(R (R Z7756 u98 98) u116 116),Z934⟩,⟨Z1771,(R Z5662 u96 96),Z1771,Z1771⟩,⟨Z2504,Z6242,Z2504,Z2504⟩⟩,⟨⟨Z272,(R Z4259 u90 90),Z7119,Z272⟩,⟨Z1082,(R Z5277 u102 102),Z1082,Z1082⟩,⟨Z1999,(R Z5784 u100 100),Z1999,Z1999⟩,⟨(R Z2991 u50 50),(R Z6496 u98 98),(R Z2991 u50 50),(R Z2991 u50 50)⟩⟩,⟨⟨(R u76 Z498 76),(R (R (R Z4816 u72 72) u90 90) u100 100),(R (R Z7251 u82 82) u98 98),(R u76 Z498 76)⟩,⟨Z1295,(R Z5375 u100 100),Z1295,Z1295⟩,⟨(R Z2131 u97 97),(R Z5962 u82 82),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R u127 Z3254 127),Z6640,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z705,(R Z5064 u102 102),Z7634,Z705⟩,⟨Z1482,Z5491,Z1482,Z1482⟩,⟨Z2344,Z6112,Z2344,Z2344⟩,⟨Z3517,Z6825,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3758,(R Z6995 u98 98),(R u65 Z115 65)⟩,⟨Z972,Z5209,(R Z7820 u116 116),Z972⟩,⟨Z1821,(R (R Z5714 u96 96) u100 100),Z1821,Z1821⟩,⟨Z2666,Z6302,Z2666,Z2666⟩⟩,⟨⟨(R u79 Z341 79),(R Z4764 u72 72),(R Z7144 u122 122),(R u79 Z341 79)⟩,⟨Z1174,Z5311,Z1174,Z1174⟩,⟨Z2028,(R Z5801 u102 102),Z2028,Z2028⟩,⟨Z3093,(R Z6536 u98 98),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4840 u72 72) u102 102),(R (R Z7289 u82 82) u122 122),(R u79 Z557 79)⟩,⟨Z1343,Z5391,Z1343,Z1343⟩,⟨(R Z2158 u44 44),Z6004,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u63 Z3273 63),(R Z6699 u122 122),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z723,Z5087,Z7660,Z723⟩,⟨Z1506,(R Z5531 u90 90),Z1506,Z1506⟩,⟨Z2361,Z6144,Z2361,Z2361⟩,⟨Z3582,Z6852,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3828,(R Z7031 u116 116),(R Z165 u12 12)⟩,⟨(R u24 Z988 24),(R (R Z5226 u90 90) u102 102),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z1875,(R Z5735 u96 96),Z1875,Z1875⟩,⟨Z2806,(R Z6410 u98 98),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z411 1),(R Z4781 u72 72),(R Z7190 u82 82),(R u1 Z411 1)⟩,⟨(R u24 Z1193 24),(R (R Z5330 u90 90) u100 100),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2044,Z5830,Z2044,Z2044⟩,⟨(R u127 Z3154 127),(R (R Z6566 u98 98) u122 122),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R (R Z4862 u72 72) u100 100),(R Z7434 u98 98),(R u108 (R u76 Z611 76) 108)⟩,⟨Z1392,Z5414,Z1392,Z1392⟩,⟨(R u108 Z2218 108),Z6042,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3327,Z6737,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z746 79),(R Z5127 u96 96),(R Z7693 u98 98),(R u79 Z746 79)⟩,⟨Z1534,(R (R Z5554 u90 90) u102 102),Z1534,Z1534⟩,⟨Z2386,(R Z6176 u82 82),Z2386,Z2386⟩,⟨Z3633,Z6894,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3675,Z6934,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5161 u102 102),(R Z7737 u98 98),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5615 u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2470,(R Z6210 u82 82),Z2470,Z2470⟩⟩,⟨⟨Z247,Z3875,(R Z7104 u116 116),Z247⟩,⟨Z1057,(R Z5263 u96 96),Z1057,Z1057⟩,⟨Z1933,(R Z5765 u100 100),Z1933,Z1933⟩,⟨(R u49 Z2930 49),Z6460,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z476,(R (R Z4802 u72 72) u96 96),(R (R Z7237 u82 82) u122 122),Z476⟩,⟨Z1273,(R (R Z5363 u96 96) u100 100),Z1273,Z1273⟩,⟨Z2086,(R Z5914 u98 98),Z2086,Z2086⟩,⟨(R u63 Z3233 63),Z6608,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z688,(R Z4887 u72 72),Z7571,Z688⟩,⟨Z1447,(R Z5459 u96 96),Z1447,Z1447⟩,⟨Z2303,(R Z6090 u116 116),Z2303,Z2303⟩,⟨Z3463,Z6772,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z3710,(R Z6979 u116 116),(R (R Z87 u82 82) u98 98)⟩,⟨Z940,Z5195,(R (R (R Z7767 u98 98) u116 116) u122 122),Z940⟩,⟨Z1783,(R Z5671 u100 100),Z1783,Z1783⟩,⟨(R u49 Z2520 49),(R Z6254 u98 98),(R u49 Z2520 49),(R u49 Z2520 49)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4301,Z7124,(R (R Z295 u72 72) u102 102)⟩,⟨Z1093,(R Z5283 u102 102),Z1093,Z1093⟩,⟨Z2004,(R Z5788 u100 100),Z2004,Z2004⟩,⟨(R u63 Z3024 63),Z6507,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4822 u72 72) u90 90),(R Z7258 u82 82),(R u15 Z525 15)⟩,⟨Z1299,(R Z5379 u100 100),Z1299,Z1299⟩,⟨Z2136,Z5968,Z2136,Z2136⟩,⟨(R u127 Z3258 127),(R Z6651 u122 122),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z711,(R Z5074 u90 90),(R Z7642 u122 122),Z711⟩,⟨Z1492,Z5507,Z1492,Z1492⟩,⟨Z2349,Z6124,Z2349,Z2349⟩,⟨Z3546,Z6832,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3762,Z7001,(R u65 Z126 65)⟩,⟨(R u24 Z976 24),(R Z5213 u102 102),(R Z7839 u122 122),(R u24 Z976 24)⟩,⟨Z1828,(R (R Z5718 u96 96) u102 102),Z1828,Z1828⟩,⟨(R Z2671 u50 50),(R Z6312 u98 98),(R Z2671 u50 50),(R Z2671 u50 50)⟩⟩,⟨⟨(R Z349 u72 72),(R Z4768 u72 72),Z7159,(R Z349 u72 72)⟩,⟨(R Z1180 u88 88),(R Z5316 u96 96),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2032,(R Z5807 u102 102),Z2032,Z2032⟩,⟨(R Z3097 u44 44),(R Z6541 u98 98),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u76 Z599 76),(R (R (R Z4850 u72 72) u96 96) u102 102),(R Z7340 u116 116),(R u76 Z599 76)⟩,⟨Z1367,Z5395,Z1367,Z1367⟩,⟨(R u108 Z2166 108),(R Z6018 u116 116),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 Z3293 127),(R (R Z6708 u116 116) u122 122),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z730 15),Z5099,(R Z7670 u116 116),(R u15 Z730 15)⟩,⟨Z1511,(R (R Z5538 u90 90) u96 96),Z1511,Z1511⟩,⟨Z2365,Z6154,Z2365,Z2365⟩,⟨Z3593,Z6865,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3842,(R (R Z7043 u82 82) u98 98),(R u76 Z181 76)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z5230 u90 90),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z1892,(R Z5741 u96 96),Z1892,Z1892⟩,⟨(R u63 Z2820 63),Z6416,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4785 u72 72) u90 90),(R Z7195 u82 82),(R u1 Z423 1)⟩,⟨(R u24 Z1197 24),(R Z5334 u90 90),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2048,Z5843,Z2048,Z2048⟩,⟨Z3183,Z6572,Z3183,Z3183⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4866 u72 72) u100 100),Z7440,(R u15 Z621 15)⟩,⟨Z1396,(R Z5418 u90 90),Z1396,Z1396⟩,⟨Z2229,Z6054,Z2229,Z2229⟩,⟨Z3357,Z6742,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z750 79),Z5137,Z7701,(R u79 Z750 79)⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z5563 u90 90),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R Z2396 u102 102),(R Z6187 u82 82),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3641,(R Z6902 u82 82),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3651,(R Z6908 u82 82),(R u1 Z6 1)⟩,⟨(R u79 Z755 79),(R Z5146 u96 96),(R Z7711 u122 122),(R u79 Z755 79)⟩,⟨Z1553,(R Z5584 u90 90),Z1553,Z1553⟩,⟨Z2401,(R (R Z6195 u82 82) u98 98),Z2401,Z2401⟩⟩,⟨⟨(R u1 Z212 1),Z3858,(R (R Z7050 u82 82) u116 116),(R u1 Z212 1)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),(R Z5237 u100 100),(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨Z1912,(R Z5751 u96 96),Z1912,Z1912⟩,⟨(R (R Z2855 u115 115) u117 117),(R Z6438 u116 116),(R (R Z2855 u115 115) u117 117),(R (R Z2855 u115 115) u117 117)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4790 u72 72) u102 102),(R (R Z7217 u82 82) u98 98),(R u65 Z440 65)⟩,⟨(R u24 Z1202 24),(R Z5339 u90 90),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2053,Z5849,Z2053,Z2053⟩,⟨Z3200,Z6587,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4871 u72 72) u102 102),(R (R Z7452 u98 98) u122 122),(R u79 Z646 79)⟩,⟨Z1405,(R Z5427 u90 90),Z1405,Z1405⟩,⟨(R u108 Z2274 108),(R Z6063 u98 98),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3395,(R Z6751 u82 82),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3684,(R Z6943 u116 116),(R u1 Z38 1)⟩,⟨Z885,Z5174,(R (R Z7745 u98 98) u116 116),Z885⟩,⟨(R Z1733 u50 50),Z5640,(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨(R Z2479 u44 44),(R Z6220 u82 82),(R Z2479 u44 44),(R Z2479 u44 44)⟩⟩,⟨⟨Z261,Z3881,Z7110,Z261⟩,⟨(R (R Z1074 u81 81) u117 117),(R (R Z5268 u100 100) u102 102),(R (R Z1074 u81 81) u117 117),(R (R Z1074 u81 81) u117 117)⟩,⟨(R Z1945 u54 54),(R Z5773 u100 100),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨Z2978,(R Z6482 u116 116),Z2978,Z2978⟩⟩,⟨⟨(R Z482 u12 12),(R Z4807 u72 72),(R Z7242 u82 82),(R Z482 u12 12)⟩,⟨(R (R Z1287 u81 81) u121 121),(R Z5368 u96 96),(R (R Z1287 u81 81) u121 121),(R (R Z1287 u81 81) u121 121)⟩,⟨Z2104,Z5930,Z2104,Z2104⟩,⟨(R u63 Z3247 63),(R Z6620 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z694,(R Z4899 u72 72),(R Z7604 u122 122),Z694⟩,⟨Z1470,(R (R Z5464 u100 100) u102 102),Z1470,Z1470⟩,⟨Z2329,(R Z6100 u122 122),Z2329,Z2329⟩,⟨Z3491,(R Z6790 u116 116),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3722,Z6986,(R u1 Z92 1)⟩,⟨(R Z964 u81 81),Z5201,(R Z7791 u116 116),(R Z964 u81 81)⟩,⟨Z1791,Z5692,Z1791,Z1791⟩,⟨(R u49 Z2598 49),Z6280,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z300,(R Z4752 u72 72),(R Z7130 u98 98),Z300⟩,⟨(R (R Z1123 u82 82) u88 88),Z5297,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2015,(R Z5793 u102 102),Z2015,Z2015⟩,⟨(R u127 Z3063 127),(R Z6523 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z4828 u72 72) u100 100),(R (R Z7269 u82 82) u116 116),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1304,(R Z5384 u102 102),Z1304,Z1304⟩,⟨Z2145,(R Z5991 u98 98),Z2145,Z2145⟩,⟨(R u63 Z3265 63),(R Z6670 u122 122),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z716,(R Z5079 u102 102),(R Z7648 u98 98),Z716⟩,⟨Z1499,(R Z5514 u90 90),Z1499,Z1499⟩,⟨Z2354,(R Z6132 u98 98),Z2354,Z2354⟩,⟨Z3561,(R Z6839 u98 98),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z139,Z3773,Z7012,Z139⟩,⟨(R u24 Z981 24),Z5219,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R Z1839 u44 44),(R (R Z5723 u96 96) u102 102),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u49 Z2718 49),Z6335,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨Z366,(R (R Z4773 u72 72) u96 96),(R Z7176 u82 82),Z366⟩,⟨(R u24 Z1186 24),Z5323,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2037,(R Z5812 u102 102),Z2037,Z2037⟩,⟨(R u63 Z3125 63),(R Z6548 u98 98),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),(R (R Z4855 u72 72) u96 96),(R Z7355 u98 98),(R u108 (R u76 Z604 76) 108)⟩,⟨Z1376,Z5402,Z1376,Z1376⟩,⟨Z2203,(R Z6028 u122 122),Z2203,Z2203⟩,⟨Z3318,(R Z6721 u98 98),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z736 15),(R (R Z5104 u90 90) u96 96),(R Z7682 u116 116),(R u15 Z736 15)⟩,⟨Z1516,(R (R Z5544 u90 90) u100 100),Z1516,Z1516⟩,⟨Z2370,(R Z6160 u116 116),Z2370,Z2370⟩,⟨Z3614,(R Z6878 u116 116),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3661,(R Z6913 u82 82),(R u1 Z12 1)⟩,⟨(R u15 Z762 15),(R Z5154 u100 100),(R Z7720 u116 116),(R u15 Z762 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5599 u96 96) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6200 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩⟩,⟨⟨(R u65 Z226 65),Z3862,Z7071,(R u65 Z226 65)⟩,⟨Z1038,(R Z5248 u100 100),Z1038,Z1038⟩,⟨(R (R (R Z1922 u97 97) u102 102) u117 117),(R (R Z5755 u100 100) u102 102),(R (R (R Z1922 u97 97) u102 102) u117 117),(R (R (R Z1922 u97 97) u102 102) u117 117)⟩,⟨(R Z2880 u54 54),(R Z6448 u122 122),(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4795 u72 72),(R (R Z7226 u82 82) u122 122),(R u65 Z449 65)⟩,⟨(R u24 Z1208 24),Z5345,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u102 102),Z5860,(R (R (R Z2078 u72 72) u100 100) u102 102),(R (R (R Z2078 u72 72) u100 100) u102 102)⟩,⟨(R u118 Z3211 118),(R Z6592 u116 116),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4875 u72 72) u102 102),Z7468,(R u79 Z657 79)⟩,⟨(R Z1415 u12 12),Z5440,(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z6071,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3417,(R Z6755 u82 82),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3691,Z6971,(R u1 Z42 1)⟩,⟨(R Z889 u50 50),Z5179,(R (R Z7751 u98 98) u116 116),(R Z889 u50 50)⟩,⟨(R Z1737 u50 50),(R Z5656 u96 96),(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨Z2495,(R (R Z6230 u82 82) u122 122),Z2495,Z2495⟩⟩,⟨⟨Z268,(R Z4197 u90 90),(R Z7115 u116 116),Z268⟩,⟨(R u24 Z1078 24),(R Z5273 u100 100),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z1977,(R Z5780 u100 100),Z1977,Z1977⟩,⟨(R Z2987 u50 50),(R Z6492 u122 122),(R Z2987 u50 50),(R Z2987 u50 50)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4812 u72 72),(R (R Z7248 u82 82) u98 98),(R u76 Z486 76)⟩,⟨Z1292,(R Z5372 u96 96),Z1292,Z1292⟩,⟨Z2110,Z5956,Z2110,Z2110⟩,⟨(R u127 Z3251 127),Z6631,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z702,Z5057,(R Z7629 u122 122),Z702⟩,⟨Z1479,(R Z5478 u102 102),Z1479,Z1479⟩,⟨Z2340,Z6106,Z2340,Z2340⟩,⟨Z3498,(R Z6819 u98 98),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3746,(R Z6992 u98 98),(R u1 Z103 1)⟩,⟨(R (R Z969 u81 81) u115 115),Z5206,(R Z7800 u116 116),(R (R Z969 u81 81) u115 115)⟩,⟨(R (R (R Z1815 u97 97) u100 100) u115 115),(R (R Z5710 u96 96) u100 100),(R (R (R Z1815 u97 97) u100 100) u115 115),(R (R (R Z1815 u97 97) u100 100) u115 115)⟩,⟨Z2657,(R Z6291 u122 122),Z2657,Z2657⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4758 u72 72) u100 100),(R (R Z7136 u98 98) u122 122),(R u15 Z315 15)⟩,⟨Z1167,Z5308,Z1167,Z1167⟩,⟨Z2024,(R Z5798 u102 102),Z2024,Z2024⟩,⟨Z3082,(R Z6532 u122 122),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z551 79),(R Z4836 u72 72),(R Z7279 u82 82),(R u79 Z551 79)⟩,⟨Z1308,(R Z5388 u102 102),Z1308,Z1308⟩,⟨Z2155,Z5999,Z2155,Z2155⟩,⟨(R u63 Z3270 63),(R Z6691 u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z720,Z5084,Z7656,Z720⟩,⟨Z1503,(R (R Z5523 u90 90) u102 102),Z1503,Z1503⟩,⟨Z2358,Z6139,Z2358,Z2358⟩,⟨Z3575,(R (R Z6845 u98 98) u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z160,Z3799,(R Z7019 u116 116),Z160⟩,⟨Z985,(R Z5223 u90 90),Z985,Z985⟩,⟨Z1871,(R Z5732 u96 96),Z1871,Z1871⟩,⟨(R u118 Z2794 118),(R Z6347 u122 122),(R u118 Z2794 118),(R u118 Z2794 118)⟩⟩,⟨⟨Z375,(R Z4777 u72 72),(R Z7181 u82 82),Z375⟩,⟨(R u24 Z1190 24),(R Z5327 u90 90),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2041,(R Z5816 u102 102),Z2041,Z2041⟩,⟨(R u63 Z3138 63),(R (R Z6558 u98 98) u116 116),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u76 Z608 76),(R (R (R Z4859 u72 72) u100 100) u102 102),(R Z7380 u116 116),(R u76 Z608 76)⟩,⟨Z1388,Z5408,Z1388,Z1388⟩,⟨(R Z2212 u44 44),(R Z6034 u82 82),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3324,(R Z6731 u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z743 79),(R Z5112 u90 90),(R Z7689 u98 98),(R u79 Z743 79)⟩,⟨Z1520,(R (R Z5548 u90 90) u100 100),Z1520,Z1520⟩,⟨Z2378,(R Z6170 u82 82),Z2378,Z2378⟩,⟨Z3619,Z6889,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3668,(R Z6922 u98 98),(R u65 Z21 65)⟩,⟨(R u79 (R u76 Z785 76) 79),(R Z5158 u102 102),(R (R Z7731 u116 116) u122 122),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u24 Z1617 24),(R (R Z5608 u100 100) u102 102),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6206 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3868,Z7098,(R u65 Z237 65)⟩,⟨Z1048,(R (R Z5259 u96 96) u102 102),Z1048,Z1048⟩,⟨Z1928,(R (R Z5759 u100 100) u102 102),Z1928,Z1928⟩,⟨(R u49 Z2920 49),(R Z6456 u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z459,(R (R Z4799 u72 72) u90 90),(R Z7231 u82 82),Z459⟩,⟨Z1248,(R Z5353 u100 100),Z1248,Z1248⟩,⟨(R (R (R Z2082 u72 72) u100 100) u102 102),Z5882,(R (R (R Z2082 u72 72) u100 100) u102 102),(R (R (R Z2082 u72 72) u100 100) u102 102)⟩,⟨(R u118 Z3223 118),Z6603,(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨Z671,(R Z4880 u72 72),Z7567,Z671⟩,⟨(R u76 Z1430 76),(R Z5456 u96 96),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2295,Z6079,Z2295,Z2295⟩,⟨Z3456,(R (R Z6763 u82 82) u122 122),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3703,Z6975,(R u65 Z62 65)⟩,⟨Z935,Z5191,(R (R Z7758 u98 98) u122 122),Z935⟩,⟨Z1772,(R (R Z5663 u100 100) u102 102),Z1772,Z1772⟩,⟨(R u49 Z2514 49),Z6244,(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨Z281,(R Z4269 u96 96),Z7120,Z281⟩,⟨(R u24 Z1087 24),(R Z5278 u102 102),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2001,(R Z5785 u100 100),Z2001,Z2001⟩,⟨Z3018,Z6499,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z500 76),(R (R (R Z4817 u72 72) u90 90) u102 102),(R (R Z7253 u82 82) u98 98),(R u76 Z500 76)⟩,⟨Z1296,(R Z5376 u100 100),Z1296,Z1296⟩,⟨(R (R Z2133 u97 97) u121 121),(R Z5963 u82 82),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨(R u127 Z3255 127),(R Z6642 u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z706,Z5070,Z7636,Z706⟩,⟨Z1483,Z5496,Z1483,Z1483⟩,⟨Z2345,Z6118,Z2345,Z2345⟩,⟨Z3519,(R Z6826 u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3759,(R Z6997 u98 98),(R u65 Z116 65)⟩,⟨Z973,Z5210,(R Z7827 u116 116),Z973⟩,⟨Z1822,(R (R Z5715 u96 96) u100 100),Z1822,Z1822⟩,⟨Z2667,Z6306,Z2667,Z2667⟩⟩,⟨⟨(R u79 Z343 79),(R Z4765 u72 72),(R Z7151 u122 122),(R u79 Z343 79)⟩,⟨(R Z1176 u88 88),Z5312,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2029,(R Z5802 u102 102),Z2029,Z2029⟩,⟨(R Z3094 u44 44),(R Z6538 u98 98),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4842 u72 72),(R (R (R Z7291 u82 82) u116 116) u122 122),(R u76 Z593 76)⟩,⟨Z1363,Z5392,Z1363,Z1363⟩,⟨(R Z2159 u44 44),Z6008,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u63 Z3274 63),(R Z6700 u122 122),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z726 15),Z5090,Z7663,(R u15 Z726 15)⟩,⟨Z1507,(R (R (R Z5532 u90 90) u96 96) u100 100),Z1507,Z1507⟩,⟨Z2362,Z6146,Z2362,Z2362⟩,⟨Z3585,(R Z6853 u116 116),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3829,(R Z7040 u82 82),(R Z166 u12 12)⟩,⟨(R u24 Z989 24),(R Z5227 u90 90),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z1879,(R Z5736 u96 96),Z1879,Z1879⟩,⟨(R u63 Z2808 63),(R Z6411 u98 98),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4782 u72 72),(R Z7191 u82 82),(R u1 Z414 1)⟩,⟨(R u24 Z1194 24),(R (R Z5331 u90 90) u102 102),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2045,Z5832,Z2045,Z2045⟩,⟨(R u127 Z3166 127),(R (R Z6567 u98 98) u122 122),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u76 Z612 76),(R (R Z4863 u72 72) u100 100),Z7435,(R u76 Z612 76)⟩,⟨Z1393,Z5415,Z1393,Z1393⟩,⟨(R u108 Z2219 108),Z6050,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3345,(R Z6738 u98 98),Z3345,Z3345⟩⟩,⟨⟨(R u79 Z747 79),(R Z5128 u100 100),(R (R Z7694 u98 98) u116 116),(R u79 Z747 79)⟩,⟨Z1535,(R (R Z5555 u90 90) u102 102),Z1535,Z1535⟩,⟨Z2390,(R Z6182 u82 82),Z2390,Z2390⟩,⟨Z3635,Z6895,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3677,Z6935,(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5162 u102 102),(R (R Z7738 u98 98) u116 116),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5621 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2475 u44 44),(R Z6211 u82 82),(R Z2475 u44 44),(R Z2475 u44 44)⟩⟩,⟨⟨Z249,Z3877,(R Z7106 u122 122),Z249⟩,⟨Z1063,(R Z5264 u96 96),Z1063,Z1063⟩,⟨Z1935,(R Z5769 u100 100),Z1935,Z1935⟩,⟨(R u49 Z2932 49),Z6463,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z477,(R (R Z4803 u72 72) u100 100),(R (R Z7238 u82 82) u98 98),Z477⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z5364 u96 96) u102 102),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2087,(R Z5915 u98 98),Z2087,Z2087⟩,⟨(R u63 Z3234 63),Z6615,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z689,(R Z4888 u72 72),(R Z7577 u122 122),Z689⟩,⟨Z1452,(R Z5460 u96 96),Z1452,Z1452⟩,⟨Z2318,(R Z6091 u116 116),Z2318,Z2318⟩,⟨Z3465,(R Z6776 u116 116),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z88,Z3716,(R Z6981 u122 122),Z88⟩,⟨Z948,Z5196,Z7769,Z948⟩,⟨Z1786,(R Z5676 u102 102),Z1786,Z1786⟩,⟨(R (R u49 Z2524 49) u50 50),(R Z6256 u98 98),(R (R u49 Z2524 49) u50 50),(R (R u49 Z2524 49) u50 50)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4303,(R Z7125 u116 116),(R (R Z296 u72 72) u102 102)⟩,⟨Z1110,Z5290,Z1110,Z1110⟩,⟨Z2006,(R Z5789 u102 102),Z2006,Z2006⟩,⟨(R u63 Z3025 63),Z6511,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z529 15),(R (R Z4823 u72 72) u90 90),(R (R Z7262 u82 82) u116 116),(R u15 Z529 15)⟩,⟨Z1300,(R Z5380 u100 100),Z1300,Z1300⟩,⟨Z2141,Z5982,Z2141,Z2141⟩,⟨(R u127 Z3259 127),Z6659,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z712,Z5075,(R Z7643 u98 98),Z712⟩,⟨Z1494,Z5508,Z1494,Z1494⟩,⟨Z2350,Z6126,Z2350,Z2350⟩,⟨Z3547,Z6833,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3763,Z7002,(R u65 Z127 65)⟩,⟨(R u24 Z977 24),Z5214,(R (R Z7841 u116 116) u122 122),(R u24 Z977 24)⟩,⟨Z1830,(R (R Z5719 u96 96) u102 102),Z1830,Z1830⟩,⟨(R Z2673 u50 50),Z6315,(R Z2673 u50 50),(R Z2673 u50 50)⟩⟩,⟨⟨Z354,(R Z4769 u72 72),(R Z7162 u122 122),Z354⟩,⟨Z1181,(R Z5317 u100 100),Z1181,Z1181⟩,⟨Z2033,(R Z5808 u102 102),Z2033,Z2033⟩,⟨(R u108 Z3107 108),(R Z6542 u98 98),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R (R Z4851 u72 72) u96 96),(R Z7343 u98 98),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1369,Z5396,Z1369,Z1369⟩,⟨Z2169,(R Z6019 u116 116),Z2169,Z2169⟩,⟨(R u127 Z3295 127),Z6713,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z731 15),Z5100,(R Z7672 u122 122),(R u15 Z731 15)⟩,⟨Z1512,(R (R Z5539 u90 90) u96 96),Z1512,Z1512⟩,⟨Z2366,Z6155,Z2366,Z2366⟩,⟨Z3595,(R Z6866 u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z3843,(R Z7044 u82 82),(R (R Z190 u72 72) u100 100)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R Z5231 u90 90),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z1893,(R Z5745 u96 96),Z1893,Z1893⟩,⟨(R u63 Z2826 63),Z6420,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4786 u72 72),(R (R Z7199 u82 82) u116 116),(R u1 Z424 1)⟩,⟨(R u24 Z1198 24),(R Z5335 u90 90),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2049,Z5844,Z2049,Z2049⟩,⟨Z3189,Z6575,Z3189,Z3189⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4867 u72 72) u100 100),(R Z7441 u116 116),(R u15 Z622 15)⟩,⟨Z1398,(R Z5419 u90 90),Z1398,Z1398⟩,⟨Z2241,Z6055,Z2241,Z2241⟩,⟨Z3359,(R Z6745 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5138 u96 96) u100 100),(R Z7702 u116 116),(R u79 Z751 79)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z5569 u90 90),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2397,(R Z6188 u82 82),Z2397,Z2397⟩,⟨Z3642,(R Z6904 u82 82),Z3642,Z3642⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30233 ok30233)
