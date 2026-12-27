import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s23925 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3449251) (lf 8117540278809540624454) (lf 90117)) (node (lf 90068884478223274941366282) (lf 8265069178910537269288) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14832771213) (lf 14966997074) (lf 14832771213) (lf 14832771213)) (node (lf 16040911023) (lf 8560262109091584475156) (lf 16040911023) (lf 16040911023))) (node (node (lf 1206988891270258698) (lf 107213926858796) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 8929061901273685835922) (lf 1008901980485746734) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 48933972254741) (lf 1004413780866187334) (lf 48933972254741) (lf 48933972254741)) (node (lf 17248887001) (lf 972892974139195428) (lf 17248887001) (lf 17248887001))) (node (node (lf 12416376969) (lf 1008908582051905594) (lf 12416376969) (lf 12416376969)) (node (lf 103916399583387) (lf 9298167937122211463254) (lf 103916399583387) (lf 103916399583387)) (node (lf 139103322218653) (lf 8117369107938839773192) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658067569) (lf 118759604551736) (lf 8658067569) (lf 8658067569))) (node (node (lf 1564815) (lf 837755296490618908) (lf 1564815) (lf 1564815)) (node (lf 1597507) (lf 1004418175557320724) (lf 1597507) (lf 1597507)) (node (lf 15638257831) (lf 8707836057283482812428) (lf 15638257831) (lf 15638257831)) (node (lf 3473723) (lf 8560280139982768406578) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1335443) (lf 774708756574732316) (lf 9003002015344788996178) (lf 1335443)) (node (lf 59926403964965) (lf 8264925065921484406828) (lf 59926403964965) (lf 59926403964965)) (node (lf 100949364644900102929465358) (lf 1004411580500721714) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1153054011731837160) (lf 972870983906312228) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1171595) (lf 95668450787374) (lf 1171595) (lf 1171595)) (node (lf 64325255864341) (lf 123151745450036) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798002144061571222) (lf 1062972121162809418) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980598971) (lf 118758396592166) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537361555) (lf 1080971125838446656) (lf 10537361555) (lf 10537361555)) (node (lf 68723570860085) (lf 882810539452432392) (lf 68723570860085) (lf 68723570860085)) (node (lf 106390194929471084095471648) (lf 8560172030501967134728) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3219847) (lf 120959433146436) (lf 3219847) (lf 3219847))) (node (node (lf 55528894341157) (lf 981870486714220572) (lf 55528894341157) (lf 55528894341157)) (node (lf 47834057990151) (lf 107764957872164) (lf 47834057990151) (lf 47834057990151)) (node (lf 16175145129) (lf 97866467393556) (lf 16175145129) (lf 16175145129)) (node (lf 3457353) (lf 8560181064089500958776) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13221666949) (lf 1008895937198424092) (lf 13221666949) (lf 13221666949)) (node (lf 129753983303820) (lf 9297978762848117375020) (lf 129753983303820) (lf 129753983303820)) (node (lf 1712335) (lf 1004410481391730744) (lf 1712335) (lf 1712335)) (node (lf 16846315699) (lf 891810587452260388) (lf 16846315699) (lf 16846315699))) (node (node (lf 3422724115) (lf 107214597963828) (lf 3422724115) (lf 3422724115)) (node (lf 100617327796375) (lf 864793388674187322) (lf 100617327796375) (lf 100617327796375)) (node (lf 67626072694859) (lf 1099000919121363032) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067180221) (lf 9002893904764476096550) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 85835946946058649289785356) (lf 123158389325908) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 103916399599773) (lf 1004396184787566604) (lf 103916399599773) (lf 103916399599773)) (node (lf 1892515) (lf 7231790286609372577804) (lf 1892515) (lf 1892515)) (node (lf 3359007) (lf 129756331606096) (lf 3359007) (lf 3359007))) (node (node (lf 127005875364007) (lf 7895981175048344272936) (lf 127005875364007) (lf 127005875364007)) (node (lf 5973352517) (lf 1004417077253636134) (lf 5973352517) (lf 5973352517)) (node (lf 16846250155) (lf 8560090972305744085012) (lf 16846250155) (lf 16846250155)) (node (lf 3424599) (lf 8707773033276978577468) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1138699) (lf 927833893154439208) (lf 1138699) (lf 1138699)) (node (lf 1071961176664227982) (lf 1135001672419541036) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1089990970752647314) (lf 1004421476776607804) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880279) (lf 936856480001851428) (lf 16577880279) (lf 16577880279))) (node (node (lf 10182981059645083369476) (lf 864791194952532022) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12416639145) (lf 981897974504915022) (lf 12416639145) (lf 12416639145)) (node (lf 53332555817045) (lf 1098953083654012936) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105595) (lf 8117414162626811232298) (lf 2105595) (lf 2105595))) (node (node (lf 990878240020267148) (lf 6346436651858344083484) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 516143) (lf 105013292859412) (lf 516143) (lf 516143)) (node (lf 7852564549) (lf 101164465455116) (lf 7852564549) (lf 7852564549)) (node (lf 3359023) (lf 7969822200036403380274) (lf 3359023) (lf 3359023))) (node (node (lf 57728185999369) (lf 1134999473396023336) (lf 57728185999369) (lf 57728185999369)) (node (lf 14698537163) (lf 1098983323848310826) (lf 14698537163) (lf 14698537163)) (node (lf 16980484325) (lf 8707745989688981749780) (lf 16980484325) (lf 16980484325)) (node (lf 3211625) (lf 9002956971651933814852) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1106053) (lf 3416479) (lf 8707908146763358076998) (lf 1106053)) (node (lf 129204361732267) (lf 981877083783987240) (lf 129204361732267) (lf 129204361732267)) (node (lf 15906414733) (lf 14967079004) (lf 15906414733) (lf 15906414733)) (node (lf 62129722695761) (lf 9003074038853966594068) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11610988683) (lf 878307491996762156) (lf 11610988683) (lf 11610988683)) (node (lf 64325255864371) (lf 864791188308672564) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327672045589) (lf 1004421477447696454) (lf 64327672045589) (lf 64327672045589)) (node (lf 1153056760913526968) (lf 1062968266563715108) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 14563844233) (lf 1135009371618508858) (lf 14563844233) (lf 14563844233)) (node (lf 7010609527555859234970) (lf 122609103093823) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 794719) (lf 7305739390291907379208) (lf 794719) (lf 794719)) (node (lf 8657969217) (lf 108864268189756) (lf 8657969217) (lf 8657969217))) (node (node (lf 6509830173) (lf 819740899725983772) (lf 6509830173) (lf 6509830173)) (node (lf 1614019) (lf 1062954525352886292) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 882786895388770324) (lf 16577781927) (lf 16577781927)) (node (lf 3408193) (lf 9002857885863061717048) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483101701) (lf 107212853116956) (lf 8707854113463434182744) (lf 2483101701)) (node (lf 33538124849165) (lf 837764092583641132) (lf 33538124849165) (lf 33538124849165)) (node (lf 131405532717255) (lf 1004417078058942514) (lf 131405532717255) (lf 131405532717255)) (node (lf 1153054011597586640) (lf 13153894436) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 11745222795) (lf 878307492130979886) (lf 11745222795) (lf 11745222795)) (node (lf 64324987297813) (lf 1135026961187029044) (lf 64324987297813) (lf 64324987297813)) (node (lf 53332287348821) (lf 1004418179583852624) (lf 53332287348821) (lf 53332287348821)) (node (lf 9298289549712696230074) (lf 134151559610406) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12550627475) (lf 963883583041880142) (lf 12550627475) (lf 12550627475)) (node (lf 35738221977645) (lf 1004413776705437704) (lf 35738221977645) (lf 35738221977645)) (node (lf 1153045214564942032) (lf 8117459179931387346952) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3326211) (lf 111063962566726) (lf 3326211) (lf 3326211))) (node (node (lf 88255274414894044026257412) (lf 8043744272225569259548) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1035945575395639430) (lf 114362027737124) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315742763) (lf 108861583835156) (lf 7315742763) (lf 7315742763)) (node (lf 3293515) (lf 8560226100085774745656) (lf 3293515) (lf 3293515)))) (node (node (node (lf 11208302727) (lf 1134996726765027356) (lf 11208302727) (lf 11208302727)) (node (lf 1433647) (lf 864785692092792876) (lf 1433647) (lf 1433647)) (node (lf 1974481) (lf 1004413779926663224) (lf 1974481) (lf 1974481)) (node (lf 68727329169461) (lf 1098976173398310948) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10403094675) (lf 107215269134388) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925142) (lf 1135009369000935482) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510733439179) (lf 1099008066416705644) (lf 121510733439179) (lf 121510733439179)) (node (lf 139104664395965) (lf 101166478721066) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 85837127663780156267462668) (lf 981902379597906006) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 139101174472877) (lf 1004400582834143244) (lf 139101174472877) (lf 139101174472877)) (node (lf 1990851) (lf 801717702841630732) (lf 1990851) (lf 1990851)) (node (lf 3195173) (lf 127557442535506) (lf 3195173) (lf 3195173))) (node (node (lf 8486322021408760414342) (lf 9297933724652820332584) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5973254153) (lf 860285396771553322) (lf 5973254153) (lf 5973254153)) (node (lf 68727060930605) (lf 7674674278363839266836) (lf 68727060930605) (lf 68727060930605)) (node (lf 3490139) (lf 9003002003250161090620) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9597722763) (lf 963862690173468712) (lf 9597722763) (lf 9597722763)) (node (lf 63225878470707) (lf 9298122878036193493036) (lf 63225878470707) (lf 63225878470707)) (node (lf 64327403610195) (lf 1004411581708681284) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577650871) (lf 1044942872669356068) (lf 16577650871) (lf 16577650871))) (node (node (lf 1237015) (lf 107214598209590) (lf 1237015) (lf 1237015)) (node (lf 12953526441) (lf 8265123242996786741326) (lf 12953526441) (lf 12953526441)) (node (lf 51133398294557) (lf 101164197019656) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105535) (lf 101167015591986) (lf 2105535) (lf 2105535))) (node (node (lf 270363) (lf 756690504942682140) (lf 270363) (lf 270363)) (node (lf 1564847) (lf 14966489108) (lf 1564847) (lf 1564847)) (node (lf 16443580645) (lf 111060070252556) (lf 16443580645) (lf 16443580645)) (node (lf 3522863) (lf 8117450195821876772914) (lf 3522863) (lf 3522863))) (node (node (lf 128105521160359) (lf 8264961092519480180776) (lf 128105521160359) (lf 128105521160359)) (node (lf 14832771275) (lf 14966784056) (lf 14832771275) (lf 14832771275)) (node (lf 9298240007368016167084) (lf 8707754996888236507156) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3342701) (lf 8560280149878373056580) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 8560262138778398425162) (lf 1597573)) (node (lf 6862972516324592599178) (lf 8043744278822639026216) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1062963874826322060) (lf 15839518828) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 13577380161132323242064) (lf 846767993437601828) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 11611119757) (lf 963864889196724268) (lf 11611119757) (lf 11611119757)) (node (lf 29140480991253) (lf 1135009369000722484) (lf 29140480991253) (lf 29140480991253)) (node (lf 65426915254355) (lf 1099000917913403462) (lf 65426915254355) (lf 65426915254355)) (node (lf 1153055660596461752) (lf 1099008059235991588) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 118757323341960) (lf 107215269298240) (lf 118757323341960) (lf 118757323341960)) (node (lf 9224227823600260169882) (lf 122604673597448) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1843423) (lf 8560117987306438590472) (lf 1843423) (lf 1843423)) (node (lf 17249050849) (lf 127555966140476) (lf 17249050849) (lf 17249050849))) (node (node (lf 352291) (lf 864776895999770652) (lf 352291) (lf 352291)) (node (lf 1613893) (lf 122606686879780) (lf 1613893) (lf 1613893)) (node (lf 7584161833) (lf 972858889278357524) (lf 7584161833) (lf 7584161833)) (node (lf 3522881) (lf 7969876246530466807864) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483200005) (lf 878304192388087836) (lf 9003056064037875679324) (lf 2483200005)) (node (lf 11068316684945203691532) (lf 963864884029063212) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8781650092566125265038) (lf 1004421476105519154) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7718199347) (lf 14496235556) (lf 7718199347) (lf 7718199347))) (node (node (lf 14026924173) (lf 107214061338670) (lf 14026924173) (lf 14026924173)) (node (lf 31339772796967) (lf 864791189650931766) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101272279) (lf 1099000918584492112) (lf 15101272279) (lf 15101272279)) (node (lf 114852675792889672658419804) (lf 7231970444888118886438) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14698373275) (lf 1080977173353726030) (lf 14698373275) (lf 14698373275)) (node (lf 68723839311917) (lf 1004421473286946824) (lf 68723839311917) (lf 68723839311917)) (node (lf 1892581) (lf 8117504215927661133832) (lf 1892581) (lf 1892581)) (node (lf 3326221) (lf 120959567364166) (lf 3326221) (lf 3326221))) (node (node (lf 56628540153895) (lf 9298167905236374257692) (lf 56628540153895) (lf 56628540153895)) (node (lf 7047012421) (lf 122610311200804) (lf 7047012421) (lf 7047012421)) (node (lf 109412288176133265261412394) (lf 120956211920916) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3490127) (lf 9002956965054864048184) (lf 3490127) (lf 3490127)))) (node (node (node (lf 11208417415) (lf 878297596123529256) (lf 11208417415) (lf 11208417415)) (node (lf 11142328850567594819598) (lf 927836086876094508) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 63227757764691) (lf 1004421476508172344) (lf 63227757764691) (lf 63227757764691)) (node (lf 16980549861) (lf 1062950674377408548) (lf 16980549861) (lf 16980549861))) (node (node (lf 14161207443) (lf 117660831105076) (lf 14161207443) (lf 14161207443)) (node (lf 35737953558581) (lf 963875879145603136) (lf 35737953558581) (lf 35737953558581)) (node (lf 120410684874907) (lf 9127100424) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445872513900345000124) (lf 114360618450986) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 121506572230805) (lf 1008926176385433690) (lf 121506572230805) (lf 121506572230805)) (node (lf 1135012671898730668) (lf 1004411577950584844) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1876069) (lf 972854491231846412) (lf 1876069) (lf 1876069)) (node (lf 3326245) (lf 129756868477016) (lf 3326245) (lf 3326245))) (node (node (lf 22542605918217) (lf 8264925063722461151272) (lf 22542605918217) (lf 22542605918217)) (node (lf 7047094281) (lf 1004411579963850794) (lf 7047094281) (lf 7047094281)) (node (lf 16175177963) (lf 8707691946493453205524) (lf 16175177963) (lf 16175177963)) (node (lf 3440993) (lf 8560181070686570725444) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11476787339) (lf 1008898686447255592) (lf 11476787339) (lf 11476787339)) (node (lf 102816619585683) (lf 8855446056262632734764) (lf 102816619585683) (lf 102816619585683)) (node (lf 51132995624981) (lf 1004421477313478724) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577798361) (lf 972886377069330468) (lf 16577798361) (lf 16577798361))) (node (node (lf 1499287) (lf 1135007172595253302) (lf 1499287) (lf 1499287)) (node (lf 33539064487979) (lf 1135024762163740756) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725987057693) (lf 114358336749576) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056383) (lf 118759201898546) (lf 2056383) (lf 2056383))) (node (node (lf 86441664369572614215221262) (lf 8855193845887406506012) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 96718788228421268288241696) (lf 1004403881905946644) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16443547845) (lf 120955675049996) (lf 16443547845) (lf 16443547845)) (node (lf 3424565) (lf 8560181060790966075442) (lf 3424565) (lf 3424565))) (node (node (lf 127554691580040) (lf 8264979106917989695528) (lf 127554691580040) (lf 127554691580040)) (node (lf 13624713357) (lf 14966882372) (lf 13624713357) (lf 13624713357)) (node (lf 7449960527) (lf 8117504222524730900500) (lf 7449960527) (lf 7449960527)) (node (lf 3457393) (lf 9003074065242245660740) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1597575) (lf 3539327) (lf 8560262142076933308496) (lf 1597575)) (node (lf 8633913991695749628042) (lf 8855446054063609479208) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 44535523139655) (lf 1004403883919212594) (lf 44535523139655) (lf 44535523139655)) (node (lf 132507192074449) (lf 846770192460890148) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1171471) (lf 1080958479508570156) (lf 1171471) (lf 1171471)) (node (lf 33538930286613) (lf 1008919572671742004) (lf 33538930286613) (lf 33538930286613)) (node (lf 103367511432038939215151126) (lf 972888583004946506) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8255135803) (lf 97867675353126) (lf 8255135803) (lf 8255135803))) (node (node (lf 1269787) (lf 981891934036115520) (lf 1269787) (lf 1269787)) (node (lf 35738222026781) (lf 14966390792) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332555800609) (lf 7305793433487435923464) (lf 53332555800609) (lf 53332555800609)) (node (lf 2105537) (lf 111063828348996) (lf 2105537) (lf 2105537))) (node (node (lf 1466531) (lf 8043708243428550230044) (lf 1466531) (lf 1466531)) (node (lf 125357547602052) (lf 122607492284452) (lf 125357547602052) (lf 125357547602052)) (node (lf 15638257833) (lf 6936723450620822208532) (lf 15638257833) (lf 15638257833)) (node (lf 3260741) (lf 7674737348549831868472) (lf 3260741) (lf 3260741)))) (node (node (node (lf 10000343173) (lf 927848736091652124) (lf 10000343173) (lf 10000343173)) (node (lf 130303739125901) (lf 819749695819005996) (lf 130303739125901) (lf 130303739125901)) (node (lf 7583965263) (lf 1062954527366152242) (lf 7583965263) (lf 7583965263)) (node (lf 16443662515) (lf 16375513124) (lf 16443662515) (lf 16443662515))) (node (node (lf 114358739894408) (lf 1008913530592428078) (lf 114358739894408) (lf 114358739894408)) (node (lf 93696104730989123407757334) (lf 1080963973643927606) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 67626206978131) (lf 1099000918718709842) (lf 67626206978131) (lf 67626206978131)) (node (lf 114852675792886373586534460) (lf 8707709970787567370278) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 33537050976269) (lf 119857706909780) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570810909) (lf 860268902083624972) (lf 68723570810909) (lf 68723570810909)) (node (lf 1876131) (lf 9002983960264349253640) (lf 1876131) (lf 1876131)) (node (lf 3326229) (lf 127556905664586) (lf 3326229) (lf 3326229))) (node (node (lf 88859811120682653817520134) (lf 6862963506918730334248) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436399625) (lf 12819152934) (lf 5436399625) (lf 5436399625)) (node (lf 15906726059) (lf 7231925398996240449556) (lf 15906726059) (lf 15906726059)) (node (lf 3277139) (lf 9002983986652628320312) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1122439) (lf 878301994170105896) (lf 1122439) (lf 1122439)) (node (lf 131403384938639) (lf 9298086849239174463532) (lf 131403384938639) (lf 131403384938639)) (node (lf 102158438020455122562727954) (lf 1004410481660166204) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2023667) (lf 990895278289027108) (lf 2023667) (lf 2023667))) (node (node (lf 7748434236364146507923) (lf 131954482479156) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1405154423445291048) (lf 8265123235300205346880) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 9224371956933029675162) (lf 891787497707962376) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056891) (lf 6789203553321033809962) (lf 1056891) (lf 1056891))) (node (node (lf 121506572181645) (lf 1080987068958376032) (lf 121506572181645) (lf 121506572181645)) (node (lf 1135012671898615964) (lf 1004421473555382284) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 7047258149) (lf 6936741460621285212172) (lf 7047258149) (lf 7047258149)) (node (lf 3457321) (lf 129757942218856) (lf 3457321) (lf 3457321))) (node (node (lf 57727112241161) (lf 927833887449972776) (lf 57727112241161) (lf 57727112241161)) (node (lf 58829979639883) (lf 972882534281707562) (lf 58829979639883) (lf 58829979639883)) (node (lf 139104396091621) (lf 7674728321559367811092) (lf 139104396091621) (lf 139104396091621)) (node (lf 3539297) (lf 8117504248913009967172) (lf 3539297) (lf 3539297)))) (node (node (node (lf 7453250302387237781643) (lf 1135014319756378152) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 837769598262853778) (lf 95663149187118) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 51133264076869) (lf 1062972120760156228) (lf 51133264076869) (lf 51133264076869)) (node (lf 17248985273) (lf 972888576092618788) (lf 17248985273) (lf 17248985273))) (node (node (lf 14429905047) (lf 102265520816186) (lf 14429905047) (lf 14429905047)) (node (lf 94905178124558541550665754) (lf 1080987063388209236) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14832853149) (lf 127552476479496) (lf 14832853149) (lf 14832853149)) (node (lf 1958111) (lf 107764488110136) (lf 1958111) (lf 1958111))) (node (node (lf 1826971) (lf 774704903452196892) (lf 1826971) (lf 1826971)) (node (lf 106115624304824) (lf 909832138022010900) (lf 106115624304824) (lf 106115624304824)) (node (lf 7047274535) (lf 7969876222341210996748) (lf 7047274535) (lf 7047274535)) (node (lf 3277113) (lf 8117540267814424346674) (lf 3277113) (lf 3277113))) (node (node (lf 32438747504683) (lf 8855301938875533361192) (lf 32438747504683) (lf 32438747504683)) (node (lf 14832771269) (lf 14966931530) (lf 14832771269) (lf 14832771269)) (node (lf 16175194319) (lf 8117513229723985657876) (lf 16175194319) (lf 16175194319)) (node (lf 3178869) (lf 8117504250012521594950) (lf 3178869) (lf 3178869)))))) (node (node (node (node (node (lf 155659) (lf 3187075) (lf 8560262136579375169606) (lf 155659)) (node (lf 90068884532266470469812234) (lf 8855364989270316662824) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 15906513037) (lf 14497079384) (lf 15906513037) (lf 15906513037)) (node (lf 16040714415) (lf 9002983966861419020308) (lf 16040714415) (lf 16040714415))) (node (node (lf 9887652997285959254020) (lf 819749701120606252) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 33538930286643) (lf 8265123225404600696878) (lf 33538930286643) (lf 33538930286643)) (node (lf 64327403610133) (lf 936857586962661446) (lf 64327403610133) (lf 64327403610133)) (node (lf 17248886969) (lf 1098993765584617508) (lf 17248886969) (lf 17248886969))) (node (node (lf 14563860617) (lf 1008913531397734458) (lf 14563860617) (lf 14563860617)) (node (lf 138001394393259) (lf 8855446081551400173658) (lf 138001394393259) (lf 138001394393259)) (node (lf 16980353181) (lf 8560090965708674318344) (lf 16980353181) (lf 16980353181)) (node (lf 8658067553) (lf 127555697705016) (lf 8658067553) (lf 8658067553))) (node (node (lf 1826959) (lf 864776894657495068) (lf 1826959) (lf 1826959)) (node (lf 565315) (lf 1004421474092253204) (lf 565315) (lf 565315)) (node (lf 16040911047) (lf 9932406804) (lf 16040911047) (lf 16040911047)) (node (lf 3506491) (lf 9003056040948131495986) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597587) (lf 783715955829489692) (lf 8707908153360427843666) (lf 1597587)) (node (lf 33538124898317) (lf 8855220876281263800364) (lf 33538124898317) (lf 33538124898317)) (node (lf 100949364644900102929432590) (lf 909832140035276850) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1085498367919587536) (lf 11945787428) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1171591) (lf 819750800632234030) (lf 1171591) (lf 1171591)) (node (lf 33538661720085) (lf 131948912214068) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076798002144061472918) (lf 1098989372571549770) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16846315707) (lf 120957419880486) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537361547) (lf 1135012670153392192) (lf 10537361547) (lf 10537361547)) (node (lf 33539064438813) (lf 1004410478170505224) (lf 33539064438813) (lf 33539064438813)) (node (lf 106390194929471083827036192) (lf 9002893888271801679880) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3285391) (lf 127556503011396) (lf 3285391) (lf 3285391))) (node (node (lf 88253503491431971867082756) (lf 1008892084881096732) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1035945575865442498) (lf 122608700391460) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1080992019110461608) (lf 101165002326036) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3162443) (lf 9002902921859335503928) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1105927) (lf 1008913529384468508) (lf 1105927) (lf 1105927)) (node (lf 1062952877763674252) (lf 837764094328520748) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16174948559) (lf 891817741928415288) (lf 16174948559) (lf 16174948559)) (node (lf 16309182643) (lf 936846584397053988) (lf 16309182643) (lf 16309182643))) (node (node (lf 5570207763) (lf 102265520603188) (lf 5570207763) (lf 5570207763)) (node (lf 135801968418983) (lf 9298023806540972556346) (lf 135801968418983) (lf 135801968418983)) (node (lf 104576584825608357357961242) (lf 1099000919389798492) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304224653501) (lf 8707773021182350671910) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 85837127537679366701088780) (lf 131954482479188) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 139100906021037) (lf 12818939916) (lf 139100906021037) (lf 139100906021037)) (node (lf 1990891) (lf 7748299120674179547148) (lf 1990891) (lf 1990891)) (node (lf 3490079) (lf 134154378182736) (lf 3490079) (lf 3490079))) (node (node (lf 6715398561535624495238) (lf 8043555127638289121320) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7047094341) (lf 1099000915765919782) (lf 7047094341) (lf 7047094341)) (node (lf 15772246187) (lf 9002812830075578630164) (lf 15772246187) (lf 15772246187)) (node (lf 3359067) (lf 7969930291925018607676) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2885787659) (lf 927848736896958504) (lf 2885787659) (lf 2885787659)) (node (lf 8781505959233624260750) (lf 8043744281021662281772) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8929206034056095482002) (lf 1004423675799896124) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880247) (lf 945863679390810148) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537312403) (lf 927841589735833654) (lf 10537312403) (lf 10537312403)) (node (lf 12416639145) (lf 1008919572671791182) (lf 12416639145) (lf 12416639145)) (node (lf 68725987057755) (lf 91268592222216) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105591) (lf 8707709972986590625834) (lf 2105591) (lf 2105591))) (node (node (lf 990895282651873428) (lf 6715371533333206204444) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1581247) (lf 122605478903828) (lf 1581247) (lf 1581247)) (node (lf 7852564517) (lf 103363488743436) (lf 7852564517) (lf 7852564517)) (node (lf 3408175) (lf 9002839868166017318962) (lf 3408175) (lf 3408175))) (node (node (lf 10920940896786378440712) (lf 7084369471799921393704) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 15772246155) (lf 1099000916034355242) (lf 15772246155) (lf 15772246155)) (node (lf 139104127590573) (lf 9002893894868871446548) (lf 139104127590573) (lf 139104127590573)) (node (lf 3506539) (lf 8117540277710028996676) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 1138821) (lf 3506557) (lf 9003056051943247773766) (lf 1138821)) (node (lf 102815948431499) (lf 1008898681950863400) (lf 102815948431499) (lf 102815948431499)) (node (lf 15906611341) (lf 15570821224) (lf 15906611341) (lf 15906611341)) (node (lf 111225898279995991999184976) (lf 765703198936973348) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1155211) (lf 927836092177694764) (lf 1155211) (lf 1155211)) (node (lf 33538661834789) (lf 100061195714612) (lf 33538661834789) (lf 33538661834789)) (node (lf 64327135043605) (lf 1004423676470984774) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153056760913395896) (lf 1098997064119549988) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 14564139157) (lf 927847087293972544) (lf 14564139157) (lf 14564139157)) (node (lf 9224227824150620029098) (lf 860264503768612872) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778331) (lf 7674674271766769500168) (lf 778331) (lf 778331)) (node (lf 8657838145) (lf 114361826410556) (lf 8657838145) (lf 8657838145))) (node (node (lf 6510092321) (lf 7084387479601361141788) (lf 6510092321) (lf 6510092321)) (node (lf 1630403) (lf 1062972117538930708) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 891794094777729044) (lf 15503777959) (lf 15503777959)) (node (lf 3440961) (lf 7305793459875714990136) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1409392645) (lf 819744752848519196) (lf 9003002018643323879512) (lf 1409392645)) (node (lf 59927477723173) (lf 864785690750517292) (lf 59927477723173) (lf 59927477723173)) (node (lf 8781650092566125297862) (lf 945860937054306354) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1990771) (lf 13288128548) (lf 1990771) (lf 1990771))) (node (node (lf 11745222791) (lf 927837191689322542) (lf 11745222791) (lf 11745222791)) (node (lf 93089501971846011145191444) (lf 1080987063388209204) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5973401685) (lf 1004421478118785104) (lf 5973401685) (lf 5973401685)) (node (lf 2072701) (lf 6936777503711955402790) (lf 2072701) (lf 2072701))) (node (node (lf 14698111123) (lf 981897979403911246) (lf 14698111123) (lf 14698111123)) (node (lf 35738221977629) (lf 936853734980976648) (lf 35738221977629) (lf 35738221977629)) (node (lf 1153045214564909264) (lf 8560181037701221892104) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3178765) (lf 114362497499206) (lf 3178765) (lf 3178765))) (node (node (lf 1368103) (lf 8265123215508996046876) (lf 1368103) (lf 1368103)) (node (lf 8486466157489704943750) (lf 115461539381284) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449960523) (lf 114359142055956) (lf 7449960523) (lf 7449960523)) (node (lf 3359055) (lf 9002947957855609290808) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13355786375) (lf 1135014318951071772) (lf 13355786375) (lf 13355786375)) (node (lf 25841409253391) (lf 8043645201829859950636) (lf 25841409253391) (lf 25841409253391)) (node (lf 16175079633) (lf 1004417078461595704) (lf 16175079633) (lf 16175079633)) (node (lf 13724936101522781798452) (lf 846777889042399268) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 12013707411) (lf 113260637044788) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 8265123232001670463546) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003542139091) (lf 666607514057605128) (lf 138003542139091) (lf 138003542139091)) (node (lf 139104127525053) (lf 103365502009386) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 85837127663781805736230924) (lf 1008923977362178134) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 139101174472861) (lf 1004403881369075724) (lf 139101174472861) (lf 139101174472861)) (node (lf 1990819) (lf 846753699786424332) (lf 1990819) (lf 1990819)) (node (lf 3227941) (lf 134154512400466) (lf 3227941) (lf 3227941))) (node (node (lf 8486322024707295297670) (lf 783718697629237288) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7046995977) (lf 860288695306485802) (lf 7046995977) (lf 7046995977)) (node (lf 13429734148749317144620) (lf 7748461254658811691028) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3318163) (lf 7674737355146901635140) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10403029131) (lf 963877533915988008) (lf 10403029131) (lf 10403029131)) (node (lf 92487031301390908245950482) (lf 8265123224305089069100) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 48933972369429) (lf 1004413780731969604) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577896681) (lf 1062957271447273508) (lf 16577896681) (lf 16577896681))) (node (node (lf 5838921751) (lf 981884785264377910) (lf 5838921751) (lf 5838921751)) (node (lf 1581241) (lf 9298140911126400680014) (lf 1581241) (lf 1581241)) (node (lf 68725718605853) (lf 103363220307976) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056439) (lf 103366038880306) (lf 2056439) (lf 2056439))) (node (node (lf 270351) (lf 7895963154052764991516) (lf 270351) (lf 270351)) (node (lf 1581121) (lf 860285395295158292) (lf 1581121) (lf 1581121)) (node (lf 15638241477) (lf 114358605185036) (lf 15638241477) (lf 15638241477)) (node (lf 3162419) (lf 9002893911361545863218) (lf 3162419) (lf 3162419))) (node (node (lf 128104447402121) (lf 7084387486198430908456) (lf 128104447402121) (lf 128104447402121)) (node (lf 15906513099) (lf 12819333180) (lf 15906513099) (lf 15906513099)) (node (lf 1957999) (lf 9002902902068126203924) (lf 1957999) (lf 1957999)) (node (lf 3285391) (lf 8707854102468317904964) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138823) (lf 3408255) (lf 8560280153176907939914) (lf 1138823)) (node (lf 8633913991695816810658) (lf 8265105207707556298792) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1062970472298791052) (lf 16376127604) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 13577380161132323209296) (lf 1062940778772611108) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1286285) (lf 981879287706239020) (lf 1286285) (lf 1286285)) (node (lf 64324987412517) (lf 105558753935412) (lf 64324987412517) (lf 64324987412517)) (node (lf 48934106587159) (lf 936859785985917002) (lf 48934106587159) (lf 48934106587159)) (node (lf 2056315) (lf 93469628776486) (lf 2056315) (lf 2056315))) (node (node (lf 118759605059732) (lf 963875884313002048) (lf 118759605059732) (lf 118759605059732)) (node (lf 1548349) (lf 1004393985495842824) (lf 1548349) (lf 1548349)) (node (lf 1827035) (lf 9002839845076273135624) (lf 1827035) (lf 1827035)) (node (lf 17249050817) (lf 129754989428796) (lf 17249050817) (lf 17249050817))) (node (node (lf 417827) (lf 8043645193033766928412) (lf 417827) (lf 417827)) (node (lf 6778691653) (lf 122606955348004) (lf 6778691653) (lf 6778691653)) (node (lf 13282160193960349040680) (lf 1044916484390027284) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3547567) (lf 8117450199120411656248) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 864780749122306076) (lf 4630683653) (lf 4630683653)) (node (lf 11068532865973856059428) (lf 981879282806980652) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 8781650092016033906830) (lf 990896933328093234) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577896691) (lf 14764703780) (lf 16577896691) (lf 16577896691))) (node (node (lf 14026924169) (lf 963865988708352046) (lf 14026924169) (lf 14026924169)) (node (lf 30239992635415) (lf 927841584434233398) (lf 30239992635415) (lf 30239992635415)) (node (lf 1777879) (lf 1004421478253002834) (lf 1777879) (lf 1777879)) (node (lf 114852675792889672658288700) (lf 7453331373773036159014) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8043618171440365453450) (lf 117658683621460) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723839311901) (lf 1004423672310235144) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925349) (lf 8560226073697495678984) (lf 1925349) (lf 1925349)) (node (lf 3178773) (lf 127556637229126) (lf 3178773) (lf 3178773))) (node (node (lf 30239724199943) (lf 6420241649148895789096) (lf 30239724199943) (lf 30239724199943)) (node (lf 4765294601) (lf 127556167467044) (lf 4765294601) (lf 4765294601)) (node (lf 16040960235) (lf 127553281785876) (lf 16040960235) (lf 16040960235)) (node (lf 3539279) (lf 8117540271112959230008) (lf 3539279) (lf 3539279)))) (node (node (node (lf 13355901063) (lf 92369915904040) (lf 13355901063) (lf 13355901063)) (node (lf 96218744414351) (lf 8043708252224643252268) (lf 96218744414351) (lf 96218744414351)) (node (lf 63228026216531) (lf 1004423675531460664) (lf 63228026216531) (lf 63228026216531)) (node (lf 138554908754148) (lf 1098979471933243428) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 12013756563) (lf 119859854393396) (lf 12013756563) (lf 12013756563)) (node (lf 31339772813353) (lf 981890277923520576) (lf 31339772813353) (lf 31339772813353)) (node (lf 138003407790235) (lf 801715503818375176) (lf 138003407790235) (lf 138003407790235)) (node (lf 9445872513899808129212) (lf 118758665027626) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 103914386186381) (lf 1080983770423492698) (lf 103914386186381) (lf 103914386186381)) (node (lf 1135012671898730652) (lf 1004413776973873164) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7315726437) (lf 990868890009763852) (lf 7315726437) (lf 7315726437)) (node (lf 3162407) (lf 134154915053656) (lf 3162407) (lf 3162407))) (node (node (lf 57727112241189) (lf 819747494782468136) (lf 57727112241189) (lf 57727112241189)) (node (lf 7047159817) (lf 909832139498405930) (lf 7047159817) (lf 7047159817)) (node (lf 16980484331) (lf 9002839851673342902292) (lf 16980484331) (lf 16980484331)) (node (lf 3473761) (lf 9002902928456405270596) (lf 3473761) (lf 3473761)))) (node (node (node (lf 11476885643) (lf 1008913530189774888) (lf 11476885643) (lf 11476885643)) (node (lf 133603213631667) (lf 9298167914032467279916) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327135158341) (lf 990899676335603775) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577798329) (lf 990900775847247908) (lf 16577798329) (lf 16577798329))) (node (node (lf 1761431) (lf 864793393975787578) (lf 1761431) (lf 1761431)) (node (lf 32439015923739) (lf 1008926169741606996) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725718556701) (lf 115457848393736) (lf 68725718556701) (lf 68725718556701)) (node (lf 2023663) (lf 127555295051826) (lf 2023663) (lf 2023663))) (node (node (lf 1269911) (lf 774704901304713244) (lf 1269911) (lf 1269911)) (node (lf 11806492703664705601568) (lf 1004406080929234964) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1099008067021611204) (lf 127552744914956) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3359031) (lf 9002902918560800620594) (lf 3359031) (lf 3359031))) (node (node (lf 1044936279962468488) (lf 7600923341861002149928) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 15906611403) (lf 13289119814) (lf 15906611403) (lf 15906611403)) (node (lf 7449731119) (lf 8560226080294565445652) (lf 7449731119) (lf 7449731119)) (node (lf 3482023) (lf 7969903275824812474438) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204363) (lf 113262784528419) (lf 8117540285406610391122) (lf 1204363)) (node (lf 1417261) (lf 9298167911833444024360) (lf 1417261) (lf 1417261)) (node (lf 61028331806791) (lf 1004406082942500914) (lf 61028331806791) (lf 61028331806791)) (node (lf 141303419347177) (lf 882798990016725028) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 5301723147) (lf 1080971124496269356) (lf 5301723147) (lf 5301723147)) (node (lf 64325524332597) (lf 1080977167783411764) (lf 64325524332597) (lf 64325524332597)) (node (lf 103367511432038939215052822) (lf 1004421477716131914) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980599027) (lf 101166210285606) (lf 16980599027) (lf 16980599027))) (node (node (lf 3959660571) (lf 1008911880586788928) (lf 3959660571) (lf 3959660571)) (node (lf 68723839311931) (lf 1004400582565707784) (lf 68723839311931) (lf 68723839311931)) (node (lf 106390194929471084095537232) (lf 7674728314962298044424) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 17248952545) (lf 114362363281476) (lf 17248952545) (lf 17248952545))) (node (node (lf 29140078370853) (lf 8265069172313467502620) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630279) (lf 105015708942372) (lf 1630279) (lf 1630279)) (node (lf 16175145189) (lf 7231871355800711905300) (lf 16175145189) (lf 16175145189)) (node (lf 3293509) (lf 7748524324844804292664) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13221568645) (lf 89620667334684) (lf 13221568645) (lf 13221568645)) (node (lf 130304812884109) (lf 8043600165833586163756) (lf 130304812884109) (lf 130304812884109)) (node (lf 62128917192783) (lf 1098983324385181746) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577880275) (lf 828760191729549348) (lf 16577880275) (lf 16577880275))) (node (node (lf 13959807116) (lf 1080959579020197934) (lf 13959807116) (lf 13959807116)) (node (lf 101717107957927) (lf 1135007169977679926) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398278171) (lf 1004423677678944344) (lf 51133398278171) (lf 51133398278171)) (node (lf 139105067245805) (lf 9002857875967457067046) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 51129237020685) (lf 119859854393428) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570745373) (lf 122604942032908) (lf 68723570745373) (lf 68723570745373)) (node (lf 1925351) (lf 9003001974662858768392) (lf 1925351) (lf 1925351)) (node (lf 3391773) (lf 129755928952906) (lf 3391773) (lf 3391773))) (node (node (lf 100617059377319) (lf 7084324435803647606824) (lf 100617059377319) (lf 100617059377319)) (node (lf 7047159879) (lf 14966636582) (lf 7047159879) (lf 7047159879)) (node (lf 16040943819) (lf 7305712375291212873748) (lf 16040943819) (lf 16040943819)) (node (lf 3342675) (lf 8117450201319434911804) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1122437) (lf 878304193193394216) (lf 1122437) (lf 1122437)) (node (lf 855780147877691534) (lf 963864884029325356) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1089990970954113218) (lf 1004411581171810364) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2023655) (lf 1044938474622779428) (lf 2023655) (lf 2023655))) (node (node (lf 1220629) (lf 138549404860468) (lf 1220629) (lf 1220629)) (node (lf 106115288719529) (lf 9298140903429819285568) (lf 106115288719529) (lf 106115288719529)) (node (lf 9224371956933029609626) (lf 972852292208590856) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056879) (lf 6936777505910978658346) (lf 1056879) (lf 1056879))) (node (node (lf 121508719730837) (lf 1135030262339436640) (lf 121508719730837) (lf 121508719730837)) (node (lf 532543) (lf 1062954524816015372) (lf 532543) (lf 532543)) (node (lf 7852630117) (lf 7231889365801174908940) (lf 7852630117) (lf 7852630117)) (node (lf 3162411) (lf 134155988795496) (lf 3162411) (lf 3162411))) (node (node (lf 31338833158153) (lf 92364614303784) (lf 31338833158153) (lf 31338833158153)) (node (lf 12175328519692063694914) (lf 990896932791222314) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175177957) (lf 7748515297854340235284) (lf 16175177957) (lf 16175177957)) (node (lf 3162467) (lf 8560226106682844512324) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1155085) (lf 783720904101576748) (lf 1155085) (lf 1155085)) (node (lf 1089973376620322978) (lf 819750795330633774) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 64327672078421) (lf 1098986074036666436) (lf 64327672078421) (lf 64327672078421)) (node (lf 16443580633) (lf 972891874627551268) (lf 16443580633) (lf 16443580633))) (node (node (lf 10134659209) (lf 107214866645050) (lf 10134659209) (lf 10134659209)) (node (lf 94905178124558541550600218) (lf 1135030259721961556) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103053766813) (lf 129751499767816) (lf 139103053766813) (lf 139103053766813)) (node (lf 1958079) (lf 108863999754296) (lf 1958079) (lf 1958079))) (node (node (lf 1237135) (lf 8043555121041219354652) (lf 1237135) (lf 1237135)) (node (lf 1153027620231151800) (lf 1004413777510744084) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6912794663) (lf 8707745985290935238668) (lf 6912794663) (lf 6912794663)) (node (lf 3359035) (lf 8560262125584258891826) (lf 3359035) (lf 3359035))) (node (node (lf 32438613270539) (lf 9298023796645367906344) (lf 32438613270539) (lf 32438613270539)) (node (lf 15906513093) (lf 13960208464) (lf 15906513093) (lf 15906513093)) (node (lf 16175194287) (lf 8707809040083765051412) (lf 16175194287) (lf 16175194287)) (node (lf 3277173) (lf 8560226107782356140102) (lf 3277173) (lf 3277173)))))) (node (node (node (node (node (lf 286739) (lf 3375485) (lf 9002983994349209714758) (lf 286739)) (node (lf 102816082665643) (lf 9298086847040151207976) (lf 102816082665643) (lf 102816082665643)) (node (lf 15906611397) (lf 14967046232) (lf 15906611397) (lf 15906611397)) (node (lf 8855513644349823500462) (lf 9003001981259928535060) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1206988891270258692) (lf 837764099630121004) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 31339638579237) (lf 9298140893534214635566) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327672045637) (lf 1004417079401119814) (lf 64327672045637) (lf 64327672045637)) (node (lf 15638143161) (lf 990910671452045348) (lf 15638143161) (lf 15638143161))) (node (node (lf 14564139159) (lf 1080966176089964602) (lf 14564139159) (lf 14564139159)) (node (lf 138001394393243) (lf 9298167939321234718810) (lf 138001394393243) (lf 138001394393243)) (node (lf 1135030266232520860) (lf 9002812823478508863496) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658067521) (lf 134152767569976) (lf 8658067521) (lf 8658067521))) (node (node (lf 999903581216882830) (lf 85767544537116) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 614467) (lf 1004423673115541524) (lf 614467) (lf 614467)) (node (lf 16040911015) (lf 801722100888141844) (lf 16040911015) (lf 16040911015)) (node (lf 3350935) (lf 7969840217733447778360) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7158066364012550996100) (lf 878297595318222876) (lf 9003056058540317540434) (lf 7158066364012550996100)) (node (lf 59927477723179) (lf 9297942734051098345516) (lf 59927477723179) (lf 59927477723179)) (node (lf 100949364644899552838074382) (lf 1004413779524010034) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1153054011731837136) (lf 12348489764) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1433743) (lf 837765199141748782) (lf 1433743) (lf 1433743)) (node (lf 64325524299813) (lf 138546787287092) (lf 64325524299813) (lf 64325524299813)) (node (lf 9076798001593970114710) (lf 1099000918181838922) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846250171) (lf 127554489745446) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550643867) (lf 1135014321366990912) (lf 12550643867) (lf 12550643867)) (node (lf 68723570860077) (lf 891817738707189768) (lf 68723570860077) (lf 68723570860077)) (node (lf 1013431976714764496) (lf 7674737322161552801800) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3293443) (lf 129755526299716) (lf 3293443) (lf 3293443))) (node (node (lf 88255274378863047984037892) (lf 1080949679992766492) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 963883583311200390) (lf 122608834625572) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1925227) (lf 103364025614356) (lf 1925227) (lf 1925227)) (node (lf 3244363) (lf 7969903268128231079992) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4764803079) (lf 1080953531236483100) (lf 4764803079) (lf 4764803079)) (node (lf 1062952877763674252) (lf 8264979109117012951084) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16175079633) (lf 1004411580903374904) (lf 16175079633) (lf 16175079633)) (node (lf 9224480056519836713138) (lf 972875381952888868) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5570453523) (lf 107214866432052) (lf 5570453523) (lf 5570453523)) (node (lf 7010591510958326464662) (lf 981886979388637242) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608357357895706) (lf 1062977062656868447) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139104664527069) (lf 9002956955159259398182) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 85837127663781805736280084) (lf 138546787287075) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 139100906021021) (lf 14966423564) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925315) (lf 747674506507878412) (lf 1925315) (lf 1925315)) (node (lf 3522847) (lf 118761349382226) (lf 3522847) (lf 3522847))) (node (node (lf 8486322024707362447522) (lf 8264916056523206393896) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 5436383241) (lf 12819185706) (lf 5436383241) (lf 5436383241)) (node (lf 9224444023324234301610) (lf 7231952420594004721684) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3391835) (lf 8707800054874742849596) (lf 3391835) (lf 3391835)))) (node (node (node (lf 5033271307) (lf 92369916166184) (lf 5033271307) (lf 5033271307)) (node (lf 1466419) (lf 8265105209906579554348) (lf 1466419) (lf 1466419)) (node (lf 51133264076883) (lf 1099000917242314812) (lf 51133264076883) (lf 51133264076883)) (node (lf 16577781975) (lf 972885277557686308) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537312389) (lf 927848737836482614) (lf 10537312389) (lf 10537312389)) (node (lf 1515703) (lf 1080977167783460942) (lf 1515703) (lf 1515703)) (node (lf 53332555816989) (lf 6936723444023752441864) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105583) (lf 8707746001783609655338) (lf 2105583) (lf 2105583))) (node (node (lf 990895282651873420) (lf 6862945485923151052828) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1564859) (lf 860280997248581652) (lf 1564859) (lf 1564859)) (node (lf 6778560549) (lf 107761535320076) (lf 6778560549) (lf 6778560549)) (node (lf 3440943) (lf 8117414167024857743410) (lf 3440943) (lf 3440943))) (node (node (lf 10920940896786378424328) (lf 819747496795750440) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 8634058124478159274122) (lf 12819251250) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906676909) (lf 7674737328758622568468) (lf 15906676909) (lf 15906676909)) (node (lf 3178861) (lf 8560262135479863541828) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 1204357) (lf 3539325) (lf 7969930299621600002122) (lf 1204357)) (node (lf 129205167038635) (lf 1080956277062533160) (lf 129205167038635) (lf 129205167038635)) (node (lf 1062970472298791108) (lf 15571083368) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 13577380161132323242088) (lf 11140382756) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11610988677) (lf 94568939421740) (lf 11610988677) (lf 11610988677)) (node (lf 33538661834773) (lf 864793387331960884) (lf 33538661834773) (lf 33538661834773)) (node (lf 102762974726248130400518164) (lf 1062958376529264710) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1108019664322756792) (lf 1044956066809085988) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 14564139145) (lf 927848738507571264) (lf 14564139145) (lf 14564139145)) (node (lf 9224227824150620029082) (lf 1004379691844468744) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778327) (lf 7748461248061741924360) (lf 778327) (lf 778327)) (node (lf 2105597) (lf 118759872987196) (lf 2105597) (lf 2105597))) (node (node (lf 303139) (lf 837755298235498524) (lf 303139) (lf 303139)) (node (lf 1663171) (lf 1098983322371915796) (lf 1663171) (lf 1663171)) (node (lf 9076870068535266164902) (lf 936830091722522644) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473729) (lf 7674728341350577111096) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2483134469) (lf 878301993364799516) (lf 8707908156658962727000) (lf 2483134469)) (node (lf 59926403915789) (lf 927836086473228332) (lf 59926403915789) (lf 59926403915789)) (node (lf 8191291231262545068174) (lf 1004418177570586674) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7852679251) (lf 13959299108) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892968591) (lf 927848737299611694) (lf 13892968591) (lf 13892968591)) (node (lf 93091568025198314593337364) (lf 1135030259721961524) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510288983) (lf 990906280049344592) (lf 6510288983) (lf 6510288983)) (node (lf 68727329366109) (lf 9002812839971183280166) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12550627467) (lf 1008919577168183374) (lf 12550627467) (lf 12550627467)) (node (lf 68723839311925) (lf 1004417075240370184) (lf 68723839311925) (lf 68723839311925)) (node (lf 876645) (lf 9002902895471056437256) (lf 876645) (lf 876645)) (node (lf 3244301) (lf 115462009143366) (lf 3244301) (lf 3244301))) (node (node (lf 30239724216359) (lf 9298140883638609985564) (lf 30239724216359) (lf 30239724216359)) (node (lf 5436399685) (lf 122609640030244) (lf 5436399685) (lf 5436399685)) (node (lf 8255266859) (lf 115458653700116) (lf 8255266859) (lf 8255266859)) (node (lf 3440975) (lf 7969939296925250109496) (lf 3440975) (lf 3440975)))) (node (node (node (lf 11208351879) (lf 774711505823563816) (lf 11208351879) (lf 11208351879)) (node (lf 61026049810471) (lf 8265006130714777223212) (lf 61026049810471) (lf 61026049810471)) (node (lf 1728595) (lf 1004418177973239864) (lf 1728595) (lf 1728595)) (node (lf 13724904574675183108148) (lf 936849882931986468) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 14161191059) (lf 10939433012) (lf 14161191059) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 8265069192104676802624) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003542139035) (lf 6567707497755597504520) (lf 138003542139035) (lf 138003542139035)) (node (lf 9445872513900345131228) (lf 107763548586026) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 86322065875085) (lf 1080981571400237142) (lf 86322065875085) (lf 86322065875085)) (node (lf 139100905906333) (lf 882810539720867852) (lf 139100905906333) (lf 139100905906333)) (node (lf 1597603) (lf 882782497342259212) (lf 1597603) (lf 1597603)) (node (lf 3260709) (lf 120960775323736) (lf 3260709) (lf 3260709))) (node (node (lf 1384489) (lf 7084333443002902364200) (lf 1384489) (lf 1384489)) (node (lf 7047159889) (lf 1004410480452206634) (lf 7047159889) (lf 7047159889)) (node (lf 13429788191944845590572) (lf 7969822183543728963604) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3375457) (lf 7969885260326791331908) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11476770955) (lf 981877088682983464) (lf 11476770955) (lf 11476770955)) (node (lf 92487031319405306755432466) (lf 8855419034664868462636) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 51132995625029) (lf 1004417079266902084) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577896665) (lf 1098986069003108388) (lf 16577896665) (lf 16577896665))) (node (node (lf 1237139) (lf 1008906383028650038) (lf 1237139) (lf 1237139)) (node (lf 1515689) (lf 981902372551442516) (lf 1515689) (lf 1515689)) (node (lf 68725987057749) (lf 107761266884616) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056431) (lf 107764085456946) (lf 2056431) (lf 2056431))) (node (node (lf 221207) (lf 8043537106642709839900) (lf 221207) (lf 221207)) (node (lf 11806208975238779568160) (lf 1004400583371014164) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16443613413) (lf 115458116829196) (lf 16443613413) (lf 16443613413)) (node (lf 3309875) (lf 7969885250431186681906) (lf 3309875) (lf 3309875))) (node (node (lf 128105521160329) (lf 837761895305265192) (lf 128105521160329) (lf 128105521160329)) (node (lf 14832722117) (lf 14966816828) (lf 14832722117) (lf 14832722117)) (node (lf 7584211023) (lf 7969903248337021779988) (lf 7584211023) (lf 7584211023)) (node (lf 3375473) (lf 9003002007648207601732) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1204359) (lf 3473791) (lf 8117513262709334491216) (lf 1204359)) (node (lf 8633859947400709554314) (lf 8265123222106065813544) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1062970471896088716) (lf 16376389748) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 13577380161132188991568) (lf 1098969576328445988) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 1417357) (lf 1008900885470511148) (lf 1417357) (lf 1417357)) (node (lf 64324987412501) (lf 1135012667535654964) (lf 64324987412501) (lf 64324987412501)) (node (lf 65426915254343) (lf 1004417079669555274) (lf 65426915254343) (lf 65426915254343)) (node (lf 8389615707) (lf 6936741474914936373286) (lf 8389615707) (lf 8389615707))) (node (node (lf 118759605059720) (lf 963877535526600768) (lf 118759605059720) (lf 118759605059720)) (node (lf 35738222026805) (lf 860280996443275272) (lf 35738222026805) (lf 35738222026805)) (node (lf 1827031) (lf 8117414143935113560072) (lf 1827031) (lf 1827031)) (node (lf 2105585) (lf 134153036005436) (lf 2105585) (lf 2105585))) (node (node (lf 1368227) (lf 9298023790048298139676) (lf 1368227) (lf 1368227)) (node (lf 5704818693) (lf 1564708) (lf 5704818693) (lf 5704818693)) (node (lf 16175145191) (lf 1098959680723779604) (lf 16175145191) (lf 16175145191)) (node (lf 3178821) (lf 8560172056890246201400) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630814725) (lf 878307490923020316) (lf 4630814725) (lf 4630814725)) (node (lf 103915460059277) (lf 1008900880973856812) (lf 103915460059277) (lf 103915460059277)) (node (lf 1712209) (lf 1004423675128807474) (lf 1712209) (lf 1712209)) (node (lf 16846332147) (lf 15570108452) (lf 16846332147) (lf 16846332147))) (node (node (lf 14026907785) (lf 981880387217866798) (lf 14026907785) (lf 14026907785)) (node (lf 65424633258023) (lf 981884780365381686) (lf 65424633258023) (lf 65424633258023)) (node (lf 1843417) (lf 1004423677276291154) (lf 1843417) (lf 1843417)) (node (lf 114852675792889672121417788) (lf 8117414160427787976742) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1286173) (lf 117660831105108) (lf 1286173) (lf 1286173)) (node (lf 33538661785629) (lf 1062972116733624328) (lf 33538661785629) (lf 33538661785629)) (node (lf 1990885) (lf 8117513223126915891208) (lf 1990885) (lf 1990885)) (node (lf 3277077) (lf 129755660517446) (lf 3277077) (lf 3277077))) (node (node (lf 56628540203047) (lf 774711498374479912) (lf 56628540203047) (lf 56628540203047)) (node (lf 5973352519) (lf 129757338239012) (lf 5973352519) (lf 5973352519)) (node (lf 16846266603) (lf 134150351650836) (lf 16846266603) (lf 16846266603)) (node (lf 3162451) (lf 8560262128882793775160) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13356032135) (lf 107213658423336) (lf 13356032135) (lf 13356032135)) (node (lf 131403384971431) (lf 8265069181109560524844) (lf 131403384971431) (lf 131403384971431)) (node (lf 50033618214931) (lf 1062954527768805432) (lf 50033618214931) (lf 50033618214931)) (node (lf 2023543) (lf 882808885621522468) (lf 2023543) (lf 2023543))) (node (node (lf 14161240211) (lf 123156241842228) (lf 14161240211) (lf 14161240211)) (node (lf 35737953558569) (lf 1008911876090396736) (lf 35737953558569) (lf 35737953558569)) (node (lf 9224371956933029675210) (lf 846751500763168776) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9335178535360133824700) (lf 127554758180906) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 121508719730843) (lf 1135026963804553306) (lf 121508719730843) (lf 121508719730843)) (node (lf 9298023808194401632412) (lf 1004417075508805644) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 7852597349) (lf 6272640659568023879692) (lf 7852597349) (lf 7852597349)) (node (lf 3375401) (lf 127558113624156) (lf 3375401) (lf 3375401))) (node (node (lf 31338833174537) (lf 837761893560385576) (lf 31338833174537) (lf 31338833174537)) (node (lf 12101532535098593296392) (lf 1004413778987139114) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 139104127639725) (lf 7969840197942238478356) (lf 139104127639725) (lf 139104127639725)) (node (lf 3490145) (lf 8117477227315245695044) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13624369291) (lf 1080971124227833896) (lf 13624369291) (lf 13624369291)) (node (lf 133602945163411) (lf 837765192095268910) (lf 133602945163411) (lf 133602945163411)) (node (lf 46734814781461) (lf 1004423676336767044) (lf 46734814781461) (lf 46734814781461)) (node (lf 17248985321) (lf 1044943972181000228) (lf 17248985321) (lf 17248985321))) (node (node (lf 12282159251) (lf 878307492936286266) (lf 12282159251) (lf 12282159251)) (node (lf 67623924949035) (lf 1080983764853276756) (lf 67623924949035) (lf 67623924949035)) (node (lf 15101305051) (lf 118756383326216) (lf 15101305051) (lf 15101305051)) (node (lf 2023647) (lf 134152364916786) (lf 2023647) (lf 2023647))) (node (node (lf 1269903) (lf 6862963500321660567580) (lf 1269903) (lf 1269903)) (node (lf 11806492703664705568800) (lf 1004410478975811604) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1892455) (lf 129751768203276) (lf 1892455) (lf 1892455)) (node (lf 3424567) (lf 7969903264829696196658) (lf 3424567) (lf 3424567))) (node (node (lf 1044936279962468488) (lf 864783493069537320) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 14832722061) (lf 14966898758) (lf 14832722061) (lf 14832722061)) (node (lf 16175194347) (lf 9002947938064399990804) (lf 16175194347) (lf 16175194347)) (node (lf 3506545) (lf 8117477228414757322822) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1335435) (lf 756694358065217564) (lf 8560262143176444936274) (lf 1335435)) (node (lf 33538124898341) (lf 783720898799976492) (lf 33538124898341) (lf 33538124898341)) (node (lf 43435743043599) (lf 882810542271004722) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507057856721) (lf 891806189405683748) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5301723143) (lf 1135001675037114412) (lf 5301723143) (lf 5301723143)) (node (lf 31339638464533) (lf 117653516222516) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061571270) (lf 1004423676739420234) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980599019) (lf 103365233573926) (lf 16980599019) (lf 16980599019))) (node (node (lf 6107144219) (lf 1008913531800387648) (lf 6107144219) (lf 6107144219)) (node (lf 33539064504365) (lf 1004403881100640264) (lf 33539064504365) (lf 33539064504365)) (node (lf 106389051217826615441096736) (lf 7969876220142187741192) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 17248952513) (lf 115461874925636) (lf 17248952513) (lf 17248952513))) (node (node (lf 29139809902597) (lf 8855364982673246896156) (lf 29139809902597) (lf 29139809902597)) (node (lf 5839118407) (lf 122607894986788) (lf 5839118407) (lf 5839118407)) (node (lf 132506789388457) (lf 7748380189865518874644) (lf 132506789388457) (lf 132506789388457)) (node (lf 3342661) (lf 7969885253729721565240) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10000375941) (lf 107212853379100) (lf 10000375941) (lf 10000375941)) (node (lf 103365704237196) (lf 8264961094718503436332) (lf 103365704237196) (lf 103365704237196)) (node (lf 7584096337) (lf 1099000916571226162) (lf 7584096337) (lf 7584096337)) (node (lf 16577880243) (lf 846774590507466788) (lf 16577880243) (lf 16577880243))) (node (node (lf 13959807112) (lf 1080971124630487086) (lf 13959807112) (lf 13959807112)) (node (lf 101717107859607) (lf 8265123229802647207990) (lf 101717107859607) (lf 101717107859607)) (node (lf 67626206978123) (lf 1062968272133914712) (lf 67626206978123) (lf 67626206978123)) (node (lf 139105067245789) (lf 7748515307749944885286) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 51131384569877) (lf 123151745450019) (lf 51131384569877) (lf 51131384569877)) (node (lf 106115557187741) (lf 1004393985764278284) (lf 106115557187741) (lf 106115557187741)) (node (lf 1990887) (lf 9003056017858387312648) (lf 1990887) (lf 1990887)) (node (lf 3490077) (lf 118761215164496) (lf 3490077) (lf 3490077))) (node (node (lf 100616656707719) (lf 7600833269868454576168) (lf 100616656707719) (lf 100616656707719)) (node (lf 5973270537) (lf 1004403883113906214) (lf 5973270537) (lf 5973270537)) (node (lf 16040943787) (lf 7674647256766074994708) (lf 16040943787) (lf 16040943787)) (node (lf 3391829) (lf 8117459208518689669180) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11342520453) (lf 864783498371137576) (lf 11342520453) (lf 11342520453)) (node (lf 1071961176664260774) (lf 981879282807242796) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 981902380672499858) (lf 1004413780195098684) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2023639) (lf 1098981670956531748) (lf 2023639) (lf 2023639))) (node (node (lf 46732801187861) (lf 138551552344116) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953526455) (lf 8855446067257749012544) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956382669815962) (lf 990866690986508296) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007727) (lf 6936804527508742930474) (lf 1007727) (lf 1007727))) (node (node (lf 121508719730829) (lf 1135030264486920288) (lf 121508719730829) (lf 121508719730829)) (node (lf 516155) (lf 1062972117002059788) (lf 516155) (lf 516155)) (node (lf 7315693637) (lf 7674611223571009454092) (lf 7315693637) (lf 7315693637)) (node (lf 3309867) (lf 6936804531906789441586) (lf 3309867) (lf 3309867))) (node (node (lf 57728185999397) (lf 963862685005807656) (lf 57728185999397) (lf 57728185999397)) (node (lf 12175328513094792527882) (lf 1004423674591936554) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16980517101) (lf 7969876226739257507860) (lf 16980517101) (lf 16980517101)) (node (lf 3309923) (lf 7969939303522319876164) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1206980094170578948) (lf 878297596391964716) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1089971177395601554) (lf 837765193840148526) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 51133264076821) (lf 1099000917779185732) (lf 51133264076821) (lf 51133264076821)) (node (lf 16443580601) (lf 1044949469739221028) (lf 16443580601) (lf 16443580601))) (node (node (lf 12416376981) (lf 963872585778118714) (lf 12416376981) (lf 12416376981)) (node (lf 103916399648939) (lf 8265123247394833252438) (lf 103916399648939) (lf 103916399648939)) (node (lf 16980386013) (lf 7305712368694143107080) (lf 16980386013) (lf 16980386013)) (node (lf 1827007) (lf 114361557975096) (lf 1827007) (lf 1827007))) (node (node (lf 1564823) (lf 8264916049926136627228) (lf 1564823) (lf 1564823)) (node (lf 140750441922748) (lf 936853735786283028) (lf 140750441922748) (lf 140750441922748)) (node (lf 16040927463) (lf 7969885229540465754124) (lf 16040927463) (lf 16040927463)) (node (lf 3391803) (lf 8707836078174203740210) (lf 3391803) (lf 3391803))) (node (node (lf 58827831877675) (lf 927833887852838952) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027366541) (lf 14966980688) (lf 14027366541) (lf 14027366541)) (node (lf 16040943791) (lf 9002956945263654748180) (lf 16040943791) (lf 16040943791)) (node (lf 3309941) (lf 7969939304621831503942) (lf 3309941) (lf 3309941)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3391869) (lf 9003002008747719229510) (lf 77978150488493595035746308)) (node (lf 96218878664843) (lf 963862685006069800) (lf 96218878664843) (lf 96218878664843)) (node (lf 14832672909) (lf 14765514844) (lf 14832672909) (lf 14832672909)) (node (lf 1974385) (lf 9003056024455457079316) (lf 1974385) (lf 1974385))) (node (node (lf 10537246859) (lf 864785697394393132) (lf 10537246859) (lf 10537246859)) (node (lf 31339638579221) (lf 837769590141796404) (lf 31339638579221) (lf 31339638579221)) (node (lf 51132995510293) (lf 1004418178912763974) (lf 51132995510293) (lf 51132995510293)) (node (lf 1153056760913527000) (lf 1044953867785797668) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 12416360585) (lf 1080971125435793466) (lf 12416360585) (lf 12416360585)) (node (lf 102816351084699) (lf 9298240000213807661152) (lf 102816351084699) (lf 102816351084699)) (node (lf 1826911) (lf 7231952413996934955016) (lf 1826911) (lf 1826911)) (node (lf 8657969249) (lf 107764756545596) (lf 8657969249) (lf 8657969249))) (node (node (lf 4362346525) (lf 1134992876326256668) (lf 4362346525) (lf 4362346525)) (node (lf 680003) (lf 1044940126843371540) (lf 680003) (lf 680003)) (node (lf 16577781959) (lf 846758097832935444) (lf 16577781959) (lf 16577781959)) (node (lf 3375425) (lf 8117414170323392626744) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1089541) (lf 89620667072540) (lf 8560280160873489334360) (lf 1089541)) (node (lf 59926403964941) (lf 819749693805723692) (lf 59926403964941) (lf 59926403964941)) (node (lf 131405666967751) (lf 936853737799548978) (lf 131405666967751) (lf 131405666967751)) (node (lf 1153054011731804368) (lf 12616957988) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1695887) (lf 864786796906020910) (lf 1695887) (lf 1695887)) (node (lf 64325524299797) (lf 1008926169741606964) (lf 64325524299797) (lf 64325524299797)) (node (lf 1777753) (lf 945870283775557712) (lf 1777753) (lf 1777753)) (node (lf 16846119099) (lf 129753513033766) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698127515) (lf 113262784577614) (lf 14698127515) (lf 14698127515)) (node (lf 68723570860061) (lf 1004411577682149384) (lf 68723570860061) (lf 68723570860061)) (node (lf 1153045214564942040) (lf 7969885227341442498568) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3318163) (lf 134153572876356) (lf 3318163) (lf 3318163))) (node (node (lf 88255274414891845003001860) (lf 1134992876326518812) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1035941177349128326) (lf 122609103093796) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315742795) (lf 107762072190996) (lf 7315742795) (lf 7315742795)) (node (lf 3260747) (lf 7969930289725995352120) (lf 3260747) (lf 3260747)))) (node (node (node (lf 4765048839) (lf 1080971123422527516) (lf 4765048839) (lf 4765048839)) (node (lf 129754989961356) (lf 7600923344060025405484) (lf 129754989961356) (lf 129754989961356)) (node (lf 1843409) (lf 909832140437930040) (lf 1843409) (lf 1843409)) (node (lf 2007157) (lf 1044932977064558628) (lf 2007157) (lf 2007157))) (node (node (lf 10134659219) (lf 105564055535668) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 1008908577555513402) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825607806998102042) (lf 1099008064269221996) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 139104664527037) (lf 8707854085975643488294) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 85837127663781805736280076) (lf 138551552344148) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 106115557073053) (lf 860285394758287372) (lf 106115557073053) (lf 106115557073053)) (node (lf 1925283) (lf 9395535884) (lf 1925283) (lf 1925283)) (node (lf 3178789) (lf 120960372670546) (lf 3178789) (lf 3178789))) (node (node (lf 8486285992611741450374) (lf 8855211866882985787432) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047159877) (lf 14966669354) (lf 7047159877) (lf 7047159877)) (node (lf 1941613) (lf 7305739396888977145876) (lf 1941613) (lf 1941613)) (node (lf 3473755) (lf 8117540273311982485564) (lf 3473755) (lf 3473755)))) (node (node (node (lf 5033517067) (lf 107213658685480) (lf 5033517067) (lf 5033517067)) (node (lf 32439284441139) (lf 8855401020266358947884) (lf 32439284441139) (lf 32439284441139)) (node (lf 48933972369477) (lf 891820491177246788) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577781943) (lf 990899676335603748) (lf 16577781943) (lf 16577781943))) (node (node (lf 85771907383428) (lf 100066497560630) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953526441) (lf 1135020364117213262) (lf 12953526441) (lf 12953526441)) (node (lf 68725718605909) (lf 93467615510536) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105567) (lf 8707836073776157229098) (lf 2105567) (lf 2105567))) (node (node (lf 990895282651824268) (lf 7084306414808068325404) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1564855) (lf 12819005460) (lf 1564855) (lf 1564855)) (node (lf 15906709733) (lf 108861046964236) (lf 15906709733) (lf 15906709733)) (node (lf 3457327) (lf 9002857882564526833714) (lf 3457327) (lf 3457327))) (node (node (lf 101716168335497) (lf 7896026211044618059816) (lf 101716168335497) (lf 101716168335497)) (node (lf 14027415749) (lf 12819300408) (lf 14027415749) (lf 14027415749)) (node (lf 16980484269) (lf 7969885233938512265236) (lf 16980484269) (lf 16980484269)) (node (lf 3244397) (lf 9002983993249698086980) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1335429) (lf 3359103) (lf 8117504252211544850506) (lf 1335429)) (node (lf 129205167055019) (lf 1134999473396285480) (lf 129205167055019) (lf 129205167055019)) (node (lf 990906280788394124) (lf 15839256684) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 13577312605488510992464) (lf 801731996492808228) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1155205) (lf 107213927120940) (lf 1155205) (lf 1155205)) (node (lf 64325524299827) (lf 102260219002932) (lf 64325524299827) (lf 64325524299827)) (node (lf 48934106587207) (lf 1062972120894373958) (lf 48934106587207) (lf 48934106587207)) (node (lf 1153056760108089528) (lf 1099005860212703268) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 101165137297544) (lf 105564055699520) (lf 101165137297544) (lf 101165137297544)) (node (lf 9224227824150619963546) (lf 1004384089891045384) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778319) (lf 8117396129536604045320) (lf 778319) (lf 778319)) (node (lf 17249050865) (lf 120958896275516) (lf 17249050865) (lf 17249050865))) (node (node (lf 319523) (lf 9297996768450533867548) (lf 319523) (lf 319523)) (node (lf 1728707) (lf 1099000914557960212) (lf 1728707) (lf 1728707)) (node (lf 1908841) (lf 945837291111481364) (lf 1908841) (lf 1908841)) (node (lf 3506497) (lf 7748515317645549535288) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630618117) (lf 837759151358033948) (lf 9003056061838852423768) (lf 4630618117)) (node (lf 59927477723149) (lf 94563637559340) (lf 59927477723149) (lf 59927477723149)) (node (lf 8781650092566125297806) (lf 972882534818578482) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7852679219) (lf 14093533220) (lf 7852679219) (lf 7852679219))) (node (node (lf 9597722761) (lf 95668451049518) (lf 9597722761) (lf 9597722761)) (node (lf 1499191) (lf 837769591886659638) (lf 1499191) (lf 1499191)) (node (lf 6510288981) (lf 1098992671106433104) (lf 6510288981) (lf 6510288981)) (node (lf 68727329366077) (lf 6936804525309719674918) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14698111115) (lf 1008919579315667022) (lf 14698111115) (lf 14698111115)) (node (lf 35738221912093) (lf 1004418174752014344) (lf 35738221912093) (lf 35738221912093)) (node (lf 106994141370981130044981282) (lf 7969930263337716285448) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293453) (lf 118760544075846) (lf 3293453) (lf 3293453))) (node (node (lf 30239321546759) (lf 8855446047466539712540) (lf 30239321546759) (lf 30239321546759)) (node (lf 5973270597) (lf 122610042732580) (lf 5973270597) (lf 5973270597)) (node (lf 7181262891) (lf 118757188632596) (lf 7181262891) (lf 7181262891)) (node (lf 3457359) (lf 8560235107285029503032) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13355835527) (lf 878296496611885096) (lf 13355835527) (lf 13355835527)) (node (lf 11142328850567594852366) (lf 8855301941074556616748) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 50033618231379) (lf 972882535221231672) (lf 50033618231379) (lf 50033618231379)) (node (lf 16980549875) (lf 972878680487821348) (lf 16980549875) (lf 16980549875))) (node (node (lf 12013723795) (lf 13086916660) (lf 12013723795) (lf 12013723795)) (node (lf 1515577) (lf 8855365002464456196160) (lf 1515577) (lf 1515577)) (node (lf 138003407855819) (lf 9002677715489687502856) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445872513900345131196) (lf 108863060230186) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 103914386186389) (lf 1008926174237950042) (lf 103914386186389) (lf 103914386186389)) (node (lf 864795044787617948) (lf 1004410478438940684) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 8929278100447367282850) (lf 936825693676011532) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309861) (lf 127557845188696) (lf 3309861) (lf 3309861))) (node (node (lf 31338833174565) (lf 783718699776720936) (lf 31338833174565) (lf 31338833174565)) (node (lf 5973352457) (lf 891817740988891178) (lf 5973352457) (lf 5973352457)) (node (lf 139104396091627) (lf 8560117993903508357140) (lf 139104396091627) (lf 139104396091627)) (node (lf 3408225) (lf 8117459212916736180292) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13624254603) (lf 981891932425502760) (lf 13624254603) (lf 13624254603)) (node (lf 92487031319406406267060242) (lf 9298140892434703007788) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 64327672045651) (lf 1004418178778546244) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577896633) (lf 936857579513495588) (lf 16577896633) (lf 16577896633))) (node (node (lf 1237127) (lf 1008913531129298998) (lf 1237127) (lf 1237127)) (node (lf 1531963) (lf 1008923970718318676) (lf 1531963) (lf 1531963)) (node (lf 53332555767837) (lf 108860778528776) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056415) (lf 114361155321906) (lf 2056415) (lf 2056415))) (node (node (lf 221199) (lf 8264898035527627112476) (lf 221199) (lf 221199)) (node (lf 11806492703664705601592) (lf 860288693830090772) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15906676933) (lf 118756651761676) (lf 15906676933) (lf 15906676933)) (node (lf 3326259) (lf 8117459203021131530290) (lf 3326259) (lf 3326259))) (node (node (lf 101166412513416) (lf 7896044225443127574568) (lf 101166412513416) (lf 101166412513416)) (node (lf 15906463941) (lf 13154902084) (lf 15906463941) (lf 15906463941)) (node (lf 7584210991) (lf 7748569341049868779540) (lf 7584210991) (lf 7584210991)) (node (lf 3408241) (lf 9003056050843736145988) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1335431) (lf 3506559) (lf 8117540284307098763344) (lf 1335431)) (node (lf 8633913990596238000266) (lf 9298140890235679752232) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1062970472298741900) (lf 860288695843356722) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 132507192107241) (lf 11408850980) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11611119757) (lf 1008913530458210348) (lf 11611119757) (lf 11611119757)) (node (lf 33538930286629) (lf 113255335444532) (lf 33538930286629) (lf 33538930286629)) (node (lf 65426781003847) (lf 1004418179181199434) (lf 65426781003847) (lf 65426781003847)) (node (lf 8389615675) (lf 8707628905994274553894) (lf 8389615675) (lf 8389615675))) (node (node (lf 118759605043336) (lf 981890282822516800) (lf 118759605043336) (lf 118759605043336)) (node (lf 35738222026797) (lf 12818907144) (lf 35738222026797) (lf 35738222026797)) (node (lf 1827023) (lf 8560136001704948105224) (lf 1827023) (lf 1827023)) (node (lf 2105569) (lf 108864805060676) (lf 2105569) (lf 2105569))) (node (node (lf 1400995) (lf 927827290783072284) (lf 1400995) (lf 1400995)) (node (lf 11953940565910645915652) (lf 1826852) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 132506789404841) (lf 91269397528596) (lf 132506789404841) (lf 132506789404841)) (node (lf 3227973) (lf 9002893914660080746552) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9463472261) (lf 927831143905607708) (lf 9463472261) (lf 9463472261)) (node (lf 130304812884139) (lf 1135001672419278892) (lf 130304812884139) (lf 130304812884139)) (node (lf 6510223439) (lf 1044940128856637490) (lf 6510223439) (lf 6510223439)) (node (lf 16443662547) (lf 15838576676) (lf 16443662547) (lf 16443662547))) (node (node (lf 9530605704) (lf 1008901984982138926) (lf 9530605704) (lf 9530605704)) (node (lf 93696104730989123407855638) (lf 1008906378532257846) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398278219) (lf 1062972121699680338) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852565098911132447113276) (lf 8560136018197622521894) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 51129505521677) (lf 119852807913507) (lf 51129505521677) (lf 51129505521677)) (node (lf 68723570810925) (lf 1099000913752653832) (lf 68723570810925) (lf 68723570810925)) (node (lf 1876163) (lf 8560262102494514708488) (lf 1876163) (lf 1876163)) (node (lf 3293461) (lf 118760812511306) (lf 3293461) (lf 3293461))) (node (node (lf 88859811084653856798556166) (lf 6715389554328785485864) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047094343) (lf 134155384815652) (lf 7047094343) (lf 7047094343)) (node (lf 15906726091) (lf 6936777493816350752788) (lf 15906726091) (lf 15906726091)) (node (lf 3227987) (lf 8707836081472738623544) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1122313) (lf 819747502097350696) (lf 1122313) (lf 1122313)) (node (lf 131403384971407) (lf 8855364991469339918380) (lf 131403384971407) (lf 131403384971407)) (node (lf 63228026183699) (lf 1099000916973879352) (lf 63228026183699) (lf 63228026183699)) (node (lf 7986667575) (lf 972880879511109668) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161436819) (lf 123158389325876) (lf 14161436819) (lf 14161436819)) (node (lf 35737953542185) (lf 1135012667535818816) (lf 35737953542185) (lf 35737953542185)) (node (lf 8191345281055680184474) (lf 882780298319003656) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445872510601273245884) (lf 129753781469226) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 103914386137229) (lf 1135026965952036954) (lf 103914386137229) (lf 103914386137229)) (node (lf 1135011022429847708) (lf 1004418175020449804) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 7047258181) (lf 93467883945996) (lf 7047258181) (lf 7047258181)) (node (lf 3424553) (lf 134155183489116) (lf 3424553) (lf 3424553))) (node (node (lf 57728185999399) (lf 864783491727261736) (lf 57728185999399) (lf 57728185999399)) (node (lf 1663051) (lf 945860936517435434) (lf 1663051) (lf 1663051)) (node (lf 15906726061) (lf 9002857866071852417044) (lf 15906726061) (lf 15906726061)) (node (lf 3514795) (lf 7969930296323065118788) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13624500363) (lf 1134999476013858856) (lf 13624500363) (lf 13624500363)) (node (lf 133603213598867) (lf 864786790262145070) (lf 133603213598867) (lf 133603213598867)) (node (lf 64327135158293) (lf 1044942878508122180) (lf 64327135158293) (lf 64327135158293)) (node (lf 17248985305) (lf 1098987168514752548) (lf 17248985305) (lf 17248985305))) (node (node (lf 12282159239) (lf 927843788759089210) (lf 12282159239) (lf 12282159239)) (node (lf 94902964506261946789871642) (lf 1135026961187029076) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 16980353243) (lf 120955406614536) (lf 16980353243) (lf 16980353243)) (node (lf 2023615) (lf 103366441533496) (lf 2023615) (lf 2023615))) (node (node (lf 1564827) (lf 7084324429206577840156) (lf 1564827) (lf 1564827)) (node (lf 141300197728441) (lf 1004411578487455764) (lf 141300197728441) (lf 141300197728441)) (node (lf 7047274567) (lf 7969822179145682452492) (lf 7047274567) (lf 7047274567)) (node (lf 3522871) (lf 7969939293626715226162) (lf 3522871) (lf 3522871))) (node (node (lf 127555698237576) (lf 7896071247040891846696) (lf 127555698237576) (lf 127555698237576)) (node (lf 15906463885) (lf 13557555274) (lf 15906463885) (lf 15906463885)) (node (lf 16175194343) (lf 7969939277134040809492) (lf 16175194343) (lf 16175194343)) (node (lf 3539313) (lf 7969930297422576746566) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1597579) (lf 878294296783290396) (lf 9002984000946279481426) (lf 1597579)) (node (lf 24741897609229) (lf 8043564137036567134252) (lf 24741897609229) (lf 24741897609229)) (node (lf 100948774286038799349235726) (lf 1004410480989077554) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9445818464107210014928) (lf 936842186350477348) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 5301985295) (lf 1135014320024813612) (lf 5301985295) (lf 5301985295)) (node (lf 64325255864357) (lf 119852807913524) (lf 64325255864357) (lf 64325255864357)) (node (lf 8191327264458147414166) (lf 1062960575552520266) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980599003) (lf 114360350015526) (lf 16980599003) (lf 16980599003))) (node (node (lf 6107389979) (lf 1080969474624847936) (lf 6107389979) (lf 6107389979)) (node (lf 33539064504349) (lf 1004406080123928584) (lf 33539064504349) (lf 33539064504349)) (node (lf 106390194929471084095537184) (lf 8117450172732132589576) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3162371) (lf 118760409858116) (lf 3162371) (lf 3162371))) (node (node (lf 29140078338053) (lf 963856087936303132) (lf 29140078338053) (lf 29140078338053)) (node (lf 6912925767) (lf 122608163455012) (lf 6912925767) (lf 6912925767)) (node (lf 15638241449) (lf 9002758786880050085908) (lf 15638241449) (lf 15638241449)) (node (lf 3424585) (lf 8117459206319666413624) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13221601413) (lf 981874339434151964) (lf 13221601413) (lf 13221601413)) (node (lf 129754989961386) (lf 8855256905078282829868) (lf 129754989961386) (lf 129754989961386)) (node (lf 16174948559) (lf 1004406083345154104) (lf 16174948559) (lf 16174948559)) (node (lf 16846315731) (lf 882803388063301668) (lf 16846315731) (lf 16846315731))) (node (node (lf 13959790728) (lf 1135002774548742190) (lf 13959790728) (lf 13959790728)) (node (lf 135802102669479) (lf 9298140897932261146678) (lf 135802102669479) (lf 135802102669479)) (node (lf 51133398212635) (lf 1062972122102333528) (lf 51133398212635) (lf 51133398212635)) (node (lf 139105067245757) (lf 8707745999584586399782) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 51131384569869) (lf 123156241842260) (lf 51131384569869) (lf 51131384569869)) (node (lf 139101174472891) (lf 860280996711710732) (lf 139101174472891) (lf 139101174472891)) (node (lf 1892547) (lf 81373255860236) (lf 1892547) (lf 1892547)) (node (lf 3522845) (lf 127557308317776) (lf 3522845) (lf 3522845))) (node (node (lf 100617059360903) (lf 774711500521963560) (lf 100617059360903) (lf 100617059360903)) (node (lf 7047012361) (lf 1004413778718703654) (lf 7047012361) (lf 7047012361)) (node (lf 16846250187) (lf 7969795161945964691476) (lf 16846250187) (lf 16846250187)) (node (lf 3408215) (lf 8707755018878469062716) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1384585) (lf 878307491728326696) (lf 1384585) (lf 1384585)) (node (lf 1071961176664260750) (lf 1008900880974118956) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1089988771729391762) (lf 1004418178241675324) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2023607) (lf 891820483057057828) (lf 2023607) (lf 2023607))) (node (node (lf 10182836931262867980292) (lf 837769597188259894) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12953526455) (lf 963883575726997582) (lf 12953526455) (lf 12953526455)) (node (lf 1810525) (lf 1044909887320260616) (lf 1810525) (lf 1810525)) (node (lf 115457138689183988937637950) (lf 7969822195638356869162) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 846763051944411276) (lf 1135039060579942512) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 516151) (lf 1099000914021089292) (lf 516151) (lf 516151)) (node (lf 7315693605) (lf 7969759128750899150860) (lf 7315693605) (lf 7315693605)) (node (lf 3391789) (lf 7674674294856513683506) (lf 3391789) (lf 3391789))) (node (node (lf 57727112224777) (lf 1008898681950601256) (lf 57727112224777) (lf 57727112224777)) (node (lf 12175328519691862294538) (lf 1062972119015325738) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175177901) (lf 8117450179329202356244) (lf 16175177901) (lf 16175177901)) (node (lf 3342691) (lf 8117513256112264724548) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1206988890263601156) (lf 94568939159596) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1089973376418857106) (lf 981880382318870574) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 64327403610181) (lf 909835989198389318) (lf 64327403610181) (lf 64327403610181)) (node (lf 16443449529) (lf 1098992666072973348) (lf 16443449529) (lf 16443449529))) (node (node (lf 14563860629) (lf 981886984287633466) (lf 14563860629) (lf 14563860629)) (node (lf 138001394393267) (lf 9298140915524447191126) (lf 138001394393267) (lf 138001394393267)) (node (lf 15101304989) (lf 7969795155348894924808) (lf 15101304989) (lf 15101304989)) (node (lf 9445859000902036996286) (lf 115461069619256) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1826967) (lf 819740897712701468) (lf 1826967) (lf 1826967)) (node (lf 140750441922744) (lf 1004417076045676564) (lf 140750441922744) (lf 140750441922744)) (node (lf 15638257863) (lf 8560262104693537964044) (lf 15638257863) (lf 15638257863)) (node (lf 3440955) (lf 9002983983354093436978) (lf 3440955) (lf 3440955))) (node (node (lf 58827831894059) (lf 7896134297435675148328) (lf 58827831894059) (lf 58827831894059)) (node (lf 15906611409) (lf 14094426194) (lf 15906611409) (lf 15906611409)) (node (lf 16040911055) (lf 8117540251321749930004) (lf 16040911055) (lf 16040911055)) (node (lf 3252619) (lf 8117513257211776352326) (lf 3252619) (lf 3252619)))))))
set_option maxRecDepth 524288 in
private def p23925 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x41de1c19076a107157c841509386ba424a834c36920d1445e2b59056a0a313ec828425d86d20972131c36904c510ce28b84328423065c1084215832e0852109c1970425135628984d487cb0e341f250478332411a216c517085910ae28b842a8863145c21842c786ce0b1a165c36705950b361b382cc88b70e3c22d431186ca0c42185c36506150c261b28308839306540e441c5832a07120e5c1950395085e0cb821684f3066413c427d833209f222ec38f08b9070e0ca81c287530e2c1d444a58a2a1292251c5150945128628a84a0858b0d9c16242c986ce0b22825c36520950a060cc828084f7066413d427f833209fa10cc19704310eae1c583aa874f0e2c1d343a387160e8a1d2c38b074911861c78460893b145424e449f8a2a127a1bdc36306f5149e288852687c317e41f044dd8a26137226cc51309b1135e28984d689b7144c26d45258a221492294c5110a5144461c59116a1ef0b9488850eb871e43aa86ac19721a915362a690f6a0e3145483851258bf6189a891c0bd009a071a12fc1c30392161412f47378f961cdc070475790021d5a3bac8010ee944860268184a0c7418c135511f8bf618826cfc12502bd366e6cd8d9ea23b430c3fe511b809a44540e351198b9e17642a742598dfe09640c2511780aa162c1d55115815602a401251138a7e00640e3511186ce197c07882c8a21f1424385851e9ae336c478781391ae136766ce8469090611fc6ed4ebd863244326cecd9d08ee11cc6ee4d9d9bee122c7ee445f871e117a6cdcd9b1b3a122c75e4d9b88ee11cc6cd510d89de43e2885c369014a41a2884c1870632046c0a2510788ee3f7a882c12f01420612881c7d9028a1cfe3c9873ea1f3062c87c5101823e1a6422784c2a1ff1a8418545238a12148a1ccc03b073143f62fb85f50a9d43ee1b380f105894086284818909de147a762ce051fda11d48104ec18dc61bac366445f8c86117a6cfcd9f1d8a11d47604f4b9e4e36d423a8f4a88bf035c22f50f98a121c2c28f909906e543de29f801903910c361b2830ca1eb05cc08750f382fe043a0b1c10f02e6058a878d0f108da119473250f19d0211e473150ef97622eb42328baea1db01240e450eb8a26145422d50e98b12161437f426b832609aa873c22f1a8d43961c780cd08bd438e350830ca1c30e3c22f50df81e20b2a86ec38b0afe0e9a82fc1950b0207123b0d05f0ec1436e1a2850321ad0c3e1b2830ea1b30d94350830ea1af04940b250d58b8601dc10b50d3812202ea130c36904c10de61b183788c0318042fe854e8407064403182028eb7089c3ad50d181e61282867c3650c6a18e41885059870a16bc82c90c8a19b00bc86350cb82e60442864c19100ce080a863c55d072d1d6e2ae85a907060644031802f04061d6c1cb479b8f961e6a862c0c300620aa423b90730e6a0382861c7cb0e6d1ce63c28738a18334d469d84731a3d42fe29d853d0d5141362c5904ca17b03740a250bb814a02ea85cc34b216f1c4c1be50b58bde172430847e18e0a0dc22adc55b0fc142ce82d87468e6718bc24180c101c209ac3b58732a1631a6c38686fea15f0e2c28b851507551a0e33986830dfd1dae401876aa15b029c05c4ff1a15a158c2af8ff0a15b39ac2ad8e6c88c7035c23142b786be0ada84bc35b212d42ae15d904ca1531e1c853c8110ec1050e2848521028642963e7869d90121cea34dc69d0d36153a851c0a50179071e0ca81c6a09b0654826437f86c61c6416f837ea1430d8c1bf509f8d3e13ec369509d823a1312217c517015a10ba84dc5090316425c29090998f1e1f563eb87d4a12f062c1ba5095807a031c01250938d32047c17c50858a5e42142e650918ab2069a847c5fb0c491a4635086fe8d1b1a44371868ca11b1c3c366508b8fce1d2a844c1df0349421e29790858fca200c3ed5083831a00b411681a8a10308b483fc6090b4e172a83ec0b51f4d41ee18081848f2f1e5c3f3c7ff0fcd1d6e3ad88030f2941e607d8184a0ef1584019848b072d41d630d86170dfd41ce2b182a9035141c633480f909411cd63a687eb0e691e8e3d188030e5541be33586750dfd41b621f906b8bf21892834c5fb04c1419e34f84d88a57144429546298ce21a0437f46238c461b9431450658b4e1732063c0c9018e0612831c76b10061fe2217c603085d1b5e1b4825e8dab1b5437086d6a07f066481f50618a2e10ba82fc8110fd9417640187a2a0b7200c3ad47e18d5e17323dcc0f303091c8e39187b88e431c843f0505987ba1c9c3ae47a9819640e212dc36904b51c9e39387a88ea7200c3a9505787120e6282ac0f701ea0092829c0ef01da00921bec36306f9414634f812709b1413e31285670c4d413602a81c887c3144c21f83e1085d412e19e837ca0931dec408880486e70d6c1b95047819609f2822cd57045a3b5a821cd471c6e089c70b5041a082119423c8f8ea0833e442368faca07f032c31c827ca07b05cc0b24f8981e204527b1c195003214fc0e54e5382ea05920d2c18d0349392e0ca853d04e6072a71dce3b1c96394c72e82851ecd38ee71d829b05060a5c7244e5385120a7c71e4e4b9c9638ee729828f054a38ea729ce5305163d8a725ce4b1eba0a4c7c4503b809a01440c25039807a039a81bc46708f237e2112c22f044a355a81ac2250456385a819c18b06e1) (ReplayFast.packedGroup 6 0x485e08d869705f10ae632b80eb057148561749206a09709842fe86e52095461e19d81f9230d484e2788146a4231dd43bf520f8efa1f7a906cf3307663c8a905c4f1141d48260ed8e34a40f1c64850520599d23c0c0ef8e24a12b01b40cb9094933b10f421b899ca273062408e84e52272147a4bdc4e309e225ea901ce311ea208b46b7520181f21292068c0d501a206128ffc4eb07bd47f61b28125030947ee092830ea3f3024c05f51f7843e2e528face271ac6087c76547ad81d61eb28abc31703f2455a8f9c2fb23e347c41b9513b83f20c5c34c811f22760bec8f8c77d0f1147be03691ed8b7208528f5d0a9040143661a290d8a3d3062c89d51e7824a438a0f9c10903e5468e3ed91a2a3cb02ac0df8260a3c7170410b51e18d2a1ad28efc7af0fa5477604b834121ad476e1339092a3a703ac8e951d9819609e28ebc0f90945475607984a2a3a714341ae865704ce0adc3bbc7770fc5474688a8260a39f0e3c1c684d68f5b195c15b449b89361eb28e6c12b0309472e4068146a3931df43b1473b89e21cea8e3c2070dad471613282c8a38705d426d51c1837609840bd82caa37f162c02a83a8a37b1cc43ce51bb812642b28cec365233946e60ba80bca36f03c40894d4f843a353a89bc18b226d46d605080baa3671f143e751b186e6051c8d7c73d0f1d46b67858d6b045238b28c2c11b23091d863b08610a35704840918024a35304a40c25185864e46128d3c0590049469626184690d61468e3f68610a1b3049486c51a183f23b2a330c6610dfd467e2f98420a33b1a8c186863d8c7a1bfa8cdd0570829466638e837ca32f17cc10051958f1e1f542915189824a46228c9c7270e854646352830e8487179c121518f82360c640a3518d86661c141b9518b89e21c0c2905189840a4574376830ea30f046c8c2c69705f5460e2dc82128f8317ec05286270f8202f28c0c57120ad1ee628a87b8a0e71c6c839517f8e0a45ea8bec71d0c4d45ee1b991798d6a45de3fd87888f431e843e9517581ca038c01247c183d641a224dc7c10935449e8938610a2e7171c20a515b8e12456a27ec71109fa44a22fec25b04c217f410b517182f6043a8b7c4450a5145b682a82caa2d7027c21144dd8d4e13728b4c08d011200928b3c05f017d45962ef8622a2c7017c05b516181e20b2213bc6a304ed457e05180bc84ef04a413b8310a2bb081436b515ba2824566895861085cf0b9c850480d8e7e20328abc11f0d320bea6afcd5f045a3b9a8aac2190481454e05290d2a2a305ec088514f8092071a8a6c5f9014e41b405d83f720c1452e0b482faa29316040e35147824e136a8a2c1750171450e34a84c48db7157c11690832116173230ac0a7012602ea307c6150db6183a8a0c187227f1c241b9513d814a1b5a89dc70b06e544e68528146a1cf029487351378e160dcc89ad0990a410f8605383e0a2671fc430951318bce44be04a8416a25b17b41ce8422a2571e443fb5129888e14a2893d1010a45446e08e8695089e130a882c52122031f543fa50e78bf61b5a86fc5f304a1431e6ce8f4aa18b1c8c3cc50b582f6045284ec6b50ff61f3a84dc1d91c6942460498160a0e713fc29447258e4a1d0a82cc5f9086140ce71485611c7120662398da6902f035c321827e902b195c15c481380120054073425986d2096212fc19504bd1cce1b390de8327064c39941438312050a408c1952235203e38090b490130d6c84d48078a264412401c50b2201200603390588fff08ac87347e186b61f823f9c18d21891f5e1c190c68f97142c84e47c9806241ca1bac18d2121068e0c681a2849f0d6c1ba420186c2093a0c8c19104011486284852085730d7c15c41b9831e06e20dbc18f036d09461b0825087bb0e141ee41a7831a069a0d4c18d035109be0c9826e84db064c136479386b640ca1b8c35b06e10dbe1ad836e86db0d6c1b6439787060e5a262c50b0989108628784208e831e4c3a047918f261e423bbc7930eed1da63c9876882e31f5c0b8473d8fae1cf23d8c7d70f611e163eb87c8800f1e1400347518f0a1d42398c7850e611dbe3c2876e8e4b1f2c392472f8f961cba3f8c7f30fe11ebe3f987ae8f431fcc3d047678fe61d9a3acc7f30eb11dc640087708f8320043e0479f90021e7a3fdc809100d1f1640487c48f7b20243de477d90121df23afc8090ebd1f6e40887da8e53204439447c390221f0a3d5c8110f551dee408877a8ee720443b947eb8fd61fea3bcc7eb0ef11e963ff87a48e5b1ffc396452f900614ba38fc8030e3d1ed640187b48dbf205436f47e390321b7a3efc8130dbd1f7640b86de8fb7203c36f45b18fc616c2297c7db0a5d1d163ef852e8e871f7429741718e8605c23a0c74502e11ca63a08170800f1ca400347258e4a001a38fc71f000d1cee0c485090a421f3c404873b0236051440386970d661f34408877b052a0be217bc35d05ed0be61ae82f885f70d7417d44c78a16131a261c50b0985126628684988937143424d441f8a1e107a212c50f0849108e287842287bf0e141ef43db870a0f6a22cc38708b1147e284851e8a37142428d451d8a12147281bc481206d443e0c5910ea1ff0d9487f439987120e62833c51320cd43b60ca90eca1a3145486850e386ca438a86dc09321b542ae2c590aaa12f1c2c84b50c98b5e4322231c64308c5)) (q (ReplayFast.packedGroup 6 0x15b432941ff804e063c1b2836706d22a2c5478a7904d207fa0dacb950f2e05dc2bc8b4d168e2ce40af80350aca0a2c3a481a90e8e1d3c3a890c301820e0c4bf89d5144e169417881b5167d16961c18027031e0d941b48a7503661c7c0309276836b009c0c7836506d20d8c134831914ee06d40d987450e3e16940308218944f030406f49d586ca0d8c5148a2b063225ca3a4c21b043a08ac59f918316b515e65ca87970af22fba390cb15035115e61b285790e422dac1458a8f05e22d92390c36506c60a8c5478a93062e0c645178097130915e64ea8b6b0916120461d8c2f0af219fc60b457996d6122c61d8475185618dc2408c2f090e30cc1518565006a009c0e781a70e961d243f38721144e08742bc86ab0d8a30e42c9c5a90b9915e601386530cf615b461b8c390af2164c3048401184d289e61d8c2b0c6e2f245858735164a30e410d85a50a662fdc32949d5804e0d941b38363051627545b284750916121c2408bcb05622a1c544897f062e025c5134bcb9616159401a8bd317b208ac0d4874b0fce2f2a585cb0b17c22f5c5ed856d24712f666638c550cfe32f25e5c5a717952f4e5e992671946326433f8c4697a72f6c1fa8bd297972ffc5f08bcb0cfe2f625ffc5cd0d562c9429985430ca6304a5b2c565006a2d9439a8b0b164a086c5c485a50a66150c0d4874b0fce156c2e692411719275614582f106ca0d9c543802705622f9c1b28367150e009c1b48a75035a0bb44ea4bfb8b8e08fa5fbc6ab0b992f3e14a8bb98ac200cc5dc879d072d2ee606080e18e7203824bfc36506ce0d8c5438a89063225fa39bc0c100661cda595c6c704760d423cbcb9504ca1e5c2b2856318391e5e5f78b2b16ce49345dc848b055241dc3cc87eb0c9a18b45ff45cb872e1e5c2e54bb998262ece1b2836724892cae1b2836723b107fe0da81ff0a5d2c961b2836924d92c8623a8396962b494c3a74b0b86ca0da42dc926c8d5b08b40d2403b80ca12dc1ef4027972a2cac2ac802724d22c2c01d803f07fa0fc42038b21162a06943a587e7164a0edc6498cad20ca1ab48c08cae964b49a4633803a964349a401d83f107fa10245858027172a2cac2ac8bb924be32346418c7f0c12169c2e587e90ea206940e681df245a2c9201dcbb924be2c5401d8bf2962b2cac5ca8bb9039a077c93e403b96562c2c0138b950ab206943a3874f0e96417439787e7076e00ec5859269004e2e54595855916862fec1f383f917ee301c83285a723fd00ee6078b43030249a41fd83ef080a2c2c0138b95165615645dc925f06ce0da47b1819502ee2c549168049007607340e581a50a761d1c3a7905d0e5e2c8403c8025178a018c9218bb31906324c93085af019a0f7c65383dc9767018c5dc925f17e6445c5fb4b21a4d21014585802717720d941b48bb3046e08640308083180e04fc5f54b159616009c5ca8b2b0ab20d941b48b1703be06943a7872f24d601fc58a806124b52c565958bb924be2f3c1df8b14961749a41c88b95177249fc5858b20a4ff2ee410d8bb3172a087c5e2527da45a2c5a934cbef16562ee492f83b117e5445e2d7841907b92c865dc821b17662e5459f822124f92c2e20483f124d249f2013cbb9172a00d4013836706d22c2c02481cb0a62415c5f74b0b972a00a4016803516562ee492f8b0b16422c92595d11718152c865dc925f16420efc1db83fd1655319e2048c0e96432c841df8c66a4fb2ee410d8bb317de303c5e28409043e2d0a93dc0c301c1445e1b38bb906d2417c0f58b17222e2ee492f8c7717dd49e60f58114a1171ab4845511797720d9c1b485810396002488b527786ca0da493ac247047a496e2dc821898ef0ecc5f94bb386ca0d9c1b4821324b608425d0cbb30ab2155c5d04bb398ee15945d9527386ca0d9c0658280a4e31e6431787eb0c9949be31b90e498f71b1c3294c1d86ca0d9c63d9245183949b60368218a4d7018c03f52698de20d9437d836706d2086c934853b0b8a072c0098210a4d30d941b4821b0442084c5e2526786ca0da4932c5c300ee0862931c71f0e8e069a653c419195a12dc6535261995a04ec5be52518aaa0a54928437581820a441ba52518c5e494292fc36706d249762c580550395496e29d80130395422e2af81a9211641928ffc06523fe020a92cc6090b95495e02583a8a4ab019c2d783dea4a71e6c1cb525189061932927c74f0e5e020a926c36506ce035c3218280a497010488b47698ed21f8a39ac36506d21cd28c1c36506d2460a88ec0e1223a1932924c4490175491e0be810ea48b18e413d4a9186322a42921c063010549063558652a47f19ec08a472d8e5a1d2a91ec041230148ee0be811082b3056481c52398c6e1b1432949879306260418d89868e6b01b4108437581c21cd41ba476d835219343f5874c8e6f09ac39b876ca46f010482b5235894e0442919c571073148c64ed82d5152548be2b58398a45b0d9c1b4922b8092070a82cc44320b148a619687e0a44f0d7434b87daa44b0c6c075865704ce0b4415b87e10ee61e1a911c197032a097231ec6410c79488634b86b49f5737247d582a91c99471e0129115238d068e01881a2a2df1c6c8b7521f88961c6c295519f813e467a90ec0f30221486e049816489b304c435384d8a4330284051802482471c5c2934121824604848d3c05b234d) (q (ReplayFast.packedGroup 6 0x303403d86f90dce18841208385031a15642298b4d17e9114e2d4857708a62ff41f383b117e1114e1c385150a2618243628a6708a629b22d7c0050b572dbc5e34519845a087c5ef43ef800a0fac606845507dd12e62ee835887df00141f78bf0800b00145b48b970b5e00b4606855917f2304411684b90b4e019428c44b98d5a12e40ee85ab163116be20285af17e116c6288851314f516be60683ff08a916ae0838be88b4b018422b806500c62f522bac3f91909154e2a98cb1013641fc20c85558fca41740ff452f971a2e9228cc5110a261d3c3a5872f0fce020c2e6813509771aac28244b98ab24222249c15b0a22144c5b2445982162e7222bc5b9042d11561e583b1078632145c68b2c88432e448888ba4808b18e42bc400783161c2c1279099221d00166068007008a2e145bd800516ea10845bb8b8d07962c3a210c3b116e900165c78c0d0aaa0f7c5c0862d08de108422a8b770aee001222ac5150a2e0e8c2ba8005800a0fec2d38b8a88432dfc1db8b77171a0f4458743df8a2a144c5e943d9801a415a1c2ca7d18010116003804507b1001625b838500761e9c39387230e86001422c43d9800e06d637386f50d0d04de53e8c6e8137145428b8bc322223242022c6e70dea2e1a021c56f20ad001e6068a8716d248f40038cb518ea010c2338cbb02120f2c599404380f630345b4923d0136001c63a8415005e155c5438cb500ca05e428983970f2a41743da804307be16942d78c3517ba2efc17e8a9f1762059463181b5066a2682021c1370ada30342ab8a87196a0e1428a8517008a24d456f893307b2010c0628457186a14bc31c85750ca6174c2a74043981a1c7c02183b11915011622a871f0086322c24780451976042459940438086145428b83a4826f06345d84007800e04dc1d0c46d17e104de5438c00800f026c5438007096e3002003ca87180201ec20a809b02f2144c09b800702ca316409f89a0800f144c28a8aed126e145c570856d00ca0e143638ba30ca600b429e8639183e2f8406287bb000e010c1d090af18d104de04d80650aae00bc1cb87950f3a4174398803b00fa026c2d585110a262bcc03d840f086a10542e38135026e13c45bc85dd15ea2f6c38384a7224d107e880861081372a1c03d8c97193a31ac2ab802f08da0e5c3ca87b517ee32842b6840f0136169461286390ca61b1c5ff813f18b9026e21a8c9d150e325c2368ca1005e155c1cb8795070e144428a85170972107c5778ae3127a114c22a809b092632042bb83a10a5e1c7c2f8806308421ec42d844938a2a145c1d2804b07962ca220fca87192e327425d856d070e2c2428a85070a2e138c2728bff15e22514573845501362e9c55286530c7230941428c490cfe326c249848f0a321d043d9841e97ff01ec0bc85e70d8e059462e8ba7045225e25fbc07b22e52f262b8839917912f8625b85a4977f18e4065827e836b00b42ac87950f3a1ed43988751036a06940ee81d303be2efc032808317c2318c62f84b717ed2efe62e828b177d2fde2d28203177f2efc6248c25057640fa5f0c13f1666041c6294bdb97e20f1c6024bd98aca06d25ebc2270faf490c8de87d6935312dc4cc839d13511e662d387b70e461e943cc83df00021f5a5e9c45d21d6003429a905697970e6491e8bc98cfe43ca5c6c5150a2e29d25c4c43b15e92e1e085868881c303843ce4b798a22144c4d38af709ca2bea5b7c5130a2e2dae03b85c307c92d963648504813b18e413f409b8136027438f4b5b8a2a144c2314b4d8a2a144c28b83a3074a14ec00983e4968f027c8cb4b2583122c942904b3f8a2a144c27184ed15d92cf628a851315e2138457f4b398892189a595c09f0be647aa592d1010c252c5604a916296171a6490791da955f44cc3c64a89a2ee1aca53ec5150a2629f2543c63721d529f6066845c88c70e3c2314a7b8d96056c2824a7796a2444459e4a7580960e92388c7110a02149a513c4e3134127563538131061d25fe382869522f5172e2d3855d0b95111622290728f930bac85046918e1e1a423cbc2e105951d2606890e08e8b1c5c89441b7808e06da392c72505260a546654725999a0aa466946c5a10e496211ac69f09a9080e032807e83ff01942d383dc83fb16a4113820283f719a490041b5806a06a20d9d0c5072d06be08881ed0225019e5f781b5172a1e5c5a1806716ce121c24581ae8363061c8d841af98261b14603406780ce2f1411a873480cf2f940338b67036606bc0338c12835f03042b280350706009c0c7836506d218bc58a87c9034e086c51381af036206b453e81fb03fa1c920d9c29305222e32033c565006a0d941b1897f00ce2dac1cb879d0ea21d2410d822106a21b1c5c4406780ce009c1b4874513aa0a4406081ff144e29e42b280350706063c0d681b324c5289e1b2836706d22abc53d81f9147127561b28363165630e24bfc97f0aca00d46118b790522275464f82210e4127561b28363165525fe4bf83f7181d07fe2b280350706086c0ff497f8aca00d4110874516d62c543a445a5818a16923a4c565006a009c0d481a5050a074c5b7867d170d1d161108565006a0e0c3a2829103ff06a40ff87468e8b159401a8027072e1e743a881a9034a0a740e98c170cfa30da362c36506c6057436483528b4b18c422c41b5836a2faa2bcc6c504d3) (ReplayFast.packedGroup 6 0x44b60bd80bca24705ec05d511b889202fa88bc0e909492036279880ca21f320c0b0510382360c7c85e50cd814e024c22080baa18b10d48fc42c7832a066416350af8b7a1ab23efc7c50fbd429604f8c4886bf1c241af4e6f85a239ba24ec38f07161272844c16b0845225e44a88970a9d421e07882e50229391614a8e449cd339d41d98e68a103065c0ca8c8aa0ff112472350738bb6418a0a3c1470a39348e21b84af031213bc691506580e20852831c4490c45416680c8fd707623fda828c09f093703ac24d480d8d6620340a24e098c92382224dc39d0cae126a7d4c32d19313a3e7d48f9907623e323bbc6970eed391e8a7912289f713ec8a34d23a2061472665c0f905992c2e5de8bc3077e052a24cc0eb09310d7e1af8b0a977b2ef46918e471d1d051e85281468297052c6654e47852a0aa47235001875a39a23bbc35f0cae1ddc15c4d0399be0a4c681449b8936108a73ecbc71cf93e0e2788333193138061d88e00978f2f1c730417382e60b3226dc4db09aa04ac8704f738652325a7b1c70b226a1e4a73bc7070a45364e383851a9a472ef46c94bc39786348a737c32b192d39061ce8bc29c1f0f2c1df8e5e994f329c0c24deb886e325a566c4391599370618381848c171c1c30585229b77034c0c24d8b8a7214dc4d44d2b826204a42304ccf806a069a0dbc57b036d318e22380ba8e5b10ec4e24001805a000439681a48e4b04748e591e082971c9466782911a0905260a4816902950636284818d18c51cee381873a993742ec64d4d2780a2072264dcc9b0175348e73b8d8b052a390240bc8170599333627b86cc95bb01540e34acf959e10dc56e4cbb80a232ea665c72519c1329e0ba8ca704b5331e6968d3d0762348a661c2951c1d32f68de838299770af40e44cb5875e39ba656c10d0202128a64bc18b192d328665089bc8f431e842914ca7860201cc2fe4ca38602085a650c39d1381327e19f827e993b05ec05b4c9b814e181264cd10f21321e4a64bc70b232a1e4a649c4010d9902160498358810306ec3cb4001810a00040404c8d80964372645c0a504b531d663a89c88c171f4c3f8860a990705d405b4c7f80960e9a136c76b04d9109e2138bba98eb0cb44da4749950e1d22633d223238d187e270861e964300cc590437580620dd2631c18924253176224914c8e770c8439d4193852a064a390c5650e41156614a85588d230d943484b3f805e0e5a59ecb3f167931562ae906498a70d048c44c49887244b2623c4e9223506f638e90a081ef03dc0de4c3b865e450261cc44123751e5e0788796986f0c9c90b4c35830e4632619c18923150e0e1c190cc8f271c2c3c94c2f847247ba615c0a720b1308e2899050983b05d405d4c1b919610dc46a4c19876e0f0c72f4c178332065c1a88359180f04941884bff8bfa08425fbc15b01cd2f7e06380e697bb19a48eb4bdb80da01a436b4bd5a0023ff425b8ff28c8b1bcc376864521f92f4e5e983c507723f325e9cd27075a34725e5c17302c12f2627c84609777160c1d34bb1809e06120dec1bd059507860f0920897232f245c88bbb077e2ec25c8cbc91722346c1db8d2097932f2c5dd8bc917612f2e5c88d1897932eec1e88fca97632ec47ed4bbb878a2eea5e3c3b1078639ba5e1cbc305260a446f54bc39b760aa47b94bbd977a3e0c1548dc0977b0a4c1488e0697770f2c1d98ffa97630f441dc8fd097232e4469983b11a492e461e183ad1a552e1e01381d1162d2e1631e827e96ef145c0538184969b113c2748df89683099c1564349869242da404c70b10111c8601a8720966b01b410b4b338e1a1a1a403c807234e144c8e64b138e321f22572c44b017526a6829810e926f11ac241848118fa2a1c637461f8952200c8d9851c828f06240a34609830e463a2f8c7d90f22425a2aac2a9052a2e621ecc93702f2163c2aa8b13150e17c45998b591966001406d83d90c1205842c78005197604ec28a85130a2e187c1f389a91935187e1db8caa8c131be437385170b1e0fb420283f9193632fc30f8cab083218245724b33877624da594c6c706b117c649b83bb0aaa2c4c49b839b07fa17c2589c5550b5e24da584c291175d15562aa8bf115cf15c45e54a7ba46e2da253bc9fd141610ec5064a6d839a15be9188a8a8ab30304317906324a10f661ec8bf10aab0ec449b455387fe31e21ecc3d90a6a15c48758553176e11dc5d64553926e0f6429a90eb0ae229b42b7840707da0fe42aa84770aa50f661cc83d88aa732945af8cc9045a154a2aac55916ae325c6548cb70832155484043d9926e145428983d901b60efc597847708d62cdc5e48b3094db29b46618477196929b6244847119710f661ec845c928b11f42388cb2927b05fc91a44218a2a145c21049378a2a145c5fa9111177524ce06580e68fc70e9400490568f6b042c5b447a7820e2da23cac0db02251d0e2398c868e7f145428b83a28e4f145428b8c4522222ef2391c5150a2e29da38fc1e721d91b160e981df16251ab603682148c43055c81c45f199560edc64445cd8b9a0a1414b8c1a8b9b30fc1458c188b5f0eec1d88c708aef2d045b78b5288a709f418843ef994212dc65b4005800a2e5a1c2c4eb09e22bca0c6c73f0fc500160028c0d07de06345c58b4d191e0efc1dd8b35021232fa0c6cb690b5e00145b783ef0a32)))) (q (q (ReplayFast.packedGroup 6 0x33b2781cf03250207740eb8e0ca54f043479945b78b6e0f927d1c5870dfd344e6898fa2a54b308c34f926f0d99488e8df82610c0647ba88ad223004a44540248260a5470e341c484148ed3143c1b085f30ed209426f9c0f1021d37966f28df29ab318dc22d4cf989fe048a672cd5919f233928c0c5412301410e27f87449e434a5c7908f57091636c2781cf03208638928f9cf491e4611d46d9513f9e423d1c23a8db097bb0d342f386d4856f0d1c1be416d8f161e1c3ba877b02da0ada56ec1f90336385a40bc0f917ba41c456e881685f7166c2ca869a82df0c5c0fc87090bde0bec100816b02de47ca17dc763214e1df43c382fb02d244fa595cb2b23d10f661ec8c0ca54312d438bc7170a554566384915906dd4a7e2d087150c4d4a762bf85a2964b1c1c592502fa05e0efc802413f827604fc6d24de59bb20ec46f2496792ce27ec19389ea932713bc27089929437285450d84eb12dd40ce2779032a53716443074e8fa0a6201a6fcce8f1bf23e541d68fa0a277062c89d526d8b8e49b28b5c5f322d513ee34f84fa95bb162c56e51e7868a479a948cf031df20ec477d52819d4a073c71a50458c2e4a02821c1d31d35386e05a86229ab7410c9489045043e35d26accce508fe12046da4a1d947206b450e4d4d816a091a6a5cd4b045a089c70d4d4b9ab608846a64953929a254c2278942844b08947738d4b04423562773c22d1dcd3fee7fd8fcb07763f6a7fdc3c7075e3fea5ddc04b17754a661d783c707823fea812ce311e9e074c7504fb195aa26442728ad29e97164430544298b0610a463f4e8380923ec2268c07509a204ca396c72d138d35166a282231c15381e81284751c0d345e68b8e831b29345e239848b1b1d206668b88191e9536066c08f10a52f4a5c6da84851b4d4a5e24484871e4d4a567168f3f03a63a7a6c0ce2703a63a726afcd5f1b01364e30c80be883f1c1c20f8d92a527029405b41c58b0a0712882c707220a1842948d04304424112773c227045e38626afcd5f1c42089c6a8472d8e5a26f26c0cee71b02087c744528f993a0442895d12b227d4a360c5818912cd4a2e1e583b3201544ae8958daca13729244bc831914853556114821d1aa940ce270896c9ba7065c11f4dcb9b8a374c2398dca99c7076c6714ebd9d7a26e27d8c585038d3e5e81985630aca3c9a769ced3091611d47d84ed39f2e11dc7c74e8388ea3a0a75bced304423d4267ccf53091636ba672cf271e3e120c6d341df83be33e46728cd083bf077c84d8e0c83bf077c0e88ea49cb733e40ee8cd09a2f3d2c23b848b1e3933960ef81d319c5335672d8d1719aa074c6724e5b9d6e396c0ec8e109d6f07440ef8eb69cc7398c6c484771cd949a667d8cd10442339a678ccf11e364a2c6764cf199e24a2c1d68cee99e349a4678528b87720f1478b4bd3a50a2f4a944ccf51d42074471852879e5e3c7c1d98cf4a50b4a141e783c119d94a1667883c91e354a0e7a082211da14a062be85670b453b5676a8f11043a38d293fd27f19e23cfc1e58f1aa4ff49fc1e183d119d949fe67c83c51e4549f689691b9017a2ddc027520da41a33e467783b119d9483690683bf07963c5a929c31924a544ce0c391329abf08846af5217a0a60452321c643242d49de22090aca4db15747f8526987663caa933cef91df60ecc67452639e4a3cd41d98cfaa4c338b41168d6a9e6749649308f33075e3c8a930c3bb078e3c5a92ccf2f1e3e0ec47a74ed79dae496292fccf907923c8a7acce351daa08847ac525b9d9a08847144ecf9c5608847675035a06a493479183ad1e6540d678d8f2b07623cfa76bd0351dae087471b52599d963c4c1108e26955f1c245579140a4a7046c0d84df99d1e0f0c1db8f8a88bb034422e4acf9bf211cc6ef4acd959e10f45664dad8e12184240cc8191b5949361db83c31e2d46568ca9096a24f1c1c8935245831642663858523213247a2306c7090c1944ce384860d225644fa871d0ff2266438a921c17b017149061038089048148e604a8410a3ff08141a1823e850347fc1404c63812a318a5a0c771168105b60b682f8a46b177c8d75185832e08f2824d049230948c618f8321132944860c585228bc7178c2a74d2f8df61be469791210395485e06b84609a27344c1d98f969f6b3e747da83b11f21484e1c6838924131124208520184e20d4a8ffc6fb0df2033c6dd420b841601e23d0c7a107a918162a085470c091dde28687769fef18e413e4fd7814e10b2697c05100d52f4e5e98d2f1fae0ecc7fb50199a5e3f5c1e59018a3f3024405b51ef8b060e8a8b9c53122e5477e18a832b065a263a8d7c1970481465e04a80bea2e714cc30241438232050a653c187065645cc8d7814080d71bec37686f90dca477a034c06b00d2061212ac6fb0df2095412b8ca6a0f71bec37c919720ca41ea027c04f074d47ae2de8214995b31fc65651e180e606128efd0e90395475e21b8f72a39b10dc48651cb8a9611828e3c50122dd41268249220a377004c1d351b181d20b328cbc5bd0425463e25a921ea31b06b415c5189886e0e748c48522a31715f42d15189a3be45aa8c0c017074d45ee04f8437093545de0658158a2e7061c1958370a28f06540f74fa989da3ea2514c53d0a8618124bac97512e60c6451451358bba10324bac32b062a25d2899c12d0429) (q (ReplayFast.packedGroup 6 0x13c44a0483d907a13b44214fbb8cba12726f8c8fb123136b626f851d1a6b12bc488480d81ba19244064d15a5822452258c65d096212724abc839123123a6821883490730e341c7869f20d110fe27c88fa84b3180c12c443391ea1a5426e891884b30e2c1c680ad0865058e8b78259107234c44ab8d1507120e2c1c78fbb1be23ef48608dad02c623a423983b31ffd058e1c4838f218236b421f868502c60e241c58d351fc63f3c7f583b90c3a3f626d6c389071636b27f1c3891a6a1abc7c9829b11b93ef6084809302cd37c61c4838f1be13eee2a485370ca534d61c5838f08e63ffc1d981091a6937c680d8fe308e640aa6d6d00707663fb2698c38f095e12ac68fd2c1129534562ee8389071a1124206485590aa213a4abc8fb07120e344ab895109ce34544ae495791f60e241c684ed09c2255c68ac5dd0126105241cd16f10720962215c5f9085520e642184af071630ac41c84371a3e11241c4838b202e3fe47ec83b31a2a04246984d1f87120e34276884b089244d268ac38f089237c423a901491f7049c8e748e987120e2c7f48d1f077e3f3a21fc38907163eec7de83b31a29096641e88e9087e223c049816704b2049c49d812502ea0e241c68415081e179c21a894709c623ec6d68911063644da6d6c0b7020e0de221fc09304b2049c49d812511f614dc00f854507120e3410d8217087e24448cc8415217217a221fc389071a062c3858317227622c4873894306e61e343f88415081e171c21a84411b5a17b4493437b887e10aa12cc8cf02ca09644a3837b066e025c447437b86f623a6821894086f709644a391cf1276138c7874259a39e24ec2a4802304b223a413e91e711f61a64133838f06fa4b044888745126a0b4418a89410cae05b43c942598e1a1524011865f06f6244487b827f0d4247ec36990d7047230bc447832901e21e8c5f6825890ab2154194885e9c930b948db4d958666261a548c98723be2a425e4cbc902c10036006800b02aa04ca6c2cd85054a370a6c2ce491b2a0a3c6c24e49851a0a9c7244a1ba066286a971c353048d367e1a08d9ea5c3161c3349256a5bf0434812420b825a082a96ec0a7088602ea747c05b1d1d4b6e2208a74a5b3161c32e9256a5af17041818218a5ab12cc53a4aab886e2aaa736c5f9177535f66be8e6c8b6b16cc2da86fea58f17ec9634dbf9c0636441498dbe8bcb17942eb854ea35314142db507184a646a422b4dc18c02153c2dc86d685830b046e04e3f8b6616e489e43779c7e0ddc37f40d79996035c83852d39cca3a0423a8d908ca3193c328854ea5a30d1c1bc52cf86722b0a966c65f05994b2e32e84a0a55b1c5495640718b7201c2964c23723d94b1e387862680e3115c109807104c14b160528260a587029c2fc844320c14b06079865d09661282908c5dd0c493bd62dc82391669349e0788d268fff1ffc71b82291ae9332e3348cca9dcb3bd41488db49cdb3b947364f678642099c8ed92110f59375e2cd85e29b6f0a4c15282a91b6d370e6e1829105463d9a6e1cdd70516370a8a0c67b10311e8e32f87a2901313bc40447258632450238cc4eb0e490df638c837ca57f14cc2a18652930f261c8ef923113154af62428b3ea493099c7ae46618a2a1982572c0a50e37024c924444b814a2b9438d916f0896102c31252bb814a318a88ec62d018644723dec47d08f636d2246c51f091a1ef43e752b98e0a047427581b0a56f0a5471c505f96c615545db41c5838a417c31351e18a6214f4329437b8e320dea74dc21100e24782674c1cf03a233a2671cce31d354ad6265845a9b973b4c6e5524f83d61a22135c0c504d5472e3798e830595126e21c85ed0935167e2cc859f0a9d16de20785b7082d3dae06a91cb23553b966be8f6b0522378a0d4c02d249e06a2735cf911f5a11d46e64dbb89fe1492171c5a10e2a0b8c34740f586ce03d46dd865f059135ee8d5815e9a97352c7728e6b043e35ea959c7150c494ac67a080b51ae94abe01c8bdf02a241e2828c5f320a117562ea86ce827f0b540d68e9a827b04fc69f813d1ac52d060c180ba8f8b145428b92aa8eff2d043bf47bf8f8a1efa956d0fd0c4d4aae2bf83a2825704bc0954f63806e3d8a1bdc2df06f5478e2bf9256825704ac01251c383da1a2a8bcd17906e110b6215842d0dda470a26ec13109b941a627b84d48863029c218503b807e415a7b1c06f004909ae318826a97bb140c5ee4e6980b20452592c5ed09de10ec59244a38966128a728c7070a41383e0c58f629b730d9c32f86fe8b17066c2e48e5080ab01542c54d898b3616542a74d7fa076072a6becd8905520a4c6dc4d799af235f41d88d7e99af335c7078e68961704340858b0a8b17162c1d34cdfa16606a266bccdf19ae0ec466c4e3f8606478a6c4cd89052a38fa12ec5fb20d24aac12e4cef875e33ba3b6c5630ed902a600980a9039241a231dc63f0c761bfa955c0a9042d18d62c081c88c6718d431986fea32b1a8418850df8e2a423a83ac09f21bd313e6288c4f0309196e5f48be720e91966384818b087a46522f1c65b0cb2153a2eac5d50bc5446638a91190cb2193c34447a385ca1cca101c2030f4607fa954c70d0d994a061a591988827112420946158886185292fc07b00cd128e32e84a2a3a70b448e94cf5a4be33d47a783cb1e3d497e92f83d3078e) (ReplayFast.packedGroup 6 0x4842074c169124a255c0a388a904b6243404f82b7123a080441a8189064210d469a850906c20e2c1c7811d09ca14743e687ab22d603a4394425b88820c82100c32104021104486420182d2249410090db11e908060a388a9013e17cc0b48925064210d415b891d0892096c49085c70bce1c1c44481f90ec20802190c2b7123a0e2c1c68fd7121a10dc0a388a9013e17cc69a850902d224941b0838f10720c841a48919106a13940c4851d0f9a1eac394842301d303a41ce89150cba12921a4c839003e0e2428180930b6d0c860b489251072246408c811d023e20d447a8503068a486a15bc16909fa24920b4c1690692103448e82b7106a137c2718df082d305a42e38389071a10d41908410869305a42e3840d123a1c0c1c4838d071e0c841bd892106921044220890d1a6a146c3e687ab189234521bdc32102d2171c9094321856e024c41a41699222103448e82b7106a10cc47d891909c6107c1bd87030a120dfc0a388a906c20c843ee87db0faa1e1440285210a361ac40b4846909850c86206891d056e20d421988fb1232138c20f832112421c0c1bf86550856146c3e787fb0d6a0c4c0b14433881a2474381837f09be2444219891109be107c1bd840d123a1c0c284837f028e22a41b0880b100a1f543ed851b0caa10ae25384a9093a245220fc3211242103448e8435239a10761c5838d08550c86206891d0642137c20e8147115217bc38182b7106a0dfc27c891912221844882841f0fea1fbc0b487850ff64692219c6b10c922322190c607081a247420e86ab056e20d4206891d11f62464271870306fe14dc2a28389071a024c20a85e923ba34d447a88c90a360c8484e441d87160e3421a843b1fae2432206c2b711d10dfe1c6838f0d2e10ca1bdc14711520e2c1c685eb0bde17cc490837b12190d260a388a907160e3404f890d05cf11047eb42b7856e24740c48703071a0e3c48882e709ba23d408d83270d2e203446442e792220adc48e838f1232345427881890e0612a462391b30a3d0ade0a388a907160e348c789210962245448882b71232311c3e384470f5e3f5c852890c856f13d43a241479626051c46441d1812a08f20a3c1d1028e2c4c41a838f071a0adc26e8919023a249434a82e7123a1c0c19c8189101a2442173c0a50692318c17343498bf6112a173c1d1028e2c4c1ac8889071a20d4492833904b2243429b854507160b9a15bc1d1028e2c4c41a8925067209644868537003e15141c5838d06a60adc95d8889042e439c173c9210bd217247df8fc10832111c7e242b783a2051c58988f5124a20d412c890d003e15141c4838d123a1cec21a843b1242439c10b85df2471051e0e88147107242dc19f801f0a8a0d2410b913d0df202942fe871321420da4011853f026606141738cba828f255c0e8883509fa24740c481470b8e096448680a5056e10dc69a85dd124217b47a5885f0816458a15bc1d1106a13f448e814704b2243408e84e50312171c287838907160e3c21b8d350a3a1f343e987d90fe20adc2ee89210bda1c1c305871f06fe3f7c6398fcf098210741ce87db0e82245432a911686ff13941c583cb0762017c69442b789ca062469a851d0f9a1f0c2e3838907160e347ea8ff5201e1f2c1d886dd2026182c30e8920828f13f4488837f00f624740e88835056e02941c4838d1f7a2b9420681d1106a13dc48c811d09de22240c48259121a10dc69a8147066a2322572c07b123a0e341c784490802248426a87071a6a246489c83130e1a1b4a1bfc91d03a220d427782b7111206241c4838d2546482420884f7124210d448c8e51023a1f3c34e837f11911c7e490885f0b22184a1bfc33521790ade0e88835123a06241c4838d23fe23d491c8095082a10d426f8dad0f9e244434e91031191074615b825b056e179c0e842b7856e07448a9843504b224344928ae5124217b421f891906fe171c95d891d09c634d420f437f856e074404892a309be029462988f5087e24644928ae512421c048a98435071e4aec48e8911095e146c3e687c3100634520e8c0a50e360adc44481d1124a24842e48259121a17b429b85450bd20dfc26f8389071a024c20884ff086a244448e84af083d074615b838b071e07440fd891504b22434052801f04b62b9486d85fd0376217c49085ed0b8e13f448e8707087618443fa85911a6a0e743d890890c150746052871b03a202941b48019003e151404990db042e17f48b1825e84b70e241c680930a0610520e8c259056e243412d81d1014a114e049916283a3222449089250b9214dc2a285e9003214fc1c5838d10be07247538e371e263cec79a81d1045210649588cfa84b70adc44480a5003214dc00f85450a7e096c42f81c9221617f44908345124a17a446485c9033638da12dc0a5003e151412d8217068a1c6c05285370a8a17a41bf815d22c50dfe04992a284b71524011913d0dda096c092845284b70adc89e80a504b61b94379888906a20dfc36380931ab50dfe29f8093016e1c7c92742b7814a007c15b904b06fe48542a642b78a7e4b4416e80a5056e47e496886e50e3e09826dbcdb71b853fa615f81c8905b152401190b9105a0df464f90f69c13039c32980dd1c113f8e2e492209fb30e241c79027203a11b47f24fbd803e151437686a1042e1b5a11ac38d071e08d241ec83d09e6))) (q (ReplayFast.packedGroup 6 0x168c1c4838b06f640d226ac42b096321cc16b88d686f70dec05a87fe86f70e241c5920c864314dc091842b0a8a1aac19885e90d6209bc21587050a6e14fc2d1835b07160e3c43989592582164413585c91296408c3068cc520121fb424b837a824710ac29b854507120e2c1908123096217a426a85fd06621ac44ac805f0a451ac6215820107160e340c590990c6310d47eb851e8bfb10ac100895d12be062c21e85fc89ab048c190842b0402152429b85450a7e223c44b889f09da135487c44b18b420e241c584b08bfb426419488dc8247048c2d08389071615e625a8f3282470c8410085370a8a17a425a92a1024600ec20092028a471724931432189fa0e241c5805f0a460e3c96082e7064210ac1008959126215e44a6818b0e16127445e45238b424832229c4b50e210dfe1c4838b071e33cc79683b31e390c8627e85b70c0e13f421585490a6e15141c4853f07160c8444b805f0af2062c291858f24190c86229805f0af222e41c792c1129609ac2158389071633c4906858f06421fd43d8837e8af3080402f825b0e1a0e241c580a51f7a02f48b1920d080619ec6494453885608040c590990af20ca419785fd014a114c41445fd803e151410a88c521b220a22f8c4ef220517ae10084b525421d141ff84011abd172e1ec86888b6f0e2c1c68435087210f47eb892e8af30c5c84c45238402152429b85450a7e225c44d887d087a1c2c2f7852322020c822a6cce919c51486100825b0a4200ea0d9c54d036622b22aecd551a89126622784988a9b17b42f988bc8a5b37d42398dd88a4f17c48904521816a480a28fc437087a24c2287c33d008d0dee1c6838f0fb6489c34a837a8a1b3b24712821f1ac113561968331110112c602f920c893b17cc8c4444b8a1a142c4a442e787160e34173419f8402067c01d442385a6463220fc46b1fbd10362328dda85c70f347e8420184de0b8c256820086ff10d4220892f073a45aa1bdc95109ba240a190c7090c250b8e698894084d717b42f7892f04b222e2100c20104d6252c137c447254109ae2578934846b140c4214201894e3eea0d9c5ef1261068634a87050d65067e75b8e30818b0684062825b0366067c46741b3820e0802062c19f018a0e241c78e4f1f223eb47dc85650c6211cc32687fd0f362cfc22541a1818a3c0433e8389071649620cfc0c504ca0e241c5826b05160a44149826f033e06841bd8ddd1b9a379c33e8e008343096c21181071c05067e1358291007606840cf80c5046a0b8c1c4838d071e3e447d68fa51f6641040d9423587120e341c78ddd1bda37dc6ff84b708da08d2137c41f04b506ce0d98be084d70314727825b04d63a2c14a840c84d70e2c1c48e650cfa1272062c03b0436007c2a28389071a0e3c1358283050e0a1472b8d911cca39e4740837f018a18c41bd8e8506422f843dd87b70f321dbc3d28e8924aa38849648217028e0bbc168826e84d709ac25884c19c62073c75044b184d6073413280190a7e43dc0e4426b8a1e096c1c5838f1c623d1479785650762333c7a787470ed609ac15782b11d4207ac2a64047824a0c2201dc50f008e00ec225c25b0716112c26084b11f3a35dc1d6907c8983096c1c4838b1af202d40dc444b84b60e2c7388d51075a02d473d403b808e143c12d85370a7e0e2c28f83ad0076393c24e8e7b03da130201dc50f0a3e0ec41d6804704b60e3401d9011201a3e940f684d48077143c2b2851f07620eb401780470076096c601806500fe1cc43ce87e9167e112c0838c511f4e02cc957444b808e143c01d854907120e3c7358201089612c42bc86ab18aa40b228fc50f005e0e2c1c68ff300ca01fc287838b1ce215940238f9d071e3ff412d87310f3a2c840838de6808f0e241c580471e6506e682c83ad0786400a023c50f04b61524011838b1c623cbc2b28035075a3cf426a81cd03d606947508747008e15ec3a981b9055e0ac413e8ef089ab14dc29f84c18892168a24fc29717b1127673883b11d0d0b8e083825a80773d3412d838907160e341c782e31cca39e47408e7121e20eb473d80b51aa200bc032807f0e561cc482e879d00762cfa11ac38d071e24ec11a88fb09aa251c370852710790b8e7a6825b00ae14dc29f838b00be127c24e84c10b1e168c38a921f185642847dd80e90a1e147c236852110e6218c171843703161c2c3d0452185ae1c8228fc38f1e89143e1c48f1e89830e241c58f32893f3d3412d85490a6e0e241c5838d071e041c258849f1f9a3ff46f38bd508da1fcc49d90051072194a24fc38b071e096c080849f0712041c2608fd907623f742388ddc8983017c4338935073a249c12c911325bd12c61c5838f04b6040424f810700be152401185370a7e168c615867d05ca080413e88cf126a3904493449d8a6e0e2429f838b071a0e3c7c88f9d1f4a41047da8035075a168c7d386070c3a172c7db444b8a9214dc329820088673654548442b962603a2211cf6105263ee220fcf85020e37521eec2e504f90d261c6838f1ef23ddc25b8f74807714b403283dd0076106474283491cf510360838d9086ff008c1c48011071e43c496980e702b63a121bdc02300222fda1a4c55d07fe3a22190c38d071e39e425b8e8085c721ac1ce8862856f197c171425b87120e2c943420187120e3c6ce8fe71c0611d480f41698892) (q (ReplayFast.packedGroup 6 0x210a11ac1fb0e1a058c01d8019024608041c684fb08a642e40748f73065209ac12c9159068a1a842e382350da509662a4802304fe43dc1c792c1089600ec00c826b1172252c4a8890311de051c32b831d06bd07ee0b1803b043600640918201003e15141c682490bde08540fd80e90e123dcc194915906de171c3c3877b04b213ec86c845312a2455c4814259908612d40cf41fb8076086c00f854504920854091854900460df4175882d06960cfc64f883103f2099c76c4163886a4a840fd403b840200ec0b184b503f716dc00c416382c6080401d825903f6048c1c4838b021204346fc867b1f55096609183890716015c5c8868504b20ecc7c641ff82460e241c78def1b9219fc2964163840200ec25a82010076058c4a081230a9214dc1c4838b071a0e3c12d80dd10864b044a581ff021a3b4c33d865309f625442278f9b06423e3a12dc38f1a3e048c1c4838b071e07fc08681091b96371c6e2867b0762373a0ffc3890716096c09185490a6e0e241c581ff089e254441c895d0ca6192468942e7877e3e2a0b1c42b086a0e4a00cc01902c60ae690a80e882c7058c00c812307120e2c176926682c7058c1c6838f021a4b0425a82b911b20dec4ac84dd05ce0c5448342b982c6043400c812307120e2c2d092908393048c1c4838b1a2611cc0ff416382c61524011827d0402031400c812305da3d8200cc3db073e0e040b1841d003214fc0e4838b1856442c8c782b911de10b447242b9887e06b415c443f917222b4216c43707250ae621682b9117110b6091838907160e4c84b878b0eae49340f142b982460e3c49790750eca1dd415c8d1e883b0c1c07443db8a7e14dc2d1842b07120e2c1ed857912b10f6e1c5838d0c620e4a12dc685241907ee100825b02460e241c58b910d0a341c0fd8d08873f00640b1853f039221d442c910b10a20e2c61588630be608041c792c1231e21ac8bd8872870300640b1853f039208041c5838f00ae096c96084b5070221d442c886b10e630ac885886310a20e562f9917a8727048c10082b6870300640b1853f03920e04100805704b61a140ef43818716015c091838924cd0c1e38a87c8856f1c2c293425982460e241c58f8b078a3e62129cd0907623442102c3b307963e820fdc3ad1a15058e0918201003e151417290f70f4603c40fd816300760adc10d911321ce029410b8307189d058e3d18253222612d432f82e521ee10ac0d58163014a17ec12c81230a92008c1c4838f04fe08148ae8dcb0701058e011801101ce0b9408481ff0f46094c88985fb04b212d432f90f7085606ac1c581230a92008c1c4827f02c60814689838108e63be21c0c12304022504493888f23ae233a102c5490a6e19ec1ec86910ca5058e09a8023068208140b181590479094e091838b0712168417292908407177c11f41fb84a61e8c172838b071e07ec09182010a6e0e2429f820306f63ed41bfc1eb0b450dee091838907160e3c084894312a6372c7cd8f8f0cf60c861d88fae840743dc2a48023071a0e3c10142e7824608041c5838d192e326421a851f09be10b2129d0f705ca0e2c1c781fb0a92008c1c681ff12a6080e26e827e83ff048c1c4838b071e3e6c7c783b31a1906ce32b8498824706cc1008123043600ec25a825312b209ac215870912820e3c960894b0a6e14fc2db82030c260b9c4a8844f06fe07fc7a442e78fee1e441008123043600ec25a825312b210ac1c6838f09ba240c392843f1085080e1008123043600ec25a8253036625641c4838b0b1e1644906805f10e507fe02f85a283670b9c215870b04a608041c792c107120e2c28f91210fa61fc40d9894d125217b4309858f0b22483402f886a83670804091821b00760e241c5838f0642249c0d98cf1206a04248a041b384a60c84498820108561c2c28f91210fa61fc40c58123012a07fc2e39127253606cc431805f252507fe1908123124e02541bd839f10360e041c4838d071e07fc6b48d6d1aca35d422784510726169c8c983da83ff0e2412982010246086c04a838d082a137c493842b0e16147c89087d30fe2062c84c83951e323c940ff85a70406417401587e50ab612321cac1230436249c129809506f624c429b853f071a0ec41ca86130c1e06cc10180a51e722c542d1437b8402048c10d803b07120e2c1c6838f1e523c5c7968d6708da11d41ca8f311b52080c1ff810924c50c86100842b0316094c28f90990246086c1c4838b071a0e747948f17012a359c032802f00fe1cbc3a7849f1c55094e1008123043600ec25a838f25820e241c58449083a33c481a81090cf620644a08927126a0e7421b8f2a8247094c19081230856463c25842538642048c21584d50a46094c1bd45238856062c1008389071a426487c843509be44d2129c12308560dac1978329062e094c16a885484a7231426a838f071a13741b2812325822304468882911a61e8c07890d9024a444c1298185119e113c60044d58856048c26a852310f20b5c46e45238856062c100838b071a0cc484c90f9086a10dc2768fd7124d1356091837b08550c86091842b06420dee42782d711010c8613785370a8a0c8426a85e906f6257226ac26f024610ac10084d50e161ac4197831706f6171c173851f22421f4c3f8852321b6241c94d885a8a47207c94d884686f71ac429b81230a7e) (ReplayFast.packedGroup 6 0xd3a1c6ce431c9a0a1c6c6438b8332065c60343898712253c42084e9127d0e261c4883f09c220ea1c4c4e509de24e21bac31b11090bce179882106322212179c317065e20ba135c88712460c9447942039132247c18b890483431efc40141418342050427e8375116d06860a081a109fa22da0d0c1a110460bcc1018b13114e43e484c84e5087a10dc45a88bb07c222aa0d0d043116e09ac450838d04062c4c45383751bd606821bac4af115d09ae82188b711420e3458988a7117609ac45743119ad6087c71641a18c2a22aa0c8c44922cd05060c881411626068445a801f06a1068645f81a109ce22ba0d0c8bf1626229c382820305e60dcc3c487fb03420c4445042f39626229c0c58187116e410c41142ab89c645fa0c8c203028221ec0cb823f03223b5a11fc19723e9064610181411626229c0cc85390a8e065c03d8191117617a438490e31d963bac71388a505e6024c41188a1071a0a446534203828221ec58988a7065222820c8c1910126208a0c8c40b0bba45bc45f88b709e23c3a0a0c197032205041014145832e08fc11e85c700f61c620a0c145117e22841c6837510460e24452811b0322177c1898b13114e061c8d7807b06da1e3c39e82ab028105161ba86ab117e208c58988a106a6051400f88b486eb06441a0c09124690c4632488ae83230dd4188819117ba208a17bc1991f9239641498f64832322840c882ab81ba22ba0c8cb13114e2284195818711761c241c683710f0e1dec3c5877106220e24452811b04360d0465382f905560bdc2d6802d00c606443ae872f24d50e260cc8197068643fa1a0cb13114e2284195818711761c241c683710f1e1cf48848267114606640ca84df06220dd42f380f11d820b32188c3751626229c45f83411046061c19988a107121e3c3c3873d0ef6051445a801f114a0d4c61b838f01b60a5418841459626229c0c383890f121fec3c787850e7a1e2c3ba838d0666065408e84eb0d2a0e2c0a284c3052a11343d192c111461eb4459438f9626229c19981870236050403d918486830d04450838d9626229c0ca82d10f46228a1a0c097071a1e243fd88bf0682229434b8b13114e0c6c45d8709235e171c86686b51156137c2f691590e8a10ec45b438d917e2c4c4538341114a0c6c3c99043116d0dd61ba82b8871713ac0d043899626229c1968199032a1f8416782d121f6228a1a0c199032e0d04023437591760e2441183750d9222843a288b71626229c0ca843d0f4622bc45184af1cdd0e261a68374870302448c2437b8bce46ba1bac1970bce08fa1afc1951d3907460cb81d08693041c66a43218e023f8a188c1991b86397200fc131003d0ae629c854b0ca509ae257865884b7004412d8059234e45a48da425b802202fc05e80a322d1096635c86d90d6d08d62c081eb21d9080618683090b821ab20ffc66d0cee1bfa0fdd1bf25c21cca0e4cdaf0f7a36c20cfc1d306e9058e37986e50d0d048e3828a8906dd03a609180e907820ebc692414780221a8c3528d88827b0a4c3b6412381d234641da8d1a81d30ef41e783c91f95031627484f309de2c1201dc13d1ae1008e1938a94803f06640cb86a70621006600c832d0656269a00ccaa506662612008c019003e004425a88d6803310ac00c81230402196200fc201018a048c2a480231e020f7477840118032181c09182010a92008c29b801f0a8a00ec10d823503fe051c074821506fa00447278edf018a08847b0825b193e17a2008c1ff028e067c3e987f102c600ec00c81fb0022251c40788b08023152429b81fb0ca6151400c86070076086c2f481ff01d20df400f8147042a08d4008812300460e241c78dcb0212039c0ab81c91a9507fe0cf87d90f2200ec00c812303fd08d60cf87d90f2200ec00c812305d603a40ffc70906520dba0fdc19f0fb21e4401d801903f630ec215419f871e4b040b1803b0436006430380230a6e15140088235026a0c840cf85e9107213f44a5895104b2039c4a080dd03fe0ffc5a642598a6e151400c86070076086c0cf85e91072058c11a832109fa254409182010a92008c1c4838f018a09641a4827d05ca25048208fb284b314dc2a280190c0e00ec10d819f0bd208d419a816304020ffc3658fc2833f067c25a85212541067e0b18235064200ec19a821b0032080400f854507120e2c1358259033e08540a38aaf0b1e148482c4259871e4b040b182350642252c12c8135002200ec01180e70572250406e81ff06be20e44a88b4d089e10046c7822d1a850d7e091838907160e3c6e88de91bf63784342867f076211cc7034321803208040c48e7685730064100895d128e1c1c8104259846a04d40b1803b043600643038549004614dc2a280110d56172461985e904b612d47048940846b058c01d821b0032181c10085370a8a07ec2f482350e02172412c825b096a210c41e851a84b7048c1008549004603147db83dd1ef9096601d8235066e00642e485370a8a181c10d81fb0bd2058c091825904b64564821826a84b700ec10d80190246007c2a2814701d2085417585eb0b160ae44394259803208d438085370a8a181c01d821b03f617a40b1812304023dcc28d80e909be138c17588fb242a162c437423583f6058c01d81230402212c821895d1ee610aa0fdc1630076048c10081fb046a20940a38f7309fa))))) (q (q (q (ReplayFast.packedGroup 6 0x13f444a87070a12024c81e81410bde0d842a58021003a151c220888b23020f9404f800f0b8e18448d187f50caa1ec4624889108c21292007c11b008e140c29c800f2335092e87f822505e22212112c225028207e408d81970126092c1148d568497065c70b42258282080c2f7811b0332065c02390ff06c2065404984fd0a06486c112855d049a240409384410a121c1c47f88f70c22027c3fa87ed0f62429c8cf8c49168e23f410e8223199635246a988df097a0ad48d142038236024c0e88199032e011c87f824b089242dc101424b83a2046c0cc8197008e43fc1259281049a221418f8886849b065c1c98d4f1ab9092e0a08197113224140fc83931ab9091605390608363111444a41719aae08746a3411b8236052627e8046824747a485482508237046c02385e71ba6046e0918199032e011c87f8141032a05244428821112a046c0c481b1048a3a7417a824d049607f44418171216e221a0fec26710fd06c60cc8197008e43fc18e41718a1205041b08199032a1c2c8f4878f0f0e05c40fe87da8293048c0cc8197008e43fc0a081f9120206640cb804721fe05040fc831d032e3b5c0cc804721fe08fc2ee8403120a10f47854123808e42dc0a48122831b0b8416241238332065c02390ff03a2048c4434173a16e011a0a4c21b0332065c02390ff063a06c2091c2f31d95011e0a484df0e8a06340a481730566048c0a08047105e13c448041b1832e3b2a0c6c14102460634023c1f9032e011c765418d824605cc1598149043614e42a3818d0bd2111448084ed11f10526091819706de0df40b981b111e6052402382b31e1e13fc27c890111fe062c4bf41b1808e048c0a0819706bd05260b98047024605040cb8149234220ba0a4c1b102e6011c159812306fa05040a488f303f2461c3c0877b0ece2014190891f07c22d1c4854149836205cc02382b3024605040cb8c350f1e1e1c39e90a70ef6461c1378259044e089411081491cb213d4203890111f2395424090f884b3048c0a082b3186a1e1c3c4877b230e1fec135804705660964323817305ee230a137c1b102e6011c091821b028214e42a381971dc22d1c47b826f1dc60f842f4426f82e60acc09181970b92089448283f5258506c60b980470566048c1be8141032e0d24137837d02460acc0238173069205040cb81b111e60d7e0fc8ee104d709ac205818c86930504419883f105e1a540fc9157023e05bc3c18781108a1e143b384c5168e0f5c961883684df245c47f870503f24124929822d1c3106c608e80470566048c0cb8705030e06c4773897e82e706640cb830b0dc20c24092801f056605cc26f912906be13c41a441738332065c1848125024609ac03d817305661c1408c830b0d26011c0d8826f06df171c76b426fa2fe062c137884086bf20fc2718840869313ac4a7417384d605cc0c6c41d024505ce0cc81970612049403d837d10660acc00f891709d605cc470811906161b84349804702820d840ca840b080614a47b28ee11d6a246c15a824d0e060632135c047047e048a023c2b30246086c1be8199032e0cc419d826b008e20ca159c12306fa06640cb892305660c5c1978909008e2122159c1230282065c159887706be06b4478817323422422159c2ed024605041be89230332065c1a481f91212007c1848173024a255408c88f11092142c0c388db05a20acc3c7836c869306640ca81971d2a3b6c76e82b121f623c219ac31506690ace0a08361033206540cb82d11eba3abc76e82b3049605c219ac2d12491048e09182ed032a017c0f7424583323baa091c1d102820cd4091837d032a22741228e9d035a1e8c441433583a22132122c375110d08f62d18d8083fb19548d84145833206541b791e9059e0cd44384123824621dc0b988f10332065c1848125109205040d6837d1246065474e832b11b5048e0cc8197061204941be8123028a20cc1968826828b05041be8199032e0c240928123028a05cc0fe81ad003e0ccc19c8887122e13ac122823d032a0d242058ea286930bbc0ca81971c263a5c76383f51d86432482d8747080e2f6475f424586fa0ccc443819717f507f647083331055051642e83331039048e1be814103fa048c0d68145109907f60cc819706120494185869302e6007c470888311d620ac0c384eb0489048e0ca8e1103323aac0cb8e95061204941858693003e0bbc1be8123028a07f4169829305223abc75d8d990cfa0d220a2c199032e0c24092801f10ba21b440e8705030e0512122d2b9048a45fa0fec37d05de007c0cc8197061204940ca8e95023205040fe8833107e1c1416a836f0f1e1e1c3c290a720ea0fcc400914287e7139c41d41fd832a38440cb8e9505de07f475c842b1d6a0fcc2028eb31d6243248598bd8885706547088199032e0c2c370801f09be13c427984eb129e1c8429483fb1d6107f60ca837d05de007c0cc819706161a4c18481251d2a3aac7088bfb0247221c426889310420b5427581872572048c4bf802d0526158c66f81fc82e706640ca819706160c243758172883b065c76b42458b8e01ec12243dd8a720f6e2a085a2866b0b5487d88ec828342040a0431f862a21fa18ec3db063a221419a882e863b0c7418f882087b721fc4618323104d0e7e07984a285e306640cb8eef05e23b421c9c197044608a470f438fa32a) (q (ReplayFast.packedGroup 6 0x2ebc22c8b6289e714542898a7d16b6356482f44eb82f205845a280db000913761498c3089ab2c2461844c599720aa45d644a5894a2e3c5b1829316d9130e2f684b1831644aa252c555187a0a445db44a38c5a18bc6378b5b183d127e172865f0f461a3c2c0914f1f1112769539290893317442ed8122891b1a7c66644539bfe40dc6ef44519b6a36841498d82889704f408844458ada31ea21fc4f9024e4242219c5690ca510b61348687068210ae2b385e880a7014c5d8411d8a2e144c28889ff1422284c08e8d2285670dac0b0407780ee170c10a42ad855a410c50942ad93ba1c3485c89f710d2039407182ad059e0b444f3836701e21e8c87b81ab177e1a8486c8125062a0f84159820f030a453c91f83d8862b06ac874858107b10ab69378c231422277485c89f70c8e036c28190970f161dc41568329062a27048ee89ee855b0ab413291e721ee27bc4f3877f23b50a5672e82951c79108e049815e883b0c141a944138de61b94344437f8b020dfa0d9c5831f4506860d081b28023004495643f580223a3a1f9c0111b810f86008865087af00442f24395802247421c9c0111bad0e2e0088f6a870300442cf437d80223d8a1bac0110ba904ae008812a86df00446bd436d802244521b5c01123550bee00882fa86c3004488c435f8022178a1a4c01122d90d060088d888643004490b431f802226a218ec011100d0c46008864485ef00448d341218022048217ac01118cd0bce008921885e300448ba42e18022425215ac0110c010ace008881084db004487e41f9802242c20f2c0110d35064e0089054827b0044829402580220092091c0110a9d0306060819503be3c0c091810703c9048e0ca81df1e06041c6cb40c1832a077c78192df024609ac0a08199018206b409e803103a63bcc0c98f5a827b066471a8e230ab238e2060c141033206540cb8e0d1d4a3a647498ea9006218bc0609251027a1fe40fc826c8247036c135819902462ef40e9826fa56e388a135c19503be3c0c007814105721b24083810d204a09ac7198e0d1b0606b423e82e511cd09ae0ca8f0303be04348128107001e0ae4364826f03ca06640e98ef304d63d52137c199032a3a647068ea31b2e09ae148847d119907966c181d31b650516018813d8c5e04f2091c199032a048c70a82911d59048e0cc81950552330a023d06706a500760ca8f02802f024c183918f028a007410d8017008e048c0cd826f001e04041a88c1b06ca04945bb4123860e463c0cc90f7028a015c00e821b002e011c007831302821504135858f024609bc16781010ce607941a887550eb20d9409287730f1a2ddc8f48c1b195a2384211891284df0c1c8c7819921ee0074023819704de029c60d850d05ae0b4c470426f808e10d405d426b843610d41838715047a09663768626844b089447c4255833206549664251831217c2126c36b0865092e1898d84848709540f1423f895a0e5211ecc17001d08ce3859120846318fc95a4203970e2e520fec561257903be0778e6883c716f483d41d1895a12720d8cc19178d063631b874882e70c5491841498b0a34ba0a2d0c5008d048e22280930b1e011c21a801d002e07340a08199032a256c0a2891b02461e2c3c38757214e05244968b4720ea07e40d6890111da0e2c37588d5059a0b5c0cd924300ae07920a4c58f0282065485680570f4623b40d682d503c5051600e81410332065c287890115ba2352091c00f06261c140a240478126011a08dc54d1c1a38940ea8cd081d74a0c7164047803a065c224802186223b4200ec01d068206c200ec017001e0c4c0a08199032a00746658341113a220c0d6804723d203ac0104047828206640ca8ccb110606b4013878f0f0e1e1485390751116029c96183d707c21ee4449811909c6450a00ec01d008e0d040a08199032a220c0d680eb83fa3a62023c01d001e0c4c0a0802123d21e2c3ba83411122220c0d680eb05aa2052010c199032e0d04442850f110d005e007831302820d2c1a68017238e185401081f9110e225444585f3013e048c0d6801d1105008630a91c70332479c007834b062605040ca88f3120223dc2f9809f024606b43d188de803b06543d140178332479c007834d06960c4c0a091c70c2a00740108017110e2cac4454017801e0d2c0cc91e7238e185400e8021028206540cb819b1c1606b400b4021839a003c18981411202246c49682d7168e1d8c853877d0f0e05141b686d92295005e30a870f001e0d2c0cc8017032a15040cb802111c2242c66583ab12260e7470e40218332479c00783130282152c010819523d21e1c3c490a70ebe2d1c119823111ee238c2e3807b2276140c665892b1846049c9528bc8803b003c189814111aa231c59588ca801f011c007870f0236177484f8503003a151c30a809307ca104a007c203001e046c0b98381031a08f40e888871106052444a91e90f0e1dec90d81271126476c43f423d8236140c0234225828224e4487893f227622320c6c11b012608940cc81950236011c281903d0319089608d838103a2003c29c81950a8208f44264203823606640cb804721fe024c0e882431109074608d8093047e003e08d8093001e10d408d80470a06307490d400f808e003c0e88199032e092a007c1d1040608940cc8197008e43fc442811b0a06486c09388930d32) (ReplayFast.packedGroup 6 0x4aac640407d8bba171c28a85130a2e01f4272818915da2b841b88af5192a17b42018b53027612b4002858f0c1501f618985dd0bce01e428885150a26145c4d2899f132e10ec64a840307f62d4c63581fd005e1e74398807d0b4a0cfc25692451f61027e03c85110a262a8454f84e5130901e626f817900f2424204bcb8f08de12145c083df16e90206315862d0c5e43ac616407987de055c08f80790102027c59e84a907de055c0c18c05021202da040c09707de055c10d808102de05b40ce85e90c3a2d020cec08102de060c37386f50a76174495f80b70212470c2d1416f89be356c5b79237082905b61f7834b012e01e453e81570626144c28b85c70bba05b45708ad306e2130c57a416d98022e5c5a284b7043e16ac5fc40f78212041c345408189be159c2b5841516de356a03cc51100f22a841f78157023e020407b8c05172e2fa433d816b853e305207bc10b1809020603c85111542144403c83ef01ee2b5419e8ac701022bec28a851115de144c57986e721420b3c7b382dd156d047e26f84ea81ef1444289807915e60fbc53e808115f61a5428a8aef0a2e2b8c18981830e0a03dc38d8af881ef0d6c28385ed023d020628a851100f22bbc2898af30a2e2b8c53e83ef02ae036c04b831309be1bbc3738507068a0d2c5508ac715aa0d7434c80f70d9a177457c816f0bda1c2454091d3156e020408fcc01096e123c24887db0dbe1e1c3d7837302d61092040c5110dea0204505819b05ae116207bc6c7044d01e653e83ef02ae036c04b85110a2601e41a2809f000a2d5c232846f16b22d7c363810b044e2d2c07b8aa6813f29f41f78157012e137c04f846508de11b408f924b0cf631f208fcb5919821b1c65f822d21dd027e53e83ef02ae025c5ab809b196611ec65c86c7196e08b45d6409b94fa047a03cca7d07de055c06d851100f213d45568b57000a026c626809f14fa10cc5d68639050a30b208fc67b013f492c65c848518dd01e653e83ef02ae036c04b85110a26139c553864900f20cf4565811f013e0b7c17491d9157a2854133819b1731047e53e80f7023e32e4236924b18f9047e53e84df177e19ec8778285185a119461840f781b6001459d8b5f050a2efc5a440798a2614442738aa7129e0fbc0ab80970436060c0bf86e702f21bd41a88ad9023e0b3c16882d7157a285416482cb01ee0bf413981ab05e201e41f183810b95047e289851109ce2a9c3248a7d01b6027c08f84650465047e06d810b16b206ec660409f830605fc0bc8c4d1696315c23280050cf6313a04bc09709be05e4848409782da0fbc53e8097069a113c600409794fa047c04b84e702da13d4600409b8136042c659409b88f619f465c409782da047c1f784df02fe144428a81790dea144c28b8ae915fa29ac04b91dd068e0d340b08acb154e2b645828a7d0d2e1c14324819d059e0b4416b8abd142a0b241658081177e06ac5418cb90136027c24b8768833b144c2888aa7160a192453e80db033a1194626823396ae32e40ddc67d0009067606d818302fe05e40ce8b4b189e315c33d8004833b144c2888aa715960b9408591d9157a099c618416d823e0fbc28984ed09c206740dd816d046629bc1a38ada84670d341a58a4a837714542898aff069a298a0cecaa9069a28ca0b6c11f095213841f7831302da0d34289851714a637ac289851714a61c2c0c586f505a20b5c51d89c30102074450f416d823e12a427084ed07de0c4c2898a6f02da325c11982cf05ae1f3450b90a7033a0b4455f419d8a2e144c57586f902fe1bd416591c1035641d4542416d830610d4869411f87de137c28885150a26145c08f8af314ba2b8457691dd068e0d345628a9f15a62bdc0c59225156a05b450482d70f460b9427d416d8a22144c579851515da145c57086f50f2e1c2c0c581bb03a229fa08fc3ef0626137c0c18511023e067415d8a61012e47741a38ac9154a2b5c0b682d722c6283a0b6cad70a2a2bc4552870b0d32062c0b68abb0f261e1c3bd909304ca43da15dc3ef069a0c4c1a58a490a2a296c5178511023e0674385834514861a640c5816d147205fc37a82bb059209948f890928577145452d8a2f0e161a640c5816d05ca28e20ceca5f069a2bea08fc3ef062604d426f85110a2a05e4283851709c61a5452f8ae315de025c8ee834702c22b1c5508ad501b629f41ae811f0e0a13e47b38ab70f4606ac888819d09fa137415d84ff08361c8c0028421052619f404d441b891e106424a841b0fbe131a27ec35d02fe141c37a8c4d05921c9c132841b092e483c849419d89fa145428b9111035629f406d8511154214246438723190a12dc0028c8103d22dbc1f383eb141610845e88c69191e06743eb45098a2a14445778517073a2b8a27fcc2d091e308226ec0db03560aec26e83d9000a2cec5af8293169113760858baf0cfa137227ec5150a222bbc28b8ae302fe1bd416584fb83560e7439344f98a2e1444571817f0dea0b3c16882d7156e282c16482cb010209940d58a812126472483a444f8a2214542898a6514d6113c52f44f58a2214542898b01160a113c57d43ef89be05e490d43718a26145c5c48ae082db195c168826702da0dc2113c4f907de2dbc28c8bb5044e2e4a1f7c3ef045a13d227ccb5d16762d5c11084b70aed13d65d384b71759137626e8cc088b3))) (q (ReplayFast.packedGroup 6 0x29f403e416b8aae2c820aec04517d1055e0228157051e0a341458bb7173a19f403c8c09181a2da4002810b16762ebc20383c71745055e0ab8291008a2e740ab829101b609940ae8c0d094a19fc26a83bb0a5e0f4c588415d81b6099433e84a482af2fb45b48b97052601e460484931829047659b8c7d07663242022c045023a055c60681d707b1055e08e815d0cf6055c0ce415d823a15a402281cd059e01e460486fd0dde05fc37381790dea09cc24982c705920b2c31c8bbf062a048c187867b041e127a0abc4a7023a0b3c0bf86f502ae06ac165818e82af0474167817f07b215a4089811d008a0734167807918121bf4377817f0dce05e437a827309260b1c16482cb0c722efc18a8123093e083c187411d8576047416786f50dce0424345411d85760474065804500f230240ae8bb716220a6c0ea8b9f02b6055a0aec29f03b62cda022c0791812057402282bb023a032c0b58bb705362e7c0ad81f30212055e073804102ad07ce02282bb00f230240b58bb705362e7c0ad811d01960b3c0f9416b808a05aa0f9c17f050504760f981fd187901160ae83d90cf60b3c0bf879502ba0f6416786f502fe0b741658581058e15a41648639024601e46048a870dde14540bc811d175e2eb45b184210926032c5df8045091e2e7c0ac830f176a2cec106822f24f2270208ec5150a2e0b3c37a817f05ba0b2c88882c90c720a5c16f828700f2302454385150d92087c6308c5b18be123c1568a07023a25aa16fc2cf0dea05fc16e82cb02ba49e41ec42dd859e05fc0c7c2730225057616786f502fe06ac165818f02b90a1e37386f508661a3a0aec2cf043e01e460482bb0d922a1c28885130a0a2da409a815d053a0a1c59d8bad173200ac31c865304d209ec2b88bb505fa2e8c5c9847517ad0aee15d8bb705422d8a15dc29d053e2e3a0c7c2cf0dea05fc0d582cb031e01e460486e70a22144c53e827303e61a243e2924b05760a7c14b8cb9187a324463e8c65070e032c8ec857b0aca056c2d8827d05fa1414664862b17c61aac2d4822121090aee13981f300f2302453e8bad176e2e645d1829b019647642398b9f02b20bbc17e85b116762e4c3ad8bb48507039c01c811484e70b3c03c8c09207e124c2e68b9905062e7a133c3a5164d08ce06d810e844f08842c9421f843e089c5b8829716e5089e14e82a3187d087e5ce8b6305322e7a0ecc5150a2e07620fec29f173107ce1448285176d07662bf83aa8307060c59883b318e106765d7829d1705066e0b68b31077232aa0c4cb3705262c6a0c1c3bd075e2c8a0b6c3bd076a2cb20abc421162204ee1d98ba28137026c63683b3165902e61e883b702de2cc204fc5af0a2a145c6388c6907a629d45914097812e28ca04dc3ad07722c8a04bca3509c628da03ec5130a2a129423184c5170101e60b6807d00f204340ab83d90356303409d81f1017101e60b6807d02ae0f640d58c0d17d2075c05c81f300fa055c1ec81ab0dea05fc165818317d2026c04b85110a2601e41c484df0df21bbc37390f316d22e342c683e10c9e174c04f86d3053a0a1c1688fb1067e09ec5cc4183813601e4288851313122ad42728ab682df2e34644416d82ae1b9c37a868f02da01f40ab83d9181a074c5cb416d85da02e20abc07d0cf605b40ab80b902fe017c08a416d8cfa01f20abc07d0cfa026c03c86e70a22144c04f90a11f620b5c5f440b9813601e42888513017104ee0d586c503b22c4205cc96914161394504409b80fa02e42b8809b08e229ea08fcc251852106461040b98742026e03e8a87017231bc2438479170232cc0848b2f013603161e58c0c817301f45438571017248dc5c040b980fa2a1c573894480fb1b9c37784df012e1b3403e83f707d62d0204bc079012e02e45bc40978a22144c062809709c2139c4d840978a26144406289ad09da26aa03ec0790a22144c03e80970276047c0ab816d018a13bc2ee8b0282db144428984371355055e27084e709d226c42ee89ae823f047c27485110a26145c4cc84ef15d104ee03e80970a22144c28b813b09d213bc21c8ae8827701f404b80790872047e28885130a2e266c2708998812f055c08f8a7d0276122404b413b971e32c4243813a82af11bc2368cb102770fec63e411f997232a424283fb18dd01f62e3807909be1bbc37385110a26145c05c8b790da21774189807d023e268c4cb89a1134a12f425f843b0bda12c47d8833f131a0d7428b89970bda14444d1843b0e0e14544cf817f0a0e1bd430891a30fda195c3bd898905f20b7c8e2411f8dde1b9c26f807901722de436883130bba171c28885130a2e047c272818915c20dc457a85ed22562c4c7d8411f8b8e01e405c8b790dde1b9c26f86d10a22177457c85e70a262bcc04f851715c617b425b8313023e44cc7d892150a22297c505819b09e62eb208fc07901722de428885dd15f2027c2c7811f0a2e1444571807901722de42ee8af90bda179c52f86ef0dce137c36883130b8e144c8ad8fb10a221b9c37a868905d2282c0cd8b96823f145c288843915c501f603c80b900fa2de205cc0790a22144c05c8a27134502e62888513070901f603c8ca5013e04ec26f86ef03061b9c36885e100fa047c2078399017104ee5d382a905262dec3d48c24823f14542888aef0a2e2b8c03c89a308062d4c09d839d000a) (q (ReplayFast.packedGroup 6 0x2bc178816083c341b40edc3f72585076618b924483af0d9c078807c83ab029403e41bb9b6e0a546c341b5836a10f421c8431140106d650c84370862280a028c56725390136028804d00f9053609d814d00f906ce0d981b51bfa12146ed41b588da11bc6f141b3959e38120c4c0b301e20b9487b807d063a03d40c4812100e604ca07cc363057e0af40c7807300f9035e22485df225d014e33480f9102e035c01282f3025a01f2001c00300a506a600181b2834f000c0ff419d800641c20cdc0030b69063e00183768313000c160418580063a6a0c1c003255d03d600180f482ff000c22e417980062e12034c00300d105b6001863a82d7000c319415d800635fa0abc0031b7104ee0018bde8273000c83c413780061a4208fc0030c79047600191fc81c3000c17040d18006034206fc0032339031e00190e8818b000c34140c3800607e205cc00320dd027e00186288107000c063408180061bfa03ec003030901e60f08e5a80cb2f2c08940458006014c1d3400380ca10d40418079008a019404180030a2e32341d683c102123222022c04516d101e622a8c0c808b020c01980650006011428a85130a2e0eb41e183c114ea3224606867b1922122c83b8bb90f3a308439c846324f6321a032cbfd00f2055c0c48065172e2d141168c1080f301e404f85170a2a000c53a8083008a1b9c37a8b69181a00cc1d8810d0d122a1c6438475018603840b5406580ca020c03c8b7f013e000c086867b1962122c2b08033189601140bf86f5223a32a45ad8c290592020439b823505622f0203cc07d013d019604180b9013e01f433d815700ca0114390807918120fa45d340658312020c02280c50e422cec0418cbd00c903160c4808316ba2e2c6648065237a41da032c08300ca00bc03f40b9813e01f433d8c150106122c5b4409f980a020c1d7809f181a0f1c041409f8106000c03c8c090a2e323464280b903122d441ff8c8f013e0e0a05cc083072204dc23380de813f000c28b8c8d008a1e743a890831749026e02481eb2291020e03c8c0917e2101c04f8b4080fb04240014029827208a40d440058a7a14d42d1400396320014001808303b600a4167804500f2302437385110dea144c34490f30f8a29f4925811d0ac6069c3a687eb00fa192c32686ab0a0a056c05c8c6918b2026c357855281730ecc3a1407d894618b41d98c86800b01f405c811f247a01e46048005080219ec60680c502da31b2002c11f247a036c33d80c5000a2d3a08fc003059e43ca03ec4a700f9020e00182cf02fe08cc5888b63010630343e2924b02762e92041cb110b1e01e460480db000a2cec20383cb1745000e5cb807d03062c64041800281bf2a1c64340838d0a0312001c07d03061ed458c815d00fa060c001817917e1000e03c8c0900062d3c342811f07f230345a883b716a9000e0018c790d0a047c60683bf191d000e0148045210608b43a790c30e5e063c09a80830006037a0c7c04500f230242888513031e1a141f683f9181a141435583d10db6169c64a418f80f23024288851309760114841874b0fce157c11386db179a169c5b78c6a82bb01e4604815d031e1004596418f82ba01e46048407031e30340c483cb18d9063e03c8c09080e063c3e283b317e9062603c8401181105b61e88b2282bb01e4604840717e20f1458c407d80fa301205ccb3100f230240ae8c0d01720f2c65583f918e105760ae87c5013e066c644407d80f230240c4807d02da2c8c60683f9079a2cb20b6c15d0f8a027c0b68b2680fb0e441d7807c826f24dc09b8c7d171e119c53e8cb8826f24dc23f8469026e2dd20c7c40118d9062603c8c0907a60ef41e78c0d00fa1f142ba418382fe08cc58e8b7103061f149258c45076631020c1c079181230340028b4b080e0f2c620417980f21014604416f8ba218920aec7c5030601f4644415780f20ffc604404582ba01140858b9702ae0aa45b4415782de305208fc5150a2e1cfc29887e2813f01e41fc8c0880fb027c60687c5164e0f24634404582f201e4604817f008a04440ad80db031e01f408f81570196056407380090312145428b83c904cd06265a78c6903b200120abc18f008a05bc0ab81891731047e0bc80791812056c06d81570082101c07380cb169230843e2800480fb05e403c8c0902fe0114088815b031e01f40b781570a2a145c1cd818307da01041fc80e7019630f461684ff023e11a456f418983120f2460f418f808a05e40ab8079181230c40c78b8302b6032c0ac80e716b20024020800503b2060c644404582ba041c5b4807d02de145c262818f033a3234022848f19220aa45d2404582de01f4262846b0a2a1444577851715be05e4189815d008a01e421b8e0f05d62b420cec16f0369063e0b78cc105522eba04fc3c7013d05be0c7816f02f201e460486c90926057433f81570ae2194c31c893d1861063e0c7815d0cfe33d40b7c15d0cfe063c606816f2466027a0b7c18f181a057433f83910b5e0f1c0b7417982ba05e45cb8bed05461e9a0bcc17902ba055c03c8c09033a2c7c5888b1b05462c3c065815903762c320cec19d03aa05740ab80791812075c0f9800516d2042c618917716b107ce0bc815d054619fc63041d782f2057433f8bae83ab06741e98c0c833b05e40c7c67d02b905e660a8bed054a2e5a03ec44d150e) (ReplayFast.packedGroup 6 0xc1c00485d1058218741749123183a165430b861b0ace086c05d92a100b2075496e80a120ca00841ac83b905e20e121dcc05d002e21c421b8860870b17441af849905ee0204320863f01b10d561b2807c86430f041da8f1685831774004c4490012188a156c00f07c21b3a110c03d0275085602c812103c7083c1aa412b80ea04ac1f24077842a01cc19f40098892165400480770bf22eec02780bc80df113c19040098012112486f821b03c601dc8578e2b01d60ee41d68cd1245e088a004c1e300de0ab4110800907e201dc2148cfb078a3c9203bc4492565002610d844921be0ab4961807721ba0024646822100de166c67d83c520ae088a03bd0dd00261c548f58076855b01bc11082ad1e6a0ee467d42ada45e3cd41d68f24844301bc2248f4080df112486f81e300ba0b04037871520d60882037c44921be0ab40f1806f07090ab6160844921be078c02e92c30802088686e801300123234110859b04360ab46739057078a3b32200d0dd0026112486f81e3070b017410d82ad01d50b0611083850e2a086c0f184490c4a437c85782c119ce0ee407543858e2a086c0f18449245e189486f90af058203ac1d6822286db07547234083827a0094041811280ef065c2ca8077074619741334325870a0ed41e08e5e83e732d47304191832207cc4c583251329078e224821b2246356c1ca871521be078c312433b8ce21c540cb873504ce027c2e08b34845b27744e989cb13be08fc4ec422b9686303c1168b9484533c4467583cb1e0d088e92d8f24842301cc10b8215025217ec1b641f3862e0cc44c74191865e0cec1918ac281bf2fbc58b83cb181501de10982110a7646ea02ec05d20c6017c0c88409089249fa02ec05d0c3a064402f84090b2e0ddc0f9405d81be07a488585970b3a064402f805d04363b5c39a807725861124111927d0455088e7858ceb07723c2486e8009078a415c78340df8322017c02e800f03ee07bc2ce859704461874204861b0c2e037c89682290586174412e4229a4ba33c2111c05f03ee165c0f7819100ba1124111822907e24b0c02a822b8456334471583b91c5908ae1158cfb1e820ee479a42298356009c0f942239e1633ac11183c51e0d088e1f892c300aa0ee4784419383aa4192036c19300d908765e2821d172905c68fa81710452088c70b43f387e608a471a83cd1c610fce6b983cd1add0eae7a783c31e3d0d1e10d9183068d07962e785d903ca0fca1cac7ff1c4e358c1168f1284870bb40fb405d8436017412192150849090e38a85a11c36447c1ca405da236090c1d592150b42086c02e844904b24a7c2fb85b320e617741a88359047a048c38d4243843611248918243253d0eae2d09062872b024c2004347978a47dc5a142df879a3c8a12ec2c904ba1b8c379904e845f0d1c16f829f1be9052e1178d7d0792052a12ec3ab0591063e0398ca280170da40c7800b0026006c31a83948153085c12e8581015110c687a8df30861115621881ee84ef01cc10b4123824609dc179444f807a045a156c6ad0a660ab2226c2f705e602f218fc08f01160c7a21cc5610aca49b474844318b020572212c09309710e8637986e50d150e1673283ad1ce10c3609e830c810f02bc01b8121010e0e820c2c38503090e268f683892306028403e430586be1a1a006c305099a003214bc0cf052d06c60d88e7d200239d2210c181016d1006224862306ee46e42ee825906b20b6c0f8871d08010966370825885b70b6c0fb441b80060ea220cc04d03851006063815c87e70eac04043ef80060e921f6c48703650fa60d9848b1d890f8e3308665024508be6df822f1c8a3a2a1efc71b06b10f662648b6a8763034487043018602054c1aa43ab8cce198c09143a1827a01f21cec6bf01010e462df8080871719bc33c808087130c041c3c07308ad0e16180807c87071b04361808086ef060405e4373817a060493e437186be1a221aec0ff00f90d6e641815e869716247f442c38356009c08f82c30336048a186c12900f9067637586e10d11037e00780a507e617ec87391b901be3bd20c9c5fb17b600dc1b68369001e3bd40ce81290326033c11a830d0dc2189a1a3c2df1b190d1630d85670b721604091811f21ee08d21a0c35f01850806080807c80db00dc02486ad00da14ec100821083b7076c646433f820601f2100c00f004a072c094827104010cf60658024859727344f981d113ed004622485db0ba20d04008426f859609ba18ac5ed155d0c0e14e82a11c710be62a1827a85df49847a042e9830202ea170c6e30de6189216fc29d054239fa16ec2410602091a165c2a91dc90b067678f34857f27144db89bd138208fc4d942bd8dee1ba434542bb89823c020b7c5f502dd0ab68f6821523d614ec95985a2854b28d421b8a2c852f047c13e4295995e309c5d4814516f90a3e21c8437160d0a3621c899a85170a2c21c8aaa85172a6c21e8a98850f134c2df83e4850729a452c8a2514e608fc52042739ea2480c6b78f371e9a38c47a9802d2115099e1b28147010109967188daf05223bc2119cd4d04820d4c18180810d9a0d941a9422f9b7e0aa41488f7e844f089c14e82851b79089e6e482911ebd087e05d8c1d01b20bca107c12d041b04a401241ff946a12b451841fd9ff641620fcc127071507ce93e8cf083d70164090807d0142)))) (q (q (ReplayFast.packedGroup 6 0x271438a800b18ba26f408f8437073e32847cc40c38016030c02f81f680d7449431380f900d5030e2248009001606f400889bb024631d40614137865a2722091c70f0c4e188c2fb841306c21b1c007411fa1ba32348af40e9816601f2005c449001501b61f1808080170bb407480f900160b9431a400b81d203e4005870f258e031a005c0e90016188c0d58027023e439c05280bd017601b41808200823f03a407c82e50385002e074871d01f2002c0f381e905b61f048dc814922f903e60d58027009246e4026400ba3321c740748195018e0d2c87385fb014a449407c800a818f06ac0138e472292096406340e9860e1124074811f22160b3c0088009231e0b9417689c5136e26cc4dd870b031626f411f843713820e7c1cd916b0f661e44127411f8e1e4532074c307059e00440048715231e0bb44e289b5139226ec0c592290f1e1f540748c5d12c226f421b8c3281d31c5416782ed001200444e489bb136a0cb422480c30b3605bc2ca884d2216024c38d9065017e016c08381210846048c1a840c3801200448c789c50e2a189c2fc89bd03c637aa054c0db04dd01de693804d03aa071a00bc1ab004e46e41b64011839a005c0548595002217ec30c8e46802300440e68017015216546938077022a030c87380a5067602da061c0a90b2a005c0e6907e8153004403c8077839a005c17284490151005e00882030022046c00b859b00221a1494480770c32364c81d928480ef004400b86852512165438a8449017e189493e840901d1005e0ef8011839a0164008870f023e005c0ca922d03c2026c2c0863521ce07940c48624802f004438780170df605a200fd25f05d1005e08f85950b362c4c3d1910b00221c3c02d80590012005c37685f51cda185c30c922f055a03dc342867b00ee007c8468503069e048c0b24017823e16542cd8b130f46463c88580110e1e016c02c8009002e007c17d83410186027c05c85cf0cba4b6415d922f05c21b3c0598083026e061403e80750b8904de07d829703fe2f0c1d78d7c802f047c2ca859b1626004433981370186003c00b834e823f004438781cd023e078459c413d86be0b0208fcf0300221c3c0868b390bea17dc10781628023073400881e1245a016c02c8715043e165404d86351a4e439c0ea81570b820842064c2ff04f500468858009231e1e8c58980110bf239b41cf82830192186491780f7094e1a1433d83b9035a0a9421b8a4714a20b5c7d440f787ca0c8479783ad1e3d032678182cf021a058c919849c80231124008401f8282220c09f88868023087c38a862501ee01ec20480110dee1bc40138067172a041c0e7865a80231e8c004918f22161c5462e821f0b2a01641d3839f050605bc31280f70816022c0498409015e166c589805b028e003c008826707ea04f417b816b023e05b403e80c9003e0ee471d82a4803f0734167810d003e431c4bd8a1d21363ad207bc7150c4a087c2ca859b05d2448c60e80bb014205bc0a3800f00220e141c9816b01ed051e2cd8b130e2a051c1a8823d04cd087e38a8b38843b01340e3414786a20d6400b8146842b0d6408e8350841f09ac1f041ad947a29cc5108a5f146a06b43248ea8838b3be41d68efa81531c540ca81c521ce17ec86f8e3f224a413c13380a883c712bc4df405386ce014a0edc0d108c1064e09482f683230e3c1ac416786ca0592038c36b03c500de6578b7d09060a5200fca2114aa17cc5398a4d144227145328a3d148a1c140d68776801300242ee80710012064c30e801f081233c40048193003e18741bb857f24f9007e0c98071003e466400780af02ce076c10e80930116064402c8025806e0c3401241db80e20024204861d003e3c1c78581db075a3c220edc00903b601c20c9c44900e20024204927f00e2007c8cc800f001200dc05a825902ce10240c980930116064481a830f009608320c9c0710012059c204801f1daa02d478583c31e0d059e03880b5003e002410d8c2f00da442a038d11b0012007c0b885b9068e003c10d81670ace01c20b3c4490326002400f81710b720d1c10d91ad224630740b383f280ef419403b41938012007c0b885b9068e003c10d85db032601c630d8617068a099c0384193803e3c4410d8171001216e42248c1d22463c2c1a383cd1e1a059e0c9833e810b021417b4165841e0cfa01cc00f02ca059c01c836a825f482c4b441258646260a060c317065e2602042c12f025a1aa200fc307003d017606088648043448c10f401f801217748c78021062600242e3805d04360d641a8823d002e007c349887110ee2174436818b0555008600485db0ba2177422487150042086c04282e306e208545948093228a049210ac0210012174404287150bb60dc417185dd0436016c10a812586a2433c13440858012176c2e88715089244942ee821b06b20d44092808506be0434080842d060a0e24867408580121774224821b01090b8e38a8449224a00242e885dd043641941ef41fd83fa3d52160c689021a2cca03cc0792409021604280be83fb33dc1df8f30837307f416081b91f9a0edc7f242c1a5320ed417141e18bf63a0a010c009043618742b3861b0c2e008405f8409012617742e881e106ae099c8c08cf08043086c01082c101262c4c1ac426786be099a1f2cf2b1e360ebc79e43b99c5a3a7c0e78efc8043) (q (ReplayFast.packedGroup 6 0x40bc69c40198436006401181ed0ace4a74083810d000a19f41728ce501ee02d4059802b028e0ab40544023803204347998019021a0064011821101bd008e06f801900b60404083804b0bce02d405992db00a6175c1ff83eb088231fc8c0853d0b0e082c15990d105d619e41a9802317d60212029c01925b6017c08380b5005602cc02d804b043633941f5844118fe460429e820b015242ac13d92c500a5037e12c80de841b00ac05441d586a60d9411441c1838209941e381d484170d94105820d0f7108e62c1925681bf3cf41278f1a80a32fbc63b8b16803300640288685058501460288019a41a33d433f80df05d6041408584b30bce0b440ba8c8323f208e411d840b00310b465bb83ee80a30bb4028412f943604ba161d28705860f2467740ad815a300a161cced077a3c5a114c07d083a0202056cbef07922c5a00cc019045102ae91180ab015a0e9214bc297227e3d142368f1e85772a4c64b8aa08033006401182bb018d0a8e0ba815e849b0bcc05b411f85460b0c08f83c707a6346a08fc2c31fb60f2469940238046261c126811e80470934011898685870f3c1e083cd1a4105460a8807c825f04bc505406d81e61284371806c85772754321830b061218fc695427d94160adc4fa406d8dd61bcc0364253a08e09f4076811081ab035426841a992c625ac4b681a112c9021603e80d1010a0202069c0d304f90056178810e8027331c9458fd3077e3fba001c1a90026005400142058586081412941a78d7e069a09bc2bb136a04dc4dd42cd938a0adc4dd42c79b563bbc5e78f4285873e541738d0685770aec4fd832913c10aee19b833113ad0ad64dd924513890a2615a829f0512334a15acd05050a3382156c01104f9045e020813a822b26ec4db89b5066a26e2037d0b5022e02dc08a80ed0c4242d405b800f011601ba155c9e513ea0b444ed42a98552284c2558a0a855312b42578a0684df0e54137834e854b27144e389bd12c22c944df41338c0604ca151d019054634dc1e18d1c85470f441e28fe484ff336c1df8e70826702b413140038266000a026c04d229105ce008827e803300640b98a92852f40dc14b847d08190a5e81b841f08a507a614b81e915ae0c9c56041a983520ea214bc1e906660c6456442959a2e398a125ce671fda0a4c7b4414995262a3c5528aa1130a093434b84f1029106ee12581ba835342fc0d441b382aa01f20bcc6f70dd21a1a0a9c15300f9033e13f8a2902f100460678010835b1bdc374868e818f031c0d9848903590a4635d8d4c851b1bdc3748688833715b40cd86bb0bd10a0e4eb82b713bd09d60248c8a81a7034c067835504f5099e1338e251b460aa4782426f9ab60bf41ca426d8bce0904123834324c9096612c83aa84d738946d182911dd105ae514816a846316ec1c84033941a10f4505402b805600cc0178d3e81b308c406c42678606360c14f8db484c3206422f8034847b08f471a425f952e2a8421d8aa2848b29d492b85ff0489097635f820e84b3096416f8f1a84b30f04127c3c71e7d014e0298199199508f66d982a91eb505161b3865f033502a67cb8145006b02a4228402d806a00b2117c70d0da10036006841483e707cc0ee91f2843f14ec29985a2836b020496292d6806310d40da402d805a00c46a04145828a1c841cb8e3924e2388a108c04b084d083e37586e10d0d080620883d9082d07fe4ce828d135d07d677c8da308ea3bfa0f9ce291c5e11d46c141e9931a269c18d899083cf1ef40e484831ead079615a8260805735940158da683c7133c265840e83c3479417a4049a45a012491580a504bd07566d98e3505223bca014c2a300510746007836e839b25d4060c329018105a60b48be68193190406441c786d207520e2c009193507066d38e2905223bb20a2cf271dda38a40a28da6837b08bc7d54123838a3bf2005c1f31cf5002600480950015030e00782f102bd002e224800922ca112406181bd2246002c170812306ce0b342c08c1d00ed06f622481bc837f09040c38218837b00240cc800b0e2a030c31286230b3609b413a825a835b11c41f68fe0830f090417e8246830b0c7405e417395ae0ce44c8416f858e0d220b6cf931f3e0ecc687401181a601f2005c00b012a0022005c0110012002c061824681af2fbc1d78c4280171124061800b245e482400480d7235e08d488587150b3641b43128c8d01ee19ec120926516d60bf4264831082d3009c0e78b948287281c4fe89e5047e273a06dc0db02860d720b2c00f05e5055e429885705a221720a4c1870e0a45e20a3cc0317de0ebc5f9412380be0042011c0231519047e0b992ce81f301cc10c40e193ee27cc4f1823f1399031e76283e9220e06ca008c4490021030e2ef800880171124005406b849a259a02ad2d7048100468cb800880174594004c0110892002c004805f1be603c48a380bd017e028401e844d0196047c12e40118892002c004805f0e2a168403581f48013004400480c30022002400581bd13761c2c02a40c3a31e271202ac0c301e20d9c004800b037a00444dd818b109a1c543d190f7018e110c4de8055073e27040e889b321ce02940df81d5031202dc07090f4818f03e406385fb0382423c82782c281870044004800b037a26ec06189b705a226d208fc5d105c24582061c4490012004406185a1231e) (ReplayFast.packedGroup 6 0x67414692a9067e01c4084810d094e02141634051857e16445388a57147e288c11f8a668007001c0018103096606040ba82d1015e0294015805f00b6002405490350ce2087c8328d5b02e241141c1842a800700ac05d807b096a12cc00381090206043402f8009000648bc33d800500ce0ec403488190092066400882f68093099c0e482c91541000e01580bb0966001c06080030a82495c81a4003800e042401580bb00f60304033810300d22c4c25a84b3021a017c02d8059094e00240b3818505ee05fc07a828705123c0c0288819206a19dc11c8049034e000a060cb13021a016c02c84092466101c81d819d051a022c95485330a720cfc0388167042e3b5a055c1951e062132028c03300a102a602190571ab614cc8324097863a076a015c0070212040c086805f094e0024015922f0cf6001490384b3096a025c21a80a906ca2d9c5f78c13091609ea054c26701660ec440c8a2e812f017c9038009000a48bc05980b5086a08ac13383b11032025c12a87a303120dfc2b38d5a812f276c53681ec8057001c05984350206043402f805b00b212cc25a8b13015202ac0ca922d02ce0c74143817f017a2c4c25a843502120434253827b005607cc0fa402b8cbe12d4084810d24660fe4105802b04ce025a05ec9bb137e27144e089b91386062c30f40ab8166129c781884d137626fc4b089c502ce3af2054c007162602d4081822b01d202a40ca812d050e06241a7817081531104003805f1626043478187a300b602d4081822b01d200f42598a750452055c08180b5045603a458984b5096602cc21a810900be129c096831d02fe01440d08819015205141ff85050d920e52054c051132603049224051941627d40ec89ec807b0fec82b8d5b072a14cc0c74007815212cc25a8051017a0ddc85191b9225a028405180a705a2001c8b8803d049e43dc0478419023633c40a1924b080e005c0fe896109de2712047c45503ed001e05e80a72372428c1bb8b13096a12cc2538009059e042c17682e50cfe1a1420c81df01d6005c0034051815602a41fe84b3011e03fc22092ab016201440a6408f81c202ac0c6808f015102ae070818d015202c421a8b13096a01ec253800900f202ac4dd89bf12c2271c4e2818b0e1239dc27787cf0d3a18244dc836501b6213418f40ab81520ff4259920d01560adc29d86ad0806088c93483cb1eb10386070818d81520ff421a8b13096a12cc25382cf02160bb4172867f0d0a06340ef904d0451063613e8261050503ae39682cc800f0b6c1308006802f02f405390a30012102481d85310a6645cc00b837320ca077c01880ea828b3c840c6913e81c307bc0d58027015202c48a38221063d02a600480b71906327405180a5014e12d458980a901c2163c3428005043e4524087906502361e8c1529047032205c2070c0a9096a02dc05380a309660e9405280bf086a327425380e1021e01e4906923d07f20f9c1fd9237033a4aa40fe853509b604ba070cb13059e0b940e181df01c102a625a8b13016e029c05280a3017e10d464e8c830842129c00482ed021e451c121858f249619c4340859903de072c87b80cb019e392c1c086a50462051404f841504de02a426f82452321023e004808b011e0c7c6c583da85bb10e47f842db94ee09f2164c43d15450b0650c89f9221a25c2122c3130582091487c8a4f148e2c944bb41a1942625bc4f48a1513e213a40d042c7824a28bc51a8973221a28aa0aec041246e093c29890f702b90b168b9918a858325f45268a71062a295213dd09b0489050e0a18a0a848b297c9228a48822b1a347818ff7038209ea024c04906f202d4057807b048a0b041fb80671dae3c0c008811485130a1c5ff424b85420a241d9824a858302d492b82450a820df215bc44107450a7e16282c90b12391a113c19924020bca102c2270719004e1028cd7053e004a0f8c1f1032a0932099d1bf04c604cc8f742ad8842320c168427f832a3c0c1338852808f1364023402384fe008a149c2eb041e4aa41a9427f856e0b1c1de82c08047008c13f82ad1d0d09fe13f829319fe0efc7b641cd8daa28dc0e6902920561abc7e342c79a0634f2160ce7520160a4c7b842b787760f4c13f8cfd052634b2156c2931ef50a9e746903105263e02150cf6f1ce60a4c803429b830e0be40df40e185320adc070429993a2284c4f4905114010a3e0ef89b484ff09fc1e983bb19b1067e0138b9517ca2d9c0cf8c0a850f017c91590ed0092071c29d8276804b02bc034802483270a3c502412d825a064a142c36507f60b74074427b93ae44dc4ef400793be275c94b800684f3337469d82931a01077679f8e2d03ba3bf20f4c1e91e1509961ff83eb09ad096672c8f65050a3e1a11dc09b0475079684081e484af02446cf422b868e08aa054c5bd015101d603a8286849f066419e4233816a08ca012c365004904f6386813c831306243d140179a4e005a11dd2470861053601e814c845312749064211801e0dd2005c3250015082e38682c083db2614549832f0575079e04290471c75073651b897309e228d20e4c2c71e35051e5178a2b146a20244b94125839a2a340928a2a8153095c8324085810a02a46da82991e2902a614d82a11b49021677b8f05054e368a029c01104f1012e0f381c91ea612247a6402b9e8e36c423b8f568047))) (q (ReplayFast.packedGroup 6 0x1c949927700120bb407e8019058a0314123801d027601f403a800c803b028402a4011800633d2003d28f00070074001809521760ba40018095003a00440038009017e448c60e80bb02122ddc050802b096612d458982d1005a011c034803300921e8c781867b009a0b1404f81e310310136566812305aa2adc55c843b1565012658980bb014202fc02d9123032a48ac024825a8067077402683b8805b48bc1cc8f030a62391a015c003012a007405d80a10132448c60e8b77017e004400384a7001212cc25a8b1305a200b4018803303fe2b348b98399008e01a40c98333005500b60018095003a448c60e8b7709660b4458984b50176028405f810900b6004400384a70012015c023806900d621dc2a08539103a21c442e8f830b4600b2035c003003a001c0088095017e016c8918c1d16ee02ec0508057096a011c03484b316260424004825b009208b40de82050cee05ac95f8269037d01a627b913080af12d4259810924660e6402181bd0a6606fc87b822c80930a7c138822724e9011e8d485e704da1042019c00903f6472c018402d843637940d8829d03461d343bc82d9055e08b200ec0470212040c02d8059162612d425984350022001c00184a70012110400e836906ce1ba41b28079005a001433d81690092179c246814308b62062016c36506ce0da422080b5086a129c004816900920dec14686f7245a1bec2208a750b1a0d941b38369016602d421a84a7001200b402485e709ee0da4042402d888200b42f383ff07ae01ac0978639045a0d4c12c402d816602d40428b651a99007602384b3088202cc05a81090206016c02c8b13096a10d400880070006129c004807d005a00748408167063a05fc02b922f000a087c33d8681006604ac20a850500d2062412040698012001431a92c50dda15f4140821106262064034826b0575015e25980470166040c001801d21020c740bf805b00b2001c0b3802d016a042458984b50022030402b80f521ee02740f04057a102110405a8b1304ea08245b580570b8e179c1ff8f0321da4784063826700d2052202bc0db082900760038009003a0f7400e80070012087c0028047020602cc03e80b500b601640018167063a03e412080338bce41141eb90bf013d00760168011003a011c059805b00b2001c0b380bd008e001c0168011011d00b60238103016601f4220805b00b212cc0088007000600240198005043e0ec403d9081063a04ac01680f503c20bdc8229240805b011c02d8059000e02cc001908102ce092433d8009000a48bc2c780b50212015c58984b5096610d410d84a70c6a4b140f290450aa2105406784df1b36068414a928d005a069428e87470fa21d4c3cf81b707a901ee25980470166001c0048033000a0ec433d922f0882042425a801104761e8c40c81428067110458984b5096610d400384a7001201ec007908100ba21c4189803280f7011c059805b00b20044003816700f6032c13a86d701ea43dc04ec09d0825032e03d80470166040c18e805b00b2001c0b38441016a2c4c25a8011000608245b580c101960ffc06dc505048e1b242b9813c819f282c4fa896913ca39bc4ed40cb882a179c11b806b025e3c3a060d23307f60fe40ce92a925c501ee25980470166040c18e817f00b60164003816700fa04640848b13096a000c03d80bda1ee1e8c8a7853d02e501ee22080b3016a10d4253800902860684946807900f6137c0d4851d0f9e08b434e90bd04a20cac4f5407b8286031c33b816b00e209a40424079888202d41fc807a808f12d42598011000e000c04a8c9d2526320c05b8421055a028402390f70f46117c026821d00f214ec0df85e707fe099409781fc808f000c0038095084202f400884412526320c64e84b3055a043c05b80a10146030458984b50012011c1ff811b084208b49068009000a19ec338868103ce090416281b4808f046c116920d000a19ec872904703ce01c4023812f049605b2060c4b509660fec1fc83e7247a010491b924b02ba01e40ce92a9049e14d43d184db025e08b415082a7077e09e205ed29319061062047d22b1e0502168d784150482059c932407b801248cc1fd828507320904299917301f203a437b86e90de21b3411940718bce09b420a4049828601ac02440698ade0b5c1698ab080930a64019d28d0582491438382ca8023000c0868011232d00ae0ff8acd00660b048868a131402126c4f440118cfe0b9434284b50966041408680070006025493b9293190602dc21082ad08320284906810d07f6077c14d8b0b0459001e02f800305da451c003817b0146043c05380a5030205d400481f703de023c340859921ee032c06790391c960f5c0c34007962a000e00184b50056001c084810d00be002400881750302029405380490b1e19ec02682a504ce0a2c1dc4049800e017c00880a5020612cc0c0817505a2029c00184b500560434024914f0a620e6481a40498f463c0c15f4011800e017c004807107ba00ac05d80070206042403d8071245e019c03484b300be002400283b10cf612d408682f7002220640244071805602ec03d8b13000612d425980070212040c086805f00b6016400480ab02ce01c40338069030a0bdc07a82871e06271c4e2843d017901c6003805b00b2017c08680030156059c01580bb162612d42049233080e) (q (ReplayFast.packedGroup 6 0x37a008c00b0202041c086805f00b6016400180b5016603a40e8811d0366049c09081f90a720e6400882b9018e0172008c003069a42e438882970449002e0018093017e002c001801101ca038c00992370a720932009c0130006004407180e5003202dc001800902ea028405180a5014e42d417980c30c0a0ae412e838a8033004c001801101c6039407f80170006002405b824d014a029c72985390a9618140d386528027000c00880e301ca004c05b824d014e150402740138032004c001801101c6039412681950332077c01188528033000c00880e301ca07c2009c0030022038c072810b187202dc17981f1032a4604781801310a5005e0ad816502a10046947800306b600442598003020a443c001815505a20fe49064011a2e202da005c0930005001e06480d880070024001800700221ba40138c030a56006400b805f245e006c15e8569253a0e7c15480d7039e002a00dc019002e00449178007020e007a00cc003002206b400b80030022001c08381792466007a00bc00706ee004600880190012017c001800707ba00149178017014e011c8f180f6802f48bc00b40198022006c92580110036001c0018813017e088405390dd17a5005e64680f68023004400b80030032000c00380de803348cc3464017802e0044080805f000e000c00e8249014a071c0a0812d05ca00640dc83990a6214cc2b890ed02c609dc13140198492050408081c7025a02940038003003210bc86a80d5258204ca00ec011002e017c080810700b60164003800300121c5c17282eb01be0e6402185310a6a14e42b8820f02c6008405783f1080e0094069801d20c20a4c117803504be07a2010c0090176029c054804f073e014411e828b1e7d007667284070095005e0038095183a0b9400180070e2e004402f8017012a42ec1cc8531229e15c402d80430202041c02c800916ee01f41d380a1073e0a6c01a822d05164a5200bc095002d006663f853114ea31fc8c0853b0a7a025c0364017800e0b9460e8011000e42ec00480190202041c02d8b7700fa028414d8241235e08040104011803a0bb40088007000602fc08f803f2076101c04585310a7215c4292844b022e24cc0ba80a5014e013c10e801700460a3a00dc007000644b40884011a32e001e0018009000e0d9c0be80270022006c017805f016a0014115802902262f9c0b49273136e0ac45f24029805e02d4003800906d200441b1805f16860d9400d821f04262f14031922f17de2e542b2810716ce0d3c0148bea805f006c00180072476492c056401b8022001c001801b00be02d40d68c0b004e041c5b3822b172a074c4df896101ba26d200dc003000e300c58b83d318150046001800718061bdc004801b0022017c015867d0ad24a748ea8169088e0aa2015d22f17de017c004821f016a086c1b286e90dee0da434581070032019c12082dd005e0864030807f0e621e7467283968037000c00381ad0022016c00180070036415c2b881788037004405a800702fa1bec0c086e90dee0da41b1800300120064123817903aa1b240384011800e0254210400780060024015805b00be02d40598033245e00141ee804723c60ec400d80070cd619d42b4918b0102066c002813b001a00441ca8297007625e2003c02b006602cc00380030742017c004800507ba011c903922f00b604ec7248235258a0102023c0f3012e4b2a00dc02b00be00cc00d80090cd615a48c5867501020014329800d0521006e015805f001200cc1cf80b30006001c077805b07ba020c00d9207000a48bc1d082f501361e8c020c3b10276431c133803d94f22a4c4ed813f151500ce01580b300b6001c001803301e60102019c02b25b600ac02d8003000e00cc01e40418276044a01ec0031e6500b602f805b01de42040164033a0ae15c4346402d8106081c13a402b800e0076001806e802310cc35e80b8801b001433585690cea10cc8c5839c800f000c0068007245e15ac1fe9237251d001e0068003000e016c05a80b3020e04041cc83fb00fa111c1fc85350a7215c40968011007a05cc14981bb145e28d425781cc8023000c003800d073214e408080b300fa04b42b883f907f60a4c6a64007801a00441fe80070082007405b83fd014a02a200ec00d086a00441fe8441088e001c17582cf000648dc298923d0082045c4998147009e008a008c00d000600440ba81172195004600682ed0006004405080a3014e4544058804101ce093c1fd9237247a033422383f907ce14c49608077009e077c01182a904e5004604a80b6801b0bb40018009001a004405a80b3020e0404074802b05d60014724867d01a600d467288cd145e04b41a7801c80570bac176800d002202d4059810101d2041c001802b001e04b400e8e4900a60a1c0e081251b0226d2015c05900060d3c096813102523ccc2a0854b08c24b041d4401d872a0e1c0b84011888e000c176800d00220024175802b210e0014129867d059e10d400e921d02960ec48638a9d145e2a8425681ec8057028c05390dd0585007611080b6801b0bb400180090436006400680b50166041c08091af00fa04b400e80050cfa025c0b990c7041900760068009003202d48d780b3020201f4120807305ee034400192c125b63cca006c003001a02c4044808d0442112c90e90cb0a82106c161400d8022) (ReplayFast.packedGroup 5 0x2400180070002002c007800d020e042460181ad0ad2001494e8433073e1c440b482a8801f001c000800f020e042415e400f800e108400580030002038c00386f10dd20d8c04881590c421b44101813717d5002e001809300be002a000c00702ee000c21180030126001c0be83630002000c0bb81610302140c10a4001800e05f400081111806044c0078bb3246619f45f7819f09022d9a007c00702fa044402f83670436300c0c0800902f248bc002802b17de034c1e080368003000c0498003000e05dc0b0800d021a017c253831302fa06041b18001042a0ba40b4822b0a0210d415a40018006001c006810d00be0d9c1b18135043610fc007923317de019c259867b02d235645d0800117362d845d584750555003e10d800d021a017c001843f2086001c0bb81610dd20d9c37b8369026a00241748169219a0fe41ff806705ba12cc34480010286001422d8294801b000c049800b8842001e001809300160024007800d07ba004402c8013000e02ec001817b01420bc4089400780060024007800b07ba0044090805b020e0404172815f02c201f40e38b7705e60b1464680c5073e001a009c0030012003c00583dd0022048402d810d0206042419f84b30ce207ac0e38b77054608ec05082f302de0b14003809e801b003c005800300120f740028011245e02cc0908b1301d204e419f87b903ae04040af83b1046a002400683a1218e099c962803c80230024005800f07ba004405b80030142028c178915080230024005800f07ba1a1400180b7193a02840518014801f017c00180b70142028c00782f105da451a007c05f016e327400581af0d0a45c2005c0030126002c02d805900060044007810901f6038c00b803903d6053c2a0853916ee01141cc81b8801f002c00983990a62017c0018539024201dc821853300b6010c9198011001e002405d90cd038a3c0c96280a1008a00c400c81bd05de26d2009c011224602ec005800f0226029c96a90348023002c02c80030166004409c8183029e00e2008c00b0022000c1cc83f90a722f2c0f5401180160164001805b03a20c4c0598435001e017c008801b02420acc19f80e903ae137c076868d0d92478458990ed0025006e0cb854b015609fc2228d5a8023002c02c800300b6074418980b3086a003c02f92d10022044c03280ed01e2137c016922b002733e408a401180060d3400580b300be040c19f81b3024214e42a586531e420172007c00b0006040400880af010e054c00740118006002c08680111b76041c02f805b0176307405080a502c2004c1cc9233080a14c429980191c92008200cc25722a9004e0058011021a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23925 : (runProg 6 (evenMask 217) (s23925,get4 s23925 0) p23925).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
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
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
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
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h36 h72 h76 h82 h88 h90 h100 h102 h106 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u79 (R u76 (R u72 Z789 72) 76) 79)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s23925 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3861,Z7787,(R u1 Z4 1)⟩,⟨Z1046,Z5288,Z1046,Z1046⟩,⟨(R u102 Z1965 102),(R (R Z6380 u24 24) u88 88),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u127 Z2850 127),Z7164,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R Z4260 u90 90),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1287,(R Z5490 u106 106),Z1287,Z1287⟩,⟨Z2151,Z6572,Z2151,Z2151⟩,⟨(R u124 Z3114 124),(R Z7278 u82 82),(R u124 Z3114 124),(R u124 Z3114 124)⟩⟩,⟨⟨(R u76 Z599 76),Z4498,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1481,Z5859,Z1481,Z1481⟩,⟨Z2390,Z6814,Z2390,Z2390⟩,⟨(R u63 Z3266 63),(R (R Z7507 u24 24) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z5103 u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1659,Z6148,Z1659,Z1659⟩,⟨(R u113 Z2624 113),Z7029,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3594,Z7627,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4126,Z7839,(R u65 Z31 65)⟩,⟨Z1083,Z5323,Z1083,Z1083⟩,⟨Z2001,Z6416,Z2001,Z2001⟩,⟨(R Z2907 u88 88),(R Z7197 u82 82),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),(R Z4314 u90 90),(R u79 (R u72 Z328 72) 79),(R u79 (R u72 Z328 72) 79)⟩,⟨Z1304,(R (R Z5568 u90 90) u106 106),Z1304,Z1304⟩,⟨Z2238,Z6624,Z2238,Z2238⟩,⟨(R u127 Z3154 127),(R (R Z7315 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4544,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1507,Z5990,Z1507,Z1507⟩,⟨Z2478,Z6845,Z2478,Z2478⟩,⟨Z3320,(R (R Z7527 u24 24) u88 88),Z3320,Z3320⟩⟩,⟨⟨Z882,(R Z5173 u106 106),Z882,Z882⟩,⟨Z1783,(R Z6194 u82 82),Z1783,Z1783⟩,⟨(R u124 Z2691 124),(R (R Z7082 u24 24) u88 88),(R u124 Z2691 124),(R u124 Z2691 124)⟩,⟨Z3656,Z7657,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4174,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1125 u82 82) u88 88),Z5351,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R u102 (R u72 Z2060 72) 102),Z6456,(R u102 (R u72 Z2060 72) 102),(R u102 (R u72 Z2060 72) 102)⟩,⟨(R u113 Z2956 113),(R Z7218 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4372 u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1381,(R Z5656 u106 106),Z1381,Z1381⟩,⟨Z2312,Z6688,Z2312,Z2312⟩,⟨Z3212,Z7361,Z3212,Z3212⟩⟩,⟨⟨Z692,(R Z4660 u106 106),Z692,Z692⟩,⟨Z1534,Z6044,Z1534,Z1534⟩,⟨(R u113 Z2533 113),Z6891,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3460,(R (R Z7550 u24 24) u88 88),Z3460,Z3460⟩⟩,⟨⟨Z961,Z5202,Z961,Z961⟩,⟨(R u36 Z1829 36),Z6268,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u113 Z2744 113),Z7104,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3719,Z7710,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z194,Z4222,Z194,Z194⟩,⟨(R Z1180 u88 88),(R Z5402 u106 106),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2134 u106 106),Z6516,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3056 127),(R Z7250 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z483 u12 12),Z4426,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u76 Z1428 76),(R Z5818 u106 106),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2349,(R Z6763 u82 82),Z2349,Z2349⟩,⟨(R u127 Z3248 127),Z7440,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z719 u80 80),Z5057,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6102 u82 82),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2549 49),(R (R Z6947 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3536,Z7573,Z3536,Z3536⟩⟩,⟨⟨Z990,(R Z5234 u90 90),Z990,Z990⟩,⟨(R u102 Z1899 102),Z6346,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u102 Z2796 102),Z7135,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3794,Z7758,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3875,Z7794,(R u65 Z19 65)⟩,⟨Z1053,(R Z5293 u106 106),Z1053,Z1053⟩,⟨(R u102 Z1969 102),(R (R Z6388 u24 24) u88 88),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2871,Z7172,Z2871,Z2871⟩⟩,⟨⟨(R u72 Z276 72),Z4272,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1292,(R Z5510 u90 90),Z1292,Z1292⟩,⟨Z2155,Z6584,Z2155,Z2155⟩,⟨(R u124 Z3119 124),(R Z7285 u82 82),(R u124 Z3119 124),(R u124 Z3119 124)⟩⟩,⟨⟨(R u76 Z606 76),Z4510,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1494,Z5922,Z1494,Z1494⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6820,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3273 63),(R (R Z7513 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z762 15),(R Z5120 u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6162,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2635 113),(R Z7043 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3615,Z7642,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4136 u90 90),Z7844,(R u1 Z38 1)⟩,⟨Z1093,(R Z5328 u90 90),Z1093,Z1093⟩,⟨Z2015,Z6424,Z2015,Z2015⟩,⟨(R Z2911 u88 88),(R (R (R Z7205 u24 24) u82 82) u88 88),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u79 Z340 79),Z4328,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1308,(R Z5580 u90 90),Z1308,Z1308⟩,⟨Z2243,Z6632,Z2243,Z2243⟩,⟨Z3175,(R (R Z7319 u24 24) u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z656 79),Z4628,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1511,Z6000,Z1511,Z1511⟩,⟨(R Z2504 u80 80),Z6852,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3327,(R (R Z7531 u24 24) u88 88),Z3327,Z3327⟩⟩,⟨⟨Z889,Z5178,Z889,Z889⟩,⟨(R Z1815 u100 100),(R Z6206 u82 82),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2707 49),(R (R Z7086 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3668,Z7670,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4186,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1129,(R Z5366 u106 106),Z1129,Z1129⟩,⟨(R u102 (R u72 Z2072 72) 102),Z6464,(R u102 (R u72 Z2072 72) 102),(R u102 (R u72 Z2072 72) 102)⟩,⟨Z2984,(R Z7226 u82 82),Z2984,Z2984⟩⟩,⟨⟨(R u65 Z437 65),(R Z4380 u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1390,(R Z5692 u106 106),Z1390,Z1390⟩,⟨Z2326,Z6712,Z2326,Z2326⟩,⟨Z3222,(R (R Z7399 u24 24) u88 88),Z3222,Z3222⟩⟩,⟨⟨Z696,Z4676,Z696,Z696⟩,⟨Z1541,Z6052,Z1541,Z1541⟩,⟨(R u113 Z2537 113),(R Z6904 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3489,(R (R Z7554 u24 24) u88 88),Z3489,Z3489⟩⟩,⟨⟨Z967,Z5207,Z967,Z967⟩,⟨(R u36 Z1833 36),Z6298,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2768,Z7111,Z2768,Z2768⟩,⟨Z3739,Z7729,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4230,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1248,Z5407,Z1248,Z1248⟩,⟨Z2139,Z6536,Z2139,Z2139⟩,⟨(R u127 Z3063 127),(R Z7254 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z512,(R Z4444 u106 106),Z512,Z512⟩,⟨(R u124 Z1438 124),Z5828,(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨Z2355,(R (R Z6794 u24 24) u88 88),Z2355,Z2355⟩,⟨(R u127 Z3252 127),(R (R Z7489 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z5066 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6116 u24 24) u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2569 113),(R (R Z6951 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3543,Z7593,Z3543,Z3543⟩⟩,⟨⟨Z1005,Z5243,Z1005,Z1005⟩,⟨(R u102 Z1952 102),(R (R Z6356 u24 24) u88 88),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2801,Z7143,Z2801,Z2801⟩,⟨Z3817,Z7763,Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3881,Z7809,(R u65 Z23 65)⟩,⟨Z1070,Z5298,Z1070,Z1070⟩,⟨(R u102 Z1973 102),(R (R Z6396 u24 24) u88 88),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R Z2883 u24 24),(R Z7177 u82 82),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u72 Z287 72),Z4290,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1296,(R Z5531 u90 90),Z1296,Z1296⟩,⟨Z2192,Z6600,Z2192,Z2192⟩,⟨(R u124 Z3123 124),(R Z7292 u82 82),(R u124 Z3123 124),(R u124 Z3123 124)⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R Z4528 u106 106),(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨Z1499,(R Z5964 u82 82),Z1499,Z1499⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6826,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3293 127),(R (R Z7519 u24 24) u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5141 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1712,(R Z6172 u82 82),Z1712,Z1712⟩,⟨(R u36 Z2666 36),(R Z7048 u82 82),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3619,Z7647,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4144,Z7850,(R u1 Z43 1)⟩,⟨(R Z1097 u24 24),(R Z5334 u90 90),(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨Z2028,Z6432,Z2028,Z2028⟩,⟨(R u49 Z2932 49),(R (R (R Z7210 u24 24) u82 82) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u72 Z383 72),(R Z4344 u106 106),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1343,(R Z5601 u106 106),Z1343,Z1343⟩,⟨(R u124 Z2274 124),Z6652,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3198,Z7343,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z660 79),Z4640,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1515,Z6012,Z1515,Z1515⟩,⟨(R u113 Z2525 113),Z6865,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3380,(R (R Z7535 u24 24) u88 88),Z3380,Z3380⟩⟩,⟨⟨Z926,Z5189,Z926,Z926⟩,⟨(R u36 Z1821 36),(R Z6220 u82 82),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2724,(R (R Z7091 u24 24) u88 88),Z2724,Z2724⟩,⟨Z3686,Z7677,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4196,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1154 u24 24),(R Z5390 u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2086,Z6476,Z2086,Z2086⟩,⟨(R u124 Z3002 124),(R Z7236 u82 82),(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4400 u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1395,(R Z5732 u106 106),Z1395,Z1395⟩,⟨Z2339,(R (R (R Z6750 u24 24) u82 82) u88 88),Z2339,Z2339⟩,⟨Z3226,(R (R Z7404 u24 24) u88 88),Z3226,Z3226⟩⟩,⟨⟨Z704,Z4696,Z704,Z704⟩,⟨(R Z1548 u90 90),Z6068,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨Z2541,(R Z6912 u82 82),Z2541,Z2541⟩,⟨Z3496,(R (R Z7559 u24 24) u88 88),Z3496,Z3496⟩⟩,⟨⟨Z973,Z5218,Z973,Z973⟩,⟨(R u36 Z1837 36),Z6316,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u102 Z2782 102),Z7116,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3760,Z7738,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4238,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1273,Z5412,Z1273,Z1273⟩,⟨Z2143,Z6552,Z2143,Z2143⟩,⟨(R u124 Z3105 124),(R Z7260 u82 82),(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4466,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1452,(R Z5842 u106 106),Z1452,Z1452⟩,⟨Z2364,(R (R Z6799 u24 24) u88 88),Z2364,Z2364⟩,⟨(R u127 Z3256 127),(R (R Z7496 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z741 15),Z5070,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1629,Z6124,Z1629,Z1629⟩,⟨(R u113 Z2575 113),(R (R Z6955 u24 24) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3566,Z7602,Z3566,Z3566⟩⟩,⟨⟨(R (R Z1019 u82 82) u88 88),Z5254,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u102 Z1957 102),(R (R Z6364 u24 24) u88 88),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u63 Z2820 63),Z7154,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3829,Z7768,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3886,Z7824,(R u65 Z27 65)⟩,⟨Z1075,Z5307,Z1075,Z1075⟩,⟨Z1978,Z6404,Z1978,Z1978⟩,⟨Z2891,(R Z7191 u82 82),Z2891,Z2891⟩⟩,⟨⟨Z300,Z4302,Z300,Z300⟩,⟨Z1300,(R Z5562 u90 90),Z1300,Z1300⟩,⟨Z2212,Z6610,Z2212,Z2212⟩,⟨(R u63 Z3140 63),(R (R Z7307 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z618,Z4536,Z618,Z618⟩,⟨Z1503,(R (R Z5976 u24 24) u88 88),Z1503,Z1503⟩,⟨Z2467,Z6839,Z2467,Z2467⟩,⟨(R u127 (R u124 Z3297 124) 127),(R (R Z7523 u24 24) u88 88),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5167,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z6184 u82 82),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u124 Z2682 124),Z7057,(R u124 Z2682 124),(R u124 Z2682 124)⟩,⟨Z3637,Z7653,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4160,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1112,(R Z5345 u106 106),Z1112,Z1112⟩,⟨(R u36 Z2036 36),Z6442,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u113 Z2947 113),(R (R (R Z7214 u24 24) u82 82) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4356,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1366,(R Z5635 u106 106),Z1366,Z1366⟩,⟨Z2301,Z6672,Z2301,Z2301⟩,⟨Z3203,Z7351,Z3203,Z3203⟩⟩,⟨⟨Z688,(R Z4654 u106 106),Z688,Z688⟩,⟨Z1519,Z6030,Z1519,Z1519⟩,⟨(R u113 Z2529 113),Z6877,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3420,(R (R Z7543 u24 24) u88 88),Z3420,Z3420⟩⟩,⟨⟨Z941,Z5196,Z941,Z941⟩,⟨(R u36 Z1825 36),(R (R Z6238 u24 24) u88 88),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2733 113),Z7097,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3703,Z7681,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u76 (R u72 Z172 72) 76),Z4204,(R u76 (R u72 Z172 72) 76),(R u76 (R u72 Z172 72) 76)⟩,⟨Z1174,Z5396,Z1174,Z1174⟩,⟨Z2108,Z6496,Z2108,Z2108⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z7244 u82 82),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨Z455,(R Z4412 u90 90),Z455,Z455⟩,⟨(R (R Z1418 u12 12) u60 60),Z5743,(R (R Z1418 u12 12) u60 60),(R (R Z1418 u12 12) u60 60)⟩,⟨Z2344,(R Z6755 u82 82),Z2344,Z2344⟩,⟨(R u63 Z3232 63),Z7411,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z715,Z4712,Z715,Z715⟩,⟨(R Z1552 u90 90),Z6084,(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u49 Z2545 49),Z6935,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3512,(R (R Z7564 u24 24) u88 88),Z3512,Z3512⟩⟩,⟨⟨Z980,(R Z5227 u90 90),Z980,Z980⟩,⟨Z1885,Z6330,Z1885,Z1885⟩,⟨Z2790,Z7130,Z2790,Z2790⟩,⟨Z3764,Z7750,Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z244,Z4252,Z244,Z244⟩,⟨(R Z1282 u90 90),(R (R Z5424 u90 90) u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2147,Z6564,Z2147,Z2147⟩,⟨(R u124 Z3110 124),(R Z7267 u82 82),(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4486 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1470,(R Z5847 u106 106),Z1470,Z1470⟩,⟨(R u102 Z2383 102),(R (R Z6803 u24 24) u88 88),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3260 127),(R (R Z7502 u24 24) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z5081 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6138,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2598 49),Z6996,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3585,Z7623,Z3585,Z3585⟩⟩,⟨⟨Z1025,Z5265,Z1025,Z1025⟩,⟨(R u102 Z1961 102),(R (R Z6372 u24 24) u88 88),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u127 Z2840 127),Z7159,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3842,Z7778,Z3842,Z3842⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3866,Z7788,(R u1 Z12 1)⟩,⟨Z1048,Z5289,Z1048,Z1048⟩,⟨(R u102 Z1966 102),(R (R Z6382 u24 24) u88 88),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u127 Z2852 127),Z7166,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z272 u38 38),Z4262,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1289,Z5499,Z1289,Z1289⟩,⟨Z2152,Z6574,Z2152,Z2152⟩,⟨(R u124 Z3115 124),(R Z7282 u82 82),(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨(R u76 Z600 76),Z4500,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1482,Z5863,Z1482,Z1482⟩,⟨(R u102 Z2394 102),Z6815,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3267 63),(R (R Z7509 u24 24) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z755 79),(R Z5104 u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6152,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2632 113),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3595,Z7631,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4130,Z7840,(R u65 Z32 65)⟩,⟨Z1084,Z5324,Z1084,Z1084⟩,⟨Z2002,Z6418,Z2002,Z2002⟩,⟨(R Z2908 u88 88),(R (R (R Z7202 u24 24) u82 82) u88 88),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),Z4318,(R u79 (R u72 Z331 72) 79),(R u79 (R u72 Z331 72) 79)⟩,⟨Z1305,(R (R Z5569 u90 90) u106 106),Z1305,Z1305⟩,⟨Z2240,Z6626,Z2240,Z2240⟩,⟨(R u127 Z3163 127),(R (R Z7316 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4550,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1508,Z5992,Z1508,Z1508⟩,⟨Z2479,Z6847,Z2479,Z2479⟩,⟨Z3324,(R (R Z7528 u24 24) u88 88),Z3324,Z3324⟩⟩,⟨⟨Z885,(R Z5174 u106 106),Z885,Z885⟩,⟨(R Z1812 u100 100),(R Z6196 u82 82),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2696 u100 100),(R (R Z7083 u24 24) u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3661,Z7659,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z88,Z4176,Z88,Z88⟩,⟨(R Z1126 u88 88),(R Z5356 u106 106),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u72 Z2066 72),Z6458,(R u72 Z2066 72),(R u72 Z2066 72)⟩,⟨(R u113 Z2958 113),(R Z7220 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4374 u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1382,Z5662,Z1382,Z1382⟩,⟨Z2318,Z6700,Z2318,Z2318⟩,⟨Z3218,Z7375,Z3218,Z3218⟩⟩,⟨⟨Z693,(R Z4664 u106 106),Z693,Z693⟩,⟨Z1535,(R (R Z6046 u24 24) u88 88),Z1535,Z1535⟩,⟨(R u113 Z2534 113),Z6895,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3465,(R (R Z7551 u24 24) u88 88),Z3465,Z3465⟩⟩,⟨⟨Z964,Z5203,Z964,Z964⟩,⟨(R u36 Z1830 36),Z6292,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2745 113),Z7106,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3733,Z7713,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4224,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1181,Z5403,Z1181,Z1181⟩,⟨Z2135,Z6520,Z2135,Z2135⟩,⟨(R u127 Z3057 127),(R Z7251 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u76 Z486 76),Z4438,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u124 Z1429 124),(R Z5819 u106 106),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2351,(R (R Z6765 u24 24) u88 88),Z2351,Z2351⟩,⟨(R u127 Z3249 127),Z7442,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z720 u80 80),Z5060,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6104 u82 82),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2550 49),(R (R Z6948 u24 24) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3538,Z7577,Z3538,Z3538⟩⟩,⟨⟨(R Z995 u24 24),Z5236,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u102 Z1907 102),Z6348,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2797,Z7136,Z2797,Z2797⟩,⟨Z3808,Z7759,Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3878,Z7795,(R u65 Z20 65)⟩,⟨Z1057,(R Z5294 u106 106),Z1057,Z1057⟩,⟨(R u102 Z1970 102),(R (R Z6390 u24 24) u88 88),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2880,(R Z7173 u82 82),Z2880,Z2880⟩⟩,⟨⟨(R u102 (R u72 Z277 72) 102),Z4282,(R u102 (R u72 Z277 72) 102),(R u102 (R u72 Z277 72) 102)⟩,⟨Z1293,(R (R Z5514 u90 90) u106 106),Z1293,Z1293⟩,⟨Z2156,Z6588,Z2156,Z2156⟩,⟨(R u124 Z3120 124),(R Z7286 u82 82),(R u124 Z3120 124),(R u124 Z3120 124)⟩⟩,⟨⟨(R u76 Z607 76),Z4522,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1495,Z5954,Z1495,Z1495⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6822,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3274 63),(R (R Z7515 u24 24) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z768 15),Z5127,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6164,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2636 113),(R Z7044 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3616,Z7643,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4138,Z7845,(R u1 Z40 1)⟩,⟨Z1094,(R Z5329 u90 90),Z1094,Z1094⟩,⟨Z2024,Z6426,Z2024,Z2024⟩,⟨Z2912,(R (R (R Z7206 u24 24) u82 82) u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z343 79),Z4338,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1309,(R Z5581 u90 90),Z1309,Z1309⟩,⟨(R u36 Z2244 36),Z6636,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3177,Z7321,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z657 79),Z4630,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1512,Z6002,Z1512,Z1512⟩,⟨(R Z2505 u80 80),Z6853,(R Z2505 u80 80),(R Z2505 u80 80)⟩,⟨Z3372,(R (R Z7532 u24 24) u88 88),Z3372,Z3372⟩⟩,⟨⟨Z917,Z5183,Z917,Z917⟩,⟨Z1817,(R Z6210 u82 82),Z1817,Z1817⟩,⟨(R u49 Z2712 49),(R (R Z7088 u24 24) u88 88),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3680,Z7672,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4188,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1141,Z5368,Z1141,Z1141⟩,⟨(R u72 Z2076 72),Z6468,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨(R Z2987 u60 60),(R Z7227 u82 82),(R Z2987 u60 60),(R Z2987 u60 60)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4390 u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1392,Z5698,Z1392,Z1392⟩,⟨Z2327,(R Z6731 u82 82),Z2327,Z2327⟩,⟨Z3223,(R (R Z7400 u24 24) u88 88),Z3223,Z3223⟩⟩,⟨⟨Z697,Z4680,Z697,Z697⟩,⟨Z1542,Z6056,Z1542,Z1542⟩,⟨(R u113 Z2538 113),(R Z6906 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3491,(R (R Z7556 u24 24) u88 88),Z3491,Z3491⟩⟩,⟨⟨Z969,(R Z5208 u90 90),Z969,Z969⟩,⟨(R u36 Z1834 36),Z6302,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R Z2776 u38 38),Z7112,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3756,Z7734,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4232,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1259,Z5408,Z1259,Z1259⟩,⟨Z2140,Z6540,Z2140,Z2140⟩,⟨(R u124 Z3099 124),(R Z7255 u82 82),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u15 Z531 15),Z4450,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u124 (R u76 Z1439 76) 124),Z5831,(R u124 (R u76 Z1439 76) 124),(R u124 (R u76 Z1439 76) 124)⟩,⟨Z2358,(R (R Z6795 u24 24) u88 88),Z2358,Z2358⟩,⟨(R u127 Z3253 127),(R (R Z7490 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z728 15),Z5067,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1606,Z6118,Z1606,Z1606⟩,⟨(R u113 Z2570 113),(R (R Z6952 u24 24) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3553,Z7596,Z3553,Z3553⟩⟩,⟨⟨Z1006,Z5247,Z1006,Z1006⟩,⟨(R u102 Z1953 102),(R (R Z6358 u24 24) u88 88),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2806,Z7144,Z2806,Z2806⟩,⟨Z3823,Z7764,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3882,Z7812,(R u65 Z24 65)⟩,⟨Z1071,Z5299,Z1071,Z1071⟩,⟨(R u102 Z1974 102),(R (R Z6398 u24 24) u88 88),(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R Z2884 u24 24),(R Z7186 u82 82),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u102 (R u72 Z288 72) 102),Z4294,(R u102 (R u72 Z288 72) 102),(R u102 (R u72 Z288 72) 102)⟩,⟨Z1297,(R (R Z5535 u90 90) u106 106),Z1297,Z1297⟩,⟨Z2193,Z6602,Z2193,Z2193⟩,⟨Z3124,(R (R Z7293 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z4530,(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨Z1500,Z5968,Z1500,Z1500⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6828,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3294 127),(R (R Z7520 u24 24) u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5143,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1726 36),(R Z6176 u82 82),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R Z2669 u60 60),(R Z7050 u82 82),(R Z2669 u60 60),(R Z2669 u60 60)⟩,⟨Z3620,Z7648,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4146,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1098 u24 24),(R Z5335 u90 90),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z2029,Z6434,Z2029,Z2029⟩,⟨(R u113 Z2940 113),(R (R (R Z7211 u24 24) u82 82) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u72 Z386 72),Z4346,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1355,(R Z5625 u106 106),Z1355,Z1355⟩,⟨(R u124 (R u76 Z2278 76) 124),Z6656,(R u124 (R u76 Z2278 76) 124),(R u124 (R u76 Z2278 76) 124)⟩,⟨Z3200,Z7345,Z3200,Z3200⟩⟩,⟨⟨Z669,(R Z4650 u106 106),Z669,Z669⟩,⟨Z1516,Z6016,Z1516,Z1516⟩,⟨(R u113 Z2526 113),Z6866,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3412,(R (R Z7536 u24 24) u88 88),Z3412,Z3412⟩⟩,⟨⟨Z934,Z5193,Z934,Z934⟩,⟨(R u36 Z1822 36),(R Z6222 u82 82),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2727 113),(R (R Z7092 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3688,Z7678,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4198 u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1167,Z5392,Z1167,Z1167⟩,⟨Z2095,Z6480,Z2095,Z2095⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z7237 u82 82),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4404 u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1396,(R Z5733 u106 106),Z1396,Z1396⟩,⟨Z2341,(R Z6751 u82 82),Z2341,Z2341⟩,⟨Z3227,(R (R Z7406 u24 24) u88 88),Z3227,Z3227⟩⟩,⟨⟨Z705,Z4700,Z705,Z705⟩,⟨(R Z1549 u90 90),Z6072,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2542 49),(R Z6913 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3498,(R (R Z7560 u24 24) u88 88),Z3498,Z3498⟩⟩,⟨⟨Z974,(R Z5222 u90 90),Z974,Z974⟩,⟨(R u36 Z1838 36),Z6318,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u102 Z2787 102),Z7117,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3761,Z7740,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4240,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1274,Z5414,Z1274,Z1274⟩,⟨Z2144,Z6553,Z2144,Z2144⟩,⟨(R u124 Z3106 124),(R Z7261 u82 82),(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4470,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1464,(R Z5843 u106 106),Z1464,Z1464⟩,⟨Z2367,(R (R Z6800 u24 24) u88 88),Z2367,Z2367⟩,⟨(R u127 Z3257 127),(R (R Z7498 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z5074 u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1630 u24 24),Z6128,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2593 u82 82),(R (R Z6956 u24 24) u88 88),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3572,Z7604,Z3572,Z3572⟩⟩,⟨⟨(R Z1020 u82 82),Z5260,(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R u102 Z1958 102),(R (R Z6366 u24 24) u88 88),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u63 Z2826 63),Z7155,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3830,Z7771,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3942,Z7833,(R u65 Z28 65)⟩,⟨Z1076,Z5309,Z1076,Z1076⟩,⟨Z1983,Z6408,Z1983,Z1983⟩,⟨Z2896,(R Z7192 u82 82),Z2896,Z2896⟩⟩,⟨⟨(R u15 Z315 15),Z4304,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1301,(R Z5563 u90 90),Z1301,Z1301⟩,⟨Z2214,Z6612,Z2214,Z2214⟩,⟨(R u127 Z3151 127),(R (R Z7308 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4538,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1504,Z5980,Z1504,Z1504⟩,⟨Z2475,Z6841,Z2475,Z2475⟩,⟨(R u127 Z3298 127),(R (R Z7524 u24 24) u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z875,Z5168,Z875,Z875⟩,⟨Z1765,(R Z6186 u82 82),Z1765,Z1765⟩,⟨(R u124 Z2684 124),Z7058,(R u124 Z2684 124),(R u124 Z2684 124)⟩,⟨Z3639,Z7654,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4162 u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1122,Z5347,Z1122,Z1122⟩,⟨Z2038,Z6446,Z2038,Z2038⟩,⟨(R u113 Z2952 113),(R Z7215 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z4358,(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1369,(R Z5637 u106 106),Z1369,Z1369⟩,⟨Z2302,Z6676,Z2302,Z2302⟩,⟨Z3208,Z7352,Z3208,Z3208⟩⟩,⟨⟨Z689,(R Z4656 u106 106),Z689,Z689⟩,⟨Z1520,(R Z6036 u82 82),Z1520,Z1520⟩,⟨(R u113 Z2530 113),Z6880,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3452,(R (R Z7544 u24 24) u88 88),Z3452,Z3452⟩⟩,⟨⟨Z948,Z5197,Z948,Z948⟩,⟨(R u36 Z1826 36),(R (R Z6240 u24 24) u88 88),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u113 Z2738 113),Z7098,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3706,Z7693,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u76 (R u72 Z178 72) 76),Z4208,(R u76 (R u72 Z178 72) 76),(R u76 (R u72 Z178 72) 76)⟩,⟨(R Z1176 u88 88),(R Z5397 u106 106),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2130 u106 106),Z6500,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z7245 u82 82),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨Z459,(R Z4418 u90 90),Z459,Z459⟩,⟨Z1425,Z5746,Z1425,Z1425⟩,⟨Z2345,(R Z6759 u82 82),Z2345,Z2345⟩,⟨(R u63 Z3234 63),Z7412,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z716,Z4718,Z716,Z716⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6094,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2546 49),Z6936,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3517,(R (R Z7565 u24 24) u88 88),Z3517,Z3517⟩⟩,⟨⟨Z984,(R (R Z5228 u90 90) u106 106),Z984,Z984⟩,⟨(R Z1892 u38 38),Z6334,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u102 Z2791 102),Z7131,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3765,Z7751,Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z247,Z4254,Z247,Z247⟩,⟨(R Z1283 u90 90),(R Z5436 u106 106),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2148,Z6566,Z2148,Z2148⟩,⟨(R u124 Z3111 124),(R Z7273 u82 82),(R u124 Z3111 124),(R u124 Z3111 124)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4488 u106 106),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1471,(R Z5849 u106 106),Z1471,Z1471⟩,⟨Z2384,(R (R Z6804 u24 24) u88 88),Z2384,Z2384⟩,⟨(R u127 Z3261 127),(R (R Z7503 u24 24) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z751 79),Z5083,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1655 u80 80),Z6140,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2610 49),Z6999,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3589,Z7624,Z3589,Z3589⟩⟩,⟨⟨Z1031,Z5267,Z1031,Z1031⟩,⟨(R u102 Z1962 102),(R (R Z6374 u24 24) u88 88),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u127 Z2841 127),Z7161,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3847,Z7779,Z3847,Z3847⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3873,Z7790,(R u1 Z15 1)⟩,⟨Z1051,Z5291,Z1051,Z1051⟩,⟨(R u102 Z1967 102),(R (R Z6384 u24 24) u88 88),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2855,Z7169,Z2855,Z2855⟩⟩,⟨⟨(R (R Z273 u8 8) u38 38),Z4266,(R (R Z273 u8 8) u38 38),(R (R Z273 u8 8) u38 38)⟩,⟨Z1290,Z5502,Z1290,Z1290⟩,⟨Z2153,Z6576,Z2153,Z2153⟩,⟨(R u124 Z3117 124),(R Z7283 u82 82),(R u124 Z3117 124),(R u124 Z3117 124)⟩⟩,⟨⟨(R u76 Z601 76),Z4502,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1483,Z5865,Z1483,Z1483⟩,⟨(R Z2397 u106 106),Z6817,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3268 63),(R (R Z7511 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R (R u79 Z757 79) u80 80),(R (R Z5108 u90 90) u106 106),(R (R u79 Z757 79) u80 80),(R (R u79 Z757 79) u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6156,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2633 113),(R Z7040 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3613,Z7638,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4132,Z7841,(R u65 Z34 65)⟩,⟨Z1085,Z5326,Z1085,Z1085⟩,⟨Z2003,Z6420,Z2003,Z2003⟩,⟨(R Z2909 u88 88),(R (R (R Z7203 u24 24) u82 82) u88 88),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),Z4322,(R u79 (R u72 Z334 72) 79),(R u79 (R u72 Z334 72) 79)⟩,⟨Z1306,(R (R Z5571 u90 90) u106 106),Z1306,Z1306⟩,⟨Z2241,Z6628,Z2241,Z2241⟩,⟨(R u127 Z3165 127),(R (R Z7317 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4552,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1509,Z5994,Z1509,Z1509⟩,⟨(R Z2502 u80 80),Z6849,(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3325,(R (R Z7529 u24 24) u88 88),Z3325,Z3325⟩⟩,⟨⟨Z887,(R Z5175 u106 106),Z887,Z887⟩,⟨(R Z1813 u100 100),(R Z6200 u82 82),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2700,(R (R Z7084 u24 24) u88 88),Z2700,Z2700⟩,⟨Z3665,Z7662,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4178,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1127 u82 82),Z5359,(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨(R u102 Z2070 102),Z6460,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2961,(R Z7222 u82 82),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z426 1),(R Z4376 u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1388,(R Z5688 u106 106),Z1388,Z1388⟩,⟨Z2319,Z6703,Z2319,Z2319⟩,⟨Z3220,Z7387,Z3220,Z3220⟩⟩,⟨⟨Z694,(R Z4669 u106 106),Z694,Z694⟩,⟨Z1536,(R (R Z6048 u24 24) u88 88),Z1536,Z1536⟩,⟨(R u113 Z2535 113),(R Z6901 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3467,(R (R Z7552 u24 24) u88 88),Z3467,Z3467⟩⟩,⟨⟨Z965,Z5204,Z965,Z965⟩,⟨(R u36 Z1831 36),(R (R Z6294 u24 24) u88 88),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2750,Z7108,Z2750,Z2750⟩,⟨Z3735,Z7716,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4226 u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1235,Z5404,Z1235,Z1235⟩,⟨Z2137,Z6532,Z2137,Z2137⟩,⟨(R u127 Z3061 127),(R Z7252 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u76 Z496 76),Z4440,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u124 (R u76 Z1430 76) 124),(R Z5820 u106 106),(R u124 (R u76 Z1430 76) 124),(R u124 (R u76 Z1430 76) 124)⟩,⟨Z2352,Z6768,Z2352,Z2352⟩,⟨(R u127 Z3250 127),Z7451,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z721 u80 80),Z5061,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6110,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2551 49),(R (R Z6949 u24 24) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3539,Z7584,Z3539,Z3539⟩⟩,⟨⟨(R Z996 u24 24),(R Z5240 u106 106),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z1923,(R (R Z6350 u24 24) u88 88),Z1923,Z1923⟩,⟨(R u102 Z2798 102),Z7138,(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3810,Z7760,Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3879,Z7798,(R u65 Z21 65)⟩,⟨Z1058,(R Z5295 u106 106),Z1058,Z1058⟩,⟨(R u102 Z1971 102),(R (R Z6392 u24 24) u88 88),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R Z2881 u24 24),(R (R (R Z7174 u24 24) u82 82) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u72 Z285 72),(R Z4286 u106 106),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1294,(R Z5521 u90 90),Z1294,Z1294⟩,⟨Z2162,Z6594,Z2162,Z2162⟩,⟨(R u124 Z3121 124),(R Z7287 u82 82),(R u124 Z3121 124),(R u124 Z3121 124)⟩⟩,⟨⟨(R u76 Z611 76),Z4524,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1496,Z5956,Z1496,Z1496⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6823,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 (R u124 Z3291 124) 127),(R (R Z7517 u24 24) u88 88),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5131 u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6166,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2645,(R Z7046 u82 82),Z2645,Z2645⟩,⟨Z3617,Z7645,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4140,Z7846,(R u1 Z41 1)⟩,⟨Z1095,(R Z5332 u90 90),Z1095,Z1095⟩,⟨Z2025,Z6428,Z2025,Z2025⟩,⟨(R u49 Z2920 49),(R (R (R Z7208 u24 24) u82 82) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z346 79),Z4340,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1311,(R Z5583 u90 90),Z1311,Z1311⟩,⟨(R u36 Z2247 36),Z6638,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3194,Z7331,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z658 79),Z4634,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1513,Z6004,Z1513,Z1513⟩,⟨(R u49 Z2510 49),Z6855,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3375,(R (R Z7533 u24 24) u88 88),Z3375,Z3375⟩⟩,⟨⟨Z922,Z5186,Z922,Z922⟩,⟨(R u36 Z1819 36),(R Z6212 u82 82),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u49 Z2718 49),(R (R Z7089 u24 24) u88 88),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3683,Z7673,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4190,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1142,Z5369,Z1142,Z1142⟩,⟨Z2083,Z6472,Z2083,Z2083⟩,⟨(R Z2989 u60 60),(R Z7231 u82 82),(R Z2989 u60 60),(R Z2989 u60 60)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4394 u90 90) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1393,Z5728,Z1393,Z1393⟩,⟨Z2331,Z6735,Z2331,Z2331⟩,⟨Z3224,(R (R Z7401 u24 24) u88 88),Z3224,Z3224⟩⟩,⟨⟨Z702,Z4684,Z702,Z702⟩,⟨Z1546,Z6062,Z1546,Z1546⟩,⟨(R u113 Z2539 113),(R Z6907 u82 82),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3493,(R (R Z7557 u24 24) u88 88),Z3493,Z3493⟩⟩,⟨⟨Z970,Z5211,Z970,Z970⟩,⟨(R u36 Z1835 36),Z6312,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R Z2778 u38 38),Z7113,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3758,Z7736,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4234,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1260,Z5409,Z1260,Z1260⟩,⟨Z2141,Z6544,Z2141,Z2141⟩,⟨(R u124 Z3100 124),(R Z7256 u82 82),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4454,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u124 (R u76 Z1440 76) 124),(R Z5838 u106 106),(R u124 (R u76 Z1440 76) 124),(R u124 (R u76 Z1440 76) 124)⟩,⟨Z2360,(R (R Z6796 u24 24) u88 88),Z2360,Z2360⟩,⟨(R u127 Z3254 127),(R (R Z7491 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z731 15),Z5068,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1627 u24 24),Z6120,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2572 113),(R (R Z6953 u24 24) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3560,Z7600,Z3560,Z3560⟩⟩,⟨⟨Z1016,(R Z5251 u106 106),Z1016,Z1016⟩,⟨(R u102 Z1955 102),(R (R Z6360 u24 24) u88 88),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u63 Z2814 63),Z7147,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3826,Z7765,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3884,Z7819,(R u65 Z25 65)⟩,⟨Z1072,Z5303,Z1072,Z1072⟩,⟨(R u102 Z1975 102),(R (R Z6400 u24 24) u88 88),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R Z2885 u24 24),(R Z7187 u82 82),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u102 (R u72 Z289 72) 102),Z4298,(R u102 (R u72 Z289 72) 102),(R u102 (R u72 Z289 72) 102)⟩,⟨Z1298,(R Z5541 u90 90),Z1298,Z1298⟩,⟨Z2197,Z6604,Z2197,Z2197⟩,⟨(R u63 Z3127 63),Z7296,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4532,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨Z1501,Z5970,Z1501,Z1501⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6835,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 (R u124 Z3295 124) 127),(R (R Z7521 u24 24) u88 88),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5147,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z1727 36),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R u124 Z2678 124),(R Z7052 u82 82),(R u124 Z2678 124),(R u124 Z2678 124)⟩,⟨Z3632,Z7649,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4148,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1110,(R Z5336 u90 90),Z1110,Z1110⟩,⟨Z2030,Z6436,Z2030,Z2030⟩,⟨(R u113 Z2943 113),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u72 Z392 72),Z4350,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1356,(R Z5633 u106 106),Z1356,Z1356⟩,⟨(R u124 (R u76 Z2287 76) 124),Z6660,(R u124 (R u76 Z2287 76) 124),(R u124 (R u76 Z2287 76) 124)⟩,⟨Z3201,Z7349,Z3201,Z3201⟩⟩,⟨⟨Z671,(R Z4652 u106 106),Z671,Z671⟩,⟨Z1517,Z6024,Z1517,Z1517⟩,⟨(R u113 Z2527 113),Z6870,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3417,(R (R Z7537 u24 24) u88 88),Z3417,Z3417⟩⟩,⟨⟨Z935,(R Z5194 u90 90),Z935,Z935⟩,⟨(R u36 Z1823 36),(R Z6228 u82 82),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u113 Z2731 113),(R (R Z7094 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3697,Z7679,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4200 u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1168,Z5393,Z1168,Z1168⟩,⟨Z2096,Z6486,Z2096,Z2096⟩,⟨Z3018,(R Z7238 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z450 65),(R Z4406 u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1399,(R Z5734 u106 106),Z1399,Z1399⟩,⟨Z2342,(R Z6753 u82 82),Z2342,Z2342⟩,⟨Z3228,(R (R Z7408 u24 24) u88 88),Z3228,Z3228⟩⟩,⟨⟨Z707,Z4706,Z707,Z707⟩,⟨Z1550,Z6076,Z1550,Z1550⟩,⟨(R u49 Z2543 49),Z6917,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3508,(R (R Z7561 u24 24) u88 88),Z3508,Z3508⟩⟩,⟨⟨Z978,(R Z5223 u90 90),Z978,Z978⟩,⟨(R u36 Z1843 36),Z6320,(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨Z2788,Z7123,Z2788,Z2788⟩,⟨Z3762,Z7744,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4244,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1277,(R Z5419 u90 90),Z1277,Z1277⟩,⟨Z2145,Z6556,Z2145,Z2145⟩,⟨(R u124 Z3108 124),(R Z7262 u82 82),(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨(R u79 Z550 79),Z4472,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1465,(R Z5844 u106 106),Z1465,Z1465⟩,⟨(R u102 Z2376 102),(R (R Z6801 u24 24) u88 88),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3258 127),(R (R Z7500 u24 24) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z748 79),Z5076,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1631 u24 24),Z6132,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2594,(R (R Z6957 u24 24) u88 88),Z2594,Z2594⟩,⟨Z3575,Z7607,Z3575,Z3575⟩⟩,⟨⟨(R Z1021 u88 88),(R Z5261 u106 106),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u102 Z1959 102),(R (R Z6368 u24 24) u88 88),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 Z2834 127),Z7157,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3831,Z7772,Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4122,Z7834,(R u65 Z29 65)⟩,⟨Z1081,(R Z5320 u106 106),Z1081,Z1081⟩,⟨Z1990,Z6410,Z1990,Z1990⟩,⟨Z2897,(R Z7193 u82 82),Z2897,Z2897⟩⟩,⟨⟨(R u15 Z318 15),Z4310,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1302,(R (R Z5566 u90 90) u106 106),Z1302,Z1302⟩,⟨Z2236,Z6616,Z2236,Z2236⟩,⟨(R u127 Z3152 127),(R (R Z7309 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4540,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1505,Z5984,Z1505,Z1505⟩,⟨Z2476,Z6843,Z2476,Z2476⟩,⟨(R u127 Z3299 127),(R (R Z7525 u24 24) u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z878,Z5169,Z878,Z878⟩,⟨(R u36 Z1770 36),(R Z6188 u82 82),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2686,Z7062,Z2686,Z2686⟩,⟨Z3641,Z7655,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4164 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1123 u82 82) u88 88),Z5348,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R u36 Z2047 36),Z6448,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u113 Z2953 113),(R Z7216 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z4360,(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1375,Z5643,Z1375,Z1375⟩,⟨Z2303,Z6682,Z2303,Z2303⟩,⟨Z3209,Z7356,Z3209,Z3209⟩⟩,⟨⟨Z690,(R Z4657 u106 106),Z690,Z690⟩,⟨Z1529,Z6040,Z1529,Z1529⟩,⟨(R u113 Z2531 113),Z6882,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3456,(R (R Z7547 u24 24) u88 88),Z3456,Z3456⟩⟩,⟨⟨Z951,Z5200,Z951,Z951⟩,⟨(R u36 Z1827 36),Z6248,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u113 Z2739 113),Z7100,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3708,Z7701,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z4210,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R Z1177 u88 88),(R Z5398 u106 106),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2131 u106 106),Z6504,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 (R u124 Z3050 124) 127),(R Z7247 u82 82),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨Z478,(R Z4420 u90 90),Z478,Z478⟩,⟨(R u76 Z1426 76),Z5747,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2347,(R Z6760 u82 82),Z2347,Z2347⟩,⟨(R u63 Z3238 63),Z7423,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z717,Z4720,Z717,Z717⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6096,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2547 49),Z6939,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3524,Z7567,Z3524,Z3524⟩⟩,⟨⟨Z985,(R Z5229 u90 90),Z985,Z985⟩,⟨(R Z1894 u38 38),Z6336,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u102 Z2793 102),Z7132,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3773,Z7754,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z4256,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R Z1285 u90 90),(R Z5447 u106 106),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2149,Z6568,Z2149,Z2149⟩,⟨(R u124 Z3112 124),(R Z7275 u82 82),(R u124 Z3112 124),(R u124 Z3112 124)⟩⟩,⟨⟨(R u76 Z594 76),Z4490,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1478,Z5853,Z1478,Z1478⟩,⟨(R u102 Z2388 102),Z6809,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3262 127),(R (R Z7505 u24 24) u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z752 79),Z5084,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6142,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2621 113),Z7004,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3591,Z7625,Z3591,Z3591⟩⟩,⟨⟨Z1032,(R Z5285 u106 106),Z1032,Z1032⟩,⟨(R u102 Z1963 102),(R (R Z6376 u24 24) u88 88),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u127 Z2847 127),Z7162,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3848,Z7782,Z3848,Z3848⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3874,Z7793,(R u1 Z18 1)⟩,⟨Z1052,(R Z5292 u106 106),Z1052,Z1052⟩,⟨(R u102 Z1968 102),(R (R Z6386 u24 24) u88 88),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2859,Z7171,Z2859,Z2859⟩⟩,⟨⟨(R u72 Z275 72),Z4270,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1291,(R Z5509 u90 90),Z1291,Z1291⟩,⟨Z2154,Z6580,Z2154,Z2154⟩,⟨(R u124 Z3118 124),(R Z7284 u82 82),(R u124 Z3118 124),(R u124 Z3118 124)⟩⟩,⟨⟨(R u76 Z605 76),Z4504,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1490,Z5870,Z1490,Z1490⟩,⟨Z2401,Z6819,Z2401,Z2401⟩,⟨(R u63 Z3272 63),(R (R Z7512 u24 24) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z761 15),(R Z5114 u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6158,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2634 113),(R Z7042 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3614,Z7639,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z35,(R Z4134 u90 90),Z7843,Z35⟩,⟨Z1086,(R Z5327 u90 90),Z1086,Z1086⟩,⟨Z2009,Z6422,Z2009,Z2009⟩,⟨(R Z2910 u88 88),(R (R (R Z7204 u24 24) u82 82) u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u79 (R u72 Z335 72) 79),Z4326,(R u79 (R u72 Z335 72) 79),(R u79 (R u72 Z335 72) 79)⟩,⟨Z1307,(R Z5577 u90 90),Z1307,Z1307⟩,⟨Z2242,Z6630,Z2242,Z2242⟩,⟨(R u127 Z3166 127),(R (R Z7318 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4624 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1510,Z5996,Z1510,Z1510⟩,⟨(R Z2503 u80 80),Z6851,(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3326,(R (R Z7530 u24 24) u88 88),Z3326,Z3326⟩⟩,⟨⟨Z888,(R Z5177 u106 106),Z888,Z888⟩,⟨(R Z1814 u100 100),(R Z6204 u82 82),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2706 49),(R (R Z7085 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3666,Z7668,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4180,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1128 u82 82) u88 88),Z5365,(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨(R u102 (R u72 Z2071 72) 102),Z6462,(R u102 (R u72 Z2071 72) 102),(R u102 (R u72 Z2071 72) 102)⟩,⟨Z2965,(R Z7224 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z434 65),(R Z4378 u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1389,(R Z5689 u106 106),Z1389,Z1389⟩,⟨Z2321,Z6710,Z2321,Z2321⟩,⟨Z3221,Z7393,Z3221,Z3221⟩⟩,⟨⟨Z695,(R Z4672 u106 106),Z695,Z695⟩,⟨Z1540,Z6050,Z1540,Z1540⟩,⟨(R u113 Z2536 113),(R (R (R Z6903 u24 24) u82 82) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3488,(R (R Z7553 u24 24) u88 88),Z3488,Z3488⟩⟩,⟨⟨Z966,Z5205,Z966,Z966⟩,⟨(R u36 Z1832 36),(R (R Z6296 u24 24) u88 88),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2753,Z7109,Z2753,Z2753⟩,⟨Z3738,Z7723,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4228 u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1236,Z5405,Z1236,Z1236⟩,⟨Z2138,Z6534,Z2138,Z2138⟩,⟨(R u127 Z3062 127),(R Z7253 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4442 u106 106),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u76 Z1437 76),(R Z5822 u106 106),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2354,(R (R Z6779 u24 24) u88 88),Z2354,Z2354⟩,⟨(R u127 Z3251 127),Z7481,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z723 u80 80),Z5062,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6114 u24 24) u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2568 113),(R (R Z6950 u24 24) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3540,Z7587,Z3540,Z3540⟩⟩,⟨⟨Z1004,Z5241,Z1004,Z1004⟩,⟨(R u102 Z1951 102),(R (R Z6354 u24 24) u88 88),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u102 Z2799 102),Z7140,(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3813,Z7762,Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3880,Z7799,(R u65 Z22 65)⟩,⟨Z1064,(R Z5297 u106 106),Z1064,Z1064⟩,⟨(R u102 Z1972 102),(R (R Z6394 u24 24) u88 88),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R Z2882 u24 24),(R Z7175 u82 82),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u102 (R u72 Z286 72) 102),(R Z4288 u106 106),(R u102 (R u72 Z286 72) 102),(R u102 (R u72 Z286 72) 102)⟩,⟨Z1295,(R (R Z5525 u90 90) u106 106),Z1295,Z1295⟩,⟨Z2191,Z6596,Z2191,Z2191⟩,⟨(R u124 Z3122 124),(R Z7291 u82 82),(R u124 Z3122 124),(R u124 Z3122 124)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R Z4526 u106 106),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨Z1497,Z5960,Z1497,Z1497⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6825,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3292 127),(R (R Z7518 u24 24) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5137,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6168,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2647,(R Z7047 u82 82),Z2647,Z2647⟩,⟨Z3618,Z7646,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4142,Z7847,(R u1 Z42 1)⟩,⟨Z1096,(R (R Z5333 u90 90) u106 106),Z1096,Z1096⟩,⟨Z2027,Z6430,Z2027,Z2027⟩,⟨(R u49 Z2921 49),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u72 Z380 72),(R Z4342 u106 106),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1341,(R Z5591 u106 106),Z1341,Z1341⟩,⟨(R u36 Z2253 36),Z6650,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3195,Z7332,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z659 79),Z4636,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1514,Z6008,Z1514,Z1514⟩,⟨(R u49 Z2524 49),Z6864,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3378,(R (R Z7534 u24 24) u88 88),Z3378,Z3378⟩⟩,⟨⟨Z925,Z5187,Z925,Z925⟩,⟨(R u36 Z1820 36),(R Z6216 u82 82),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u49 Z2719 49),(R (R Z7090 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3684,Z7675,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4192,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1153 u24 24),Z5370,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2084,Z6474,Z2084,Z2084⟩,⟨(R u124 Z2992 124),(R Z7233 u82 82),(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4396 u90 90) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1394,Z5729,Z1394,Z1394⟩,⟨Z2338,Z6747,Z2338,Z2338⟩,⟨Z3225,(R (R Z7402 u24 24) u88 88),Z3225,Z3225⟩⟩,⟨⟨Z703,Z4694,Z703,Z703⟩,⟨(R Z1547 u90 90),Z6064,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u113 Z2540 113),(R Z6910 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3495,(R (R Z7558 u24 24) u88 88),Z3495,Z3495⟩⟩,⟨⟨Z972,(R Z5215 u106 106),Z972,Z972⟩,⟨(R u36 Z1836 36),Z6314,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2781,Z7115,Z2781,Z2781⟩,⟨Z3759,Z7737,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4236,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1261,Z5411,Z1261,Z1261⟩,⟨Z2142,Z6548,Z2142,Z2142⟩,⟨(R u124 Z3101 124),(R Z7258 u82 82),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4456,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1447,(R Z5839 u106 106),Z1447,Z1447⟩,⟨Z2361,(R (R Z6797 u24 24) u88 88),Z2361,Z2361⟩,⟨(R u127 Z3255 127),(R (R Z7494 u24 24) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z732 15),Z5069,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1628 u24 24),Z6122,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2573 113),(R (R Z6954 u24 24) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3561,Z7601,Z3561,Z3561⟩⟩,⟨⟨(R (R Z1017 u82 82) u88 88),Z5252,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u102 Z1956 102),(R (R Z6362 u24 24) u88 88),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u63 Z2815 63),Z7152,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3827,Z7767,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3885,Z7823,(R u65 Z26 65)⟩,⟨Z1074,Z5306,Z1074,Z1074⟩,⟨(R u102 Z1976 102),Z6402,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2886,(R (R (R Z7188 u24 24) u82 82) u88 88),Z2886,Z2886⟩⟩,⟨⟨(R u102 Z293 102),Z4300,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1299,(R (R Z5559 u90 90) u106 106),Z1299,Z1299⟩,⟨Z2203,Z6608,Z2203,Z2203⟩,⟨(R u63 Z3128 63),Z7305,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z4534,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨Z1502,(R (R Z5974 u24 24) u88 88),Z1502,Z1502⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6836,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 (R u124 Z3296 124) 127),(R (R Z7522 u24 24) u88 88),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5165 u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1737 u38 38),(R (R (R Z6180 u24 24) u82 82) u88 88),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2680,(R (R Z7054 u24 24) u88 88),Z2680,Z2680⟩,⟨Z3635,Z7651,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4158,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1111,(R Z5339 u90 90),Z1111,Z1111⟩,⟨(R u36 Z2035 36),Z6438,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u113 Z2946 113),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4354,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1364,(R Z5634 u106 106),Z1364,Z1364⟩,⟨Z2300,Z6668,Z2300,Z2300⟩,⟨Z3202,Z7350,Z3202,Z3202⟩⟩,⟨⟨Z686,(R Z4653 u106 106),Z686,Z686⟩,⟨Z1518,Z6028,Z1518,Z1518⟩,⟨(R u113 Z2528 113),Z6875,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3418,(R (R Z7541 u24 24) u88 88),Z3418,Z3418⟩⟩,⟨⟨Z940,Z5195,Z940,Z940⟩,⟨(R u36 Z1824 36),(R Z6232 u82 82),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2732 113),Z7096,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3701,Z7680,Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z141,Z4202,Z141,Z141⟩,⟨Z1171,Z5394,Z1171,Z1171⟩,⟨Z2102,Z6492,Z2102,Z2102⟩,⟨(R u63 Z3037 63),(R Z7243 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4408 u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1405,(R Z5737 u106 106),Z1405,Z1405⟩,⟨Z2343,(R Z6754 u82 82),Z2343,Z2343⟩,⟨Z3229,(R (R Z7409 u24 24) u88 88),Z3229,Z3229⟩⟩,⟨⟨Z714,Z4708,Z714,Z714⟩,⟨(R Z1551 u90 90),Z6080,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u49 Z2544 49),(R (R Z6932 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3510,(R (R Z7563 u24 24) u88 88),Z3510,Z3510⟩⟩,⟨⟨Z979,(R Z5224 u90 90),Z979,Z979⟩,⟨Z1871,Z6326,Z1871,Z1871⟩,⟨(R u102 Z2789 102),Z7127,(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3763,Z7749,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4250,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1280,(R Z5420 u90 90),Z1280,Z1280⟩,⟨Z2146,Z6558,Z2146,Z2146⟩,⟨(R u124 Z3109 124),(R Z7264 u82 82),(R u124 Z3109 124),(R u124 Z3109 124)⟩⟩,⟨⟨(R u79 Z555 79),Z4482,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1468,(R Z5846 u106 106),Z1468,Z1468⟩,⟨(R u102 Z2382 102),(R (R Z6802 u24 24) u88 88),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3259 127),(R (R Z7501 u24 24) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z749 79),Z5077,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1645,Z6136,Z1645,Z1645⟩,⟨(R u49 Z2597 49),Z6977,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3579,Z7618,Z3579,Z3579⟩⟩,⟨⟨(R (R Z1022 u82 82) u88 88),Z5262,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R u102 Z1960 102),(R (R Z6370 u24 24) u88 88),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u127 Z2837 127),Z7158,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3832,Z7777,Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4124,Z7836,(R u65 Z30 65)⟩,⟨Z1082,Z5322,Z1082,Z1082⟩,⟨Z1999,Z6412,Z1999,Z1999⟩,⟨Z2906,(R Z7195 u82 82),Z2906,Z2906⟩⟩,⟨⟨(R u15 Z320 15),Z4312,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1303,(R (R Z5567 u90 90) u106 106),Z1303,Z1303⟩,⟨Z2237,Z6622,Z2237,Z2237⟩,⟨(R u127 Z3153 127),(R (R Z7313 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4542,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1506,Z5988,Z1506,Z1506⟩,⟨Z2477,Z6844,Z2477,Z2477⟩,⟨Z3317,(R (R Z7526 u24 24) u88 88),Z3317,Z3317⟩⟩,⟨⟨Z881,(R Z5172 u106 106),Z881,Z881⟩,⟨(R u36 Z1773 36),(R Z6192 u82 82),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u124 Z2688 124),Z7067,(R u124 Z2688 124),(R u124 Z2688 124)⟩,⟨Z3654,Z7656,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4170,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1124 u82 82) u88 88),Z5349,(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R u102 Z2059 102),Z6452,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u113 Z2955 113),(R Z7217 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z4366,(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨Z1376,Z5646,Z1376,Z1376⟩,⟨Z2304,Z6684,Z2304,Z2304⟩,⟨Z3210,Z7360,Z3210,Z3210⟩⟩,⟨⟨Z691,(R Z4658 u106 106),Z691,Z691⟩,⟨Z1530,Z6042,Z1530,Z1530⟩,⟨(R u113 Z2532 113),(R (R Z6887 u24 24) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3458,(R (R Z7549 u24 24) u88 88),Z3458,Z3458⟩⟩,⟨⟨Z960,(R Z5201 u106 106),Z960,Z960⟩,⟨(R u36 Z1828 36),Z6264,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2743 113),Z7102,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3718,Z7703,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u76 (R u72 Z184 72) 76),Z4212,(R u76 (R u72 Z184 72) 76),(R u76 (R u72 Z184 72) 76)⟩,⟨(R Z1179 u88 88),(R Z5399 u106 106),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2133 u106 106),Z6512,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z7248 u82 82),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R Z480 u12 12),Z4422,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u124 Z1427 124),(R Z5817 u106 106),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨Z2348,(R Z6761 u82 82),Z2348,Z2348⟩,⟨(R u63 Z3247 63),Z7429,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z718 u80 80),Z4728,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6100,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2548 49),Z6941,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3528,Z7571,Z3528,Z3528⟩⟩,⟨⟨Z986,(R Z5231 u90 90),Z986,Z986⟩,⟨(R Z1896 u38 38),Z6344,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u102 Z2795 102),Z7133,(R u102 Z2795 102),(R u102 Z2795 102)⟩,⟨Z3774,Z7755,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R Z4258 u90 90),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R Z1286 u90 90),(R Z5489 u106 106),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2150,Z6570,Z2150,Z2150⟩,⟨(R u124 Z3113 124),(R Z7277 u82 82),(R u124 Z3113 124),(R u124 Z3113 124)⟩⟩,⟨⟨(R u76 Z595 76),Z4494,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1480,Z5856,Z1480,Z1480⟩,⟨(R u102 Z2389 102),Z6813,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3263 127),(R (R Z7506 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z5102 u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6144,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2623 113),Z7028,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3593,Z7626,Z3593,Z3593⟩⟩,⟨⟨Z1038,Z5286,Z1038,Z1038⟩,⟨(R u102 Z1964 102),(R (R Z6378 u24 24) u88 88),(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u127 Z2849 127),Z7163,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3854,Z7783,Z3854,Z3854⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23925 ok23925)
