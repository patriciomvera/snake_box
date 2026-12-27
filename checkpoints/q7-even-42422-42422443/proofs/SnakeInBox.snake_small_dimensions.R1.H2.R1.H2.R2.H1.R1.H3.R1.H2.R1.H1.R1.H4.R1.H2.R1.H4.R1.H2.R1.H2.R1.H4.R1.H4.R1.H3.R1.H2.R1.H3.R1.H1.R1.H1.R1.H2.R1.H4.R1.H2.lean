import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s38040 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2105585) (lf 972852292477452296) (lf 57349)) (node (lf 1564833) (lf 119857706909740) (lf 9002956961756329164850) (lf 1564833)) (node (lf 1728707) (lf 1135039055815114776) (lf 1728707) (lf 1728707)) (node (lf 1925351) (lf 8043744299713359953998) (lf 1925351) (lf 1925351))) (node (node (lf 1140924423) (lf 3424565) (lf 972854491500707852) (lf 1140924423)) (node (lf 32438747504683) (lf 963875884313002048) (lf 9002956974950468698186) (lf 32438747504683)) (node (lf 99739700883462732043010058) (lf 9298140883638609985564) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16846250155) (lf 738671709124853780) (lf 16846250155) (lf 16846250155))) (node (node (lf 13892722831) (lf 3391835) (lf 1098959680724238356) (lf 13892722831)) (node (lf 29140480991253) (lf 702640709660016656) (lf 29140480991253) (lf 29140480991253)) (node (lf 62127843434569) (lf 7600977391653600460852) (lf 62127843434569) (lf 62127843434569)) (node (lf 9224480056519836713138) (lf 1098986069003329604) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12282159251) (lf 878301992559493136) (lf 7969939285930133831716) (lf 12282159251)) (node (lf 106115288719541) (lf 131948911886360) (lf 106115288719541) (lf 106115288719541)) (node (lf 1108004270018969750) (lf 8855365002464456196160) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 8255266875) (lf 7748371176069194350600) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 1335431) (lf 3457297) (lf 7231862344203410636812) (lf 1335431)) (node (lf 1319069) (lf 900815593925050414) (lf 972878680488017976) (lf 1319069)) (node (lf 1026932878448541828) (lf 7379508363183486566428) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7852630117) (lf 1117024657037197396) (lf 7852630117) (lf 7852630117))) (node (node (lf 1812045835) (lf 3506497) (lf 7231871355800711905300) (lf 1812045835)) (node (lf 59926403964965) (lf 1135017068199903304) (lf 9003074072938827055186) (lf 59926403964965)) (node (lf 1679437) (lf 1116992771199516716) (lf 1679437) (lf 1679437)) (node (lf 139104396091627) (lf 891802892548751396) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9731956877) (lf 3342691) (lf 7305676355290286866468) (lf 9731956877)) (node (lf 12416622757) (lf 9150395787665754980368) (lf 12416622757) (lf 12416622757)) (node (lf 102158438020456222141603906) (lf 9298276004821570879540) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 136905641205941) (lf 6376095824) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 84628054252200188107210760) (lf 107214597963800) (lf 7453313359374526644262) (lf 84628054252200188107210760)) (node (lf 12550824091) (lf 927841584031383576) (lf 12550824091) (lf 12550824091)) (node (lf 16711885001) (lf 7896125307828606435400) (lf 16711885001) (lf 16711885001)) (node (lf 114852675792889672658419804) (lf 7231889363602151653384) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 2483200005) (lf 3473693) (lf 7231925394598193938444) (lf 2483200005)) (node (lf 98967120789636) (lf 107214463991860) (lf 909834882237677636) (lf 98967120789636)) (node (lf 8486466157489772093634) (lf 9150449837458353291292) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 843847) (lf 115461539487826) (lf 843847) (lf 843847))) (node (node (lf 24740957921293) (lf 3195211) (lf 7231952420594004721684) (lf 24740957921293)) (node (lf 11745419407) (lf 981897981551394894) (lf 11745419407) (lf 11745419407)) (node (lf 59928820162573) (lf 927853678659469356) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449731119) (lf 828755794152849450) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013723795) (lf 3539313) (lf 7453313358275015016484) (lf 12013723795)) (node (lf 101717107957927) (lf 918813494458548240) (lf 101717107957927) (lf 101717107957927)) (node (lf 51132995625029) (lf 9150503894947532996662) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130775) (lf 6124949611188743929864) (lf 16712130775) (lf 16712130775))) (node (node (lf 1286173) (lf 89620667007004) (lf 6789203553321033809962) (lf 1286173)) (node (lf 16980123805) (lf 1116998268757737496) (lf 16980123805) (lf 16980123805)) (node (lf 51133398294605) (lf 8043744296414825070664) (lf 51133398294605) (lf 51133398294605)) (node (lf 1056863) (lf 828737103596027912) (lf 1056863) (lf 1056863)))) (node (node (node (lf 4764803079) (lf 3162411) (lf 882782498953134092) (lf 4764803079)) (node (lf 1035927981531652258) (lf 1116999922186387510) (lf 1062957271447470148) (lf 1035927981531652258)) (node (lf 5973352521) (lf 9298077833243826683932) (lf 5973352521) (lf 5973352521)) (node (lf 925769) (lf 74773166784520) (lf 925769) (lf 925769))) (node (node (lf 112710479093893) (lf 3195219) (lf 9002902902068126203924) (lf 112710479093893)) (node (lf 92484965266054652776169490) (lf 1080983770423492698) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 44535523139655) (lf 1117024657037197356) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175194349) (lf 891813887665029176) (lf 16175194349) (lf 16175194349))) (node (node (lf 83418980840616371656237060) (lf 3416479) (lf 7748524313849688014884) (lf 83418980840616371656237060)) (node (lf 4362543159) (lf 864776894657298456) (lf 4362543159) (lf 4362543159)) (node (lf 1761367) (lf 900825484228100160) (lf 1761367) (lf 1761367)) (node (lf 136905775554777) (lf 7305577260705321746440) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10537312397) (lf 1116999920441557020) (lf 1098971775352143914) (lf 10537312397)) (node (lf 1581121) (lf 1135019264605519896) (lf 1581121) (lf 1581121)) (node (lf 778319) (lf 1080976068271833164) (lf 778319) (lf 778319)) (node (lf 1958079) (lf 891787499184635912) (lf 1958079) (lf 1958079))))) (node (node (node (node (lf 155655) (lf 3219847) (lf 1098953083654471688) (lf 155655)) (node (lf 1237135) (lf 131954482479148) (lf 7305793459875714990136) (lf 1237135)) (node (lf 97926090784102505085681668) (lf 819740897712635932) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990891) (lf 8855419053356566134862) (lf 1990891) (lf 1990891))) (node (node (lf 4899086345) (lf 3522871) (lf 6125057704176870785044) (lf 4899086345)) (node (lf 90068884478223274941366282) (lf 1116999922857476160) (lf 1098989367538188362) (lf 90068884478223274941366282)) (node (lf 120410416455883) (lf 864790088797028396) (lf 120410416455883) (lf 120410416455883)) (node (lf 68726792478797) (lf 909808494965243924) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 13892706439) (lf 3539291) (lf 6789149506826970382372) (lf 13892706439)) (node (lf 64325255864357) (lf 7600761199080276983824) (lf 64325255864357) (lf 64325255864357)) (node (lf 44535388905489) (lf 9150503893848021368884) (lf 44535388905489) (lf 44535388905489)) (node (lf 66528305913909) (lf 972886377539240006) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14429905047) (lf 107212048072720) (lf 8707836070477622345764) (lf 14429905047)) (node (lf 105565532897460) (lf 918829986595848216) (lf 105565532897460) (lf 105565532897460)) (node (lf 66526426882133) (lf 1080969471202066496) (lf 66526426882133) (lf 66526426882133)) (node (lf 16980599003) (lf 9002749773083725561864) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1597579) (lf 3277077) (lf 738667310877016076) (lf 1597579)) (node (lf 1335331) (lf 927837191689322542) (lf 945857082992246840) (lf 1335331)) (node (lf 98531217821735768226848834) (lf 7896026204447548293148) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7852564517) (lf 9150566962934502342742) (lf 7852564517) (lf 7852564517))) (node (node (lf 5033517067) (lf 3195205) (lf 6567806583544469602324) (lf 5033517067)) (node (lf 1351139264859291684) (lf 112163272949836) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 44535388921869) (lf 105558753935404) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507057823949) (lf 972867685841567780) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10805715081) (lf 3178861) (lf 7969759141945038684196) (lf 10805715081)) (node (lf 134702591025317) (lf 7379562399781945344016) (lf 134702591025317) (lf 134702591025317)) (node (lf 102158438020456222074355730) (lf 7527136373262611120182) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1135043461982863540) (lf 972892974609006674) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 6107144219) (lf 112161125400600) (lf 828753597075750950) (lf 6107144219)) (node (lf 16845856923) (lf 1116992771199516696) (lf 16845856923) (lf 16845856923)) (node (lf 104575551798932480008470554) (lf 9298077857433082495048) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 14020088513050675347548) (lf 765686709618032648) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 10000343173) (lf 3408159) (lf 7305739392490930634764) (lf 10000343173)) (node (lf 1026919682161262724) (lf 1135014320561684532) (lf 8707773037675025088580) (lf 1026919682161262724)) (node (lf 8486466157489704943750) (lf 900805693018800156) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911015) (lf 666607518017028104) (lf 16040911015) (lf 16040911015))) (node (node (lf 80999653353768227677749252) (lf 3342667) (lf 7748461254658811691028) (lf 80999653353768227677749252)) (node (lf 16174817455) (lf 117658683621460) (lf 16174817455) (lf 16174817455)) (node (lf 59929625468941) (lf 1080976068271767596) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175194319) (lf 945849386612178986) (lf 16175194319) (lf 16175194319))) (node (node (lf 14161436819) (lf 3309941) (lf 828752497564123172) (lf 14161436819)) (node (lf 135802102669479) (lf 7896134284241535614992) (lf 135802102669479) (lf 135802102669479)) (node (lf 46734814781461) (lf 9298122883533751631926) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781975) (lf 7453115184498247565320) (lf 16577781975) (lf 16577781975))) (node (node (lf 10477894764999764770828) (lf 878301993364799516) (lf 828755795293700138) (lf 10477894764999764770828)) (node (lf 1135012671697354908) (lf 109956800512024) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 51133398229021) (lf 9150566955237920948296) (lf 51133398229021) (lf 51133398229021)) (node (lf 974959) (lf 8707691939896383438856) (lf 974959) (lf 974959)))) (node (node (node (lf 9597689991) (lf 3375405) (lf 9002902897670079692812) (lf 9597689991)) (node (lf 3825524773) (lf 927848738104918074) (lf 945864778902536262) (lf 3825524773)) (node (lf 119310502125765) (lf 9150512887853136592924) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449976939) (lf 738667311078342668) (lf 7449976939) (lf 7449976939))) (node (node (lf 918820095555379338) (lf 3342675) (lf 945837291111841812) (lf 918820095555379338)) (node (lf 100617462112403) (lf 1117024662070427760) (lf 100617462112403) (lf 100617462112403)) (node (lf 100949364644900102929432590) (lf 8855337970971087274030) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7852679251) (lf 101161445752888) (lf 7852679251) (lf 7852679251))) (node (node (lf 85771907383428) (lf 3539325) (lf 9002902910864219226148) (lf 85771907383428)) (node (lf 8120639543) (lf 85767544340504) (lf 8120639543) (lf 8120639543)) (node (lf 103367511432038939215151126) (lf 9150485886046581620800) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303956283577) (lf 7969660047360073564168) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 270351) (lf 107214463729708) (lf 828760193340211250) (lf 270351)) (node (lf 1441222253865320480) (lf 1080977167783411736) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 2097312) (lf 8855401037858544992332) (lf 2097312) (lf 2097312)) (node (lf 8658067569) (lf 7748542312855034740744) (lf 8658067569) (lf 8658067569))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326211) (lf 7231790286609372577804) (lf 77978150488493595035746308)) (node (lf 2214830105) (lf 810743601377476654) (lf 882806688208945208) (lf 2214830105)) (node (lf 125907840344261) (lf 927827290380140572) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990819) (lf 9298239990318203011150) (lf 1990819) (lf 1990819))) (node (node (lf 79174032212100) (lf 3473723) (lf 7305649324896429572116) (lf 79174032212100)) (node (lf 129205167055019) (lf 109962102210632) (lf 1098993765584617552) (lf 129205167055019)) (node (lf 120410282221707) (lf 981883680853491756) (lf 120410282221707) (lf 120410282221707)) (node (lf 62129722466349) (lf 81370236551188) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 44531361882121) (lf 3293533) (lf 747687703466000420) (lf 44531361882121)) (node (lf 11363716797751741415444) (lf 9297861653864642740240) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 12396576851988690042896) (lf 981883680853753908) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 112434528969722038816768052) (lf 111057050402890) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 31337759285257) (lf 1135014318145765392) (lf 6789167522324991524902) (lf 31337759285257)) (node (lf 136352328261814) (lf 900818886352863256) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526426882073) (lf 9298122889031309770816) (lf 66526426882073) (lf 66526426882073)) (node (lf 16846250203) (lf 747672310303211528) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 1089541) (lf 3408153) (lf 7231871351402665394188) (lf 1089541)) (node (lf 417827) (lf 981880387217866798) (lf 8707836081472738623544) (lf 417827)) (node (lf 118211393167559) (lf 7896044218846057807900) (lf 118211393167559) (lf 118211393167559)) (node (lf 15906676901) (lf 9298276023513268551766) (lf 15906676901) (lf 15906676901))) (node (node (lf 13624254603) (lf 3342661) (lf 765693306687799316) (lf 13624254603)) (node (lf 61026049777679) (lf 1080976068271767619) (lf 61026049777679) (lf 61026049777679)) (node (lf 59929625469003) (lf 1135012667535654956) (lf 59929625469003) (lf 59929625469003)) (node (lf 1135039063399416036) (lf 1098968476817285156) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 5570207763) (lf 3309933) (lf 7231925407792333471780) (lf 5570207763)) (node (lf 16443154581) (lf 7527172381168909221904) (lf 16443154581) (lf 16443154581)) (node (lf 981902380672499858) (lf 8855301946572114755638) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2023543) (lf 118753631895640) (lf 2023543) (lf 2023543))) (node (node (lf 12550643867) (lf 10939432984) (lf 882796791798988838) (lf 12550643867)) (node (lf 12953542837) (lf 918836583665713176) (lf 12953542837) (lf 12953542837)) (node (lf 120410684874907) (lf 8855365006862502707272) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599021) (lf 7453286321284087955464) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 11074117765) (lf 3178789) (lf 7969822179145682452492) (lf 11074117765)) (node (lf 3691307015) (lf 900827140072210486) (lf 107758314192964) (lf 3691307015)) (node (lf 5436416071) (lf 9150485866255372320796) (lf 5436416071) (lf 5436416071)) (node (lf 1108016365720617126) (lf 891787499385962504) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 81000834017453136196747268) (lf 3490127) (lf 9002839851673342902292) (lf 81000834017453136196747268)) (node (lf 16107700398) (lf 136352529055828) (lf 16107700398) (lf 16107700398)) (node (lf 130305886822541) (lf 117653516222508) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040911055) (lf 1098971775352168490) (lf 16040911055) (lf 16040911055))) (node (node (lf 29139004497941) (lf 3424633) (lf 882795692287361060) (lf 29139004497941)) (node (lf 7010591510958326464662) (lf 1134986279256752144) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51133264076821) (lf 9150449853951027707962) (lf 51133264076821) (lf 51133264076821)) (node (lf 2039929) (lf 8707493781512778776584) (lf 2039929) (lf 2039929))) (node (node (lf 10478164980977407000588) (lf 900827138327379996) (lf 882798990822244394) (lf 10478164980977407000588)) (node (lf 532543) (lf 1117002666804314136) (lf 532543) (lf 532543)) (node (lf 68725718556701) (lf 9298276015816687157320) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105591) (lf 7748515291257270468616) (lf 2105591) (lf 2105591)))) (node (node (node (lf 11208351879) (lf 3359023) (lf 909804096717406220) (lf 11208351879)) (node (lf 466983) (lf 1080971125435793466) (lf 945864779573641286) (lf 466983)) (node (lf 118760746303684) (lf 1116978477548601372) (lf 118760746303684) (lf 118760746303684)) (node (lf 7181262891) (lf 891789698409218060) (lf 7181262891) (lf 7181262891))) (node (node (lf 3154255887) (lf 3490135) (lf 1098959680724140052) (lf 3154255887)) (node (lf 6863008549520194945170) (lf 79167790186512) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 130855776895174) (lf 7527136372163099492404) (lf 130855776895174) (lf 130855776895174)) (node (lf 16846332147) (lf 1098979471933562936) (lf 16846332147) (lf 16846332147))) (node (node (lf 98966516703364) (lf 3506559) (lf 909817290856939556) (lf 98966516703364)) (node (lf 66524816023605) (lf 1134992876326060056) (lf 66524816023605) (lf 66524816023605)) (node (lf 119311441748119) (lf 7896125303430559924288) (lf 119311441748119) (lf 119311441748119)) (node (lf 1153058410315284664) (lf 6125057697579801018376) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 778267) (lf 105564055535660) (lf 882803388868755506) (lf 778267)) (node (lf 12953526433) (lf 131948912214040) (lf 12953526433) (lf 12953526433)) (node (lf 876647) (lf 9150666036628746534988) (lf 876647) (lf 876647)) (node (lf 8657969217) (lf 972852292208951304) (lf 8657969217) (lf 8657969217))))) (node (node (node (node (lf 1335429) (lf 3293453) (lf 6125057699778824273932) (lf 1335429)) (node (lf 4362346521) (lf 837765199141748782) (lf 7969885253729721565240) (lf 4362346521)) (node (lf 1026932878649893058) (lf 1080949679992438812) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 893029) (lf 1117010363385823316) (lf 893029) (lf 893029))) (node (node (lf 109960827576454) (lf 3375425) (lf 738671708923527188) (lf 109960827576454)) (node (lf 1053937981793255562) (lf 1080973869248479267) (lf 972892974407680082) (lf 1053937981793255562)) (node (lf 8043708269824413548682) (lf 864791188308672556) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 110016382146554406048989228) (lf 765702102982148132) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10035389081661512728588) (lf 3162467) (lf 8707610890496253411364) (lf 10035389081661512728588)) (node (lf 12148170917) (lf 79170474704912) (lf 12148170917) (lf 12148170917)) (node (lf 12396716465226405969936) (lf 8043744285419708792884) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 136905641320629) (lf 1062960569982378058) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 84626873552489231146975240) (lf 95668450738200) (lf 801731998506172454) (lf 84626873552489231146975240)) (node (lf 11585104751532957909034) (lf 837769590141796376) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12691900403601495457864) (lf 9298239982621621616704) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 2072701) (lf 8707610875103090622472) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4630585349) (lf 3522841) (lf 7231889365801174908940) (lf 4630585349)) (node (lf 1466531) (lf 1135014320159031342) (lf 891820483728162884) (lf 1466531)) (node (lf 118210990497927) (lf 864776895999770652) (lf 118210990497927) (lf 118210990497927)) (node (lf 1099008066820014244) (lf 105012756471820) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 13624500363) (lf 3260743) (lf 7305712375291212873748) (lf 13624500363)) (node (lf 11142328850567594819598) (lf 113260637093966) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 59928820162629) (lf 981894675969933356) (lf 59928820162629) (lf 59928820162629)) (node (lf 1135039063399366860) (lf 945847187588923430) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 10134659219) (lf 3375473) (lf 8707664933691781955620) (lf 10134659219)) (node (lf 31339772796967) (lf 8855337954478412857360) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133264076883) (lf 8043681236124437119030) (lf 51133264076883) (lf 51133264076883)) (node (lf 8121147447) (lf 134148203995228) (lf 8121147447) (lf 8121147447))) (node (node (lf 12550627467) (lf 131954482479128) (lf 7748542329347709157414) (lf 12550627467)) (node (lf 16980074677) (lf 927847081589604376) (lf 16980074677) (lf 16980074677)) (node (lf 120410617757850) (lf 981894675970031688) (lf 120410617757850) (lf 120410617757850)) (node (lf 16980549869) (lf 9002812823478508863496) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 13221798021) (lf 3326245) (lf 7453367388276404027404) (lf 13221798021)) (node (lf 100617059360903) (lf 107214598209590) (lf 945863680062013508) (lf 100617059360903)) (node (lf 5436416069) (lf 7896125283639350624284) (lf 5436416069) (lf 5436416069)) (node (lf 843849) (lf 945830694914506760) (lf 843849) (lf 843849))) (node (node (lf 112710479093899) (lf 3260753) (lf 882786896999645204) (lf 112710479093899)) (node (lf 16107700368) (lf 1117010368419266646) (lf 16107700368) (lf 16107700368)) (node (lf 129756131049612) (lf 138546787287084) (lf 129756131049612) (lf 129756131049612)) (node (lf 1974385) (lf 1062947375842844722) (lf 1974385) (lf 1974385))) (node (node (lf 83417800140907063963435012) (lf 3187075) (lf 8707745998485074772004) (lf 83417800140907063963435012)) (node (lf 9076653868811560468630) (lf 9150566924451595370512) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 64327672045637) (lf 1080966172667183162) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121131097) (lf 6272559592575707807752) (lf 8121131097) (lf 8121131097))) (node (node (lf 10537361549) (lf 927848736091652124) (lf 93464663031850) (lf 10537361549)) (node (lf 1581247) (lf 963882476215304216) (lf 1581247) (lf 1581247)) (node (lf 12839492372788972978204) (lf 9150512914241415659596) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 2056431) (lf 9002893888271801679880) (lf 2056431) (lf 2056431)))) (node (node (node (lf 13356032135) (lf 3227955) (lf 76971988615180) (lf 13356032135)) (node (lf 303113) (lf 918839888039215168) (lf 111056849076298) (lf 303113)) (node (lf 118760746287240) (lf 9150548916650155622428) (lf 118760746287240) (lf 118760746287240)) (node (lf 15906726059) (lf 972854491702034444) (lf 15906726059) (lf 15906726059))) (node (node (lf 5301985295) (lf 3227993) (lf 9002956945263654748180) (lf 5301985295)) (node (lf 8929061901273685835922) (lf 918813493921251344) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1071970524325265550) (lf 900818887158333492) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16577880243) (lf 945863680263340100) (lf 16577880243) (lf 16577880243))) (node (node (lf 3691192343) (lf 878287698908119056) (lf 972867685371740196) (lf 3691192343)) (node (lf 4362543129) (lf 109955994976280) (lf 4362543129) (lf 4362543129)) (node (lf 135804116066455) (lf 9298077853035035983936) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153058410180837560) (lf 7231862342004387381256) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 86441664369572614215221262) (lf 112163272884268) (lf 9002920932959310135346) (lf 86441664369572614215221262)) (node (lf 680003) (lf 1117010363385823256) (lf 680003) (lf 680003)) (node (lf 1925349) (lf 981897974504915022) (lf 1925349) (lf 1925349)) (node (lf 17249050817) (lf 7969939270536971042824) (lf 17249050817) (lf 17249050817)))))) (node (node (node (node (node (lf 90117) (lf 2105537) (lf 8707836055084459556872) (lf 90117)) (node (lf 1269911) (lf 119859854393388) (lf 9002983983354093436978) (lf 1269911)) (node (lf 1613893) (lf 1135043453861691416) (lf 1613893) (lf 1613893)) (node (lf 1990887) (lf 8855401038958056620110) (lf 1990887) (lf 1990887))) (node (node (lf 1677795335) (lf 3359031) (lf 8707836057283482812428) (lf 1677795335)) (node (lf 58827026571307) (lf 963877535526600768) (lf 972888576361168970) (lf 58827026571307)) (node (lf 99740291179273090748661770) (lf 9150666010240467468316) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15772246187) (lf 765693306889125908) (lf 15772246187) (lf 15772246187))) (node (node (lf 11745222795) (lf 3440987) (lf 9003074038853966594068) (lf 11745222795)) (node (lf 64324987412517) (lf 7084252365015470014480) (lf 64324987412517) (lf 64324987412517)) (node (lf 44535523123217) (lf 918833285667848244) (lf 44535523123217) (lf 44535523123217)) (node (lf 2007157) (lf 909835982755938374) (lf 2007157) (lf 2007157))) (node (node (lf 14429642899) (lf 878307490117713936) (lf 945846087875969060) (lf 14429642899)) (node (lf 136901614297269) (lf 136347495268376) (lf 136901614297269) (lf 136901614297269)) (node (lf 1108003719927611542) (lf 9150512907644345892928) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8255135803) (lf 7969732104954111623176) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 1597575) (lf 3490065) (lf 738667310071709708) (lf 1597575)) (node (lf 12953329809) (lf 900827139535339566) (lf 101161244426296) (lf 12953329809)) (node (lf 1630279) (lf 8855247889082935050268) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 1135039055815114836) (lf 7315693637) (lf 7315693637))) (node (node (lf 2885787659) (lf 3522881) (lf 747678907372978196) (lf 2885787659)) (node (lf 59926403964941) (lf 1135017070347386952) (lf 1098997064119582808) (lf 59926403964941)) (node (lf 44535388921925) (lf 1080966172666970156) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507057873101) (lf 909817291058266148) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 9731956873) (lf 3178857) (lf 7453250307880231714852) (lf 9731956873)) (node (lf 12416622741) (lf 7084369458605781860368) (lf 12416622741) (lf 12416622741)) (node (lf 102157552558725185994768402) (lf 7084387493895012302902) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 139104664461493) (lf 129749620490303) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 84628054252200188107194376) (lf 102265520603160) (lf 828753596270444582) (lf 84628054252200188107194376)) (node (lf 16845856947) (lf 100061195714584) (lf 16845856947) (lf 16845856947)) (node (lf 136354006221000) (lf 8043699260418551283784) (lf 136354006221000) (lf 136354006221000)) (node (lf 14020102025499227619436) (lf 7453250292487068925960) (lf 14020102025499227619436) (lf 14020102025499227619436)))) (node (node (node (lf 4630683653) (lf 3490077) (lf 801717704855011340) (lf 4630683653)) (node (lf 125356406513826) (lf 963877534721294388) (lf 7748542345840383574084) (lf 125356406513826)) (node (lf 7896134315035445444742) (lf 9298023790048298139676) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 843815) (lf 129755190755423) (lf 843815) (lf 843815))) (node (node (lf 42333143965709) (lf 3244363) (lf 7305739396888977145876) (lf 42333143965709)) (node (lf 16040452263) (lf 1080977173353726030) (lf 16040452263) (lf 16040452263)) (node (lf 59929625468997) (lf 112155823800364) (lf 59929625468997) (lf 59929625468997)) (node (lf 110620845065368920025317422) (lf 882798991828877354) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14161207443) (lf 3178869) (lf 828752496758816804) (lf 14161207443)) (node (lf 101717107957911) (lf 9150503874056812068880) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327672045651) (lf 9298077847537477845046) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130743) (lf 6272523563778688778248) (lf 16712130743) (lf 16712130743))) (node (node (lf 15944730714125) (lf 783715955829489692) (lf 801734197529428010) (lf 15944730714125)) (node (lf 16980025501) (lf 1135012667535654936) (lf 16980025501) (lf 16980025501)) (node (lf 68725718605909) (lf 8855401035659521736776) (lf 68725718605909) (lf 68725718605909)) (node (lf 1007735) (lf 7748461248061741924360) (lf 1007735) (lf 1007735)))) (node (node (node (lf 2617368583) (lf 3244331) (lf 8707745985290935238668) (lf 2617368583)) (node (lf 1035923583015338118) (lf 1135014320695902262) (lf 1098986069003305028) (lf 1035923583015338118)) (node (lf 5436416009) (lf 927827290783072284) (lf 5436416009) (lf 5436416009)) (node (lf 991305) (lf 1062924286098661384) (lf 991305) (lf 991305))) (node (node (lf 702640716170477700) (lf 3227987) (lf 7748542319452104507412) (lf 702640716170477700)) (node (lf 92487031301390908245950482) (lf 1117012565295038554) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 44535523139599) (lf 1135039055815114796) (lf 44535523139599) (lf 44535523139599)) (node (lf 17248952557) (lf 909832140437930040) (lf 17248952557) (lf 17248952557))) (node (node (lf 99516339626131) (lf 3441021) (lf 7969885242734605287460) (lf 99516339626131)) (node (lf 35737953558553) (lf 900805692213133336) (lf 35737953558553) (lf 35737953558553)) (node (lf 48934106587207) (lf 7896107289032050409536) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905775554745) (lf 7453151213295266594824) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 720662262378037388) (lf 1135014318951071772) (lf 7231952437086679138354) (lf 720662262378037388)) (node (lf 1441187619047669792) (lf 113255335444504) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 17248755873) (lf 1117004865827668044) (lf 17248755873) (lf 17248755873)) (node (lf 1153058960071049406) (lf 8707754990291166740488) (lf 1153058960071049406) (lf 1153058960071049406))))) (node (node (node (node (lf 155659) (lf 3285391) (lf 9003074032256896827400) (lf 155659)) (node (lf 1564815) (lf 136350381572140) (lf 7453367412465659838520) (lf 1564815)) (node (lf 97926681079912863791333380) (lf 864776894657429532) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925315) (lf 9150566958536455831630) (lf 1925315) (lf 1925315))) (node (node (lf 4899151881) (lf 3359035) (lf 6272631656766815633428) (lf 4899151881)) (node (lf 90068884532266470469812234) (lf 1135014321366990912) (lf 9003074068540780544074) (lf 90068884532266470469812234)) (node (lf 129206509478091) (lf 918833285130780716) (lf 129206509478091) (lf 129206509478091)) (node (lf 68726792478765) (lf 81370236452884) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 13892968591) (lf 3178845) (lf 7231871364596804927524) (lf 13892968591)) (node (lf 64325255864341) (lf 702640712344371216) (lf 64325255864341) (lf 64325255864341)) (node (lf 62127843418129) (lf 9298077846437966217268) (lf 62127843418129) (lf 62127843418129)) (node (lf 68727329169461) (lf 108858027245638) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 963870385950048390) (lf 981891930814890000) (lf 1062939679261425700) (lf 963870385950048390)) (node (lf 1116998273120780468) (lf 1116988373152940056) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 48934106603545) (lf 1116998268757901376) (lf 48934106603545) (lf 48934106603545)) (node (lf 16980598971) (lf 6272640657369000624136) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1335443) (lf 3293461) (lf 8707601870102859120652) (lf 1335443)) (node (lf 303139) (lf 95668451049518) (lf 8707809059874974351416) (lf 303139)) (node (lf 98530627489893313900199942) (lf 8855256896282189807644) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6778560549) (lf 9298140915524447191126) (lf 6778560549) (lf 6778560549))) (node (node (lf 9597722763) (lf 3227973) (lf 6789167512429386874900) (lf 9597722763)) (node (lf 1351139264859291660) (lf 963882483530252364) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 51132458688581) (lf 981890277923356716) (lf 51132458688581) (lf 51132458688581)) (node (lf 139104396091597) (lf 90166329573412) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 720655664502898824) (lf 3195245) (lf 765702102780821540) (lf 720655664502898824)) (node (lf 134702591025301) (lf 864770298930003984) (lf 134702591025301) (lf 134702591025301)) (node (lf 133605361377491) (lf 7600923349557583544374) (lf 133605361377491) (lf 133605361377491)) (node (lf 1117027414004498612) (lf 115455097012306) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 6107389979) (lf 112163272884248) (lf 8707691956389057855526) (lf 6107389979)) (node (lf 138001260109995) (lf 1135007169977434136) (lf 138001260109995) (lf 138001260109995)) (node (lf 104576584825608357357961242) (lf 927851480038883400) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14020102025498824900700) (lf 8707628889501600137224) (lf 14020102025498824900700) (lf 14020102025498824900700)))) (node (node (node (lf 11074084997) (lf 3440927) (lf 7453313345080875483148) (lf 11074084997)) (node (lf 1368103) (lf 837769597188259894) (lf 9002920942854914785348) (lf 1368103)) (node (lf 1646665) (lf 7896107269240841109532) (lf 1646665) (lf 1646665)) (node (lf 16577781959) (lf 738665112055087112) (lf 16577781959) (lf 16577781959))) (node (node (lf 81000833945388945089052676) (lf 3359055) (lf 7969822183543728963604) (lf 81000833945388945089052676)) (node (lf 16174669969) (lf 117660831105108) (lf 16174669969) (lf 16174669969)) (node (lf 130305886871749) (lf 1117004865827602476) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175194287) (lf 972870984376451114) (lf 16175194287) (lf 16175194287))) (node (node (lf 7748434236364146507923) (lf 3342709) (lf 8707691955289546227748) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 963849490866536464) (lf 100617327796375) (lf 100617327796375)) (node (lf 64327135158293) (lf 9150566945342316298294) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577781943) (lf 630578719991365640) (lf 16577781943) (lf 16577781943))) (node (node (lf 85837127537679366701088780) (lf 878304192388087836) (lf 828755796099006506) (lf 85837127537679366701088780)) (node (lf 138551351525532) (lf 963880277192015896) (lf 138551351525532) (lf 138551351525532)) (node (lf 68725718605853) (lf 9298140907827865796680) (lf 68725718605853) (lf 68725718605853)) (node (lf 974943) (lf 9002839845076273135624) (lf 974943) (lf 974943)))) (node (node (node (lf 10134560903) (lf 3391789) (lf 909804095912099852) (lf 10134560903)) (node (lf 2617548809) (lf 107214866645050) (lf 972886377069412422) (lf 2617548809)) (node (lf 110514274869385) (lf 963856087936303132) (lf 110514274869385) (lf 110514274869385)) (node (lf 8255283307) (lf 747674510333100044) (lf 8255283307) (lf 8255283307))) (node (node (lf 918820095354028164) (lf 3359063) (lf 972858889278717972) (lf 918820095354028164)) (node (lf 133602945179827) (lf 1135039060579942512) (lf 133602945179827) (lf 133602945179827)) (node (lf 100949364644899552838074382) (lf 1080959575597416494) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7852679219) (lf 945857083193573432) (lf 7852679219) (lf 7852679219))) (node (node (lf 98966516703378) (lf 3359103) (lf 909817290051633188) (lf 98966516703378)) (node (lf 66524279136281) (lf 963856087935844376) (lf 66524279136281) (lf 66524279136281)) (node (lf 103367511432038939215052822) (lf 9298059838636526469184) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905641107641) (lf 666607517815701512) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 778273) (lf 100066497314860) (lf 7969822200036403380274) (lf 778273)) (node (lf 1581241) (lf 1117005965339246616) (lf 1581241) (lf 1581241)) (node (lf 17181638816) (lf 9150548943038434689100) (lf 17181638816) (lf 17181638816)) (node (lf 8658067521) (lf 8707773004689676255240) (lf 8658067521) (lf 8658067521))))) (node (node (node (node (lf 1106053) (lf 3178765) (lf 666609716033650700) (lf 1106053)) (node (lf 2214830097) (lf 878300895061114926) (lf 8707746009480191049784) (lf 2214830097)) (node (lf 112713432342661) (lf 85767544471580) (lf 112713432342661) (lf 112713432342661)) (node (lf 1597603) (lf 9298276019115222040654) (lf 1597603) (lf 1597603))) (node (node (lf 900799099506311300) (lf 3506491) (lf 7453223277486374420500) (lf 900799099506311300)) (node (lf 129204361715851) (lf 109964249694280) (lf 129749620588624) (lf 129204361715851)) (node (lf 129207314800843) (lf 1080962874132037676) (lf 129207314800843) (lf 129207314800843)) (node (lf 68726792429613) (lf 1062930883168428052) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 44532435656717) (lf 3342685) (lf 7748380198661611896868) (lf 44532435656717)) (node (lf 12416622771) (lf 819734300642869264) (lf 12416622771) (lf 12416622771)) (node (lf 101553901283135817486237712) (lf 1080962874132299828) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 112434676543674628493180980) (lf 945866978798223434) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 48929945329673) (lf 107212852920344) (lf 765703201487142950) (lf 48929945329673)) (node (lf 136352328261812) (lf 918833285130780696) (lf 136352328261812) (lf 136352328261812)) (node (lf 48933972287513) (lf 8855419045659984740416) (lf 48933972287513) (lf 48933972287513)) (node (lf 16846250171) (lf 7748380183268449107976) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 872488965) (lf 3424537) (lf 747674509326467084) (lf 872488965)) (node (lf 1351843) (lf 1080959579020197934) (lf 1062950674377703480) (lf 1351843)) (node (lf 127007486189767) (lf 7379562406379015110684) (lf 127007486189767) (lf 127007486189767)) (node (lf 16443547845) (lf 9150666044325327929434) (lf 16443547845) (lf 16443547845))) (node (node (lf 11476787339) (lf 3162439) (lf 9002776801278559600660) (lf 11476787339)) (node (lf 11142112669538808283150) (lf 1080976073842098252) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 51132458688525) (lf 918844280247222316) (lf 51132458688525) (lf 51132458688525)) (node (lf 1080994218402152652) (lf 882796792805621798) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 3422740499) (lf 3342701) (lf 7305712384087305895972) (lf 3422740499)) (node (lf 134702322458773) (lf 900799095949033488) (lf 134702322458773) (lf 134702322458773)) (node (lf 1089988771729391762) (lf 9150449851752004452406) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8121147507) (lf 1062968266563772504) (lf 8121147507) (lf 8121147507))) (node (node (lf 14698127515) (lf 13086916632) (lf 7748515307749944885286) (lf 14698127515)) (node (lf 12953542813) (lf 1116994970222805016) (lf 12953542813) (lf 12953542813)) (node (lf 138003407855771) (lf 9150512912042392404040) (lf 138003407855771) (lf 138003407855771)) (node (lf 141304224719085) (lf 801715505831755784) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 13221601413) (lf 3227941) (lf 828739303424589836) (lf 13221601413)) (node (lf 6912663591) (lf 918841538581725238) (lf 1062957271447371844) (lf 6912663591)) (node (lf 5973286983) (lf 9298059818845317169180) (lf 5973286983) (lf 5973286983)) (node (lf 925799) (lf 909801897895477256) (lf 925799) (lf 925799))) (node (node (lf 81000834017453136398098436) (lf 3178833) (lf 882786896194338836) (lf 81000834017453136398098436)) (node (lf 16107552912) (lf 138551552344148) (lf 16107552912) (lf 16107552912)) (node (lf 129756131049668) (lf 119852807913516) (lf 129756131049668) (lf 129756131049668)) (node (lf 16040911023) (lf 882803389875388466) (lf 16040911023) (lf 16040911023))) (node (node (lf 46731190542357) (lf 3449251) (lf 7748515306650433257508) (lf 46731190542357)) (node (lf 9076653869361651925158) (lf 8043744265628499492880) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 64327403610181) (lf 7527172404258653405242) (lf 64327403610181) (lf 64327403610181)) (node (lf 8121147509) (lf 9002641686692668473352) (lf 8121147509) (lf 8121147509))) (node (node (lf 10478164982626875768844) (lf 918823944650850332) (lf 8707746001783609655338) (lf 10478164982626875768844)) (node (lf 516155) (lf 1135017065582231576) (lf 516155) (lf 516155)) (node (lf 68725718491165) (lf 927853679062138956) (lf 68725718491165) (lf 68725718491165)) (node (lf 2105583) (lf 7969876220142187741192) (lf 2105583) (lf 2105583)))) (node (node (node (lf 13355835527) (lf 3408175) (lf 8707773006888699510796) (lf 13355835527)) (node (lf 319497) (lf 1116994973108994106) (lf 9002956972751445442630) (lf 319497)) (node (lf 972888033719779464) (lf 1134992876326518812) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040960235) (lf 909804096918732812) (lf 16040960235) (lf 16040960235))) (node (node (lf 5301739535) (lf 3539287) (lf 7969939277134040809492) (lf 5301739535)) (node (lf 8929061901273753084066) (lf 819734300642705424) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 113813011087502) (lf 7600923348458071916596) (lf 113813011087502) (lf 113813011087502)) (node (lf 16443662547) (lf 891820484734795844) (lf 16443662547) (lf 16443662547))) (node (node (lf 1237015) (lf 3539327) (lf 8707773020082839044132) (lf 1237015)) (node (lf 3825639449) (lf 98959536521240) (lf 3825639449) (lf 3825639449)) (node (lf 135804250415303) (lf 8043699256020504772672) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445854497302812229816) (lf 6272631650169745866760) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 188431) (lf 107215269134380) (lf 8707746006181656166450) (lf 188431)) (node (lf 565315) (lf 136347495596056) (lf 565315) (lf 565315)) (node (lf 942187) (lf 9298239989218691383372) (lf 942187) (lf 942187)) (node (lf 17249050873) (lf 74772965359624) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 1597573) (lf 3326221) (lf 6272631652368769122316) (lf 1597573)) (node (lf 4362346513) (lf 878304193596047406) (lf 909828285167910968) (lf 4362346513)) (node (lf 918844288368394372) (lf 1116978477548273692) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 958565) (lf 1080983764853276756) (lf 958565) (lf 958565))) (node (node (lf 109960827576452) (lf 3408193) (lf 8707601874500905631764) (lf 109960827576452)) (node (lf 1053944578863022218) (lf 1080973869248479299) (lf 9002984000946279481426) (lf 1053944578863022218)) (node (lf 8634004080183119200394) (lf 900819985864507436) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 110016824881924623630434348) (lf 828752495617966116) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 10035389081661512728584) (lf 3228003) (lf 9002758795676143108132) (lf 10035389081661512728584)) (node (lf 12148170901) (lf 1080943082922672144) (lf 12148170901) (lf 12148170901)) (node (lf 1728595) (lf 9150548929844295155764) (lf 1728595) (lf 1728595)) (node (lf 139104664576181) (lf 1098989367538212938) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 84628054144109948558278664) (lf 98966985670680) (lf 9002812839971183280166) (lf 84628054144109948558278664)) (node (lf 11585104751532957909018) (lf 864791188308672536) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14564384969) (lf 9298276011418640646208) (lf 14564384969) (lf 14564384969)) (node (lf 68727732084845) (lf 9002758780282980319240) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 1409392645) (lf 3375389) (lf 765688907835981836) (lf 1409392645)) (node (lf 1351717) (lf 819754099167117364) (lf 7969885260326791331908) (lf 1351717)) (node (lf 127008023109831) (lf 7896071240443822080028) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892455) (lf 105013293342740) (lf 1892455) (lf 1892455))) (node (node (lf 7453250302387237781643) (lf 3293511) (lf 801722102901522452) (lf 7453250302387237781643)) (node (lf 11745452199) (lf 113262784577614) (lf 11745452199) (lf 11745452199)) (node (lf 44535388872717) (lf 1080973869248479276) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 972868785353195558) (lf 1957999) (lf 1957999))) (node (node (lf 10403094675) (lf 3408241) (lf 9002812838871671652388) (lf 10403094675)) (node (lf 65424633258023) (lf 9150485859658302554128) (lf 65424633258023) (lf 65424633258023)) (node (lf 48933972369477) (lf 8855337975369133785142) (lf 48933972369477) (lf 48933972369477)) (node (lf 7986667575) (lf 1099008059235991647) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698111115) (lf 136350381572120) (lf 1062940778772955174) (lf 14698111115)) (node (lf 16980074653) (lf 105558753935384) (lf 16980074653) (lf 16980074653)) (node (lf 137453652033690) (lf 1080973869248577608) (lf 137453652033690) (lf 137453652033690)) (node (lf 1153060609606975724) (lf 7231952413996934955016) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 7231862348606289805445) (lf 3162407) (lf 882782498147827724) (lf 7231862348606289805445)) (node (lf 127005875364007) (lf 963877534855512118) (lf 9002956971651933814852) (lf 127005875364007)) (node (lf 44535120437257) (lf 8043699236229295472668) (lf 44535120437257) (lf 44535120437257)) (node (lf 8121000009) (lf 972852292208812040) (lf 8121000009) (lf 8121000009))) (node (node (lf 86321394720901) (lf 3293521) (lf 8707745989688981749780) (lf 86321394720901)) (node (lf 1466419) (lf 1135024766928781398) (lf 1466419) (lf 1466419)) (node (lf 1062962225558880396) (lf 1080981565829988396) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7584211053) (lf 1098983324385181746) (lf 7584211053) (lf 7584211053))) (node (node (lf 83418980840616371656237074) (lf 3219847) (lf 9002893903664964468772) (lf 83418980840616371656237074)) (node (lf 1515577) (lf 9298140877041540218896) (lf 1515577) (lf 1515577)) (node (lf 51132995510293) (lf 1116994970223018042) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121131065) (lf 6567707497755597504520) (lf 8121131065) (lf 8121131065))) (node (node (lf 88521223348365) (lf 107212853379100) (lf 1062942977796210730) (lf 88521223348365)) (node (lf 1564859) (lf 981896874993221656) (lf 1564859) (lf 1564859)) (node (lf 12839492372788570325020) (lf 9298086866831360507980) (lf 12839492372788570325020) (lf 12839492372788570325020)) (node (lf 2056383) (lf 891787498379329544) (lf 2056383) (lf 2056383)))) (node (node (node (lf 7305658333200028598407) (lf 3309875) (lf 1062926485121794060) (lf 7305658333200028598407)) (node (lf 466953) (lf 918841539252813888) (lf 1062960569982255178) (lf 466953)) (node (lf 1663051) (lf 9298122869240100470812) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 76972190040076) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731956875) (lf 3277145) (lf 972858889547218964) (lf 9731956875)) (node (lf 1482805) (lf 927820693310210064) (lf 1482805) (lf 1482805)) (node (lf 44535523156041) (lf 8043681235024925491252) (lf 44535523156041) (lf 44535523156041)) (node (lf 16846315731) (lf 972885278027612228) (lf 16846315731) (lf 16846315731))) (node (node (lf 5838675991) (lf 89619861700624) (lf 90166128148516) (lf 5838675991)) (node (lf 8120705081) (lf 112155286667288) (lf 8120705081) (lf 8120705081)) (node (lf 1108004270019068102) (lf 927847081992372288) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2056315) (lf 7305649318299359805448) (lf 2056315) (lf 2056315))) (node (node (lf 1319067) (lf 10939433004) (lf 97862709542962) (lf 1319067)) (node (lf 1614019) (lf 1080983764853276696) (lf 1614019) (lf 1614019)) (node (lf 1990885) (lf 1080977167783460942) (lf 1990885) (lf 1990885)) (node (lf 17249018097) (lf 945830694713180168) (lf 17249018097) (lf 17249018097)))))) (node (node (node (node (node (lf 155653) (lf 3162371) (lf 9002983960264349253640) (lf 155653)) (node (lf 1269903) (lf 131952334995500) (lf 1098976173398655026) (lf 1269903)) (node (lf 46734412161093) (lf 783712100156801052) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892547) (lf 9150548944137946316878) (lf 1892547) (lf 1892547))) (node (node (lf 1677860873) (lf 3424567) (lf 1062926485121892364) (lf 1677860873)) (node (lf 58827831877675) (lf 981891934036115520) (lf 9002983996548232970314) (lf 58827831877675)) (node (lf 99740291233316286277107722) (lf 9298239962830412316700) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 9224444023324234301610) (lf 882786897200971796) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13892706443) (lf 3473755) (lf 6272640672762163413028) (lf 13892706443)) (node (lf 64324987412501) (lf 7379400270195359711248) (lf 64324987412501) (lf 64324987412501)) (node (lf 62127843434513) (lf 7896125296833490157620) (lf 62127843434513) (lf 62127843434513)) (node (lf 68727597867093) (lf 108858027147334) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12282159239) (lf 900827137522073616) (lf 8707809048879858073636) (lf 12282159239)) (node (lf 136902151184567) (lf 138546786959384) (lf 136902151184567) (lf 136902151184567)) (node (lf 1777753) (lf 9298086860234290741312) (lf 1777753) (lf 1777753)) (node (lf 16980599027) (lf 738665111853760520) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1204363) (lf 3522833) (lf 7748371178268217606156) (lf 1204363)) (node (lf 1319057) (lf 918829992434565166) (lf 1062950674377605176) (lf 1319057)) (node (lf 47834058006599) (lf 9150395794262824747036) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315693605) (lf 1135043453861691476) (lf 7315693605) (lf 7315693605))) (node (node (lf 5033271307) (lf 3547567) (lf 7748380189865518874644) (lf 5033271307)) (node (lf 59926403915789) (lf 927853686511222860) (lf 1099008059235991644) (lf 59926403915789)) (node (lf 51132727140427) (lf 900825483422728236) (lf 51132727140427) (lf 51132727140427)) (node (lf 139104127639757) (lf 90166329475108) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9731940489) (lf 3211625) (lf 765702101975515172) (lf 9731940489)) (node (lf 16443187381) (lf 9150404794865009737744) (lf 16443187381) (lf 16443187381)) (node (lf 102158438002440724053245970) (lf 9150422830154240180278) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1135043461982863588) (lf 129749620613200) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1269787) (lf 107215269134360) (lf 7748461264554416341030) (lf 1269787)) (node (lf 12550758555) (lf 981884780365135896) (lf 12550758555) (lf 12550758555)) (node (lf 1794139) (lf 8855355999663247949896) (lf 1794139) (lf 1794139)) (node (lf 14020102025499227619420) (lf 765686708812726280) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 4630814725) (lf 3522845) (lf 9002812825677532119052) (lf 4630814725)) (node (lf 125355399856260) (lf 981891933230809140) (lf 7969903274725300846660) (lf 125355399856260)) (node (lf 8486430125394151096454) (lf 7527172387765978988572) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6912794663) (lf 134153237332063) (lf 6912794663) (lf 6912794663))) (node (node (lf 42334217707533) (lf 3260747) (lf 7453313349478921994260) (lf 42334217707533)) (node (lf 8781505959233624260750) (lf 1117005970372755534) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51132458639373) (lf 963882476215304236) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194347) (lf 891806191083634730) (lf 16175194347) (lf 16175194347))) (node (node (lf 12013756563) (lf 3195253) (lf 7748461263454904713252) (lf 12013756563)) (node (lf 135802102669491) (lf 9298077826646756917264) (lf 135802102669491) (lf 135802102669491)) (node (lf 51132995624981) (lf 1080963973643927606) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880279) (lf 6567671468958578475016) (lf 16577880279) (lf 16577880279))) (node (node (lf 18143888187405) (lf 878297595318222876) (lf 9002812842170206535722) (lf 18143888187405)) (node (lf 105565599989916) (lf 918844280247222296) (lf 105565599989916) (lf 105565599989916)) (node (lf 51133398294557) (lf 9298122893429356281928) (lf 51133398294557) (lf 51133398294557)) (node (lf 1007727) (lf 7969822176946659196936) (lf 1007727) (lf 1007727)))) (node (node (node (lf 4764852231) (lf 3309867) (lf 891789697402585100) (lf 4764852231)) (node (lf 1035927981061849222) (lf 878307492936286266) (lf 9003074065242245660740) (lf 1035927981061849222)) (node (lf 5973286921) (lf 7896134290838605381660) (lf 5973286921) (lf 5973286921)) (node (lf 13282196226605658701896) (lf 1098953083654496264) (lf 13282196226605658701896) (lf 13282196226605658701896))) (node (node (lf 7526974222789667537028) (lf 3277139) (lf 8707773011286746021908) (lf 7526974222789667537028)) (node (lf 92487031319405306755432466) (lf 1117012567442522202) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 61028197556239) (lf 1135043453861691436) (lf 61028197556239) (lf 61028197556239)) (node (lf 140753663541484) (lf 909828286174543928) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 99516339626117) (lf 3473789) (lf 891802892347424804) (lf 99516339626117)) (node (lf 66524816023607) (lf 918820090991050776) (lf 66524816023607) (lf 66524816023607)) (node (lf 47834326425623) (lf 8043681241621995257920) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775325369) (lf 666607517010395144) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 270363) (lf 95668450738220) (lf 7305739413381651562546) (lf 270363)) (node (lf 1441222253865320504) (lf 963883575726948376) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 2097368) (lf 1135019264605585484) (lf 2097368) (lf 2097368)) (node (lf 2105473) (lf 9002902895471056437256) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 548875) (lf 3293443) (lf 6051198665889813790732) (lf 548875)) (node (lf 855771900466610318) (lf 138549404860460) (lf 882806687403638840) (lf 855771900466610318)) (node (lf 97926681115941660810297348) (lf 900805692213264412) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925283) (lf 9298140911126400680014) (lf 1925283) (lf 1925283))) (node (node (lf 110510650499207) (lf 3391803) (lf 6789140490831622602772) (lf 110510650499207)) (node (lf 90068884532267569981440010) (lf 918844288233209928) (lf 115454895603792) (lf 90068884532267569981440010)) (node (lf 113813212455051) (lf 927840484519739436) (lf 113813212455051) (lf 113813212455051)) (node (lf 68727060930637) (lf 945837291984273428) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7600842263877932630150) (lf 3244381) (lf 7305658340891777351716) (lf 7600842263877932630150)) (node (lf 64324987297813) (lf 7895909104260166680592) (lf 64324987297813) (lf 64324987297813)) (node (lf 62127843385361) (lf 927840484922605620) (lf 62127843385361) (lf 62127843385361)) (node (lf 112434676557187077582389332) (lf 1062958370959122502) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 13745439023113) (lf 1080971122617221136) (lf 1098968476817260580) (lf 13745439023113)) (node (lf 1116998273120780468) (lf 819754091852234776) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 66526426882121) (lf 1135012667535818816) (lf 66526426882121) (lf 66526426882121)) (node (lf 16846315739) (lf 6567788562548890320904) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 1597587) (lf 3326229) (lf 9002749775282748817420) (lf 1597587)) (node (lf 319523) (lf 107214061338670) (lf 9002956965054864048184) (lf 319523)) (node (lf 98531217785703672605851654) (lf 9150404801462079504412) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443613413) (lf 9150666042126304673878) (lf 16443613413) (lf 16443613413))) (node (node (lf 10403029131) (lf 3260741) (lf 7453250299084138692628) (lf 10403029131)) (node (lf 1351139264859242508) (lf 981896882039767116) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 59928551710789) (lf 1080969471201902636) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104127590605) (lf 1062939679261188132) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1204243) (lf 3244397) (lf 8707628904894762926116) (lf 1204243)) (node (lf 12148056213) (lf 8043645186436697161744) (lf 12148056213) (lf 12148056213)) (node (lf 120410953375891) (lf 864791189650931766) (lf 120410953375891) (lf 120410953375891)) (node (lf 1135041812513980596) (lf 1062964968028889170) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10537361555) (lf 113260637044760) (lf 9002839861568947552294) (lf 10537361555)) (node (lf 138001260109979) (lf 864793387331960856) (lf 138001260109979) (lf 138001260109979)) (node (lf 104576584825608357357895706) (lf 7896134315027861192776) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067245805) (lf 9002776794681489833992) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 13221568645) (lf 3490079) (lf 828739302619283468) (lf 13221568645)) (node (lf 3691372583) (lf 878304194132918326) (lf 945863679390908484) (lf 3691372583)) (node (lf 44535120453701) (lf 8043681221830785957916) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781927) (lf 801715506838388744) (lf 16577781927) (lf 16577781927))) (node (node (lf 81000834017446539126980612) (lf 3440975) (lf 828743701471100948) (lf 81000834017446539126980612)) (node (lf 16174817425) (lf 119859854393428) (lf 16174817425) (lf 16174817425)) (node (lf 112713566560397) (lf 113255335444524) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943823) (lf 93464864456746) (lf 16040943823) (lf 16040943823))) (node (node (lf 1220629) (lf 3252619) (lf 9002839860469435924516) (lf 1220629)) (node (lf 135801968418983) (lf 981863889644453904) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133264076869) (lf 9150666024534118629430) (lf 51133264076869) (lf 51133264076869)) (node (lf 16577650871) (lf 7748263089678137262088) (lf 16577650871) (lf 16577650871))) (node (node (lf 10478164982626875818004) (lf 878307490923020316) (lf 8707691958588081111082) (lf 10478164982626875818004)) (node (lf 138550948823196) (lf 981894675969933336) (lf 138550948823196) (lf 138550948823196)) (node (lf 68725718556749) (lf 9150666034429723279432) (lf 68725718556749) (lf 68725718556749)) (node (lf 115457138689183988937637950) (lf 7305793433487435923464) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 11208302727) (lf 3457325) (lf 7748542315054057996300) (lf 11208302727)) (node (lf 319525) (lf 963877535123947578) (lf 108857825820742) (lf 319525)) (node (lf 119310502125705) (lf 981870486714220572) (lf 119310502125705) (lf 119310502125705)) (node (lf 7315742795) (lf 765688908842614796) (lf 7315742795) (lf 7315742795))) (node (node (lf 918820095555379332) (lf 3408215) (lf 81370035126292) (lf 918820095555379332)) (node (lf 133603213615283) (lf 1135043458626453624) (lf 133603213615283) (lf 133603213615283)) (node (lf 131405532717255) (lf 1116988373153251374) (lf 131405532717255) (lf 131405532717255)) (node (lf 7718199347) (lf 972878680957845560) (lf 7718199347) (lf 7718199347))) (node (node (lf 98966046916740) (lf 3383707) (lf 7748542328248197529636) (lf 98966046916740)) (node (lf 4362543157) (lf 1080949679992307736) (lf 4362543157) (lf 4362543157)) (node (lf 119311441748167) (lf 7600977398250670227520) (lf 119311441748167) (lf 119311441748167)) (node (lf 141303956054201) (lf 8707529810309797806088) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 221207) (lf 102265520603180) (lf 8707691962986127622194) (lf 221207)) (node (lf 1581217) (lf 1135020364117164056) (lf 1581217) (lf 1581217)) (node (lf 876645) (lf 9298122895628379537484) (lf 876645) (lf 876645)) (node (lf 8658034801) (lf 9002920909869565952008) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 1138821) (lf 3195149) (lf 666609716838957068) (lf 1138821)) (node (lf 4362346525) (lf 819750800632234030) (lf 9002893914660080746552) (lf 4362346525)) (node (lf 125907571875973) (lf 963856087935975452) (lf 125907571875973) (lf 125907571875973)) (node (lf 8929278100447367282850) (lf 981902372551442516) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 900799099506311300) (lf 3522875) (lf 738671708118220820) (lf 900799099506311300)) (node (lf 837765199679471754) (lf 963880284506996808) (lf 134148203970640) (lf 837765199679471754)) (node (lf 120410416439435) (lf 1116991671687872556) (lf 120410416439435) (lf 120410416439435)) (node (lf 68726792233005) (lf 1098983322371915796) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10035172900632860393480) (lf 3318163) (lf 7969741127546529169444) (lf 10035172900632860393480)) (node (lf 101716973740197) (lf 900799095143497744) (lf 101716973740197) (lf 101716973740197)) (node (lf 12396716465226540220432) (lf 1116991671688134708) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 112434676557187076642734132) (lf 972888576562495562) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 48932092846101) (lf 10939105304) (lf 6789203551122010554406) (lf 48932092846101)) (node (lf 1531963) (lf 1080962874132037656) (lf 1531963) (lf 1531963)) (node (lf 66526426865689) (lf 9150566950839874437184) (lf 66526426865689) (lf 66526426865689)) (node (lf 16846119099) (lf 7969741112153366380552) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1409359877) (lf 3473689) (lf 8707610877302113878028) (lf 1409359877)) (node (lf 1368227) (lf 1116988376039227438) (lf 1098979471933538360) (lf 1368227)) (node (lf 113812943986823) (lf 7527136358968959959068) (lf 113812943986823) (lf 113812943986823)) (node (lf 16443547813) (lf 9298276025712291807322) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476885643) (lf 3211591) (lf 6789203541226405904404) (lf 11476885643)) (node (lf 11142328850567594852390) (lf 1117004870861127756) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 59928551710733) (lf 927851479636181036) (lf 59928551710733) (lf 59928551710733)) (node (lf 1135039063399416012) (lf 891803992060379174) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 3422773267) (lf 3211631) (lf 7453286336677250744356) (lf 3422773267)) (node (lf 9002839869819446395028) (lf 7896107262643771342864) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1089990970752647314) (lf 9298023804341949300790) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8121147495) (lf 1098997064119607384) (lf 8121147495) (lf 8121147495))) (node (node (lf 12550627475) (lf 117658683621400) (lf 8707745999584586399782) (lf 12550627475)) (node (lf 16980123835) (lf 900825483422728216) (lf 16980123835) (lf 16980123835)) (node (lf 138003407790235) (lf 9298086864632337252424) (lf 138003407790235) (lf 138003407790235)) (node (lf 17249050869) (lf 801715506637062152) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 11074183301) (lf 3260709) (lf 8707691942095406694412) (lf 11074183301)) (node (lf 56628540137479) (lf 927848737836482614) (lf 1098986069003206724) (lf 56628540137479)) (node (lf 4899528713) (lf 7600977378459460927516) (lf 4899528713) (lf 4899528713)) (node (lf 8121016393) (lf 74772159913992) (lf 8121016393) (lf 8121016393))) (node (node (lf 86321394720907) (lf 3211601) (lf 7748515297854340235284) (lf 86321394720907)) (node (lf 131954281660560) (lf 981902379597906006) (lf 131954281660560) (lf 131954281660560)) (node (lf 112713499443340) (lf 131948912214060) (lf 112713499443340) (lf 112713499443340)) (node (lf 16040714415) (lf 97862910869554) (lf 16040714415) (lf 16040714415))) (node (node (lf 46732801155093) (lf 3506553) (lf 7969876235535350530084) (lf 46732801155093)) (node (lf 9076653869361651925142) (lf 9150548910053085855760) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48933972254741) (lf 8855337977568157040698) (lf 48933972254741) (lf 48933972254741)) (node (lf 66528440393785) (lf 6051198663690790535176) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 86322065875085) (lf 918841536836894748) (lf 891806190077001770) (lf 86322065875085)) (node (lf 516151) (lf 927853678659469336) (lf 516151) (lf 516151)) (node (lf 12839492372788973043788) (lf 7896134317226884448332) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 2105535) (lf 882780299929878536) (lf 2105535) (lf 2105535)))) (node (node (node (lf 11208417415) (lf 3440943) (lf 9002920912068589207564) (lf 11208417415)) (node (lf 3825508361) (lf 1135014320964337722) (lf 1098987168514932806) (lf 3825508361)) (node (lf 110514207752328) (lf 8043744272225569259548) (lf 110514207752328) (lf 110514207752328)) (node (lf 16846266603) (lf 76972189941772) (lf 16846266603) (lf 16846266603))) (node (node (lf 5301723147) (lf 3178841) (lf 945837291782946836) (lf 5301723147)) (node (lf 8929043885775664726162) (lf 864770297587499024) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130855776895118) (lf 9150449850652492824628) (lf 130855776895118) (lf 130855776895118)) (node (lf 16443662515) (lf 909834883244310596) (lf 16443662515) (lf 16443662515))) (node (node (lf 1677910035) (lf 95668450910254) (lf 9002920925262728740900) (lf 1677910035)) (node (lf 8120639541) (lf 100059182366744) (lf 8120639541) (lf 8120639541)) (node (lf 119311441649815) (lf 8855355995265201438784) (lf 119311441649815) (lf 119311441649815)) (node (lf 1121531563521802424) (lf 6567779555349635563528) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 778263) (lf 109962102112300) (lf 9002893911361545863218) (lf 778263)) (node (lf 581699) (lf 981902372551442456) (lf 581699) (lf 581699)) (node (lf 106994141370981130044981282) (lf 9298276018015710412876) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050865) (lf 1062924286098538504) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 1138823) (lf 3375377) (lf 6567779557548658819084) (lf 1138823)) (node (lf 10805813393) (lf 864786796906020910) (lf 7969903268128231079992) (lf 10805813393)) (node (lf 8412634141899923931268) (lf 1134992876326191132) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 827461) (lf 1117012562409111636) (lf 827461) (lf 827461))) (node (node (lf 1138699) (lf 3440961) (lf 9002749779680795328532) (lf 1138699)) (node (lf 8633913991695749628042) (lf 1080973874818842696) (lf 1062964968028864594) (lf 8633913991695749628042)) (node (lf 8634058123378647646346) (lf 927841584031383596) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 110016824868412175078228012) (lf 860288694903832612) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10035389081661512712200) (lf 3260771) (lf 6789167521225479897124) (lf 10035389081661512712200)) (node (lf 16443154611) (lf 1116971880478507024) (lf 16443154611) (lf 16443154611)) (node (lf 50033618231379) (lf 9150666023434607001652) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028069) (lf 115455096930384) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 84628054252200188107210772) (lf 107214463729688) (lf 7231952430489609371686) (lf 84628054252200188107210772)) (node (lf 11585104751532957843482) (lf 900819985864507416) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16711885015) (lf 7600977402648716738632) (lf 16711885015) (lf 16711885015)) (node (lf 70926889558125) (lf 6567806576947399835656) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 2483134469) (lf 3391773) (lf 7969759128750899150860) (lf 2483134469)) (node (lf 3557138469) (lf 878301994975412276) (lf 891820484533469252) (lf 3557138469)) (node (lf 118211393151111) (lf 8043645193033766928412) (lf 118211393151111) (lf 118211393151111)) (node (lf 909415) (lf 105015709261880) (lf 909415) (lf 909415))) (node (node (lf 1155085) (lf 3424585) (lf 7748434233061047418900) (lf 1155085)) (node (lf 11745452175) (lf 963883580894396494) (lf 11745452175) (lf 11745452175)) (node (lf 59929625501773) (lf 1117002666804314156) (lf 59929625501773) (lf 59929625501773)) (node (lf 7584211023) (lf 91265841201190) (lf 7584211023) (lf 7584211023))) (node (node (lf 12013707411) (lf 3457393) (lf 7231952429390097743908) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 9298059812248247402512) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327403610195) (lf 9150485880549023481910) (lf 64327403610195) (lf 64327403610195)) (node (lf 16712130803) (lf 5460866824533992112136) (lf 16712130803) (lf 16712130803))) (node (node (lf 14698373275) (lf 136352529055768) (lf 1098969576328790054) (lf 14698373275)) (node (lf 12953493661) (lf 981890277923356696) (lf 12953493661) (lf 12953493661)) (node (lf 137453651968154) (lf 1117002666804412488) (lf 137453651968154) (lf 137453651968154)) (node (lf 1056891) (lf 7305739390291907379208) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1105927) (lf 3424553) (lf 7748515293456293724172) (lf 1105927)) (node (lf 127005338427527) (lf 1080971125167358006) (lf 972885277826285636) (lf 127005338427527)) (node (lf 5973286981) (lf 8855355975473992138780) (lf 5973286981) (lf 5973286981)) (node (lf 8121098313) (lf 972852292678778888) (lf 8121098313) (lf 8121098313))) (node (node (lf 112709673787525) (lf 3342673) (lf 9002893894868871446548) (lf 112709673787525)) (node (lf 32439284441139) (lf 1080983764853276707) (lf 32439284441139) (lf 32439284441139)) (node (lf 129756131000460) (lf 1117010363385823276) (lf 129756131000460) (lf 129756131000460)) (node (lf 7584194641) (lf 882806686598291512) (lf 7584194641) (lf 7584194641))) (node (node (lf 83418980840614172431630340) (lf 3375485) (lf 7453376408669798318116) (lf 83418980840614172431630340)) (node (lf 3825655861) (lf 85764859985944) (lf 3825655861) (lf 3825655861)) (node (lf 64327672045589) (lf 7527172407557188288576) (lf 64327672045589) (lf 64327672045589)) (node (lf 8120901689) (lf 6789068426640514777096) (lf 8120901689) (lf 8120901689))) (node (node (lf 10805813397) (lf 981891931620196380) (lf 1098971775352045610) (lf 10805813397)) (node (lf 1564855) (lf 1080976068271767576) (lf 1564855) (lf 1564855)) (node (lf 778331) (lf 963882476215369804) (lf 778331) (lf 778331)) (node (lf 2023663) (lf 7748524298456525225992) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1122313) (lf 3326259) (lf 1098955282677628940) (lf 1122313)) (node (lf 1333096278577676296) (lf 927848738507571264) (lf 7969939306820854759498) (lf 1333096278577676296)) (node (lf 50033081294923) (lf 8855419025868775440412) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040943787) (lf 1062926485121916940) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731956871) (lf 3342681) (lf 9002983966861419020308) (lf 9731956871)) (node (lf 31339638579237) (lf 79170474541072) (lf 31339638579237) (lf 31339638579237)) (node (lf 62127843434573) (lf 8855337974269622157364) (lf 62127843434573) (lf 62127843434573)) (node (lf 16846315699) (lf 107758515617860) (lf 16846315699) (lf 16846315699))) (node (node (lf 5838659591) (lf 783715955024183312) (lf 1062939679261327396) (lf 5838659591)) (node (lf 66524816023577) (lf 5637505048) (lf 66524816023577) (lf 66524816023577)) (node (lf 972895731106496662) (lf 7896134310629814681664) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 8389615707) (lf 7453223270889304653832) (lf 8389615707) (lf 8389615707))) (node (node (lf 1319063) (lf 13086916652) (lf 1062947375842721842) (lf 1319063)) (node (lf 1630403) (lf 1117012562409111576) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 1117005965339295822) (lf 1876163) (lf 1876163)) (node (lf 2105593) (lf 8707809033486695284744) (lf 2105593) (lf 2105593)))))) (node (node (node (node (node (lf 548869) (lf 3187075) (lf 1062924286098636808) (lf 548869)) (node (lf 1564827) (lf 131948912074796) (lf 9003074055346641010738) (lf 1564827)) (node (lf 97926681115943860034904130) (lf 810733698323677212) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892515) (lf 9298122896727891165262) (lf 1892515) (lf 1892515))) (node (node (lf 40133852274697) (lf 3473719) (lf 1098955282677727244) (lf 40133852274697)) (node (lf 90067113590792198824411146) (lf 1080971125838446656) (lf 1062960569982353482) (lf 90067113590792198824411146)) (node (lf 99740291233317385788735498) (lf 1080959575597105196) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1941613) (lf 891794096455729172) (lf 1941613) (lf 1941613))) (node (node (lf 11745222791) (lf 3490139) (lf 6567788577942053109796) (lf 11745222791)) (node (lf 31339638464533) (lf 7526974222785304559632) (lf 31339638464533) (lf 31339638464533)) (node (lf 62127843418185) (lf 8855355988668131672116) (lf 62127843418185) (lf 62127843418185)) (node (lf 68727597867061) (lf 945864779774967878) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14429642887) (lf 918841536031588368) (lf 9002956954059747770404) (lf 14429642887)) (node (lf 136902151184565) (lf 900815587817930776) (lf 136902151184565) (lf 136902151184565)) (node (lf 48934106603593) (lf 981890277923520576) (lf 48934106603593) (lf 48934106603593)) (node (lf 16980599019) (lf 8707601867903835865096) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1335435) (lf 3178773) (lf 7969732107153134878732) (lf 1335435)) (node (lf 1581217) (lf 918841538044854318) (lf 1098979471933440056) (lf 1581217)) (node (lf 47833655336967) (lf 7084369465202851627036) (lf 47833655336967) (lf 47833655336967)) (node (lf 7852564549) (lf 8855419057754612645974) (lf 7852564549) (lf 7852564549))) (node (node (lf 2885804043) (lf 3178821) (lf 9002758786880050085908) (lf 2885804043)) (node (lf 1351104630041640972) (lf 112155823800355) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 59928820162635) (lf 918839882200645676) (lf 59928820162635) (lf 59928820162635)) (node (lf 139104396091621) (lf 945846088077295652) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10805715085) (lf 3309929) (lf 7748398213060121411620) (lf 10805715085)) (node (lf 101716973625493) (lf 7527109330774125920272) (lf 101716973625493) (lf 101716973625493)) (node (lf 102158438020455122562727954) (lf 7379562420672666271798) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 9298276040563618513076) (lf 134148203995216) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 3959660571) (lf 109964249595928) (lf 7969822193439333613606) (lf 3959660571)) (node (lf 16845856939) (lf 1080963973643681816) (lf 16845856939) (lf 16845856939)) (node (lf 51133398278219) (lf 9150503904843137646664) (lf 51133398278219) (lf 51133398278219)) (node (lf 14020102025499227553884) (lf 7748398197666958622728) (lf 14020102025499227553884) (lf 14020102025499227553884)))) (node (node (node (lf 9463472261) (lf 3359007) (lf 7231952416195958210572) (lf 9463472261)) (node (lf 1026919682161262724) (lf 1080971125033140276) (lf 909834883042984004) (lf 1026919682161262724)) (node (lf 8486466154191170060422) (lf 7600959364060951412764) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911047) (lf 630578720997998600) (lf 16040911047) (lf 16040911047))) (node (node (lf 42334217805837) (lf 3293515) (lf 828743700665794580) (lf 42334217805837)) (node (lf 12953444497) (lf 1135020368882270286) (lf 12953444497) (lf 12953444497)) (node (lf 59928551661581) (lf 981896874993221676) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194343) (lf 93464864358442) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161240211) (lf 3277173) (lf 7969822192339821985828) (lf 14161240211)) (node (lf 101717107859607) (lf 927820693713305616) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327135158341) (lf 1135007169977679926) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880247) (lf 6789032397843495747592) (lf 16577880247) (lf 16577880247))) (node (node (lf 51129237020685) (lf 878300893853155356) (lf 7231952432688632627242) (lf 51129237020685)) (node (lf 138551351525556) (lf 927851479636181016) (lf 138551351525556) (lf 138551351525556)) (node (lf 68725718605901) (lf 8855419050058031251528) (lf 68725718605901) (lf 68725718605901)) (node (lf 1007711) (lf 828737104401334280) (lf 1007711) (lf 1007711)))) (node (node (node (lf 4765048839) (lf 3326251) (lf 891789698207891468) (lf 4765048839)) (node (lf 8486322024707295297670) (lf 918841538850160698) (lf 909835981749305414) (lf 8486322024707295297670)) (node (lf 99135164195684672269221896) (lf 8855364982673246896156) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1925227) (lf 666609717040283660) (lf 1925227) (lf 1925227))) (node (node (lf 918813498284261508) (lf 3293523) (lf 9002920916466635718676) (lf 918813498284261508)) (node (lf 102816619602099) (lf 1135026965952036954) (lf 102816619602099) (lf 102816619602099)) (node (lf 100949364644900102929465358) (lf 7527172397661583638574) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1990771) (lf 101160438980664) (lf 1990771) (lf 1990771))) (node (node (lf 810733704834072708) (lf 3506557) (lf 8707755005684329529380) (lf 810733704834072708)) (node (lf 3825655833) (lf 927827290380009496) (lf 3825655833) (lf 3825655833)) (node (lf 103366625961301253300994070) (lf 8855337980866691924032) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 141303956283609) (lf 7748299118475156291592) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 270359) (lf 98966985670700) (lf 7453313365971596410930) (lf 270359)) (node (lf 11806492703664705568800) (lf 981897974504865816) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1769632) (lf 8043744298613848326220) (lf 1769632) (lf 1769632)) (node (lf 8658067577) (lf 909801896888844296) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 286739) (lf 3318163) (lf 6789068428839538032652) (lf 286739)) (node (lf 1318945) (lf 138551552344108) (lf 7748515317645549535288) (lf 1318945)) (node (lf 97926681115943859833552900) (lf 918820090991181852) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990851) (lf 9150666037728258162766) (lf 1990851) (lf 1990851))) (node (node (lf 110510650499205) (lf 3440955) (lf 7231862348601457147924) (lf 110510650499205)) (node (lf 102816082649227) (lf 927851487487967304) (lf 1062964968028782672) (lf 102816082649227)) (node (lf 129207314784459) (lf 98961684070444) (lf 129207314784459) (lf 129207314784459)) (node (lf 68727060930605) (lf 972858889748545556) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1187857) (lf 3277149) (lf 7453232293481722200100) (lf 1187857)) (node (lf 11363716797751741530132) (lf 8043483056850111528976) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 12396716465226540220488) (lf 7896134304032744914996) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 112434676557187077582258228) (lf 1098987168514957382) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 31338296188949) (lf 1116999919636250640) (lf 9003074047650059616292) (lf 31338296188949)) (node (lf 136351858475188) (lf 864790088797028376) (lf 136351858475188) (lf 136351858475188)) (node (lf 48934106505241) (lf 8043744292016778559552) (lf 48934106505241) (lf 48934106505241)) (node (lf 16846315707) (lf 6789149491433807593480) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 7158066364012550996100) (lf 3375385) (lf 6789149493632830849036) (lf 7158066364012550996100)) (node (lf 352291) (lf 963865988708352046) (lf 972878680756518968) (lf 352291)) (node (lf 98531217821732469624815622) (lf 9297978754052024352796) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676933) (lf 9298239994716249522262) (lf 15906676933) (lf 15906676933))) (node (node (lf 11476770955) (lf 3293509) (lf 765693305882492948) (lf 11476770955)) (node (lf 1433647) (lf 1080976068271767587) (lf 1433647) (lf 1433647)) (node (lf 42336231399437) (lf 1116998268757737516) (lf 42336231399437) (lf 42336231399437)) (node (lf 9298240007368016167116) (lf 1062939679261450276) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 3422724115) (lf 3260781) (lf 6789203550022498926628) (lf 3422724115)) (node (lf 16443154597) (lf 9150449830861283524624) (lf 16443154597) (lf 16443154597)) (node (lf 1089990970954113218) (lf 8043645207327418089526) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1135043461982748852) (lf 1098993765584724050) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 10537361547) (lf 113262784528408) (lf 7453367402570055188518) (lf 10537361547)) (node (lf 9224227823600260169882) (lf 900822184887795736) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 138003407855819) (lf 8043708267617806041160) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599029) (lf 7231925392399170682888) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 10000375941) (lf 3522847) (lf 7748461250260765179916) (lf 10000375941)) (node (lf 6912598055) (lf 878307492667850806) (lf 972885277557784644) (lf 6912598055)) (node (lf 4899528773) (lf 8855337961075482624028) (lf 4899528773) (lf 4899528773)) (node (lf 15503777959) (lf 882780300131205128) (lf 15503777959) (lf 15503777959))) (node (node (lf 81000834017453136398098442) (lf 3457359) (lf 8707691946493453205524) (lf 81000834017453136398098442)) (node (lf 12886327440) (lf 131954482479188) (lf 12886327440) (lf 12886327440)) (node (lf 130305886871693) (lf 1080977167783411756) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943791) (lf 1062942977796333610) (lf 16040943791) (lf 16040943791))) (node (node (lf 15944596496403) (lf 3408249) (lf 7305793448880598712356) (lf 15944596496403)) (node (lf 135801968320663) (lf 1116971880478834704) (lf 135801968320663) (lf 135801968320663)) (node (lf 64327672078421) (lf 9298276005921082507318) (lf 64327672078421) (lf 64327672078421)) (node (lf 9150697582724241866934) (lf 630578720796672008) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10478164982626875817996) (lf 900805692213190684) (lf 9002839863767970807850) (lf 10478164982626875817996)) (node (lf 138551351476380) (lf 1080973869248479256) (lf 138551351476380) (lf 138551351476380)) (node (lf 51132995575837) (lf 9298239987019668127816) (lf 51132995575837) (lf 51132995575837)) (node (lf 2105595) (lf 882780299124572168) (lf 2105595) (lf 2105595)))) (node (node (node (lf 13355786375) (lf 3506477) (lf 7969903243938975268876) (lf 13355786375)) (node (lf 3825524745) (lf 981891933633462330) (lf 1098987168514834502) (lf 3825524745)) (node (lf 119310502109321) (lf 1080949679992766492) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315742763) (lf 882782499154460684) (lf 7315742763) (lf 7315742763))) (node (node (lf 1171471) (lf 3424599) (lf 1062930883168305172) (lf 1171471)) (node (lf 102816619585683) (lf 702640708586242064) (lf 102816619585683) (lf 102816619585683)) (node (lf 113813078204559) (lf 7084369478396991160372) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577896691) (lf 1062950674377728056) (lf 16577896691) (lf 16577896691))) (node (node (lf 810733704834072708) (lf 3408255) (lf 7969903257133114802212) (lf 810733704834072708)) (node (lf 35737953542169) (lf 1116978477548142616) (lf 35737953542169) (lf 35737953542169)) (node (lf 135804250415315) (lf 918839882737614912) (lf 135804250415315) (lf 135804250415315)) (node (lf 1153058410315284696) (lf 9002677715489687502856) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 221199) (lf 107214866432044) (lf 9002839868166017318962) (lf 221199)) (node (lf 2105537) (lf 119852807913496) (lf 2105537) (lf 2105537)) (node (lf 942181) (lf 9150566957436944203852) (lf 942181) (lf 942181)) (node (lf 8658034753) (lf 945830694042075144) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 1204357) (lf 3244301) (lf 9002677717688710758412) (lf 1204357)) (node (lf 2214797329) (lf 878301994572759086) (lf 891813886658396216) (lf 2214797329)) (node (lf 125907840311429) (lf 981870486713892892) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876069) (lf 1080981565829988436) (lf 1876069) (lf 1876069))) (node (node (lf 109960357789828) (lf 3350935) (lf 7748371182666264117268) (lf 109960357789828)) (node (lf 1053944579064422562) (lf 981894683016511560) (lf 1099008059235991632) (lf 1053944579064422562)) (node (lf 8634058124478226456770) (lf 1135006070465789996) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 110016824881924623630630988) (lf 1098959680724262932) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 10035389073414974177288) (lf 3514795) (lf 747687704271306788) (lf 10035389073414974177288)) (node (lf 101716973740181) (lf 927820693310373904) (lf 101716973740181) (lf 101716973740181)) (node (lf 12396716465226540187664) (lf 1135006070466052148) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 139104933028083) (lf 111057050501194) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 48932092846089) (lf 13086588952) (lf 7231925408891845099558) (lf 48932092846089)) (node (lf 11584834533905444192282) (lf 1116991671687872536) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 66526426767385) (lf 9150666030031676768320) (lf 66526426767385) (lf 66526426767385)) (node (lf 9298289549712696230074) (lf 747672311108517896) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 2483101701) (lf 3490073) (lf 6789167508031340363788) (lf 2483101701)) (node (lf 1400995) (lf 1135002774548742190) (lf 9003074058645175894072) (lf 1400995)) (node (lf 127008023060679) (lf 7600923335263932383260) (lf 127008023060679) (lf 127008023060679)) (node (lf 15369543845) (lf 9298276037806919712880) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624369291) (lf 3227975) (lf 7231925398996240449556) (lf 13624369291)) (node (lf 11142328850567594852366) (lf 1135019269370642508) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51132727140421) (lf 109956800512044) (lf 51132727140421) (lf 51132727140421)) (node (lf 1135037413930598604) (lf 91265841102886) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 5570453523) (lf 3285391) (lf 801730898994544676) (lf 5570453523)) (node (lf 1499191) (lf 8043681215233716191248) (lf 1499191) (lf 1499191)) (node (lf 8929206034056095482002) (lf 7896107283534492270646) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147479) (lf 129749620613212) (lf 8121147479) (lf 8121147479))) (node (node (lf 14698111123) (lf 117660831105048) (lf 9002893904764476096550) (lf 14698111123)) (node (lf 12550840477) (lf 918839882200645656) (lf 12550840477) (lf 12550840477)) (node (lf 137453652033738) (lf 963880277192114248) (lf 137453652033738) (lf 137453652033738)) (node (lf 17249050861) (lf 8707664918298619166728) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 13221666949) (lf 3309861) (lf 9002839847275296391180) (lf 13221666949)) (node (lf 88859811120685952352403462) (lf 100066497560630) (lf 7969939303522319876164) (lf 88859811120685952352403462)) (node (lf 48933703852101) (lf 918820091528314908) (lf 48933703852101) (lf 48933703852101)) (node (lf 991335) (lf 74773166686216) (lf 991335) (lf 991335))) (node (node (lf 112709673787531) (lf 3244369) (lf 7969876226739257507860) (lf 112709673787531)) (node (lf 131954281660560) (lf 1080981571400237142) (lf 131954281660560) (lf 131954281660560)) (node (lf 1062962225558880396) (lf 136347495596076) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8855513644349823500462) (lf 972875382422962226) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 46732801187861) (lf 3539321) (lf 882795693092667428) (lf 46732801187861)) (node (lf 9076653869361651826838) (lf 9298122862643030704144) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 64327403610133) (lf 7896125300132025040954) (lf 64327403610133) (lf 64327403610133)) (node (lf 8658034805) (lf 6124985639985762959368) (lf 8658034805) (lf 8658034805))) (node (node (lf 10537361557) (lf 927831143905607708) (lf 9002920928561263624234) (lf 10537361557)) (node (lf 516143) (lf 112155823800344) (lf 516143) (lf 516143)) (node (lf 12839352759550854397980) (lf 8855365009061525962828) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 2056439) (lf 8707745983091911983112) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13355901063) (lf 3162419) (lf 945832893065330700) (lf 13355901063)) (node (lf 466981) (lf 900827140743299136) (lf 945866977925791818) (lf 466981)) (node (lf 118760746303624) (lf 8855401011470265925660) (lf 118760746303624) (lf 118760746303624)) (node (lf 15906726091) (lf 945832893937762316) (lf 15906726091) (lf 15906726091))) (node (node (lf 5301723143) (lf 3211609) (lf 8707809040083765051412) (lf 5301723143)) (node (lf 8929061900174174208146) (lf 900799095143333904) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 130855776862350) (lf 7527172400960118521908) (lf 130855776862350) (lf 130855776862350)) (node (lf 16577880275) (lf 107758515519556) (lf 16577880275) (lf 16577880275))) (node (node (lf 1677910023) (lf 107212047581200) (lf 945846087204864036) (lf 1677910023)) (node (lf 66524279119897) (lf 105557411594264) (lf 66524279119897) (lf 66524279119897)) (node (lf 135804116164807) (lf 9150503900445091135552) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153058410315055288) (lf 6789140484234552836104) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 516111) (lf 109964249595948) (lf 9002902918560800620594) (lf 516111)) (node (lf 614467) (lf 1080981565829988376) (lf 614467) (lf 614467)) (node (lf 1892581) (lf 963883575726997582) (lf 1892581) (lf 1892581)) (node (lf 2105597) (lf 1098953083654373384) (lf 2105597) (lf 2105597))))) (node (node (node (node (lf 1204359) (lf 3440913) (lf 6789140486433576091660) (lf 1204359)) (node (lf 12953329821) (lf 878307492130979886) (lf 8707773031077955321912) (lf 12953329821)) (node (lf 1026930679425286276) (lf 7527055294175667142684) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 827429) (lf 1135026961187029076) (lf 827429) (lf 827429))) (node (node (lf 1006739467) (lf 3473729) (lf 6789149498030877360148) (lf 1006739467)) (node (lf 24741897609229) (lf 1117002671837872200) (lf 1098993765584699474) (lf 24741897609229)) (node (lf 8634058124478159274122) (lf 1080963973643681836) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 110016824881924623227781164) (lf 882795693293994020) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 79724190736521) (lf 3309923) (lf 7231889378995314442276) (lf 79724190736521)) (node (lf 134702322573461) (lf 1134986279256424464) (lf 134702322573461) (lf 134702322573461)) (node (lf 63227757748243) (lf 9298239976024551850036) (lf 63227757748243) (lf 63227757748243)) (node (lf 139104933028021) (lf 118753631862864) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 84628054252196339615170568) (lf 100066497314840) (lf 7305739406784581795878) (lf 84628054252196339615170568)) (node (lf 12550824107) (lf 918834384642424856) (lf 12550824107) (lf 12550824107)) (node (lf 136903762043081) (lf 918844280784126024) (lf 136903762043081) (lf 136903762043081)) (node (lf 68727329366109) (lf 6789167505832317108232) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 4630618117) (lf 3440925) (lf 6789203536828359393292) (lf 4630618117)) (node (lf 88255274414894044026257412) (lf 900827139937992756) (lf 9002902928456405270596) (lf 88255274414894044026257412)) (node (lf 127007486173319) (lf 8855301932278463594524) (lf 127007486173319) (lf 127007486173319)) (node (lf 974951) (lf 107764958093380) (lf 974951) (lf 974951))) (node (node (lf 42333143932939) (lf 3162443) (lf 9002812830075578630164) (lf 42333143932939)) (node (lf 16040452267) (lf 963883583041880142) (lf 16040452267) (lf 16040452267)) (node (lf 51132727140365) (lf 1135017065582231596) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584210991) (lf 1062940778773078054) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161191059) (lf 3482023) (lf 7305739405685070168100) (lf 14161191059)) (node (lf 93696104730989123407757334) (lf 7600977371862391160848) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48933972369429) (lf 918834385179476022) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712130791) (lf 6051162634893771505672) (lf 16712130791) (lf 16712130791))) (node (node (lf 8043618171440365453450) (lf 138551552344088) (lf 9002956955159259398182) (lf 8043618171440365453450)) (node (lf 16980123829) (lf 1080969471201902616) (lf 16980123829) (lf 16980123829)) (node (lf 1126020317460381850) (lf 1135017065582329928) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1056887) (lf 7453313342881852227592) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1006706695) (lf 3457321) (lf 7969876222341210996748) (lf 1006706695)) (node (lf 819750800901554310) (lf 1116992774085738550) (lf 9002983993249698086980) (lf 819750800901554310)) (node (lf 4899512329) (lf 9150503880653881835548) (lf 4899512329) (lf 4899512329)) (node (lf 991345) (lf 74772965220360) (lf 991345) (lf 991345))) (node (node (lf 112710479126669) (lf 3162451) (lf 7748524305053594992660) (lf 112710479126669)) (node (lf 63225878470707) (lf 1080983764853276739) (lf 63225878470707) (lf 63225878470707)) (node (lf 1695823) (lf 1080983764853276716) (lf 1695823) (lf 1695823)) (node (lf 13577380161132323242064) (lf 882806688410271800) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 83418980840616371454885892) (lf 3391869) (lf 891802891542118436) (lf 83418980840616371454885892)) (node (lf 31339772813337) (lf 819740897712504856) (lf 31339772813337) (lf 31339772813337)) (node (lf 64327135043605) (lf 7600959383852160712768) (lf 64327135043605) (lf 64327135043605)) (node (lf 113643749955258445950812216) (lf 7231790284410349322248) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10805813389) (lf 1080971123422527516) (lf 8707836073776157229098) (lf 10805813389)) (node (lf 1564847) (lf 1117004865827602456) (lf 1564847) (lf 1564847)) (node (lf 778327) (lf 981896874993287244) (lf 778327) (lf 778327)) (node (lf 2023615) (lf 7969885227341442498568) (lf 2023615) (lf 2023615)))) (node (node (node (lf 13745036271623) (lf 3391797) (lf 945832893736435724) (lf 13745036271623)) (node (lf 1400875) (lf 107215269298240) (lf 945866978596896842) (lf 1400875)) (node (lf 99740291233317385855918146) (lf 9150566931048665137180) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16846250187) (lf 1098955282677751820) (lf 16846250187) (lf 16846250187))) (node (node (lf 11745239183) (lf 3359067) (lf 1062930883168403476) (lf 11745239183)) (node (lf 31339638579221) (lf 1116971880478343184) (lf 31339638579221) (lf 31339638579221)) (node (lf 44535523155985) (lf 9150485879449511854132) (lf 44535523155985) (lf 44535523155985)) (node (lf 16309182643) (lf 1062957271447494724) (lf 16309182643) (lf 16309182643))) (node (node (lf 5838921751) (lf 878300893047848976) (lf 1098968476817162276) (lf 5838921751)) (node (lf 8120639513) (lf 119852807585816) (lf 8120639513) (lf 8120639513)) (node (lf 1108004270019068054) (lf 8043708263219759530048) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 8389615675) (lf 738665111048454152) (lf 8389615675) (lf 8389615675))) (node (node (lf 1319055) (lf 117658683621420) (lf 1098976173398556722) (lf 1319055)) (node (lf 1663171) (lf 1117024657037197336) (lf 1663171) (lf 1663171)) (node (lf 1876131) (lf 1135020364117213262) (lf 1876131) (lf 1876131)) (node (lf 17249018049) (lf 9002956938666584981512) (lf 17249018049) (lf 17249018049)))))))
set_option maxRecDepth 524288 in
private def p38040 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46de09791bea14342848db42bd857a02cc14c53e7905625229f2c1bb02e14f8e03c864f08914ebe0838103005d10361f9840ca4af006c2fe8244a36718140119342a14b429429e85570aa64352852d0a50a96151c86b50a5a1e6157c92b4d279a4e0de49d74d27976a0d9c6934533880214ca850d0a1214a157c8d950a18a96151c85053b78466012c9db85f704894f8610a93df834e07329eec54b24b14f6e0dd80fb041921164528844a7b306ac3c1851d0b55107e026841ea7af1b1c362861492a3254c4a853d586fe0da41bd8b9aa7a70124048537d8c6e4df29e8d0dd24be14fc92d53cfa202498c2a4929ea7871f443eb87baa37f0fcc021815d27021032299c6ff0a6534ce69993c2a36f429c8df8549236d14ce0a48532a6631fd499893b50c2916a60d4851d0b514f361ff86830c294f2e302802304c94f2602593c780da02429e2c66f014617d4144892110cf225c4334d3386f20d9c699442180b210829e1cba906c22f029e0c13f0a694efe00d802301214ef69da93b6a77701240b493b9803e02429dbc06d04c94ed632686490fc50b8e11882e2a767100409f8532a6631fd499853b1880214ca9d7cb9d06c22ed29d6c63104894eae0248096a0eb0d5c0c28096a0d341a483a84e120f948fe91f924b09c249529d4c0f105714e9e34180b905354e969cb828a850f08bc0518286a7471b4c367861488130fcc204428b845e028c14553a1900217aa9cfcb31188a0304659539b88be115491d5073a0e64e6c83084ad21094e6e839939b0956418a9cec45f0c3a10329cdc4b120e741cc83884c320b14e6625f84bb0952491a9cbc86110254e563eb87cf0eed4e4e1ed86f10dea0eba964c3f70ce24b249c65391896612bc930538f807e4e2a9c6c22f01520a2a9c5c623081d22be48a88ae848f18dc02c8246a71304c4020830d0a964be4979d2f302b920ae48a882a84830144120538786fe1c429c2c62d0f721c9a9c1c3f3098a071c97e9329270322c4416c89710594dfe3ec87cf0c621b929bec05904894dee7fd90090a8e3f529bcd3790aba15147ff53799ff6152c80453778c02180c3cb53758bf217ec3cb52b98c9e4ae29b9c15703994dc63ed87d90fae096c1ac820905894dbe3ed87d904ba0b129b6c10109e94dae40185e8a6d31fa43be868d0b8e1e9c36f893b92be258449d53578fd60f9a199c23306664d5a9b3c3f30972188c205536585763eb29b1c6250cde08bc051931105124d864308850a6bf21dc413535d81da1fcc3f1535590064d529adc1930aae05729acc0a9051121de4ac8876864f08cc193935780aa091a9aac2270bd54d4e080812aa6a34d449298627252d4d46310862324a94d3e0a48536867b0f5419e534d8072102a131c23500f20b0c131534b86824ae29a4c0b109314d1e0d981af09314d1635c802f035a0832438c96d10e14b6e100820b025520f64b0883c8f0f4b6c46540ed8f0e1e1430a40e981d200540765343846a098a9a0c0b109354ae611a92b8a67f06a42d652df82164b7a99ec0b109394cee99d9253098a41ea99dc4c30992416a99cd0792526131c928533780a2091299ac78303560e6a999c3db0f264cc636287e2a65f0f6c3ca87e2a65b1bfc0a482f4a6571bbc30a873f0e554ca6182855f025e057a993c37906ce34a2992c64500ce10ba991c12501214c8627092208ef31e2c3f147758ef21f443ba531f925a214a98ec7890f754c6e475896d105d4c663cf84c90d394c5e40388a6a62b17d4494895912314c4e3cf855d0e254c46115803d054a08fa987c66d0d314c36023812501cd4c2e33782a30d314c261d2820ca60f22ac496c94d12594c160ef81d904194c0e2ff85f90531202e40589470e254c063a6818906a922fe45f8959114d4bfe00e801501294bf631380430abe103a97dc54b0262057a97cc629061a08fa97bc74d031215fa97ac15f25e72154414c93710514bc645f895910254bbe029841ca5db071c26480d2a5cf20dc48b895482e31e242dd416b82e2005c0b5409b815e038a04cc09b0026026234fc3ff25cd1a6e34f85ed0d354bae09c8166a5d319b4258869ca5cf1a0c05c849aa5cb0cbc19090d0a5c702bc15d8298827304ec09c820ca5c321dc4ac8942a5bf1b5427a441b87f6106a96ec077005d4ad611c831f256922ee48a88baa5b725b449c52d992b222fa459c3fb0841201e40388b2a5870fec96151238cde19b4891486192b2218296bc32325a54b5645a88c0a5a70fac1c952d184664b42472c80b11c9001e0038001124b1904216480990122492968c32d048122d640488b4a59f08cc1938240a59b230c4a688e2a5970fec20f52c989064b1e4078864a58b22fc4ac8928a58718cc21048c78466090243cc13d02dd203e40788c6848b08cc122485b92b2216a431c879129a218a124c23304914b0609f816e904324fc41046b98306061c01746b58d7217e435a52bf830a060401752bd8f124aee0d985baa57301e413241f783ee07bc3bf839d0f4e4ade445896d12b90fa61e883e88e5f030408a47298e5e17ec39452b5827a1bd417a52b3835e06cc24e52b18c361d6c38652af8ab2150491652ad889e117c22e8fdea557147455552a980e201d410652a780a64a9a019d2a9255600cc01b900ca5574aa47aa803d1e794aa601a803b00823cfa953c4cd0841) (ReplayFast.packedGroup 6 0x50ee0d585aca87310cc30a543380da4d0a9fbc80128194e4640085e89a430de41f24cf58c5e106264ad41f07d130960bd81a0972f1fac1f44b21992a20049f68c25281a17942f48b210b0a083c1138cf5172e0de4a078085113a20cc9fb81a29a3b20049c84d1b8c62090a684c1b30b7933fe044811a992b342464a8d1d0fee200c6908cf52866346c3308cfea86f193c2234d1b8442179c2c2859b172e346c1bc821902f6257c44e88330342067403e8085029a2c8406f81e3286b08140955433992a200c3fb83cea86306a42e58d158efa16b2684cd1d192a34243fb88031a421a3467a8b97072634541bc85cd0d6a48caa17c89712cd32569f68c94a84702e426a4c95a81a2c8468e939119ea309410a9427113a20cca1788a110463254a11542f8bd217941128585172e2c841bc80850a1a068467f817b0b36346aa16c77f0f4e07dc4ae8871056d50ae0de87950b7950a60a981cc9073066c41c8908a84f0854a12c7f107d1508e08e8085172d508636586e4a83f208c450541d87d20ab4436889ea837069c0e75419816203aaa0bc6bd084a13a24a0c8a31281505640288a6992b030464a5413839a504641e8830a81f0de41f1540d844a17a2a05c837114150260d4877d280f14742d554058d820ae2a01c8211081500647288aca7ff1df42d553ed844217a29ecc2210bd54f56457884ca7a3219c42753c582f606729dec08501820472034c06900d608329d4c80d10994e760fc891e904b046436f882512814e461f685e8a71f1b2427b538b808e038c9c4c01d01214e0e31393eca6c71b24372535b886216029acc77d12494d5e079811aa69b012c463533f9eaa152c7c4533b82921bfc17b5331846a4cc299cc22f278941d61ee9074a65308d49de5319a14a4f422d4c5dd0b514c4e01a935aa5db00ec97652f98c424c4a971c62126314b2699d93388e5f084c3974d338bba4f624b9c4b5272125c6263938e92df00e49ce496d81524b224b5c3d7275125869ea8d3292bf0f449ab495b84564e224acc3f32715254e1529362929b0fcc9a6494780864e0a49fc67126b124962ee933e922f0fd4492491580824be2483c0432651229611b92e285c308c417042b787ae0ada146c22f05190a261178288890f0fdc243442987ea10a2217c3f5085d0cfe1ea833e84af08b412b42b987ae0ae2159c3d70565120e1fb848287330f4c1cc42b587ae0ad211fc22b047d0b9611882e487cf0f441f343e587a20f921f1c3d107c5102e1f9840a880f0fcc203440f87e6103a292c3f90a4910ae1fa842a885b0fd4216452187f21482294c3f90a51148e1fc85228b5b17742d644e78bc2139a425c8a51095228e45288a2912b229444a4889914a222241cc8a510712096452882483f3245c0fc4843922e210a468c91711a1225e48b89069047245c4114837922e20da008c8970021216644b88589037225c40d487d912e21f2406c9151019244648a891091b7245446d4819922a2062473c91511cd24f649f893c919f24fc467486d927e21b242fc93f10bd22064a9888091df254c47748bd92a622f249bc96112bd24064b08900911b2584446487f92c221fa435c96110d524764b6891c902325b440848ff92da23fa475c96d11d5232e4b688ca911725b4445488392da220a49ac937128d243e49b890e91f724dc47d490d929a243246bc94d11ad230e4a688c2902f253440b46c392b61b0a47bc95b11ed23564ad88d49233256448c480592b2201246fc95911bd1f364b987cc924325bc3e6491f92e21f3248ec96b0f991b0e49a86c28beb24742fa491b923617d248cc9190be9213e49085f4909b247c2fa41f9909a07e2425c84f03f1211e42581f89023211c0fc401190220042406c80d002120164028010a7fb137424e53cd80ae22ca1cbc3d3072d0e6e1e9839a873b0f4c1ce45ab8bba16aa2b4c5df0ad1159e2ef85668ad7177c2b544eb8bc213aa274c5e109d112061fb8480890b0fdc242447f87ee11fa293c3f90a4d0af611b82bc883f0fec20f442187f610829e0c23727994e3620093c0a697193c9a54241846609029b7c6712719041e083936ea68f0ffc9a3534987fe4d229a7c6ff269d4cf61ff933ca5fb0fcc97e53118c4a4c4299ac3d326694d061ff9340a64b0fd499252ef87f64bba967c055259d0b161ef82c4848708cc1214295846e0a5214cc23705310a5e11b8296a54f0ffc953441d87f6107220cc3fb0831127e1ff849e89330ffc24c449787fe125a1a9c3dd06a50d5e1ee835686b30f741ac452f880214ba1d7c3db075d099611a826484c308d41304267846a099a14dc23705350bc611c82f085eb08e417a4537880214da298c4010a61097e11a825e888f0ff4223435187ba0d421aac3dd06a90be611c82f885e708e417942f784720bda14ec237053911261fe8448888b0ff4222444187fa1102221c3fd0885126e1ff849a893b0ffc24e4535880214d2959c3ff25654f8e1fe93e2a79718c499b53a7846e4e9a309c61327950cce31a8332848f08cc123532d84724cb2980c3dd26014fee02b92c2a7f325844af87a4a6bf04bc171935f02bd4fde0a98d149067254c41953f58dba450a131c64f04c5212642481f8a7e7010c206485d92a62172478c91711e122164a98884a7e34b8417153efa7d21c429f6c71127d710349f4c8af1291)) (q (ReplayFast.packedGroup 6 0x583e18982f4a03b09cc80c501ba0360c14186901ca0371ba409883f904e609e480c901d205609949a18231066e0aec171901b10ee21f43378943109e195c388518fa31e3d4c13c902ca31f583c8c782792015583e09885fb0062005cb078f892c224c4442b882b02be584e0e39008ac230c047dc961104da3e6ab08c2fb060e0bd41a08fcaac1f583413c917eac1b13042318d9e890712d4241560b86820bd2b02c30d04561ba409883f9100a00444a188e92c095826416815cac0f1ba4098822b054a0c3448a885110aa237c49a96058a4a1c442b087510b454bce9799310ac07131c20555078e9a541ab00c045047d57fe01280eaaa7b0f6c1ec83252a7957f6116825104a64ea2afdc46d0125523e10a948eabf304dc3768526abef565448f55f58c5a1cb2af9c6770d6d57c63b5872aabdf1dac39455ed9146255aaf5c935125d57a617295e790fa213aaf2c7ef2bc71d7c4ab88a307cd57863f783e680c708b405380630021577e09f8168abbb17e4aedc6090e4957662b68446abaf005c01280e6abab19bc34c55d3803a039aae8c5fb0c121adaac4c4cf2b114b8e33792e2ab9f169c24255cda63e1a62ae4c0612b9123ce42588f32a1d572e054867109c2120aae4c4e10859571e3ea95c5840217a2ae1c637266d4b5696a8482ab832064aa955bf8de64ec2adec67127a24dbaaddc36b06fa3262adcc6010d6d56de0098244ab6b1b6435a55b38c5a1c9430486aeab6317dc30086b2ab5f05eca8295ada5ce0672ad5c9350e2146de2af91b6ab53182439355a78f721cb2ad2c0a30199568e1ed83df2b431a0c05c829cab3f129c34c559d87ba0f644b0559b8ce2120aaccc0131165564630d83052b21565e47288b8ab2b178407c81f8ab272bcc1b28af4ab231bacaba558f91ce215aac6c3dd07be562e327807904cd562633b933cab0f18bc459558588d6107aac1c01d01c956060378096aaff52340e6557d8c8210a2abdc56d2af301bc2235577815219c424255758eb2155c388557389a222caab8c6f30e4955be0a486ff05f155b633b86aeaad7013420e556980a622caab3c81701995596268841caac7365c1b58d30aac318d4122555f852e0a542fc80150489557665783691931556e6578363194155661ed83df28dd4e1e375812f2ab20b8c43d88771056250c9c3815caab30d9c1b4955782ba4f9c38855558dea0bcaaa9c0a301a1205e40b8852aaa313d4224554f8ed60e32aa6c4550c820184217554b8c66107a9d9c56d2765552637681370a49551e0249545827e05b2aa1c6332a8311bc20f553f8dd61c42a9ec7b9078d54ee0258635049154e61ee83df2a6f01b412f550f8b22543aa9ac3d30efe2472a99c8831131046610d8118aa63147423e952f8b8249fa37cc6fd0df154b63bf87a6aa57431c913830d228554a611293a0a873124ca1c52dd841a051c96e5527884611d2a92c1bd0f2a16eaa91c0fb01fa00baa90c7fd27b1547e3fb85e8aa3b1cbca8dd41f07cd54660d3877f0735545e113936aaa2b08942f555138e7605fc19f5511850251c2a87c17b0e6e15a2a86d2bf005e0ba41aa550b86d605e439c833eaa131a3c3d555078312160aa82c7370ebd540e8398973248e131c9434147828e050c1064ce58d221a346725501970a1a345c054ff8d223002a7ec139009205a2a7dc3db03620832a4ac1090d925252a7cc0872909528e14c86cd294553de36a810b09ed53d69f4870ca9e7077409c54f183160832a77c88d113553b605794eb8cf20a629b9c1a90b8a4dca49cc91d127153a602380e2a9cf211c4198198a9b7536c0db82f0a9cb18b439354e3810e0682a6dd32d29b60bcaa70c6810535537e0a88211039953763be87a6a98353040e654db8dfa16eaa6cc0490125535e0c08350a9ab06242c054d391121f32a16c2812859534620083ff0b71533e24881bb0b79533624494c6a99750440e454c9836e0832a63c7cf0fa616f4a62c20509e9530ea2181cea983210c4495445834e1dfca2281cea97f20cc42354bd8efa2494a1787a6a977510c3d254b9809e038aa5bc2050b7952d601f840b29670334a58c81b116152be09c816ca95b0124034802ea95710c427854a980d20242a53c04d08355296419889d07cd528e34184f4a943192c223549f8d561b92a4ec04902d9526e2fc86090e55526631a8242a92f231c12180152605525621a84f6a9273dfc1368f908397054c0e5549184424e42a47c3e9039e523642188a0a917516c20648258d1a2092a44c7f727d9521e03e8474a68b036c9a241ad835a06bc017548582f20682a41c6f327655206106834b05891e1e3c384e6927324e436f547f8e8a1f8aa3ec47d0d82139a37cc6f90fc551ee36082b6a8f301541245477a56613e2a3ac80f1099209607886bf104951ce3ee82c4a8e3069c3bf839ca8df19e414b546d880a4902a35c633259551a63f5946787d251963d39463926e226aa30c2810739517e029841aa8bb1fdca06545b90b222c2a2cc78308fa16b2a2bc3e728ab502c0d05453a57e0d5aa28c0f909d1513e3ca85bea89b054c0ce544b809e039208cc3e9283e0462a24c68d0fd2174c0d4877d08fa1e9ca1785aca88f20f442454458f4e510e4228968a88302f4152829f09b24e9c8ed543f854a40eaa1ec1ab0f060e7281ed03d054a477aa01d4030231) (q (ReplayFast.packedGroup 6 0x3d943208f6d054a1ba4314822b07f209b47ab901b0cce19bc4338f58a0374c547f141f7809a015c0fb90058a863daa0fbc059009a015c7aa81f71eb20a7c6618057009a3d9425f8f6a83ef013402b80150a3619e40fb8f63093a19e4a92829a89cb0e7c14d41f7809a015c031847b0a36401c3d885b7200a3daa0bec1f702fa13927f0c5a12741397e3ac859882fb013402c817d0a96018c00a851b1f0a071c7f0901b2272127495e8e5f18ad44e67c2851b1efa169c2598ddf22431e242db501b9f0a146c33a86771efa16dc802c5a70966377a7f0cf850a36397c35b86750cee3df42db85a71bbd397e25f8f7e82fb152c374813100c60134018822b061a18a40be92fb104e20a441588df10aa252429389150e260a7c3cc86b70cf219dc7d485a71f4505f6314830d0456152c37486870262018c20c804d006200541fc81c50386071c7308e5f200a401c7d4829f0146256c48a885110aa237c40289350a4a149c0be87130e221df43f385910f4e40044b3846903f201947f050078cf21ada802c1c70c520c3411587990e26252c42c8915053e031c7d48d031fd719e41dc829a9f5719e43594f53844a50d279ec2bb29d51396026851b26f2013402c8f8903ee018c00a8ff709ca3fdc33c86771f5a3fb414f84a9198513962728cc3097e4022272c29f0d6e3eb4804829b038e12fc1dd8c56882b19dc24d41f78262013402c8031002a10542a581f71f0e1394471892d1e7a13047bf4f3d80b201347c38f3d0dba3dfa79ec04d00b200546f0861b1f0e3dfc79e8f5190021b9279ec6c90d961b1424d8f7d0cae0a8c14c8f7289cb01640268f870dd2005400985250a4e15842d28f7f09821b746f088010dca1b2427284991ef9139636486c70892374c2708f7a83ef07dc272900690a708ac48a829f04da3eac7cc82bb053216b6300934289cb0c34115854b0dd204c40e392fb104e20a446f88550a4e24542d285a7053e3fac7d584278d0612720fbc629061a152c374813107f24c4497981f710a2215c42a85250a4e4b6441589350bbe05ec97d957525f21c4c38881c503861e743cd875b0ea606844178e5f11fe247440885ad09ca120a20ac0630832013402c8017002a004c8058f89054a3fdc2608415200a11a47f2864104da3e6c21382a50c320fe413b826526863f2c1a082af26ca3ee43769338884f3fdc15286190c02180cb08931110a624b47f1866f1f5a4d9414c44158a7e330a031c053009a016402b8017002a004c2fb86170bf217ec319862f082e105403184270a963cf4805933f1ea65844152931110a624b47a885f31fee3f8e26086dd0d313d469888853125a214446f82a502623fdc32b8fed093a126c2d285290ac2111ca7b826d1e934d0c7cd4f3d8026005c21385450a9609e48c64ead84e6446a48bc0a5096a0332213c5f707f2245c7b68f551ede3cf4374842704da3d5c9a182af0576254c7ac4917922e2a9e13c909c922f150c13c9098917706cc2df486785760a6232bc66d0dba567a031c01700c6195c43382792019219e43382792135219eb06827921291a2618190ba8907029433684828caf185c1fc8f6d1eaa3dbc79e86e9084e4c4442a89350e261e7c7b54427845617ec30b82fb06060c247ad8f5d05ea0bdc1a08395073e3d5c7ac8643017f19bc9e8828a80c717ec2fc86170bee00c400b8015002604c48c786e900c602fc7c38f3f084e23a446f88671286195c17d83051eea0bdc1ca839f05163dca32bcf870dd217d697c8f84884f0fe429285270ac21694223849d1ef63df432080a50cda12d46cf8aa7084e4ea205fc6e902620fe405f8f5103ee149c2d2849d1e92169c7a741f7861a08ac47488e511be21644a189150e261c4432b868b0be902fe186822b0dd202fc47488df105a21644a192fb122a1c4433180c71b3d02fe05f86e90262149429385610b4a111c24e8fe31fd6158c05290032c0a109c6cf84a91fe902fe18686e92c0e4c4442a89352aea4be480040638c2e17dc80d891704f21ba409885f90c2e17dc1fc80632c1a1a24118830503ee20ac47392fb2c3211540308d9f017e2032344d60d226d07de4a486e90e221d4403187132aea583409883f90d12239489b823103ed1a2629285272c3215842d2842322c507de32b86630bea1a246cf40638dd204c41fc8eaf1d5a44e4182912105c60b9445d89490e2655d438887e70efe1d443a9916f11d220b497d815d038a070c0e3818d0f4e258c4b3888503f207dc031875b067d22ee37481311176239c29285270ac21694223849d22ce45cc8be915d8c821154ae451218dd204c443d88771056239c4a193130e221d448b749178bee09e413d8273122e452cb0a9118922f09cc13d86e9026217ec2fc86170bee58348ae891705ee44841a09142a2bb17ec2fb82f504ca44861899108922f09cc13d891707f2457443288e70a4a149c2b085a5088e1274890515d872a0a2cb0d834126860aec88e491788aa01846cf84b522ba127424d85a509be149cacb8916a2bb45041a0910ea2430e5489f916722ba0d041cf84b5221a44845538643054656f2b0dc39522320a2c1cf9104851719bc151828aac3314942b0844722bd45be37481310a4a149c2b085a5088e458e24e85a3231245bc8b184b52c2f11546cf501ba03609e413d8273203e4064b0ac34104c9) (ReplayFast.packedGroup 6 0x1bac171564d889e4fcab25c5391c2959262b19548ac8f25443af56458c6a0cbc12156438c5a19e4b1c56418c5a4e143dc86090d6158fe19292d2ac7b1b649e053f1825e1bac9f89590a6c308ac48a9361127d191631a8644abe318d419495f0ac77009424f553b865e54eab1cc7b90d6158de1528656ac6b0784a5c56338cc61c42b18c44b259558be0258244ac5b112c04b452590ee08c448c82e50cce1492b15c047024a0252b0ac34105ea007cb0a5629809a4cfab13c043081a229c43b812f05c6542c8df562587d60e22b11c04f03c2026ab10c0af0531587e33c88a4ab4f18b4ad3561d83c24f9ab0dc1e102d558660369323808e4c8aab2c62f00a65592b09c053259557e602895f8ac1b248c332560989c236c2b03c469259558161968240ac0352940ce55f98642231aae7c0512ac1572609b86ed2bd156f6012801502d156e602a88c6ab3f22c440d95a4a63f1a6c98f9310aaeb0bec0b5557387d60b6435583cea97f04dc172442d89c210b2a3dc40f28f352c406852f5a5ea22a2a33c45f129950de191816aa86b0cb431b9478a5a3015496853e787d60c8c1e753d18cf20a6a9e0c3eb05b14d96a5f819aa69f012499fc06d012d4ce633c86b0a627187c01e823ea5eb202433252f38c565802322c329048510b6033864508594b8e029862f2ae54af62fc829aa56319b425885a708fd463e40588aca2df17dcadc51398c5e4f3280dc4af081d4026207945b2c01401615192e2a0075824458500181721a0c24f4fed8dea0bda07bc01d01c503d607a80f710093ed6a3187a29f6313142074fa3a7ce1c4a7bac0f928f53da647b88a89ec71fc41f24f6188e2025a7adc401269d3d663188f578642090a7aac04b27593d263188e5b865a51e24adc677092d252e0378442924b1ad4358867709a9218e3fb93d890ab1cdc0bd87ef06fa0f9c44e883311de068422a856a90a71fac3be9466905301e4a1b48278ff61dda3bcc7f50ef118ee0a393b08beb1ff4a064525872a0a6a242c0a50966573a145c2a5122907de1728863051505f60be8303060a3d520becf5b061a3dd205fc04d0a3607dc9bc8059009a02fc7c481f7026205f42508031002e005431d86e70dda3ee441484851fda132c8059009038e17d4292881305f6218417b8395073e209a414c2a5053e402c7d6867909c9121605f804d03ee584c05280bf009a00c431d85f302fa1284068881325b212142d39008904f0a2c7d6463b809a02fc4138fad0c763fb402c8f8903ee04c40188017002a20a480481c70b4e214c0af482985f60c047dc839f05ee182414d4827809a02fc31d8fed00b23e240fb817d094200c414f90090262071c2d395530a4e237c409463b80b2013405f8f89045607dc098817d094200c400983f90996402c80482a50c4a071c29283011f7217d44098861104e3eb433780a305122464157824f0c763d22413c0150d0613922fac1c72aa63eb41cf93a68a4b4bd498840bf83ee04c40be84130942013402c8031002a1ba42a580bf099617d4115830d0a4a071c49292fb104e20a443b8855122a0a7c7d1867905360e541cf82e51f611496314830d0a961ba40988f5711d2252c29287111eb205744ad8827053e21dc72d4f598ea215842c885a320013d5e186822b0dd204c443e8859122a0a7c72dcfa90cf20a6c1ca839f05ca3ed2492c54b0dd204c40e385a725f6214e293870191be209a2fac1311efa3e140e385a70a4e238c48685d6817f07dc374817d009a016400b83f90e02180c31d88531f0e02fc374804d00b200c42fa894910564bec0e38f848beb013402c85f4817f188417d83051eea0bdc1ca839f1ee608bc05f48538c76152c37481310826013401883f904560c3431488532c0e4c44979885110ae215446f8919105624d429285270cd219b433592fb25f21c4c38885df124a1e742c88737112e396c48f48538826013400a801310a51c060fb817d0826013402c801500261c047c388538c520c342a586e90262214c428885511be24d429287112aea15843a885a320051c060fb854b0dd204c40be8413009a00c43108701061a581c98892f310a2215446f89350a4a4be4388859120011c0602680591efe013402c862103ee05f420984a100c6014c00a80130a361b747c2879f1eae24bc34d82a30e023dca7abc54b0dd204c449a88e50e1a14943a887590ac2168c7c1470189b21a0c9e0829b05320e9c1cf82bf0e023d5c3a284469eaf0af414d84f71237549424f41f7809a015c7b786e900b23d54314822b02fa104c250801500260fe40fb8f6d09963d8c7b580a50b4e150c7ab84851186238c48d85210c7619042b084471ec13d5e37486670ce23d6414d8395073e3d6c181813705ca57e4473c8e710f507de02680571ede01647aa817d08260a940fb8f611ed6150c7b28451196d07de0268057200a016402680571eaa0a9437486290456104c250801700260fe47b286dd03ee406c3378f591ed61e7c34d8933125e216449a931125620bec181826d1eba3d6c7ab839f06820bc20fbc2a50dd218a42f8863b0c863f8c2238f57125224cc2b088df10b21494988813706123d6c9a58f5c82fb018c0268057083205f47b781f71eda44e47b084691eca3da426086dd0eb214f46f18de122cf1fec3b791638fba1b9289cc059009a015c7aa81f7002a)))) (q (q (ReplayFast.packedGroup 6 0x11f493d576f8fce5dbab9bc5952e6d342e34786911a155dbe108859502a61c14bb1576d8a5616eabb5c9a506d6293a466c4fb2eb1119e2818217010e119a45ec24d2a25119e212817b0b2651444668833117a23bc0cd84670a92159abb4c021088957b610a895f2bda5d02ba4c7e70e0a5d22648c4fb28d920460d4881083db08440f683e6991b323423e8c90aecf07f42f4576582a608642e8895f03db22744508833108607b2bb1c1790e7256b2bb0c36f16415d7e0fe857eaebb1aacb2953318fc21f643ee93d7266208dc11c9752aeb70d541a9818526855d4eba98358ae471744b91575982a6101486957578c161b5aae4c2312b915d562d09514aea7080c1d7575182a656b2ba7c6730d615d3611a823906a55d2e33e962083db07b40ce5749aa6a1dfc4ae87a4ae8f177ca04877d2e8b240449057438ce61acaa0bc0f9282d5976368965cae831f9c382875eae7f006c01480eaae7b1f84b9dc13902d158061b79600ae73173c3f687050d1a1eaca3183e6ac030864b00573782aa1c24ad6560182a25802b9ac04f02d156ee20083fd0af5556eadd955a932f26544cb8614ae670bac1aa4b7381a62dcc5be815716b95cc6379872aae5f1dfcb96c7050f495cae12690a0ade71604b79857aae5302cc14c57279bea1c246855725a49e113c93557238f4a510ea2181ccae4305ec899571f8e162c82b8ec07d2a4d5c1e4a889370e0e5c1ab8dd217089e4832b8cc0df09b9499631b863524c95c5606381532e295c5e0a981a2a82350440cc55adab5a1d7ab8ac6950ba6068ca2187aaae27030c60657118b364e82b87c2e726015c3622f91d0ae1706241ac56f7844e547a848d09108aa074a647c17f0ad1308eb7b8c8f18455bde0a881531a25323e0aa8c6e980f1f4c3ee96f681a7323c0698c06991f05440a98c8eae131f4c3ee83870ee15af61c287708d131a248bf9095060a44da0e9c1d32d795c1e3d187c30ebd5c163ad907cae073d2c22f905aae030ed41df82f6a9a70f5439d94d32a255bfe2f496fd83f616eab7dc51d0ad15be6b7c8dcd0b263882b7cc5970b2a36ea6a6c37d06c63532b7bc5a10edd4c6e98d81a0adeb166ca6a56f3830614d2b78c4050b9e41828ffd1ff22a15ba62cb817b2dd159ce0bc9672addf16f42db81b727615bb60a8939aadd7502cb3056e9884a532e39b856aa17305e40ce5091a17242429cdc21129960672956d39b25595b9e4af946329b9453e22f8455229d5b967bf845f22a15b8e022840eadc3051410656df820202b405896632d7213ca973c1a125ce1d7ab6ec18906ad5b6e2ce8776adb307f42c056d783fa17aa58bc50d0a022c5ab5bc1452d6d5b5610a895ea987240444d41e78352530ca6e41d3847605f47b783011f7107461cf8334834707440f281d2833f068c0f3819e83db07b40e656d3978a35741be8da6ada30e7c1e556cf9ace34ec1b18bcead631fbc899545786fe2efa899c21928ad42468b49091060a44cab4cc0ad2d6140aeb4c9159097640aab66c32126995b2e6f0868f1bc95b263478d78ad8f1a3c3488da8ad8b06f41d756c380f24d0ab60c3250ed60e4ab57c0752d5d5afe9ec80e8ad7b05f47c455338fde0864a9952ada55a3f4ab5dcfe5089e3f62b5cc0770aea111ab5bc3a105ed5ad600a801d012d5ace39c8179273901ae036806b06b103de00980f6ad630764071569d809e5a72b57c34704c95ab62c88c24ad5702b40ec80eaad532214a8947558eaa2472a99d50b2a660f9ab53c36516e95a961d2829a992f325c3468c8aad471a3465856a18e765a7e212856aad3b07840b3969b804a038a069c1551825033e0698003019d5a6625c84c120415a5e05780e6ad2b050417a569380de1112b48c6eb025e0b92068c15f00160342b47c12f2c9d5a3600e8298ab930fe4ae4551d843654729c3c30b270d56be2c895aea77b084c9de56378cf64ff242ac6252c6d16362c688549fc718647f155098fd25422a7cc21729f14ca6a9c9328a01318ac804568b824a53a2b1cc62d2c71406e01f901aac9b1874b2653f1860a4fc23bcc3db0ef10a2e115828a9f6300fc7d846578c32195aacac3d72b2951f607c947ca8b306aca2c54178a02505aa04c5c52811503e10b940e8b5317142d456838c565a0ab3cc2a32cf15a2610a8b9692e30fcc4b8496f87e625bab43c22326d524fe117893e922b08ac48a568582024e3ab41c04508155a062288459229d59fe1e383cf03620ebab3ec233046a446c844855f221559ee00c801b27ad519e30e9466a833014c2669418acf3028c3378288acef0124319846b259559d6037846d275553563a694d4ace71ce419e56718442179ab37c46308a23f72b36c077088559ae33d849eacd301cc1065667acd21154b34966708a23f3ab34d6692cce3f32b34c45f08c648e28ffc44f08b2457a4a9cfa51e963fd44a98f7e8d131a24180830d23fd1a2634490f0a17342e4181830121c142e685c830d23ed599e22c844f1fb5599637c82f6acc704041065661843206724dbc23507fa193c07649b5936a26dc30a4aef842a086c10c8aeeacbf2434471565d8d9a1852a66c489299a17a40fd81ff0b7a1f6427a565b8d1e1fa436f565981e6141435e84e8acaf1bd43925009808a4022b2ac0af0535594e3e987d90f75594610e80df26a5108631b8420ac9f) (ReplayFast.packedGroup 6 0x612e1fe984ab0bb157c9794b03842e2c0ac2dc7890b795cce3a39732ace70dacb3942ed8f1e0bb2932c63124c951463609450aeab1ff4baa58598f123422b6ec74d2db95b0e32796c2a5bb0ff496e55e9846257a2a40c3df290120962858824b0af1b5436482d0b0ab0de465358538fa65032694d8531a5235dac29c36106f63502694c3691a5161463dc8334b09f0de41bd8bf2b09b1304253904ab097191c30a584984da4642c23d14b04da46aa8edd84723b635dac23c37b06fe2edac22d1a304da450ac20d841308a12e42609046b08b4134263920cb0870a8c8e45841a44a484c25d9054b07f0a9488e583d8d2e4c1c2035283894e482a840d25d210212bc941559fab3e102ac1dd04d23920a7c8a158398bf65d0a88bc27104ee445ac1bd1ad04da4532c1ac4c5096e4132a78d1a904da45228edc37917bd44a603494f0a23f005c00f8096a07344a48ed907b053e45f2810d021054a0a8c88f5021a0720a84810583395ae2b8428e8acea47311742299238b06300640108096b05f10c4a6a582da63242942aa853b21f160ae9d384d4b0535e6ca0597baae7b0124b9e58278342502c1f158258c8e13b4b49582380da5feac10c5d5303f2434455581d895641aabf7d81d2fde4272c0ec5470abe425a9f5d03104da4082813c6270086157c9f587149f33409c7cc5189a31240f2c0dc41b0832005c2fd806327626066b37926908aa3fbac03c2250255476e89491dab00308949a94f97b00e3e5aa1fc64904c1477e6988367177d25064a0979aa3134474151901ea25344a4150943ea253408c15191249f1709c47c54f4184e23d020f6c15303d9420e7e48273235540f68a59055053e4732813d03d22520a8c8134f99a3be420c14f91889f0f60047c3826d1f31600613c9800b02f05a419a581581fe04aaa12c9412849604e04581a0b0231564207580f8cc61984710458d843216324a0c9412f79566e054959ab01b14fc2a8929e8a7b155c2a7853d21e95e86bd08864a7cb4f9420a4fff8ab215047ff4f979f2e09b47c2580784f2601ac05c62f2e8560261368f40b00f09cc88b5805a30642642a5918ca9170ff41fd8474a5e74bcc31580452915600e139910eb00309cc88c57ffa33a09cc7dd57fda18243442a390c8a37f04c42a491bea8b74bcca2d9682afef5ff4bfb8f7104e23ddabfbc2772fed5ff613d827904e64422bfdc64926855fe632482c326855fde1368f8eafeb5fd42af854924595fd690a854b241d5fce027973aafe35fc47af8f670a8e3dbabf8d7f10abe15247ff57f19fb2152c7e857ef8a92461abf6c6eb0e2557fe00b95feafd709b47c557e98dd21c4abf3d153211e152c8ad57e58a3a054c87457e19f8a451c13591a68e371c8c38d93d69fe33fc413c917884d309a4bf057e384f609cc8d142759aba0de45e2426984ea09a47bf427584de09d488857e1a346450c1358fc0afbf468c1398fc0afbb1b3499e9794a9275f4ca49426984d23e42bedd20d08be3f02becc7d30bd15f5e33186611be15f56139827922095f4e139827922215c36b868fa108b23e92b86c4632e1940f6150903cafa3010c2af9382adb31bfcb6c57cf9f3e0a847bb57cda38e0a8489e57cb8e4618e2be4ccb509fa32cabdac7ef034e523ab53c7f10d225ed436f555baab65a9c5c1571ba0aa12a490f55af82a656ba904d71b08b2114490457c79aee35bc61a8bb71aea34a43f68153042230b61b5976296bf2d7c61657c5828e14c25afc37d16bd5f0e00c802701d55f061408f74aed7086410a8b6294c35dac53057bfa1ea151c86c579f86ca0df45cf576baf3e0df4bb557bd8fe21b7abddc21903355ee609e8168856b0a0415a41cb8422072abdbc71f0ee15ed64a09424af67035c06e92beaf6307f4104812aaf5f2de40a98cb6af5b0ff41fd8472af571dfc0d39442af271df40d485cb0b55510ea2187a6985b30b41b18b6ea493086410a8b6ea0e7172ca6e4d2597660d8c6924a6194c226f233ec4af24350a763f0867d053a5e4c059820c92e741cca8189730992131492454f98b2e53e2bd3c5972f4d5ea623e906aaf4f021c0cf54298ba250a2bd2c68d2a594ade95b94709c3f174c2e485cf1c3d2c0e10c821116055e8e33986aeadb3052429a5593adb217aa592cb252b260df41b58b22964b2cbc57f83631649560e0fd85e8a443004cac150eb9fe243ac91054bf8dd652fabd0c81901992d7e5b0836516bd2e665d6836517315e7ebb5836513412986544836314c15e760c485a2adc30504b70579b8fe20f9abc9c0b52f255d5e1fe9756af331a3495257978c8e1122babc3ff2eae5e5608084f2aac72e9c1b28bbe9a9b3534ab1526ba4d6118c2288fdea4d73fc422a926aaf2719f414e524f9fe2117c92750eb832243aabc8c02505ed5e3e32384408daf17dc36b487f90fe226a69bc17b02f234da27dca7714fa13ec53d578d86fa0dc45c846d78bf21b5ababc6052ead5ce610a9738af1702b4055820caf1305141d082f0af0f19f414c5785816a0832bc1c319075d5e06009801d01d55dfe0128168aefb08141d742ed85da5b12bb7c36b2edd5dd62ca87ef06fa5dd2bb8c37d2ee15dee1be977a9023204441752b7a56e54b2bbdc5952ec95de6200952515cd5dde33e8296aeeb054c2e781ecaee723c4450577182a617140f6527b89fa)) (q (ReplayFast.packedGroup 6 0x1c063748e3f0bfe17f42ee85df0382087410681ad006201240258e851d3e152c18685210e024bea976c47f0ce23b0a79cc5dd0bbe1ba42a18f392cbe148279dd11f02d13ce62ee879f0a86175278dced326963aca787c0b1005d3c0600f93b09de30bec18695471d0d3ac63cf85d49ccb15647854007800e3994c688f009ccb3ac473280070942634a758c0070942013445980070c5e3cec25e8f38800f592c78080071de209dc7584e9791f622e273fc0ab016213d2003d64b1e02001c74b85e10bba3c3c732988511a6237496c881b2b8639fc08898d325da5bf478d52ed89963ce479d92ed054a3ac69be8eb0b1a7108413c8eb0ab8709e4ae18eb09e5f17842ee866d08fd3c3e797988511a6201cc69964b1e020134abe8f0f31b311ac04b557d8bc2177cabe58859e5e1784c6c564b800e3a5c0218f2f2c9662147788f2f0bc222a446a98d98a1e144436c810f278162160038e9700863cbc2f0861d081622a446a82770a1e144475886dd1e7618c47aa8e6502224cdc73f577f8ada36dab7ec0a50901592e30e840a9e5f3cbc22c8f009e6b012c04b4f2f9e5e118c7324f2f800e3a5c225804d30fe3cec96585f708a2118436e8f0f1e6a01bcabc856d1e5e14544728e450a8a3ce228ac5e111b2145408780949da3071c2eb4e458bba177c0988522966f120409dd2d91215001e0038f0131b204ec78d8ed111a61784b258f3b0dba2cdc722850eac97001c78098d902763c6c76888d30bc217742ef862f25c6391473f8511014a04442408e651182561445a957d1e1d588e26880e89da317842ee92d908fe120433680a51e764b8c73f4e45800e3c0402b9630966f04ec78d98d9000e3c042f085dd0c6e18bc7588f3b0cda11fc46092d911aa24a428a865710aa043c1508e7f2c463b4209dd8d9000e3c0402b85e10bba3ce4c6f8f3b02766194459844b0bf61b7428788d3100e2cdc79a8e451bbe4e3429c8f2e966f177c23784691cca5534787413bb1be2cdc2448f3b1e72001c78080570dba39142c29517029a1f2c2f081eb03ea1f0409d949127da36045f487fd1c1e38461be95ac8277577c0b4813b0b7605c43e787d90dca319c6fd85d11c2139162f296710bce1f3caef96fc966f3ce40038f0100ae17742ef8b371e6a1794b3885e70fa2577c0fe8f2f0afe592a59bc0071e021334c6f8f3b00ae17842ee85df0dba2cdc7008e090b365244bbf9884966f637c79d80071e021b7426685dd0bbe123459b98e11c4d2cdec6f8f3b000e3c0436e8e7f00ae0fec722859b25962cdc2ff8e6531ce13bc21e802f012604a409c58e78bba3c3cc6384511b8d639640085e4966f177423181111b8e4fdc59b58e39b4a3674c70c80126c510ae030842ab1bf001c78098dd80ae18bcc6dc4cb1165636625080071e023ce425e91391e75635e2f098b8800f001c75898d704f23992c6bd8db31a201240038eb10bc25a0c45388a9100e2354288810f0122634e2f085df00ba01bc2158f0eb1735a0cc588510a8cf1784c5c44578dda14a2003d4671cca115cc698e7f31a201542f08f55024a3cec36e850f11a6235440388a926ce001c787806f0121115e22d8457089a636473258d3b1a63994c6b98db88ae1134c6ccf352cea3c3ac6bd8d31cca00fc25d85e11eaa3cec9b388a911aa635636e850eb1a700fc25d80550bc2118c088851111aa22a49b393ad1e75519e23185e131a6635473f84bb0a2223544549466b1ab00e4c6984630bc2634428888d511524d9c9e58f3ab1a7118c2f081111cfe6344a3388a911aa143c9e586dd1e75634625b8f38aeef1bb417155a1aeee568427a58cf8e2e1c74b2e58cd87ba1d0c3f144278172109ac64c0793191632e3a08770b18f200436485e903fe13da847d08f061a0c0c85b5713818a5c4a8a7d14f318d63263278444b18f3de42278f7aa9c30e9ca70508fa11e0c1489858c5810a2d8aa60c1a7298251c2c61d8c315a62bb43848a48b1875c7c568870714815c7e382971eb1831bec37b87e2a2a7150c8a958bf8ab262f62a39182b177379468187071bc562e6b4198b10a1d62de108821315f162d65e28085166162ce28c98b191ae22aac57c6f10dde1f8ac56c2130182073ac55c78b075d33fe10d850319fd501607c9404b15320f444d83e2b1471cfc39e86149aaf0f9c0f9889d1066538a593cbb10b0a2c9c1bc85a10b3a354c6ab817b3145629e33c9654b14b108c2b5551b8436546a9adc74125e310c49ad820909ed245e48b92f10905546ea8d811ab147538c419889d04360f8ac50c17b0e6e1fbc1f3889d106623bc4a896612a1e152c3af54cb82f61644a65589f8b3610c423b54e3842e538ac4ec7bf07cd626e3f987bab13308740f1589780564ec2c4ac23d0559624e3fa86e4b1231d042c0588f8ffa62362d085e4b11719dc24f588988825e3cc43c64b0fc56216c40849f0bf219dcc41d2cb09b9620626c84d530ff18bc965587d8c6e4b2ac3dc235058961e6a398358b0ef01cc221587584360fa2c39c5c30a3a4a7a64ac21b192a0452aedc62d2bb61ac2c38c3ff07f6182c2fe86b109a55da63039768b0df4ebc16a49f593ea27dc017586d8bee1804358586baa2e0b62c34c06f0129619e10980c103cd619602b841ab0c719d435858618fb21f3c372585f87264c020b0c7fd0bd5056e0b0800502b5) (q (ReplayFast.packedGroup 6 0x62fe13c8e628be3178428788d9121e07042f898beacbf597c260968bad1639a246ec8dd0c5e3d44c6884c1097a39eac68c62f2cbf56d473e48dd924e070431786370bf2185c2f085dd0942143c46e88d909b2216448798bf0be239f479b85d90bae1c2c43345f18bba17c4b2f8e7ab17f17747578eab2cbf1e7c2ec49278c5e18dc2fd85e10bba249c7578e690dba130428788d311b2201c487957d1d423aac79c879f0bb23ac475381c70a9e597c7404f518bc2638a493c62f0c2e17dc4938f51009a61a27a8ce7d0dba17842ee968b0836128428788d3100e4b64abe8f2f04f239c47398e472d2660942448f511b8d5a2eb45986984f2391ab45c46b08de39c473c960d8c8255f43ac88072c19249e31786170be2249cadac4bf1e6d249e31786170be21784493885110ae201c46d957d0a223c3408781111cc60134a56c46b30d1249e31786170be2178413b8eef07d6249c46985110a1e24ae08786d905b1249e31786170bf24b64b7e8f1910ce0bec18683031d2652b476c4867807a08fc14f826d1d9e3afc05c88668be3178436e84c1054a143c46e88d511b62164495892726221a6434d85f10e0e1992a56c05710f14bb62f085df198a32ccc688cc09d07005404847019d063bf40038701094212f425f84a51dfe39bc77a863101623a7c9868f689dd7150c2ae8ef927663a12380cefd0e0217ec2f085dd0bbe3ad477f86311d3e3bac77d87590a9e166447a88fd11f24b6442c88d7121a144428785d50bae1b643cc81c10d6a4bb473780c1038e4c4c742830927ce3b7a976c5e10bba133c77a8481013a5a2c7b4c2791c9d3bae2fd87011dfa3ad477f85f90bc217742ef8eeb1df21ba42a1852111c2238c45a88d511862434abe85110a1e17542eb8ef30db21e6435a8f691cde133ca5692ed1de93da608881c72b86393a775c5fb0e023bf475a8eff1ed262fcada85fb0e023ad477f85e10bbe1aa4775957d1de615b475d852e9dd71c042fd8eb51dfe63cc73785e10bba22e445b890f11ae175c28881c71dd63a12adac5e10bba63d42b68ef32afa22e445b890f11ae175428787992b6963ce26798d7b1ea166c6cf58bf9ed21c0477a98bf1cde1354b7e98f5118215b4c6ac8b52afa3bcac5fcef51ed217ec3808efd1d6a3bfc3188e9f0bf217842ee94ad1d8602a4a008481021e230446a8510a95b5954a1598d2a80317842ee80a90902230446a82770a1e58f476f4f698bf61c0477e8eb51dfe17e42f085dd0aba3a149c693b31de655f445b88d71186144428786d91dd63bd4a1596fd090239bc05496551d853bae2fd938d027e38fc2ff85fd0b623bac26784911cde04447278049295a0774aef4eeb821e04fc7758e6f0222393c024949d2bbe0f0c35a4eeb8162013c0734ee1899e3b2605880e69d6b178436e8f390a1e3be446988d9100e243cabe8eb11de615742a78e8527663bea741c0070e0217ec30b8e831d6a010c76484b70ab263b420388a71d8a237cb194ec98bf6185c79b8e9109723ae4c7688d311aa3cc440388a92afa101c785854727663caa75ace830e0217ec30b964b1d6a3b142059367096e3cda762c8a71152201c46a957d1d723cdc7968f0d096e1564799856d0a5e3af62f085df31ea134c75dc4891bed3ae62f084b931a93a0e3188e83097612dc7558e991cf53ad62ef85530eb23da42064e9984f209b473096191d793a0e31887010bf2185c2f085dd1dca229c454880725b22354abe850f1dc211ecb7e848108fe000c04e80a90be63a647418e711d8a22941368eb49d07185cb2598ed0bf23aec7418e771d9222941368eb89d7739e476588a504da3aea741c5fb0bf24ecc2b6852f28560a6c7668e830ab20c3432f93829d33178430b86311dca229c403957d31da17e42ee85df1d523a84a008e990ada0a6c14c942b25be3802772d683080e15647554ee18c621c047728ea131ae519c13b810f0db24f047704ee58c2e1c04c7686311dd63b94c7c98f328020114b258e77099e63daa00d8bf1d4e58cca008406b1ef1774022968331ae592c456810f1e56243c2ac98f6b1f317747548f311cf25a0cc6b8559099e22b4087890f31ef175c0e080e8b1e7185c31885fb0bc263cc2b6894d11522354288810f31ee133caeb93b0b1ef09e473458f58bbe3772772cea331ae519c13b810f0db24f047724eeb8c2e1c04c7686310bc2177c05e803f2c96102c45688a9121e235428881111dda3bacc79856d1e2e13542ac8ddc9dd717747538f2b0ab209dc2ea85d71dd61e640e081c727ce3a32776c5dd1d523cc42ac82770baa175c77687990382071c9f38e8eb1e715b42fd85f70bbe14bc9d8801f0892111c244846d1bba156473058f18ada14bac77c8b7100e230c45384810006102ac76c5df0aa61d642038f699ed21662c75c54731bd63a62cd9354b1cf0124aef56fd8bc21774b7e58df9cee399c73893b31cf1634e2f085dd0bbe36e46fc8e1531a310c42cd84709d63177475858858382577ab25c5472c95597e9d98ea8ac971034a0096338bba177c3748520a9fb178428898b1080d1c0622c844b08c6393c04c844b08a23bcc2318e4f08c23bec2fb95790ada3be4b49806f2d72185c0808701025201bc71f844b1e6a3a7cb19854b29fa3a12b19c6e90bba177c29088df12864bee97d95c3acea3a1297dc30d2c65) (ReplayFast.packedGroup 6 0x3154a558c58a58b186cc7685e10bba39cc23f88c125b222d4453957d25fa63ac2034e4d8c3663b42f085dd11a6235440392d9115255f4205894d25fa101c0188003007e15642a384811c9a1acc78b8f691e373c6c73b4f6981623ca69fb80e69e37637c7388e470c0639e476bc46d2af5393630486771e263c0c78a93b31d111c06003861b31da003c2f085dd0d6e1ad433386090cee1b6428788d311aa201c96c88a92afa11fc97e84071e063c54744854727663c4a28bc6591dfe1c0476b8e6f001e001c28b88d311b24b644878f1b1d3e3934b7e8ef50cee1adc3cc85dd1e923a1477e855d0ba93c6e28b88d3100e55f477983fd11b2243c71f800f000e177478d829f1d8608dc33c8fab200e1b8437187990f623bf43f184bf0c96175430a854331823be228bc00f0a2e04447278f551e523a7a28bc5e10a2e144436c84a90d6619dc77a4f29801e178478d829f1d863eac36c8efd097e143a78dce4d25d93c1e2f085dd015219c42434ed7801e001c2f085dd0bbe3b5c33386010cea19cc33b86791dea3b0c0548487118222d446a957d1de63c1c11094891a121ad4c6997111fc238ac3828e289e0f17840749781021e4db428b84490db2166c778c6b51ddf1fdca8a4ed78d661adca4493f701d13ace364936c8e033bfc32c87011d664f2c7374eb3801e17842ee8eb30cea19cc33b8ef5095236746d1936d1a124e7a759c6b30d6e522472693f7273d393625f8efc8e033a7c7b480070cb23bfc74f87011df63a347268e849d1b155c43388f511ee201c4a2957d04ee56447798edf04da3c6a380c0070e023be47268e851d1a2144403957d0cae3bca746c91504da0264b5a8eb3024a3cf4737829f1d853936136934f1d651c0600385dd0bbe1ba43808e852cea3bccabe88b911ca14a40968137293a09dc76983171dbd1c06374861b0bc2152c186963311c2237c46a89430e22197c04c810f0a2d1966007800708961164228846308c2106477f8ef31c9e3bec7aa8e9f0cae3be4208854b2b85195e0378e3f2af615b4301894b0a5e4ec40db80170286024c11296628be3012cac045159eaa3a7a208d63311be250c374861b25f5003e00387010c5e1044007845108c63c34731806f009a58b220bc7f70bc9003e225861708a2118c23084170a2a018c2f88eef09423c5c37483f90bba177c3368f2f118a203c4728529001e196442645158dba18dc2fc86170bee393428a84a10cae3b5c753879f1d193b5e7298f152af63c0a753c66d1e5e4b1434b4e8d9cc23c2caa895788caf128436e8f131e0e19b4797931f25b24b7c49488550cae1a5c73b82a10f3e588476645158bee1452707cf2f02763ac220bc46108c6114422585f71c1e4d6c20b85158836529c0098e511cba576472c44178bee18dc72685fb082e1452726ce4b1d423aa4abd8ea68a2b128436e8ef1263e122428a86eb1c9a55e4aa88e8d1e525b6476b4e4d9cb25b64726531f88825a4c72e856d1cb13bc67388e511e163c1c152879f1de24c7a28ac5151cba63c472c45158dba01bcabc95511d1a3ca49c685151d1e24d418692f89d1b1e7c03786dd0bba15b473b82a50d361454499890f10b2176448a9311038255d474655519e5615b4798535b8dba118c228844b0bfe17f42fb85dd0bbe1ba403185f11dde12847308f0b00de5a4c28a848d11ca63440174eef8896106a707c44b099a517a2f8c4bd1e7110463808637000e17c477784111c1e09e475552218bc2129c797850f1ea323544604e0f8dba17842ee84bd0f3e143c46988d925b2243c79785d90382506413c8ea28823001c3808eef0dba17c42f0965f08221284266850f11a6236496c88fb1e5e219c2a78f1688231c04003965f082216142f888012a525afa6ebc7fb180f1d043b74411800e1d642c287011dde1b742f885f70822375c029945f08ee383c603975502c21ff40ff82210ede0394910874101625542707c5e10bbe383cc4f8e2c882317842ee8411099a36c46e394c70bc9375e00387590b0a1c0477786dd0c5e17842ef98d91ea237a46eb8df1180e4d6ac6cc0070e0217c477784bd094e3c5c058930cacbf18bc2f88eef0dba636472e98e32cbe17842878f5111a611ac40398f3aafa3c22c71c5e1094213342878f1511a64b6479758d99dde1b742f885f70bc263642508411099a143c469880725b255f47978e531e063c5cabc8f390ada3c4ac6cc05331b211bc20d58d98dba014cc6c957d1ca211a420d58d98bc222dc46b850f097a3982c68c12d0a51597e25e8f30a95b01bcc6c4eef8c6e18bc75785f11dde597c7994eef80a63bbc47a88072afa3c3413c8e63024a52b2493c9271d5d62fe00f8168acbf09e4731812508de0262adac5dd31c53bbe4338e5f8a9e3cda493c46f317d219e2ef8e5e8be318bc31b85fb0bf2185c49385f10dba3abcada98d11cfa07042f085dd1e6e3bbc43384d91b3a368ca6393ec9ddf17744288857100e2444abe85d71e1a15742a785431d263ccc9d98f2c90cf09dc4338eef05f60c341818e931db204f417a834104da3afaadac5f10dba18bc73e8927038217842ee965f1e1a55f445c88b7121e235cada85110222398c2378f371e66638e2a785d6acbf18bc2f886dd0c6e2376c718eae8be3249c31786370c2e178446e965f0a1e234c403957d0be23abc78698e388d6))))) (q (q (q (ReplayFast.packedGroup 6 0x394ca67827901c60144751490d88b21784003861b11ba101c45488d50a1e1b64456890f114e4b6400785dd08fe3c1c3338e5f0d623b343cc85d491bb116430d85590abe151c78b8e911e56237446b8f0b2766180c3048ed71cbe3984766894d117e3c1a46ec5e10bba63ba039c6590a2e01cc26a48d788a255f2039c4810cb2145c25080070c36003c2f085dd0cee01cc46b8459080e229c45688a9100e243c46a957d0a1e1b6448688dd1e15243600384590c36128420388a711be58cc45488d5121a39dc7238f2a921b128422c85e1000e186c20388a911aa143c36c88ad121e19dc00785dd11bb23742ea48d7800e145c32c848100e619dc250800f0bc2177c7378efd11ae3bcc4868e4f08c6249c46988df2c663be42b68ebb31a5235e2f085dd08a255f445c88b7121e235c48a490d9dfa12842ee8e471df258cc471890d0bae071cae14e4788da17742ef856d1296122470a40738942391c77e855d0a863a1477c807308a2118c7798e4f2766180c76b40738942391c77e85431df21574742813f1cde17842ef8e670a22234c403957d1de615b49d985310c06122476b8b49044a04ac03984489ccf04fc0888e4f293a3d5474f827706463b7a32bc46d0cad391e30d85e108b215642af8e7b1d2200fc20588a71152201c46a957d1cee1444785804900de043cafd44818cb2145c2508007090213547238e671df615647984e678c361184c7688f98a9e3bf2240c4a10c36133c240846131da3bf42a788f900a2013c74f8e8d1d09120630d85e10bba3bec78a8f3108b21564c6984072856229c96c84811e0e02749e88eca91f3186c2f0846131da219c77a8efd11ea23e496c88d7121a3c1c28895b51d86043c7344e478cb2145c25080070c36391c77d8e7908b2101ca7e88ad0222243c72e8f551dd9391e28b86770cb21284003861b001e17842ee846131da219c77e88f911ae243448ac50f0baa1b6446ec7990d61196628b84a1001e237448a84d10996196473c8f152dfa230445a88d5124e397420f9585089663ca32cc00f000e196473388d3100e4b6473596fd1cf615747234e6baa82177c78b8e530aba55347448f0300ae581a733c00f0cb255040038e770aba39ac46088b51c8e249c72480572596112c234957d1ca1391eaa085df1c8e399caa680572c0e39c2735d5410bc217747478e731c8e1204783809d1cda3cf41398e6a9cef39ec4938e608cb3003c00395411cee58cc47088e311aa230c48686591d1f249cb7e8e528cb3178472384630cb139deaa085e10bbe3a3c73b8e4708c63a64738957d117222dc48788d71186196628786d90cb13a3eaa085df1d1e5bf47898e5308c6249c46988072a9a3a647814e8faa822314460890f11aa249c72c8e612a8217742eb81c1038e392402b95de924f178449349159d1e39f448a88dd1e66145c250800f000e17842ef95411cc6118c088851111a6201c46f954d2c663c347968e9988d25dfa493c463124d3a3e46e8f33001e177c0298e8f118222d4aa092cb1cc611a4aa68f0c9d1f145c266805311ba3ccc250800f2c623c647838ecf0bc2177423f86671cbf17842ee85df2caa5884a1592df1c02166c6d7491591ba3ccc28b84a1001e17842ee95411cc6118c48a8e7d00a613349658f1908d23c34abe88b7118611fc78386671d9e22941398ebe922b003c46e8f332a82398c23185170942001c2f081110a22234c403957d1e1a11a49658f3700ae157474948dd8a2e001c46e8e5f0a2e237423084a1001e001c2f085dd10ce23d447c880725b2235c486957d0a223c3408789151cfa014c2668f191e6e3c1c2eb8ecf1cd3070404d49158222561473148dd894213442658461001e001c2f088dd0a9e39ec78b96fd118222d446a957d0a223c2c08895851cc12376230800f000e178443388f511f2201c96c88d7121a55f4288850f0db21964b7e81111e06561472946598bc2177473d8e730baa11fc3cc86670d61145e007851711ba1964459842125c6013473448fd8ffa179232cc51711fa108432c48fd801e013445946598a2e237489c86590a2e237474c8f691d1e02f40078007116633d400a931f09524bec9ad8111018a39747248e4b10ce245442c88fca6b7177c9ad843130022d2a9adc5e1168e1054baa8f150eb237f298fc0070bbe4c7c97d8ddca63f17842188dd325f73a442ab8f309d1f001c2f085df097e33d47478ddd313e374a747c54f0aba3a3a976c6770c293da674c800f08ee106274cc00f000e3a6421091392a823da42ae800f2a82108475752c591ae22da7b4ce4904f23a0274cc00f1d3222cc0268ec580b23abe75582791cc13a6600788b300a6013402c98d7097e39a6c348e68924f044428848dd8a2e196400780070bbe4f3474987011e661d642ab859911ea201cabe8f0d0842237420c47018842249c20c45178cb2001c30d85170e023a6425d803f2c963b147964e998cb2145c38080070c36003c73e8e992c96011499b8eae9d333cb474c8f1909463b1679b861b31da17742ac840731ea3b142958dde9d333cb473e861b1e6e12dc2ac98ed080e3b14c7a86090a564cf2380c00f0e0212ec25b84a31cf63c5c33b86b31ed2014474c8eaa9c9b1b843f14701801e001c2f085df25da1c0472685110a1e043c36c86b32e86199c3048677291203a496280c1273e) (ReplayFast.packedGroup 6 0x249a245c6330831120672985e5000e1774240848b09ea13cc36686c907fa15b4218843d0b3a196c32a8dc915c638ccc2585070c5a134c6f7465b8c664b2c00c86148cab16742c28655000e177432d46558bba1164231865d1df2393c5fd865527da5cf463e81531d09122e2f2859b0902394c2f28585000e17742458cfb0ada39242ce8adc99f7001c2408e53091617942c285dd0b3a34e456ecdc90cb72f3456e865b06ee0c7467d4add8bba372400387030f9607ac0fa87c115b9394e368843b09ed34e669c84ed89da392622c84511de534e627b843d08b2118c77c8e4f0bd219561128efd012615140248e848903120432a4adfab8e62ba240c0070de6571cc5797670901195600386f50bca161438187cb0bba07ac0fa87c125be13d427986c9086219542ce8bcd1b92196c56ed5ad02a64fb4626465b86b60dac9808d388cab001c37385dd1cb22b7456f859d1c661164231865b0caa39247298ef5094e3982729c5fb0dce550c20c8e530942398633694751e5d3926003846308b2398c00386f30dea1824373845908c6392477a8ed31ce639dc2548e6e9cb3001c37986f50c121b9c28386dd08b2118c7318e491da639cc73b4e498de617ecaa192cb1cb2015c73085451c9139de2ee85df1dea3be473781370a524b34b7e4e738bba177cb1095651dea3be476181370a524b347834e639dfe550c7314e7188b2118477d448b87fe18cc96584190032122a29dceff1e66155429d8e93271a3cb2736c3ff0c5a4bb2735c0070c5a18cc2538e699e32128c77f4e678f221f8c27a874509261852253c4a709723bd25aac7d30fa24bc22dfcdeb0a16392c5aa45178a2e22ca0dbc1b7005d13be10284ef0b7d39960b087412ebd397ea3283e69cbb15fc0fe85e69ca34d542ef85dd1b1e4f6463a8e51107a226cb444e518bba177c5fa81f103d650a470a4e4b844a179a245c48b0c29391e27884f30fba36de1048582966b13c427987d9296d249e2db85b90fb2531248ac0df09a924460de944e921b23e42f085df1b8a381ca668ded0a0e14247178eb316ad23ee3fe85e891f31fdcac1985a8f231e343c8861491bb1b2427a48d98bba177c2d187fd0bd2503411088d71b822cd462584950186173c73d944b1d21235e2ef8509080a2c34433c5cf1df91a5e2ef85e10ffa1684a068dad0a122d2232cc10109ed195e02b92ca8a2b630429745119b6e14245a544818fba13b42c1447f8aea13bc1064411803200ac0b4407386320922007c2bb2d85001e240847f00e6003c2088469000e128425e84c125de39ea003c411000e120423f8469001e561476292ca800f120423f846900e61b74003800f0bc2144423182790a1e23644878eb10aba4b2c02b80591d011446240847f08d2003c00385110aba561496580571c911446003861b00e61b743cf8ea71e721204211847f0b0a003c758890f122224bc4a4869b0d2e17cc38982fb048e55047298e4b254e0c341528f1a8823120423f800700e6104436e86870c36177c77e84bd1e721e7c77c8ea70ada3bd4288844b08c6393c76b98250c063bac7238ded312637a2288c00700e6104425e8f391df2120423f86dd001e178475a850f0c06236476b890f1c9e09e47588e9f0aba396c7424481800e01cc20886dd0bc212042888efd1de612f4abe92c50a1d144603986dd090211fc003800f0bc25504288850f11a62364403890f11ae3c2c7288eb10aba09e474394351d41144625084bd098222cc0298e7a890311fc00380730822003c22884631de65504728447f800e01cc36e847f090214542884517809a11da28ac4810dba178425e850f11a62364403890f11ae3ac42a78f088a23186c798960d1e15120622884611e1111fe003807308221b7400785e108fe1184240850f11b223ec433854f0a2256149be8eae8a2323e4433448180e6001c20884bd1dfa01cc26084a10dba11fc23080070c36003c24084212d161062240c4a1001e55a223fc00700e6104477d800f2b0a397413c937d1d51104636e861b08b212e475c922131da234c46a88071152235c97e840726ce25342ac8547006200fc78d8f17080e151c2ac8e651e5602c41ff84070ab2253497e8ee51d223984119813f00de00ba039c0070a2e19640398eff0822156479b44118c363bfc22c84a131da3ccc20388a7100e237c46b96331e1a3cb42b68ebd0bba177c70a40738cb2145c003848100e6237477e847f08a2118c7798e4f0cae14442318e4f08a23bcc20885148caf150c288c6571df111fe28b80730cb2120446e8efd099e3bd425080070bc2177448685110cce182423f8eeb31aa2302288c6590a2e120403988dd000e3bf448685431df21574742813f0942133c77a800f0bc2397c7618f07118222d446a88d70a22143c779810f0db23bac2b686b10df614c4c2c94cf2971243628b84a10cb201cc24088dd099e003c003890d1dfa3bd42f085dd1cbe3b0c78388c51182243c46a8914921b3bf42678ef5094217842ee86670c1219d433c847f1d86231446088e5121e22d446a96330bae235c2888ef903823bcc087856d0a5e5004a678e9f00a2038a46ec4cf0942001c30d800f0bc2177422c88dd080e53f445388ad1152043c40388df121e235446b96330a1e1b644868f171e063c4c2eb85d50ada07043cc86b130da618c3048ed70a5e)) (q (ReplayFast.packedGroup 6 0x5334a68848b0a22635c548850b09da36ec31686c91ccd144600387030f9607ac0fa87c10a122f5c6b785111bc51e866c38bef1b723874288c0870f41120610585dd0bbe3854a06820b299a144424098f48f430df497345118bbe2d2a240c5e903f65344105940d040207fc00385df0a162b2470b85110d92631c70898af287213d2105c0070bbe1204418820b2912219c5939517281a30ec5868b6b0a160df463b86c91c221e82433c4811062082c25380070e06219c3ec85e92a2e07ec57b94d10b761bcc9d8802b2cba18cc4744af78f9617740f581f50f82177c540975117e9219e43384811062082c2538751000e17942f4951703f607fc10084f509ee62bc2d183ff086611a44748a810f12124c2dd98970c292a062ee85df1b1e0df45fa48e9aa2e001c2ee81f50f82177c31a862d2f9613b447494cd1a32363cb008bf491d307d43e085df1a0a35c4b008bd890cf20c424080070f9607ac3e085df10ce18cc31688e9299a545c27683d91ae123a610580070c6a18cc31697cb106212043e585dd03d607d43e085df1a325cdc5fa4867aa2e1e861058481000e17742ef87a11b1e2a0c54088f91896124c2f486ef0c2a07fc32584f68f431f2c41887c1000e1c0c253875f12ae228c0f583e6894f16142f243d98e0657842f2889d0b0a591a105c8310ea2120400385df0e5231e439286f10dde082c25387e307b20f746c88d4906ca219a253c5df041612042ee8e2b299a37b43648e2f0a1650345ab420b800e20c43a88c790e4a1bbc37986f10dce595c39482fb09021c0c3e587c70bba1f042ef820b299a4fb42538b270b9a2bdc36497a318ee1a3428587a11e5a3b645868963026e54544a885290b0a2dac3af88e906d621f4bbb4af7a7da1f2c3e085df0fc64cbc1ec83dd040230c461d8c290bd65cbc1b2858512c62544ba044a7800e20c43a88c790e4a1bbc37884a71219219e1928e3c894f129c2f2470186ca57b2253c4a7041653343648c792f46001c41887510e4a1bcc24087030f8e07c40f587c11676001c38185df17ee219c3468700894f082ca668481000e1c0c3e381f103d61f042ef8b3b17b1082e41884810bba177c10584a127da2c9c6d08c7b26d6363a105c00710621d4463c87250c1212042ee85df1bce082c24588b31ca20054029804d08d21274c0084f116a61b242858e268417177424085df1bce001c418875118f21c9437786f10c12370436487e304162bdc71f84a72b1212ec71c4dc18bba177c6f380071c4e56cc3468eff0976128c73e933d1e31219e3e381f103d61f042ef8bf70d1a219cb914da18bba177c1138d8f18f75dec5fa4c79800e18b43198831090217742ef85e92a2e13b41108b2718ea53345fa8d8f2ef638aa63acd711bda5dec5ec4b278bba177c63a94cd18b1236637886f32575235e4b488a307d1219e79685491dfd20c62408007106217942ee85df0b4238a45fc94cd27da37ac63c85cf02a6219c2f48e9103f6520c0b848678bbe31e45fc87030f8238c4b8a8cdc906312040038dc1299a4fb424585e511b220c424085df17b22dac20288669063120400394cd091617949f685df0b461d8472489272af21b44625883118f631642e684051df920c6003876118964cbc9f681f50b0a07ac493807d02a6066c418883d0bbe5034a8b88d71ae22c9c6f685d127c1312e3c4890dab8a1f8a46cc007299a122c38187c703e207ac3e085df1b42312c5e58153167623644864dc1890217742ef8dc10bba12042ef8bf51c7650345a94e3b8902001c38187c70bba07c40f587c10bbe14242868de71c4e4fb436486e518ea1aac59d8e2a8a2f145c2384e118c5a1b92240c48115c707fc2f44add86fe4b9a493c45908c6393a380c0070c661c0232ac5ff0c221c92276ce3b1dfa12e479b4481890217942c28007299a4fb42cd859d0916249c56e8655094e13b469c8e3b15c62bde71f84b91c8513b6003848b0d9213b4ad98e3b1e6e001c38187cb03d607d43e086dd189e2f3c0a9837f2b59129e27a84a71cd61b24bd18e688cab179424086550bca16740038add0e52249c24094cd0b36122c9f68e530b0a1c0c3e587c703e207ac3e08af709ee15d470895171cb226a45f08b65176e1744af6835b2f3e0f74b998e6d15c5396600387030f961f1c0f881eb03ea1f0472c8c351cc30df423192e69cb31c0c0a995ad06b60dac59d8d431c830c749804e119b5231145e28b3b8ba252eca144af7800e533424584ed1b5231145e2977b2a2e357256ec927000e1204a6685e50b36122c2ce93ed0b0a1c0c3e581eb03ea1f04a8b88f90bd250340fd81710ada13dcc6384ed15ee2b7428596d3188a5d445e24add989e2f3c56e8d6695ef2c1457b8b2915bb054c7084927800e1204a6685e50b36122c2ce8655124e17a4a0681fb02e215b427b98c709da369c6e6850b1675249e2f284810caa001ca66859b0916167449385e9281a080456e84ed315e1c9431686e51c7637c42868b429c7712dc25e8efe95bb369c2e68dd0924f179424093ed0caa001ca66859b0916167456e84f70ada249c69cc62d19f72b7c3924927800e1ca44938ae3800e62bc39286351dfa3cdc75586dd08b212e4a334add800e122c3e381f103d61f042768c5117a237440a986c91b9a1b74a214927800e390471f8549066238ea32ac4f30ada) (q (ReplayFast.packedGroup 6 0x545c2888201000e1c0c3e585e103d607d43e0853b0fee1e242f481fb0b76178c3d087b909d91e8637986331166122c00b859b27611a5e198816a8bc731545ea8dd31ada15fc6ec453b8b7e144410080070e061f1c2f081f103d61f042ef853b0916178c27688668bc718b4ad9872510021bc437996fe8b7f144410085e10bbe167434b8dd48b0337fc7098d850aff0df4277453b8b3614ea288c0070a2215fc0ddc4170c66179c2f281fb0ffa55c40dd45118a2215fe2f082010bba4d546bf80070e061f1c0f587c10bca2f9c3fe88010fee382c70488e91c19144673893550402001c38187c70bc207c40f587c1082e15fc2fe85ff0c5a1e842f381fb03fa17940dd84ed0fa21f3c3fe85bd0bc614b42df858109ba14446d58db51abe20c66d9977b178d144623c84390a211e862f3800704021784b388e71188e11e403e9355186e177c63287030f9607ac0fa87c103f62d9c3d092f71cca2d7c63492e70b2a318a3d0c5df2ce208042f08c650a5a001c2bf82010bc259c47388c4708e211e4037862d0bfe17f42f284ed0f9e31542de851109b9178e20b8201000e1c0c3e385e103e207ac3e085df0f4115feb3884170402001c3e385e103e207ac3e085df106215fc6328e071bee1c0c2f1457f800e1bbc37986f10afe080c2dd48678b7e3152418c417000e23f439247a19bee381c2f1cb3b17c916fe6ed8bd51676374a29dcdf71c0e2f9459d8c64837716ec3e785e4836f06ec0db4511808e3c3a277c1530b2a56b2249c7b90d6d11fe46b87a28417607c2eb42018a2213bc10080070ffa20043fb94cd298e124c418820b09da18cc392420b8a2208042df94c7092a178c2c294cd10061fdc40087fd09de1f543e780070e061f1c0f881eb0f821e842cd847f0a76219c105865d1be635d462e977b17b9219e6fa8bdf1bc62cec62f447f8b7e001c10087cf0faa13bc28887fd0fee200c2f194c7092a1e842cd87250c661614a6687030f9607ac3e081b308fe39246d38d5d2da6578a3d0d4cd0bbe37ac6ee87a1164e06cc95d9483276218ec0f180170202039a3d0c5df18e916fe28894cd0402200c3fb88010bbe1e842df88671bd235c46f680070e061f1c0f587c10bbe2f64474c37d0dba3ed4af048678a22533410087f710021ff427780070e4a56cc31984ec8b7f1e8428894cd040220043fe85df0b7e38b23d0c00709de08043fb87fd0a221c944338801299a56cc5aa848b0e061f1c0f881eb0f8259c4276853b988a36a45e28b3b1b3d144610088030fee14441ad87a10ea2001c2ee87291502390459645118f42177c10088010bba144432f8e268a23080440085dd0a2214ec6e3859b16a914ee28882010fee20043d0875109de001c39280070e061f2c2ee81eb03ea1f043198867124e161403e92e717f5144610088030fee1e843a884ef000e1c0c3e585dd03d607d43e0853b0b0a166c3af872512ae18cc45188e9177a14446b248e983d61f041f3453b840213bc00385dd16aa23a454886330c5a1b7429d8db8952308043fb87a10ea213bc392800691d308043fb87a10ea213bc47480068f43080440187a10bba1ff46ca837917f91e8610087a10bba177c3fe8e288f4308042ee87fd17fa36542778201000e17743fe87f70f422d546e488e990ce1c923d0c2010ffa17744008e330fee38d427780070b0a166c6e487a10e4a141c28697650c6618b46f78b592e3231fa277c2010faa1f4c3e880070e06177430485fb0c1e184437984ef0ffa20043fb8803152216142f18b0d11d210c421e87a115ee372471a8e3317fa3654283850d06f237bc5ac976502024db463f848d2ca24d14aa0963927f92bde54880070e06080437a84ef0ffa200c2c28b0d0bba2bdc1ad9301165b2cb41be836517492cb65de836b1a5d2bde10087fd000e2a4438184ef1006161458687a110021f443e986f311d210c43e585dd03d607d43e0875f12aa20dc57b8bbd1b263594ad692e729c6141c0a9807d165a35ccb288c3c961b1f2c2ee81eb0f82177c6c78e291502578a548c20110061ff42778a910bbe17747148d8f17ea2a042ef85dd161a165470a4b0d800e2bde38187cb03d61f04af14a918402001c37987d11cb913be10087cf0fa6001c37984ef09124aec2dd81fb040a13dc2fd87fd10021fdc40185e72ada2b242768a9108622bdc6228c5d0cba317a57bc0070b0a2a4437a8af726020d6c5868b4b1bc62f7cbb28d769697161400387030f9607ac3e0875f12ae228c5a58bdd2f362eda5a5c585000e1c0c3e581eb03ea1f0497395ad00fa054c49398d6961b37d43318da895ef1614003870303d61f04be38af71bca2f846fa8d4302a60df4bb14af7800e1c0c3e381f103d61f0457b8b0d1bc62cec5ef4b0d8b0a1f2c380820b31ad2bde69f8d412ef62e7a564c46909152a462ef8ddd1bd631d462c44ef89e213bc27a48e99b6e13da433c0070c6639c2418c62d0d5d1e862ee859d1c3a166c6dc8bef0b0a001c38187cb03d607d43e08e611b0d12063af93f9129d082e5eb80070e061f2c0f581f50f8239846b742018416001c38187cb0bba07ac0fa87c10bca5034a8b85850902166c2ce8201169a2bf45a78b33165653341be848b0a234b9c03e8926840317a40ff84811ca617942ce859b040207ec2c295170416001c38187cb0bba07ac0fa87c10f42) (ReplayFast.packedGroup 6 0x5ea2704c5a1082d381e3a0859d2b7538069df89831c022a1c27c8a7d0a0a0fec2008fcf1fde3fcc2a08a7e9c0b0ffc200912089f31b5427c4e0394ca1df44888a8489f30ff41ff810b09f138064c18085134937ee2a590d89bef0ff41ff86c909f137ae4c9844b00460fec00d89790126021c6f58def1faa15247b54def8a8a15047af4dedab0653426f5c3fb08023d9c7fd855b1fa137a61be98a09bcf06cca684ddb8b9a17045734dd987fa0ffc35d86bd09f22aea6eac6c909e13706a4898709b6f0ff4200817902f636826d6c2e70ca9123e313848e9b432964a838aca9b233fb499d814502e1363e37d852e9b0b0e0cb874d7f8fc616bc5f74d7db162144a6bdc3570c961d34abc4d738f6245ba6afd0f10a924a426a4c0b7093d205e84788169a8708940b046738ce619d43f14d418de61cb25cacc2316da055c5ca4d3f8bf256a2697c4ad24351a6e455892d0d3534ae3ee87d30eed346630f861d0c324562687c7170e3a1852682d0dd0a9e4362679c0b909ad339625d803f081531fe260903098f700fca594c798086102a63bc10101f6126a63ac6eb05c931a680f84bb2285319e3ac914c98cb0abcb614bbbaa2e2eea625c03f01460334409881b10c222c414485ed081530ee2c8817b2636532a61bd755012130c63a0877680c7106c031841898531ff42ce9514962b2c54044808b15e12c5658a808516f12ffe3a6970a902f205c8ad4b0da46e2c3482b4bf7ae262c525fac0b90d060a625f7d8c10a692fb626084c923f52fa62e581e697cf0a5408295a097cb17e4304872c97c70d8ca424ba58ab23ec212ac877045a1bac0978919100a0954b274ba18df20be25b5c50528492d9e063948e873309fc1cc4397834e0e5a5acc6e90262555a5abc2c126851f861d082f88da30894058936d0fa61f8436896df2a292d4e34897bc8b5b35345ff411d857616b44524117822e07a408e4b4f8fd606a42e5948e85d71d1c1ab835905d60e4a439c86b10e52d2e2d0935496931f0c1cd4b478fd25e92596c5f70c061cb2593c26104be1804b464b0d8546473a584c295016702ccbc2488790be221a57dc3812db92bde867854924252af6bfa97fc95730dcc1bf8b20956762ecb8f9726952311bca534a7994f629e401749ab935626a4017437186e25d845ef437186e20df45c94a818a3a543a4ebc19f135b0864a524957897e12f48314927826e5dda480c677093923b60bc8219305123a630685ff0d6d19f633e9047209a128c825467d8cfa4834254920a8cfb12ec33e48d9897600fc20594b10195235e0c581d70419219e55a865f156520c626a988b09b915fe25c857e8b031604aae48178476423c8fa830121b9204625d84c722f91f5601e823f102e03223e5c37b28ad1f1e5ff83791b2d1f061bc8c028f431a4434a8e228e47339467086951c6d1c0638087231bd6162c5ef47238b1216545ec470197ae37742c88de28d5f182c2fe86ae8da708dcc3d469daa524d54168465b87be200436587e28cab1d0c1aa42e985d20d422f1d02123a6456414f90628b7f01642d5c637083916061f0955a8aff100c96484bb096e42122b4c66f0d3914ee7aa812a8a5b08bc05188048a230164c3e44ef803a3a0a276d4b31299123e2a3901b27d25fa21ecc7eb06e2257c44e97071135080610090bf0a8e42f2100c55f0a9248020fac5c31a6507c63df87bd0a3a15a42d5890111d90676408819c83d70f7c36987e2800f178400382010bba14442ef8e010b3636bc2ce86631c15001e28885850402001c38187cb0bc207ac0fa87c10bbe545c0f8859b0b4237dc6be8e0517ca0df4277875f18ca255ca4888a32f36380a0f8d5170a22080400387030f9617840f581f50f8214ec2ce81f11772360c6bd83d9186e13bc1ad837706d633cc7208d2a87b31784100951703e2357c288853b0b3a001ca4493ed036623643e785bb0e4a15b43198e4883e3144429d859d09da545c00381f104425244a4493ed0366236432a87cf0faa53442dd87250a5a15c4319862d041a137407080df30dd07c6288853b0b3a545c10080070e061f2c3e385e103e207ac0fa87c107b2123c2c08dfd18d215fc5f545818a22161410080070e061f2c2f081eb03ea1f042c08e6116cd1606288859d2a2e161410080070e061f2c2f081eb03ea1f042c08e6117c5160639487030f961f1c2f081f103d607d43e0857f17da57b4380835b1c822e822bfcb3b0b01123e6d58db51062311a1ecc5110a76167410080070f9617840f587c10fee1e24a8f81fb2eda05c42b6848f0e5618cc7248db32f1a0f62247c7f70a2214eca8f81fb02e215bc62588f907fe517410080070bc215fc2df848f188e275c584871b0a1a319a2dfc201000e178455c8dab168e1c6c2868dfa8aff080400385e1178e26b457d871b0a1a2fa2247c5110a7616743fb84ed2a3e07ec0b8856f1896001c39187892eda23e424783ff28ba545c10087030f9617840f581f50f8216fc2f1857f1b65178e288951f03f605c42b68e488b7f4b2c32d967b0da60b5229dc4ed2a2e14442c28201000e1c0c3e385e103e207ac0fa87c10bbe2afc55e8dad1bee35f42d187fd0bea4fb45f28b4918ca1434b008b3b1c06343c703871b293d13b62df8201000e13b4110948927da06cc46c87290f9e16f439285f926820cc40f144ed8b7e)))) (q (q (ReplayFast.packedGroup 6 0x2bb630785fd0e4a2bb2719c3ff080254c2576cab515d22b441fd840115da1abc2e6868d1c634a749308547254938be30e964d0c824f5250dc3d307ae286a714c211042e25e268ac3fd08021cdc68a4e27a11642a418190b29c2b025cb3349a18c1e17f4305860507fa100439b8739136a541c4d049bd957226f41ba899c9c270b340f24ad58bbe177456a432787a20f5c1934e03a7ee61c2700c37d2da92afe25085fd0c160fec1ff86b71c0129561fe840114aa541c55f484b87fa10040bd81791095345639c884a96d703c408a4acb8d8257da545c6bd16d52a1e3f5951a8b271094a2845878b262a1c54589a70b0e26ca545c58b0b1e2a4a543cd1515161614701447387f60ff4a9484728b272a1c56585850c1e17f43058605136a16542c98ad9152a380ebaa8a469bdb1614a904d158b2216244d94a8b95a2162c4de4a89aafe61d2239d3bf08e52a1e2c295bb0fa20ff42008a85adae15f2541d14d239e0a7c82b4a818fd60f9253fc77d0fd61e9253ec3d107ae079c5094a7b8182523a53cc0290c160a6492b83111f3204949df4a778622008c1fd801b07fa3d82532c331079d27d63a18352920b1164b9245298bbe177429448819102112c18880230036025a194d08106524914259905e910300a40168023003627d42b2c3fb07fa11c2194c4ab098a41ba193c1e714450c461fd83fd255a0c44bd683290c26159413c827b04e6469c19391148acb5eb47ca826d04e23e0c1938fc486530ca42b2827724ae3e0a2b2c3fd1fbe5eb42009507152a3fe42b283111f8a0e041c181e5134e5ac454f4329af5a0ff42009507152a0c4492b827b06520e041c181e5134e2a7c10c98a115250ca6bd6827b07fa0ffc90e92192fc246cc27c9321151d0c9e2fe8327065224145494311af5a0fec51f8a65062229dc8aa4311af5a299453c8a7b147e0c44bd68373134d0c462008a6523020c442a38a92862329948a38401230228fc1f581e514fa0c444408a7f113a26147b19529153929fe04289a694fb15245494a7b9f0629e6bd68a3f14ef08f44fb4a658bfa006c1244a4f87f60ffc20092450a8e49f250fcde701c927ce31182a30d324c1c4a649cd8fae1f3c3b949a584320de4bcd498385b20b4c1f081e6922b0f8416c490587f61004852925f119f43f42a4929a9097298ca838ada89b70ff41ff979483cb0794545945d03ce0b5c0f28a8b0046006c016802909b629e427dc6ab09f520962c2982c89b712840f28a8b167638a453e41e589b627343cc8dc103c913ee1fd83ff09a507960f284db139a379c542879914f613ec54386af0d1a212c54387e903ce287c1fd83fd07fe25ccbca80bd104a260a425c6af150e29ec1ff927b14f913ee26d89cd14fe29ec6f38a8504421e6430785fd07fe100459d8a7d08fa38bcb888fe115062a24392851d0e0a4a020f2c4db139a379c542822103ca13ec53d85c714fe212c59d8a7d08fa345471789032e223f8447789a515062a04544484b89b6273427d8a7f14f6379c542879907fa0ffc2008a870d5e1a3493d8a7d1c8e5e5454189830a3a142c94744fb87f60ffc4d28217122a260a26dca7703ce287c1eb84fb119e2a2470a87e7120a136c4258921111a54444f9484b8bba178454294cd14f9136e7198a7708020ffc5328911150a06a44678a890fce38540f38a1f07ae24142ee87cd09b6212c5278a832e8e29fa527c3fd0802541c5278179134929de1ff84010efe380a482c1e7143e0ff41ff86bb0d8213c453e44db83ce287c1fe83ff01e203e426d8982919f079c50f83fd07fe389c5438e07150629fc6f68a851c2650244c189052eaa233c53b9795282e29f26f6c7fd1bd9384e0d482131c265022713c4fb1c1b4fdc70644fb8f3229ec71886af1676389c4c18e3515125d5427d8e369c6b1e6471886af167629f471a8a7f08020ffc4888a6503ce287c36085e114f6174c70a97489c6f29fc0e0802d07f6006cbaa8a77134a05a4bac4e2788020ffc3cc8e310d5e2cec53e8e35122229940f38a1f01f229ec2e98213018613fc7134e35950a29ec2e981e7143e11f49ac8905119e51f427f84fd13064fdc5434e3194f607041fd83ff1c035cfc4b94b3b87fa0ffc6ea44dbaf2a29f20f3ce311c02136c16383cb1c62380426d82c715162cec54387e909f229f44e6802d004617f4014860b07f6006c1ff840112222a142e5944914f227cc358868f09ae02f40f38e338422269259dc2cb1c0129061088a4931862cec5204e31a8ba3802717ca7b07f60ffc53b84fb28d9136e70082cb1c020b1c71784f914fa2a2c54386bd09b629ec27e93691bce2a1226dc60b0bfa1ac426d4e2f9c020b1c1ff9859150a27cc27c8a7d05962a1c71784db14f61a4493d4e2f8bfa182c1fd83ff122a1aca26dc3fb07fe037c26d4e2d86920992715c279203924ee49d965a9c03545c7004a47a77e5eb2504d25707f60ff45048a47153a08f48a74deb93b637ac4e84e1392122114a1489a49c1700a400d80e69c03260c27c8a7d1c2629ec27f8e011c162a2a700c98309f229f47098a7b09fe3804014801b2922273407280c30ba641e2714c98314f613fc7054e27a806030ca0d4e1587fa100439c8737149e541c5414e139c023836a48802907f6006c1ff80e309a9382e53d89830052006c1ff948911f227340728a850186) (q (ReplayFast.packedGroup 6 0x12b420083ff079229c448884db13be128401483fb00360ffc20080e5131a030c481983320ba41b4251907692070ff41ff84011c8d0ca657085c10b0e0fec1ff8329123e5bc4c19859b153922ee257925490970fec2008ac4895b1e94250898f0c1e17f425687250d5e228c42588bb0d22283a451c4a112d2173445189e2895b12842fe860b0d6612b425083fb07fe25cc1dd973e895b38143d283c914de170449c890307f60ffc200927f24b212b494e49038f4a0f247028a6f0b82147453689030d2227ba481c3ff12064a1a49cc4a11405247e1fd83ff080249fc92c84af20fd240e1fe83ff080211f47238a6891770fec2008e3090971c14bcc47a58f4a2b4c1e48a6b0776263c4258acf0fda1e9456983c914d6276c20083ff12222b341da81e510ce27f2425c9fd131e212c3f787a515a610041ff83c914d6244456688670776276a433c1a90b922d9a425c7a515a60f24535840107fe244456684a103ca0b344c48e0b0776276c0618b3b157611f427f906a8f4b1e943cc89f88f4b183c2fe87990e4a10041ff83c914d6244456685c713b6219c27dc3b731850f2642583c91176240c1e4884b11761e9454f898f0fce13ec4ed8de7159a171c250891f0bfa182c1fd86b724c1247e4ed8de7159a171c3bf891f287623fc4ae94dc923f276c6f38acd0bba1dfc1e984a308fa2aec27c8b3b145a2b3c35f893892071a544fe4867894217f443348f182d24f3a45dc3c9109617344c787050942183c2fe84fb0e4a219e30583fb07fe4a2493184ad0d6e4a921e4c98f1096183c2fe84fb0e4a0ff420083c91bce22ec5548aad0e0a219ca8398731555219e45d8aa910960f2430784fb0bfa1c944c78a5311e2261c9fb886691e3379c55685c30e0a1f9c1fd8401279e161c01680230052006c0a689ab042e30b245dc4fb1b820f261e484fb072a0f2a1e4c02d003605a43d283e103ce27144ed860f0bfa13ec392802307f6181420083c91392099cb9543c98f4a264c30785fd09f61c944ed83c9131e0fec200838106fe2af21e4c4fb072a545c1e4484b8f4a13ec4f1889509f60ff4200884b2a0e2b6c3d289e3131e2b4c45188bb15ce34cc28e890311de543c4df48bb89f61e946f389e29147379c6ed484b89f61e944f18de709f6298c3d289e315a6212c4c748959b822ada425cae710961fb445d484b932228e442581ab0bba228c68a83d30b0e1f3448f889511e20e7455a828115b622042cd86631545264668a84f903ce2b1c1b2899111320f9c10c89be9323177445183d3123a1af445dd49115d5228e1ff84010ef61e0c45d8ae690971b0435f8ac716762baa3d2c98f09f6228c3d28a4110961fb44c84a4187fe10043bd87830b6e2b9a425c98f07a613ec45187a515a6290468a83fd07fe10044258ac709f22ceca668a3915d6391c56a8ae70d7e2b4456d484b89f6228c3d2884b13233834575484b89f6228c3d2884b1c062642425c5e1131e13ec3d28d1507a61af40d3821301e64e7442589be94830ffc20085c514822b9a3d2c3ff08021e942e585d1159a2906a6889bd8b6e07ec4cec7cf0bd11e963d2899d136526861fe83ff0802533472384f115aa1aec9ce499d8f4a2a7c4c787e70efe069c1e989fd133a28b427c81e71576380453d85e11132262448e80ff1bb20b2c567499d9b6e08440d395111126210caca98ad1576136c4c447a5931e1f9c3bf81c10c1e17f427d8725072a00b400d87050f4a2574445951905b605a44ce83cb07d62b624cec98f0e0a13ec3f3877f0f4a259c421896312a2069c2c3899d29be26f44d0875e933b29044ce4ad9a4ae0cd255fce47158d228e27d88a30efe2b6455b48a389f625a445149f983822afa4b4c9690ba6173c5694969956e174455448a389f6263c56c8ab715521f9c38287a512ba25a444588a32d12079c513951113f12b660e08abf09f7381427d4ad1ae8a34ca530c98f0cba2b3a4bcc2192f3513ee27d87f70052006c1fe83ff2912262ca8b85e9281a07940ff80e509e62b4453089db13b225e42e0847d09fe49e2530d5170b9229844c48abb018613fc83c4a6183ca17244c785870c1e17f4305860514c207b44da8e33135d07b63f781ec95a3263c3f78587005a008c014801b15522754bb889aa83db0df40f64a6183ca08544c787ef03560ff4200950714c20f9c4508843112e0734a2c8153135d2a7e4c783fd08022a7a562d05b1c7241da27dc02907f6006c1ff948913162ab427d80eb12e513ee27d898b140717f430586b293170fec1ff8e3509a913ee566898f14062cec56083fb07fa0ffca4489dd034e13ec556973f0b9e031c4b987b920d21c2452283bf03ca4fdc3f78a7b13152ad628e8c8e953f1cdc39c8da0943f43c42a390d2931f2ba44c78e0d156927861fe83ff0802438c87484e121bd263e57493f715d22cec562898f09fe1284014801b07fe10044f08a9f24ee11f42578ae5143e41da4f0cae916762b144c784ff094200a41fd801b07fe490423e8ae51bce278407280c320b52a7e5748ad10c1e00b42fe801b080a151c2a48a9f08e6166c56c851d15ca3814a4887251c7705a48784e398a8e41f271bc68f28d12ba61fd83ff15d21354c388e358052006ca448aeda8ba038a574cae915a200a400d8ab515da1fdc7029489281a2b944f080e5131e1704061850b20f1) (ReplayFast.packedGroup 6 0xc743b843c988fa0de40f381e5077a039450d83c90052167c2c38e2906ce293452d898114b2285c4e485df02f6021407881a702a64d9223ec37306ce28f21e4c3c924ae46cc011801b01260d6cbfb43c986f2079a072c37901c90ca63a1835681cb07941d9832913b607941ad83b306520f241b9821108020ffc48883fd2a0e2b54014874303ca0ec407287ff03ce18145248a45142629f44f48a430b9606a40bd847d12fe0b34bad83a32eae633223ec0f1288e62b21e4c36714b10ca60f283b101ca10041ff891107fa0ca4a8383731492271c5228a43042206a4a048909108a50a2194c60f01ca17f4396802d003605a40f3802307f6181420082f504ce4284194835f0672271c1008153216d0ca6307802d05ea03942fe872d003605a453189c9147a1c2c0a990bf05fa092484e419d8bba0672072c3b503c900a619480e5005a008c014801b0792262c4d543c987fa100423e83290fee12b41e4859b150912b6a2e8328833b054c0ce43c9865203941e4898b15190f26011801b012612b419480e5079200b41fd865d1c1a299c55489870776021c0b484fb1bde054c7b5465d8046006c04983291c0a263c0168a610d5e0eec0b484fb02a61974570898d0b8a021c7b546af8792263c32e8a70895b0ca44c584ac89f700b400d81691bd512b623e832901ca0ff41ff84012912391c27d447d865203944c5948908fa12b427dcaa501ca2754554802d004600a400d89ab02d2054c4f044ad8652262c27d80e5291227540d4847d1556381456a898f005a008c014801b07fa0ffc27c979509e6289c4c380ef07ae084c4d5817b11e511f60728aa9255613ea194c6af0ebe278c23e84ad0652183c2fe8725005a0fec00d89bf02d2054c50f89e08ebf1abc07288948d5f12b41e486af0ba21d7c3d284fb0d5e12b42e88dc113b91e964c7860f0bfa1c9419484ad0e0a170c94a475f87fe10044888de713951abe30785fd0e4a0ca4256898f0e0a4a5227dc0e507920ffc2008a6712222ab223ec4ad131e0ff41ff840109f6391c23e94910d5d13ee256832901ca0f244c7802d00360ffc20084fb0e0a29d455b8adb137e24446e08ae702d25f944f144fb895a0ca430785fd0e4a0fec20092552522150494a44ad95a610041ff83c914d6244456685dd01ca2aa43af8a93095a13ea3afc75f06520ffc1fe87a5089e499a3d2c75f065210041ff83c914d6244456683fd089e49a42d3926c8ebf0ca420083ff079229ac4888acd07f61d7c92685a724a11d7e1fd83ff248113ee6e089da86530ca456980e51552001c1fe83ff1b82276c2568a9309f62aec59d9795159e14344c444fb800e12b4549840107fe0f245358911159a1df44c787e7153e14042818acf13120b2c51683d70d82247444c96891c2512b620083ff079229ac4888acd03521df44c787e7153e0394554858707f60ff44d98db7042212b455d84fb145a079c1be94872d6113ee1eb8aca895b08446db83fd07fe13e42798a2d01de0f5c4d04329865212b430785fd0e4a00b41fd801b080213ec3af854111e11d7e016801b08024a7c2ad816921f113ee016801b080215642a3855f02d243d2194c4ad0652183c2fe872507fa0ffc20084fb044252442f487d309e21abc27092730a8249d2357c0e530e22a9227dc3c9131e1c1427d8a74895b12b4194860f0bfa1c9407283fb07fa0ffc2008de70d5e13ec931923f24b6169c5568ac1167661c2256c3290c1e17f4392898f07f60ff41ff8401095a1abc3af870513c65de42e29259247a14742708abf15b51d7e1fd840124c6496c2d389dd0ba25de2357c60f0bfa1c941e4898f07f629d453787050b86498a256c60f0bfa1c941e4898f07f60ff41ff840112222cd453a8a690e0a48fa23ec3fd07fe10042b08e4714aa2b1c4ec976f135d0ca630785fd0e4a0fec1ff84010652490c925854309590ca630785fd0e4a0ffc20083292502150425643298c1e17f43928559095903963d2832908fa183c2fe86af0e4a228c250802907f6006c1ff9399095a4fdca4884a301ca4182357c6af08fa0ca4250802907f6006c1ff939929124fdc072907109464182256c3fb07fe1004923927f0a8e4a2223ec47d0f4a0fec1ff8401248249dc2a0927888fb1e941e4898f0c1e00b42fe83fb00360ffc200847d122238146f3872514ea1c1492a92910a9238ea23ec32916761e94250898f0c1e17f4256872508fa1c143af802900363ca23afc3fb1176212a23ecae708fa2b1a256c3c906522cec2568a6f08fa29a2256c32927ee1abc3d284a1005a00a41fd801b07fe5244072891f2a060ee43dc816f095a151c6fd46af8f4a0f242e085cf1146381453783bb13b912b693184af210d0d9639c83650ebd0ca6194840107fe0f242568a7112221e94250898f0c1e17f41fd8863306652243928aeb0d5e1c1495092910972496a431c4ad10c6240c5614863865212b420083ff079229c44888ae10f4a161c30785fd08fa2204c1988cd10c6293c3929284919b11f41fd83ff0b36324454e48818f4a12b420083ff079229c4488952f15c10ca62508029003603ac256840107fe0f24538891115c224e4561847d13be1e942c383fb0652031c44088cd3066490c25d9276919b277c01683fb0036166c0b489b9119a2a72194c4ad08020ffc1e48a711222277c19487a49273))) (q (ReplayFast.packedGroup 6 0x104451b833d077e284219ec999067a28d40e0802b00320bec1bb815102ce0fac11c8233216a0c0c846433d882228dc1df8a11067a05444cc433d945600640e0802b0e06104451b83bf02de28442398a19034e08e411985ff13320cf410881cd0ab2205c70492ca867b20ec445883f110a28442398a19034e070401580191332059c27d835b070a28540bc82dd16920cf2208c1c109f210445154505810a3d1a27dc239046608d44fa8335142a28441af82dd02a242d2208c703047208cc385841114220e1c19a44f9946a1c1451544db842250449ef4473876211ca23ed76f145511ce50883b3138600a451881a9005600641da8a3713ca172c3be899902ce537c0a8884312ce28dc5088611047208cc2ff823714561cb43858e27213a0a843d44029837a00a2217c4a1042a0fa444c888b1142210c0d3810f28ba28dc3bf9471085e523ca3493e1054659e4051803b2f4110bea2e8a370ba228aa200c6cf05890ffe3f7951a87fb19743ba874307110fee3d587bd0f510f2621288cb11d613a43e4969e86530aac4368890864f15b441443118086189c9c342cb8d02588215cc2bb05a109263b087670fc5079698b840a833b1f743e9876e81cb1cfc3284095a14a4c6441288ce805b013404a4029847208dc3ca83ae80472bbc1f1401b8aca006c35789f68037067401485a10572495c0ce802d0052008c1fd860508020f2451f87fd1526006c45d827304f2136c54780e50ed60e0c132910b2226151c88d40e5a4ae03941fe83ff227e45042709142803700b451f801b0046025c2fe82490db2495c072802903ca5fdc30991b305860aec3a198cd108a12b4c3141e5805a28fc15c801b0046025c0ce824901ca00a42c383fb08021dac1c383832fe20794528814d11d90ae60ce802900460fec00d83fd0b42025c42541e78c4e10320cec2490db2260c2fe82490db2182c0ce86b30b0e0c441fd83ff024a13520cec19d03ce0f8412486d90b0e0c4401482d9025205820cec58714f100b60148587005a1684baa93bf062100b6011801b064e0b2c049801b005a0bec0b6819d08fa269c15c8a92864f00a42c3802300360c446a18092833b00a42c38023003606741888d43148e024a0cec6af04920394014858707fa0ffc16587fd1c0e168454a8327134e2614549817b0a0a142c10b8a8f151a533427993ed152e03bc0ce89d0859717d401442b982aa039401483fb080243a4863876b143d09262178249005216842394249885e092419483c901ca00a41fe8a51130a5a141658a8f144603e4360824d057221d444295131c0e2a52217c4fb153a09244c6832914ba10bc07280290b0e008c00d8097137213e40bc875f03ca08640d08e0709b620bc56b8ac311d65a823afc029070e282227dc24909f62632124c10f277e522c08780230652006c04a824908fa2942307c8210f49092600d8023021e025421783290c0a0994431875f0b0e006c011810f012a0c4430282650052183c01685fd0ed622040f381e514460e1c12682f5049228fc7cd8f7106063e32440c5870036008c087809501ca00a401683fb0802086c70389a7152a2a4c69b81a10e765fc4417816911d6379c55a8a9690c7006c011810f012a11f2217c07d2916218c01183290c0a09941fe8881153a269c52882cb0106288c126842f04f2495c886442f8652294454e82cb144609341fe9685151e225430e842e912b0fec1ff91af09c246c2217c24d01ca00a43a886410cca248ca02880710ea5aa4217488180fa11f2431c8bb11e2269a32ec7fb0edd0ca6014832900360e0c1c281e507fa1004a8380e50b0e008c2b2809706221dac43182190cba2b5c54e817b0116609a32ec01b0046025c1fd83fd0cba599c51f465d83ca0fec1fe865d2d0a0b2c4409667043203945118a8f07c6226443882732809220610c80e50b0e11f454a817b304d19760f282190bfa006c12480e50b0e0fec1fe865d113a20cc45d81a1033e05ec54a914f061a5aea32ec1e504321972431c01b0046159404b83fb07fa212eb3389a68f4b227c1f14565805216842b2465d81ca0f8a194c0290f4a0ca42d084f99372039401183fb00360ff454e809701162202194c84b114600a444a8329236613e49df83fd0802541c32e8863119a022c478c08912ed233607283fb07fa22064408fba90c7269c54a817b10c522569df83fd0802541c072860f0bfa182c3028173041237dc32e8863136a25dc4d789a701122252431c21910c622ee04580851309218e072858707f60ff41ff8fbb1f7a3efc0d088351042218c54784e126ae2612451c7a50052168400d8023012e495c16591b32fed22562128fbc91033ef4431c44d1f81212e01481e50ffe079c3a1860f005a17f4302975b2e021dc418e872c908b5f3c7e447a58b0e29da072c0e50d5f112c1e4c02307f6006c1fe8e1481cb0f2407289a70cbb0fec1fe93bf08e90f2607280292eaa269a072c35b00520f24baa80e50cba0de41b381e50d5e294232ec65d08fb0fec1fe966681cb03941ad860f005a0bdc23e837900521d0c30281e72eb51d7e92b97f68d5f0f8401487430c0a079c0f287ff0ee20c74bad465d8046006c04b83c909f75d5401443c9a77e161c1e48310895b1fccbdb43c981ca0d6c1e484ad06f20792256c0290e86183c016860507c21ffc0f3975b05ee) (q (ReplayFast.packedGroup 6 0x8d411997f7012e0cf43848281130e263c1d88c3712c1263e52583671345261e19e82af047208d4303823713ea0d44bad82030fae0ebc539837f13451c261198235046e2662015c23504665fdc00c80210122142c04b846f0896049411c802b13ea1c2455c89bb06ea266a384c985067a184411c8233045208d411b912f223a442480f8993227a0a0c127938507e618745418ce50dd64f52015c23504665fdc00c8021012e11b42378091024a26140b38611005652749d88709133e28ec52b837302aa4232384c33d047208cc11a8237049a4424882910722164434889835d05060a0430e86412b91059e19e8611047200ac01082330bfe08d411b801917fe263cb1297f702ce02440928097130a11bc2cf872b293a261c126899f1476297c52b8ab90e122a0a4c3c5ff0c221cac1198235221259f455c89b082cf4d5400c8021046a08ccbfb8091024a261404b898f04722ffc19e82af0c2200ac11b82d12922261c0b38961211a451c8979109132609349c293f11505263e11a833d055e008411980191342263cbfb8091134e54a416849a79342263c1f78c311342263c1de83bf0c2208e401582330bfe00644d349a1846a0084119801913425fdc2cd8096934f1c94c0b49a1846a08e45ff83eb0b3a0e424ccc2712209264e11982372311263e11a823917fe0cf4157832507d6263c168499186a25d6c10187d7075d263e6eb8390931b2ffc1c8498b8b7620c24c4d5c70419261e3a0859f104d261613b8235046e26044c1c29f30912606136902e92ff081c3f1497d84360f9a4bbc0f319fd25d61c18dac8fc305143f049698c4e2e92174c18105d1258e0038e8a92bb001c77b4939800e395a491c0071e41247e0038eb69223001c7744909800e3a92481c0071ce923ce0038f2491e3001c78848ed800e3c72474c0071e4d233e0038f04919b001c78f48bb80360abc19e93ae91470f54b594895afba1962448c3e116bd2206108942890eb177ca694863ad0247fa425c37d2d612096379863a902f155cc0647c986d653e23dec21526e51eae1b195328f530f0419e82af0f4b4fdc16747a38bd207f41ac475f800e3b1a3aac0071da91c2e461959a8da70cf415782ce88e7024423946cf8c2217fc3068607132d11ce119823508e51abe949917b05424762309d8ab0789182e3f598748c0b507c08a45658fea527a285c233046a13eec2284db84e209dc8884411a26e450c17f9094867b0cf420880ff30a61b4a217c21b2f3510462088233046a10bc239c3eb2fed10be19e82d9046a08dc365880115c60b12208c02100320242202ce2b30123cfa19ec33d05a227942088a2527ee25f40628473080a25d411c8233045208d411b880109b61e6421787b92922408c81d904320f240cc83e85e91386173c31486eb060607ec38998ab0c86250c50c8285123110be4f28473080a10ba26dc473080a10444f28233046e23a481c4473882211ca202c411080a11cea4897c2880b101420888e90fea289419e8a1d291217949fb89c312fa14244cc8a210b4228acbba8a34880b104451289e5046617fc11b801908e6288420e85e3080a28aa239c33d133211cc2c2847daa520b3a239c33d143a08644f28233046e3e642cd85a1145628bc6f48a34885f08cc11b90388823104419e945d05aa104421784730bfe00643559882885f10bc20884db067a28743fb8e090bca28ac51a89990b360df4c508a2e885f10442c28416882328dc2178a31005228643bf833d078e10440d98a1d0fd6136c1f4889b126e226423989e507a208cc2ff860d046e524411084fb299a28cc35881e312fa28a43478587064617d42f086bd207a1d5451a442f946e10bc2e18a2a885f28dc19e8a1d09b610444f288530d1e52445194411946e0cf44e183cb0052279419e8a1d0fd628c40d485cb14f625f426d8611005608cc11b8a2b0a6a5a2421788531142226c15182a5108624dc89381cd0a961042239c4db067a11cc285847d00520f2a285c019004e2bb4239c0df08e513ee26d89e5067a2874a4894cd146628a43478a8a89b70cf450e8219133111f651b8a31067a287405e89e508fa1a3c5199491169e270a23ec33d143a1fac05e8be91386037ca4882d488e70cf4167442f867a28743f58b4f146200a42178a18833f02140cf44118b9629fa19ec9e51332104450a833d08e628640158233046e0d9c23e83eb0a1628441de89c309b613ecb9a8a8289b7104450a899906ce15941de89c3077e28dc0bc8473143208d41988a2b02a6174484f826b09b515961de89c313320cf4119914d06621594846447d88fa104450a8473143228441c7850a88fb28d42088a1513320efc1de8a3708fa270a208c3eb133208e411a8bff145e05ec2398a19005608cc11b801913ea0d4c1a88a350e621f741048591082228dc1e083bf1386059c50889e5034e05441bb908d2dda17f614f90aa8823266451a859102f60cf42398a190efe1f9c2fe8a330822161c4f244119332177c2398a1907a6258c4ae88ef123a532c35e8423082117f64cc833d059a25f410b808515b9161e3f4868f0f45142e16e850a8acb054c51544f9842e02140cc433d87d613e4508833d146e1c1c51a8473143208e411a89f5142a0b744f2850b847208cc1ae823d225d0cf619e83c1138513e619e83bd1385104627b8a28867b) (ReplayFast.packedGroup 6 0x127a2d9c5b312fd28e6a158f5a8c2b1854017853701ae28de0db849101750bf651b830705fa42ea51bd0c7060247a251ad17b038e408a519d01f2292071c8464a31837206d401745798af25282517d2392e4928b60c0814a9457185409542b58d7e0ad2514c21d29f5289e042821706f251542174a2583521fa42e58a23a9ba50bc9ff4a2188d20c9a1fdc7050ba20fea50fc62b2dc5287645d82c494370aec5fa46cd840a4d1c95986cd09ed1e9e0a486ff2c15113622684bb00cb189c01f86eb07ea04bc2af92fd13c20c1448388a7115a08449c181c310ee24d4b4782e50e2605e43bf87e70f4e4adc49b852d00ca2122276c039097613b250cc2fb048d285e31393f2942b0c14b4749078abe241c9c081e6942701249754a119422284c87c855921a9284e2a0854321b92846bdf9100941f042c9c74a0d8b2a5132505c7432d7928165028cbb19661a3465f4a09861a6172502d6c71b4a1a546e744998936126433f85ba940718b4afa8be50dde1bc44df86b094031d042cf877693ff1f9cb9647bd842a62a43de49fd8f7229924fdc3bd048527e696f94a293ef265422249f1846a1eb43d986a5276a074a4f7c7fd0b3a301a4f6c03d007642324f5c6dd261527a6ab3931293cf011c092938901cd278631389e093cb34fcb1c49d98a7e114c4ec49e380264d0a4f0c305236d277e3cc870c93bb4bf44538877025e1bacb47862725fa2744456836b2b5527662b189d92b2e55224edc3c105b127662b1932489db044427649d58c3a010c20749d1a5fa010c80149cbab9e5fda4e4c62727de5b8a4e3c2c5059d0dc61b88d77176e0ddc67849c58c1217ec35949c38026574a4e0c3251c811cee39d8c8e937f1b8c72649bb8d461aa40e949b98d4a1ab439349b5877a0b423e2c04729511c86390871903a515f6185819116b1060e313855909861e7c8c78958801300240c1857c856f0adc3e29460936716149d049b1888e599a4d7c30d216926ae3a08772934f1644b9049a38ffa4fb24a0c68d1281265e40193ec932b01dcb3449938b96619a08cc0c1023126460d681e2931f1af4b53498780c24ea24bdc109005d1d1612c98788af71fac34a96e682bb5b0c96f98c8801315eca6a874505e90006000800902b9245e3ee87d30ee121d60aa836f0b1605ecb7583e29097035c09546478c8e621a00dc01b1a1d1e4600d8790836f006c0db47a980364d120d6c01b03591c9e00d98a28e37006ca2946d38036633a367c01b0e351ae600d97b28d3b006cb2e46158036548a308c01b2a19181e00d93a288fb006c9eb447380364d72166c01b265503b600d80ec849f006c95f424d80361ae2017c01b005d074e00d861480575b54a3183fa8053074c015833d055e008411a8019049e00a4167897b07d6265404883670d3900a6127802b0c2217fc306860700520d9c4cb41cd89124db2014c02b03a611cc087802913da093c19e81cd077e0b345068a05049a1dfc35f87e910ea30a44ff41cd8056074c239810f00520cf415782d128ba269a014c33d076e0ee401483b11382283450089f1042a5a242e58b4f10a606a445088991086225c43881cd2862501401d891688e7093c015833d055e279c1ae847305a227c4a4883c5138200a410a8a0107c61c9c4504473849e00ac4f3835d03a6184411c85ff046a0fac4c3919505ba0c0c4f691ad076a1cb2127c1d3005608e40108235003227ac23989e7049e11f44fa899506e609344c8897b01221a72239c02b046a08e44f58bff13fe074c19e82af0042006436789a114160dfc1268473059e25ec04883eb0d3b02147c7447380560dfc2c89491059a27044f88211314227ea126c02b0f51074e015833d049a264c0e989eb131e11f20e9c9a31326074c19e824d005608e411a86cf08e60b344f5898f13e2268434e8351141605ccbd8807d109511ce015833d132611cc15782cf077e2832239c9a30f32269c010801908e6268c3cc86d3134f524416683ca9347264c19e824d005627ac50289a10cbe282a4d0c239046a0e0c4fa499f88b233924cdc3f319ca00fca0a499984da42324c9c33d049a00ac11c8021046608d400c89eb049e27d423e899313220244bfb4991a92226424c9c33d049a27ac11a823913ea1ea63d48a0a932300ac50583c5059a1ea632f8a048e4f210c3de89fa83a70cf4126802b13d6264c127802b13ce08d411c833d055e184401082330bfe009c00c89f5132a2644048897b05a6038cb4e80850f521c9c0e94993867a0abc0138019131e264416783bd01c526461198235024a5fda4c7c02b046a08e419e824d13d62ffc4ff899502f60abc1f5838305a20b3c4f88a0b0d3a09cc4254987867a08cc11a824d06ba44224c2c28122391a762c2952888fb0cf41578239046a181c11b899080570cf4157802b0d3a0fac23e82d08d3b0064010823504665fdc048802b067a0abc34e424f867a0abc1f5824f29220b42015c33d055e00ac3bcc3eb0e131e94168450bafaa5fac7b9424f80360cf415783eb05a218442ff962507260f141e7874326621de2114c5cb10a5059e10c98268057059c19e8239004208cc1148235046e0064bfb8091024a048c04b8129130a112c237850b2b8e00ac17d8709225e4474884901f227a0a0c140824f07e6187467295c9114e451448c88250dd62a0a384c0190042)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3bfe1bd837f16ed39760d68e5c9dfb012479d47218d8a1b1c39089169df7571c9da4ef983b22952618c64718613bdebb28cb69deb1b949b1966a9de745bc3724eed899657ca43ac21910e9390e7218bb506f62f42775d25127324182774c4551efd3b960db85b89dbf080c05d824e9cff39fc22443ad875a051417c49bf8d4e1a84371872715061eb44df4ed98c5a1c9276ac46d01c93b4e3168eb29d9f009420a4ecd8e8619cc5a44d3586ce34d2765cfc71d8f09e48a44ec59ea66262761c3252a7a280a75cc62d2a7a3ae275fc2f52cfd3af6a498ebb9f2e12fc25b93ea99233d4c96d8c909d73381c3b44eb7897e129425b905887530ea41e581b326e93ad6ae389be8d731ae4bd84eb3b15e1c92648d801192128be1398f5c920b28bc230890508a248ea757d04f124e40fa203c61d25ea101a74fcab91d3e0db41ba8bc09d574b84a9f4ea9809a1352753c04d29593a96a4883ca8e931d24328443783a61d2421b4ea3a33a09b489e4ea184e209dc8854e9f96420dfc1bd8b8e9d3360d491184bb20a526064c0901e9d2f471c823829f22793a4e0bd81669d2318bcab54b6787ba1b8c37086a116cd3a3e1ed820c9d1b118c22f92529d175f6c740c4631d013a2619083929d0f0c649a64e858fa2458a741c013003a4c0c1224e8188b23eea73ec601089139ee1e583cf05ce0eba73cc8d50a3139de13991929ceb339425d98b29ce71dc4aa187769ce3036c52e4e6f868e0e42735c1d907420f2a734c3230725399ec018f7c9ccb452c13c8fc89cc70c6c0b64e6184f2407a59ad33f1669397651883ca9cb34cfc83a444d928e11324f1c243118e17dc4f14e578bee180c3924e5384f23fd2728c2791e95393e2318f7a9c9b17e4965457d806a15f26bec4b91afa4d9a289c4e10a263d44acd4e4986fe0de46204e47a3ae0c348564a5d849e0e42216c42d09c22972721c37f06f235a271ec6711c7939061e783cb062634ca71fc6230ab21e7cc1e4e3d8152138496a842c966b5ad41278b349c775b742d14e399f4a0a847bf4065928e019271ad213208e0a8c8e34e338dd645fa718c4e109063d442894e2db09a5c6a715c2a5242538a62fb95b69c4f0c646994e15a07a3854151983e9c2b407c15090369c27571c9da82609c1b0c6419083549c17096401740ed8d421a9c0768b5e9c0f1ec433a86b694bf2f4c5da8b63169e2f322d6ca5f0b5a0c248784e05ab7a58d2701cab506a9380602b987e9bf70f2cbc183ce9bef19d43cb4def816a5a926f5c3232d3937a655a835893a3157c4e84d73879e35cc1e54de7816a0a6a3c9c3af0f1e1e4a6edcac1220137660c890ee9baf0b9c1e54a258d1e28926e0c7dd0fa61dca6dbc3db0fc62b5e9998ad691cf239caa44d3f8fae34fa6d6d30916113686393876e9ae70c4c1d74d4d894641c26a0c7b90c5a19cc35847a981aa1ea2647c681191d34fe3428ab49a671e54b624d2b8ce61e5a3e2c0472d321f1268ad78b01d5343e0da820d02820eba67fc60d0bfe1ac21a1c34305e92a5e00e8a96992326542244c8f874e0a5a611d8c1276113d624684f4957f2afc6b98444972b308c5ca8bf094171ffc5054c31932a111a616d2a904bd301eb77852e974b1a843fa8b678d4e1ec45afcab50fc52d663eb83a306a92d261c187210ee12d168a6912f060a42325a1c3bf076a231c121801525792cee06d8a648b3f167c23a4b3586ae0d64189839295470edc5514aed833a34ac39083888b3f11e42cf979695d71d0c1c184ac95d31fccc664a6d918e090c0098a6c95cf1b2c157833d07be1fec39387e295cb4ed41324ae38fc64ed455a826495c30d243f14009a65a002256ec55b14212b6e508855f279d2b6633a8ad78f1e074a56ad47f0e92074a4c9c7e7132510de21b865095a70144b4b47938f26074a552c60115492b46c60863a959f1d648284acd8d2a53fa565c3a503b20f2a563cac71596156c2ae9214959748442af9234958f4b94860855921992b0e2af855d24b92b062aa85570aa2498a55fc64708892aee7e08455242d2ade86692350a9648a255ac74b0e8e074a2dec1b70b792ab62b993e28cff19fc3f14aab864a0f3a554c5952e812a96304874e954717e4b2a47698ec61da43f14a9f8abe15749304a9d8cf2074a54bc02503152a5689e91490ab64232549c2af067a0f7c14d824d2611235ea7981dd11ad2a3e1dc93a6951b1ec43db87e28edb1d943b687e28af301dc2bc4a8b9f46057a3c2c6b70f0a074a542c7fb0e422a0e393877094ff031c0628b0494fb03046194a7989ea6324b334a7788ea15d423c4a758d3e25ca539c0ad01c529c63a1877094df18c499c4a6d8bee0992535c64d1c5929a623986b094cf571c37c834d0ce6074a532c265035a093c1064a638fae1f3c3b84a61adca11642318f7894bf16b484a4a5da58a144a52dcb4316821c145a244738e4e11ca52cc7b3315d07960f2842c94af5e2c0734827904e1dd4316872694ab049c090820c94a718cc6a04a51a74a5692527c2050412052a526c0ed0f75292e3c88a3a94930f3cb68833481a3034442b4537803e14da523c7910b6d28e651c956e81a300ec415881901a129162dc9376948705040c545ad860e0c2c8bf45279a9a558c2d6449f8be6199c29385a5093d290674b8598947f4c44ac79648947b1be417a4a3b8cfe) (ReplayFast.packedGroup 6 0x4a40918125223e1ad432e85b10b46025448282ce8b630624a83820d0a6a0c5e2d884d4812b0e4c1c8809927ee0b44091911f2d6a60c432e93b1012a012418b934f1dfa29741db8eea91771e2c574471980d617d404c465d8c123e8a175cd690cbe359a167cdbd0cbe36ea035c2eb20be41fc9fb82cf00d658fa1fec6cb00521a8c4dd8ab504b61942035c76b0ec611c4026863301220ff438c86f500d50ff6048806d1ee222ec01486070ed20b143408f0c85d70bac1c9907f0b420ff2175d05f05d61974b7a83908aff4b242bf89569d53011cb0c8a1c96cf1c1478f49b59c4a31c4a188e1c85230b9c6db87d7156a0a44bbe840085d726d417582ce92af255c93084c120c10bae83f82eb15db6184742865a85d741fc4da8f7109de1b8416782eb008e5864a7488bb058a0edcc5342eb936a417c32e907f059e1b847b884ef05d62bb4026862f012222ec03682c50cf20a6c1dc86b695db417c4da865d20fe0bac27794f7082a2d9c4e38aec96cf52449dd4aeda0be11c483f8585136a197417583911ee200a41ad807d16ce57449d88a111d25292ebf797e6938f353475b905920210bae37186e1072213bc01486a90d461e9455a8b5f29ee5384175806d04b602445258ea885d70b1432882ea8cbb26d482f83830b4205843fe81ff05b200a432e916715da3efc238873d0e7e18bc99481d30cf2271a840c6ab05b141fe4da82d8a0df11bc26e4e939bba2f5c7498d6e936b26d4baa8392936b023c0468129024a4fdc191906f136a0abc19e8990a0eb1614b38506faeaa0e44189808f011a04a409193f705a25174157833d20de0f2c72e828f14ba0832719ce33226d41be157833d079639741d7820d0fb20d1c162505da7ee1ad2820c15702aa2d92815c2cf28420b627e4cfc920de516c428885710ee2064066905d124e4102408d02b102141be7e4823ea0bf417c16c906d88da392a835c7b30f5a2d7a834c42725bd417e23698e4a0b31314c0e503d8dc61aa4759503ba5be4f8a775d3d130f134fe3ee8d3e96433bac5904ca186fe0d9c6504f7dadc200ba6a7cf7d0d692b761b38d4e95b726ec363865094232b6c508855d15b93f961c983890ffa1dbe3a1876e9dd70dfc7f24e8f997a197c65d4cf18c5a19cc3d686b08cff424c8ba83052269051633f8144892f19ec24b45b38b663baa0a2cb9306f233c20a0c14502823a3c1795031afae3e3a5d4c35d17512e6e32f8bde86db0dcc1b6835d173520468a88811204540863f9877099f32f2467c8151189119fe1b9836d176d19ee33d867e947728ecb3598cca03b608c32c4a518cde2942808d05b0966490263dcc7b19c9400e57483889ff36334572429d89e613c4a7b81ff04120a72035c06b07113f961b48b8c9fbf3f7c5fa4fc9808a3f226cbc6630cc2365a5afc3dd16bd3f861bc8361175529d6a7b8a7493bb157c4ee47cbb0aa2dea3e3c7cb0f8d1f063e08d9a9fbf53dc34f4f119e2232641b38b769baf375c19a4fc9807a01048084fc5a8560f2a7dfc7d70f9e1dba696cccb16f616446624aa5954a1f8a5d1cba31a5a0d9c5dd4f0d8052024478681d29f6b12b4c364fa38bf61ac2641c6610cc6320a7cdce6d09a93e6634e84f69f2b1f6427b4f8f9b4e197c6d24f8d8422054c2e897aa9f07317432f8c5e9efb18b43d986730d653dee9bb8efa9ef3378c32f8de09ee735bc6f18bd71bba269e3f789a69ee3005c9dc4f69b0a62a327b1ccc91e3b197c6654d0b927e4b1cabb42eb84120bac4dd44ed88b613b24f8c6ad13e127ae30c89ea93bb0c144ee457d8a9615f24c7c4fd131d269e1be89a68af7171c2bd44678d82119a4f9c4c713e5162610c8588992f342c64b4ac38fa23c72483c5571585212e021890686cb1fbc1b240fb81f6212a188c55f06213c6637e8f18937700a44dd43ad8dfa0eb27b0c319073e17ec2fc979105353d6e35386a10052074a7a8c30d2c212a261098a8893e719bc4f945898b1262820f6c59503d91846ba686109e574b7cb614ddb88fa19426bccd771af21c146b74b2f86fe2cba53ac4a114e934be6ed84b91a5d376e90f84a3244934162a68dda95833cac5608d049e57497492f855d21ad12de25b8f2a9bb7154c6ed45ad8b5a54aa79dd20d218e157c91347e18fc20cd2794d3271e513cde0a987052e453cb61aa974d049d380e701823506a13ade6a6927920f212bc9284d4d9d6e353256ec54515ba496a25bcf2d096e12f49094f338c0200749a14f3186f60de45f54c6998d244f238dd74d0e353cb6912920d0986488a792ce991e4a12fc8234f2ba466484425c92229e532edc1b08b9e97470de41b08ba29e4f1fec3b84f259d32484269acd3517853c8610a8e5f8fd6397a78fc7eb1f6a257a56dd3cf15b64f745084eeb828e2fba6a6ceeb2732353256acad50fc50f6610c83d89e37571c78d4e2984c238a412f4f1d846a1f5c55a93289e371c9c6d087ad0fc53c661d182f29e2f4aa49a14f1581aa036c0174f1387460c4cb324d2b836634aa514c3cf14520f1a788c37906c22dd2506d6c308e922f645e8c0882cb0844506416382c605940174f0f88a23f92786c06d01c934ae103897f036234aa785c21d01be04aa784c7ef07c92bb636286c715d9184e30983ce9e0b52441e74d7bad8635ea4f4c03d13d13c0e55a86509dff3bfc65783791705)) (q (ReplayFast.packedGroup 6 0x292c13c97f09e834ec4508490192b6240436a8f41003a09923efc7d10fbd44c601f9478941b2834bfb4f3f9e7e4dea7f4c04d017e3e041368f929ccf01347338fe904f202fa893c5a12a413fbe7a580bf1fdd2f6e5db8be104522f6a0d7c1af01750d161ee83450ce5447e88f855d0a8643a2890d2b9292500b6036802c89e34b7cb6184f0a1db447c946854b21d9447e87892910a8a4a520eed0fb2546152c94c41d783ba075c03451158c3e187430d915a8b6715c42b785b2820b041427b42f187b60bc227ac02f020a13d2889c1ff0bd5442e4ca908e9fb3442c22c8fd8a077434c22f8f648b8317046228d9f0b8a368a2e0c5c11b72172462445c18b82173c6264fe5872616847f24fd3a07611d2278c4f309e20424bfd44659fa6118422e84651f9d3f662318fd892f7028c4cd4105820a25ea888c07109ed442e92a845f1fed441e27b8105120143e69f2895a9d9f14bc9d88ecf2ddd43d60f3862729e9437e2ce8392a15f3ebc8cb826b22613fa67f4826b23713ffe95c826316bd3e2612783589b1f1e246c74f7b9ef64d0a6c1cf891b063ffa847c5a10b3a110a82ccdbf1892172c6dc503daee6532a7ffd15322b532062e685cf0b8232027e8c5cd0b9e314a7c4d18d317a455a7add5bd09393cfe7ff8fd10a863f62798cbc9010a2cca766d28d252a151c92849d7810a275a759c54324993ab67568f889b0715642a091869a470e1c03547df8fae1f743ef8ad48283050417a4c3ba9ee4ae48434bf78c8e074a5dcc27b1e7d2c8e1bd8b6e95ff3cc46c1837f17711a6687a86989573005c01292bd04892a16355902a937f0cb41e7468187960c6c699426f854242ba09ec0172d35044e09e966481cb524487c826f27ee00a407289bf22de044c400951707960f3c1ed8ecd01d23c443408f28937f200401495c5137d29fe53f939e8e431d04b6d40e584de2a0c87c88010052524435586a90d461c9c413859d2a2e0f3c1e58721150a0f6c3f180e5074e1c247a0810708852a0e2d084788afb1d6c30d857c88130dac691426fa7ee044c68e8eff081209bc57f91da84df43e41378112881343e408993f7220209be40080290d521a8c2f4951703fa423a089c11321f2437cbff8f2b09765f7a089ce8b21f22fdc37097df081220049fb8f2b02264fb49cf4113a1f25fdc3188245002e3d2485b8bf71e56571c204880127ee16842cd84751846108c089948914b209bc59141139d662ae41378a5b17ae378c6ee8113022230ea204d0f90d461aa440080292fee1024b228a8288131b645fb90f90d563a2cbef86e12b8e5fdc7a493ad002a3cacbff8f5b0812156c2ac903d21a1102682c8409115a22a448788d50a32143c08884df1eba20c40e385a50bad4406a4880e8a1fb30e46c385cb1b192c2e5858b4d0b962d425fbd0df21f129fe53f8bf6a1f32bb4850d5170e112ca62b78d7e84df2af4bf8826f21412bce9d88abc8d033cac062868106f22bca53eca7d16512c8e3cb8cc295e70d9c591447f8fd611fa340caf506c22bca1d5c3ab0d01435633790d4912303044488c2716c20dac62050f5a60e102a76fc35306a22ad410486771dbd438e1048ede9f1709ec7c54f5b9f8e09cc8d44a5994b21eb43238f5aa1bf4f2cbfb4e278f160f12590ce27079d2ae68d682731f950dd655c8b9306ea2f7a57fcb2115fd3cce3288db69643031479947198e322c8284dd1850a92426a57bcaf72455436689f911d2286442471e9140a1af3eec13c913ca1ab1894ae6823e977722cc00b8bee965f613c5dd837f1b152bfe57f8379165d2bfe57a837b15fd2ee67988bb8a17b004c2234d2f9a5e484c941920c821b043409c4e7fa572096c0c48e7f049d3f863308ce0896b12d490d4d359fc234d23cbc797018e0314585479798ae03045a046818d021e5a78bcefb1e2d42ee1129814a16f4d5472590b6a117632484550b7b1ca0b627e6c4651f9942b612c8708a15310e403d4e619cc23d1a679ccf3005d0a4e14982c4a14b169c6854ca199960dfc5bd45b38b6608325bacca117060da45ba508f92c22ad41ab508badba1104b36864b06ad421e36a8f409fa7493c23184591fa534f61b3837f1a793d0608582c49e573cac799c27b1e810a5e15d870907620a5c7998294964f0aec5935085973a0da45e8507f8fc6191c3a75061802662fa82fc70905b203fc16250598072010c7ae5011877a0b627dfcbdd0d1e2f827d1c3a30f2d3cae7a38273205d3c960f08f0dab8e3812775cbcf0d1e2f4a10fc21f05b135d6b648d749d6f5b8417c4e05809e38140b48121024e04e238ac0af01d51c3e38a85ef0e1d3a6679593e29b7b0b24b614acf959e415a6ddcfc119df09e48a14b8f8dba48c215fc2bf2f0d2e368e492250542450a1b6c36d19de2e3c1b08b8c99df0de41b38cee9a0b1a749b64887910e0cfa5d4cab917a20dd45c84b35adc20bda38ccab906ea2ea220fcf251d32483216bc69d09e10b46a7b82d680d701ac1ef8708812b3414560406b80d60264094911f2d6a60c404a804d083e00bc2fc80690e320e4499f809927ee0b440919831166a37bca394a258a3a289204ac7192c7e01ac04c945d00d60264725806b012a01bc04b80490e32168c2b68a110132255e9fb82cf27ee603a04ac06b01324fdc0928719012a13742d8c57f2061025604c93f70722) (q (ReplayFast.packedGroup 6 0x1cfc4dd45938ffa034c53198cd06ce30220d0c5971602164c605821909d230540bd8379034230342c794e3105e20d441988eb104222744bb83e718221efcc5294f68343165c58080850b26302c1bc821909d230540bd881f144e068460c8833113a0f9c3f78c1b11971684c72481f89d2305440ec58b1825165e2c98c0b043213a460a93f718320de44bc889d10661f2460697550b2d1f260bd858f3025164e1648c190b26165e32f8c1a8b270b2460c93550b42164a274c4e9183614362ce88fc89d313a460c88010cc630342cd85e48863166c2188b55222613da274c50d18121ce42748c0b06fa25e444e89510cc630342cd8417183a2aa4609450d89d2302c1be8979114223443318c0d0b365bd4c178423182259647258b008a031af427e894089d3198cc748c0c89031f9c24043ff842e021c2cb87ef06fa355ca8d40d38d76447c60684e9183614044658c1927ee1b243658b01182230140798b5d010e085c9ab881f103a20cc47788710f925ba44b58c09182a092cb6e835b2f4e0ffc0698afb1815140688f8c0d0fa61402274d11f181a1f4c27485018a0230443648c190a1a4442280c5030a0242ba1e4c0f326ae0f2440e51558bea2c02274c4e91832232e88f85938cc23032274d11f181a1aec9fb86c90d962c046088c0501e62d74043821726ae2074465859309d23054211859d312207f40b0511f9826447c5ae87d32a2e1794605859b0b12305288fcc1b0fa66232888d40d160143b621887d30fba166cac950af98324fdc5805065a27a38ae715904698ff46c463f91b4a0530cd46eb8a428803590c200963898974bcc88e8c4b203d3f869fb84d509ba19dcb1c4fbf86de059a7d7c3eb21a13d3e18296909e1f0aec14b94969e072d7c1c84267ab16444413347498ada1d22769c06f29b13b3e6298e8f18893b2e7fd80bf1e9d3af61a482609aeb2c5479f4c9b9aea1a5464d470f8f3e1c3caf592e88d1b1a346014e938bf2126a702c0df1c093a3e2e985c718992ffe5ff8fb308be47c2636c5c71c3e31b273ec2791ec937d6222859b089137c64ff8dc98f865d026ccc4631e1d34de7fb845524dd342e6288d691b922d3c6e84ccd9ace313c6e38b4f1b9d331e88f90ec997b335427e8ccc99371a446cc4c7788aa41925e5c7231bea1a3c6f84acda7ee2b349fb8fbe973b30642e78cd4954b303c66185c5198d2a5e54b82bf154a0a623d5c00914851d3e65e8c9b194a1eac5bc46f78b4e12c468540fd81fa040473e8c7686b32cd41ac45718ae218ea1d5c6f907561f8a29bc537089105fe69b8bcb02fe2e722bbc5770c961bdc3a74e0b9a26345c3468d029bcf0f043844d979bce0b124bfc647088d16d605b85b512fd320e6418c510cbe313a167d80f059d361e11a8079005d35268e59149054248ca68ad1dd054245fa678c27b1fe92b8631886b2886710cc76545b58b6a12723efc2c315c1160e3ef8582987335242694bff88c611647d7441188c63f5a17ec2fd08212fde74786631fc12f6e41482c5210e5e3a5b4c627231d01ee03d8e5c874b0f141d281b503720e84705987896571f5c3e78cf0963f0b1c1e54b1dab8e3452541ca8302550bae6cb82ea950703fc3844a598c5e3eaa2edc1c70bb528f641988ef184a5c74a65487f90fe0f8a4dac1f302290026a6a800881db1a9c3508f0301d9264e6c58d8d1656361c4c98c3885e30bc451e49a7893216e232dd5c70ce62fda0a5c60515064f0437086e32b8e052c32d8a590c0a11d232dc14b2b8e1b8c769414b8dc2196c0a580292b8e0fac5d2838a8f47571c56a465b8dc2571c0a580290cb62e941c8465b877e052e0a5860587d601aa170c21b0c09052e969949106460fac1c8833705f61b641ad844b1eb20c4c1e59115072a196c5ff88010bd21e8c0fd81fd0fae1d2c3a383af137603a40a58ecf2762137c09694931d7a101428788d311aa21dc45482e119ca42ba0a5c05b08f216140148a11029645544e38e931682524c08884048cb70fac1e58f59072211e42c2847506b61a1c01483492d86193c36588010b3617a432d8db7265e3f4c107877b0f1e1aa4297847b2b1228446698797162643f458580231142225c4da89a71c3e2f6c0428e92934f2da46358085134d2c4e7a7827920512bc658c8b0116262c7c58e976f15e1456ec60907e83d71d2c0f54aef95de2d82279c46909e52c3e2e18b0ea2630d2c1064dbba33209cc7d947a38f460e425a4cce5097644c23bbc7fd0b421dda527cdbb04f609dc7bf443384f609dc7c243dd858a293c50e416988663e62086d5bd021a05a2076c3dd01d926864d08b489f971fbc7e540958b0a0252789d3f70d6527ae3e78f128e4313044f5458986fa1622149c7fd0e41040e0818292953b08dc54e4b3b843a2cea78dc7f31e35299611a8a64889b001c2264255860a0952549ca93053129e62258a7881db1fd40764e8d8c623a325a4c7431691299e11c8a669c5f0fd47174fcb8b2a5dc2789c7d91e2538fe2618e3e886b1b5421a84f49e4324d43874cd99f96150c7e14cd399b2304c6698ca90b963c8221ac4350209067e1bf819ea2af028caa99397051145569d380b917ea5494c45802f086a53da8a9d2af242924068a1945b2419109e2138900a243030c58c5069a24211d20cbd069210d06560ca81971ec9453ec2f838ca26b) (ReplayFast.packedGroup 6 0x23c04681230252049460881f500523a7c9fb87c712c256741bd837901f22dbc0d6820d049e0a5c05d847b03562ff451b849523b62f9457f86bd1dfe263c5a981e90f0d06ae60889610052023c09481232b3a02341bd837901f22dbc1ad93f70f8e3a7c09281f505d20e6c5fc81ab0fe23bfca448c03165e1a3c28e85c3144503e61bd8c1106f2023c046812302520d6cace896127ee1f1c74f8029024a07d4174839b17f2177c3f883d3284e226407c802f049e1844a6487310fa21d2c5fe94330f06247435e8beb29ee11b42f540f9a7ee30443e3808f011a048c094812503ea0ba4a13889f127a228444b8899042a069c1bd837906b656744b08e9f00520e6c5fc85df0fe20e541e985a917fa4f6c0b981f90d1a0aec00780b9053a2e2c07c8afe8d1b06dc1bc93f70f8e1fc41bd8a370176476c24a8aff17ca1af436f945d0d1916a644585df07a625843c19335287a0b6c13f87c121c611ec2d48b2e8f832584ace835b041a0d5405b873109e2247435e8afe87371d3498081890c220b6c10693db034a06b45fe8b6f0f06509ca77839a85d300a474f89612b3a1f0417382e9005e04e40a381b514590ba674f896105ce4fdc3e381b91dfe0ae41dc80bb1a6611ec1db8bad05d20dec9248c0316de2ff4347822885d32f045e18b61177a1fb41744bad86f20dfc7248d9b1b2a1fa4174c68f0b9652f20facc1100523a7c4b0835b011a023c174802f182607d43e0c7c106f20dfc6a847c197660dec5d641f598224fdc3e3865f28ba30443e08c1112c23a7c047835b05d20234014802f182651749fb8c1518320de46088129024a1c249fb87c70fd2023c1ad89611d3e0ba40468029005e048c21a8aff0d7a2cbc0fa8b97182e492260ccc11178204a40928eff27ee1f1c34787e900523a7c4b0835b011a023c5978f8d1882305ea0689910fa20c6c1a94c15a3b61ad41e581252ce211bc2bf4b478b9a2d1a1ccc5d3168d07d6b6e8bf90bbe1dfc4508899112e222ca9a81f50e622ff41a98a3705b60e62609c709142e0a3c17387dd0fb25d4a608c08f011a30da605c2771b05040e0e98607020530263ec8ed527292f969fb8ae9a3b61f1c27e8afe90731f5c3e88efb1d791d963b285a2823b05ec10885c509d2054c41c407585760474384807100ea0fb46d642cb8576229414b8b2705965d2c5f28ae92935301631687850491119e233890497db441c4ad4ad3899633d250ec391077e0e3a3c2c6750f09285e0128015051e28724f2c6332c25256697e830b1e4222b2444d0e31a7e0d5a3e6c55f142d0c5618a834114d91e0631698632e9e1da44f242df87a608c416f950b0e72246444487810f99134e31784cb0d6512c63179540870b01b4b15415b82b644ec1c282791f710e160ad913b0c0a09dc8f7434f8ef20cd2196c743204108061c2870882b730148f78c09269a30148f78c09065a302c90386190096056c8228bed180a47bc9be824523ea17dc10088a710c209c48cd94331e1e0abcb3c91c482b7056c60291ef024a30220adc34f02b640421a7cc0523de09ec9c58fb882b70bec19690bf02b603dc09e8c0523de4cdc9be85f70c2e17ec8fa938b1f7203940c8845f04ca46fc98093b12401056e1a784a100a230141969699217e302c90382fb23de3b6c0e081df240a12c48fc84cd23ea010c2ad8959116220b40ad819129523ee2258c34f08f6302c9be84d2869f30140288c0b240e47bc76d80e701d2270c5699205016202ac98283bd23f212c499b85f70e121b2c1628265069e3c9c8ed4c0fa6fa0392606c2af0e11302e60291ef1eaa302613d8fb8980b0c8468d8c0906425b347dc845f1809302690395f9208a2fb419096cd1f72186412391f50ef2253415788a710c259e413991c51e1e466a602c24723e9080685f89d518f21554100844f24063b5c8fb4ad5899a4bba4bfcad512fd2d76021803f202d1a6e825921b08b21b7434d8ce496ab423489e854922892c061dc83929517106420d85f7217929362b98c30944f18042fc949b149925f6b2a8def03c525ae30382d4928315c410648bd8ff6165a441c3f1041920d68908cc2903f445ca7841bf876206fa3aec75d18cd1dbe1c9876f071106c610281b11b2d20762fd85f72c291efe36e84590d311cfe996952529b51cf628b8418886343b42184359a9f60d622c9c0c1312913a60d4940688cf5a4c232442fa7ee0262069c0d316b90686375812f1515046e8b7936281a7545c08d870309d230540bd80d31816119c60d81a116020de439e881f085e3034a71882f106623ac44e856b2d3e25f42118c110fd613dc60e81ff2a3d10be605837909d2305408d870308ce306c0d08b010b42164c21798e51831164e2748c1502361c0c60584671836207c1bc81a11602086444e88330b251cf61bc84e9182a046c38184671836068458087bf12fa2274419881d0432164e0428c2488cf08642c8873706fa57920d0d3f718321fc410c84e9182a5d54606837907ce502c3e4411b89d23054609811b18361624a8b8c0a8237455408d835b0342301410b84e9182a304c2c58085184a20bc4418709141622f208dc11b0b421dd208dc1a1180a03c410b810f0ffa13a460a8c130b1605ec0698c0d010e119c608859329c620d4410811b0a12303ca668c170a3a0264ae385151f85165e3b886e50e7a)))) (q (q (ReplayFast.packedGroup 6 0xfbc61b8a9686f70bec0fa890085fb0ba40a38139046e244455c934d2a7628c41dc8abd041a0ec40b9833b069e0bf43f887e919610d3e108821516ed0cee1ea83d119310bf60fc88a107ce32a2141c129024604940d68237019a027401780a505d2051c09c9841021e000c30e840b1162206c06794d7013e0284005891127ee0a0c55c8b81269a327c1dc821102f20f5467181f907622284b448cac8507187420588ab125a229c46f810f05fa0a0c8a1914b16aa45147f18d7d09be127a141c61d0506516a17ed1a104da4502174d5a31dc50a0e0878e7505f900360c08009011e112c04681230252049405d81ad046e033404e802f29ae027c050800d00162444909919d053a3a8c8f181290246571c0a3920f0dda190c30c8edd27ee2ae45c0934d2a76327c1ca83b9076e0bec90a8179067657a467180d30cd619a43ce821127390336c2093f7021e0a0c906829d05d2033473c881485d3571c11b98410076430409c8cf3199106b6c20810f05d20a0c9069213238e1c840d689311032033401d92d121810ba608780a32392471c8e6861d0dba39d214ed20d0dba484a141c61d2969095e8179051208e2b3c82b86430aa6101a0d6d8411a3261144c080b798f63a8a004d06d001102ce9fb8ef0801302ec09281290246023404793f70012095c059867d094229640d640b38012060405d808d011e112c05980b71d0e611205bc123025204940878e87016d095e11c95a301723df205bc2392b8e2604b70802f013a02e4c2381af007a0a94066881b126609b442a91a08167002411c8181017604940948123011a023c9fb810f08963d54ae396e1005e027405c80b3016e11bcc2289811d4600fc0f2861f2d06236445884d5103e070440d8fab138a1ad40e3973b019a18b42b8879921a24314864823d091d079689f9109228218740f241b7ac7246b205bc2b508e100260c080bb024a0234047844b036e3d5414e80b708de260405b862f1eaa611409481232b8e0024c6d90d8801308e4b70802f013a18bc087803d04da467c8c891a70c820a7c06689e910260bec40380090a6646942b1842909c2636c8d040b79eaa3a8c09181291eaa0494c22810f2b8e5b8411c802f130202749fb83f3007e0ba486c911d227e442405b861d045e19040338ce51336229c45888af100e216c40d9325019a1584894833704ae0abc1418709109a1b9c28f9701228a185435a42e9807e5a0c458881b1306033214ec125017606040db8f55130206dc05d81811eaa611425f84bb09420a74751846f245d0a760db858508e2023cac341b7830202ec09281b7053a611cc2284c113010a7609280bb036e61042508420836f3a1c0c080bb036e61120fac6dd308d06de047808d024604a40928181036e0bec11c95c72dc200bc0fa820d053a44a42cd87aa853b04a409180bb2b8e023c0928181036e0bec04682392dc200bc0fa820d02e6385403e93f72dba0ba45bd8cc9069e161414e8fbf1fda329c5058f1c869f4fdc66480bb171e5d5469642e98252179c092906e853b0e54ae382fb1c2a043c5bd89811f7e329c1d980d325d605444f690ab14a2433a0fac2392f1202dcb5b85fb111106de08781250176060470a808f0472023409181292b8e5b84017809d03ea398c0db41f5a0aa27a48a541b7930227b44f480cd223a206c4998720835b38b491284b5209906060c081f52a2e023c09181292a7252bc092808d046a4fdc38482b9035a080c1a581b6835b08340d683a483eb0604a9c82350252048c046808f04be0b1c0fa820d035a28c41e241f5964e06040929539011a097c13281290246180c0a082c7011e52bc11a8203036f26443094181a8ba023c0468c11036e1c24157829705f604940949539046a02ec09193f7021e112c72e820d03ea54ec18e83312bb6395c1328337049e06240c0809d2b7e0a7415ac46f1c950a7670a98411a323f2489e8b55189507d609481232a72023c0468c11036e08d472e820d0176049403e81f51eaa091431b831925a24edcc2085fb2602060457984dd1ee507d609481232a72023c0468c11036e08d472e820d0e120a5c17d81252ff202ec087844b03ea099419b9481049e062419a809d2e760704b38846f222a107c14e8901056a1f54a2d9046856b44f45a4901e853b4fdc0878e151d2e197431d829d2286236480f429d808a5a0c45388b110ee206c0658eae83eb04a40919539011e023460881b70e12180c12d81f5076e3adc19a88d70b3659c20fac64f011e023460881b70c9a180c2fb8129024654e411a8e5d041a0a5c092973b205209342cd8517146e5bca0dbd539046a04a409182c707de0efc1d883bd2a6e50cc7bd973b0bee395c0db824522620d3a0d7d14b203e44fc8a086dd1c6102eeb4380ba83571afc347942c81f30a04347827704e20aa443982b48177304477f8c110176023c0468123025204940fa82e9072a51741e540bb982225840fa870904b64fdc15c87c703562bfc35e80f906fe02ec047808d024604a409282e9005256740d68a65035e08340c494892ce2366c597846f053a476c5f2893b168d0a760128125025212444c884dd0a623f847a48c0a835703e4047808d024630440fa97f909ee13c423696711dfe11ec74f93f70f8e25841ad95151dde1f445d684950c2103e660893f70f8e02ec32f8bc08177) (q (ReplayFast.packedGroup 6 0x8d43b3867303a61bc4a3f86d52d85081e414908730ee2f6a0f2c6a91bb626ea0dbd70f10520d4a0d7d3e306a506b62fb9342833306648a99234833306649148547242106669578543241d06066a383631b19057e0af8add1805057e1bf8369175504d616c87090d960b12099d04f0a86415a067c03f28f50336021815f2702103a05dd3f71dd62de2047c27104ee4432046cea11d45019e10182071b59002e31784788013189c38940038c0a02ec0018f550016019c0048ea7026900260018f55017600240669142807b00f414f95a48013000c7aa8181017604944c0806700063d5405d8125001209b4634400980ce190c00580031eaa002405d812902460234047810f0896033474e913f225e44f423683f3007e18742059147114e22b449a80cf223a028c46c81c1026645343ae86eb0aa656449c1908d05f6284a099c0bb0012000c7aa912f001644fc74e8067045a06040928123011a023c9fb862d2c72100433386010c12183433b870912323b7c68283ef0dda11246a09145140215da067cf55024a04a409193f72c8608dc89e861d225e3a749fb914d0eba1bac2a995910e1a42343cc81390d6a508c01740cd84da019e00580031eaa00240c080bb024a4fdc087844b205e44248d19195233e11b475391a7233a02dc25d8679036e1bac18187590aa62722005c1810176000c7aa800b2212468c092902f2b8e108c004812902460234047810f089600a40668067234212a427082b531724672066d19523464424817842327ee043c8c880a3053e02dc31780cd1dbe5e548d084a909c227a464e82dd12d902de8849191053e028c30f80b709764672005c0031eaa060405d81251302000c7aa80090176002c136912e8017108c0018f55030202ec092812902460234047844b0016571c03382b5084619f413680a1a28644f401f81e480cf19e411b80b917ea4e9c01794f7028e246a005c067045a000c7aa8687030202ec04793f7021e112c00580a30142611471e826d1d36450433b9639229a186c0668ea311b2266c22681c1026e4234aef9144819b19dc26940a18176000c092808f0942561c20f400b8176000c7aa826d2239000e0c080bb0006002c9be98468017000c753846f0012060405d81250252048c046808f0896002c8ca826d26fa44ba005c0a1019a033c9be810f033204cc36e800b0e4106668cf813584da44fa099c10f0266571c8849191234e1b7411b8e31234202e40178139028e427c8d283010a7e28fa099c10f04da3a748a3911d035e08dc05c802f0272051c84689d92289033e9be9844819b128426091a304da10848a140a1a6fa2602005c93111b61462001c18101760494001902f04da407ca9d810f024a02ec0c098410006002481f904d0016411c22590550dba40bc1f986430462187412b905708da1bac824842d2096003481b84dd1fbd003633793152ba9002e823844b20aa1b74817826d203e08c49a6953b05f6095c82b846d0dd6412400592d1201d002e30e8c790abe38bc456868b1015000e09280bb308200240c0844b0006002c70a8e35269a54ec96883f30c3a00fc17d8b0d0816229c4568877126a00348e691ed2356433c0518f4f050a0952006c3f3054646448e090ab045a190c375855f01422462005c003024a02ecc2080090302112c13f800b053a187401f840b114e22b443b8935001a0a9434793f5269a54ec96882fb0dba47a479d97ed244d003630e91ed235609b48a582a9269a54ec968886905f648dc867888b0dd63d3c425855f28e21c4a005c0bb0006571c0928009030204a4091808d011e4fdc087844b001a18740058e752449002e9fb808f011a048c09481250176060400480032b8e0034225861d021e0a9400582fb269a0332005c003054a4fdc047808d024604a409280bb03020024ae3800d08961874087800b2a76033673a91428017000c15293f7011e02340918129024a02ec0c080092b8e0034225861d308200fc20588a710ee08dc087800b09ae02e49d3802f072a04b40a380cd05ca31d4376922c819b39d48f4400b889600fc20588a9101200240c080bb00fa043c00591ef23d246546be864309be199434f875923ce47ac216846d23c9002e9fb8aaf17ba043c0058e75244d002e01f840b11522024458881b114e1bac0c180cd001604bc099813501960844a098198819b1bac43b82e302f20334129863f110e09f2066c8770dd60b941ca93a705c60fcc4888665123214943ab866d0cd2027416f921b04a2266a006d8412426478c8ce8e2b0c32190c89e934d2a764b4417d9215218200ec09780cd09ae482c052800c819b430409792150dd608dc05c93a7005e0e540a38c75241e2af443b95c9128602863458712801b0bec558800d0cda1a2c9058a8f1be5003637582312bfa213c43e964e8007049405d9841001206040948123011a023c087844b035a0334001809d014a028404f800d0c3a102c458881b019e0a0c05d82e90c3a0604004808f046e023401794d7024a61044888129024601f417e8799041a4e9c34d921e841b28c41dc83b5041a0cec1a7817303f222841f18b7719120544a7342fd811e023409181290176002411b802f0302535c17e81c106f62c7c14a437ba9c202ec17481810012023c11b808d005e535c09298410252048c2258a31041a09341bd83cf058e) (ReplayFast.packedGroup 6 0x21c41b8823136a538a0d1c213034620fc4208833104226d40cd460da7ee31bc32f8c708ac71e5c41a80d28a6f26b4b3043d387a62c0c57744858c3a267a1cec12f02b107d6316882708fa092205bc1250006043c75198451302187422c81f5046e02dc136911d014623640e08efd146507d622c861d021e07d473a433f9332427a158d6c320390956036934f00064f4a100c20104bd07e63fd9420838719c49b792c7090903d6afc906301ea4b3c86d81c724c103d607a92cf21b503d6b668fd701ea47ccafc906300760c847ab9265060a1bac13991b514da0cdc54f935e81eb0c84b6682431fae207413991b4819b62d4044808b15f1029e22f80a680bf188437580350ac61f34be8879d0f36229c02f88a8813f157c02183f30dd604bc263853712e22744066879d0f36229c4568211038621dc49a8a151e9e54fc0bc94710e72223c449888d110a07e4490833f013e19a412a40a78086157c2b1405f9096278410888771e9e069c50a86eb025e08c42af804307e603d41ce866f1232017c31e88a280bf017c053880481eb1ce41ea8179025e08c402183f3111e224c446888503f22484b1380f50c7a1b6c33482b10d8514b60d3952d288a4adc4b3852d00be07e203fc82d10360564008807f01951806310870e85bf0b7c40b855d0a8a4a6a2f5c2152bc116a65608907012a156c9514593809601bc2f88577800602422b8cfa11e863eb47ce89471f51158e5b481e68aa7631458242e9a076118c17445378c421c4c9f489708a4b2c2c58885c516b5147e31085590f3e1c4a28bc0691e6909be877826f212900de01b9095006a3dfa0a4c14906821bfcb07410389422b349fb95008083156c0204027804e040a033c20500cd13a62e284e887b70f6c68744f18c6e3a32269c7f7263912d60388b56893f000c78544958fb627aa07dc00301f508de9fb823689230164733448f846a39fa148c6cb0521113611a8b3a886b01647f4442d846a3ffa214cb291845107e34083ce87fb1aa41fe440f843a1ea2203c62d20d510063cc83e79b724164429401b8036626a1efc05725810f4e1088213042a2bd21d2cd991a6d0e6e1cd84511c9d0e6e774915e86f711442318fbc869f150c7b3430bb00a0c2c84e8545230d0c2e2a1855d212d0a3ec5393a706164f4211bce4b28ba1ad411293390c5e61b433c8a6f069e0b1c07f83df046e590c2fa837b051e0e6c85d80dd099e4b7c1d284751bea37bc4ca43a59526168a1cdc00300d63bf4524437bb14e60aa1b4c56d0a6d0d3e1a786b517ea53b499c862f09a90d3ea3783b50e1108dea448679046e1ad46f7821d01fe037c09583df01be626410e800300d24eaa11bd4ed043a19e411b94eb2ab251bcb948015003a0edca5789908653000c04b430b802a6202159c14523b62bac79442a985524fdc65986b5069e0da2154c37b1aa60c2c35a8da919662cc434383eb0592339ca3780f105020aa41de8c4514fe0ca4a8842a999661a1c67b8d1b047a0aa488e886904e221c4159437b86161ad46598b310d0e0ec41d98cf71a3631140748a7f047a084c2c9886f07d60b24411901f19ce09ec5b5430b96621ee41e083b5077e31140748a7f1aa6069c1098cf719661a1c68d8593047a21bc816884307d60724185901e86d31ad41df8cf7076a2f1411e83731aa60fac1638ce728de26121a7c3bf1a3506fe1de81be868f3d549be84dc812701342378092857b18bc77640b5ab8e0af415d8f3d164e1c2405a834711050cee7a582fd9f4a0a7c7bf42e988b23d7a172cd15252d010625589d4806f00dc0208f64835706ac5d842df902e077216ed37d06690a6602381251dc1038e85b833b21ba0ba4881862321e2116425c80e30dba0b7c80b82dd054a42cc84e82991ede09cc78790a685bf43c417491030dba0b7c873833b21ba116417e82e505323dbc13990a702ba13c4b0490e085cb0b7c19d82991ede11d413990a705ca427495c82411d3229dc2b98e0c85cb0ba48818f6f04e6429c17280e385d2440c16f90e70cda0cec86e90f10972038c31187be81c70cec86e8045007242740718f6e85bf43c416f909d05d2440c19d90dd0972188c22c82991ede1b7413990a704f6286c86890b32bf20b7219dc33b05323dba19dd37d154d0bf614c8f6f04f209ec139909d214e0ba488182991ede1b649be8f0f21ba42cc22f89f3202e4b9412042e985323dbc13c827b213a4b9468d42e59d2a0a8403a90b285bf09dc13c90d10c0a3dba14cc0e3213a09dc868835b1f5e01aa071c04b275a440c07186dd21e1038e025937d21ba038c225844f012e01bc87040e3a69a012c071809700da0a62071d37d21ba4d3402593ad2206186416f80e305ba42cc7878299a14e09c497240e380964eb49be800305320b4c16c962f0bf208cc74a9619214e09c486884ef07e24c340718f71295210d40d98c388533012c9d6910326fa437414c82df897243c214cd62f0bf20b7c8598f0f214e0a6413890d085334fdc2778299059201aa16fc04b275a440c30c86d9085e112c9be90dd05ba4d3497282712c32429a16ec66f202e2d741518698856b011c764429d8b3a6242142cc771e950a0e765845524e1099e77d826684af3d2c7e784af1fcd094e10281ff03c5094682681c7218d08b69808a672db9083631680790c9e111c2b984452b1a))) (q (ReplayFast.packedGroup 6 0x136e2cd90b68817362c1638cec85a75d54306401b89b60b4ca2e802929121fdc20586ab0bd207ec00d84131c124d8c2b286cf2e6214f40b890010f75006e20584db0fee51ac00a86ab13ca13642f481fb05a600a42b298611dea1b1c36286cf02e2006cb98453d89b65224b7b853d27260f12404c2c305a91eee209809b09b114f626d82d328d6382439542df9c4e1eea0eec1dd05be14f4071466591222c92083c01d29c2041a30ac29f127d136e30a840a86072d1418180e30602056a181c303135d102eb7b945d05b1070e85590cd2192403c0e190c4869f4de4071834f1ed50b4e35686330fee1eecb7b945d30c20b620eec2df03ba038c2a190f2855333647e3408f88063d542d58605011e000c05b84db08b20aa2047cf550c0a023c27d41d780924eec0eb809081431ee469c408f8132216c16986d90e1216ac2258f550c0a279c42a803f0c3a102c45488d51012229c96c846d080613bca75808f0142137c287408f811e09dc1388641220a19943a8837f19420dd45c4828107622ec242dc5ab0132112c7aa860513ce215401f861d0816229c96c846d080653dc27784150142023c13b8271221e1384acd8bd5220a0de41b993d11ada0ec468040a1882a0284136919f23421384acd8b3f19824644060823d27a231541db8d0085530aa413a45ab8c0a12842d58f5510be02344f3885a90bf11bc748485b90aa217c25d84da90ab216c4c045ab8942181442a89e70b56610425089e710e609c443c84bb098e46ea43cd035097240ca439c4a110aa16ac4f388728b57012c23785aa90e709c463f48558942181442a8a9101192156302887310aa611a439c85d0972136a42ec27710b9216e13b885a90bf611425d898090bb09c488c485b84e2406242ac4b93089145eae3851683eb571c0fa484fab8e5cea0ebd5c703ad2136ae3897e906b571c526482dab8e442a1acd5c706b12096ae38c0480eb571c03a4821ab8e381240fd5c71775205eae397f28757571c1d547dfab8e1f7a40ad5c722b5202eae38ba4821b571c08645b3ab8e16ca214d5c70851044eae381128a2b571c28a4805ab8e295a3f1d5c71e2d1f6eae3907e8fab571c61147c5ab8e2cd23e0d5c72dc1103eae3840e8f57571c595463bab8e18ea3d4d5c7260919eeae3867a892f571c24b479dab8e3fe23cdd5c71a9d1e5eae38a8c8f0f571c7b44783ab8e3be23c0d5c70f891db6ae38abe889b571c2264769ab8e2b923b3d5c70ed11d76ae3876c8eaf571c6164473ab8e11ca39cd5c714d11cc6ae392a88e27571c5324711ab8e2952387d5c714051be6ae389f68ce7571c4f84647ab8e191a124d5c7049118a6ae386728c17571c6bf45e5ab8e2fba2b8d5c716111426ae38ba0894f571cbe24455ab8e5992200d5c72f150e96ae398c085fb571cc4442e1ab8e598a142d5c7104909f6ae386f882fb571c96e4147ab8e051a034d5c700d104e6ae38138822f0b0cc114115ab8e2b42011c09904961c2415d83a502fa2ccc5e48d61196e0de41428585004604547cf811704fa217c44f940e822f0de414f82e080472f241bc8cb716663f047ac82fd2922045ca0f8022850b1b8c2f2417d82fa1b8467a856500521b8c31786a3050a61fa1d2c6e30dc200a4798817d19ea61fc31785650d460a16009839b050a3a921cdd5c715c50a1604c817d19ea132c0ae95650dc21594288870905761a1c3bd878f07fa2e8c1bd8115050905f637180990a12599c35386a102f90cee5998cb701823122170c167281e07cc17041158dc6129c37186e101321c2408a85650d4e1a8467a817d29ee599c6d58b3309fe367a0bec9b7085904561ad8115017a4b8c2848dbf16662f246b08f310fd644cc0f98c94822b3d640be95c70e120aec1ad86e30d0e026412592df18760af43ef83410a121dec6df8b331792358465b8f310c16085c3f5889d11423c7c4eb913310ba208c38181f304fa045414f857082fb05f42318f3082fb1c2415d868702fa36fc5998bc91ac2524410b8e41080105f6ae398c90e120aec37186e1013249ac284839b2d8233d4700987f074a004c00b862914d61f8c24a817d29220f2c19d878f0ea20ff41c8433bab8e0e9400b96671c820f2c5f7839530321ba4388894310ee52fc23180bf1e890a161cd835b050a52447208cd3053e0cec22a91d486f70dec55d45098132599c6de94912b8e1b8c04c84652cce20a42b986730dc21f8c2ba98c90c9e0c9c343802907a60f2c1d383cf0f1e36dc4dd937f1c225b0c0748c3b13422d642848fd907961e3ca9289bb1bbe35e462b8de50ac62d3a386ca1129b23f6479f846308be3acc766450986b6128404c8a612e1a1c34b8185090e1e4f9c7208a1113262d342bd8b508e1f026458a8f3f16311c3604c8563053e35d20edd5c712810756ae381d502c6076c4ca46ff9c36388c6c48b4f18dd1b7e18f88788c87156c32143098612038a36dccbb0182313a36ac21917c506560ca90ea8d971f5c56b46c3842242e235fc215176d1a7e0e0816b0d362acc39480e28d37070434d8bd720822e4a34dc15102a6340a177c01705de3cb234cd5c70f011a3637995f08d03112c4d8466da9ee1c22335c4cd1d9119a615095d48c87156407146378c6e58ba31fc08b197518f6026809080cf571c15d8c8f0e120fb41f780671e2d1856bae85648427) (q (ReplayFast.packedGroup 6 0x3132003c3df05f6070448189630076010449183c3065e0c741db89090eaa08ac097842b08a6001c2a784cb119223c440d83f7014a12bc00880cb00fe154402e810f1272024c46640079206001c47984d928824c449d388572b821d7a229c5e10bbe114c47982a5198232cc2188cc488a7524435a442b8966132447882bd11e50f7e0e08963008241d446695431272248c2ab80412a8624e425083df1216201c09f88cf08d2144432443df808217742ec85d70f321514215416f808205bc4ae96771272010413c8333121105be46780410bba25749fd84a12afa22e4472890f12460cc40b781c10bb2114c3cc88cd2bde550c488827b127105be02b80410bba177c1ef86df02de23b43aa812d08ad114e02085dd0bae176429c87990857294c47641378dda04dc294428b91863cba0d0c44f0e32593209fc5e10bbe10aa020c8e9008223cc09f890312460684145895d09863ac448788ad0f750a2e49181a1008223cc474813f1206014c14584210836242422988cd15221bfa229c45304f2233c2358938851712842668e0f11e10686474813f120615747928962827f23a402088f312461e7c433895d0342258c09f94351211068609f89090f3e219c4ae8a190aba12bc478879f0992176c487892f200a1d7c05c8683038e00ec31081a109ca1d5209fc4c9054a04fc4b1855d01a3071c145830d01a104fe2cc88ed0f3e04fc37f45999246132479c44c58c9224e209fc13f09921774c73949d03820bec2ec85d5262112be05285e10bba12cc59b887c88a7177c2298759148255f2243c7190bcd01064748041090e25742628902890f12bc2258041090e11bc23489031272233cabe88b71186153c2abc279084224222a7c4a109965bf44784487895e010447485dd1206233424384a10996104c47889232dfa153c46288e5121e58cc43e85d711da62144b14487919a0104481862f095e23a430688f1014a155c3ac844b0bc217742ef859911ea23dc96c89451e0e121c3af85ed0be6277c80345578aae44e44b1460d882e0af2257c87912ba21cc47486271106183425748838082240a439c87311e121f62ee84b31da121e6439804111d218bc48188f11246177425996fd118a243c32b89630aba3b42439c04111d2240c2628ad312b91316262879910ce248a262c9230bba25a42628559115a243c2eb81c1038e258c7a4890904ee4f9c48848678bba25a42628559304112be25796fd117e406a42dc903124613144ae4719a62e55f22eac859122504ee2ce87fd135501062ea84cf008219dc35986310276242409286ff84f224e22ead2e311e2257447485d50c1b156449145d58c1a1d7c78388c5121e23a402086ff0f32248c2ee84ab0ba91bfe35a84a1099e13443af88f112ba248c783855925b2229c97e8a1f12c63d24484413b8082183447485dd0dfe1c6442d8799291203a4250875f124623c42ac8f070276175242dc6b509421d7c49188f10ab23c1c96c88a70f77287c97e87a1921258144b147198e32522435a84d112b91c66b11895c8dff010426786b513b603a2367c44f2af90106971804127962422020c95d0c1a1d7c9fb86c511e23c1c96c88a704ee24446f589230082258a362d3f7099e4402324c27912111836b0f891f279609b448445e78c46580a03ad51700ea000c2fa8e4327ee19843e345d3942204aa280c5f512c1127e3268fb480eb545c03a821d150501d603a835b01aa036c0908029043a4fdc3d4824f0a02127a2dbcc971926341c34a8d1e8a03272c0f097f7122e090412283bd076e17e44be905e893f25841de871880eb0d6c85b80d501b6037c0908029043a5aac0f087a900ea1cc4127824d0316290c2268757028e17dc32482c71876269c99b836d12c20cd41e183b726ee092222ecbd306f235aa1b0d3f723be4fdc1bc8361174d023e047808c88174ab422e84531f990e66157812a82871a9c3508f1a8257179c205833d0c1a050c09542d3843a000c06f8a82839f051c29a4143a8ba0f84baa8b2f00060894541814302421c240e780d501b6197c5f98de31c4a0864280857b1bfa3874a7b93ed036605f43e785ba839f4fdc0e783e1044a000c5418709017a5d543f882d3042a509c44d886b126e0aac13f849f131e219c32f83991bfa38740de87951cf630ea24fd3f71ef1073e34896ca8287000c1f08225150602f4baa8b2f01be0b4c72581430cbe2fca0a1c59b0b0a509c44d886b113a20cc10a865f1c3238943628c248257183400185e727ee102c1f0833d17e233ac10c837901fe0894baa83e30256388444e80bd11de51740a18de1093e1bfca068e4b0f9e16142cd8e172a1e146c51e84cd0b6d050e9fb945d1c462fc41bc821907c6226c43588a11086227444280ff0006089409580bd2eaa38843d0857b312a0aac70d8d1304fe073c63793ed01aa036c0d996710f9e1f4c4c485bb0b360b1412781430e62062a0e7c2190ba6073cbda8e5f034a35643bd83af05b60b9cb398d448d8b1a3c13c82ac8ad708640bd87c90b1e20bc41988eb113a62742b5460d8bea255a2f3c40b0c1a4fdc66a97550bcd18369fb8cd50fe22df4690889d106608641bc8cb70f92334461485e78cbe335a1cccd5b18e20e647124497921a1e2424b440b8bce102ca8b97551ac24fdc3308d888bcf545c9fb865f1b1114f6112859b0bcd) (ReplayFast.packedGroup 6 0x8e43958a2716e618cc9fe81c284a30c74aaa83b52a9e1bd417a80172ac207ac3dc839f03ea385401283bb072a1cfc99692b50f5e09245b9828b038507d618e9555076a0db20f5c6f5063a5a54b5b87b90e2204f20eac6f5063a1caa013c13d063a1bd411c8633004e0bdc1798d91002e009439592c3063e1362013c027002e006c961404184a2488a013c6f5063a0bd4319813d0f6a08e401384d903aa11f402041d58dea0ed4319823912d61bd418e82f50c661ed43d7823904b9009e013831d076a0e7c31986f52d6e1ed43d7823903aa0f7c16a81eb210e07d40e998cd0d0a5cc424c43df8c660c743da87af0dea08e423e825db19a289c5af41d5876a0752013c3b50c66009c0eac341069a0d2c12e4027876a18cc3da87af0dea08e401383df0c8e1d2c0ea865087bf08e437a863303a61ebc3da8027063a0ed416a847d319a289a013c1eb004d04f609e83b50f6a40aa09ec6f5063a522409e82f6870b3bec9a1431f8f6a1ebcc6686d314750a2e37a82392c6e59ac319869c84bb1bd411c813706ae11f4404422ba0be0464384420b8242103a100d2c3002e56fa0fac2af067a181a0f7c60703ab11f416a405f8712096c82f4005800a017a0d0c0050a59027e002809e80cb0014032416f800a211a0b6c005109104fe002891c826f1ed43d7890c825b323464541198fbe0e4204ac095158216a432190fa81976394065867727ee0464277849a8233032c236867727ee0af40a586b70c6245bca4a94f72686023a065d3f7057a052c33b80590dc211d407280790dc6032c070ca630f39032e9fb82bd0cee11d40a580e50dc2574435b8dbd0dc611e43188059019652442cd83cf07960cd46eb83a30fb5032e9fb82bd029611d407295d11b7a11e49d994910cee0f2ca928f5a81271b8404998c70195023e42f808e81971a9c01486770f621e8c24d90f9004a1f52049c6a727ee00a433b87b110164ae432380cb084e12743bc8015003a024404940cb8f621a9c01486770f2e1c9c3d1880b102a16ec0fd9390812700a485b80e508d21074009884c80b318b4249404180521b9440582bc804704640f78a7a800f00a4003804100461c5c35087ad03e9008e020802327ee00a441386a32a4203a2011d51700824fdc01487fb000e1d84314809303ea18b435b89bb25c61e9402c80e504b6008a02cc0992c323022011c0070ff61d8431492e30c5a1adc04989bb00820394327966708ea1e9412e95f501ca4f2c9fb80291a4e008c02c843321ae156c54a80a584f23d72049c0070ec201fe3788eb48083001c02087fb0ec618a43b5862d00521c5c23e8f1a80833b0c003d2e30ff600a437080410d46165c35487271d6a01fc0038ad9314e0fac9fb813503fe4e42003c07f27ee00a402086a30d521c9c75a86e10ff6165c0a58da1099e001c32880930e124b7c05280f7211d029632880e101b23e241c481d529c20f743a4820681271b843fd804107d6165a03fd3f70dc21fec02085970d4600a435487270d5601fc50583f1059209843ab82010c0634ac07b407f8d4600a435487271d6a1aac38482c100fe2b64b5787a9079501fe9fb814b0d56180cb0e93f713de524409e8f410045016678680d902c501069fb9100800f1b843fd93f7000e270c0208a630f3a279c0724041a7ee001caeb86e10ff609f418982f105ee0e8cc6640078dc21fec2cb831327ee1b843fd8597292255ca002c005000e1922002c0051271001e02095cf000d00ee33b8ee1099e3c4a002c00500de4c8c0034005919e001402c803b0846102cabe8807114e01fc466893912de153449140058126001402088ed12c60294488827104aa247a052c32b2a8d024e02c88cd00fe15540d0407f8076257202cc03b0082257402c862d0c6a23cc484844f0d9e201c45396830986248a02cc03b12ba113c05289390126201c453800700b200ec4ae807f070a16aa052c00511da010413c827b12121a34488409380761b3c4ae405980762574003844b00b218743678807114e024c250968318f21e82049c44b00fe248c001800709560ad4478407f800e5a0c99b890880b3549c01dc0590076010202cc00700a60104319844b2afa4b8c96192a7116e23cc250828b11e1001602c88cd000e001402980412a8651ac03f89390896230445a813e800b00144ae405980b214e44914059800a257402c88e3118601fe0208007124618cc2f092e3254e23cc95888f080b317742ef8e45026e148c09680070082258c027816d063e1d52002c0050a82248a002c005114e201c36740058bba177c02c85230a4200142f7844f0819016647088b50d9d001e02c8963000e100c02085dd0bbe216c03f88f3014a1ee41988f49012624244768a1f114e237c29086e72be9029603f88f3124601644b180070082150447680938de60cc4ad3407f9246001c02c89630082024c2a68541119a23b437993b300fe233a049c0070806248c42d805912c6240c02085dd12e222b448785d703821a5a03fc903000e00fc227848680b3001c20189030bba187442d89230ab6071c1058fb0800f0104003844b12ba00eeaa58511098900463d5974f0492576a003c16f12ba258c00389031246071c00880410c6622cc0268059098900460088923008218cc2f085df311e006cab888ed0a8a318c2188c6a802317842ee8c47299a))))) (q (q (q (ReplayFast.packedGroup 6 0x42d43758231129a229c1f986710ca6246201dc0af097600ec80740af814a0a1c86740a58dba011614c900f008a42ac20180af005a0a6480780452156587c517909e808b070c846804505420294867404583864234022862b050e433c25c866f0f7d0a1e84680a5805a02920e1c1c31eba00b48678299201e100c09293c9050d070e14c900f08b6573c9e580e3219e19bc0e1403b80a212e425190cf218a18c401d4299856a00b414c90ce856b116430e8f5d022239d214cc485115624b439090ab05323d745178279213e3c3c8464299890a22ac49687212156100c0338287a182116430e909f04da42340258287201e339445688ab126a24b43909561048a231c85580e305f63d8485a86eb0a3e4332048c04b1d060242143d0c1213e09b484686dd0d0e1164057962f215618d433780e3038738fc86640afa19e070c0578f0f213e28bc092933729d22a8c9a641c3a18212e422c86dd0c3242341369683213e22ac496866900ce42aa0b4c169007a3d720b4c04d00064f1c01e8f5d213e09b4067c637211900f613c937d211900b67aa833f005a00f425081c2807b00f42258e910856430201ed0c71eaa423422790ab2c32403c14f803d19663a4421390c0807b3d54846844f21565864807829f005a187c0368003007a217c86082b5090a516c453830310c2101c06790cc807b5864807802d1eaa432c14c843e805b045c22790ab00da3d5484684730dc6431c01693432d860e1486187ad08a245bc23382fb08a6128414f931328b6214486092d9050d00b608b84730dc62b7c22790ab046a3d5484682c12c32403c14f802d089600f422484a10d46209c3b08e7302d2119a016cf55211a113c855900f053e045c23990c727ee00b48608459056a12146598457116221641f7444995be18b401e856519f505a617d945b218100f63168235007a19dc7368ac30d6e05a424b403da18e4fdc03690c511ba12a401e844888e7113c855806d1eaa423423984530f5618b411a829f08fa2b7c3b48b5f0cee43142438f6309664332243c6732bb511f63d995da88e71eac03687fd0f3900f614f803d19822194270861518ca430a203c7b70f621da41c2834d05861e5a1f7d0c7053e18ac05184ed1eba00a433b8045047e0bec866840701c60fbc4538968880f18b456184070586119c3d586b108d71ecc48644678d561c3a203c06d304654dc9a184071659115e20184d4807b18ac40c88af101e00f467285032b35070e22790ab0386114eb0c900e889f08dc2778f3c83873d544f6806d01c6423430f90cd07de204c453803d0386043c224c63d21810fbe8668f55211a01b411a886125b20a1c86080cf0d5a1a943db87b107360b0c1c2428789963a9c86390c52b96430a067c29f0146190c80480cf05f60c0c0e083cd079e0e541d183ef050e0abc1c2443f8b0a423407187750eb2019c2fe8cca8533431c86684a5097e0a6215ac4a10976128c80782b5218910ae22c90c6884f128c25d8299a18a0a64807441d865e5902205d64504f24232204c6e301250f7e8ae84e10e1622da1ebd5d129c90f263b181370e2e1c7430341578dd60c14be8415582aa055c5b1439f8c9e01e43894139809e04e46c340fd899a014c05880790c9e08d4a0c80e70416049c07e8712835f4c04224864b035d0dc65cc837d08110ade6928d50842f05ecb7d417180260074856871a82df069c14082b6828717445eb410582f6085c04383c881e304141b8839f27ee2c1c5b28217028631642c88085184a20cc44e95e1186a20bc475950f0a3620dc4aa817b0e6e0b2460f83d701e2315c0b797410a3a0694630817118b50e7e08287511f050dc61b881048287136c62286630209046ec298658820b317c1cf88fd27ee2c1c5b282171196311404385850b3a31640bd83c918aa1b240a187fd26c604143b08e110c521ada082c8cb0ffa2d949fb8b07042e311404385850b3a31640bd83c918aa4d8c67a86c918ae050c4e9811b020a026434041058026007c83081050faa55e4bf8411ba7ee2c1c10b8c45010e16140bd83c9023631520a1cb6527ee2c1c4658c45010e085c3fe89d3028616142ce8c5718b205ec1e48c550d924d8c35086a719ea11cc3938eb5318e363c3d6843f0e190f2628183c88287232c62289d302861b24363819d0916119a0a1c14331250e7e62f8c5d2a2e0b64a8b8c350fe22d94690889d10660de410c9755188a1f246148c5886e30dfc5b2436d84da465218fc2712235055e0a98157172105560a9815518410c3e13b886286134fdc6158b6d06c630fa183c3db01aa036c1db94fb049e3afa17bc77114c61d0c70942f387d60c4c4c642d5805213d20f5c5e50faa15bc0f5428b866a0edc284425da0a60444911425180520f1c365967e8473150c2a280e283eb0c1c18441ef8ada291a0f5c7911219070e3139810804f42dc3da940d004d04f616383c4804f009c18e9498804f0c74a4480272a2e0f12013c1eb076a1ee4013813d0afe13740e1831d0f6a1ebc37a823906e21c740f798cc83d70ed41cf87b9004e04f42bf84dd29120c7416d870303ea1dac70a83d303d507d626e857f076a0e7c16d83d303d62c0470a41eb81a62dec6458ca702a221fc18741c384a20c74aaa83b52a9e1bd417a80172ac207ac3dc839f03ea38543da802507760e5439f932d256a) (ReplayFast.packedGroup 6 0xd1416e8cb305060d341a787e1051616ec552434f9726340c045834e869b0bec1789090868b09dc915430ba2c23e04185961685bb0a9413c8f4c8523122c3ba40ed8dc23ad4328878480670e141b88cf500521b8c370862f1c0e0c1c75a82dd26fa0d3485b885f2fee0fac3bc82af0c5e1b6401493f71c0e03441a288b3002e028489c885f006a00cc225859b07221f543a3874b156a03b41488405153a199c1e584350922142c0e081110a26455c14f8a5b22d10d161c587470e962ad40768345153a59fa1a6d37d06e200a416e862f1c0e1b8485b885f0eba5fda16ec62f1c0e0e94033862f1c0e3ad432686e30dc244e4459801314d64d0c3b4879d05920d3405082dd2cfd0e9637186e10c5e1a84acc839a870b0dc401486e10c5e0e141d286a11c0e1de44058ae714390e961c2937d06e21b8c370862f0d6e19d485b885f0eba0fac3bc811929250e661f58e40870b4df431788b3009a293a1b8d86b2a2e1c241b890bb00063a421b8c62f2ad10d562e894c086971ff453841138fae2d641aa831b02250ca63f989b912190b7e16f83ce82df21c4445816e863b36fc6b08c49169e36e2183c6770d6e102435941c587321c220d0c6310f5610743dc974f049100161828004831b0a8c8e08627060a0c1a053c6eb007e0fcc1828947025e029c3e6884b02ae278445381c50fce063443b81a11e9d0c1e1518ec1013e4702181c7ef0fda32b217cd6c3287e13da15bc4cd0d990ad6036809685330c7437a80270e59015602a83212a89025e2bb809684db012c9e4806d065100860098021003e5e0451540c58f5a11aa052c299018a09b4c359491014a05aa086c6e30dc23cf4799829a814b052c02b82bd1baa04340e182970149043683082c907e2043214cc0c5029611a485b426d818a44e40a540c587d6417416993e68187030c06280d282ab05ac004815519f108e622592092d263a2a0facb7302d600220f1c6b50e861e6c19641e19f56006c99c418b8b3a54820a0d841269234ba096c16303c5039e4de85b8815f035412787a881570d045164035806a02ac029829907d6517c05780d50e120abc19e988f14b902be01a80ab29224f0201ac4210156014c0f081df05320824ab48a91258617e42fd85ff006a0edc19a96550f820be40c28f1504120ef419a834b026902b648683a308a902ae029871501d2049ca2f859b2a2e17a4a2e87cf2d565e04aff8b1d1cf6062a01ac37103c20dc405595690bf24cf42ff85fb0c2e4b8ca2f805301a207640ef82990412076c27980ad025a039c01a918b254a0c3487f403582820c0c01a80af1986524465e4141861607d455b83eb1fc902be05782a1061a4782073c1d903be0a6410481db267a0504073821f861609e41a740e7897a0a64104933d0606377c6e9821f0b4e1384073421f897a330c0ef82390cfe45d43e283a30dba1e7c1dd83b3060e087a11cc2a11c8d05060a0826d047243948b9830d251508e62d384a51bbd050611c8140825b55a42fb92e3025a0adc11c9489292216dc0a0d2a10aba43da096c141056d02b614c933d198e0c0c05695d7056a04b40a0cd111a06171ca448d16815b0a6410481df27ee0354095824f055e05043448de701590dc60748343a8ba0cfea8b83ce86075a5c1cc9620843f2d447118de509fe37546ff40e79fba09e48b040ad9a0634346898e0b24f63442055c0ad0366014c068956925c617ec2ff8303008a039c4e18ee51a1202acc30821f03b50c0e0d98121024e03540ed92bb1f2a269a056c0532f8603a407597812832048409380ad0b7a3b9437d81da806b3e1401a9098856f3e5cb578432825b49e4357812c856b1a241a185ac806b00d48c1918d22e244ac891916507f204c43748641015208bc4c342998f06077c4024287850e3b3c2e585c91b510a1e6d18e8f1b9509b614c8ffc81a311a467a846904da034414382b5294e3ff215ac5bf053309e48c2428788d2018a136c4690ada2a2a068cac908d216fc136945f00c610642fb841b0026111c2b6986520ee0a1c663928d21d245dc0689290850f4a34264907681a30a94068426d88d216fc564945f0832106c0319865152200cc2fb85fb0026111c2b6828704da40947c084c102221b746d293f716610a1e234841b002610642fb84470ada17ec2df98651522517c019806315920a1c136c01704f21b741368f4d1ece3d447c982a50982003c86a8fa6850f118c7c04231a0060e4a0e1c6e10dc600a40a586a908261a8c3d28231038655cc9f383cb0626285c1ee94e116be2b9c1c842318296132c7e241c38a2a0e9421b40a5b0d652440a59517005218bc0e18603272207ec37186e104fa02920e1c14b30d61b84c7284690d461b8ca8b988f0c5e00a40e981c30fae07941c887a506824dc20e1d88f2a2e00a47814169961614942e88b0e819f0dc415b40afa162426415090fe814b1e4c1e5404580a619aa01ecb170a06333a01dc8e7124d00b607284212fed00268638009218200b47ae80cf005a3d7400490c1009a09b484f806d02d2025a016c009007a4302004c0450db20294867802d1eba116c30e80af0076253445689350816346c18c80e3216a1bac00490c5038642ac537823716860b62004c2fb0c62100c33b86b10f322b1c00441c3808a0294867802d1eba116c30e80af0076102c0718d1b0632)) (q (ReplayFast.packedGroup 6 0x5bdc65685eb113a20cc0b28cd481870bec0618c9f06be07d41f5838d0b3a105a061d6f705f61d340b58cd50fee034c0a88211195a0f141b783e30f161ef4450890d19be234435d81bd30b611eca2e8b1b0186533466780f309d6139c21185032dea32ea061cb1b01a6332407480c3173a405216dc2db05ce546465140c38186030466442dd88e2004423a42d58eb6038c0c8900a82871c8c0a14247848e4d344f180e4830b1c240c2825920be0d64c1c965285a35a24a619430842f13a43e18216854f000c11ec2251505077e01a847482e309cc8de409ba79620049fb824101360ef481540d982e21842047c2410136077c02893f72d32036419083bd266e1c242fb81ad011e303a0d6c2c10e621c4a04dc24106424fdc07b809b05924cdc9be81ad047a039204dc05127ee29cc04d82a71bf61f3c9e5902a854f4fdc07487f51509060e71f85f303050a564d1816a842f162c10b41058b1e0412148c6c905a90a2e3e786ca830f061c85440b58cf202d208ec7d702390a0e33d85b4847b04949c5423984221afa0f4c02505dd078e3199730801b08bc006407780ee123a0ebc04d1d95074606a844c836f2174c2341ab85ce06da0cec55f12b104763e88834822b162c08e410d85462942070c5b30229023e0928780811b545c1e595251062631c16840118472075c008406d9d3e2584173835080230a0c0088f552a2e08e437186e1000600a4237911508da112c03584ef1ee201b40d5808f033a023435186a9117a010c2af840d165e229c43b80e1053604341ca81d1156a3d3c178823c81c33d5411c80112a2e01ac0d5846f011a157c22582830dc2023c45e8b2f0b56000c7b884ef08da1c2450786e300523aa409a8855040a038486c84293116262c3c681e281c3260c504406d8472000c7b884ef08da0a0ca8b80111eaa1c2450786e30dc211bc035807d00da586407081e9165e136c14584150cfa3dca145c6e30dc200a484086a30d524fb41cd8207879e081c1e541e98dc61b840f484db0fa90a0e11c800330d508f61b6912e847310bca8b8709055e004416c81250252048cb5a823900da4cfc12a97f9009a517435a865d0ba60c9c32c8831062e076a11cd51705b204a411b97d920bd081e1d1833483d32af413b8a4a83cb245c45e41e38b76269c3eb81e483af000c0eb41abb06e09dc18f419d801209dc1389088822f576c03f8ed8802318b408b87b90021045e0ce93f7022e550c04c8f550296023a0ced3f70052045c31686ab0d46026437186e108da2b7c0f289bb0e4e395a03fc6ef00fd045e3dc9619046a550c08b865d0d6a61b47cd4117822e4fdc3718099311e34e20c6c0290c5a45bc35b88252bb905be2b78eb4828b2b7c73641439796332a02fcc8118da31ca016d689291a2202015c14503c603c401598b700be00b40c68bc515f2050c5ee8be10fd22dec34780c1288a2ec41d88b4b0d3d051601682d9005700ac0c68bc52eaa476c0f180f1031a2f14baa805f0d3e050c0168bdd17c21fa41638b7b076206ac5c4414380be2f840f1814301e100ae0a2818d178a00acbaa816e828b00ac0c68b4b178900ae0f180f1005a2f7402f8be10fd22f7c5eb85d10e0a00ac0a28bd90e0254144a789372a122dea0a2c18d028900ae0f180f100be2f5c5f08bdf0e0a17440168bdd176e067401541e3831a2f14893802d17362f720cec68f16f50636016866117b9017e3fb940d00be05be0168bdd12562be20a2d8e91789017e1df802d02de0b64384805f04824d3485d405f805a2f740b78bb70fe205141f2889b10d62e4c5bd823d1352063405e82a7312a09fc34393f50e120b641c987f30792594c82f805f2d5e1e0c16f418d97262dec11e816f028a06341c9802d17ba0b643309755178906360168bdd05b206349fa914a831b2dec01982370f723a5c8a4914d0ab22f5a0b7cb9316f608f40168bdd0ff20ed41e083eb07da2ec4078816f017a030457c82c717120a040c681e9223a06741ba835d03c62e7a0f4c2950ae2005400e80972f61067611e91250dba44b20c6c0bd2c8a346c9a682472abe278cadc88c704864d4c7c580170dae42ac5868e35239a11540c6416f878203c41da83eb16f600b45ee816f058e03a40ce9645269a3cac536832d173506760788b93047a1a6c0b5900c82df2ec40d38b9316f608f45c48281054e21bc434884310e2222c0b797c1072e07a45ea81c917ce0bfc88e8241206d018ebfd8ef3268500b668e93f715f22edc10d806317be476caf088a1104606745e2897717aa00b4c70419d90024fdc0ce8033205506765db806316f62f7ca4880f127ee2be48ed87ef100206745ea80f32a3a01f423c84750b364f8c072814b2055067640098e10e124b7c04980ca80c7623c5e28207100200b4c7086e5033a1b1c0318238805b00cc016419db0c201ac0ce84650516599a0cec8010dca6184245819d13de0a2cc0d420786b6018c79487430eee00b69fb8099178a1194b338207005a2f149fb8099040e599c57c8bd53192140c1418aec840f2f149fb8099040d0a2e3fd859d31c20bf2103d6672d861de4072402d805a198c5ef402da5be1b242ce8829040e00b40cb93a70f2a1d72141d4931eb20392031d88f0522167420d8017083217ec9d8848b0ffa1dc43a18a63122e018ca5380350b7e619406880330616) (q (ReplayFast.packedGroup 6 0x5746ea8017022a0e4414e87d501ce087c0f68fef03ae41640b490fd2cde140c05f8c631bfe2d3c6fc41158d560ff43c783ca816b073c0148115216e168431781f1100202d400d86a32922545c1c881c30dc21c245af825b03e902d61f581f1272207fc85b85a1072207c440080b5022a18bc0e780290dc21c2409a825b0f0a046205ac1150c5e078408a90b70b42073ca8b83932922084c00d80b50385084e31788b3200e00547f541f595b20f2a08cc90d0eba20e41648118820f041c3bc41f3885216bcb1d41f187d60b640e7d85307d608dc9fb81f5039e037c06a821d01b60764ad88709035a417a0e7c1f5001655941f5823727ee07c432e8e41079e0c94191812707d61c2409082af039e174a0f8c1f530a60fac035823727ee1edc3d8812703e600840f841f587d601ac11e4095812a04aa0f9c709055e0cf4194822a83e3417c3ce822a83bf077c23b40898112545c6b741ef8be202da044ccc307c21c24157812b1682086c0f881f500560224078860f277902260f781f5005607c46cf83e10e120abc0958b4101120b64a4482211bca2a04543889d03e620cc4d994e283e307c40fac379005507c61f0870903de367c157812b16820b6410d94910ac60f8c450802b08c2084a0f7c02b1986545c6b7870906f20abc0958b4105b202140f7988f1bc507be10c95e1113a228441988232d5a3774b8884310442374c07880f30e5d07b6798808b8116022457e41e9a5be1c220eec20528ed01c612f807105f1067e59083ca83370c943dc8eb907ad062e5918b60830b086481e95e082cb17e4304867705ad0586225811b0132599a0a8c25509f5046e2fa96670c0a482408d830e8297049426e411b920a599c225826d1c764824a8b8960822b002c0a541058ffe632a005c00b0f9e5032005c00327ee517467f865d30da029408a862f08ea002c08284cf01ba5bbc21c85bc820b000c08d84748017000c05281150c5e11d4318800b216e51749fb988f2bb61974c3698f1020a133c08d4115800642dc9fb945d19fe1974c3686b10cee045423a816102a24f2c08d4161800611d40f796ee82a3000c052811508ea4fdca2e974f0d6219dc9b6800b216e623caed865d30da0da4082411b8006136c1128c90820b000c26a80df020a04ac1578a0c822b02942689517054d02969fb945d0d69002e1f580a50f621edc11b93f730a608ac9fb8151138a02943c39853022a50dc3d8800302361d743a0800b0d6619dc60381dd03890546052878730a61ec40a8839100520ca20a8d853046e4fdc1a4905e822b0294001811b046e4fdc10e811502a21c2407f83c30f6e1ec41c983890ede1d743a181853016615c2cf41518782029208ac3c105a502969fb86b5014a0fac16940a5814a08dc1cc40a5a7ee029432e811b09b6545c153852f25c6045202fce1f00bd046e3dc93f7064a1a6208acc0d0ba504167868a108187110422186031e0102b61268710810f09dc5dc403d801a00f416c400d801a336c5c0803d195a030cbaa8cbb06f215ac21184250236333a01ec0c3015a332401e8cd50b9e2e040a9800d19b6162c108817b020a0ec465193df107e20cc0cd808716365d5431f4087801a336c5c0817b007a33540a982110b16030c08280ad1992173c1d88ca327be20fc419819b010e2d2c65d4105992600f40e08b8107d60dcc0fa40c38186338201ec03d19c2268c069403d801a336c5c0810501a6522467180ad199200f408a85cd19a900f65c0837700790456069948919c6003466d8b810b221cdc1de83b31926328c383877f090102b60568cbb0186623c67040c38186545c65640c3801a336c0618b80820b32b4061c58919a902b60068cdb170205ec2c780c301a602b4a2e96f7163632b40828ccf299a337c66a81a902a617140f88a8881872e040068cdb134633842c68997195902b66718b81001a336c06980ad195a1634670811519be53342fa80c2822b1fac5c0821107d2228444b889d11de003466d821719a902b608a8cdf015a335208acb81001a336cb4394cd01872c6c0828cce815b2e040068cdb0efa022c08a400d9702545c006403d877a324a006ccad19aa02b4a448ce30fd608641f4889d1136254449b800d007a030ca908ce081870df44ff85951b9100f600680ad2912338c3f5821907d2226c49b889d12a216142ce8ce106fa37c2006c0ad2912338c3f5821907d22264438889d12a2088450385c30b9a337c66481b3299a062c6678ce106fa1654382974106ca1f0c3998735193e11fc0c48619131200347ba8c8701fe2c6cb38859b197600f41ff40ad81a6030c67180ad195a054464f836319aa5decbb28ce10b0a23f20a8c15119c2030c05683cb1b0a0f3a0a8c0c319c6034c0568cad2ef63352056c3eb02a2324c061822710060f340568c9f06be07d2056c74d03125b7498081e916b202b41d082c30fc505460618ce301a6067c1d88ca3034e058464f81511126210c4408cd482c3089c0b28ce10b3a05820b2c0c319c60594069419f8186338c0698381070e327c6708165aede33520a8c2db2601030e0618c9302a2067c1f08c2905b1054666a8ce10186324c0698211077e32b418181ed07d2171444e8cdf106633842ca80d302a61fdc0a88789121a614c0b2419f877e32b20b2c19f16350546069874d0e82327c670817906d6) (ReplayFast.packedGroup 6 0x27425084cd22d624fc43089292c7a4c3a04ec0352ce203a2029c2c105860aec012903907d6014c9e0969930c207e4c498d731cde1ea202ed493057644941608025055e0b1c04e9039024e02a4266805d22d502a602982c32d561c44b5780770bee053202ec0a900a600948be866f067a128406f80d722f601744328949051a0e541e28313064a38cc97c917e80bb02a41fb822f101e55dc2d391770292051c89b802f025e0174406409d858e4fdca4982bb224a00948be8619055e003432f809d03aa03f48b5893f10ca218440789292ad2128406f85692aee45ec2e580d281fb133407e81df15a90756541821d146a034a04ec02522fa17dc31996af22fe42ec388917b0aba18048b5941901fa0ada022c025006e045401d9493057607ac72986250cde39f41508045058e09e4012809d05f60c041c483411f65027615d82af047e254c4288861127e0a247f3809d099a03f4a7b8e930299011601b8e7d29260aec0f580251ca60a8431282c3055e09e40f08ff70c66075411f895310a20114430893f1fcd075617d83011f660d040ea8f190ecd07861868ff51f4a254c1509361008a3f9a08ac03b022a07820f6c06703d904569be811503db1de427d41e183c200ea0f5c2791f4907869be8779149d075e13d8fa4839f5f8cbef82711f2105360ef92ee822b013415a40f5849242da05ccf09113a25441b2409186621c3a03ec3232c3500ee01d915100fa09dc906407d87d601ac7e7803b04f2454201dc03b241a01f413891b080fb09b47e7803b04f6483201dc321118e0054120905b0c8a495496790d32d9a3f3c012925300760fac3bc807d278203fc8e897b11452538415f823080770244b668fcf0076024496790d30c8a4954b668fcf004a494c04d905b1e1e01f48e84091ac8a48340488f5504f63f3a048d255241a026c36c925326a202e492089730122053498780f5048d024604d80b912e6135c929920d20b64fdc15191d11e1e03940488e851e4e045205cd253241a026c82d93f721420b240a682a323a24e9c05c8f0f181e4d340258e851e4e0edc06c8664829b48341648e851e4e3bfa07ac92910ee4b4418c90d323e2285419b83391c5246c203ec0f5007701f401d40f5829a01f405e831523e20c1409786eb03ee0e54190802507d61de41e383c50586624c76289da814f009479180f521de4a5c278827323760c5405391fc82e30c844638015048617e4012937d29324b3c0e28f0f1ec20a6c1ca817103c2075c0e78f2301ea13c405341e184e6428a0e7c07d03ae0c140e741d780fa36ea0e7c12f18ea21ec457803b098e4bf20e2c02506b60714b66937d06424b3c7e78e551fea52641218f650c460a8c7fb8fa51ec23ecc04fc305013d0716012806b1efe0a947fa41c3800604a428b416f820600aa02fc363185d00ce234805e8033006442f8033006a00942108433097e021a00cc01910be00cc01a862f1fe63d2c25983071fcd00662108025006a44e442f8279010e070c00c816e838700d40198279038a44e425481cf0032070a0e7c62f060d0716012901f228612fc8a4416fa2fe45dc8a1857d2129006631788b3002e00640e281cf2ba245bc9d8878502dd073e0e2862f1166006400b87f50d421b8440f87d50f121e8a0e2c62f1166006400b86b52b62602c3db81ea838745d48b6857d2125021e0438e6082171fcc085419b8092418404b407b8406081403d417f803a005404b416b9a5e02c4c204167840a07fc4ce85ba823337647fa41158592476a085cdc10ee6273419493c2820f545c076cd89122a545c0e240c582d62e5400440c39b5200ac6ae8cf707b2369a05fd7af01a502d616897930b4e214a045c2cd0189017e2b680c2807746c41398fce804b07c41f58025100202d40e78f590dc21c240cd806b01da4b7ca7b810b0d8a024c15e916f020e019c41492b926965abc4f78349229e0a0c17d8323131208841cc80bf04424ae419b88290ac211945ff832714220224045803b00be3fea083c0ed0e124b7c0128119060d03b605a80250dc2066c01498e5022a05fc08381670eca03b2083c0250dc2066c05a880131ca04540bf876d0882041c17e417f93de0bcc86f4167822a04660358f59292618bc3538025016a073ca488f9701d24f9c75d840501e229fc0e382e8822b639405a880100d61c243708f59004a073c03398c90582046470387b10bee18bc1d496af02c2262411080e9073202fe53f8287162502ae6528cbf10a632e2046c8531899016e19d831c804b4e440ff81fd2a2e1aa435186ab100202d40e780290dc2009409a828f011a2ad4997805a811b009437095170e1202d49c881ff039e04d41478a170d521a8c1c894e115cd016e55a83ab1bd1009637098e50d521aac40080250ed633ea012d4910d564f9c05f98e510021b8408c939103f6524435186ab016a073c0e184cf00b6009405598c703e60232055d2b9064e02aa02dcf592a2e01ac05f81c3099e016c05a8115319201e41484115839e02d440080bf0dc2639408c87d70386182c50881ed2a2e1c249c881fd0b0a01aca4886a90d4600a41ad9667022a160c0bf8bc902ce35820e1c0bf31ca200437081192a2e1c24a4880b502ba13540038115072102fec7288010dc20464a8b8709272207f40358f5929221aa435580b5039e559426586572596)))) (q (q (ReplayFast.packedGroup 6 0x39a003c6ab079e02444fe800680b3545c00e86a90cae4df402d82990dc61b849be805b04fa26ec35593f7004a4fb49c881ff040e292477d8134803b00cca8b866d0102545c019816129224fdc0748a7f00c6007447c8fc4803b200404080252a2e00cc0b0949127ee03a453f8063082a007497f80e500663f7c33b80250126107c1e7805922de067c6eb826480c70204031895b000200cc2e08d4d20ce41c42708d9c80c700cc3648bed1ba90006371807f000200cc36484f7041253dc01481651baa018c35486ab091201c40128b5f1c061bf45ac8df680c71b8c03f8001006637543648bed00c600cca7b802902ca1b24353878916be099a031c00100661b24371807f09ee0424a7b806280ff009403f8f55181d01fe01284fa800342dc008807f08960004019816080ff015c03f4001a6fa18bc2018657000101fe0198475004a4fdc52786310136091400a804500fe105453f89fb011609d40668fc08117095c13d867c80ff00940728a4f1a3618c412280130dc600a437086a30736545c19780908067032c019801b004a42dc045916f08da11a407280791be900ce37186e1216e009404598c9025a039404086a30c5e195c26580332116032c607807f04fa26ec32383ad0b723e8a045d0b70022026436490b7004a1b8c045864f10524ae4b5c85731d6a044c414864f004a1b8c95c822d0c6242dc2b98eb5005205740a280cb1b7a5244103408b8d92026437180cb216e00a401280e5181e18bc32b8081099601fc35188dd04fa08140ff820903a6022c08e835708760e8c51c8a448133009485b846901ca032c6de809903d1034619a81630795032e85b8029004a1a9c35587f50d42034406586c9025a039403c89b7073504b600890b6819742dc35580d1004a032c00880e4819742dc3538aad136e3ad204cc01b0195001e17d87cf0fb22b7c4dd802501ca193cb3393f70ef6006c35586a90942293c384825b1a4e435c0048099000e33ea04cc3d3004a1a1c0438099162a154c0888a7d038e397c59e40999eee04dca2d40918fb21f3c3eb801b0d561aa401486d9004a02449f683cb040e36dc3c783a703ca445404c824b0c9e04b412a9667149e021c721870921ae096c73a874f022204da096d3ed1e19026600d93f7004a03947698ada8123009400d93f7013203943548245002a538435580910c06193c3e787a5058200a47cc808f27da039e0cf8830812300a41458ea480371b8c370801b0d561aa416e809101ce003c6de864f2572299c12840e78036039a048c01b0122039e01280e505ba11b485b409180360b7437186e10d461aac3548029004a36f43278079085a4ae40e984b50516299c0d7973311ba080c0fe84cf091a04b41e54057880600da00dd3f726fa100c01b986b292204cc85b986b012218bc02b88b3004a11bcbfb86e30dc2006cbdc827d13763beca8b8206812318bc14c809100b5015e317841300ae01fc14c80e6826761ac07ac6ab0f72039e00c90b68117074c16b864b0cb5006e02d808b004a42dc258986b292256f400d8f3d2fed006e04580e7004a42dc00c986b0c5e00a402d80572922577c351939103fa380cc6e90611dca07ec00d9517079611a425084b1311e4b8c1d7877b01ea25840128137026605a476341379e8e3e7c14f8f7682670444824904b07be40da07ac0250d0e2bc42c08cd305520444099825c81cf380402d408b80b6002c700405b80fe016c85b801b003101fe03f802500b60cd4a8b8f0480ff18bc99c9863004a016c19a95172cfd016e03f805b0f72623caed407f80b600a431786e10116623c03f40a186c6544a045c02530a21a84045405b8f7203d49fb87030c5e009437086e3057a04dcaa1946b002e0284124877b028e0834a4895172722039c1e5820f03fa2d6401281491a6a00241bd805b18a6054c5e94149804a1a1c23f843321fa170c2e88c3c828f0094bfb41378f7203d437186e115be00a4012848b0d46209c76c40f58c5e1ee43d5974f01ea576a073c0e7037655c42ce95be8263157c2a390e8822b5b0c0ef403f807e567a07ec45f1fe903260b0908b044a03246948c29105a252c7a940c982c263240f78e8a815301acc0040a38d1e041a04ecdab1eea04aa041c0ff14510206245801880ff18bc392807f2bb501863ad8fc080bb07147a54037806e00ec02e832307d60a541c9405da6fa0544527403780764df401b40539eca09ec0044045a09a09ec7a540378076000402682b50002181427d4001949e045401d80451efe009401b82af29260aec161912500020bec02e808122ee018402983eb0152037c1c98389079e1d0c3f9813705bd020617d82af067a1e9c3448a530792078a030c2fb004a45f4030934b103a053425084cd22f642948b540618d1218cc8bd80fd0dee45aa02ed125045e00948be9095204640e40a396790146219440c805d22ee0fe4098880d010228d4064405d85f61e9c344820114a6078c3a081368003524c15d9125045e3dfc012917d212a00dc157805d00a602748119679014621944158147000245dc0418061025e052489b4061905601844064083a9263dfc1fa915f14424d2c7f89137146a064c1ce4061810628d40ac400190563dfc1fc8131101a020c030800122be14fc0688ff0828f408cb3c88651032128451a9552813b4494012917d0c32) (q (ReplayFast.packedGroup 6 0xabc02e4069801e0134019811b0c9e13ea023c00f009a00cc08d8003319213ea007c04d00064fdc007806902365a4c023945d30da052a023c00f00060134034811b2ed25a4c4a5806f044a4fdcad890b70aea01f408f840f008d01f685b80030afe545c0644047808e2c72034c04d024a01a4725801180221372036d6871c8501a6001806900c6545c7214069802202ca031c125009a000c9fb98411f1d012ea2e8a04801f013400193f7001e0494036806300966104818404b80da000c9fb8e43010e0244163804b140a0ac40db406380da049402684dc801f0494001804d023601bc79a806902fe003c0368063012501b602693f700223bbc9aa986d00f9003e080800f294627e49d382c700da258474f85790355024e0018eff16ea0b1c9aa979d1af501a6026811b00de000c9fb81251e6a01a45fb40919c860efc5d440879a7a421203ec70929ee01bc04b804925be0abc001983127ee004432e8e6d012901a622c9065046e3a5a02ec2b109f5012e001804b0b2639643ee865880ab000c092804d27ee13ec7aa83470b610136850805d28ba04a409180032c5218dc9fb82c700aa417c85b804d2a86213c524405d82525f6202ac129009a025c03480032c5201543e993ec80ab39340d840398482005a00ad3f7001a005402a802500ba181403f903900fa09bc09081270ef200dc201803929260b0c13c845f22fa021c7f8876b0eba00143e08494810f4fdc2c2819308f22f3a03fce391fe9017602a80150c0a019ca494055802a4fdc006805d00fe015481c407f802a01fa02ec039002a293c0088d42802b4fdc0148039010e0b1c00a805d046e18c468d8f55275a4f2cc29905f1ea62a0c009821d093e1ce4132867515d639ea02ec015010e0b1c01b80390ea20174b228093024a4b4418c8053013201d41b0832d0121026620192271d16055c8f44093a7ee021c00a964501fe00dc2018039012609b42c980030066245c1628a7509ba3692049c087002a017416397b101264fdc00b8039001a023c18c865506c1024e15d81ce812300549fb8087058e03fc01b84030072024405e8127024a4cdc02885f914c6073c45283cb1bf6067c1ed81b91b0e11d40b08ccc81234fdc00b805d001a00dc30e8015010e0b1c01c92d106320f2c03583611dce489400491e9244e0a8c04f406b92ea27d413697b080bb005404382c70072090c12088c729324d3453185f71506004c0e78f53043a099415d832d1bf500569fb800d010e0b1c07f8037080600e403595f90c8a005496783212f623d4c02e8a830712090c10e8a2902e204f43f98613014e0e8c3ef82a31ced021e3bc808727ee1c2401c96450ffe00dc201877505ee073c00180330b560d1c6d240878e1200e4b2287ff024a0bdc0e74039aa2e00e2040d3f7149e13ec0f68125286661b481c405993c64d340e7403980724fdc00687090f8e03fc00e8025046e089404093370a75007601b8403010e024403583931d120c9402c8a612e1a0a8400e4091971a023c99b8016810f1c2415d8087012258bcbef4091806e100c05b8268810f1c2415d806b1d12524a01cd3f7001a1f1c0438039002e006c04385f91d12023c78781cf1bde070a047d843244900e69fb800d0f8e021c01b8403024a022cafc82410c6a489c9128e8b1f820bec01c81832445022e0928087011501665c682e507264b5c1c8831304de0cdc02c87cc811700dc2018a4f2c7e18e2043c025046e18c4040d83b00ff0494527407181b602ba031c4590bc5016e0988d5e80b3229c43b8a15238647f41509136800b45fc7bf9095226e157c002405580ce13ea022c32b2c35007622f86051fe90006a8b80010e11006e00b903900ce13ecbe981c48003000457640199c92062a00bc0170032408a00bc015209a006c02240158642005401b8403259e5264b668243118e404c83e8f4b2e0617ec00b806313c20cdc17a9042802b015400e92cf0029007602d801c802b404c02a80151e960644826807100b200dc83e855f003a1d447a58191209a0154190838f066e010c2018a1510f622bcb8181e680e3015400a8f4b032219148264063806e1f3413988a7206621dc18a8a152085005600a8055003a54ecb824055803a015402dc37f2099015600e87512c7e181401b84032e0618147a5801d0ea24b5c83e8025204600dc8098a09207209ac0339032803b0074302801d209a09dc811801b84da006a019c44b0be2058200ec01d006e3d2c01c8403006641f4022802520f65c0c02d901300aa41dc56286e921ea1e7c83c405b806e055c02cd04304e60c5481940339e96191482681910666404a00ece512045006e13890328033394413b80158c0a4132003c0010c622492000c019002a001c31686e10002006c019818d0e79006607a8014800f04b40034015800200cc16e40078002006c0198477003211d2000d0b727ee00a4012801d0d521a8c02c8001011e545c00880e510024fb407b86e12c3e001c1cd400180b200742c280112922545c01981610d564fdc0128001197e314c59e8bd3018211742824001800200cc0b0870929ee009407284d514364fdc00a8c47139e30cc5828b630aa603cc3f5837922663eec7cf8c950c3a05d40bb897a802b00cc012816127ee005404384330ba20cea00ac0330e1253dc01280e509aa286c35593ad002a) (ReplayFast.packedGroup 6 0xf2c17d9605024e0144ae780bd002600cc0038003047608cc38881a5037a397400c8037007234d401d80d306121a3c13d8f6c80774fdc10881c9108220f4436889b2d1200ec64c8d310d1e0ab201dc21103922104436883b11fe20f400293f707aa05e40b6803b0a4e364c48b943108f6138c9b68d8080771fa436e82ad17d232aa01cc0390076017c621403b82a6060201cc191000608ec01c803b029e054c02182d5007d010e9fb80a3195100fe7db900b18ea186c755403b86ce309a01cc18f06c60df43f5803901a60c24347941c80732d3c47d8d4a806f42b41a84019a7ee00645df8c0116da2d3c5fd4019806e001400c8bc316e21fc410a86dd283900663f4868f055a21b44b2889f00322d848398bbc8033509c47d8018806f034c5bf8b77169e2e12009c01300670c8400ed5170006090438497b10105004e9be95170006004c11e401b863201cc1e78a290bf602bcb4a4013a66e17ec968812100a2573ca8b80030466049c38482af0026007423a801b01aa07640be85d280371c241578127001242dc00d83cb00061c2415781b51cba061c579812a803b001ca8b80030026420c99b85f7216e02f4745800527ee281406f83cb003a5ae438881bd0dba333200ed5170e120abc0018013024e4cdc2fd92d1001242dc09080512b9e08cc03d801b8256076cbfa4013aa2e1c2409393370bee014400980d503b206b200bc709058601e403b8e5d0e21004e7879517033e0f2c38482c3266e17ec96881212b9e1c2415781270012004c3e783db0a6a174a009c709055e049c85b812b01c25fd2003d45d27964df400340058006004c00295f9007100160198013004a00dc201800510224fdc00b80030c3a043ca498a61003a0ae400d803f224900761f58012800b004c00283eb003a0132002c01307d61c241578033006e00143b5804522f242542aa812a800b00dc201800300662984a498013004a45f4029832306260012019c033009e000c163803b008608ec00980372926100c15d906903d60e0c150804c806709e4027800300760bec021823b002600949fb8033006e524c15d807f28b61284025404f8ef2004a01dc03b009e014e090823500260fac3bc962500e24b4c16183cf11760f12027c23b0006524a021c013004a000c729403b800600e600983eb04790076009802506b6022c00e401fad8603fc1318127009e04e403b84008027000c527804300aa00549fb801325a200e401d86b5003e016a01dc03925a2004c021805700aa4fdc159803b00b62b849e58677138d00ee02a803900260acc02b803b002a131c34880171dfe3c44ae7832c80730b1c02c92d10006004c021805527ee1ad402d837f039e018c0a1401f86f2007c64d87ca803f1a44b51401380860154001801303224b4402940138006005432f81cf1e1e3e9496880031eca010c02a801f06e6004c0018ff500ae00ec30e84a1002a043cb228ff7204e0c443478fb3007e0c6401c4013a8ba007c25082330086015c01d805500064fdc343800b0c6261b432e86b10cee341472d81950342091499b8d1b0026005c18c844500ba39547ed8f651fee01947d9405d80860154001819100a5007e00f84a10f32010c02b803b00aa000c968964505d23f640c880610339007e02a80570076112c0018465023612840368069003e5ae4037810100d628a200fc06900ae015401d844b0236000c232806d2d72005411182c726a60b84b6193cb0482573c06b805d00ea111c00f85a32e1207340df407595f601d2034c44b00ae015401d811b00da01bc250801521161104222801300d24eb4ab0805d00eb04145ba868f02bd01ae001806a80df000c10e80df2ca23d4c37c406d80ae000c08d864f039d01a600189bf079e0c64034406b863226fc034c32f17fe0ba44ee8fd880bb000c07e40438066010a02cc3bf00b1010e02e823300ae00ec02a8003021e01d4a2e92d1039e014c787804303ae01a41e583cf033e0e5418c806b001611d467892b900f2040c0b7810d0d72005c38880dd1cb901ae03a8e431a4e297c05e806a80d3000c0e7945d00ba015c02a8015058e278cb6183b108ea2de45e98baf01f22e1a02dc00302310156001805d039e016c9be803b00060054850805514da42ecae7865f00d10156036800326fa4fdc12580551e1e0b1c161806f2176014412093cb01b2035c0b5903080df000c0058475011e005c028824100ee3832036c7d12819016e9be803b216e1d4402d87430ec229b4034c00325a20c6404c800880c71c2471496451415016e001805b0e1242ec3fe95cf0ee101760018a4e80b7000c7e082c70ffe0bdcb228cee80ab468c0018fc127ee01341638bf72d8611d49be8cee809b4fdc01e8eff0cbe32bc9fb803d00062fdc02680370cbe100c5c1847908ea26942cd8423113a335c66e883311de05ec2b385492cc101369fb8bf70006161402b84788093000c11e404788c63f52020ce430696349a008c6dd15ed003e9fb8f8e800718142fa800327ee003c00880a50082018c7218091058e0154136808117ed010600780338cc20052008c125009a00cc00896708067003c0198003024a4fdc0cd806d0082320a019c00302460894026811b00de011c0348447006601244274033809a51749fb81250066576c26e4033801e0134019811b007642dc2b6805b0256))) (q (ReplayFast.packedGroup 6 0x1fc41e8945d044a00241ad80050022004c00a802b1b4636744bc877d0d7a226444d813f126e5f242c3875311f6369a00ac00528ba0044009800f00120d6c27e8bc71b5e08642bd8cb4802736d427e8da8802351749fb8013140a0042009d45d0bea00241f580a9112a108c05e800f06b62a845e98dcb1ba225e40c288a11b8a210c21e820b050e314c0d481cb1b7d00462fa80130022368c2e18088802700442e385cd1b71004600483eb0152225436880bd0202003ca2e82250022004c06d839f032e1c22009d76b011900460e0865f1a15003e00483eb044a4fdc47d82ea8017001422c800500061042004c007044a000c00495171505002600a85f500160074007801101ae037c06e945d216e27949fb85a31042045c72b801f00f2046c00989c1010e0984004801b055e02fc05d868f0256054c629401f84ca1d34308400f80062794112801f001e0b1c1df83bd0042395c9a1400f93ca007c0528121044a1c24161945d1cae577401181d10e6201e412c81b303ba046c4b08141001d008e0018021216e168c72b89c104c9007e0528003216e16140118004803b17d40058003216e1614002801d014a517c00f8023aa2e3a7c740802329120552011d3f7140a12dc061401faa2e0074052800b0bea0054112801f066a517438482c3052e517c9fb81211cd6520495c89610236008a00fc00b28be02942fa93f7002a007c08d945d1c86008e502801a803b048411280df01ae004440b801c8023037c1a1400b82420894008945d01f6037c410800b067e007606e945d002a08d411283350f8200bc39896871cd5002e85b80111042037411280fb28ba166c00581210bea005414282cb0e52545c2f487090fa20abc06c812b12c2002400d800500064fdc36e800d108a352413c85452289006e0018e648023000c85b859b001604842fa8015044a4fdc01a801d0e120ae4157812b00360a140ef8fd327c601e4327801f0162137c0e880eb0062004477f91db0f8e1a4401182772135008e00580031fae09e48ac40118016112c00293f7021e004457b800d1afa5f3200dc003216e005400e870927ee0ae401a859b024208d4112801b094e18ec299945d1a66180c0ef8fd300f202c40e880d1079d006e00190b7002a007438482af025600d42fa801b003e44d200ec003058e045200dd0b7006a00149fb8709055e53dc0958ae90331005600197f680272f3c01680150026313c1de801c802700b401e80271b9e2f3c08381c102a608442e880131ace0ec46aa8355050233a41638b39216e1b6c04285850345005601680271b9e2f3c00d8019020e00cc62781530422174400480131ace0ec46aa93df107e20cc00a83310276370a00ac58b2789004e0138dcf020e313c2e8803d179e1fac009801500462ce2019c9a3003500b65e7801b0032041c67e95171ace21d41498dc2804f00f401680271ace52245e7801919fa0dbc062402da91200b4a2e8b390db6009c6b38bcf189e041c0a9801b003200a438f83b90276042c6aa8dc30b0a069c0bd8379273500b601394891ace2f3c6278211003600640838da50b9e031cb8b883d11360f8cb67836f0e8612b467e4027979e522400c83bf19fa0dcc062401d86f2359a00dcdcd2a2e359c3f7801b189e00640838bcf1c865be40a98589018a14dc0048dc302f234ec18d9300803737345e7837f179e5be485b85a32912373c6e6801b2a2e359a00dc221020e1c145e780191e120864af280b91132226c3e18d3b10e224dc4ff81892dba17342e1824b1b4a371c0d994cd131236c4a0282c119d1006600c87fd020e0fac6b3801b179e007467e88751b8616749ec401d80320fac6b3801b179e0864a448dcf172e227444288ef10660d6c0838321064a348c1c18d3b02f20074a9085850b3a1b546e180a10e76092c135854b1d5900765e78ded2cc1006e00c83eb1ace0d6c0838c4f042a0f8c44e883300360e0c5e78d3b02a605e436184f90b0a350c59c401b989e00641f58d67004a0d6c083802919fa0f3c1e287bd1b8e134c0de942b004e0f245fa861280334b4c6e68025020e0c94a8b8d6700320f0c2698c4f1b8e3f2c5e74019864a0c4c6e681071b9e1c140ad832301c604bc1ad95171ace3c2444e895105f62a6454d8cbb00320edc6aa8bcf0efe5be410c8aa908fe02e439a87330d161a4caf382e280330c941918dcd020e373c38280e3189e054c5e7401384321fac1f488a11086313c0098107002f1744b8b4013989e004c6e381a9005a041a009c0bd04321fac1f083e9113a20cc6278017002636c400c8b390222006c6e688fd0a1a16140768dc302a605ecbdd401b989e5dec08340198942169444c88711142234444e88ef021e000cc0390bb0bea1464077816719d23734469851b0d823dd4a02880725b2543cabb932509d5005e6278da5018e00f2009c0130f320f84a668ccc8027137c10c87eb07d2228444b8c4f0942143ca6688d31b8e4b64a1884830169001ea2e8003000e601c00180072a2e07fc5414007aa2e08cc02881210036007402881210466545c0038395079602bc093801311f62582003c1270242014400995170466001c1db80af11f6033a003c007002e004ca8b8500802f080c09080512b9e004c0199517000608cc35c824f0e2a02c46fd87d70fb20d4c9be801714f2077c0204007aa2e) (q (ReplayFast.packedGroup 4 0x3434a857b055631f413f8e40802300241ad8d77047200ac6bc80892b5e35c2007c00f002617d4008945d0cbe374200ad4370011004e00483eb0006268c06f8f0b1cd2094a008c015002e0044009800907d600945da8d610ba2054ca1b90fe8027002400a80170022003c00994cd0bea51741ad976b2f36226444d8871126e006c04e827f0731006e004835b2eca0fec5e840178bea005400483eb06b630cc62480d318a25dac347870516ce1f0caf24013802a00241f580131866313462480d32ed61df42e18e36802b161485b401380120faca2e87e906b6004400a8211002630a400b8d651ac235a43be81a91e6d005e108976507cd00565da8bcd2ed608a2009c21100260f9c6b0401384221744bb280ab1ac628946b24011a8ba00241f5835b0d1e02ec77b8ca4801f0054008800f28ba00241f5835b000a36a45e9801312f202a436888a1108617d46e88dbf17a62a842c48dc5002e06cc06d80ac802f02f46298fd12e2d005611288fb000a005427e8003002e600432f8db2802f392c00882250b46005c9f681b30f9e16ec090852b03b5005e05e8015001e5dac00b8bc900120d6c5b1973917a1005e004835b2f36228442193f71906005c1674015801e0054015800906b61ff46a193ed0b0a0224bb280f0802b4fdc8184011801e) (ReplayFast.packedGroup 3 0x151700020b642fa968700925a1c014812100061ea406a8e710011000ea2e800907d6089400280031505001611288fb1c9600249fb83cf06260e443bc8013006a001c818800927ee003400c8009004a00140018459001612f4023400d800a141c0074007844a23ec72580150012000c1e78779055e2aac1898391002600d42e995ff079602f4003940d0fca1614012853d02564ec429882ed037a019c38881730022005c069800d0d223e1a00bc0070006173c7cb401180120d6c078802b0022054c29b4013855e0cf4090800301ba1ae43888e5d15961d12006c00906b64fdc6428b6d187e08644af889b10d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38040 : (runProg 6 (evenMask 217) (s38040,get4 s38040 0) p38040).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 39] [30] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 43] [30] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h20 h52 h76 h84 h86 h88 h94 h104 h106 h110 h112 h116
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s38040 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 (R u112 Z3298 112) 127),(R Z6874 u110 110),(R u1 Z3 1)⟩,⟨(R u79 Z745 79),(R Z4294 u86 86),Z7622,(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5055 u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2530 113),Z5823,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u20 Z147 20),Z3566,(R Z7027 u110 110),(R u20 Z147 20)⟩,⟨Z1025,Z4530,Z7807,Z1025⟩,⟨Z1893,Z5186,Z1893,Z1893⟩,⟨(R u113 Z2744 113),Z6103,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3735,(R Z7169 u110 110),(R u79 Z335 79)⟩,⟨Z1296,(R Z4752 u86 86),Z1296,Z1296⟩,⟨Z2036,Z5551,Z2036,Z2036⟩,⟨Z2961,Z6567,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z550 79),Z4000,Z7278,(R u79 Z550 79)⟩,⟨Z1421,(R (R Z4949 u76 76) u86 86),Z1421,Z1421⟩,⟨(R Z2240 u111 111),Z5729,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u63 Z3139 63),Z6758,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3395,Z6907,(R u65 Z26 65)⟩,⟨(R u112 (R u79 Z788 79) 112),Z4330,(R Z7668 u104 104),(R u112 (R u79 Z788 79) 112)⟩,⟨(R Z1763 u106 106),Z5105,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2546 49),(R Z5850 u106 106),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3618,Z7058,(R u1 Z199 1)⟩,⟨Z1083,Z4586,Z7842,Z1083⟩,⟨Z1924,(R Z5350 u86 86),Z1924,Z1924⟩,⟨Z2781,Z6199,Z2781,Z2781⟩⟩,⟨⟨(R u88 Z382 88),Z3774,Z7193,(R u88 Z382 88)⟩,⟨(R u94 Z1325 94),Z4824,(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨Z2104,Z5586,Z2104,Z2104⟩,⟨Z3006,(R (R Z6639 u104 104) u110 110),Z3006,Z3006⟩⟩,⟨⟨Z590,(R Z4072 u76 76),Z7335,Z590⟩,⟨(R u94 Z1479 94),(R Z4983 u76 76),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u112 Z2285 112),Z5755,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3198,Z6783,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3455,Z6961,(R u1 Z43 1)⟩,⟨(R (R Z911 u84 84) u86 86),(R Z4396 u106 106),(R Z7741 u104 104),(R (R Z911 u84 84) u86 86)⟩,⟨Z1812,Z5146,Z1812,Z1812⟩,⟨(R u52 (R u49 Z2597 49) 52),Z5931,(R u52 (R u49 Z2597 49) 52),(R u52 (R u49 Z2597 49) 52)⟩⟩,⟨⟨Z261,Z3663,Z7108,Z261⟩,⟨(R u88 Z1161 88),Z4632,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z1940,(R Z5382 u86 86),Z1940,Z1940⟩,⟨(R u63 Z2826 63),Z6301,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z446 65),Z3832,Z7230,(R u65 Z446 65)⟩,⟨Z1369,(R Z4869 u106 106),Z1369,Z1369⟩,⟨Z2141,Z5623,Z2141,Z2141⟩,⟨(R u127 Z3050 127),Z6715,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z671,(R Z4126 u86 86),Z7411,Z671⟩,⟨(R u94 Z1542 94),(R Z5010 u76 76),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2353,Z5774,Z2353,Z2353⟩,⟨(R u63 Z3235 63),(R Z6822 u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3517,(R Z6997 u110 110),(R u1 Z92 1)⟩,⟨(R Z965 u84 84),Z4464,(R Z7764 u110 110),(R Z965 u84 84)⟩,⟨(R u52 Z1835 52),Z5164,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u52 (R u20 Z2666 20) 52),(R Z6015 u110 110),(R u52 (R u20 Z2666 20) 52),(R u52 (R u20 Z2666 20) 52)⟩⟩,⟨⟨Z291,Z3699,Z7144,Z291⟩,⟨Z1256,Z4700,Z1256,Z1256⟩,⟨Z1978,(R Z5415 u86 86),Z1978,Z1978⟩,⟨(R u88 Z2889 88),Z6459,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z485,Z3875,Z7259,Z485⟩,⟨(R u20 Z1399 20),(R Z4910 u76 76),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2189,(R Z5710 u106 106),Z2189,Z2189⟩,⟨Z3100,Z6739,Z3100,Z3100⟩⟩,⟨⟨(R u94 Z714 94),Z4184,(R Z7485 u110 110),(R u94 Z714 94)⟩,⟨Z1606,(R Z5028 u76 76),Z1606,Z1606⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5799 u106 106),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3261 127),(R Z6852 u110 110),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3320,(R Z6880 u110 110),(R u1 Z9 1)⟩,⟨(R u79 Z751 79),(R Z4304 u86 86),Z7643,(R u79 Z751 79)⟩,⟨Z1734,(R Z5075 u86 86),Z1734,Z1734⟩,⟨(R u113 Z2534 113),Z5829,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u20 Z160 20),Z3579,Z7037,(R u20 Z160 20)⟩,⟨Z1046,Z4548,(R Z7814 u110 110),Z1046⟩,⟨Z1899,(R Z5329 u86 86),Z1899,Z1899⟩,⟨Z2761,Z6139,Z2761,Z2761⟩⟩,⟨⟨(R u79 Z344 79),Z3741,Z7176,(R u79 Z344 79)⟩,⟨Z1303,Z4760,Z1303,Z1303⟩,⟨Z2043,Z5557,Z2043,Z2043⟩,⟨Z2981,Z6583,Z2981,Z2981⟩⟩,⟨⟨(R u79 Z557 79),(R Z4024 u106 106),Z7285,(R u79 Z557 79)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z4957 u76 76),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2245,(R Z5735 u106 106),Z2245,Z2245⟩,⟨(R u127 Z3153 127),Z6763,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3417,(R Z6913 u110 110),(R u65 Z30 65)⟩,⟨Z811,Z4338,(R Z7674 u110 110),Z811⟩,⟨Z1786,Z5121,Z1786,Z1786⟩,⟨(R u49 Z2550 49),Z5855,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3633,Z7069,(R u1 Z213 1)⟩,⟨(R (R Z1098 u24 24) u30 30),(R Z4596 u106 106),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z1928,(R (R Z5366 u86 86) u106 106),Z1928,Z1928⟩,⟨Z2791,Z6215,Z2791,Z2791⟩⟩,⟨⟨(R u88 Z396 88),Z3810,Z7197,(R u88 Z396 88)⟩,⟨Z1329,Z4849,Z1329,Z1329⟩,⟨Z2109,Z5599,Z2109,Z2109⟩,⟨(R Z3014 u106 106),Z6655,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4086 u76 76),(R Z7339 u110 110),(R u15 Z622 15)⟩,⟨(R u94 Z1483 94),(R Z4989 u76 76),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2317,Z5760,Z2317,Z2317⟩,⟨(R Z3202 u30 30),(R Z6789 u110 110),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3462,Z6973,(R u65 Z63 65)⟩,⟨(R Z915 u86 86),Z4420,Z7746,(R Z915 u86 86)⟩,⟨Z1817,(R Z5150 u106 106),Z1817,Z1817⟩,⟨(R u113 Z2633 113),Z5959,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z268,Z3670,Z7112,Z268⟩,⟨(R u88 Z1217 88),(R Z4650 u106 106),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z1944,(R Z5387 u86 86),Z1944,Z1944⟩,⟨(R u127 Z2840 127),Z6327,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z452 65),Z3848,(R Z7234 u110 110),(R u65 Z452 65)⟩,⟨Z1376,Z4877,Z1376,Z1376⟩,⟨Z2145,Z5642,Z2145,Z2145⟩,⟨(R u127 Z3061 127),Z6723,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z692 u30 30),Z4140,(R Z7427 u104 104),(R Z692 u30 30)⟩,⟨(R u94 Z1549 94),(R (R Z5014 u76 76) u106 106),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2357,Z5781,Z2357,Z2357⟩,⟨(R u63 Z3241 63),Z6827,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3527,Z7008,(R u65 Z115 65)⟩,⟨(R u20 Z972 20),Z4484,(R Z7776 u104 104),(R u20 Z972 20)⟩,⟨Z1846,Z5170,Z1846,Z1846⟩,⟨(R u49 Z2701 49),Z6035,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R Z297 u86 86),Z3706,(R Z7152 u104 104),(R Z297 u86 86)⟩,⟨Z1264,Z4724,Z1264,Z1264⟩,⟨Z2002,Z5470,Z2002,Z2002⟩,⟨(R u49 Z2920 49),(R Z6467 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z3879,Z7264,(R (R Z507 u76 76) u106 106)⟩,⟨(R u20 Z1403 20),(R (R Z4914 u76 76) u106 106),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2212,Z5715,Z2212,Z2212⟩,⟨Z3110,Z6743,Z3110,Z3110⟩⟩,⟨⟨(R u15 Z728 15),(R Z4260 u86 86),(R Z7571 u104 104),(R u15 Z728 15)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5033 u76 76),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u112 (R (R (R Z2504 u104 104) u110 110) u111 111) 112),Z5804,(R u112 (R (R (R Z2504 u104 104) u110 110) u111 111) 112),(R u112 (R (R (R Z2504 u104 104) u110 110) u111 111) 112)⟩,⟨(R u63 Z3266 63),Z6857,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3327,Z6891,(R u1 Z18 1)⟩,⟨(R u15 Z759 15),Z4314,(R Z7648 u110 110),(R u15 Z759 15)⟩,⟨Z1750,(R Z5080 u86 86),Z1750,Z1750⟩,⟨(R u113 Z2538 113),Z5836,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3594,Z7044,(R (R Z188 u76 76) u84 84)⟩,⟨Z1064,(R Z4562 u106 106),(R Z7822 u104 104),Z1064⟩,⟨Z1906,(R Z5335 u86 86),Z1906,Z1906⟩,⟨Z2769,(R Z6155 u110 110),Z2769,Z2769⟩⟩,⟨⟨Z366,Z3747,(R Z7181 u104 104),Z366⟩,⟨(R Z1314 u30 30),Z4767,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R Z2052 u48 48),(R Z5567 u106 106),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z2989,(R Z6603 u104 104),Z2989,Z2989⟩⟩,⟨⟨Z579,Z4048,Z7295,Z579⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z4969 u76 76),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2252,Z5742,Z2252,Z2252⟩,⟨(R u127 Z3164 127),(R Z6772 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨Z35,Z3433,Z6922,Z35⟩,⟨(R u49 (R u1 Z831 1) 49),Z4350,Z7680,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1796,Z5132,Z1796,Z1796⟩,⟨(R u113 Z2574 113),Z5862,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3641,(R Z7078 u110 110),(R u65 Z227 65)⟩,⟨Z1148,Z4611,Z1148,Z1148⟩,⟨Z1932,(R Z5372 u86 86),Z1932,Z1932⟩,⟨(R Z2801 u86 86),Z6231,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u1 Z415 1),Z3816,Z7217,(R u1 Z415 1)⟩,⟨(R u94 Z1333 94),Z4859,(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨(R Z2131 u106 106),Z5605,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3018,(R Z6675 u110 110),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4094 u76 76) u106 106),(R Z7355 u104 104),(R u79 Z647 79)⟩,⟨(R u94 Z1527 94),(R Z4993 u76 76),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2339,Z5765,Z2339,Z2339⟩,⟨(R u94 Z3212 94),Z6810,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3488,Z6977,(R u65 Z67 65)⟩,⟨(R u20 Z925 20),Z4432,(R (R Z7750 u104 104) u110 110),(R u20 Z925 20)⟩,⟨(R u52 Z1824 52),Z5155,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R Z2645 u116 116),Z5995,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z272,Z3686,Z7117,Z272⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z4668 u106 106),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z1969,(R (R Z5397 u86 86) u106 106),Z1969,Z1969⟩,⟨(R u127 Z2849 127),Z6347,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z471,Z3860,(R Z7250 u104 104),Z471⟩,⟨Z1388,(R Z4888 u106 106),Z1388,Z1388⟩,⟨Z2149,Z5661,Z2149,Z2149⟩,⟨Z3071,Z6729,Z3071,Z3071⟩⟩,⟨⟨(R Z696 u30 30),Z4152,(R Z7446 u104 104),(R Z696 u30 30)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5019 u76 76),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2367,Z5788,Z2367,Z2367⟩,⟨(R u127 Z3249 127),Z6842,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3536,(R Z7012 u110 110),(R u65 Z126 65)⟩,⟨(R u52 (R u20 Z979 20) 52),Z4504,(R Z7783 u110 110),(R u52 (R u20 Z979 20) 52)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5176 u106 106),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u49 Z2719 49),Z6067,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3722,(R Z7157 u104 104),(R u15 Z308 15)⟩,⟨Z1282,(R (R Z4735 u76 76) u86 86),Z1282,Z1282⟩,⟨(R (R Z2024 u104 104) u111 111),Z5533,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u113 Z2943 113),Z6491,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z3885,(R Z7268 u110 110),(R (R Z511 u76 76) u106 106)⟩,⟨Z1407,(R Z4920 u76 76),Z1407,Z1407⟩,⟨Z2219,Z5719,Z2219,Z2219⟩,⟨(R Z3119 u116 116),Z6748,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4270 u86 86),(R Z7590 u104 104),(R u15 Z734 15)⟩,⟨(R u88 Z1649 88),(R (R Z5039 u76 76) u106 106),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2514 49),Z5814,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3273 63),(R Z6864 u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3378,Z6901,(R u65 Z22 65)⟩,⟨(R u15 Z764 15),Z4322,Z7655,(R u15 Z764 15)⟩,⟨(R Z1759 u106 106),(R Z5085 u86 86),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u52 (R u49 Z2542 49) 52),(R Z5841 u106 106),(R u52 (R u49 Z2542 49) 52),(R u52 (R u49 Z2542 49) 52)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3614,(R Z7049 u110 110),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1072 u86 86),Z4577,(R Z7833 u110 110),(R Z1072 u86 86)⟩,⟨Z1919,(R Z5341 u86 86),Z1919,Z1919⟩,⟨Z2776,Z6175,Z2776,Z2776⟩⟩,⟨⟨(R Z377 u24 24),Z3765,Z7186,(R Z377 u24 24)⟩,⟨(R u94 Z1319 94),(R (R Z4792 u86 86) u106 106),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R Z2056 u48 48),Z5572,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z2995,Z6623,Z2995,Z2995⟩⟩,⟨⟨Z586,(R Z4062 u76 76),(R Z7325 u104 104),Z586⟩,⟨(R Z1469 u30 30),(R Z4979 u76 76),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2263 u48 48),Z5751,(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨Z3177,Z6777,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3439,Z6936,(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4368,(R Z7734 u104 104),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1800,(R Z5141 u106 106),Z1800,Z1800⟩,⟨(R Z2593 u116 116),Z5879,(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨(R u65 Z239 65),Z3647,Z7098,(R u65 Z239 65)⟩,⟨(R Z1154 u24 24),(R Z4622 u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1936,(R Z5377 u86 86),Z1936,Z1936⟩,⟨(R Z2805 u86 86),Z6271,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u65 Z434 65),Z3826,Z7225,(R u65 Z434 65)⟩,⟨Z1343,Z4865,Z1343,Z1343⟩,⟨Z2137,Z5612,Z2137,Z2137⟩,⟨(R u63 Z3025 63),(R Z6699 u110 110),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4112 u76 76),Z7371,(R u79 Z658 79)⟩,⟨(R u94 Z1533 94),(R Z5004 u76 76),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R (R Z2343 u110 110) u111 111),(R Z5769 u106 106),(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨(R u94 Z3221 94),Z6817,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3496,Z6993,(R u65 Z71 65)⟩,⟨Z960,(R Z4444 u106 106),(R Z7755 u110 110),Z960⟩,⟨(R u52 Z1830 52),Z5159,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u52 (R u20 Z2657 20) 52),Z6007,(R u52 (R u20 Z2657 20) 52),(R u52 (R u20 Z2657 20) 52)⟩⟩,⟨⟨Z282,Z3692,(R Z7133 u110 110),Z282⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),Z4688,(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R (R Z1974 u104 104) u110 110),(R (R Z5402 u86 86) u106 106),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨Z2859,Z6443,Z2859,Z2859⟩⟩,⟨⟨Z480,Z3866,Z7255,Z480⟩,⟨Z1393,Z4896,Z1393,Z1393⟩,⟨Z2153,(R Z5690 u106 106),Z2153,Z2153⟩,⟨(R u52 Z3085 52),Z6733,(R u52 Z3085 52),(R u52 Z3085 52)⟩⟩,⟨⟨(R u94 Z705 94),Z4160,(R (R Z7470 u104 104) u110 110),(R u94 Z705 94)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5023 u76 76),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2372 u48 48),Z5794,(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨(R u127 Z3254 127),Z6847,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3557,(R (R Z7018 u104 104) u110 110),(R u65 Z130 65)⟩,⟨(R u52 (R u20 Z986 20) 52),Z4518,(R (R Z7799 u104 104) u110 110),(R u52 (R u20 Z986 20) 52)⟩,⟨(R (R Z1870 u104 104) u116 116),Z5181,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u113 Z2733 113),Z6083,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3727,Z7162,(R u15 Z320 15)⟩,⟨Z1287,(R Z4742 u76 76),Z1287,Z1287⟩,⟨(R Z2029 u111 111),(R Z5544 u106 106),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u113 Z2953 113),Z6547,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z518 15),Z3980,(R Z7273 u104 104),(R u15 Z518 15)⟩,⟨(R u20 Z1411 20),(R (R Z4942 u76 76) u86 86),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2235,Z5724,Z2235,Z2235⟩,⟨(R Z3123 u116 116),Z6754,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4280 u86 86),Z7611,(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5045 u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2526 113),(R Z5818 u106 106),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3294 127),Z6869,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 (R u112 Z3300 112) 127),Z6876,(R u1 Z4 1)⟩,⟨(R u79 Z747 79),(R Z4296 u86 86),Z7626,(R u79 Z747 79)⟩,⟨Z1712,(R Z5056 u76 76),Z1712,Z1712⟩,⟨(R u113 Z2531 113),Z5825,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u20 Z149 20),Z3572,Z7029,(R u20 Z149 20)⟩,⟨Z1027,Z4532,(R Z7808 u110 110),Z1027⟩,⟨Z1894,Z5190,Z1894,Z1894⟩,⟨(R u113 Z2745 113),Z6111,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3737,Z7172,(R u79 Z340 79)⟩,⟨Z1297,Z4757,Z1297,Z1297⟩,⟨Z2037,(R Z5552 u106 106),Z2037,Z2037⟩,⟨Z2965,Z6571,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z551 79),Z4008,(R Z7279 u110 110),(R u79 Z551 79)⟩,⟨Z1424,(R (R Z4950 u76 76) u86 86),Z1424,Z1424⟩,⟨(R Z2241 u111 111),Z5730,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u63 Z3140 63),Z6759,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3397,(R Z6910 u104 104),(R u65 Z27 65)⟩,⟨(R u79 Z792 79),Z4332,(R (R Z7669 u104 104) u110 110),(R u79 Z792 79)⟩,⟨Z1765,Z5112,Z1765,Z1765⟩,⟨(R u49 Z2547 49),(R Z5851 u106 106),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3619,(R Z7061 u104 104),(R u1 Z200 1)⟩,⟨Z1086,Z4588,(R Z7845 u110 110),Z1086⟩,⟨Z1925,(R Z5360 u86 86),Z1925,Z1925⟩,⟨Z2782,Z6203,Z2782,Z2782⟩⟩,⟨⟨(R u88 Z385 88),Z3793,Z7194,(R u88 Z385 88)⟩,⟨(R u94 Z1326 94),Z4827,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2105,Z5587,Z2105,Z2105⟩,⟨Z3009,(R Z6645 u104 104),Z3009,Z3009⟩⟩,⟨⟨Z591,(R Z4074 u76 76),(R Z7336 u104 104),Z591⟩,⟨(R u94 Z1480 94),(R (R Z4984 u76 76) u106 106),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R (R Z2292 u76 76) u106 106),Z5756,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R Z3199 u30 30),Z6785,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3456,(R Z6964 u104 104),(R u1 Z44 1)⟩,⟨(R (R Z912 u84 84) u86 86),Z4400,Z7742,(R (R Z912 u84 84) u86 86)⟩,⟨Z1813,Z5147,Z1813,Z1813⟩,⟨(R u52 (R u49 Z2598 49) 52),Z5947,(R u52 (R u49 Z2598 49) 52),(R u52 (R u49 Z2598 49) 52)⟩⟩,⟨⟨Z262,Z3665,Z7109,Z262⟩,⟨(R u88 Z1162 88),Z4640,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z1941,(R (R Z5383 u86 86) u106 106),Z1941,Z1941⟩,⟨Z2829,Z6311,Z2829,Z2829⟩⟩,⟨⟨(R u65 Z447 65),Z3842,(R Z7231 u104 104),(R u65 Z447 65)⟩,⟨Z1370,Z4874,Z1370,Z1370⟩,⟨Z2142,Z5624,Z2142,Z2142⟩,⟨(R u127 Z3051 127),Z6716,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z676,Z4130,(R Z7416 u104 104),Z676⟩,⟨(R u94 Z1545 94),(R Z5011 u76 76),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2354,Z5776,Z2354,Z2354⟩,⟨(R u63 Z3237 63),Z6823,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3521,Z6999,(R u1 Z100 1)⟩,⟨(R Z966 u84 84),Z4468,(R Z7765 u110 110),(R Z966 u84 84)⟩,⟨(R u52 Z1837 52),(R Z5165 u106 106),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u52 (R u20 Z2667 20) 52),Z6023,(R u52 (R u20 Z2667 20) 52),(R u52 (R u20 Z2667 20) 52)⟩⟩,⟨⟨(R Z294 u86 86),Z3701,Z7146,(R Z294 u86 86)⟩,⟨Z1259,Z4702,Z1259,Z1259⟩,⟨Z1981,(R Z5416 u86 86),Z1981,Z1981⟩,⟨(R u88 Z2900 88),Z6462,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z491,Z3876,Z7260,Z491⟩,⟨Z1400,(R Z4911 u76 76),Z1400,Z1400⟩,⟨Z2191,Z5711,Z2191,Z2191⟩,⟨Z3101,Z6740,Z3101,Z3101⟩⟩,⟨⟨(R Z719 u110 110),Z4188,Z7568,(R Z719 u110 110)⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R Z5029 u76 76) u106 106),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u112 Z2499 112),(R Z5800 u106 106),(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z6854,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3324,Z6883,(R u1 Z12 1)⟩,⟨(R u79 Z754 79),(R Z4306 u86 86),Z7644,(R u79 Z754 79)⟩,⟨Z1735,(R Z5077 u86 86),Z1735,Z1735⟩,⟨(R u113 Z2535 113),Z5830,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u20 Z161 20),Z3589,Z7038,(R u20 Z161 20)⟩,⟨Z1048,Z4552,Z7817,Z1048⟩,⟨Z1900,(R Z5331 u86 86),Z1900,Z1900⟩,⟨Z2762,(R Z6143 u104 104),Z2762,Z2762⟩⟩,⟨⟨(R u79 Z346 79),Z3742,Z7178,(R u79 Z346 79)⟩,⟨Z1304,(R Z4761 u106 106),Z1304,Z1304⟩,⟨Z2046,Z5558,Z2046,Z2046⟩,⟨Z2984,(R Z6587 u110 110),Z2984,Z2984⟩⟩,⟨⟨(R Z562 u76 76),Z4032,(R Z7288 u110 110),(R Z562 u76 76)⟩,⟨(R Z1442 u84 84),(R Z4964 u76 76),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2246,(R Z5736 u106 106),Z2246,Z2246⟩,⟨(R u127 Z3154 127),Z6764,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3418,Z6915,(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4342 u106 106),Z7676,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1787,Z5124,Z1787,Z1787⟩,⟨(R u49 Z2551 49),Z5856,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3635,Z7070,(R u65 Z221 65)⟩,⟨(R (R Z1100 u24 24) u30 30),Z4600,(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z1929,(R Z5368 u86 86),Z1929,Z1929⟩,⟨Z2793,(R Z6219 u110 110),Z2793,Z2793⟩⟩,⟨⟨(R Z401 u104 104),Z3811,(R Z7198 u110 110),(R Z401 u104 104)⟩,⟨Z1330,(R Z4852 u106 106),Z1330,Z1330⟩,⟨Z2121,Z5600,Z2121,Z2121⟩,⟨(R Z3015 u106 106),(R Z6659 u110 110),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4088 u76 76),Z7341,(R u15 Z634 15)⟩,⟨Z1491,(R Z4990 u76 76),Z1491,Z1491⟩,⟨Z2318,(R Z5761 u106 106),Z2318,Z2318⟩,⟨(R Z3203 u30 30),Z6791,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3463,Z6974,(R u65 Z64 65)⟩,⟨Z917,Z4422,Z7747,Z917⟩,⟨Z1818,Z5151,Z1818,Z1818⟩,⟨(R u113 Z2634 113),Z5963,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z269,Z3680,Z7113,Z269⟩,⟨(R u88 Z1218 88),(R Z4652 u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z1956,(R Z5388 u86 86),Z1956,Z1956⟩,⟨(R u127 Z2841 127),Z6331,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z455,Z3849,Z7236,Z455⟩,⟨Z1381,(R Z4883 u106 106),Z1381,Z1381⟩,⟨Z2146,Z5645,Z2146,Z2146⟩,⟨(R u127 Z3062 127),(R Z6724 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z693,Z4144,(R Z7430 u110 110),Z693⟩,⟨(R u94 (R Z1550 u86 86) 94),(R Z5015 u76 76),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨Z2358,Z5782,Z2358,Z2358⟩,⟨(R u63 Z3242 63),Z6828,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3528,(R Z7009 u104 104),(R u65 Z116 65)⟩,⟨(R u20 Z973 20),(R Z4488 u106 106),(R Z7777 u104 104),(R u20 Z973 20)⟩,⟨Z1848,(R Z5172 u106 106),Z1848,Z1848⟩,⟨(R u49 Z2705 49),Z6039,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R Z298 u86 86),Z3716,(R Z7153 u104 104),(R Z298 u86 86)⟩,⟨Z1265,Z4728,Z1265,Z1265⟩,⟨Z2003,(R Z5491 u106 106),Z2003,Z2003⟩,⟨(R u49 Z2921 49),Z6471,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z3880,(R Z7265 u104 104),(R (R Z508 u76 76) u106 106)⟩,⟨Z1404,(R Z4915 u76 76),Z1404,Z1404⟩,⟨Z2214,Z5716,Z2214,Z2214⟩,⟨Z3113,(R Z6744 u110 110),Z3113,Z3113⟩⟩,⟨⟨(R u15 Z730 15),(R Z4262 u86 86),Z7573,(R u15 Z730 15)⟩,⟨(R u94 (R u88 Z1643 88) 94),(R Z5034 u76 76),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),Z5805,(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨(R u63 Z3268 63),Z6861,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3372,(R Z6894 u104 104),(R u65 Z19 65)⟩,⟨(R u15 Z760 15),Z4316,Z7650,(R u15 Z760 15)⟩,⟨Z1751,(R (R Z5081 u86 86) u106 106),Z1751,Z1751⟩,⟨(R u113 Z2539 113),Z5837,(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3595,Z7045,(R Z189 u76 76)⟩,⟨Z1065,(R Z4564 u106 106),(R (R Z7828 u104 104) u110 110),Z1065⟩,⟨Z1911,(R Z5337 u86 86),Z1911,Z1911⟩,⟨Z2771,Z6163,Z2771,Z2771⟩⟩,⟨⟨Z368,Z3749,Z7182,Z368⟩,⟨(R u94 Z1315 94),(R Z4786 u86 86),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2053,(R Z5569 u106 106),Z2053,Z2053⟩,⟨Z2990,Z6607,Z2990,Z2990⟩⟩,⟨⟨Z580,(R Z4052 u76 76),(R Z7300 u104 104),Z580⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z4970 u76 76),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨Z2257,Z5744,Z2257,Z2257⟩,⟨(R u127 Z3165 127),Z6773,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3434,(R Z6925 u104 104),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4358,(R Z7683 u110 110),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1797,Z5138,Z1797,Z1797⟩,⟨(R u113 Z2575 113),Z5866,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3642,Z7081,(R u65 Z232 65)⟩,⟨(R Z1150 u24 24),Z4612,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z1933,(R Z5373 u86 86),Z1933,Z1933⟩,⟨(R Z2802 u86 86),Z6255,(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R u1 Z420 1),Z3817,Z7218,(R u1 Z420 1)⟩,⟨Z1334,(R Z4861 u106 106),Z1334,Z1334⟩,⟨(R Z2133 u106 106),Z5606,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3019 63),Z6683,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4096 u76 76) u106 106),Z7356,(R u79 Z648 79)⟩,⟨(R u94 Z1529 94),(R Z5000 u76 76),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2340,Z5766,Z2340,Z2340⟩,⟨Z3214,(R Z6811 u104 104),Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3491,(R Z6978 u110 110),(R u65 Z68 65)⟩,⟨(R u20 Z926 20),Z4436,(R Z7752 u104 104),(R u20 Z926 20)⟩,⟨(R u52 Z1826 52),Z5156,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u52 (R u20 Z2654 20) 52),Z5999,(R u52 (R u20 Z2654 20) 52),(R u52 (R u20 Z2654 20) 52)⟩⟩,⟨⟨Z273,Z3689,(R Z7130 u104 104),Z273⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z4672 u106 106),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R (R Z1971 u104 104) u110 110),(R (R Z5398 u86 86) u106 106),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u127 Z2850 127),Z6411,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z472,Z3861,Z7251,Z472⟩,⟨Z1389,Z4889,Z1389,Z1389⟩,⟨Z2150,Z5663,Z2150,Z2150⟩,⟨(R u52 Z3073 52),Z6730,(R u52 Z3073 52),(R u52 Z3073 52)⟩⟩,⟨⟨(R Z697 u30 30),Z4154,Z7451,(R Z697 u30 30)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5020 u76 76),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2368,(R Z5789 u106 106),Z2368,Z2368⟩,⟨(R u127 Z3250 127),Z6843,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3538,Z7014,(R u65 Z127 65)⟩,⟨(R u52 (R u20 Z980 20) 52),Z4506,Z7786,(R u52 (R u20 Z980 20) 52)⟩,⟨(R Z1866 u104 104),(R Z5177 u106 106),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2727 113),Z6071,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3724,Z7158,(R u15 Z309 15)⟩,⟨Z1283,(R Z4738 u76 76),Z1283,Z1283⟩,⟨(R (R Z2025 u104 104) u111 111),Z5534,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u113 Z2946 113),Z6535,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z512,Z3886,Z7270,Z512⟩,⟨(R u20 Z1408 20),(R (R Z4938 u76 76) u86 86),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨Z2223,Z5720,Z2223,Z2223⟩,⟨Z3120,Z6749,Z3120,Z3120⟩⟩,⟨⟨(R u15 Z735 15),(R Z4272 u86 86),Z7595,(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5040 u76 76) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2518 49),Z5815,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3291 127),(R (R Z6865 u104 104) u110 110),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3380,Z6902,(R u65 Z23 65)⟩,⟨(R u15 Z766 15),Z4324,(R Z7660 u104 104),(R u15 Z766 15)⟩,⟨(R Z1760 u106 106),(R Z5086 u86 86),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u52 (R u49 Z2543 49) 52),(R Z5844 u106 106),(R u52 (R u49 Z2543 49) 52),(R u52 (R u49 Z2543 49) 52)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3615,Z7051,(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1074 u86 86),Z4579,Z7836,(R Z1074 u86 86)⟩,⟨Z1920,(R Z5342 u86 86),Z1920,Z1920⟩,⟨Z2777,Z6185,Z2777,Z2777⟩⟩,⟨⟨(R Z378 u24 24),Z3769,Z7187,(R Z378 u24 24)⟩,⟨(R u94 Z1320 94),(R Z4796 u86 86),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2083,Z5575,Z2083,Z2083⟩,⟨Z2998,Z6627,Z2998,Z2998⟩⟩,⟨⟨Z587,(R Z4066 u76 76),Z7331,Z587⟩,⟨(R Z1470 u30 30),(R Z4980 u76 76),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u112 Z2273 112),Z5752,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3182,Z6778,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3451,(R Z6939 u104 104),(R u1 Z40 1)⟩,⟨Z864,Z4370,Z7736,Z864⟩,⟨Z1808,Z5142,Z1808,Z1808⟩,⟨Z2594,Z5883,Z2594,Z2594⟩⟩,⟨⟨Z244,Z3649,(R Z7100 u104 104),Z244⟩,⟨(R u88 Z1156 88),(R Z4624 u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1937,(R Z5379 u86 86),Z1937,Z1937⟩,⟨Z2806,Z6275,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z437 65),Z3827,Z7226,(R u65 Z437 65)⟩,⟨Z1356,Z4866,Z1356,Z1356⟩,⟨Z2138,Z5614,Z2138,Z2138⟩,⟨(R u63 Z3037 63),Z6711,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4114 u76 76),(R Z7381 u104 104),(R u79 Z659 79)⟩,⟨(R u94 Z1536 94),(R (R Z5005 u76 76) u106 106),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z5771 u106 106),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨(R Z3224 u110 110),Z6819,(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩⟩,⟨⟨⟨Z87,Z3498,(R Z6994 u104 104),Z87⟩,⟨Z961,Z4448,Z7758,Z961⟩,⟨Z1831,Z5160,Z1831,Z1831⟩,⟨(R u52 Z2661 52),Z6009,(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨Z284,Z3694,Z7135,Z284⟩,⟨Z1235,Z4692,Z1235,Z1235⟩,⟨(R Z1975 u110 110),(R Z5405 u86 86),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u52 Z2860 52),Z6446,(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨Z482,Z3868,Z7256,Z482⟩,⟨Z1394,Z4897,Z1394,Z1394⟩,⟨Z2154,(R Z5691 u106 106),Z2154,Z2154⟩,⟨(R u52 Z3086 52),Z6735,(R u52 Z3086 52),(R u52 Z3086 52)⟩⟩,⟨⟨Z708,(R Z4164 u106 106),(R Z7472 u104 104),Z708⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5024 u76 76),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2374 u48 48),Z5795,(R Z2374 u48 48),(R Z2374 u48 48)⟩,⟨(R u127 Z3256 127),(R Z6849 u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨Z139,Z3560,(R Z7020 u104 104),Z139⟩,⟨(R u52 (R u20 Z990 20) 52),Z4520,(R Z7801 u104 104),(R u52 (R u20 Z990 20) 52)⟩,⟨Z1871,Z5182,Z1871,Z1871⟩,⟨(R u113 Z2738 113),(R Z6087 u110 110),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3729,(R Z7163 u110 110),(R u79 Z328 79)⟩,⟨Z1288,(R Z4743 u76 76),Z1288,Z1288⟩,⟨Z2031,Z5546,Z2031,Z2031⟩,⟨(R u113 Z2955 113),Z6551,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z519 15),(R Z3986 u86 86),(R (R Z7274 u104 104) u110 110),(R u15 Z519 15)⟩,⟨(R u20 Z1412 20),(R (R Z4943 u76 76) u86 86),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R Z2236 u111 111),(R Z5725 u106 106),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3124,Z6755,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4286 u86 86) u106 106),(R (R Z7614 u104 104) u110 110),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5048 u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2527 113),(R Z5820 u106 106),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3295 127),(R Z6870 u110 110),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3317,Z6877,(R u1 Z5 1)⟩,⟨(R u79 Z748 79),(R Z4302 u86 86),(R Z7629 u110 110),(R u79 Z748 79)⟩,⟨Z1723,(R Z5073 u86 86),Z1723,Z1723⟩,⟨(R u113 Z2532 113),Z5826,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u20 Z158 20),Z3575,(R Z7032 u110 110),(R u20 Z158 20)⟩,⟨Z1032,Z4536,Z7811,Z1032⟩,⟨Z1896,Z5191,Z1896,Z1896⟩,⟨Z2750,Z6131,Z2750,Z2750⟩⟩,⟨⟨(R u79 Z341 79),Z3738,Z7173,(R u79 Z341 79)⟩,⟨Z1298,Z4758,Z1298,Z1298⟩,⟨Z2040,Z5553,Z2040,Z2040⟩,⟨Z2977,(R Z6575 u104 104),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z555 79),Z4012,Z7281,(R u79 Z555 79)⟩,⟨Z1427,(R (R Z4951 u76 76) u86 86),Z1427,Z1427⟩,⟨Z2242,Z5731,Z2242,Z2242⟩,⟨(R u127 Z3151 127),(R Z6760 u110 110),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3399,Z6911,(R u65 Z28 65)⟩,⟨(R u112 (R u79 Z793 79) 112),Z4334,(R Z7671 u104 104),(R u112 (R u79 Z793 79) 112)⟩,⟨Z1770,Z5113,Z1770,Z1770⟩,⟨(R u49 Z2548 49),(R Z5852 u106 106),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3620,Z7062,(R u1 Z201 1)⟩,⟨Z1095,Z4592,(R Z7851 u110 110),Z1095⟩,⟨Z1926,(R Z5363 u86 86),Z1926,Z1926⟩,⟨Z2787,(R Z6207 u104 104),Z2787,Z2787⟩⟩,⟨⟨(R u88 Z391 88),Z3794,(R Z7195 u104 104),(R u88 Z391 88)⟩,⟨(R u94 Z1327 94),Z4836,(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨Z2107,Z5596,Z2107,Z2107⟩,⟨(R Z3012 u106 106),(R Z6647 u104 104),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z618,(R Z4080 u76 76),Z7337,Z618⟩,⟨(R u94 Z1481 94),(R Z4986 u76 76),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2295,Z5758,Z2295,Z2295⟩,⟨(R Z3200 u30 30),(R Z6786 u104 104),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3458,Z6970,(R u1 Z45 1)⟩,⟨(R (R Z913 u84 84) u86 86),Z4404,Z7743,(R (R Z913 u84 84) u86 86)⟩,⟨Z1814,Z5148,Z1814,Z1814⟩,⟨(R u49 Z2610 49),Z5951,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z263,Z3666,Z7110,Z263⟩,⟨Z1181,Z4644,Z1181,Z1181⟩,⟨Z1942,(R Z5384 u86 86),Z1942,Z1942⟩,⟨(R u127 Z2834 127),Z6315,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z449 65),Z3843,Z7232,(R u65 Z449 65)⟩,⟨Z1371,Z4875,Z1371,Z1371⟩,⟨Z2143,(R Z5635 u106 106),Z2143,Z2143⟩,⟨(R u127 Z3056 127),Z6718,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z682,Z4132,Z7422,Z682⟩,⟨(R u94 (R Z1547 u86 86) 94),(R Z5012 u76 76),(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨Z2355,Z5778,Z2355,Z2355⟩,⟨(R u63 Z3238 63),Z6824,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3524,(R Z7002 u104 104),(R u1 Z101 1)⟩,⟨(R Z967 u84 84),Z4472,Z7768,(R Z967 u84 84)⟩,⟨(R u52 Z1838 52),Z5166,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u52 Z2668 52),Z6027,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨Z295,Z3703,Z7150,Z295⟩,⟨Z1260,Z4704,Z1260,Z1260⟩,⟨Z1993,(R Z5417 u86 86),Z1993,Z1993⟩,⟨(R (R Z2906 u104 104) u116 116),Z6463,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z502,Z3877,(R Z7261 u110 110),Z502⟩,⟨Z1401,(R Z4912 u76 76),Z1401,Z1401⟩,⟨Z2204,Z5712,Z2204,Z2204⟩,⟨Z3107,(R Z6741 u104 104),Z3107,Z3107⟩⟩,⟨⟨(R u15 Z726 15),(R Z4254 u86 86),Z7569,(R u15 Z726 15)⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z5030 u76 76),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u112 (R (R (R Z2501 u104 104) u110 110) u111 111) 112),(R Z5801 u106 106),(R u112 (R (R (R Z2501 u104 104) u110 110) u111 111) 112),(R u112 (R (R (R Z2501 u104 104) u110 110) u111 111) 112)⟩,⟨Z3264,Z6855,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3325,Z6884,(R u1 Z14 1)⟩,⟨(R (R u79 Z757 79) u111 111),(R Z4310 u86 86),(R Z7645 u104 104),(R (R u79 Z757 79) u111 111)⟩,⟨Z1736,(R Z5078 u86 86),Z1736,Z1736⟩,⟨(R u113 Z2536 113),Z5831,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨Z174,Z3591,Z7041,Z174⟩,⟨Z1049,Z4556,(R (R Z7819 u104 104) u110 110),Z1049⟩,⟨Z1901,(R Z5332 u86 86),Z1901,Z1901⟩,⟨Z2767,Z6147,Z2767,Z2767⟩⟩,⟨⟨Z349,Z3745,Z7179,Z349⟩,⟨Z1308,Z4762,Z1308,Z1308⟩,⟨Z2049,(R Z5559 u106 106),Z2049,Z2049⟩,⟨Z2986,Z6595,Z2986,Z2986⟩⟩,⟨⟨Z567,Z4040,(R Z7289 u110 110),Z567⟩,⟨(R Z1443 u76 76),(R Z4966 u76 76),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2250,(R Z5737 u106 106),Z2250,Z2250⟩,⟨(R u127 Z3162 127),Z6766,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3420,Z6916,(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4344 u106 106),Z7677,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1788,Z5125,Z1788,Z1788⟩,⟨(R u113 Z2572 113),Z5860,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3637,Z7074,(R u65 Z225 65)⟩,⟨(R (R Z1102 u24 24) u30 30),Z4604,(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z1930,(R Z5370 u86 86),Z1930,Z1930⟩,⟨Z2796,Z6225,Z2796,Z2796⟩⟩,⟨⟨Z406,Z3813,Z7200,Z406⟩,⟨(R u94 Z1331 94),Z4854,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2122,(R Z5601 u106 106),Z2122,Z2122⟩,⟨(R Z3016 u106 106),Z6667,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4090 u76 76),Z7342,(R u79 Z645 79)⟩,⟨Z1492,(R Z4991 u76 76),Z1492,Z1492⟩,⟨Z2319,Z5762,Z2319,Z2319⟩,⟨Z3208,Z6792,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3465,(R Z6975 u104 104),(R u65 Z65 65)⟩,⟨(R u20 Z922 20),Z4424,(R Z7748 u104 104),(R u20 Z922 20)⟩,⟨Z1819,Z5152,Z1819,Z1819⟩,⟨(R u113 Z2635 113),Z5979,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z270,Z3683,(R Z7114 u110 110),Z270⟩,⟨(R u88 Z1228 88),(R Z4656 u106 106),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1957,(R (R Z5390 u86 86) u106 106),Z1957,Z1957⟩,⟨(R u127 Z2846 127),(R Z6335 u110 110),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z459,Z3854,Z7237,Z459⟩,⟨Z1382,(R Z4884 u106 106),Z1382,Z1382⟩,⟨Z2147,Z5650,Z2147,Z2147⟩,⟨(R u127 Z3063 127),Z6725,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z694 u30 30),Z4148,Z7432,(R Z694 u30 30)⟩,⟨(R u94 (R Z1551 u86 86) 94),(R Z5016 u76 76),(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨Z2365,Z5786,Z2365,Z2365⟩,⟨(R u63 Z3247 63),Z6839,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3531,Z7010,(R u65 Z117 65)⟩,⟨(R u52 (R u20 Z974 20) 52),Z4492,(R (R Z7778 u104 104) u110 110),(R u52 (R u20 Z974 20) 52)⟩,⟨Z1853,(R Z5173 u106 106),Z1853,Z1853⟩,⟨(R u49 Z2706 49),Z6043,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z299 u86 86),Z3718,(R (R Z7154 u104 104) u110 110),(R Z299 u86 86)⟩,⟨Z1268,Z4732,Z1268,Z1268⟩,⟨Z2015,(R Z5492 u106 106),Z2015,Z2015⟩,⟨(R u49 Z2932 49),Z6475,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3881,Z7266,(R (R Z509 u76 76) u106 106)⟩,⟨(R u20 Z1405 20),(R Z4918 u76 76),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2217,Z5717,Z2217,Z2217⟩,⟨Z3116,Z6746,Z3116,Z3116⟩⟩,⟨⟨(R u15 Z731 15),(R Z4266 u86 86),Z7576,(R u15 Z731 15)⟩,⟨(R u94 (R u88 Z1646 88) 94),(R Z5035 u76 76),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u49 Z2510 49),Z5806,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3269 63),Z6862,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3373,(R Z6897 u110 110),(R u65 Z20 65)⟩,⟨(R u15 Z761 15),Z4318,Z7651,(R u15 Z761 15)⟩,⟨Z1754,(R Z5082 u86 86),Z1754,Z1754⟩,⟨(R u113 Z2540 113),(R Z5838 u106 106),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3596,(R Z7046 u104 104),(R Z190 u84 84)⟩,⟨(R Z1070 u86 86),Z4568,(R (R Z7829 u104 104) u110 110),(R Z1070 u86 86)⟩,⟨Z1912,(R Z5338 u86 86),Z1912,Z1912⟩,⟨Z2773,Z6166,Z2773,Z2773⟩⟩,⟨⟨(R Z374 u24 24),Z3756,Z7183,(R Z374 u24 24)⟩,⟨Z1316,(R Z4789 u86 86),Z1316,Z1316⟩,⟨(R Z2054 u48 48),(R Z5570 u106 106),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨Z2991,Z6611,Z2991,Z2991⟩⟩,⟨⟨Z581,(R (R Z4058 u76 76) u86 86),Z7320,Z581⟩,⟨Z1447,(R Z4976 u76 76),Z1447,Z1447⟩,⟨Z2258,Z5745,Z2258,Z2258⟩,⟨(R u127 Z3166 127),Z6774,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3436,Z6930,(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4362,(R Z7684 u110 110),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1798,Z5139,Z1798,Z1798⟩,⟨(R u113 Z2576 113),Z5868,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3644,Z7095,(R u65 Z237 65)⟩,⟨(R Z1151 u24 24),Z4616,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z1934,(R Z5374 u86 86),Z1934,Z1934⟩,⟨(R Z2803 u86 86),Z6259,(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨(R u1 Z423 1),Z3820,Z7219,(R u1 Z423 1)⟩,⟨Z1338,Z4862,Z1338,Z1338⟩,⟨(R Z2134 u106 106),Z5607,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3023 63),Z6687,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4098 u76 76),Z7360,(R u79 Z656 79)⟩,⟨(R u94 Z1530 94),(R Z5002 u76 76),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2341,Z5767,Z2341,Z2341⟩,⟨(R u94 Z3216 94),(R Z6814 u110 110),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3493,Z6980,(R u65 Z69 65)⟩,⟨Z937,Z4440,(R Z7753 u104 104),Z937⟩,⟨(R u52 Z1828 52),Z5157,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u52 Z2655 52),(R Z6001 u104 104),(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨Z275,Z3690,Z7131,Z275⟩,⟨(R u88 (R Z1232 u86 86) 88),Z4676,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R (R Z1972 u104 104) u110 110),(R (R Z5400 u86 86) u106 106),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u127 Z2852 127),(R Z6423 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z475,Z3863,Z7252,Z475⟩,⟨Z1390,Z4892,Z1390,Z1390⟩,⟨Z2151,Z5669,Z2151,Z2151⟩,⟨Z3075,Z6731,Z3075,Z3075⟩⟩,⟨⟨Z702,Z4156,(R Z7454 u104 104),Z702⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5021 u76 76),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2369 u48 48),Z5790,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨(R u127 Z3252 127),(R Z6844 u110 110),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3539,Z7015,(R u65 Z128 65)⟩,⟨(R u20 Z984 20),Z4512,(R Z7793 u110 110),(R u20 Z984 20)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5178,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u113 Z2731 113),(R Z6075 u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3725,(R Z7159 u110 110),(R u15 Z315 15)⟩,⟨Z1285,(R Z4740 u76 76),Z1285,Z1285⟩,⟨(R (R Z2027 u104 104) u111 111),Z5540,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u113 Z2947 113),Z6539,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z513 15),Z3915,Z7271,(R u15 Z513 15)⟩,⟨(R u20 Z1409 20),(R (R Z4939 u76 76) u86 86),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2224,Z5722,Z2224,Z2224⟩,⟨(R Z3121 u116 116),Z6751,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4274 u86 86),Z7596,(R u15 Z737 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5042 u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2524 49),Z5816,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3292 127),(R Z6867 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3392,Z6904,(R u65 Z24 65)⟩,⟨(R u79 Z786 79),Z4326,Z7662,(R u79 Z786 79)⟩,⟨Z1761,(R Z5087 u86 86),Z1761,Z1761⟩,⟨(R u52 (R u49 Z2544 49) 52),(R Z5845 u106 106),(R u52 (R u49 Z2544 49) 52),(R u52 (R u49 Z2544 49) 52)⟩⟩,⟨⟨Z194,Z3616,Z7052,Z194⟩,⟨Z1075,Z4580,(R Z7838 u110 110),Z1075⟩,⟨Z1922,(R Z5344 u86 86),Z1922,Z1922⟩,⟨Z2778,Z6186,Z2778,Z2778⟩⟩,⟨⟨(R Z379 u24 24),Z3771,Z7190,(R Z379 u24 24)⟩,⟨(R u94 Z1321 94),(R Z4797 u86 86),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2084,Z5584,Z2084,Z2084⟩,⟨Z3002,(R Z6631 u104 104),Z3002,Z3002⟩⟩,⟨⟨Z588,(R Z4068 u76 76),Z7333,Z588⟩,⟨(R Z1471 u30 30),(R Z4981 u76 76),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u112 Z2274 112),Z5753,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3188,Z6780,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3452,Z6941,(R u1 Z41 1)⟩,⟨(R u20 Z875 20),Z4372,(R Z7737 u110 110),(R u20 Z875 20)⟩,⟨Z1809,Z5143,Z1809,Z1809⟩,⟨(R u52 (R u49 Z2595 49) 52),Z5907,(R u52 (R u49 Z2595 49) 52),(R u52 (R u49 Z2595 49) 52)⟩⟩,⟨⟨Z247,Z3654,Z7101,Z247⟩,⟨(R u88 Z1158 88),Z4626,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1938,(R Z5380 u86 86),Z1938,Z1938⟩,⟨(R u63 Z2814 63),(R Z6279 u110 110),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z440 65),Z3829,Z7228,(R u65 Z440 65)⟩,⟨Z1364,Z4867,Z1364,Z1364⟩,⟨Z2139,Z5615,Z2139,Z2139⟩,⟨(R u127 Z3045 127),Z6713,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4116 u76 76),(R Z7382 u104 104),(R u79 Z660 79)⟩,⟨(R u94 Z1538 94),(R Z5007 u76 76),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z5772 u106 106),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨(R u63 Z3232 63),Z6820,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨Z88,Z3510,Z6995,Z88⟩,⟨Z962,Z4460,(R Z7759 u110 110),Z962⟩,⟨(R u52 Z1832 52),Z5162,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u52 Z2664 52),Z6011,(R u52 Z2664 52),(R u52 Z2664 52)⟩⟩,⟨⟨Z286,Z3696,Z7136,Z286⟩,⟨Z1236,Z4697,Z1236,Z1236⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z5406 u86 86),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u52 Z2871 52),Z6453,(R u52 Z2871 52),(R u52 Z2871 52)⟩⟩,⟨⟨Z483,Z3873,Z7257,Z483⟩,⟨(R u20 Z1396 20),(R (R Z4905 u76 76) u86 86),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2155,Z5708,Z2155,Z2155⟩,⟨(R u52 Z3091 52),Z6736,(R u52 Z3091 52),(R u52 Z3091 52)⟩⟩,⟨⟨(R u94 Z709 94),Z4172,(R Z7473 u104 104),(R u94 Z709 94)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5026 u76 76),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5796 u106 106),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3257 127),Z6850,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨Z141,Z3561,(R Z7021 u104 104),Z141⟩,⟨(R (R u20 Z991 20) u24 24),Z4524,Z7803,(R (R u20 Z991 20) u24 24)⟩,⟨Z1873,Z5184,Z1873,Z1873⟩,⟨(R u113 Z2739 113),Z6095,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3732,Z7166,(R u79 Z331 79)⟩,⟨Z1290,(R (R Z4744 u76 76) u106 106),Z1290,Z1290⟩,⟨Z2033,Z5548,Z2033,Z2033⟩,⟨(R u113 Z2956 113),(R Z6555 u110 110),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z530 15),Z3990,(R Z7276 u104 104),(R u15 Z530 15)⟩,⟨Z1413,(R (R (R Z4945 u76 76) u86 86) u106 106),Z1413,Z1413⟩,⟨(R Z2237 u111 111),Z5726,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u63 Z3127 63),Z6756,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4288 u86 86) u106 106),(R Z7616 u104 104),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5049 u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2528 113),(R Z5821 u106 106),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 (R u112 Z3296 112) 127),Z6872,(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3318,(R Z6879 u110 110),(R u1 Z7 1)⟩,⟨(R u79 Z749 79),(R Z4303 u86 86),Z7632,(R u79 Z749 79)⟩,⟨Z1733,(R Z5074 u86 86),Z1733,Z1733⟩,⟨(R u113 Z2533 113),Z5827,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨Z159,Z3577,(R Z7033 u110 110),Z159⟩,⟨Z1044,Z4544,(R Z7813 u110 110),Z1044⟩,⟨Z1897,(R Z5324 u86 86),Z1897,Z1897⟩,⟨Z2753,Z6135,Z2753,Z2753⟩⟩,⟨⟨(R u79 Z343 79),Z3739,Z7175,(R u79 Z343 79)⟩,⟨Z1302,Z4759,Z1302,Z1302⟩,⟨Z2042,Z5556,Z2042,Z2042⟩,⟨Z2978,Z6579,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z556 79),Z4016,Z7282,(R u79 Z556 79)⟩,⟨Z1433,(R Z4956 u76 76),Z1433,Z1433⟩,⟨Z2244,(R Z5733 u106 106),Z2244,Z2244⟩,⟨(R u127 Z3152 127),Z6762,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3412,Z6912,(R u65 Z29 65)⟩,⟨(R u112 (R u79 Z794 79) 112),Z4336,(R Z7672 u104 104),(R u112 (R u79 Z794 79) 112)⟩,⟨Z1774,Z5116,Z1774,Z1774⟩,⟨(R u49 Z2549 49),Z5854,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3632,Z7067,(R u1 Z206 1)⟩,⟨(R (R Z1097 u24 24) u30 30),(R Z4593 u106 106),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z1927,(R Z5364 u86 86),Z1927,Z1927⟩,⟨Z2790,Z6211,Z2790,Z2790⟩⟩,⟨⟨(R u88 Z393 88),Z3799,Z7196,(R u88 Z393 88)⟩,⟨Z1328,Z4840,Z1328,Z1328⟩,⟨Z2108,Z5598,Z2108,Z2108⟩,⟨Z3013,(R Z6651 u104 104),Z3013,Z3013⟩⟩,⟨⟨(R u15 Z621 15),(R Z4084 u76 76),Z7338,(R u15 Z621 15)⟩,⟨(R u94 Z1482 94),(R Z4988 u76 76),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2300,Z5759,Z2300,Z2300⟩,⟨(R Z3201 u30 30),Z6787,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3460,Z6972,(R u65 Z62 65)⟩,⟨(R Z914 u84 84),Z4412,(R Z7744 u110 110),(R Z914 u84 84)⟩,⟨Z1815,Z5149,Z1815,Z1815⟩,⟨(R u113 Z2632 113),Z5955,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z267,Z3668,(R Z7111 u104 104),Z267⟩,⟨(R u88 Z1216 88),Z4648,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z1943,(R Z5385 u86 86),Z1943,Z1943⟩,⟨(R u127 Z2837 127),(R Z6323 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z450 65),Z3847,Z7233,(R u65 Z450 65)⟩,⟨Z1375,(R Z4876 u106 106),Z1375,Z1375⟩,⟨Z2144,(R Z5637 u106 106),Z2144,Z2144⟩,⟨(R u127 Z3057 127),Z6719,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z689,Z4136,Z7424,Z689⟩,⟨(R u94 (R Z1548 u86 86) 94),(R Z5013 u76 76),(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,⟨Z2356,Z5780,Z2356,Z2356⟩,⟨(R u63 Z3239 63),(R Z6825 u110 110),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3525,(R Z7005 u110 110),(R u1 Z104 1)⟩,⟨Z969,Z4480,(R Z7769 u104 104),Z969⟩,⟨Z1840,Z5169,Z1840,Z1840⟩,⟨Z2700,Z6031,Z2700,Z2700⟩⟩,⟨⟨(R Z296 u86 86),Z3704,Z7151,(R Z296 u86 86)⟩,⟨Z1262,Z4708,Z1262,Z1262⟩,⟨Z2001,Z5464,Z2001,Z2001⟩,⟨Z2912,(R Z6465 u104 104),Z2912,Z2912⟩⟩,⟨⟨(R Z506 u76 76),Z3878,Z7263,(R Z506 u76 76)⟩,⟨(R u20 Z1402 20),(R Z4913 u76 76),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2211,Z5714,Z2211,Z2211⟩,⟨Z3109,Z6742,Z3109,Z3109⟩⟩,⟨⟨(R u15 Z727 15),(R Z4258 u86 86),Z7570,(R u15 Z727 15)⟩,⟨(R Z1629 u30 30),(R Z5031 u76 76),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u112 (R (R (R Z2502 u104 104) u110 110) u111 111) 112),Z5802,(R u112 (R (R (R Z2502 u104 104) u110 110) u111 111) 112),(R u112 (R (R (R Z2502 u104 104) u110 110) u111 111) 112)⟩,⟨(R u63 Z3265 63),(R Z6856 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3326,Z6889,(R u1 Z15 1)⟩,⟨Z758,(R Z4312 u86 86),Z7646,Z758⟩,⟨Z1737,(R Z5079 u86 86),Z1737,Z1737⟩,⟨(R u113 Z2537 113),Z5835,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z180,Z3593,Z7043,Z180⟩,⟨Z1063,Z4560,(R Z7821 u104 104),Z1063⟩,⟨Z1905,(R (R Z5333 u86 86) u106 106),Z1905,Z1905⟩,⟨Z2768,Z6151,Z2768,Z2768⟩⟩,⟨⟨Z353,Z3746,Z7180,Z353⟩,⟨(R Z1311 u30 30),Z4763,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2051 u48 48),Z5560,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨Z2988,Z6599,Z2988,Z2988⟩⟩,⟨⟨Z577,Z4044,Z7292,Z577⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z4968 u76 76),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2251,Z5738,Z2251,Z2251⟩,⟨(R u127 Z3163 127),Z6767,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3432,Z6920,(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4346,(R Z7678 u110 110),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1789,Z5126,Z1789,Z1789⟩,⟨(R u113 Z2573 113),Z5861,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3639,(R Z7075 u104 104),(R u65 Z226 65)⟩,⟨Z1129,Z4609,Z1129,Z1129⟩,⟨Z1931,(R Z5371 u86 86),Z1931,Z1931⟩,⟨Z2800,Z6227,Z2800,Z2800⟩⟩,⟨⟨(R u1 Z414 1),Z3814,Z7215,(R u1 Z414 1)⟩,⟨(R u94 Z1332 94),Z4857,(R u94 Z1332 94),(R u94 Z1332 94)⟩,⟨(R Z2130 u106 106),Z5603,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3017 u106 106),Z6671,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4092 u76 76),Z7354,(R u79 Z646 79)⟩,⟨Z1499,(R Z4992 u76 76),Z1499,Z1499⟩,⟨Z2338,Z5763,Z2338,Z2338⟩,⟨(R u94 Z3210 94),Z6808,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3467,Z6976,(R u65 Z66 65)⟩,⟨(R u20 Z924 20),Z4428,(R Z7749 u104 104),(R u20 Z924 20)⟩,⟨(R u52 Z1821 52),Z5154,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u113 Z2636 113),Z5991,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z271,Z3684,Z7116,Z271⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z4664 u106 106),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z1960,(R Z5394 u86 86),Z1960,Z1960⟩,⟨(R u127 Z2847 127),Z6343,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z460,Z3859,Z7248,Z460⟩,⟨Z1387,(R Z4887 u106 106),Z1387,Z1387⟩,⟨Z2148,Z5652,Z2148,Z2148⟩,⟨Z3068,(R Z6727 u110 110),Z3068,Z3068⟩⟩,⟨⟨(R Z695 u30 30),Z4149,Z7433,(R Z695 u30 30)⟩,⟨(R u94 (R Z1552 u86 86) 94),(R Z5018 u76 76),(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,⟨Z2366,Z5787,Z2366,Z2366⟩,⟨(R u127 Z3248 127),(R Z6841 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3533,Z7011,(R u65 Z118 65)⟩,⟨(R u20 Z978 20),Z4496,(R Z7781 u104 104),(R u20 Z978 20)⟩,⟨Z1859,(R Z5175 u106 106),Z1859,Z1859⟩,⟨(R u49 Z2707 49),Z6063,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z300,Z3719,(R Z7156 u104 104),Z300⟩,⟨Z1273,(R Z4733 u76 76),Z1273,Z1273⟩,⟨Z2016,Z5510,Z2016,Z2016⟩,⟨(R u113 Z2940 113),Z6487,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z510 u106 106),Z3882,Z7267,(R Z510 u106 106)⟩,⟨Z1406,(R Z4919 u76 76),Z1406,Z1406⟩,⟨Z2218,(R Z5718 u106 106),Z2218,Z2218⟩,⟨(R Z3118 u116 116),Z6747,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4268 u86 86),Z7577,(R u15 Z732 15)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R (R Z5037 u76 76) u106 106),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u49 Z2511 49),Z5809,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3271 63),(R Z6863 u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3375,Z6900,(R u65 Z21 65)⟩,⟨(R u15 Z763 15),Z4320,(R Z7653 u104 104),(R u15 Z763 15)⟩,⟨Z1757,(R Z5083 u86 86),Z1757,Z1757⟩,⟨Z2541,(R Z5840 u106 106),Z2541,Z2541⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3613,Z7047,(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1071 u86 86),Z4572,(R Z7832 u104 104),(R Z1071 u86 86)⟩,⟨Z1918,(R Z5339 u86 86),Z1918,Z1918⟩,⟨Z2774,Z6167,Z2774,Z2774⟩⟩,⟨⟨(R Z376 u24 24),Z3763,(R Z7184 u110 110),(R Z376 u24 24)⟩,⟨Z1317,(R Z4791 u86 86),Z1317,Z1317⟩,⟨(R Z2055 u48 48),(R Z5571 u106 106),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z2992,(R Z6615 u110 110),Z2992,Z2992⟩⟩,⟨⟨Z585,(R (R Z4060 u76 76) u86 86),Z7322,Z585⟩,⟨(R Z1468 u30 30),(R Z4977 u76 76),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨Z2262,Z5750,Z2262,Z2262⟩,⟨Z3175,(R Z6775 u110 110),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3437,Z6934,(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4366,Z7687,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1799,Z5140,Z1799,Z1799⟩,⟨(R u113 Z2577 113),Z5872,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3645,Z7097,(R u65 Z238 65)⟩,⟨(R Z1153 u24 24),Z4620,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1935,(R (R Z5375 u86 86) u106 106),Z1935,Z1935⟩,⟨(R Z2804 u86 86),(R Z6267 u104 104),(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R u1 Z426 1),Z3823,(R Z7220 u104 104),(R u1 Z426 1)⟩,⟨Z1341,Z4863,Z1341,Z1341⟩,⟨Z2135,Z5611,Z2135,Z2135⟩,⟨(R u63 Z3024 63),(R Z6695 u110 110),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4100 u76 76),Z7361,(R u79 Z657 79)⟩,⟨(R u94 Z1532 94),(R Z5003 u76 76),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z5768 u106 106),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨(R u94 Z3218 94),Z6816,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3495,Z6981,(R u65 Z70 65)⟩,⟨Z943,(R Z4442 u106 106),Z7754,Z943⟩,⟨Z1829,(R Z5158 u106 106),Z1829,Z1829⟩,⟨(R u52 (R u20 Z2656 20) 52),(R Z6003 u104 104),(R u52 (R u20 Z2656 20) 52),(R u52 (R u20 Z2656 20) 52)⟩⟩,⟨⟨Z277,Z3691,Z7132,Z277⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4684,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z1973 u104 104),(R (R Z5401 u86 86) u106 106),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2855,Z6431,Z2855,Z2855⟩⟩,⟨⟨Z478,Z3864,(R Z7253 u110 110),Z478⟩,⟨Z1392,Z4893,Z1392,Z1392⟩,⟨Z2152,Z5674,Z2152,Z2152⟩,⟨(R u52 Z3082 52),Z6732,(R u52 Z3082 52),(R u52 Z3082 52)⟩⟩,⟨⟨(R u94 Z703 94),Z4158,Z7467,(R u94 Z703 94)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5022 u76 76) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2370 u48 48),Z5793,(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨(R u127 Z3253 127),Z6846,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3553,(R Z7016 u104 104),(R u65 Z129 65)⟩,⟨(R u52 (R u20 Z985 20) 52),Z4516,(R Z7797 u104 104),(R u52 (R u20 Z985 20) 52)⟩,⟨(R (R Z1869 u104 104) u116 116),Z5180,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u113 Z2732 113),Z6079,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3726,Z7161,(R u15 Z318 15)⟩,⟨Z1286,(R Z4741 u76 76),Z1286,Z1286⟩,⟨(R (R Z2028 u104 104) u111 111),Z5542,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u113 Z2952 113),(R Z6543 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z517 15),(R Z3976 u76 76),(R Z7272 u104 104),(R u15 Z517 15)⟩,⟨Z1410,(R (R Z4941 u76 76) u86 86),Z1410,Z1410⟩,⟨Z2229,Z5723,Z2229,Z2229⟩,⟨(R Z3122 u116 116),Z6752,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u15 Z738 15),(R Z4276 u86 86),Z7604,(R u15 Z738 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5044 u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2525 113),(R Z5817 u106 106),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 (R u112 Z3293 112) 127),(R Z6868 u104 104),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3394,Z6905,(R u65 Z25 65)⟩,⟨(R u79 Z787 79),Z4328,Z7665,(R u79 Z787 79)⟩,⟨(R Z1762 u106 106),Z5093,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u52 (R u49 Z2545 49) 52),(R Z5846 u106 106),(R u52 (R u49 Z2545 49) 52),(R u52 (R u49 Z2545 49) 52)⟩⟩,⟨⟨(R u1 Z195 1),Z3617,Z7056,(R u1 Z195 1)⟩,⟨Z1082,Z4584,(R Z7839 u110 110),Z1082⟩,⟨Z1923,(R Z5349 u86 86),Z1923,Z1923⟩,⟨Z2779,Z6195,Z2779,Z2779⟩⟩,⟨⟨Z380,Z3773,Z7192,Z380⟩,⟨Z1324,(R Z4798 u86 86),Z1324,Z1324⟩,⟨Z2099,Z5585,Z2099,Z2099⟩,⟨Z3004,(R Z6635 u104 104),Z3004,Z3004⟩⟩,⟨⟨Z589,(R Z4070 u76 76),Z7334,Z589⟩,⟨(R u94 Z1478 94),(R Z4982 u76 76),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2276,(R Z5754 u106 106),Z2276,Z2276⟩,⟨Z3194,Z6781,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3454,Z6959,(R u1 Z42 1)⟩,⟨Z889,Z4384,Z7740,Z889⟩,⟨Z1810,Z5145,Z1810,Z1810⟩,⟨(R u52 (R u49 Z2596 49) 52),Z5915,(R u52 (R u49 Z2596 49) 52),(R u52 (R u49 Z2596 49) 52)⟩⟩,⟨⟨Z256,Z3661,Z7106,Z256⟩,⟨(R u88 Z1159 88),Z4628,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z1939,(R Z5381 u86 86),Z1939,Z1939⟩,⟨(R u63 Z2815 63),Z6287,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z441 65),Z3830,Z7229,(R u65 Z441 65)⟩,⟨Z1366,Z4868,Z1366,Z1366⟩,⟨Z2140,(R Z5618 u106 106),Z2140,Z2140⟩,⟨(R u127 Z3049 127),Z6714,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z669,(R Z4120 u76 76),Z7387,Z669⟩,⟨(R u94 Z1539 94),(R Z5009 u76 76),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R Z2347 u111 111),(R Z5773 u106 106),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u63 Z3233 63),Z6821,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3512,Z6996,(R u1 Z89 1)⟩,⟨(R Z964 u84 84),Z4462,Z7762,(R Z964 u84 84)⟩,⟨(R u52 Z1834 52),Z5163,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u52 (R u20 Z2665 20) 52),(R Z6013 u110 110),(R u52 (R u20 Z2665 20) 52),(R u52 (R u20 Z2665 20) 52)⟩⟩,⟨⟨Z288,Z3697,Z7139,Z288⟩,⟨Z1248,Z4699,Z1248,Z1248⟩,⟨Z1977,(R Z5409 u86 86),Z1977,Z1977⟩,⟨(R Z2883 u24 24),Z6455,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z484,Z3874,(R Z7258 u104 104),Z484⟩,⟨Z1397,(R Z4908 u76 76),Z1397,Z1397⟩,⟨Z2156,Z5709,Z2156,Z2156⟩,⟨Z3094,Z6738,Z3094,Z3094⟩⟩,⟨⟨(R u94 Z711 94),Z4180,Z7481,(R u94 Z711 94)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5027 u76 76),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5797 u106 106),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3259 127),Z6851,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨Z146,Z3564,(R Z7023 u110 110),Z146⟩,⟨Z1023,(R Z4528 u106 106),(R Z7804 u110 110),Z1023⟩,⟨Z1892,Z5185,Z1892,Z1892⟩,⟨(R u113 Z2743 113),Z6099,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3733,(R Z7168 u110 110),(R u79 Z334 79)⟩,⟨Z1291,(R Z4749 u76 76),Z1291,Z1291⟩,⟨Z2034,Z5549,Z2034,Z2034⟩,⟨(R u113 Z2958 113),Z6563,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z531 15),Z3996,(R Z7277 u104 104),(R u15 Z531 15)⟩,⟨(R u20 Z1414 20),(R (R Z4947 u76 76) u86 86),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R Z2238 u111 111),Z5727,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u63 Z3128 63),(R Z6757 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4290 u86 86),(R Z7617 u104 104),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5054 u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2529 113),(R Z5822 u106 106),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3297 127),Z6873,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38040 ok38040)
