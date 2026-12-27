import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s35261 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326211) (lf 7748371182666264117268) (lf 57349)) (node (lf 2214797329) (lf 107214866432044) (lf 8560199085085080240196) (lf 2214797329)) (node (lf 35738221912093) (lf 927827290380107804) (lf 35738221912093) (lf 35738221912093)) (node (lf 16443580645) (lf 9150666030031676768320) (lf 16443580645) (lf 16443580645))) (node (node (lf 9740061028098481635332) (lf 3350935) (lf 7305658340891777351716) (lf 9740061028098481635332)) (node (lf 57727112241161) (lf 981884785264377910) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595131529) (lf 136347495268392) (lf 128106595131529) (lf 128106595131529)) (node (lf 110016824881924623630630956) (lf 860285395295158292) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10403094675) (lf 3375481) (lf 6789203551122010554406) (lf 10403094675)) (node (lf 8929043885775664726162) (lf 1117015865977405536) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16443400341) (lf 1080962874132037676) (lf 16443400341) (lf 16443400341)) (node (lf 139104664461493) (lf 120952655151164) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 101715094446217) (lf 878307490654584856) (lf 7748515314347014651954) (lf 101715094446217)) (node (lf 31339772813353) (lf 702645107706527768) (lf 31339772813353) (lf 31339772813353)) (node (lf 68725987057755) (lf 9150422829054728552500) (lf 68725987057755) (lf 68725987057755)) (node (lf 68726792364093) (lf 738665112927502344) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1335431) (lf 3473689) (lf 8117333085738890510356) (lf 1335431)) (node (lf 303139) (lf 131948912074796) (lf 990907373990936658) (lf 303139)) (node (lf 1564855) (lf 6715425576528734748700) (lf 1564855) (lf 1564855)) (node (lf 16040911047) (lf 1080987069293920352) (lf 16040911047) (lf 16040911047))) (node (node (lf 5033517067) (lf 3260743) (lf 801730897652367396) (lf 5033517067)) (node (lf 1053944579064422562) (lf 1008908582051905594) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 893003) (lf 109963377033256) (lf 893003) (lf 893003)) (node (lf 8855513644349823500462) (lf 105014366797860) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10182836929063844724740) (lf 3408255) (lf 882796793678037030) (lf 10182836929063844724740)) (node (lf 64325524332597) (lf 900805697044971536) (lf 64325524332597) (lf 64325524332597)) (node (lf 14430134471) (lf 1116994970222805036) (lf 14430134471) (lf 14430134471)) (node (lf 16577781943) (lf 122608700719172) (lf 16577781943) (lf 16577781943))) (node (node (lf 12550643867) (lf 783715955829489692) (lf 945857082320977976) (lf 12550643867)) (node (lf 66524816023593) (lf 810731499300421656) (lf 66524816023593) (lf 66524816023593)) (node (lf 15101304989) (lf 8265123228703135580212) (lf 15101304989) (lf 15101304989)) (node (lf 1007735) (lf 8117333079141820743688) (lf 1007735) (lf 1007735)))) (node (node (node (lf 10000343173) (lf 3260709) (lf 9002839851673342902292) (lf 10000343173)) (node (lf 88255274378863047984037892) (lf 981891932828155950) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1614019) (lf 9297996768450533867548) (lf 1614019) (lf 1614019)) (node (lf 13282196222757368004648) (lf 9150593984532266614870) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 10470162564) (lf 3318163) (lf 891802890870947876) (lf 10470162564)) (node (lf 11745452199) (lf 113263120769102) (lf 11745452199) (lf 11745452199)) (node (lf 1071978770998050958) (lf 113263120072744) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16846332147) (lf 990896932522786854) (lf 16846332147) (lf 16846332147))) (node (node (lf 12147925125) (lf 878297594512916496) (lf 8560118005998136262698) (lf 12147925125)) (node (lf 101716973625493) (lf 1008885487811002384) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711868569) (lf 1008919572671741996) (lf 16711868569) (lf 16711868569)) (node (lf 141303956283577) (lf 115461539594322) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10537361557) (lf 1080971123422527516) (lf 8560235107285029503032) (lf 10537361557)) (node (lf 1116994424628740248) (lf 900819991233216536) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 15101304993) (lf 927851486615552054) (lf 15101304993) (lf 15101304993)) (node (lf 2023615) (lf 891787497708158984) (lf 2023615) (lf 2023615)))) (node (node (node (lf 11208302727) (lf 3162419) (lf 8560199058696801173524) (lf 11208302727)) (node (lf 56628540203047) (lf 981883685752750132) (lf 56628540203047) (lf 56628540203047)) (node (lf 118210990497927) (lf 8265123215508996046876) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315742795) (lf 860280996443275272) (lf 7315742795) (lf 7315742795))) (node (node (lf 7600842263877932630150) (lf 3342697) (lf 909817291930681380) (lf 7600842263877932630150)) (node (lf 1466419) (lf 1080977171206242382) (lf 1466419) (lf 1466419)) (node (lf 50033618214931) (lf 1135030259721961512) (lf 50033618214931) (lf 50033618214931)) (node (lf 13724918087124272316468) (lf 990896933328093234) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 7896026202252887867526) (lf 1134996725959720976) (lf 909820590465564714) (lf 7896026202252887867526)) (node (lf 101717107957911) (lf 927851484065415184) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825608357357961242) (lf 6862999539014284247086) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599019) (lf 6567707497755597504520) (lf 16980599019) (lf 16980599019))) (node (node (lf 1319067) (lf 119857706909736) (lf 108858899480636) (lf 1319067)) (node (lf 1126004372998078618) (lf 981894680130830360) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1925315) (lf 1135017069743407162) (lf 1925315) (lf 1925315)) (node (lf 17249050849) (lf 8117513223126915891208) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 155655) (lf 3326217) (lf 9002749779680795328532) (lf 155655)) (node (lf 6509830161) (lf 13423108140) (lf 1044942872938086468) (lf 6509830161)) (node (lf 68723570810925) (lf 1116978477548240924) (lf 68723570810925) (lf 68723570810925)) (node (lf 16443547813) (lf 1008919579651211342) (lf 16443547813) (lf 16443547813))) (node (node (lf 110510650499207) (lf 3473729) (lf 9002758795676143108132) (lf 110510650499207)) (node (lf 57728185999369) (lf 1080971125167358006) (lf 57728185999369) (lf 57728185999369)) (node (lf 6107553867) (lf 1080959575597105192) (lf 6107553867) (lf 6107553867)) (node (lf 7449960495) (lf 81370236289044) (lf 7449960495) (lf 7449960495))) (node (node (lf 12013756563) (lf 3473785) (lf 7231952430489609371686) (lf 12013756563)) (node (lf 33538930286643) (lf 1135039058432458864) (lf 33538930286643) (lf 33538930286643)) (node (lf 2007237) (lf 864791188308672556) (lf 2007237) (lf 2007237)) (node (lf 2023543) (lf 7248535612) (lf 2023543) (lf 2023543))) (node (node (lf 10805780617) (lf 963859940656201752) (lf 9002902918560800620594) (lf 10805780617)) (node (lf 35737953558553) (lf 9150287705672744402968) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725718605853) (lf 9150449850652492824628) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672121417788) (lf 6789149491433807593480) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1597579) (lf 3391773) (lf 801722101559345172) (lf 1597579)) (node (lf 1351843) (lf 138549404860460) (lf 9003056064037875679324) (lf 1351843)) (node (lf 11806492703664705601592) (lf 8043591149838238384156) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15503777959) (lf 1135039060915486832) (lf 15503777959) (lf 15503777959))) (node (node (lf 1663115) (lf 3293521) (lf 801730900873592868) (lf 1663115)) (node (lf 33538124898341) (lf 1135009371618508858) (lf 33538124898341) (lf 33538124898341)) (node (lf 761925) (lf 1116992771199516712) (lf 761925) (lf 761925)) (node (lf 8657969257) (lf 990882084351082532) (lf 8657969257) (lf 8657969257))) (node (node (lf 99516071190675) (lf 107212852977692) (lf 8560199068592405823526) (lf 99516071190675)) (node (lf 33538661720085) (lf 864770297587630096) (lf 33538661720085) (lf 33538661720085)) (node (lf 118211661586583) (lf 963875879145439276) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528440393833) (lf 1044943972181205062) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14698111115) (lf 878301993364799516) (lf 1098979471933276216) (lf 14698111115)) (node (lf 101717107974297) (lf 109961363685400) (lf 101717107974297) (lf 101717107974297)) (node (lf 1826911) (lf 9150593965840568942644) (lf 1826911) (lf 1826911)) (node (lf 909407) (lf 801715504489578504) (lf 909407) (lf 909407)))) (node (node (node (lf 1351813) (lf 3260711) (lf 945837291111677972) (lf 1351813)) (node (lf 98967120789636) (lf 1080971124630487086) (lf 98967120789636) (lf 98967120789636)) (node (lf 1459221259480481796) (lf 8855301932278463594524) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 136905372803301) (lf 9298276025712291807322) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5301723147) (lf 3473761) (lf 1044925280483246116) (lf 5301723147)) (node (lf 16040452263) (lf 123158725419104) (lf 16040452263) (lf 16040452263)) (node (lf 925775) (lf 131954818023464) (lf 925775) (lf 925775)) (node (lf 16846315731) (lf 1098983323579875366) (lf 16846315731) (lf 16846315731))) (node (node (lf 3691192343) (lf 878301992559493136) (lf 909820588183748650) (lf 3691192343)) (node (lf 828761849185206420) (lf 900818891184701456) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 2040009) (lf 1008923970718318636) (lf 2040009) (lf 2040009)) (node (lf 17249018089) (lf 120953527591004) (lf 17249018089) (lf 17249018089))) (node (node (lf 14832345237) (lf 1135014318951071772) (lf 9003002001051137835064) (lf 14832345237)) (node (lf 33539064487979) (lf 9150404799263056248856) (lf 33539064487979) (lf 33539064487979)) (node (lf 942187) (lf 1135017069474971702) (lf 942187) (lf 942187)) (node (lf 8658067577) (lf 74774038937608) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 11208417415) (lf 3326259) (lf 945837292856688660) (lf 11208417415)) (node (lf 100617059360903) (lf 1080962877555081268) (lf 100617059360903) (lf 100617059360903)) (node (lf 7896134315035445444742) (lf 9298275991627431346204) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040943819) (lf 882810539452432392) (lf 16040943819) (lf 16040943819))) (node (node (lf 1187983) (lf 3211631) (lf 8560280132286187012132) (lf 1187983)) (node (lf 32439150206995) (lf 981902379597906006) (lf 32439150206995) (lf 32439150206995)) (node (lf 14698602707) (lf 837765192095219756) (lf 14698602707) (lf 14698602707)) (node (lf 16712114419) (lf 882810542673657912) (lf 16712114419) (lf 16712114419))) (node (node (lf 31338296188949) (lf 89620398538776) (lf 828760191998033970) (lf 31338296188949)) (node (lf 135802102669463) (lf 1117002668415320080) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510733373595) (lf 1008916279371497518) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846315707) (lf 8117233999950018412552) (lf 16846315707) (lf 16846315707))) (node (node (lf 1269911) (lf 131952334995496) (lf 1098989367538040892) (lf 1269911)) (node (lf 35738222026797) (lf 1135017067461705752) (lf 35738222026797) (lf 35738222026797)) (node (lf 8929278100447367282850) (lf 981894682815184960) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249018049) (lf 990866692060708872) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178773) (lf 7231871355800711905300) (lf 77978150488493595035746308)) (node (lf 12953329821) (lf 117658683621420) (lf 990900776921169990) (lf 12953329821)) (node (lf 95509714816837451367415836) (lf 864776894657429532) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 7986815079) (lf 981902379933450326) (lf 7986815079) (lf 7986815079))) (node (node (lf 7379382255801213173892) (lf 3178821) (lf 7305676355290286866468) (lf 7379382255801213173892)) (node (lf 58827026571307) (lf 864793393975787578) (lf 58827026571307) (lf 58827026571307)) (node (lf 129207314800843) (lf 109963242799144) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194343) (lf 990896931314827284) (lf 16175194343) (lf 16175194343))) (node (node (lf 1220629) (lf 3219847) (lf 9002839861568947552294) (lf 1220629)) (node (lf 33538661834789) (lf 6641512492847125954576) (lf 33538661834789) (lf 33538661834789)) (node (lf 14832672917) (lf 1008906378532012076) (lf 14832672917) (lf 14832672917)) (node (lf 8121147447) (lf 1004413780731969604) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269787) (lf 1008913529116033048) (lf 990889781804892210) (lf 1269787)) (node (lf 66524279136281) (lf 819738698689347608) (lf 66524279136281) (lf 66524279136281)) (node (lf 8389369885) (lf 981894682009878580) (lf 8389369885) (lf 8389369885)) (node (lf 140754468946164) (lf 8560036922513145774088) (lf 140754468946164) (lf 140754468946164)))) (node (node (node (lf 1089541) (lf 3522845) (lf 8560090972305744085012) (lf 1089541)) (node (lf 1351717) (lf 878300895061114926) (lf 1351717) (lf 1351717)) (node (lf 12953526433) (lf 9297969746852769595420) (lf 12953526433) (lf 12953526433)) (node (lf 62129454243881) (lf 8855446074954330406990) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 13624500363) (lf 3293523) (lf 7305739405685070168100) (lf 13624500363)) (node (lf 1351139265865949226) (lf 927847087293972544) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 1695823) (lf 1080966172666970152) (lf 1695823) (lf 1695823)) (node (lf 140753663541480) (lf 1098983323445657636) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 12147925139) (lf 13423370275) (lf 1044926380263669798) (lf 12147925139)) (node (lf 93091568025198314593337364) (lf 1080943082922639376) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761481) (lf 1135012667535654956) (lf 1761481) (lf 1761481)) (node (lf 13872496543863466164280) (lf 1044946171204460618) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 33537051025429) (lf 109964250284060) (lf 8560172056890246201400) (lf 33537051025429)) (node (lf 136901614297241) (lf 1116976278525018136) (lf 136901614297241) (lf 136901614297241)) (node (lf 778319) (lf 9298276004821570879540) (lf 778319) (lf 778319)) (node (lf 2105583) (lf 828737102253850632) (lf 2105583) (lf 2105583)))) (node (node (node (lf 13221798021) (lf 3326251) (lf 1098959680723976212) (lf 13221798021)) (node (lf 1026919682161262724) (lf 1135014320159031342) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12027736550504854511682) (lf 963880281889751068) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 9150666052579048063176) (lf 105012488036360) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 9731956871) (lf 3162467) (lf 8117450188125295378468) (lf 9731956871)) (node (lf 16174669969) (lf 131954818703472) (lf 16174669969) (lf 16174669969)) (node (lf 7583948817) (lf 1080977167783411752) (lf 7583948817) (lf 7583948817)) (node (lf 2007157) (lf 990896932791222314) (lf 2007157) (lf 2007157))) (node (node (lf 10268893319) (lf 109962102702096) (lf 1098971775351881770) (lf 10268893319)) (node (lf 1098977826827436180) (lf 9150395787665754980368) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101141145) (lf 1117012562409111596) (lf 15101141145) (lf 15101141145)) (node (lf 9445854497302812360888) (lf 127556167499880) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 778273) (lf 98966985670696) (lf 891820483057057852) (lf 778273)) (node (lf 94905178124558541550665754) (lf 9297996766251510611992) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990885) (lf 900825491073138746) (lf 1990885) (lf 1990885)) (node (lf 8658034801) (lf 8560172030501967134728) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1122313) (lf 3506487) (lf 1044916484659019796) (lf 1122313)) (node (lf 1035923583015338118) (lf 1135006073083625524) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13490512069) (lf 102258474057768) (lf 13490512069) (lf 13490512069)) (node (lf 15772246187) (lf 990866691188293640) (lf 15772246187) (lf 15772246187))) (node (node (lf 1319057) (lf 3482023) (lf 9003056033251550101540) (lf 1319057)) (node (lf 92487031301390908245950482) (lf 1135024766928781398) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8929206034056095482002) (lf 819754091852234796) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16443662517) (lf 101162318291000) (lf 16443662517) (lf 16443662517))) (node (node (lf 10330428900450345598984) (lf 783715955561054232) (lf 882803388063383602) (lf 10330428900450345598984)) (node (lf 135801968320663) (lf 9150512881256066826256) (lf 135801968320663) (lf 135801968320663)) (node (lf 138003407790235) (lf 7084369478396991160372) (lf 138003407790235) (lf 138003407790235)) (node (lf 9298289549712696230074) (lf 6125057697579801018376) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1237135) (lf 138551552344104) (lf 120953527566396) (lf 1237135)) (node (lf 33539064504349) (lf 9298140881439586730008) (lf 33539064504349) (lf 33539064504349)) (node (lf 7047258181) (lf 1135017070146060352) (lf 7047258181) (lf 7047258181)) (node (lf 9482761497348356702400) (lf 1098953083654602760) (lf 9482761497348356702400) (lf 9482761497348356702400))))) (node (node (node (node (lf 1335429) (lf 3326229) (lf 765693304540315668) (lf 1335429)) (node (lf 12953329809) (lf 123156241842220) (lf 8560280153176907939914) (lf 12953329809)) (node (lf 516151) (lf 1080949679992438812) (lf 516151) (lf 516151)) (node (lf 16040927463) (lf 1008926176720978010) (lf 16040927463) (lf 16040927463))) (node (node (lf 900803498022609028) (lf 3293509) (lf 8560054952304818077732) (lf 900803498022609028)) (node (lf 58827831894059) (lf 963872585778118714) (lf 58827831894059) (lf 58827831894059)) (node (lf 1053962173196812426) (lf 1080962874132037672) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040943791) (lf 81371108990996) (lf 16040943791) (lf 16040943791))) (node (node (lf 29138736029701) (lf 3506557) (lf 91266713354278) (lf 29138736029701)) (node (lf 64324987412517) (lf 8855121781696298680336) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426781003847) (lf 864793387331960876) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712130743) (lf 1044942878508122180) (lf 16712130743) (lf 16712130743))) (node (node (lf 3959644171) (lf 89620666974236) (lf 1098976173398786098) (lf 3959644171)) (node (lf 31339638497305) (lf 1008889885857480728) (lf 31339638497305) (lf 31339638497305)) (node (lf 16980353243) (lf 1135017069340753972) (lf 16980353243) (lf 16980353243)) (node (lf 140754468896988) (lf 765686707470549000) (lf 140754468896988) (lf 140754468896988)))) (node (node (node (lf 2483200005) (lf 3522847) (lf 7231952420594004721684) (lf 2483200005)) (node (lf 29139809902597) (lf 878304193596047406) (lf 29139809902597) (lf 29139809902597)) (node (lf 565315) (lf 900822190524940316) (lf 565315) (lf 565315)) (node (lf 66528037642281) (lf 9298239990318203011150) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 85771571773572) (lf 3490135) (lf 8560118002699601379364) (lf 85771571773572)) (node (lf 61026049810471) (lf 1080969474624847936) (lf 61026049810471) (lf 61026049810471)) (node (lf 43435743043599) (lf 1008911876090232872) (lf 43435743043599) (lf 43435743043599)) (node (lf 7852679219) (lf 105014501015590) (lf 7852679219) (lf 7852679219))) (node (node (lf 12147957909) (lf 878285499884830736) (lf 801734199408476202) (lf 12147957909)) (node (lf 134702591025331) (lf 837748699420786704) (lf 134702591025331) (lf 134702591025331)) (node (lf 16711950551) (lf 123158724870188) (lf 16711950551) (lf 16711950551)) (node (lf 136905775554745) (lf 990907379560972370) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 85837127663781805736280084) (lf 981891931620196380) (lf 891813888537444408) (lf 85837127663781805736280084)) (node (lf 136902151184537) (lf 900818891721572376) (lf 136902151184537) (lf 136902151184537)) (node (lf 1827023) (lf 8265006136212335362102) (lf 1827023) (lf 1827023)) (node (lf 2056431) (lf 8117396129536604045320) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4764803079) (lf 3457325) (lf 882786898073387028) (lf 4764803079)) (node (lf 56628003282983) (lf 878307492533633076) (lf 56628003282983) (lf 56628003282983)) (node (lf 118211393167559) (lf 1117002669220626460) (lf 118211393167559) (lf 118211393167559)) (node (lf 1117024664621465800) (lf 12818677855) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 13892706443) (lf 3342691) (lf 8117459195324550135844) (lf 13892706443)) (node (lf 16107552912) (lf 963883580894396494) (lf 16107552912) (lf 16107552912)) (node (lf 7584096273) (lf 1080983764853276712) (lf 7584096273) (lf 7584096273)) (node (lf 68727597867061) (lf 860288695843356722) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14429642899) (lf 1008895936393117712) (lf 8560172049193664806954) (lf 14429642899)) (node (lf 65424633258023) (lf 900825488254566416) (lf 65424633258023) (lf 65424633258023)) (node (lf 1794139) (lf 1117024657037197356) (lf 1794139) (lf 1794139)) (node (lf 8389615707) (lf 134148204101727) (lf 8389615707) (lf 8389615707))) (node (node (lf 516119) (lf 102265520603176) (lf 107759387836476) (lf 516119)) (node (lf 138001260109979) (lf 8855301930079440338968) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990887) (lf 9298023806540972556346) (lf 1990887) (lf 1990887)) (node (lf 8657969217) (lf 891787500258377736) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 22541666230281) (lf 3440955) (lf 6567788577942053109796) (lf 22541666230281)) (node (lf 22542605918217) (lf 109964250497078) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490512009) (lf 117653515894824) (lf 13490512009) (lf 13490512009)) (node (lf 8389533805) (lf 74774039224328) (lf 8389533805) (lf 8389533805))) (node (node (lf 3422724115) (lf 3277173) (lf 7231889380094826070054) (lf 3422724115)) (node (lf 100617462112403) (lf 1135026965952036954) (lf 100617462112403) (lf 100617462112403)) (node (lf 1728661) (lf 927840484519739436) (lf 1728661) (lf 1728661)) (node (lf 16712114405) (lf 115461539381308) (lf 16712114405) (lf 16712114405))) (node (node (lf 10268893321) (lf 819744752580083736) (lf 1044932977064640562) (lf 10268893321)) (node (lf 9076653869361651826838) (lf 8855446040869469945872) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029609626) (lf 900822192135553076) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 70926889558125) (lf 738665109706276872) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 2214830105) (lf 107214463729708) (lf 134148204101692) (lf 2214830105)) (node (lf 68723570860061) (lf 9298275989428408090648) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315693605) (lf 9298140903429819285568) (lf 7315693605) (lf 7315693605)) (node (lf 3219847) (lf 6789140490831622602772) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 155653) (lf 3178761) (lf 8117306064141126238228) (lf 155653)) (node (lf 4362346521) (lf 105557411594275) (lf 909834884116725828) (lf 4362346521)) (node (lf 68723839311917) (lf 981870486713860124) (lf 68723839311917) (lf 68723839311917)) (node (lf 15638241477) (lf 9298276011418640646208) (lf 15638241477) (lf 15638241477))) (node (node (lf 9740061028098951421958) (lf 3375425) (lf 8117315080136474017828) (lf 9740061028098951421958)) (node (lf 31338833158153) (lf 981891933365026870) (lf 31338833158153) (lf 31338833158153)) (node (lf 15638012041) (lf 138546786959400) (lf 15638012041) (lf 15638012041)) (node (lf 1957999) (lf 860288693830090772) (lf 1957999) (lf 1957999))) (node (node (lf 12013707411) (lf 3408249) (lf 801731997163995174) (lf 12013707411)) (node (lf 8929061900174174208146) (lf 1135030262339436640) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1810629) (lf 1116991671687872556) (lf 1810629) (lf 1810629)) (node (lf 16980549813) (lf 127556167467068) (lf 16980549813) (lf 16980549813))) (node (node (lf 10268876937) (lf 109964250251288) (lf 8117450195821876772914) (lf 10268876937)) (node (lf 31339772813337) (lf 7084252369413516525592) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332555816989) (lf 9297996781644673400884) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672658419804) (lf 9002749773083725561864) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1597575) (lf 3490073) (lf 8560054943508725055508) (lf 1597575)) (node (lf 319523) (lf 131954482479148) (lf 1044950569519480914) (lf 319523)) (node (lf 1564847) (lf 6862999529118679597084) (lf 1564847) (lf 1564847)) (node (lf 16040911015) (lf 1117015866312949856) (lf 16040911015) (lf 16040911015))) (node (node (lf 1171595) (lf 3293511) (lf 7231925407792333471780) (lf 1171595)) (node (lf 1053937981793255562) (lf 1080966176089964602) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 6241738821) (lf 927841584031383592) (lf 6241738821) (lf 6241738821)) (node (lf 1974385) (lf 122606552842276) (lf 1974385) (lf 1974385))) (node (node (lf 10182836931262867980292) (lf 3441023) (lf 9002893904764476096550) (lf 10182836931262867980292)) (node (lf 31339638464533) (lf 79167790317584) (lf 31339638464533) (lf 31339638464533)) (node (lf 16577650887) (lf 1135009369000722476) (lf 16577650887) (lf 16577650887)) (node (lf 16577650871) (lf 1098986074036666436) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698127515) (lf 878297595318222876) (lf 990893079265771576) (lf 14698127515)) (node (lf 66524816023577) (lf 819738698689380376) (lf 66524816023577) (lf 66524816023577)) (node (lf 139103322218653) (lf 9150566944242804670516) (lf 139103322218653) (lf 139103322218653)) (node (lf 1007727) (lf 8560054936911655288840) (lf 1007727) (lf 1007727)))) (node (node (node (lf 11074084997) (lf 3309861) (lf 882786895388966932) (lf 11074084997)) (node (lf 88255274414891845003001860) (lf 1008901984982138926) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630403) (lf 900825489059872796) (lf 1630403) (lf 1630403)) (node (lf 136905372803303) (lf 9298167937122211463254) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1171471) (lf 3375457) (lf 909817289648865316) (lf 1171471)) (node (lf 11745452175) (lf 113263121031246) (lf 11745452175) (lf 11745452175)) (node (lf 1071978770998018190) (lf 117661166649384) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16443662515) (lf 1044940128051331110) (lf 16443662515) (lf 16443662515))) (node (node (lf 6641530511650192507012) (lf 810737552788455440) (lf 828755797172748330) (lf 6641530511650192507012)) (node (lf 134702591025317) (lf 1080943082922672144) (lf 134702591025317) (lf 134702591025317)) (node (lf 1843401) (lf 1080977167783411756) (lf 1843401) (lf 1843401)) (node (lf 16712114409) (lf 115455969452114) (lf 16712114409) (lf 16712114409))) (node (node (lf 14832345243) (lf 1116982328255512604) (lf 945857084065988664) (lf 14832345243)) (node (lf 1116998273120780440) (lf 7600878297068635340824) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1153045214564941984) (lf 1008916279908368438) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1958079) (lf 909801896486076424) (lf 1958079) (lf 1958079)))) (node (node (node (lf 13355786375) (lf 3227955) (lf 909808495837659156) (lf 13355786375)) (node (lf 88858040197222780681601030) (lf 981891933230809140) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127008023109831) (lf 9298140883638609985564) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315742763) (lf 860288693024784392) (lf 7315742763) (lf 7315742763))) (node (node (lf 1187857) (lf 3178861) (lf 8117513238520078680100) (lf 1187857)) (node (lf 32439284441139) (lf 1117005968225271886) (lf 32439284441139) (lf 32439284441139)) (node (lf 12470512453668972421186) (lf 1117024657037197352) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 13724936101522781798452) (lf 105015306715186) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1253401) (lf 1135014318145765392) (lf 990885383758381098) (lf 1253401)) (node (lf 135802102669491) (lf 981894679593959440) (lf 135802102669491) (lf 135802102669491)) (node (lf 104576584825608357357895706) (lf 900818893197967406) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599003) (lf 666607515668217864) (lf 16980599003) (lf 16980599003))) (node (node (lf 1319063) (lf 119859854393384) (lf 990902974870536252) (lf 1319063)) (node (lf 1126004372998013082) (lf 1008916277895102488) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1925283) (lf 9298167921729048674362) (lf 1925283) (lf 1925283)) (node (lf 17249050817) (lf 945830695786921992) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 155659) (lf 3440913) (lf 6567788569145960087572) (lf 155659)) (node (lf 6510092321) (lf 13423370284) (lf 9003056050843736145988) (lf 6510092321)) (node (lf 68723570810909) (lf 1134992876326158364) (lf 68723570810909) (lf 68723570810909)) (node (lf 15369543845) (lf 1080977173689270350) (lf 15369543845) (lf 15369543845))) (node (node (lf 84122371432581) (lf 3506497) (lf 6789167521225479897124) (lf 84122371432581)) (node (lf 1400875) (lf 1116999922186387510) (lf 1400875) (lf 1400875)) (node (lf 7181393995) (lf 819754091852234792) (lf 7181393995) (lf 7181393995)) (node (lf 7449731119) (lf 882810540257738772) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161240211) (lf 3506553) (lf 7305739406784581795878) (lf 14161240211)) (node (lf 31339638579237) (lf 1135039060579942512) (lf 31339638579237) (lf 31339638579237)) (node (lf 1613973) (lf 109963377033260) (lf 1613973) (lf 1613973)) (node (lf 8121147507) (lf 891820484734795844) (lf 8121147507) (lf 8121147507))) (node (node (lf 12416458905) (lf 963877532842246168) (lf 909824988512075826) (lf 12416458905)) (node (lf 66524816023607) (lf 9297861658262689251352) (lf 66524816023607) (lf 66524816023607)) (node (lf 8389402717) (lf 9298023803242437673012) (lf 8389402717) (lf 8389402717)) (node (lf 114852675792886373586534460) (lf 747672308961034248) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 1335443) (lf 3440925) (lf 7231925398996240449556) (lf 1335443)) (node (lf 1368227) (lf 138546787147820) (lf 1098999263142969436) (lf 1368227)) (node (lf 96718788228421268288241696) (lf 8264952078723155656732) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9076870068535266164902) (lf 1135043458961997944) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11476787339) (lf 3162451) (lf 9002812838871671652388) (lf 11476787339)) (node (lf 59926403964965) (lf 1135014320964337722) (lf 59926403964965) (lf 59926403964965)) (node (lf 892997) (lf 1135007169977434152) (lf 892997) (lf 892997)) (node (lf 13577380161132323242088) (lf 1044925280483532836) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10268876947) (lf 10939293740) (lf 909818391442309158) (lf 10268876947)) (node (lf 64325524299813) (lf 109960826781712) (lf 64325524299813) (lf 64325524299813)) (node (lf 135804116066455) (lf 1008911876090232876) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528306077753) (lf 108858899685446) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14698373275) (lf 837759151358033948) (lf 7305793459875714990136) (lf 14698373275)) (node (lf 136901614297269) (lf 927825091356885016) (lf 136901614297269) (lf 136901614297269)) (node (lf 794719) (lf 9298167918430513791028) (lf 794719) (lf 794719)) (node (lf 115457138689183988937637950) (lf 7748434226463977652232) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1613957) (lf 3309863) (lf 990873288056471572) (lf 1613957)) (node (lf 125356406513826) (lf 1116988376039227438) (lf 125356406513826) (lf 125356406513826)) (node (lf 15369576645) (lf 9150449837458353291292) (lf 15369576645) (lf 15369576645)) (node (lf 132506789388489) (lf 9150666047623862812768) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 5301723143) (lf 3490145) (lf 90167201726500) (lf 5301723143)) (node (lf 8781505959233624260750) (lf 123158725681248) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 647185) (lf 136352864600104) (lf 647185) (lf 647185)) (node (lf 16846315699) (lf 105014769451050) (lf 16846315699) (lf 16846315699))) (node (node (lf 5838675991) (lf 837759150552727568) (lf 990885382684377130) (lf 5838675991)) (node (lf 1098979476296319140) (lf 7600869285471334072336) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1646745) (lf 1080981565829988396) (lf 1646745) (lf 1646745)) (node (lf 141303956185273) (lf 122610311331932) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 990879889489084564) (lf 10939105320) (lf 1044936275868319800) (lf 990879889489084564)) (node (lf 33539064422427) (lf 9297978751853001097240) (lf 33539064422427) (lf 33539064422427)) (node (lf 106994141370981130044981282) (lf 8265069186607118663734) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067569) (lf 1098953083654209544) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13355901063) (lf 3424565) (lf 8560280123490093989908) (lf 13355901063)) (node (lf 127005875364007) (lf 1080971125033140276) (lf 127005875364007) (lf 127005875364007)) (node (lf 8486430125394151096454) (lf 95660598984744) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040943787) (lf 882780300131205128) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731956873) (lf 3285391) (lf 990882085223497764) (lf 9731956873)) (node (lf 63225878454323) (lf 1008923977362178134) (lf 63225878454323) (lf 63225878454323)) (node (lf 16309215443) (lf 864786790262095916) (lf 16309215443) (lf 16309215443)) (node (lf 136905641320629) (lf 945860937456959544) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 31337759285257) (lf 107212584583192) (lf 8560118010396182773810) (lf 31337759285257)) (node (lf 100617327796375) (lf 1135017066924834832) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003407855819) (lf 1080973873409556526) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846250203) (lf 8559955857719852957704) (lf 16846250203) (lf 16846250203))) (node (node (lf 1269903) (lf 136350381572136) (lf 115455969345596) (lf 1269903)) (node (lf 35738222026781) (lf 8265069170114444247064) (lf 35738222026781) (lf 35738222026781)) (node (lf 1876069) (lf 1008916280579457088) (lf 1876069) (lf 1876069)) (node (lf 17248952545) (lf 9003001974662858768392) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 1106053) (lf 3195157) (lf 8560036929110215540756) (lf 1106053)) (node (lf 15100813469) (lf 117660831105068) (lf 9003002008747719229510) (lf 15100813469)) (node (lf 1564735) (lf 109961632120860) (lf 1564735) (lf 1564735)) (node (lf 7047274567) (lf 1008923977697722454) (lf 7047274567) (lf 7047274567))) (node (node (lf 900799099506311300) (lf 3195205) (lf 7453250307880231714852) (lf 900799099506311300)) (node (lf 32438613270539) (lf 109964250529850) (lf 32438613270539) (lf 32438613270539)) (node (lf 1053962173398212802) (lf 927840484519739432) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194319) (lf 1044940126843371540) (lf 16175194319) (lf 16175194319))) (node (node (lf 15944596496403) (lf 3375485) (lf 882796790993616934) (lf 15944596496403)) (node (lf 33538661834773) (lf 7084234350616960499728) (lf 33538661834773) (lf 33538661834773)) (node (lf 16443285653) (lf 1080963973643681836) (lf 16443285653) (lf 16443285653)) (node (lf 7986896983) (lf 945863686705791044) (lf 7986896983) (lf 7986896983))) (node (node (lf 3959660571) (lf 1080971123154092056) (lf 9003001997752602951730) (lf 3959660571)) (node (lf 35737953542185) (lf 864774695634141208) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101305051) (lf 1008916279774150708) (lf 15101305051) (lf 15101305051)) (node (lf 1153060609606975708) (lf 747672312182259720) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 1409359877) (lf 3359007) (lf 801722104780570644) (lf 1409359877)) (node (lf 29140078370853) (lf 819750800632234030) (lf 29140078370853) (lf 29140078370853)) (node (lf 17248559289) (lf 7084369465202851627036) (lf 17248559289) (lf 17248559289)) (node (lf 66527500754985) (lf 9150593980134220103758) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10537279627) (lf 3342675) (lf 7453313358275015016484) (lf 10537279627)) (node (lf 1351139265865949220) (lf 927848738507571264) (lf 1351139265865949220) (lf 1351139265865949220)) (node (lf 5302214727) (lf 1135009369000722472) (lf 5302214727) (lf 5302214727)) (node (lf 1990771) (lf 860280998456541222) (lf 1990771) (lf 1990771))) (node (node (lf 99516339658901) (lf 117660831105059) (lf 9003056034351061729318) (lf 99516339658901)) (node (lf 93091568025198314593222676) (lf 1116971880478474256) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 2040023) (lf 113263120072748) (lf 2040023) (lf 2040023)) (node (lf 13872528070710259417144) (lf 111057922941002) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 51131384569877) (lf 927848736091652124) (lf 882806689282687032) (lf 51131384569877)) (node (lf 106115288703129) (lf 1134990677302935576) (lf 106115288703129) (lf 106115288703129)) (node (lf 1843423) (lf 7084387493895012302902) (lf 1843423) (lf 1843423)) (node (lf 2105567) (lf 7231952413996934955016) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1105927) (lf 3375405) (lf 7453367392674450538516) (lf 1105927)) (node (lf 1368103) (lf 819754099167117364) (lf 1368103) (lf 1368103)) (node (lf 12027664488512300269574) (lf 981894680399265820) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1117024664621465828) (lf 105015709261880) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 11745239183) (lf 3195235) (lf 8560172045895129923620) (lf 11745239183)) (node (lf 16174817425) (lf 136352865214584) (lf 16174817425) (lf 16174817425)) (node (lf 925793) (lf 1135020364117164072) (lf 925793) (lf 925793)) (node (lf 68727597867123) (lf 1044940128319766570) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12282175639) (lf 109964250185744) (lf 7453367404769078444074) (lf 12282175639)) (node (lf 1098979476296204436) (lf 9297969740255699828752) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 16711950489) (lf 1080987063388209196) (lf 16711950489) (lf 16711950489)) (node (lf 2056315) (lf 127550597431391) (lf 2056315) (lf 2056315))) (node (node (lf 221207) (lf 107214463729704) (lf 909834881834975292) (lf 221207)) (node (lf 94905178124558541550600218) (lf 900825488791437336) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876163) (lf 8265006138411358617658) (lf 1876163) (lf 1876163)) (node (lf 8658034785) (lf 882780301003620360) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 13745036271623) (lf 3522871) (lf 9003056024455457079316) (lf 13745036271623)) (node (lf 1035927981061849222) (lf 1135014320561684532) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128106595147973) (lf 105557411594280) (lf 128106595147973) (lf 128106595147973)) (node (lf 7584194667) (lf 1044940126038065160) (lf 7584194667) (lf 7584194667))) (node (node (lf 1204243) (lf 3539313) (lf 1098968476817391652) (lf 1204243)) (node (lf 92487031319405306755432466) (lf 1008926174237950042) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1810643) (lf 837768490630152236) (lf 1810643) (lf 1810643)) (node (lf 139104933028069) (lf 1098983324787834936) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 101715094462613) (lf 878297595049787416) (lf 909824986230259762) (lf 101715094462613)) (node (lf 7010591510958326464662) (lf 8265105194513416765456) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029675210) (lf 900819993112264756) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2072701) (lf 6272631650169745866760) (lf 2072701) (lf 2072701))) (node (node (lf 1564823) (lf 95668450738220) (lf 1098999263142838332) (lf 1564823)) (node (lf 68723570860085) (lf 8855446045267516456984) (lf 68723570860085) (lf 68723570860085)) (node (lf 7047258149) (lf 8265069192104676802624) (lf 7047258149) (lf 7047258149)) (node (lf 3162371) (lf 6125057704176870785044) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1597573) (lf 3375385) (lf 7231889370199221420052) (lf 1597573)) (node (lf 15100813457) (lf 123158389325868) (lf 990902975944425546) (lf 15100813457)) (node (lf 516143) (lf 1116978477548273692) (lf 516143) (lf 516143)) (node (lf 16577798375) (lf 1080983770759037018) (lf 16577798375) (lf 16577798375))) (node (node (lf 1138699) (lf 3342661) (lf 765702103854563364) (lf 1138699)) (node (lf 90068884532266470469812234) (lf 963877535123947578) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8634058124478159274122) (lf 1116991671687872552) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911055) (lf 1098983322371915796) (lf 16040911055) (lf 16040911055))) (node (node (lf 29139004465157) (lf 3539325) (lf 1098969576328626214) (lf 29139004465157)) (node (lf 64324987412501) (lf 9150269686876188377104) (lf 64324987412501) (lf 64324987412501)) (node (lf 47834326425623) (lf 109963645501484) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577880279) (lf 1044942872669577284) (lf 16577880279) (lf 16577880279))) (node (node (lf 6107389979) (lf 107212853018652) (lf 882806686598266936) (lf 6107389979)) (node (lf 66524279119913) (lf 1080947480969150488) (lf 66524279119913) (lf 66524279119913)) (node (lf 14832853149) (lf 8265069185507607035956) (lf 14832853149) (lf 14832853149)) (node (lf 1056887) (lf 7231889363602151653384) (lf 1056887) (lf 1056887)))) (node (node (node (lf 4630683653) (lf 3178789) (lf 8117396136133673811988) (lf 4630683653)) (node (lf 55528894308389) (lf 864786796906020910) (lf 55528894308389) (lf 55528894308389)) (node (lf 581699) (lf 8264979100320919928860) (lf 581699) (lf 581699)) (node (lf 13282196226605860044900) (lf 8265123247394833252438) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 9664807044) (lf 3539287) (lf 828752498637864996) (lf 9664807044)) (node (lf 61026049777679) (lf 1080971125838446656) (lf 61026049777679) (lf 61026049777679)) (node (lf 113813078204559) (lf 1080969471201902632) (lf 113813078204559) (lf 113813078204559)) (node (lf 7986896979) (lf 882810541465698342) (lf 7986896979) (lf 7986896979))) (node (node (lf 99516339626117) (lf 89619861667856) (lf 9002812842170206535722) (lf 99516339626117)) (node (lf 99517816152213) (lf 109960826814480) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101255833) (lf 131954818023468) (lf 15101255833) (lf 15101255833)) (node (lf 16712130793) (lf 990907373118521426) (lf 16712130793) (lf 16712130793))) (node (node (lf 10478164998020239958042) (lf 1008895937198424092) (lf 8117477220718175928376) (lf 10478164998020239958042)) (node (lf 864792845495992472) (lf 8264952076524132401176) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1843297) (lf 8855301946572114755638) (lf 1843297) (lf 1843297)) (node (lf 2056415) (lf 8560117987306438590472) (lf 2056415) (lf 2056415)))) (node (node (node (lf 4765048839) (lf 3359023) (lf 9002893894868871446548) (lf 4765048839)) (node (lf 30239321546759) (lf 109964250480692) (lf 30239321546759) (lf 30239321546759)) (node (lf 127007486189767) (lf 1135017067730141212) (lf 127007486189767) (lf 127007486189767)) (node (lf 1117024664621449416) (lf 860268901815189512) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 11745222791) (lf 3178857) (lf 891802893421166628) (lf 11745222791)) (node (lf 131954281660560) (lf 963883583041880142) (lf 131954281660560) (lf 131954281660560)) (node (lf 1513271053890732048) (lf 1135026961187029032) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 66528306044981) (lf 105015306321970) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 12282159239) (lf 1008913528579162128) (lf 882798992701292586) (lf 12282159239)) (node (lf 93696104730989123407855638) (lf 7600923328666862616592) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398278219) (lf 1135039055815114796) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615675) (lf 6051198663690790535176) (lf 8389615675) (lf 8389615675))) (node (node (lf 778263) (lf 105564055535656) (lf 1098986069003108412) (lf 778263)) (node (lf 138001260044443) (lf 9150449835259330035736) (lf 138001260044443) (lf 138001260044443)) (node (lf 1892547) (lf 927851486883987514) (lf 1892547) (lf 1892547)) (node (lf 8657838145) (lf 8117477194329896861704) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 79790579942186610048679940) (lf 3506491) (lf 6789149506826970382372) (lf 79790579942186610048679940)) (node (lf 57727112241189) (lf 927841589735833654) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595147913) (lf 119852807585832) (lf 128106595147913) (lf 128106595147913)) (node (lf 68727060930605) (lf 1098983321566609416) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5570207763) (lf 3309941) (lf 7453250308979743342630) (lf 5570207763)) (node (lf 133602945179827) (lf 1080987066810892384) (lf 133602945179827) (lf 133602945179827)) (node (lf 14832787653) (lf 963869282075574316) (lf 14832787653) (lf 14832787653)) (node (lf 136905641205941) (lf 115455096930364) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12416393367) (lf 878301993096364056) (lf 97863783120946) (lf 12416393367)) (node (lf 9076653868811560468630) (lf 9150593946049359642640) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956382669815962) (lf 7600896326860307644468) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329366109) (lf 7231862342004387381256) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 2214830097) (lf 100066497314860) (lf 7453376426261984362564) (lf 2214830097)) (node (lf 35738221977645) (lf 85764860084252) (lf 35738221977645) (lf 35738221977645)) (node (lf 7852564549) (lf 8855446067257749012544) (lf 7852564549) (lf 7852564549)) (node (lf 3260675) (lf 738671706776043540) (lf 3260675) (lf 3260675)))))) (node (node (node (node (node (lf 286725) (lf 3211529) (lf 8560027921910960783380) (lf 286725)) (node (lf 6509830169) (lf 105564055535660) (lf 8560235113882099269700) (lf 6509830169)) (node (lf 68723839311901) (lf 1008892084880736284) (lf 68723839311901) (lf 68723839311901)) (node (lf 15638241445) (lf 963883583377424462) (lf 15638241445) (lf 15638241445))) (node (node (lf 9740061028098951421956) (lf 3408193) (lf 8560036937906308562980) (lf 9740061028098951421956)) (node (lf 57728185999397) (lf 1008913531129298998) (lf 57728185999397) (lf 57728185999397)) (node (lf 1044945627757707400) (lf 109962840096808) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7584210991) (lf 81368088805396) (lf 7584210991) (lf 7584210991))) (node (node (lf 12013723795) (lf 3424633) (lf 9002812839971183280166) (lf 12013723795)) (node (lf 8929061901273685835922) (lf 1135030264486920288) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 2007261) (lf 1135006070465789996) (lf 2007261) (lf 2007261)) (node (lf 16443547829) (lf 127550328922172) (lf 16443547829) (lf 16443547829))) (node (node (lf 12416393365) (lf 927831143637172248) (lf 882803390747803698) (lf 12416393365)) (node (lf 66524279136309) (lf 900805697581842456) (lf 66524279136309) (lf 66524279136309)) (node (lf 8389369947) (lf 900825490670485556) (lf 8389369947) (lf 8389369947)) (node (lf 114852675792889672658419772) (lf 6272640657369000624136) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1204363) (lf 3522841) (lf 765693307761541140) (lf 1204363)) (node (lf 352291) (lf 136350381572140) (lf 1098993765584830546) (lf 352291)) (node (lf 1581121) (lf 7084360458003596869660) (lf 1581121) (lf 1581121)) (node (lf 16577781959) (lf 1135030264822464608) (lf 16577781959) (lf 16577781959))) (node (node (lf 1269899) (lf 3342663) (lf 8117369123332002562084) (lf 1269899)) (node (lf 1053944578863022218) (lf 1116994973108994106) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7315480645) (lf 1008906378532012072) (lf 7315480645) (lf 7315480645)) (node (lf 62129856946281) (lf 882810541331480612) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10182836931263069331460) (lf 3506559) (lf 8560181054193896308774) (lf 10182836931263069331460)) (node (lf 64325255864357) (lf 810727101253877776) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430036119) (lf 109964048203820) (lf 14430036119) (lf 14430036119)) (node (lf 9150697582724241866934) (lf 1098986069003329604) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14698111123) (lf 878300893853155356) (lf 1044936275599523896) (lf 14698111123)) (node (lf 66524279021593) (lf 837753097467297816) (lf 66524279021593) (lf 66524279021593)) (node (lf 16980353181) (lf 9298140896832749518900) (lf 16980353181) (lf 16980353181)) (node (lf 974943) (lf 765686710691774472) (lf 974943) (lf 974943)))) (node (node (node (lf 13221568645) (lf 3326245) (lf 891794094777925652) (lf 13221568645)) (node (lf 88255274414894044026257412) (lf 1008913530592428078) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1663171) (lf 8043645193033766928412) (lf 1663171) (lf 1663171)) (node (lf 132506789404873) (lf 8855446081551400173658) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 3154255887) (lf 3408225) (lf 945846087204700196) (lf 3154255887)) (node (lf 16040452267) (lf 117661167542358) (lf 16040452267) (lf 16040452267)) (node (lf 8781650092016033906830) (lf 119860189937704) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880275) (lf 1044926379995160614) (lf 16577880275) (lf 16577880275))) (node (node (lf 1237015) (lf 878300893047848976) (lf 882798990016872490) (lf 1237015)) (node (lf 134702591025301) (lf 1116971880478507024) (lf 134702591025301) (lf 134702591025301)) (node (lf 2040033) (lf 1117005965339246636) (lf 2040033) (lf 2040033)) (node (lf 136905641238713) (lf 1098993770618060882) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10805813397) (lf 1116999920441557020) (lf 8560280143281303289912) (lf 10805813397)) (node (lf 1116998273120764056) (lf 8264961083723387158552) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 843877) (lf 1080973873946427446) (lf 843877) (lf 843877)) (node (lf 9445859000902036996286) (lf 990866690986704904) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 11208351879) (lf 3277107) (lf 8117513229723985657876) (lf 11208351879)) (node (lf 88859811084653856798556166) (lf 1008905283517022260) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 118211393151111) (lf 8855446047466539712540) (lf 118211393151111) (lf 118211393151111)) (node (lf 7449960523) (lf 105012487749640) (lf 7449960523) (lf 7449960523))) (node (node (lf 1140973577) (lf 3244397) (lf 8560235096289913225252) (lf 1140973577)) (node (lf 30240126951443) (lf 1117005970372755534) (lf 30240126951443) (lf 30240126951443)) (node (lf 12470512451469747699730) (lf 1135039055815114792) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 13724936103172250566708) (lf 1098983324385181746) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 31337759301653) (lf 734172511369134104) (lf 1044928579286925354) (lf 31337759301653)) (node (lf 101717107859607) (lf 1008916277358231568) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733439179) (lf 9297978763947629002798) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980598971) (lf 7231790284410349322248) (lf 16980598971) (lf 16980598971))) (node (node (lf 1319055) (lf 123156241842216) (lf 1044946171204288572) (lf 1319055)) (node (lf 9224227823600260169882) (lf 1080973871933161496) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990851) (lf 9298276008120105762874) (lf 1990851) (lf 1990851)) (node (lf 17249018097) (lf 9002956938666584981512) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 548875) (lf 3457297) (lf 6789149498030877360148) (lf 548875)) (node (lf 10805813401) (lf 113260637044780) (lf 1098986069003436100) (lf 10805813401)) (node (lf 68723570745373) (lf 810733698323677212) (lf 68723570745373) (lf 68723570745373)) (node (lf 1099005867796758692) (lf 1117005970708299854) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 110510650499205) (lf 3522881) (lf 765702100633337892) (lf 110510650499205)) (node (lf 32438747504683) (lf 1135007172595253302) (lf 32438747504683) (lf 32438747504683)) (node (lf 6107521035) (lf 837768490630152232) (lf 6107521035) (lf 6107521035)) (node (lf 110620845065368920025317422) (lf 882786897200971796) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14161436819) (lf 3539321) (lf 8560118003799113007142) (lf 14161436819)) (node (lf 31339638579221) (lf 1135043458626453624) (lf 31339638579221) (lf 31339638579221)) (node (lf 2007189) (lf 927841584031383596) (lf 2007189) (lf 2007189)) (node (lf 8121147495) (lf 909834881834975295) (lf 8121147495) (lf 8121147495))) (node (node (lf 12416393353) (lf 981891931351760920) (lf 9002920932959310135346) (lf 12416393353)) (node (lf 31339772715033) (lf 83565836828696) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510321693) (lf 927851486481334324) (lf 6510321693) (lf 6510321693)) (node (lf 141304224719069) (lf 7231871349203642138632) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1597587) (lf 3473693) (lf 7453286327881157722132) (lf 1597587)) (node (lf 1400995) (lf 138551552344108) (lf 1099005860212736104) (lf 1400995)) (node (lf 11806492703664705601568) (lf 8855247889082935050268) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1908841) (lf 8265105228598277226574) (lf 1908841) (lf 1908841))) (node (node (lf 11476885643) (lf 3195219) (lf 828752495416639524) (lf 11476885643)) (node (lf 59927477723179) (lf 109964049014848) (lf 59927477723179) (lf 59927477723179)) (node (lf 893021) (lf 109963645501480) (lf 893021) (lf 893021)) (node (lf 16175194345) (lf 105014367191076) (lf 16175194345) (lf 16175194345))) (node (node (lf 99516339626131) (lf 95668450910254) (lf 945847188461338662) (lf 99516339626131)) (node (lf 64325524299797) (lf 927820693310341136) (lf 64325524299797) (lf 64325524299797)) (node (lf 9076798001593970114710) (lf 1080969471201902636) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955258445950943288) (lf 990902975072010314) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 8043618171440365453450) (lf 878304192388087836) (lf 7453367412465659838520) (lf 8043618171440365453450)) (node (lf 106115288719513) (lf 1008889885857513496) (lf 106115288719513) (lf 106115288719513)) (node (lf 778331) (lf 9150666023434607001652) (lf 778331) (lf 778331)) (node (lf 2105595) (lf 801715507710803976) (lf 2105595) (lf 2105595)))) (node (node (node (lf 11074183301) (lf 3162411) (lf 1044916484390223892) (lf 11074183301)) (node (lf 125355399856260) (lf 1116999921649516590) (lf 125355399856260) (lf 125355399856260)) (node (lf 1026930679425286276) (lf 9298023790048298139676) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136904835899593) (lf 9298240000213807661152) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5301985295) (lf 3514795) (lf 1098968476816998436) (lf 5301985295)) (node (lf 12953444497) (lf 131954818023459) (lf 12953444497) (lf 12953444497)) (node (lf 7584096335) (lf 138551887888424) (lf 7584096335) (lf 7584096335)) (node (lf 16309182643) (lf 882810541734133802) (lf 16309182643) (lf 16309182643))) (node (node (lf 5838921751) (lf 864780748316999696) (lf 1044928579018129450) (lf 5838921751)) (node (lf 1098979476296319124) (lf 8264952072126085890064) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 2039961) (lf 1135024762163740716) (lf 2039961) (lf 2039961)) (node (lf 17249018041) (lf 1098999268176199772) (lf 17249018041) (lf 17249018041))) (node (node (lf 270363) (lf 95668450738216) (lf 9003056044246666379320) (lf 270363)) (node (lf 32439015923739) (lf 7084387477402337886232) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892581) (lf 8855364996966898057270) (lf 1892581) (lf 1892581)) (node (lf 8658067553) (lf 7453367386077380771848) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13356032135) (lf 3359031) (lf 990873289130475540) (lf 13356032135)) (node (lf 819750800901554310) (lf 1116991674574110772) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8486466154191170060422) (lf 98959536521256) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16846250187) (lf 891787499385962504) (lf 16846250187) (lf 16846250187))) (node (node (lf 10805715081) (lf 3408241) (lf 9003001990056021557284) (lf 10805715081)) (node (lf 32439284424723) (lf 1080981571400237142) (lf 32439284424723) (lf 32439284424723)) (node (lf 16309248211) (lf 109962840096812) (lf 16309248211) (lf 16309248211)) (node (lf 16980549875) (lf 990896933730746424) (lf 16980549875) (lf 16980549875))) (node (node (lf 84626873552489231146975240) (lf 89620398571544) (lf 828760195219259442) (lf 84626873552489231146975240)) (node (lf 135801968418983) (lf 8265069165716397735952) (lf 135801968418983) (lf 135801968418983)) (node (lf 120410684874907) (lf 8265069182209072152622) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846250171) (lf 666607518889443336) (lf 16846250171) (lf 16846250171))) (node (node (lf 1564827) (lf 136352529055784) (lf 1098993765584617532) (lf 1564827)) (node (lf 68723839311931) (lf 8855364980474223640600) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315726437) (lf 1080973874617516096) (lf 7315726437) (lf 7315726437)) (node (lf 17248952513) (lf 1044909887589253128) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 1138821) (lf 3277077) (lf 747678909252026388) (lf 1138821)) (node (lf 10805780625) (lf 119857706909740) (lf 1044943972449714246) (lf 10805780625)) (node (lf 532543) (lf 963856087935975452) (lf 532543) (lf 532543)) (node (lf 7047274535) (lf 1080981571735781462) (lf 7047274535) (lf 7047274535))) (node (node (lf 900803497552822404) (lf 3227973) (lf 7748398213060121411620) (lf 900803497552822404)) (node (lf 58827831877675) (lf 927843788759089210) (lf 58827831877675) (lf 58827831877675)) (node (lf 981897982089117834) (lf 963869282075574312) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194287) (lf 1044916484390510612) (lf 16175194287) (lf 16175194287))) (node (node (lf 15944596496389) (lf 3391869) (lf 990883183661121574) (lf 15944596496389)) (node (lf 64325524299827) (lf 900803498021683216) (lf 64325524299827) (lf 64325524299827)) (node (lf 1098999269451923604) (lf 1116992771199516716) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 7986667575) (lf 945863680263340100) (lf 7986667575) (lf 7986667575))) (node (node (lf 6107144219) (lf 1116999920173121560) (lf 1044932977333436466) (lf 6107144219)) (node (lf 35737953542169) (lf 109961363652632) (lf 35737953542169) (lf 35737953542169)) (node (lf 139103322218715) (lf 1080973873812209716) (lf 139103322218715) (lf 139103322218715)) (node (lf 140754468946140) (lf 9002758780282980319240) (lf 140754468946140) (lf 140754468946140)))) (node (node (node (lf 2483101701) (lf 3440927) (lf 9002812830075578630164) (lf 2483101701)) (node (lf 24741763391493) (lf 878301994572759086) (lf 24741763391493) (lf 24741763391493)) (node (lf 1153027620231119008) (lf 900819991501651996) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 66528037642341) (lf 9298167932724164952142) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10537279621) (lf 3359063) (lf 7748461263454904713252) (lf 10537279621)) (node (lf 1433647) (lf 1008911880586788928) (lf 1433647) (lf 1433647)) (node (lf 7449731143) (lf 109964048203816) (lf 7449731143) (lf 7449731143)) (node (lf 8255348851) (lf 860285396503117862) (lf 8255348851) (lf 8255348851))) (node (node (lf 10537345173) (lf 119859854393379) (lf 1098969576329019430) (lf 10537345173)) (node (lf 101716973740197) (lf 1134986279256391696) (lf 101716973740197) (lf 101716973740197)) (node (lf 1761433) (lf 117661166649388) (lf 1761433) (lf 1761433)) (node (lf 13872528070710125199416) (lf 122609103372362) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10478020867438799962132) (lf 963877533110681628) (lf 9002893914660080746552) (lf 10478020867438799962132)) (node (lf 136902151184565) (lf 6715425574329711493144) (lf 136902151184565) (lf 136902151184565)) (node (lf 1827035) (lf 900825490804703286) (lf 1827035) (lf 1827035)) (node (lf 2105535) (lf 7305739390291907379208) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1006706695) (lf 3391789) (lf 8117450179329202356244) (lf 1006706695)) (node (lf 30239724216359) (lf 837768497676632116) (lf 30239724216359) (lf 30239724216359)) (node (lf 12027736546106338197510) (lf 1008916278163537948) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1080992019110461640) (lf 107764958093380) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 13892722831) (lf 3260771) (lf 882795694166409252) (lf 13892722831)) (node (lf 12886327440) (lf 138551888207996) (lf 12886327440) (lf 12886327440)) (node (lf 794641) (lf 1008923970718318632) (lf 794641) (lf 794641)) (node (lf 66528306159669) (lf 105014769844266) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 14429659287) (lf 963859940119330832) (lf 7748515309948968140842) (lf 14429659287)) (node (lf 1499191) (lf 900819990696345616) (lf 1499191) (lf 1499191)) (node (lf 16711753881) (lf 1117015860944044076) (lf 16711753881) (lf 16711753881)) (node (lf 8389615731) (lf 1099005865245966440) (lf 8389615731) (lf 8389615731))) (node (node (lf 221199) (lf 100066497314856) (lf 990899676335603772) (lf 221199)) (node (lf 102816351084699) (lf 7600923333064909127704) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876131) (lf 8855301948771138011194) (lf 1876131) (lf 1876131)) (node (lf 8658034753) (lf 9002893888271801679880) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 22541666164743) (lf 3359035) (lf 1098959680724369428) (lf 22541666164743)) (node (lf 8486322024707295297670) (lf 837769597188259894) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 110514274869385) (lf 13422133288) (lf 110514274869385) (lf 110514274869385)) (node (lf 68726792478765) (lf 1044909887320743944) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1543675923) (lf 3178869) (lf 6789167522324991524902) (lf 1543675923)) (node (lf 92487031319406406267060242) (lf 1008926176385433690) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1728709) (lf 864790088797028396) (lf 1728709) (lf 1728709)) (node (lf 16980582645) (lf 107764957872188) (lf 16980582645) (lf 16980582645))) (node (node (lf 10268893333) (lf 810737553325326360) (lf 945853783786094642) (lf 10268893333)) (node (lf 9076653869361651925158) (lf 8265123208911926280208) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8191345281055680184474) (lf 9297978767246163886132) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727732084845) (lf 6567779555349635563528) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 8191210140627507527822) (lf 107214061027372) (lf 127550597431356) (lf 8191210140627507527822)) (node (lf 33539064438813) (lf 9150593950447406153752) (lf 33539064438813) (lf 33539064438813)) (node (lf 7852630117) (lf 8855365002464456196160) (lf 7852630117) (lf 7852630117)) (node (lf 3187075) (lf 6272631656766815633428) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138823) (lf 3408153) (lf 7453250299084138692628) (lf 1138823)) (node (lf 15101075617) (lf 131948911886371) (lf 1044946171472969802) (lf 15101075617)) (node (lf 1581247) (lf 1134992876326191132) (lf 1581247) (lf 1581247)) (node (lf 15638257863) (lf 1117012567778066522) (lf 15638257863) (lf 15638257863))) (node (node (lf 2885804043) (lf 3162439) (lf 9002776810074652622884) (lf 2885804043)) (node (lf 129205167055019) (lf 981886984287633466) (lf 129205167055019) (lf 129205167055019)) (node (lf 614469) (lf 1135006070465789992) (lf 614469) (lf 614469)) (node (lf 16040911023) (lf 860278799299035172) (lf 16040911023) (lf 16040911023))) (node (node (lf 10182728842672787832836) (lf 3359103) (lf 7453367402570055188518) (lf 10182728842672787832836)) (node (lf 33538930286629) (lf 702640709391581200) (lf 33538930286629) (lf 33538930286629)) (node (lf 12618104422856248672278) (lf 1008908577555300396) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577880247) (lf 107764958199876) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537361555) (lf 89620667007004) (lf 891813885987225656) (lf 10537361555)) (node (lf 66524279119897) (lf 1116976278524985368) (lf 66524279119897) (lf 66524279119897)) (node (lf 139103053766813) (lf 8855364995867386429492) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056879) (lf 7305676339897124077576) (lf 1056879) (lf 1056879)))) (node (node (node (lf 4630814725) (lf 3195173) (lf 8560117993903508357140) (lf 4630814725)) (node (lf 55528894341157) (lf 109964250431534) (lf 55528894341157) (lf 55528894341157)) (node (lf 614467) (lf 8855274910680699322396) (lf 614467) (lf 614467)) (node (lf 108807751488355205487820840) (lf 8855419057754612645974) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 10470162570) (lf 3359067) (lf 9002839860469435924516) (lf 10470162570)) (node (lf 11142328850567594852366) (lf 1116999922857476160) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1071978770998051014) (lf 1116998268757737512) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7718199347) (lf 909832139229970470) (lf 7718199347) (lf 7718199347))) (node (node (lf 10537312389) (lf 89619861700624) (lf 828755793951522858) (lf 10537312389)) (node (lf 134702322573477) (lf 927820693310373904) (lf 134702322573477) (lf 134702322573477)) (node (lf 16711868617) (lf 136352864600108) (lf 16711868617) (lf 16711868617)) (node (lf 136905775456441) (lf 1044950575089516626) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10478164998020038606868) (lf 1008913529384468508) (lf 8560199078488010473528) (lf 10478164998020038606868)) (node (lf 1116998273120780468) (lf 9150395792063801491480) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 12987084341976450695200) (lf 9150449851752004452406) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056383) (lf 828737105475076104) (lf 2056383) (lf 2056383)))) (node (node (node (lf 9597689991) (lf 3440943) (lf 8117459186528457113620) (lf 9597689991)) (node (lf 56628540153895) (lf 927848737702264884) (lf 56628540153895) (lf 56628540153895)) (node (lf 113812943986823) (lf 8265069172313467502620) (lf 113812943986823) (lf 113812943986823)) (node (lf 1925227) (lf 860277697908342792) (lf 1925227) (lf 1925227))) (node (node (lf 13892706439) (lf 3211625) (lf 8117477209723059650596) (lf 13892706439)) (node (lf 131954281660560) (lf 1008919577168183374) (lf 131954281660560) (lf 131954281660560)) (node (lf 1728595) (lf 1080987063388209192) (lf 1728595) (lf 1728595)) (node (lf 112434676557187077582389300) (lf 882810542271004722) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 14429642887) (lf 1116982327450206224) (lf 9002893906963499352106) (lf 14429642887)) (node (lf 93696104730989123407757334) (lf 8265006115321614434320) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 50033349713947) (lf 1135043453861691436) (lf 50033349713947) (lf 50033349713947)) (node (lf 8255135803) (lf 6124985639985762959368) (lf 8255135803) (lf 8255135803))) (node (node (lf 516111) (lf 13423370280) (lf 945864778902454332) (lf 516111)) (node (lf 855786745484361882) (lf 9298023787849274884120) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1892515) (lf 1008916280176803898) (lf 1892515) (lf 1892515)) (node (lf 17249050873) (lf 909801898767892488) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 9739988966106397196292) (lf 3178813) (lf 747687702123823140) (lf 9739988966106397196292)) (node (lf 31338833174537) (lf 927848737836482614) (lf 31338833174537) (lf 31338833174537)) (node (lf 15638012101) (lf 123151745122344) (lf 15638012101) (lf 15638012101)) (node (lf 7584194605) (lf 860278798225293332) (lf 7584194605) (lf 7584194605))) (node (node (lf 5570453523) (lf 3342709) (lf 8560054953404329705510) (lf 5570453523)) (node (lf 6863008549520194945170) (lf 1080987068958376032) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14832787605) (lf 981883680853491756) (lf 14832787605) (lf 14832787605)) (node (lf 16712114357) (lf 120952453587004) (lf 16712114357) (lf 16712114357))) (node (node (lf 101715631349909) (lf 837759151089598488) (lf 1098976173398392882) (lf 101715631349909)) (node (lf 1515577) (lf 9298167898639304491024) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 8264979113515059462196) (lf 1810525) (lf 1810525)) (node (lf 68727329366077) (lf 8117306057544056471560) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 4362346525) (lf 107214597963820) (lf 891820485607211076) (lf 4362346525)) (node (lf 35738221977629) (lf 864776894657396764) (lf 35738221977629) (lf 35738221977629)) (node (lf 7852564517) (lf 9150593972437638709312) (lf 7852564517) (lf 7852564517)) (node (lf 3285391) (lf 7231862348601457147924) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 548869) (lf 3293449) (lf 738671709997269012) (lf 548869)) (node (lf 4362346513) (lf 105557613084716) (lf 990899677409542212) (lf 4362346513)) (node (lf 33538661785629) (lf 1080949679992406044) (lf 33538661785629) (lf 33538661785629)) (node (lf 16443547845) (lf 981897981886939214) (lf 16443547845) (lf 16443547845))) (node (node (lf 84122371432583) (lf 3440961) (lf 747687705345048612) (lf 84122371432583)) (node (lf 57727112224777) (lf 1080963977066709046) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663051) (lf 1008901980485435432) (lf 1663051) (lf 1663051)) (node (lf 7449960527) (lf 105013293056020) (lf 7449960527) (lf 7449960527))) (node (node (lf 14161207443) (lf 3449251) (lf 828753594928267302) (lf 14161207443)) (node (lf 1482805) (lf 1117024662070427760) (lf 1482805) (lf 1482805)) (node (lf 1810581) (lf 837769590141796396) (lf 1810581) (lf 1810581)) (node (lf 9298276040563618513076) (lf 12818677820) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 101715631349897) (lf 927848735823216664) (lf 9002893911361545863218) (lf 101715631349897)) (node (lf 35737953558569) (lf 8264843990133075312664) (lf 35737953558569) (lf 35737953558569)) (node (lf 6241869853) (lf 8265006135112823734324) (lf 6241869853) (lf 6241869853)) (node (lf 114852675792889672658288700) (lf 6567788562548890320904) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1335435) (lf 3375389) (lf 6789203541226405904404) (lf 1335435)) (node (lf 417827) (lf 136352529055788) (lf 1044956067077619804) (lf 417827)) (node (lf 11806208975238779568160) (lf 900818891990007836) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16577781927) (lf 1117024662405972080) (lf 16577781927) (lf 16577781927))) (node (node (lf 1400971) (lf 3211601) (lf 8560090981101837107236) (lf 1400971)) (node (lf 8633913991695749628042) (lf 1116999922454822970) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7315628107) (lf 1080963973643681832) (lf 7315628107) (lf 7315628107)) (node (lf 7584194665) (lf 882795693293994020) (lf 7584194665) (lf 7584194665))) (node (node (lf 86321931657363) (lf 3539327) (lf 891803992932794406) (lf 86321931657363)) (node (lf 64325255864341) (lf 819734300642836496) (lf 64325255864341) (lf 64325255864341)) (node (lf 16577650839) (lf 927847081589604396) (lf 16577650839) (lf 16577650839)) (node (lf 2039929) (lf 990900776048754758) (lf 2039929) (lf 2039929))) (node (node (lf 12550627467) (lf 819744752848519196) (lf 101162318004280) (lf 12550627467)) (node (lf 106115288719541) (lf 864774695634173976) (lf 106115288719541) (lf 106115288719541)) (node (lf 1135030266232520860) (lf 8855446060660679245876) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 974911) (lf 9002776794681489833992) (lf 974911) (lf 974911)))) (node (node (node (lf 1220741) (lf 3162407) (lf 909808493555843092) (lf 1220741)) (node (lf 125906229436549) (lf 1080959579020197934) (lf 125906229436549) (lf 125906229436549)) (node (lf 1728707) (lf 8265006121918684200988) (lf 1728707) (lf 1728707)) (node (lf 136904835915977) (lf 9298167939321234718810) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5301739535) (lf 3440993) (lf 990882084149493796) (lf 5301739535)) (node (lf 11745419407) (lf 119860190797914) (lf 11745419407) (lf 11745419407)) (node (lf 794703) (lf 123158724870184) (lf 794703) (lf 794703)) (node (lf 16577880243) (lf 105014501408806) (lf 16577880243) (lf 16577880243))) (node (node (lf 1677910035) (lf 819744752043212816) (lf 891806189405831210) (lf 1677910035)) (node (lf 134702322458773) (lf 7084360451406527102992) (lf 134702322458773) (lf 134702322458773)) (node (lf 1843353) (lf 1135020364117164076) (lf 1843353) (lf 1843353)) (node (lf 16712114361) (lf 1044956066809110620) (lf 16712114361) (lf 16712114361))) (node (node (lf 14832378013) (lf 1134996726765027356) (lf 990893080339775544) (lf 14832378013)) (node (lf 1531963) (lf 8855256894083166552088) (lf 1531963) (lf 1531963)) (node (lf 942181) (lf 1117002670965456950) (lf 942181) (lf 942181)) (node (lf 2105473) (lf 1044909887320457224) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13355835527) (lf 3309875) (lf 8560235087493820203028) (lf 13355835527)) (node (lf 88859811120682653817520134) (lf 1008913530995081268) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8486466157489772093634) (lf 9298167905236374257692) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7181262891) (lf 74773166522376) (lf 7181262891) (lf 7181262891))) (node (node (lf 1224996691971784712) (lf 3260781) (lf 945846088949710884) (lf 1224996691971784712)) (node (lf 63225610018867) (lf 1135020368882270286) (lf 63225610018867) (lf 63225610018867)) (node (lf 12470512453668770955282) (lf 1135043453861691432) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 139104933028083) (lf 105015708975160) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 18143619751945) (lf 878287699444989976) (lf 9003056036550084984874) (lf 18143619751945)) (node (lf 135802102669479) (lf 1080973871396290576) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003542139083) (lf 9298023799943902789678) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846315739) (lf 7453151213295266594824) (lf 16846315739) (lf 16846315739))) (node (node (lf 1564833) (lf 123158389325864) (lf 111057922768956) (lf 1564833)) (node (lf 35738222026805) (lf 1117002668952191000) (lf 35738222026805) (lf 35738222026805)) (node (lf 1990819) (lf 927851487286640704) (lf 1990819) (lf 1990819)) (node (lf 17249018081) (lf 8560280116893024223240) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 286739) (lf 3490065) (lf 747678906030800916) (lf 286739)) (node (lf 10805813393) (lf 113262784528428) (lf 909835983628353606) (lf 10805813393)) (node (lf 95509714830349899919687724) (lf 837755296490553372) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 7449944167) (lf 1135020369217814606) (lf 7449944167) (lf 7449944167))) (node (node (lf 684626317392527492) (lf 3547567) (lf 7231889378995314442276) (lf 684626317392527492)) (node (lf 25841543503883) (lf 1135014320695902262) (lf 25841543503883) (lf 25841543503883)) (node (lf 50033081278475) (lf 864790088797028392) (lf 50033081278475) (lf 50033081278475)) (node (lf 16175194347) (lf 945860935041040404) (lf 16175194347) (lf 16175194347))) (node (node (lf 7748434236364146507923) (lf 3187075) (lf 828753598149492774) (lf 7748434236364146507923)) (node (lf 64325255864371) (lf 684626310882066448) (lf 64325255864371) (lf 64325255864371)) (node (lf 16443482309) (lf 963870381587218476) (lf 16443482309) (lf 16443482309)) (node (lf 8121147479) (lf 909834883244310596) (lf 8121147479) (lf 8121147479))) (node (node (lf 6789122479188201341064) (lf 1008895936929988632) (lf 945853785531105330) (lf 6789122479188201341064)) (node (lf 66524279136297) (lf 810731499300388888) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725987057693) (lf 963880283500363828) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153060609606975708) (lf 8117315064743311228936) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 7158066364012550996100) (lf 3490077) (lf 8117369114535909539860) (lf 7158066364012550996100)) (node (lf 1466531) (lf 810743601377476654) (lf 1466531) (lf 1466531)) (node (lf 11806492703664705568800) (lf 9150395794262824747036) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 66528037642343) (lf 8855419053356566134862) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 13624369291) (lf 3277139) (lf 7231952429390097743908) (lf 13624369291)) (node (lf 59927477723173) (lf 109964250579008) (lf 59927477723173) (lf 59927477723173)) (node (lf 7315628101) (lf 1008908577555300392) (lf 7315628101) (lf 7315628101)) (node (lf 17248952553) (lf 90167202013220) (lf 17248952553) (lf 17248952553))) (node (node (lf 10537312403) (lf 107214597963811) (lf 8560280133385698639910) (lf 10537312403)) (node (lf 64324987297813) (lf 1008885487810969616) (lf 64324987297813) (lf 64324987297813)) (node (lf 1843415) (lf 1116998268757737516) (lf 1843415) (lf 1843415)) (node (lf 13872528070710259515448) (lf 1004423676739420234) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1286173) (lf 864780749122306076) (lf 8117450199120411656248) (lf 1286173)) (node (lf 136902151184567) (lf 1080947480969183256) (lf 136902151184567) (lf 136902151184567)) (node (lf 778327) (lf 9298239976024551850036) (lf 778327) (lf 778327)) (node (lf 2105591) (lf 9002812823478508863496) (lf 2105591) (lf 2105591)))) (node (node (node (lf 13221666949) (lf 3244331) (lf 81371108704276) (lf 13221666949)) (node (lf 1026919682161262724) (lf 1135002774548742190) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1630279) (lf 927851484870721564) (lf 1630279) (lf 1630279)) (node (lf 136905372803273) (lf 9298276037806919712880) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 9731956875) (lf 3539297) (lf 7453367401470543560740) (lf 9731956875)) (node (lf 16174817455) (lf 131954818023491) (lf 16174817455) (lf 16174817455)) (node (lf 6510206993) (lf 1008919572671741992) (lf 6510206993) (lf 6510206993)) (node (lf 9224480056519836713138) (lf 945860936517435434) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10268893331) (lf 878307490117713936) (lf 93465736609834) (lf 10268893331)) (node (lf 9002839869819446395028) (lf 8855247882485865283600) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16711950537) (lf 1080983764853276716) (lf 16711950537) (lf 16711950537)) (node (lf 16712016057) (lf 1098999263142862940) (lf 16712016057) (lf 16712016057))) (node (node (lf 270351) (lf 107214061027368) (lf 1098979471933669432) (lf 270351)) (node (lf 67623924949035) (lf 9150422813661565763608) (lf 67623924949035) (lf 67623924949035)) (node (lf 1925349) (lf 9298276005921082507318) (lf 1925349) (lf 1925349)) (node (lf 8658067521) (lf 8117450172732132589576) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 7305658333200028598407) (lf 3424567) (lf 9003001981259928535060) (lf 7305658333200028598407)) (node (lf 1035927981531652258) (lf 1116999922052169780) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8486466157489704943750) (lf 100059182366760) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846250155) (lf 945860934235734024) (lf 16846250155) (lf 16846250155))) (node (node (lf 1187977) (lf 3457393) (lf 1044925280752042020) (lf 1187977)) (node (lf 63225878470707) (lf 1117010368419266646) (lf 63225878470707) (lf 63225878470707)) (node (lf 14698569875) (lf 1008901980485435436) (lf 14698569875) (lf 14698569875)) (node (lf 139104664576181) (lf 105015709368376) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10330428900450345598996) (lf 107212584615960) (lf 9002839868166017318962) (lf 10330428900450345598996)) (node (lf 135801968418967) (lf 8855364976076177129488) (lf 135801968418967) (lf 135801968418967)) (node (lf 138003407855771) (lf 6863008549512073887796) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846119099) (lf 9002677715489687502856) (lf 16846119099) (lf 16846119099))) (node (node (lf 1826971) (lf 138549404860456) (lf 1044956066809086012) (lf 1826971)) (node (lf 33539064504365) (lf 8265105198911463276568) (lf 33539064504365) (lf 33539064504365)) (node (lf 7852597349) (lf 1117002671636545600) (lf 7852597349) (lf 7852597349)) (node (lf 17248821441) (lf 9003056017858387312648) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 1204357) (lf 3293461) (lf 6789167512429386874900) (lf 1204357)) (node (lf 12953329817) (lf 119859854393388) (lf 8117513259410799607882) (lf 12953329817)) (node (lf 516155) (lf 1008892084880769052) (lf 516155) (lf 516155)) (node (lf 6912794663) (lf 1135024767264325718) (lf 6912794663) (lf 6912794663))) (node (node (lf 900803498022609030) (lf 3260741) (lf 8117333094534983532580) (lf 900803498022609030)) (node (lf 32438747488267) (lf 927848738104918074) (lf 32438747488267) (lf 32438747488267)) (node (lf 1053955576127045770) (lf 1008905279020367912) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943823) (lf 105013293449236) (lf 16040943823) (lf 16040943823))) (node (node (lf 29139004497941) (lf 3416479) (lf 1044926379994873894) (lf 29139004497941)) (node (lf 29140480991253) (lf 8264825971336519286800) (lf 29140480991253) (lf 29140480991253)) (node (lf 1761367) (lf 1135007169977434156) (lf 1761367) (lf 1761367)) (node (lf 16712130775) (lf 990899676537126980) (lf 16712130775) (lf 16712130775))) (node (node (lf 6107127827) (lf 1135014318682636312) (lf 9003056040948131495986) (lf 6107127827)) (node (lf 66524816023605) (lf 927825091356852248) (lf 66524816023605) (lf 66524816023605)) (node (lf 123709890977949) (lf 1117002670831239220) (lf 123709890977949) (lf 123709890977949)) (node (lf 139105000128732) (lf 6789167505832317108232) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 4630585349) (lf 3490079) (lf 828743699323617300) (lf 4630585349)) (node (lf 55528357437477) (lf 837765199141748782) (lf 55528357437477) (lf 55528357437477)) (node (lf 1597507) (lf 7084387479601361141788) (lf 1597507) (lf 1597507)) (node (lf 66527500738601) (lf 9150666037728258162766) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 85771571773572) (lf 3424599) (lf 8117396144929766834212) (lf 85771571773572)) (node (lf 25841409253391) (lf 1008913531800387648) (lf 25841409253391) (lf 25841409253391)) (node (lf 61028197556295) (lf 927847081589604392) (lf 61028197556295) (lf 61028197556295)) (node (lf 7852679251) (lf 860288695038050342) (lf 7852679251) (lf 7852679251))) (node (node (lf 10268876933) (lf 138551552344099) (lf 801734196187250730) (lf 10268876933)) (node (lf 101716973740181) (lf 810727101253910544) (lf 101716973740181) (lf 101716973740181)) (node (lf 15101255881) (lf 119860189937708) (lf 15101255881) (lf 15101255881)) (node (lf 136905775554793) (lf 1098989372571549770) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10478164982626875818004) (lf 981874339434151964) (lf 8560181064089500958776) (lf 10478164982626875818004)) (node (lf 136901614280857) (lf 7084360455804573614104) (lf 136901614280857) (lf 136901614280857)) (node (lf 1827031) (lf 7600923349557583544374) (lf 1827031) (lf 1827031)) (node (lf 2056439) (lf 7453313342881852227592) (lf 2056439) (lf 2056439)))) (node (node (node (lf 2617319431) (lf 3440941) (lf 8560172037099036901396) (lf 2617319431)) (node (lf 25841275035655) (lf 878304193998700596) (lf 25841275035655) (lf 25841275035655)) (node (lf 12027736550504384708614) (lf 1080973872201596956) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1117020816129425608) (lf 127556167467103) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 11745222795) (lf 3309923) (lf 9002893903664964468772) (lf 11745222795)) (node (lf 16107700398) (lf 138551888470140) (lf 16107700398) (lf 16107700398)) (node (lf 925713) (lf 1008926169741606952) (lf 925713) (lf 925713)) (node (lf 68727597867109) (lf 1098983323848310826) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 12282159251) (lf 963877532305375248) (lf 8117450191423830261802) (lf 12282159251)) (node (lf 31339772796967) (lf 900822189719633936) (lf 31339772796967) (lf 31339772796967)) (node (lf 1117015867253129368) (lf 1135030259721961516) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 8389615723) (lf 134153237332076) (lf 8389615723) (lf 8389615723))) (node (node (lf 516123) (lf 107214597963816) (lf 1044942872669356092) (lf 516123)) (node (lf 138001260109995) (lf 8265006119719660945432) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925351) (lf 9150449853951027707962) (lf 1925351) (lf 1925351)) (node (lf 8657969249) (lf 8117459179931387346952) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 22541666164741) (lf 3391803) (lf 6272640672762163413028) (lf 22541666164741)) (node (lf 31338833174565) (lf 864791194952532022) (lf 31338833174565) (lf 31338833174565)) (node (lf 15638012103) (lf 113254932512808) (lf 15638012103) (lf 15638012103)) (node (lf 7315742765) (lf 105012488142856) (lf 7315742765) (lf 7315742765))) (node (node (lf 1812111379) (lf 3195253) (lf 765703200144965670) (lf 1812111379)) (node (lf 102816619602099) (lf 1117012567442522202) (lf 102816619602099) (lf 102816619602099)) (node (lf 2007251) (lf 109963242799148) (lf 2007251) (lf 2007251)) (node (lf 139104933028021) (lf 107758515421244) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 101715094462601) (lf 878300893584719896) (lf 990889780730888242) (lf 101715094462601)) (node (lf 9076653869361651925142) (lf 9298140877041540218896) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675162) (lf 7084387492795500675124) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727732084797) (lf 6789140484234552836104) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1318945) (lf 98966985670700) (lf 1099005860212703292) (lf 1318945)) (node (lf 68723570860077) (lf 9150666008041444212760) (lf 68723570860077) (lf 68723570860077)) (node (lf 7315693637) (lf 8265105220901695832128) (lf 7315693637) (lf 7315693637)) (node (lf 3195139) (lf 6567779561946705330196) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204359) (lf 3424537) (lf 7748398204264028389396) (lf 1204359)) (node (lf 8265006124671490523280) (lf 131952334995500) (lf 1098989367538319434) (lf 8265006124671490523280)) (node (lf 1564859) (lf 900815593455075356) (lf 1564859) (lf 1564859)) (node (lf 15638257831) (lf 1135026966287581274) (lf 15638257831) (lf 15638257831))) (node (node (lf 5033287691) (lf 3211591) (lf 6789203550022498926628) (lf 5033287691)) (node (lf 837765199679471754) (lf 981891933633462330) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 761931) (lf 864791188308672552) (lf 761931) (lf 761931)) (node (lf 16040714415) (lf 860288694903832612) (lf 16040714415) (lf 16040714415))) (node (node (lf 10182836931263069331474) (lf 3383707) (lf 8560172046994641551398) (lf 10182836931263069331474)) (node (lf 33538930286613) (lf 702640709660016656) (lf 33538930286613) (lf 33538930286613)) (node (lf 12618104422856248573974) (lf 1080966172666970156) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577781975) (lf 107759388057668) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537361547) (lf 107212853051420) (lf 909828284765143096) (lf 10537361547)) (node (lf 35737953443865) (lf 1134990677302902808) (lf 35737953443865) (lf 35737953443865)) (node (lf 16980386013) (lf 9150512901047276126260) (lf 16980386013) (lf 16980386013)) (node (lf 1056863) (lf 7453250292487068925960) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1122437) (lf 3227941) (lf 828743702544842772) (lf 1122437)) (node (lf 88255274414894044227608610) (lf 981880387217866798) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 680003) (lf 9150422815860589019164) (lf 680003) (lf 680003)) (node (lf 13282160193960349040680) (lf 8855446079352376918102) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 10470113412) (lf 3490139) (lf 882795691481989156) (lf 10470113412)) (node (lf 11142328850567594819598) (lf 1135012670153392192) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 999912930287337614) (lf 1135012667535654952) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577896691) (lf 945860936248999974) (lf 16577896691) (lf 16577896691))) (node (node (lf 12147990677) (lf 783715955024183312) (lf 7231952432688632627242) (lf 12147990677)) (node (lf 134702322573461) (lf 963849490866208784) (lf 134702322573461) (lf 134702322573461)) (node (lf 14430052505) (lf 138551887888428) (lf 14430052505) (lf 14430052505)) (node (lf 141303956283625) (lf 1044950569250971730) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10478164998020239958036) (lf 1080953531236483100) (lf 909828287046959160) (lf 10478164998020239958036)) (node (lf 9150449853405433594008) (lf 7084369463003828371480) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 17248821469) (lf 9298023804341949300790) (lf 17248821469) (lf 17248821469)) (node (lf 2023663) (lf 882780298319200264) (lf 2023663) (lf 2023663)))) (node (node (node (lf 10134560903) (lf 3506479) (lf 8117477200926966628372) (lf 10134560903)) (node (lf 30239724199943) (lf 963869287243235380) (lf 30239724199943) (lf 30239724199943)) (node (lf 127008023060679) (lf 8855364982673246896156) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449976939) (lf 860278797419986952) (lf 7449976939) (lf 7449976939))) (node (node (lf 13892968591) (lf 3309929) (lf 8560199067492894195748) (lf 13892968591)) (node (lf 16107700368) (lf 1008919579315667022) (lf 16107700368) (lf 16107700368)) (node (lf 63228026216531) (lf 1117015860944044072) (lf 63228026216531) (lf 63228026216531)) (node (lf 13724936103172250681396) (lf 945860937054306354) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 14429905047) (lf 1116999919636250640) (lf 891806191956049962) (lf 14429905047)) (node (lf 101717107957927) (lf 9150449830861283524624) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357961290) (lf 6715425586424339398702) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16980599027) (lf 6272559592575707807752) (lf 16980599027) (lf 16980599027))) (node (node (lf 86441664369572614215221262) (lf 113260637044776) (lf 990900775847247932) (lf 86441664369572614215221262)) (node (lf 1126004372998078634) (lf 927851484602286104) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1990891) (lf 1080973874214862906) (lf 1990891) (lf 1990891)) (node (lf 17249050865) (lf 9002920909869565952008) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 9740061023700435124228) (lf 3277117) (lf 7231871364596804927524) (lf 9740061023700435124228)) (node (lf 57728185999399) (lf 963877534855512118) (lf 57728185999399) (lf 57728185999399)) (node (lf 13490495625) (lf 131948911886376) (lf 13490495625) (lf 13490495625)) (node (lf 8389500973) (lf 860280997248581652) (lf 8389500973) (lf 8389500973))) (node (node (lf 10134659219) (lf 3252619) (lf 765703203366191142) (lf 10134659219)) (node (lf 8929061901273753084066) (lf 1117015863829921888) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 14161584277) (lf 1008905279020367916) (lf 14161584277) (lf 14161584277)) (node (lf 16980549861) (lf 120959097602108) (lf 16980549861) (lf 16980549861))) (node (node (lf 10805780629) (lf 878304192119652376) (lf 7453367409167124955186) (lf 10805780629)) (node (lf 35737953558581) (lf 702645107438092312) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510321755) (lf 8855274923874838855732) (lf 6510321755) (lf 6510321755)) (node (lf 68727329235005) (lf 8560027915313891016712) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 6509830173) (lf 102265520603180) (lf 8117477227315245695044) (lf 6509830173)) (node (lf 68723839311925) (lf 109961632088092) (lf 68723839311925) (lf 68723839311925)) (node (lf 6778560549) (lf 9298167925027583557696) (lf 6778560549) (lf 6778560549)) (node (lf 3293443) (lf 7453223277486374420500) (lf 3293443) (lf 3293443)))))))
set_option maxRecDepth 524288 in
private def p35261 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa9e11682a688df110c237446b888611aa233c44308cd11a62218468892f111424b4499888a126221ac41d086915ee2da857a8aef16d42bb45758b6a15d22bcc5b50af148f6222923c8b8716cc2e140db8886036a9a9c3b126a54c2e116930a868f18241a3424f8452093a95cc22f25714a562109294a6db03e417892f102454dae0b7881f918e07ee483881e83ab07ec07381d5036909c63148270a6d300ec224536782464bfc22453658bb21c1a9b1c8711173233445c486f920e21ba9b0c6e126bf11249aec89911f54d6e07c932ca6b3205c47d40db80da18a423740d781b6035c0174449887211229abc01b0ba609329aac5db00464b5a9a9c4210e32054c1bb534f8b561f6c2de5319a69e4c645ca838919414c661cf9318a6a31d8c2ce8792a69f2f4c6da838d19694d360fe83eb2697064c0dc4831911e20c298fc20b263d4d2610a818ea68f1d941ef429d853a0f7a9a2c61f0cad4d0e348868f0bd14d06210815306e54cfe0ce802ea67b231c482c90712094cee99d933d17260e2c5c8533d87460e4464f533b874a0e3c1d08bbea673187c329533780c2010404752fb8c164bea996c4390076048497f84489b7b36f499653359a42312c61f83e918354cce4f6899500f2257a98fc5ab0fb616f496692449a434c7c69783eb1a414cc6023809887c3107c1f0532f83c207a40c74851910221426decdbd073e0e246544dbd997a0e346de532d97922e741c38bdaa6574c8410681e903954ca600d8023011d4c9e00f808ea64b1ec43ca53238c4e188c3e242f1844e0bc2990c20d031d4c7e1fa84011bad4c763b283e0a57b1f7c95e531b8fc610d298ccbc1070e2f4a98bc61300b2190498ac08111bf237c403c8c1100d4c4e020818301294c46115861f04dd4c3e20e821708690f8e20f83e2a61b107c3b283e2a61719c405882a4a6131f2436c8786a60f17c4320469d8d3a1a642f453058be21122981c22501420a6a128c22904a122664608898849f182c028824e902f230440b53018d5e1ab43e2424980920922128c04904a14bfe44d88199102206297ec7b90f5a181435852fb80a2093297cc5d70bb21dc297bc5cf0ba21dc2923c629248d13062d980d509811fbe20e87ef043a10d297ac7ef0b854bce3f1879491db245448b88ec885b1f3420a820b080610b2976c7cf08550d1e114834725d94ab62fa803525594bc643088108e9703043ee87c48e7b1cf43a587c4a4c71ae407c86e324c60bca430c90f10c14bbe33e86791aad4bb6026824ea5d74bac141827d20fd4bae8848279215d4ba697485fd0bf24832974d0d50bea435a973c10d09e10d6e20c835aa5cb201444952c5882a4b12971c44300ce037c2374271845601b41648270a5c302a424a52df8346067c24a52dd8b6e0564017819d03e94b6e441885b923e216a96cc8c51053245c41440c18ec21d7c2f440bd817a005406052d7845609c296ac0a9092d491e1159246892719b424b8493004e1d9c2f452d38ec616743ca52d1832a158a937c5b901be49ba967c0a909314b3644588cb919a232a965c6052593012412652c788320e1c962c20b085d4b0e0238101005d4b063ae819b07a14afe20f876d257b1a3c3e2404f809e113295dc6f50f254ae6366810d06014ade18d80f902454ad62f98242a56709e412092b180fe4abe41e880592222012956c22125570cac1578244a5531d943e252a78fbe1e3a952c0e301754a8e472883ea5430a1c120529f8ef61b8a94ec03f01de02ea94dc22106560aa412248ff816e07040e281f4912b2254472c8ff11c94a6619592978efa1b8a3fec7fd11f21b8a94ac72302be0dda949c0fb02454a462fe832f04894a3e0ff81df0b7a20cc48f88c2a51b10fc35b80fb09cd4a2e09192899082205647588148e7f1cdc39f87c4a50f012c226528582961c3c941c1710e664a0641188cd121549fe2418096a4fb1ccc93dc86d123e240293cc7630aed092e302824a8133029c05b40978132004c04b52778e761d243e25275888a19c40588496a4e7029c16082a2a4e3050c012810101e202da080c10101fe07d2931c861121e23d2423d263108d49be34f84c0a4db16e434f84c4a4d70ab484b4799a1260ab486147978f2e1eb43cc523f845e0cfc91f526982a60ea40c748a38b72130244ec8c111451fd63fa889ca4cf0014000861504c9499644e9263921e236a930c6630cc2424a426c90f1099497e331866122a522be3fe88ae91bb184c22a47f98ff22372432c7fd10c9227e3fc889ea4bb08a41a08248a4b7181412652598c0a182c90452578452092292ac7d10e5d0936114824ca4a7243c423525190c6213e47f884ea49f08a4128480d91e220320acc15902ba00ba926c15b02ae00ba925c151029e00ba924c763034615da923c06d04e507760ee81d50eb60f4c3c48875123e244a922c4150859490e19b810306014906920839706fe0e4c6545241a48236f41c08cbca4830e141cd8c9ea47f040c3618300a47b067c0d184988f671ecc3d88443088a1312120c221048148ee91e923b247e4334185917ca47b48f41908309063a42aa91fc30f064a428291dd23b247b48f418a832b213d48f685e831122dd48ee8569169063246a291cd1a50d4e469a91bce2109aa2d9a91ac395072e2652919c4d309923822918c06500d207d2917c20b0855) (ReplayFast.packedGroup 6 0x36242638da896a32ef46178d031b1236a426a8b509b4716049a74d8984264f3a681cdad09a64c12617cbbd281a2d44a078d03185e3622681cbbd1a0636262d28db09a07503ca068b511a060b4c6c48bbd0afa1f3c33f94071b52082c9e587590b36368aa07cbbd1b5a134c2d08da8a77f4efc217540d89aa36a4a03c5a1177930be1698d890806340a020c04100be00ba5ded305280e3624617858d1779502e7e2911504f2431a9eac58f263d2ef69ea8bbca7ef07ec9bcc887085d360633888a2993718942364bbda6f2501ca05940d16a23624617940f1b5a1f7c3ca87b90eca1ac426a8d811b520fac2a3927f19360f145de93f7073e3ec2a07c4d926095036a058b5109aa167c6d4540b9b624c1461794071b1250260fe93a31116232c2c7934ea80f02f4a039305a60a36a2a03c2d309a636b2a02cfc92807446413c90caa803086c9bfc7e126fd4ffe3048250a7fb117426153fb8ec20a929fcc7df0f294e8610987eb27414fde03c8bbd0aa2365a9fad24527e706ec9f8c82f11154f169e284488d8f1b1c39252dd816a4b729e8c19327a14fbe0ce819f005d4f461fc93d0a7db05240b853eb83ea0dac16553e983424c329f3c02f27cb067409781caa6a31ebc3db87948a034d4428081caa7c71d943ca53e18e361f129efc6c70f894f7634582bca7b719043fc883ca7b319bc15353d783260fac0dd53a3880a4e8a9eac4011a054f4e0c993d18eb60f4a9e7c7eb0b854f363e793cba48a4f263c493c791f222129bec7e126f94f16422889aa78707c40c753c188564efe9bd8170a77b49341bc53bb8ede15ea9dcc4e90af54ede02380b8a76b1e24418c83112354ece0cd875d07a54ec6376878ea75f066c2b153ad82a60de29c0c7eb27014eae34a86b0a753187c96b53a7831a025a9d2c14b02e14e8e3e79244a74316842e1539f834615e29cec62908d94e6e0ca858927331d642b141dd8eb61e240ee891310b60af29cbc1ab0ede15e2939d27312314e560fe93938fb249129bec5a326f94e4692282b3271f2164444538d8fb649129c5d2d903754e2623b86b0a70f180432b5385815202fa9bcc4d31b5a0b4c9bc48f3911a23ca9c1c21b0b854e0610d937f8b3e170a9bec2130b854dee411888aa6f34c7c6c453778d160afa9bac81910714dce30e8656a6e322bc44b45618eb215829b0c5bd0f124cee47c88c4a60b150c6cb52f59116232c9a752ed913220da428c85110714b4602f803f011d017e02e805f03e94b1e3ff8836a57b077c46c52bb8d26130a95bc03f016e4ad600e808ea56717ec9b0529f8a960f1294dc6930d6124563ac8914a533010c92b52918f9a4a3e2c785bca4e7232c2de52718f0e17d43c45263808e49c247fc04711fd48be2d5928e9b7b089c9314927806a4aca492c5f5253d248e2fe9298853b108c14e4921806e4c1248fc7612579247699d8dbc8b6716cc97a4917882a4bb248ac5ad25a1237621d88dc922300e4948490f8bfa4a6a483c221256923c63ed92c68927111424948cd80764ada460c7dd257522fe1169272885f105421742bd88360af214dc2250535114621d845088af10ec22b435d88320d72133c22304cd0996111826484c7088c13142bf88360afa121c221048508fe110823e848b088412242f5844e0bd2179c22705e5223e20a922e885710542154429882a10a2213c415084d139621f84e488a710ec229445588761152271c43f09c5158e2d685628abf16b42af4835911e20d2446c88f111921ce4478872904b223c41241df919a077a417c8cd105d220646688be901f23344074823919a208a008c881002121164408844901322044044869910221a23ffc8c10ffd22a646088a89163230445848ef91e223ba42cc8f110b121ae483886a916f241c45b48f9922e245243bc91710ed215648b885491ab247c46a4801923e200245ec91f117922d648f88b490eb247c43a486d923e21b2475c8eb11f121fe475887e8d1b244434648a79222229a468c90f11a11fce48787f29157243c45547ab924e1eaa474c9210f55236649287aa91af248c3d548d5923a1eaa346c8e90d19172e46a85ca91a7234c2e548d191a2172a41cc8d90b9520de46b85ca83bf20dc0ef48359072077a419c83503bd200641981de8023200400847ff8ffe00423fdc7fb00211fde3fb80108fe71fcc00852ab844217d495543d1882e0f421e9c41707a515862d685608a3b16bc28e451f8b5e147a273c43f09cd16f62d585bca69f082c9a75347883e4d1a93cc5b524f14c6e20e931aa64b1ee4992531d883e4c729b7c3b3261d09261148248a58b1f6c96253038cce4c0a96fc44525bd4b8622292e0a5cf1b3497352cf888a4b3a960c4172581092e114824aa5ab111496a404f8882013a943c441250d49262ce9248a4bb013492e42cb88460b2a262c5b909890a7e116829e854708b415142a1845a0a82226c441089915ce2da85728937111424d4495888a1252921c22f248512fe2dc84be897b16e425e44c38b72130a1bac42106e90de6210837886f710841bd43e5883e0f921efc41f07bd0f7620f83dc84e708ac139426f845609ba13ac22b04e90a9611682a485fb08bc17e4301845e0c02278c44709e109b6115826c88db110c236452d8b6e14b21b9c42106e50dde2108376860b08bc18242ff845e0bfa181c22f0605)) (q (ReplayFast.packedGroup 6 0x142c75d4eb7803a02e2288c5111d8e3b02288c5111d760c3c73e849d1d7a011c0e493848a230c3c2888e7c9d6b184c2284e9d8aca4b3a72fc06308d90c3e75f9465108223ac187830728ea3a7401c8843102e048ca3e8e5f1d6e3b2272fce5f061e0c1c75a86e3080a3ae275bceb71d8551f6a3a8e9d1d6e3b042ff85fd1d76143c7644eb79d7e51d474e8039061e0c1ca328843102e3adaa32d4751d3a00e4a32947ca91f11f432c547da8ea3a741878307048a51f475c548d88461074a3c4ec7895e3b1a75bceb70245522e21d94898c26234298bc3f91a313ace211841d262d397ea3a8e9d1cbe51dc75982ab1d8d397ea3a8e9d28ca397a75bc1b31d71397e75b8ec928ea3a7418783071cbe00e41228843102e3afc0918eb903663b0e2828ec09d6f51d474e830f060e397c01c8245108223ac42188171d7e108420e8eb51d6e342275ac6b91d863ad275fc0fb01f23afca438eb49d6f0c3c18386e128ea3a7401c812129120e4475b5489a8ea3a7401c830f060e108420e86e102421c9c0b183c2a90f107c21086cd821a1b3418254858902520e022844ca903180ca38c47d250d3b0e20f84210d661adc182810d1d7d397e73e8ec31d6a107c2108103060a1acca3a8e9d061e0cfc76485fd066e3ae41838ec70efa397c3fe88409cbf3b1ca3a8e9d1d9217f475c947d061e0c1c956823f28e2397a761ceb928fa3b0aa3fc8e50d0151f6a3a8e9d055e3b1a761c41f083a3464a3b8ec2a8f71824126547981de0b52a3bc41f08465172a3ac7c30f6a108c20e92cb262d51ce1c5838902424d6437054719d723adc76487bd0f6a108420e8ec70f221df46df838d03062f72a37c6c305fd51b63a383bea8c304849448906a8bf184ca2dc05908ad0d1e01c81212512090a187c30f1d6a516c1a34d5f848a1b84678c8eb10810c3e1878e9d28c20d1e2108423068e357c20f8d6f19e20a34759945d814e0a7a187d3ff061d3b0e1e48eb2861f51a475a824f1d7651741a38421083a3b241878e7d1d8600eca2f8d710d720bc44338861102e23d409086e102c60e8c1dd8eb6a8d3107c210946385fe0bf42e88017249d517ea2d831b1d690c3e764841f08421074a07804d28c63ad4927830f0c0a3adca2f83bca8bb51a476485fd0bf65172a34d46d28d23a72a36c5eb04a151a62ff85091d7551962fc8ec6a8bb3a741278ebaa6c71ae437053178d620b5a761c41f084203cc07c82fd1d69325607186a305b90d1e210841d28d20eec0b1837d068e3a74a32872728ba06143a7818d0a8239f47618e5f007217cc1439317192a1c540a6944126c6147aa34d45d083a3adca33854d28c9519ea338387071a2edaa33cb8f0712323a1a3d46528ba07cc0f3841d28d20d1c3048e7d249e010c72f874728ce3adaa34d46508421074a34946b8a9a0eeaa34d45d28c639f4a3281f30f6a079c3e0841d1d6e1d44302924f0086397ca33c18f02d62e3c1c38bb6a8cb5174210841d14da0ef475b838b071e323aa31cec908421074026924f0c0a3b0ca2f8a6d077a1cac75b545f8f6a10843e0841d28be1d42a2ed45b1d6a517474e946186223ae2a2ed45b1d6a108420e945d1d920c6c1878e7d1d6e517e0c283baa8bb516c75a8421083a0d1c73e830d1d6e1d1c1de545b883e108417f82fd281e174436180171cfa493c764832f1d395166030826ca8af0ffc48b5455882e1d6c46a5453a8a6515470484d116c9515626c84cd16c1514e5b38e0b099e38826bccc271b320fe46bc53df8d964f7aa28cb4709aa361aa27c75b0f11181e3039286a89b1fac9c1544b8b7a4cf439a5449915e172aa23c081255e090aa22c62d09094cee0d5876f0aed033e3e6933a8117033c068802e810f067c0ce808b010e00ba2d9c1930eb60f4210ec21d0b65510e390837aa8831c540a6835ca7a7103414693d2a87f163c0dd543d82961c3c28e543b908a20e2a1cc2e10da20d425d5c4cd175550de2ff84489a070fe4681487390e6233aa17d24d005e0be41bb52c3814e08b496152efa85e4bbc6a95435899a315aa19c1ff032a160c9c5d38b0b7950c61c881490e220d72a17d2ef0cfe3932a16c15f0a5950ae1028170a8531c3c3974d0f8292052c68741078216041c0fa4c638b1616342bf8c6296f7080c1ff87cf072a10aa5b8d42916f6131c5b8542989aa132c7195427883e06840fa54258b2e170a9fec0dd0d264ff29d9c1a107c5405e18b90169b030a8c34b8d80a7271a7c06f84c29b6305346d8538f87d20a349d9538d89b2388a3aec20b051a0fa43ae819b271a0f4c43b888491134e3c15841cf8d0a0fa414682b110a6216442d8889057a073c9c95423a5b60af2a10c20b27194ebe3ae93ae9c1b388c5b484cf1c19507e26384d516c1196e0d0931c8cb319642e6865aa83b04ac09b802ea83700fc05b541980ae099aa0bc7590f1150564118870a827055c1b954118296077aa07c10305f94cee2de933b0f0d503643987aaa80f0a340ee53e785fa0b8c8bb53b5888e11142ba53058342072a6d8c71506b536b600f81429b5330bc0b84d9f8f5a1ec46cbc57903d6228a418c8310375340e0c9875b276a06ea617c1fb10652ef602b8615258d2d460f5857894df1acc4684a6d977a30bc6818a6f14da2d441078da91b3e035434984c31b2e117405980b527cd36a65de8c2f1a06) (q (ReplayFast.packedGroup 6 0x6bc05f46b389563ab231ec41f0842518c69083350c7a12ac774463d8d660cd41838d211ca236cc64a9487061e088c31e8f131dea51dc21f86b704c63b3447a866311a218549658f188c7b0c1c1878223087218f47478e870d6e51dc3be8e7f0dc6198c47a88d125961854749463d88721ed43de8791060e10843e0803b0c7a239435b80fb28ee4b2c3a88ed31e060ab43be826311ee23d46ae8ecb0716345a47bc421084610746b394731ac923969658f3c8c7b1ed43de8791060e0c3c11187c10c5a185413f872b0ea218f435b8ef928ee1df476782ad1ab918f621c86e111ea23dc46887f90ce618f2359c335060e39446d98c9500f6108c20e86b31d363bcc4728e5328f239ea729c16b265934867288d211ead394620f84210d860cf417f4d219b663254a43841f0f6a1f0420e86d11e3a3a5c7a0803b01f61adc7288eef064e3c1c96587511a423d42728c33528d136ce20f84210676503a690c72b1a421b849ac8122992b01ec64a85ef0bf63c649658ea4992b01ec35985f1192a3ac49658f54992b17dc20f84210d860bfc19e8eac8e8b11ec23646b385c23a94a0f833d1e4501ee03d85ff082717e478e407b80f6527a11fc017004a02ea0b4c01d017501ee359823f061e104c13b8e51061e104c13b80e30d6600f411f83230486210c4208817100e23ac03d8169061e00f407182770646090c421880700f6205c3a248e581e63d123a2c323007a03bca43841f084239bc73d80fb0d86048c18281af0d6b005c01280be82d3521c20f8421083a03bc73780fb0d6e4a4c09086e10dc605a41c883a30d6a0fe46d946b58da2521c170841f084210741c883a31b66064c28a857d0376209c43a83d10b661ad437144138d6608fc64a874501c600f472884131ca62394197947c91cb2394071830f121e39ea729c30f121e398a209ce51007a521c20f84211cae394c77580fb08263bcc36182ff060e090c7738843102e048c0d985051dd9395e01e948711ca396c72b8f3d1eaa104e19784130485396e210841d031a1d3c1e14e5181c60c3c0778e5b121f015c9724745861e09e43a280ef1cb5239620f8421121d1d1618782790e8a0cbc472474581de1d12487c6c306720bfa3a2c421083a398c73d8e730e8a0ce41de48e5861e09e401e9487110209140778e51082639ba440d477061e09e40778e608d6708fc64a948705c20c3c72a8f131d1600e4359949f1d06243c209824304f22392209c6b701f610fc1878223082620ec42188411156205c47584e509ce4a4c09086e10dc61c3c0a587590b1206540fc87c90e664a1448580571102077c3f9809f0ac5243e0718039121e0c3a741c0e305c21acc01c830f283e3c8c19c8ee9121f09dc1218843100e01ec472c0ef1cd101ee02b816b00f51ace183832f283d098e35b9296847f521c187841f084248fca4d940f0d66177c1838337121e3c4c7918ee91dea3d3421f82771d9a0aa411f883b1086210441f880711d62394a468e69006a098c77a82a91e46108c20e82db0d463a0c78e4263861e015c929841f0842038c03d82631d960e241d18d0707da1b72765c30f0446107c210841d1a123464130829911a1098e1878423083a098c1c48cea9d071df43318680921f108420f940f066e0c1c211841d007a243c47e8845048651e4741490f8842107ca078337060e526c2ef86b305c23b5c79b8f4d1db21b8c4878ecb0efe141c768490f8e4e108420e890f1dce060c48e490f807a4f144874ed9807a0c3c76c827728f93d3620f842305413cdea438421247e107ca0783072936177c35987bd03da1b8428385771e9a4b3c2518f369daf108420f940f066e0c1c01e947d1d070c3c13b82791cc53256187841f084209ec64a803d1d06503c183949c9d07325476b803d08720c3c30a827b08421074a598e5b00ae2484448889b1126494c40488450ff2099c0408907260e0e140b183070e4e0efc74154b3807a0c3c30a827b0892224c3fc94b30c7d3b5e64a8ed7007a0c3c13d949da78a241a76bcc95007a0c3c30a827b083e10842118307065e0bf417f80250d66177c36182a71dae527412082ab1ead527621c830f044620ec46886631ead3256170841f08423254183940f283e0cbc7454c95861e09ec64a823f28ee527264acc95291a39a2a59c6a30846107407782da992b20f43fc8843100e0c3c30a827b0846107402b803519293ace30980590c7e01fc2688454861f1f0c3da830f1d6552c603f94af91be18fa730ce61055639daa56c6130c7d52ae1e48cb09db31084779923f1db13d1607d841f0842521c18286c31e8952a607180b8a5cb00dc22492e500fd529e2798578913b227441b54a591221122428c7fd1141199e33388512605528e009824ca94321bc419549f8846107416a549d9d9a0aa477a549b883e1084a4cc1030609525e0a59429292b4a040b75467a8ce322aa23c03902d60a0ca2354938bbe1c1aa48c03d28f9519620f842108465194136547da78a090aa32c01f060a1764137546180b205ac040541f883e1084791946f1db94f6e9e28240992b01fc64a863e9d93198c468430f9cfa0c3a763c01308993b0e45788a09d8317cc9ed89069d7f16c406681de9d7b03e418b94609d771ffc4214eb9a83e38242658b649cfb108421193108a2300e4191816b28c10c3e1878e7d0a22) (ReplayFast.packedGroup 6 0x223e9a792cd111d237e46f807eaa0b041c27855038e221cca868d50321a2129c8675503894a12bc86e4d23aa060ffc1f38d22aa0734641f98d30aa03029c05d54ff87c64ecc0d380bea9fb00fc05d54fb98fe19fc67254f980761ae495954f780c611aaa7ac86105e553ce35c80f905e553c665f840d17f9523607c948ca9df320c5fd840518e553b600e82a28ccf10f43334263865a098a75ec0391d79511e1919446a87f07fca1f4dbd863636f2a64c1092991262e0ff898aa6bf17cc9af54eb81de506aa36c03928d953a62f893689d37107c74d4ebf88363afaa16c72328593d5601a8f5491030a0444045b387f216caa12c21328494e8e0fe93a2853b1db414e492188722482488c2211221223e3ed888ea6df035495d52498fc64dba2dac5b52491539ea7394e915520fac4e354e987da10144d554e795222afc1fc89aea9cb012c9c254e38aca1262989c06308f24c4aa70c6190c361f12747c61f1d1d52163019484a9bf180c94354dd8e220d6aa6dc5971b1153660d18576a9af176c2e98650a9ab01ac23454d38cd2126aa68c62108d5533e03381f4a99b083c06881f4a99718541325073a0e6465c1979030a0e70c6418b9072a99307bc0f694c7a7be0c0aa62c5b901aa07d2a61c20302dd50b627b942c9317160c2de49899312262c2f454c18d2e17a2a5fc5c303c207942bc94bd8f72228aa5dc0af0ad21262a5cc0a7054952de3d887b90f1d4b060c983f10fa607fc2c185bd118e230c462890510ea20a439a92c1063606e2a5ac211086952ce925818ea93f07fc0dc53d783fa4f5aa4ec7d32851526e01c832f1e6d523635c82f08c7b03ec31e548786720c02a3ec4cd1a654cb607c831726594a2e01c928b048551e645a8900a8e718241a18250a8db0c8c1215307807e4c1aa34c6090686493a983c061260d518e01f806101de024ca30c54b011d50d605382c1053d508e0128017016d507e2648ccea79718249e553f5806651829b5c32d26d54f761af83bc8a230a1c2f983230a220024a2353cb808609329cec0ef01254dae0d9877f1e6d4d7e1438242a6b300ec224889110c203e41789431265933c66788242a66f1b8c01e935ea64f029c151530781de023a452c80911494bd60c080ef266d4bc633088d09d9308942f68ec8a5cf029c05f52a9872a4a860b7937b08554a5e024947a8dc31adc370492780ae249a942c0fd05e53ce62598f389eeb18c44684f578c2a015c14082649eab17cc95042418be609027a8c181011d3d3610587db25ea10ba7a2c10306053d060269256867f1b0c081833f060509862ff82609e7b005c9934f3980b6185c22a4f378d6e3bbc9494f23840a3c663e985bd267a1cca789c14b040a1f349b585bc9e070e949424eff8e4e155a77cc5cf05492fb602b87f28a371ff444b451981c60b5225cc6c3060512de28d8519097212dc95e40cb89a62fb2064c0c901961fca779c37b07813bbe9ac86e29ddb04fc0e54eeb819a4f72774c7030f1d3b6676c8514823b4bfc08e4ee7819a1a2ca114ee18b6a16e49704edf8fb210a276dd3c70f0d39ee35c80f90892224444d889710c2206473d4ed9888e4b9a76bc32f04851e2e3e6878a9da71dbc0d583e29da31f3c3ac93ca9d9f162c397933d0b793b2e036939c9d6350d46274e9b8fbe4aa2749c0f90d720c6c09092f105e53a4602d82649d1f0b0496b4e8b9d160c6418d8f5a9d173d841978f749d0718742354e818bbe0a9273fc8ab102122c645888669cdf1efc3584e698ec615ca730c2a31ca7175c96b4d758ce212626b7c18b02f607d26b3c61300b21152646c35f04e523de3b2879091031854a0c46418c261902209c35f06010d5e391942c84c300f4122425d8d6601ec12e8d6f1aea098418883171d0d09866ba85ff007a0984743888101f220ec42188ab102e048c27b85051df2398477f42619aea17fc01e830f08421074440883b108622ac40b826111ee0d5c20980f9024604840b1946d1cd1104e187841f084651dc73f83c91919098601e85ff1102210c40b883b108a35d413085050825098638188610872108c20e80f9024606cc28284f71e721af417982f107920fe41f58ed104c2359a6bac5ff007a3a0476d83291102210c40b8e6f0366141477048f7883e079c0f68421083a23da6b7ce531d0523de47b8d6f1ae2072c2d283ed1ae93a0e2ff803d278a220273dc8eb1ce70bcc46683f90dc539be09180fb09ee3b7a734c4f70a0a3bac7768e618b0e394272dcd650e5d394e7298e81065e3b92209ce91095e3a5a12ec6b300f63b741878e8b04ba0d5c77483170072396c20988809cb73b7474580f9062e00e442188170242058c210841d07760f0c37e835084bb0c3c211841d04ba09e4a3c8e6884bb00e418b80f904ba3c8c27b8f130d7a0bc443288410826090a12ec5fd0d72090c17888611075096e111825b04ba4b1a72bc1fd27e9394e18c83171d35394607e86bd09cd0a9e75f88d884c30c3c111841f0846098412f88390fe6197404d82a68017002c179488188461074121824511020b526d9c3ed19e93596446890c9ac3108420e83ba991b358412a8c8c91cf23ac473486985e621a441c4d218faa1cbc486888d085d32563ea842e9843101469148f7883e108420e8d6f1ae20fac610463d8ab6139a03dc07b0c7a1ace3598ea491cb)))) (q (q (ReplayFast.packedGroup 6 0x374c1fa8d2aac5358a420083eb1a3558a660983e91871584e0c98e569d77028475d556faade155aaead2352ba9580e3ea9603085d30f6b098c1907d230f2b13c019004e02fab12cdeb09a637b2b11cc5527ae3772b10c20303fa2e12b0ecdeb2c3a37b2b0fc7d9085d58762668de6ac3704fc1a9561991de1aaab08d61118760fa460b56178fb21aaab0ac6f70ea1584e20083eb1a3d584620083eb1a39069e9a381a726394e3e6ee8e19271e35a2b07d60f0952127c8e9560fa3c612748ea4b87a46a080c0fe8b86ac1b134c71b560bac160fb42028c3eac1731a41f58de4ac135374b03c1d307a11e3e2cc878eac0b133c6f356039aca1cc2b00cd652a45099e02d8266a51f1f2494755e98faa57a2affc40b1bc557f62658e30abf71b643e48207072e515cafccd6528514c269849522988b160462255f7a06e45a418b90aca8971b442be944aabeb23e43c152f1a5e220ea5a3cb472bea2d7c1ce8b12abeb0e541cb8b1a968f29b45a383a3162157ce0999320ab830bdcae083e0abe31c441c5952aabdf00fc048550b83f2045ca8555ed87e630e2942c6b925094ec63dc87b1276157ae56584c7158557a63e48dfeab6f56dc5f155e78faa10aaaf2c3ed1871578e310846ea94f529c2bd55e18f2214143ca55df8d860c02aeec0d5097d31762648c5caa571f54a9555db81a201baa96c7d52a5957661ce958aabaf37b471383a317c948d610581ff040a2e0a6c8cd991b2616046c84abd8c42119a52cc0d102b601ba4c0c981246a29b41d189769303296455e839d130157565eb81f9188d4a860a592a0aba71f543ec8e269beb37d426984c91be5569637f94b6a7e307f41fe95a527e206d2ae8c0a5014607d2596c4d5098e2cb2ae7c04b016d5736033846aab9719ac15155c985c636c2ae3c0ad03e904a69258129005d57160e080beab870bdc98e95c183d20ddaadfc66925a956f6009801d017d55d6aba8dea956f2adc2638ab2ab771f242c585bcab731684a2645a38b465132ac4c6d90fa65622a1fc44726762be2839c58f20e650fa45cc8b9111556de2668bdeab6b012404c44ed8b3613b2ad9c7030f2156c62be8514ab5f282c50485e8ab5b4fa46385415a82a5102ad5c25528815056a0a942aab530f9c63855a7804211aaad2c1fd07fa10aa094c129031d550e08b83fd03f210ac443888b03f620bcaa155a382921c44a4a55a1872a29b2acfc4c719f1284e223844306ae284a607cc0f181a0fac6794c0f87fa0f9c607559d86ee0dd40ad92d6ab370fb468341a7834e0a8aac6c7cd022e163cac65541aa8220ca687cd0f245d56661d18b7b0db2396aac5c7c903fe562aacbc81f0b7956560238142ab27068417b83e0ab2308ac1178374ab1f19ac993558b8816562aac6c1f90b7a231c46281fb1052550eaa1816eab17163c36c9589aaee16f2ac3c7b90f621e42ac2c6190ca5560e01a92b11ea9530634d94c0ab0330642028d5aaaff006c01480beaafb102c60844ed89da5362940d28129854a8610192a093fb111c2218a1306ae27f2950c11707fa4a82abdc96d12de17a2513ca25144e17a250dca19143617a2a81c1c3017d1e6e17d83768e6b0e2ca8147318e6a1e6c398557981c207d2abbc8c7118a241447c872f26131e849845575898e379aab9c4030746245aab3c90511f21b64ab35563aac6155aab8d57107460e5c5d05571974e0e7467a556f89ea14b2ab6c405182d55ae69c84c71a6555a63e4858b040a033c3d08eceaac713a41ab55558c1618249065495a92a1cba94ac2f72529517e0af837aa4e713cc2bd478b83f21f242c792730f154b661d78750a0e74b642de4b79a0e65554ab190f0914b0164a2f88a500fd06fe0df8b78aacf1e143d0872eaacb045c0b7556386360cbc853556185ee0d42aafc20f298955762c78405111d553e0a483912a9e540aaadc2f7263955660f4837a9c970524a6e47f780fe20143fb4e379c6e131c725451f8e1e147a481c8f91205555e0a4816eaaab41cc802533f814a17542e980b5267d4f1e48b93c7282d237e02c88df2959554e0808160aaa30f540fa4c2f8e220e44399470588961c143064871985e05ba411c8710292208aaa6c0d52a99553e9408170aa9b029405494c52a4a12fa8e4c7810efa4722aa5c4e90aad52ce2ea85d3296555263e9817125021cba411c82302e151fe0af8378907f51fc41f4e918c2e3a4293ed27d2881551e0fe9545880a245a7b7c4cd18f93a2e0ca8831282d07363a78658837f08c47458f6f062e3eba0dec1bd039a06faaa1c1d30371550643794dcaa7f36745a784cf1b4d54f62ab84f30a5954ee6f68dc507122f929e0c7d52781545624e9514aa730e945ec5537973632ec1c48ca6a783080c9e04dfb972a045c5ff4df59bf6131c6fa553583560f92868d0d121c2435425190eaaa6701b496b55318e8e0f12a8cc0692a3154be30a8f57108f211c31f4b799d163e0a5b7cb6f098e2de2a96c2032a5710aca94cd650e65549e36c9428aa4b01ac292846caa471f2436c872eaa43005400e8094a57b1c440a492bc9d6f004c75b551f872a31caa8ec39d18d9546e3ac88d4aa330d94139551790de5102a8ad2d521c1544e10f81f4aa2300cc7bd550f87220e94637550d8cf23412a85c16f03a606d2a84cc6f19020e445c655078202050a966c5a50179) (ReplayFast.packedGroup 6 0x3d6479285d50ba6173c2f585a92e024dc42718031006e00ec456889f1d6a12ac24e8e991e56396473c8f3303925c2405492d5005e03fc07657018afa173c255849d2e013d6679284ab1eb15c1e15a82d89eb317ac7ac803d26e25c1ab84c5b10b5e014c03184531e555c1e25497069eb33d647a95707893a5c1a9b8c44926e2138ab83c5cf2e033d247998e9d1e853d663028eae8087010c04a40ed807e4b3c25d80a90ad207d407680b884c7072474682631ded138e35b85ad0b5e138a7a7c0ef0a6a0242792cf4f2e023c927a7cf59095a140c7a75705814602a44514eb58b6216bc75a546d850a51b2b81c7eb25355c062558f58adff17fc487c279121d0bc635e82f0aa831df42fa868089a313642688d9a81eb03dc07a80f92a8116562ca821cadfb108438c87c49e07080403c8f029aeb02c46ba56f380da5bcab7dc6490c8617a2b7cc1e509855bde00c8027017548c69188274adeb2ee403c8b48ade718a423556f18bae173c32b56efa7be0bfa6afc5fd1abd5bb65ff807917091b2683690590946418a362c6c90d8a1f12b75c483274d1b0630f82728d7f1b0435f87c4abf3081c3ea95f9085d5ba63b283e4adcf4b3c3b6867107c55b96103840324895b8e32786b0adc3081c1f49244a6ef03349bb5265910e22dc28f84cf295a499446e537b873e4deab6fc7e9076a52d2b6ec70f0e655b6e1d893acadb307c4261537b80f250ac9bd92c48a3f052c28f56d785b64e2606f869f2d9649ba3dec45927251cde1d192c48b73009c24c4529a712035434988a326de16e43ef820f016a1cdc294925b0d6114a62dc86930f7a1f7c35887df29be14a239bc7c10c4a1cdc91e92cf03ea02142da47378f6e1f7c2e786b10cae1cdc3c85389a6de1a4c3ef93888f7b1f7c48f87c50ec64b3a294c7bd04ba07243ca40858a5201ac2364083810a000404156d58bf6233435c8eeeada734941d08d3cada3119c55e96cf8c4a1f12328d4e10ca15b3611582caad974c2c16556bfad7e3332033c06708d15b260a9818ead8f1a1446a4d659aca10a2ad3c5dd2b4d5b16b618cf71a4a0ffc69f56c3ad8636142018d98ad870fec2048df0ad8304d40e54a099412282c01756bf9922330c6658b2b2bf632d26d9c2ad219133ce6798db31a095af60318092aa5354a42174edb87fe1f3c76d8b7aad770ecca5a5607910e220c43788752c0e0d6ab5cc6f52d6f16943cb56b58f721eb435856b38c8a192c06056b18b4a3b9e3818796824b192432180c0823f3b9ca104003824a000c08f56af81f603e48c04bc5873e0e1c5e2549b8bfa526a131c5f504c5599e2ff9666abd31f4caf4479b8e3a1e6a725c3911c954d7e01a935e89db1d9c276547f8e4651faa99c6292a6512de2d884b690d3089c4344ecf8f923b3a9f5c42327d55ab63818352ad231a7c34982d69b6b5a44b56838f074236d2b56cdc7070e37bab55ce211c36160c62b56a98fa616f2b53c4a12359186630c86030ca92b7626984c915b95a9688c90cb04f647d2b51ccc909a6331ab50c10903595a7e0b8937b084d5a76030965ead37141c1a856999ffa404413d905699a33344a0fc4d3283d5a5e1d08bf4ad2b0cd41bd56779bb613246ef53c5989e132462b512facee4f141438279225d188e311826e9b7336e41c68bd69b7736ec1c68bd8ad27441c7d8827921595a4665a8ccb07163282b47ccb519960e8c5ca568d8c325a2e3028654ad1342e41559140a8fb34eca3e8d38ad0f17cc02c92b0ad0b3e8c13f8f84a26331cc5c683a319013e4e8988fed04fe3e4a898c28904fa44c2b37d685217659bc7c05685ad0a59bc13b8f92ad0b3ef413c910e9edf3dbc63f566f850609f48434cd199a2131c66e4f6f9ede31da719c4c91c655846b08913121de09e47f65611ac223e0413d8f92ac230a1cb374dd3ac22374ab41cc072d03100463f567f997230142008c7cacfb32e4652838b19bd56deadb8be4acf714cc2335679987a34b2b3bcf8f1efa09ec7f3567584324c6ab39c28304f24442b38c05b258d4f16874828121054d26925934884c309842ff803d27895976b2e83c2acdf421c14090eeacdb0e841c78d08acd70d4cb2ec35f06a142163c8850f0f293e468428f911efe3dc413f8f769f23597414282771f215976b2e8fbaa10b59ac144827d05064212b35d66b20f60a0485c566b850e09e48865669893a12ac7ee56678bee17c48775665893a12ac87056638be617e42ff9208acc31274895565f8c464b5ab2ec27b1f113b0630a827b1d814ace01b92b29f571adc35c8faaacb7443c15590f4ac8f09e4b23507fa1a641fc1408f7aacb33e8c13d8f84acaf1adc3715655acaa3f1c7bc827b1f155956b2a90c9050241f2b2ac279050e445ab22c2792c89594e66084c7198d584e1f59612ab671ee43d895b2aca31a5c96795dcac9f332466084cd198d48ce9198e20ac9b131c705564b999213246605649ac920a041439076ac93426413c90fcac8f015c958564580ae590e2fc92b1806a4ac41215641a1aa58fe8ad82a923b158f602c8057224d58ee01d92b2ac7300e47b256378bf2090a894c4b3225158d62fb92e8ac67421415590fc9ba7374c62356319f2e0aac7bb5629a27e0aac85755d5ac52310c69283f51ba11a8633586a0970f2e1caea562f89a637aab16c4c91a6558ae42d8eea9ba7)) (q (ReplayFast.packedGroup 6 0x39562eb85cf0ca5390e2ee85d50ca5390611696cc9c7f1c641bb4e3d8c06187423986569c771f540a592812db9341e028860b089933a603d8edd1dea33a41e494771d9933a6683830f083e108c71d8ce904aa31c2683c421083e341c71dcef528ea3a941578f1c9c13185431f4e05883e108419b82fc9bef1d0c9c34d9f8406081c58b4cf1910e241445b81fb074613643e9851f02965b74a4e937b285617bc02c926497df054c21087c5275a0dec1d483d929912d46026925a9213088cb3848ef89a63502459cee11e5e12847a548af88fa4d12454c5fd19e2595a453c7cf072e245c44395671109228635b84e690632e6c603811719311ea61c282e30e221d6c3d489012a451ea643688752c111e962c781ff019d1be60d182130b2e072a374c6f90dd217a23cfc1ff271506960d481a48ecf0ebca5a41db90621e1a027c1db0a0a013a0edc04f0a12076a38dc3a70fdd19460d5876f07c117161dc930e8b630df421a41db8b62076a2dccb2f09ae33722d8c4a92e01118e34d8463098506960d2802e8af707a40f894bd0af516a69e4842a8ad316e42f441d1897a12fc3df81f10a5903fe25e84bf0f722d42076c1ab2775013e2b485ad0b5607442988e190ad2074429885b10b56382407680ff0ad2074429885ab009e12f42218ac90b89013e07680ff03a214c402785a90f621ee43e186930a6613a432885731e62140c38d41d18b5e16ac2b481d10b5e16ac70985698a8615a238dc49d1e3515a6297871b0b2615a238dc52f0b5a16bc70880ff0e36367ca5f471b8a5e16c42d78e048b8b12f4451852108c607ac2bd84e38ece1dac2f444538d26228a07fc0ff009e138c2298f4689c7138c25484ad29023c7a271d48101fe076e7998f1683a3013c2a5854917de39042d785ab03a20e9466a41d18b5e16ac0e88df70f4a1e7c39981db121223bc2718b7300f23352271c7a90f3e16bc2d58d4905a638fc33e86aa83a31e940e8879f074654a2229c4ad1ea5114606a84c281ff03fc2b2850308a21c6c78a44519e4a013c45080ff0aca22bc27184830a06114c454845088a73c2c4538e6c88a316c42d7845108a61714000805926e239aa271c8af0b6216bc7948f3f1c7611fc78d85fb26e2138c00088b29c773cfc4578f290b6216bc73a805909c622ce7618452915f11c423c84771cea3c6c79f88a7806e136e2fd937081ff136c07f48a189b616bc2d588a10b26384a450c4db0ad316b42d78e1083b71e940e881db0f3e4a0a26dc56909b64b3a2b4c5690a0e22842558e98914315a479288a10bf600ec9b848a18ad2159438dc4ab1e8515a626d92d50a5e166429885030b5638942b48e210cf23c7a2b4c0ed088a136c02785670ad214bc2818f1b0a6216ac564871b1caa166c29985350b521a4c45087c5114e038c3f685250976544a38dc61b0e3617a2450c5670a5e140c72a804f1e3614c4299853509b61114076869311421ebc9b988a7adb254f2450c6930b5216aca7087c50e36148c2f4936f12b1136e2eb84db0aca1244450852f0b6216ac2cc8e350cfe3502450c04f1e4a16c42d78f531e86140c78f85fb09c622b444f9371000200dc2298e791e56120ca7b44db8b5a16ac29785311c31013e79285ad0b5216ac316804f0d4e12ac45088b3115e39542508f0f09e63c5426d88a70a4638ec33686690f8a16fc71e84590922386271ec5311d7138ee2928e550b524b5496784bb0ad207d40e380bc914f3c3c2d785ab114e4b3c2cc85931c861df477b48a78b6216bc2d585d70cd2229c248846f1c5a165c75b48a78b5a16bc2d58e3b2e2238f226dc6a701c616c42d584e3115a229c26d4e71858254ca459c8a101da22cc23892869167013c25597089143013c25588a12e1a22be02780ed1e4a12b402588b29143013c25588a10a063c2a450c04f1e4a12ac75a88a1115e13cc281971291671134238850309ea3c9c7388f3a809f3a9c0768f251e5a3a5445988ad108a227c75a8f2b08e2113402780511d3239647574e959d2a3c92796ce791d5311fc9434ea79e3e3c942f780ed1d4e4dc401e92c91d5d3a9e2548f4309e63d22738ceb51153228445784e284c701140318f4e81db03b479282631ce2182c75385030d4e1284256804b0b6216ac7548f2d015252a442188a9254a136aa54d2ad1e0139c61318f251ce203b2a4dc6931e0b1f943584e719d4e39c428184ad09423cb4778c0a9253939c625685031ce13aae031847501293a9e3058eaf0bd6142c74c8ea7065e51b49af8ef11cf20634077847f012d3a9e41d88ab1d2b138c27a8f429d1b011423a96bc84c703b430586031d563d4c2e78f2504c606bc25684a11e8e3cc474e81c91e7e3a54782877d2935098e076804b0c063d4c05f80a909423cc2076c5cf1e4a16c42d580ed2e1e3c7c2508f0f1d3a3c5427188b3115a22ac42288a711ea098ca548f1b0c0a3a9cb8a84db0cfa24447468047270952a679280ed2e1e3c7c2e784a11e1e3a7478a80a909c622ac47a8263115a229c2d885ab0c5a1a9c30684db009252a2b8bc45926dd5c5607185cf1d3a3c5413180bc9e9f3d3c72f571389c63c52b88c5bf0d615c3e0769708ae1b12b478b570b81c602f2b84cf172e0312b478f4f59815202ea076c0ed09523cce2558f4881ff16b42d785ab01fd3966197935e81ff38442a18e3a81db) (q (ReplayFast.packedGroup 6 0x1ee422281eb098a1edc22381e90a5a07840c887ad0ea61b442d88a0f129e4d3c20288c712ce27144da890507465272507c7cd086a0e9c55785e50ba617842ed899f2af627d468740cf8da200a42f08a9f019e283c55d894f06860cf4151897f2e660f741ef81e10f5a10d254fc7cd0b7616ac2218445088e163ca9c8967138a03b49da8573040a26b40c881e903d61edc3a987b9082e131429689b3136a052c38782a713462aecab983a31cb50a9e34582a6941f00a42f080cf15760a8c935897f8882111422385b10ea61d642b98af7137226343c591d5094a478a067c445088e082c201934f019e231446787530eb223e44468573153e2632065c4b70da214142c581110f9a110c2228a0f12fe4d3c2de894f0412081449c82d32bba032a4bfd4930f9a00a42f088c5119e23e4446897f040a2a7c55d894f0546517c0d097290f0e4d5c9354a9f880655ccb8e8af692ff524c4c687590f0e0fdc201897f129e29060d0945e94471cdc4a74a0fa9261f342f285d3005217842ed801b088655ec50b82050eb216f446288f90f0619e405d8a2326de131c50744b78a0a12dc09f90491482412ca498581142d2906a4987cd0da200a42f0904b0b022bdc4c68205292a0e8c55d894f1482517c0d08a9f051a0a8c80c54958886111ca4b95a315d20d5c5415049a9261f3436880290bc241241fb84031576253c151945f03422a7c4bf87590b02081481085bd055a57d44625049a9261b443e685e50ba6178422085db088a55ec50b82050eb216042de90552e6a417a25bc50d096d16c63d280cf040a259a25bc7cd0b76110c22284470b62411c8228e852092412c2c7953912ce4ed42b98205032207a40f587b70ea61ee429684c5136a12dc4d945b18f9a1b442dd8441088a16c4aa9905520be52544b389b9040a1d642de9735918a23e42528782a92b111482f844120aa1f3436881ff081a16f446288f9094a1e0c3ac8a168b631f342218445088e03b49da857303c207a43db87ad0a5a16c41fc83ed12ce27144da894f02960814387843506fa52522d8c7cd154e25fc4d68a9b0e1e052c1028405292a16c44a75733881a0fdc4d6573185a6256ab97c96315662b9ab96c443088a1334aee8ac2ae57101478546838d0612f2b94c75b0eb22a7ab93c5a113895c962d089b0ae4704e41d98348ae43122448a571f8f9e10a2b8ec7590f9e1e1ab8dc1ef0f894c0e38c8374a4a30f24179925126055c660d083dca87708842fc866128760912b8ac02929d55c4eb6d82d89e1f0bdc1ba83730f6e3c3ab88c2030faa4efab87c3251ea55c36101960284cf185c13357098f6e1e4255bca8f06ae2bc24faca0f019a27d24f6c9f113a6275c4f683852b152abe20c841b1469253e4a78aaf1567110c22295dc955f2abc55b494f95760b6c4a796db09962acaa03c3f7280d2abe2a18aaeae0306bcabf56db88861114a505553aa72554c4e44abbac120b44b0482cd29da2acc2648abaadb3166ca4956cd9e663cc2b38c36704e52a4e2228447152603b45635667950a0d5c575544f8cf6513ab31c1e108695826014801b0175571e28687968f03584489787812ca955e6108931aaaa7554c582556793520d5c4da55538b062be2aa8c7d10c723c0a734c445088e39a2a9cd5390b12163c57a5539937a16044dc5529827e1452a89c2f7069553de014801b016d165e2cb9492a9db1a7c221844501be1312a64c1e903c6072aa5fc1e5059552f622184450d261312a54d26b23e2452c15590c6a4d752a493590eaa9530aa41579162a9431a4c25e549383464ed2936c0df24d952461068133039551d617b8e3ea8bf08440e55111841a509a880c3a507422f72806d00d06563cc2806d00d20120c547fb500d86260cb48554e93a01a44447499100a7ef0bdc1e253e1875a4d029edc1930b1a0fd43cf53c9899a33022b5c56b0a29327e1ca8383193d4eee0a4839128554e2eae89578a70f3b4c66b537b873a323a941c5ff25054dce1b59550a6e30d141e2530fa19e435424e90e0a19f12ac25090cea54b173ca4950d3acc6599c86a85ed21a54a0e01e93da969f369c26a8b4e91ef1f8c47b52018956128490050a7a00a0c4c8534df3899637ca940c4cb199d499635c82f2964f2ca41c58b2680170f24005829a9ea717fca484f4f8d26578a7a5c0d508a523b623c93928d5723b43554f4998ea2cec03c8ba89e8f1c8ca2f4f4388b2114279fc2172d913cee3368567093102c6058867105453cce18c832b065e40a2798cf31062e0ca48be4f31a0a20c4481a4f2f8e325b6a796c1492942392a745c5891d153cae3498465098517163f485c49e530e249f64f278a1e0d42472c8e511993c962ec85d10cad3c7e17191688b6f16dc9f04f1da7be0c1278dc2c725ad130610d80a909821f0c34d954c9e2f083c0e54e538582394c45f4f158832052441a4beb81962fcc2648bea8197131c0654f0f83d20f82785c7cf032a162472b4ef78e3a0de41bd82fb07893bd63d083d09dbb4bec2424ecd84fa0a043994ec38eca4bca75ac0570be24b92757c26f04da175ca764ea7849243323d4c3f30f511d9e3f487669d4b0a7c05595c69d33175c2ef83032b393a562d0821c9cf3080c9fb42f181fa0bc273ad55303e939b62ff85f3236139ae2fb85f10bf648b2700c3a12a712fde5fb839f1c01) (ReplayFast.packedGroup 6 0xd341be9333285501c63e685bd0eb2230c2d58443088a131c57294ed149a106c007c68311a9001610280cf0f9a032c2dd85ab0882110c2228447000a206c0fd88b5118e16f42be8515027e2a7ca9c80ed276a15cc07f89ad03d21edc4d994550a5a12d428f89b4800b081406787cd01960c1c21b844108861114223816506ae0664038813f0a2a15f42cd85bd118e230c48288bd000a1c2c386870f12662ba400787310dae075ca15816f006603dc40888150fea234444b848b0892516c8fd40f782464a4c0cb8560801f1c3c3d082050f9a16f446288f90e521e0c33f8a12800b08143e685bd118e241445b8443088e0d5c22084450e6603dc002800f0446089c49a893302963c4c28f942b0246204440a87f5112e359c490848922fe44741af91ac81ef1f3410285bd118e241439786d70da61ccc46188bd116e10dc0db87a30c1e075ca15816f00660764a1e8ae90ac2157c07b848b26ea048a0ecc0330c1e03ec94988110fea22ac46884e50d0e359c28f41d7886e074c0a5814715d215849cc84e5091651220dbc7cd040a16f446389050e661cbc46188bd116e232c2d581d7091e06dc0b881d902960992247c2050f9a16f446185ab02de3c4c0ec8265aa362ba20ebd43d15d21d642b081d711b106de01986d3118e22dc46584370882111407d9293102220543fa88ab112e228427289210eb2147c46c80591ace3c3424787f280e308143e685bb0882110c2238a9f136a052ca15816f00e2044428a85570afa16f44638905288a1cca0ccc0cb06fa0e944cd813f26ae0d4a0b2c165074a0e444eb4165840a1f342d584370882110c22381990a2a15f42de88c7118624140b288bd277605c44d4892f028a074c0ec814b028e166c53f8a830a5a1d649cc85610e12235424581b70e5e1ccc30784e50dae51220ccc111027e05bc0a489a882cb08143e685ab060e10dc220844710de05940db819902921c447258c2f286205bc397822701f217bc140861500ae044401992930a2a20442be925310c223442de94cb04ca230c344945483331f340b281b7116e0c1c2208447135204fc28a857d033203ec019812310221fd445584e50a3e5b742638d66836f1aec369872e83333c4c4dc416590de22dc1028307287a05940b781491371059610287cd0b5611042238111006614542be85bd1186233c0db80f702462044430819902ca066c4dc82658e22392c932872e833310dc222844701da166c4d68929135206645f69430836f22f42be8033088a111c2b0816501da166c4d68a9f135251543998e4b1e2a50c415d860f01f2015414082650246205c425416595d214c456340cf8196265c58682050fa6033c2be85bd118e230c46781fb116e241444685b11392166c57c81b7139204fc183819b15561ecc578943d02ca2a3c17b834d074e288a0b2c4b70fa608141c893bb185e05940b780330bde3cda3d9c53115ad16c622284470b6206540c98af901da2aaa2d8c997040a2c343e980cf0afa16f4467888d118606de4cb84b7161a08142d581b714a21cdc55d41b78836200406280cd2e5d033e4cb8b0d019611042238515022204fc4e480cf118a20a40db44b78886111c0a58149156d06de4e485b1040a12dc0db45b1832206549da8af8896f27242dd85832aa650fc9da8aab032228b41fa81b4819f1f4c10285ab08861114223898b15f250fc9da8573155603fc0c881e90f6e1d4c20b8ae70a5a133c2668af112c62c2c0a5870f05a20a9c52840cb8da2032c4cb8b0d040a1f4c067850529262be425b857f0b79033e0658b0d0fa6265c10286d11392033c2be85bd096f231c48285b0819f033c55d8a51096e242c2d8c165074a27c225bc7d3040a110c22284471196262c57c93b50ae603fc0c881e90f6e2b9c75f852d02962bc20b2c7d30886111c0b240cf8fa6081422184470746033c0b2c72f293a1c4455b40cf92162434465888d131610aca1f83eb1555032e36880cb0a0a033c0b28abb096e267c2228447080a55742c785b107461d4c3ac8573131912de2228447138a10142c785b10ea61d642b98af682cb12dc0658505019e1f3436885bb088a111c4e785732aa605944a79235269e231c46288cf120a23e444687b3138a2bdc202971c8f671ecc4b38a9f07461cba3d9c4052a8a5c741d1898c82cb111c2228573019e1f3436885ab12fe27d43d787ed02ca26544c6896712e6264c3ac898b07f2106c34288c311aa1c3c38887b312f505963f68447088a15cc3e685ab0bca174c2f085db040a16f446189a307f206c451382050b7a231c48287af02ca527439787110f6626e653f853114f11ece221844706ae0e9cae08a9a82cb1ebc1be839102ca1ecc51c95c114691ece3d7841b245e030c06687b3152e570453e49a3938a268c4dc89c1153e106c3ac96c693eb033c4cf80cf0da225fc1fc94f70052178410c84350546280419c83de939f16ec50793b52aa625bc36887530b621ee43d685e50ba617842ed899f080a06c44a78a270f9a1b4410285bd118e24144fe872f13ea0e9420d89ce93fb1c3c38889fc93eb08142de88c7120a110c222872f06fa059421a922f03ca13144fa4a9f8886111c38787112acd283e3dc87530f6e1f342d58443088a111c0c881e903d614b42628a0f0b1e259c4e289a3136a26cc102841b02961c3c1534a0f8886))))) (q (q (q (ReplayFast.packedGroup 6 0x17942e987070882111c008894f0faa0cc410183fb139210ac954888b0222232c28a857d0b424d3c5824011802200a42f0842515760a8c06785d3003600149278a73161a051c4cb839d0bca1c1c222844713e20f0411980f7213a4254849908d07de0cb45558ff501da141c57c855b212d03de53980290bc2109455d82a314a210742e9801b249e265c016828d155604640a1821103424ecc1ee87bb06c203da08cc447088a109455d8a51051a2aac0768af908860d5c57885af13e208cc9aa84b70882145408c8199022e272410881a1036e076415690f2836f109455d841d065a0c6c85083611d4603de07b81f48333106c22284471ffe3fcc800855d056e21c208cc20503f22c142d089c8802300a42f0842515760a8c0678a510ba6006c002924f14e62c340a38997073a24dc2f28707086e110c222844726aa27c411990bd2166422c85a907b0db61b541468291051e095c12c8255155620e454780ed06ae2be4578855b09c242dc008850702323fe20a3c199019f001406781d7129e260425a814714da25dc10195731116232c0db8a670a86296a0dbd34f0b02557453196d91349051e00280cf03ae253c25a87cf130206dc2e9801b249e17943838147132a2dec443888b03f6232c19889c505ea5b645808da315ed0cc601684410036111c0d79543028656c217ac441088e5c9c28a852f02222bbc0e9c14b2985051e3e7814703a63594a9141d38bca174c2f085db0886111c387871113120d5c4bd41478db21f3c21b8441088e2dec1019599110e220c45387a10e161c3438881fb10d621d433a96351db615f428a811129860ccc19881d3028e088415585cb07a6219417a44b58f9e17942e985e10bb627e44b78a2713fa5662247c275132a0e6c4bb427587320e9453641dd85a602da0ebd57f005217842128abb054600140db85d30036493c2f28707005a5b6410881d7086a1fbc3e387ad0fda4ecc181923b13f228c45318a5714ce29ac14685810d0a19ec0ee41d786fa00140eb81b70882111433f8265a3b2088e24e91e683b300a42f0842515760a8c8a890cd055647e20ebd6d9000a06dc06785e50ba61c1c2f085db088a111c4fc896f144e285c3e486d923da47a42ad91f32aee168450d81bf840a56ea0dbc5e5005a00a42f081b71576253c151841d037e27e41fb840d14ae26940d093b304220f743d687bb060252d41b0942701ef008c07b41bf836e253c20e80290bc22aec15185e5005a008c205840907e6267c500821103424ecc1ee87ad0f760c04a5a8361284e03de07497132715033e2e9801b000a493c2f28707019e06dc4a781bf081610244cf854b026a075c0ec80f7044506fe01485e1036e2aec151894f0bca00b44fc83f7081a295c4d281a127660f743d68301075a52d20dbc3ff080627e207bc5d30036493c2f2802d075a0c048068a5a819f033c0df9714819f06fc067894f157600142e985470036493c2a581d904ca088c28381b70ba6006c9278445088e4d5456993ad1f221edc4e989e70ae61b6407b41b78046176c13a8f91036d09960ec85d30036493c01185db06fa0eb413a8ad304ca2b2cac589b084cb59544e941bf819e253c00285e50ba61c1c00d924f005a04d42a581d903ae088c1d6830115a6296c2e9801b249e1b645bc81bf13ba0a1c7534223929e2aec01185db1e7e09d47c889dc83b3174c2ed865683af00a494e41b7933627b44f340f793c6266c3ac87a4819f00142f285d30e0e151c00d924f005a111422380cf01da5b6418180f7247606dc2be931f2e0226f20dbc441088e061428a40f794ce4f544d240cf8bca174c00287070882111c067857d2aa604d428a40cfa63e2c045338af501ee0e5c36c971d1206548a002c0050a8e001406781998a962b5a067c0cf000a55fc0cc854b13b9066600281990a962b4a0ccc005036e0664104820b129e5aec3f6854b15a25cb44a941b786fa0e841c78abb129e4d54b5d87af275a152c53c4199800a14d40cc854b15890666b6c80050f9a04e401680230052006c2a58ac70b0216f446388c5120a23e4a4e86d1141219fc9ab941708060d4c1d9894e832f0e84aae40cf800a032e2a58aca800b0014b8080cb137a033cb6c8af4819f001406580cf15fa065c22296091e962b7c2448b050bca174c2f085db088a286c33f840323cd065e014801b129e0b4c05d41658fda52d2067c0050196033a07bc443088e1c3c3889666819f132456f8ab309ae256a065d7010196033c2a1852f1362150ca6b8437088211142238597027e16845688ad312622b1456385850cf21b2491392072442486c317863529d2137c24592ec819f150c06789530a8656e44d840cf8a86260c07196db0046006c0488ac3060e1104222844713625c942cb813f158e1454244858523fe417c7ed816b00f246ec7a9834321b9032e2a18ad6800b5c04002407187f24d2a007c7cd03fe41ca002c0cf0f9a032c2208447000a259c09f85150afa166c4c68759001e131c4c3400f932a16ac2f285d30bc2176c221844529da25cc20d89830a622acc4c489390e1e08242de800f1185001606780cb0882111c00289c5027e14542be859b15ee01c4577853115a501c610287cd0b7a230c46381fb029601c43d38715151603dc07fc4c715c903de10285ab29da2acc526895f018a20040cd8aa705ee) (ReplayFast.packedGroup 6 0x7e43e487590b1206540ed4181845e08b4b8c89a10bce1754517934707ba0f7c52781e103d607bc3d6840b086a17840c0848d0e0e0b941dc811712e1123611782291e624332172c22f045a5c649a383dd03c207ac0f783df0f5a10d40c08a4f0bc208ac0f487b706f628cc4d08a2f0816025451f858905c9060652785e1134228bc205841d0bce08a42ea822b0032541c0c085c50e0e2734173d11b219a09e47e542e5945e24b41178229004e08ac825905120523fec8078f3b0a1e0b9c17290472086122c24689cd007a17fc12d45e1934228bc205822f005608a400c86d914960ee44b88143022e3ccc7fd4095835602522edc22f045a4d1a2e9c699059515061d394b48a7b07fc94744e1800a049498043e18f6e1ebcb3183e0896f001405a93ee896b1c440a481fb10de24140b78e4b0e5e0444a1c448f8bfe591a223c3e107ba19bc9934445adba51e428f4443839202a49db44419c4a31542c48e18823b00ec07d811d08910cc600287690eda5bea16dcfab1f5e1af47f24095845e08b43b783e4805b037c06a82d48053057c391953c80470b4c1e1401b8bf61122002c0050a8a006c01480048037006c0028549004500a62a48aca80475cb4198401b804612d400d809505b600b4222853d08822aec4a7844305a625240148957128224e40a682552829110e2a19730888314f4002844308824dbc168854b0a9e123c5428a4504aa111a247c2db04164b1444381fb10de123c53f93a512f5123e16d85e50ba617842ed848f131256ac4b9448f85b64fb2220c0050c9e1104221802926521212222c02d004612d404a848f0889111e16d80050886111c56f937710ba07ec437944115d6150438b852d132205141018170891f0b6c002844314f2254c9b782d1158628f4066868b04aa0afc42e885b10de220ca2088f1158a14e45654445929e0b4c4a9402d95a2025454484b500360b6c002853d0a96153c576899315fa1c540a6942b103607ec436888706ba095452488f1157500a62aa80048047123c0718005066212da00dc0050a9a00142a4809509c2111456880230bb609cc16882db005a00a42f0801b13ba29e451e825526ae2824151855dacb641ea222c4e1004602542ed8273000a110c3a78ad113ba260c53c82d100ea28f412a8445224a0a1c9ab9080888b025453c8ad105a228f412a844326de2b0c2228635225217c42ae463588821114259911c8abb095416d80050e4e184c31d88db26ee1fd442e951708ad13863858982812b001404a83ab075e110c2238357091e1d3c2708ad114b6174c00d924f129e110c36d936f05a218d401485e105464d5410182db005a008c00d8445088e27745628a09147a2b0cb24814b07f608cc14684271526222c4418ebf10b64ddc14090e50aba437a31ac20305b600b4011802900362b14504814b0c691b6e4a7820305b61b6c44381fb0e1605c40a58ac48e17254c03c89dc8db7253c16d92c5096e001231ac3fb2d3d025600280950a922b4204ac635012a0014385843726aa53b499486da8e174ca40f894bd0db7123c4ee89830db601e44a946db85b6110c2228fb51f6e12cc5614095812a123c5054095800a152431a801b004602549ab82db0052178422082d105464d5434189dd2cde12ac97546d5886e1aee0f184348d0758c47de46758186131231ac54d00090b6e16d84e1800a123c2a6898285b70b6c1be84e1084a18d2270c48f09c2253a31ac005129e16c63f48597843210d229ec53d00090b6e24782da8abf1f74b0a455b8fd252d216dc0050ab60b6c16a837d0052006ca5a80b68ab72aec270c39f13b90b6e3f487e505b512de2a28aca896b2774247c549000910de38c837886671f342de42f58eae1d5446942a788360a9a0e8c71107161cba07fc1950b0e100472b40cb8406587a008c59f04390016008800501962c02002c005002203fc572895f09b25b6c58340ff802200144af80ff099e2c0207fc0110197150c5694005802200140658b00800b500400240cb8022110c22295dd01fd0046008853105ea110c0088445088e0744af5401180220ccc57682f509a6032a215c5f129d2184c976433385ea032c00896db098e2b6a17ac0110a5e150c56240cb80222bac2988aca8023004417a854701950bd617a80110a960cc64a984cf09b22b0cb6d8ad085eb00442a38443088a152caee95ea84af1f849c141d98fa6262a0ebc14b2e210046008957e836f167c3cb4199903e5aa208cc5ef10a22372008c011000a04649be8a67033213544a24199a6fa299c22184452bba131c52e41198b4a110422387032a51004600881191322135426389391566261a08cc11926fa001208cc011000a0464183802d0882006c223814312ce145436881991322150c4c141999cd2263418387d31316231c482949d091e25aa08cc011000a17942e985e10bb616942cf859912ce26444c687d32af6101ca19401182960e7438780050022253c3ea8203254204649bc8147873a07ec482816f065a1cba08cc2030faa0e74220844708564aa4443888b02222414465872f0da214542be85a50b3e4d3c4de40f7a85249eca6e4011860e00142f2802d2afe08442d280f7039653240d083032af2109455d9351002103de002957f019f1694ae34011a6aa3bca002c0cf145a00140678a73161a051c4cb839d096e)) (q (ReplayFast.packedGroup 6 0x6e60dc82d113be13344f441db8372277a0eac0c303aa2792061c07105261a5416881d5018625644a8829505a225442b0854b04560b44167894d12ba0e849628887120a1a5411482070c5a3e4435881db0785081e3ed822f04565b744aa87351e8e251a061c22b045a01c41498695059607c40f582cf03aa06e411782e514322ad456480c305de2c0c3ef96e92dc62a8457f87d52dc1030e03881b9052608ac34a822d059e0b2c06181f105ca075455a82071116203c2ed898f01cf01e407345db80e206e4149822b0d2a08b416782cb03e20b940ea854b15911586168802100325182177c7cf2dc90b9626782e515810bb63ef86b085cb2ac4117822b05ca3d1c1b9837b15b20df438c92c515c633c417642e5956229ec17282ed8a962612172c8f1110e07ec03c93bb15c60a563f296e28527075403881b905262b842638afa8527075403881b915b9096e37e834a846f03bc7e44235ac2e23cc76f41ef933a3c2c50a41dd940a2afc1fb8a9083ab075403841db845e08ac11687af0f620dec0f882ca83ab5bdc0dc82d12c4e03bc9be81d503b6077450f867f1611077633e86791451076e11485d504561774b08966f0e9e194a0eac9e90992277a0dcc0df0d3e3902038c07105aa589c0dc822903aa432c4f985e30cfa19fc2508a47149e430c29492d483ab01c416a822b037227cc0ed82ab223203bc0ea8fc883b701c416a81b9045a08ac87b80ef1f32075613c89cc837327cc0388a3b07d2100c51b85db149d0606327929a81fb47cc863831922ed01c603889f2813f166c0e54071939a06044b881db146601c404f8a37125a0e340f780fd00e20ed40ee8a2e81fb06044b88071004208a400c80fd03720b4c0ea893e81fb06040388021045608b400c823521ee09e47cc80fd011d08d611a8237125a027c51b807103b628cc14a829305560b942b082ef05da096a2b0c22f22f50b960c0897100e20084115801901fa24fc04780791f1507be1178229045608b48569169227a0b9488341db93e607bc1d38a2f139a08cc0f783a7145e0ebc03880fd03b507be117822b06ea0dcc3d786ba830308bc115818127c228ca0c0c027003206041dc81ef145e178405b81ef145e49245278181077217844f98229004e08ac16989cd148e19eca75966e83df06041dc809f03de28da0c0c181042e15844e645e1845e08a409983488ac3292c114822d071e12345238e430c7242e48a091cb055627ca246c7ed08690b9614a829305de0bb411b823504b50606038809f146e08bc11483b3145e273417189f304664282038c09f146e060417283a714660ed45258711139a0ecc4b8837d00e2027c51b8229045608b4b7b82d3148e390c3e886390e5a24044368e4b079259240778fa285cb027c51b822f04520b94517834b06921c0c52783f909190b9604f8a3707e20fcc4d09579149d06060c08a2e80e301c4368809f146e08bc11482e5145e0d444f983f5091b04fc4d0435b9ee60abc7d242e580e2027c51b818187de27ca038c181145e01c452786d914960b940ee89f285cb06045178071149e1b64525809f146e08bc1159303146607be17189f3139a08bc11483810466427a0eec9cd0466027c51b822f04520ebc0f74071830228bc03889a1013e28dc1178229139a077407e89f30ece08cc0f7ca3305c642820eec071134255e40c08a2f045e00841158019139a076c18c8f33220609e47a88fa883b7273449f809f146e08bc0108229003242841718a33075a25c40eac08f00f23de20c0c07113421b44117822902db04fc1a840fd939a08a411581d480e31b441178229045603f40388971030228bc1a5835106fa0e9c08889cd146605240b681d585a6390c077965482db27344b881f9127e01e40b6881d104220a440681d4837327345258229148e390c31c90c8830301c44b881af005608a400c8307022e050c7fd822f1e6501c607e8a4b00e2293c04f8a37045e08a41159249145e06049a08a3313e60e14171909f046627320c0c071149e4924517809f146e0eb451989cd05c6060411989f2830308bc11490a081fb1b44117822901fa28bc0c0832f0636045c193909f077225c20c0c071149e151452181810afa160c51f8763118106062a28a4303fe1b4407e809f146e064c0dc854d104e21d4415886f145e027c51b8193035e00ac00c8971028607bc1be83af146605241718ef506b503f61178229076a0d2a038c1af013e28dc013801901fa076c4b881f905ca04444f9848d00e220bc48c818103ba291a246c58f0a8a290a172c1af0da2027c51b81ef076a17820f7c22f045208ac981834f146628bc1c182e3022e409a0edc5c501f906063e5944e81fb1b44117822914961b6451780fd12e204e41d9834e81fb16444e68a4b074a07e43e4809f146e08bc114834b06a20e9c0888a3300e212d4415409f925a08bc114822b045a0254b8c8a3f134216b40ca81810bb6293c1ee83df0b121d640f081e90f6e1eb41bd843514660df41da83b30832292c4b889cd0f921c440fc814903b61b4436986d706a204440f781b91056209c0fd886f117a200446a816d1c9650c448a8561013e199403b80fd04b507be117822d2e3226842ed81ef149d076e117822d2e3226840c083dd03c20f7c3d68435076625c42ed8a4f076a292c04a8a3f03b607be20689f283b7) (q (ReplayFast.packedGroup 6 0x80479683c90b5d1aae0a5820100f236a231ac391096a231a04ac22f045208b489b8095211916be038822b045a095403c8f848a3315f477343cda8424b6c15f4359ae0e01c20eec22d0a31050e529914d03aa194a04ac317203100aeb138071028600ac14681dd045a0f32015c5af005607741ac80950b0a162c54e8aa10df2142c2f2c4a923b116be1ac81430cfe00ac2d7962703ba08bc11480270456432c8bd911923e20724b7b929d209e038c7e48317091e295479391d88b5f07740a18071045a0a341e6d14f012b050c33f8358805707741ac822f045a02541ee8757034200ac1e68a811e16269a1e6c635045e08b41ef87ad07ba068404a83590bca15f49c185af0b1e0f322f2c22f045a0f740d0814300e200ac1ac87cf03220f7c3a981dd045208ac72b85e51332095435545e58f9e4f343c4820b0406246c4dd8965111a154c214838b138516be4db858113750f362c48af2805700ac116875714ee07740a1822904561d54015807104aa276a0eec359028600ac117822d080610340ee9719135d0d660a1802b045e08b455f835907d210042f28aa886b30d644b0814300e208b44f783cd04aa2a343ab8aa9051a14662f0845981de3e621e6c143045208ac116875486b301c401582b50a310ae61f3837f1e3d0ade03882b505a907be2538fce8287050c15b802b00e20ad44ce82d500e20ad4adc82d68287050c0158071056a179c2ea85e30bba281451489cb13fe28643e783ed04165084443888b110607ec42d81db05aa07bc9bb8a0d26de0ae422c95ae85730084114822b0bba11b415c96551f1611cc1778358857300842ee847908d907be071885b00e208bc010822904561774116825513f63d1c0f7908d0bc23bac13d8f99141a45343a2936e83df08bc115807104aa27ec7a38a11143216ac2f382290baa178c2ee82b928aa1c24387837b06ea289c0a2815306fa07bc1d5896d079a27dc0b890a10476249a1acc2290456500a172c20d2d810ade0a1802b035e539c51482e5056d0bbe2559112856f08bc1148a0513fe28643e793a30eb6064c2c7888b11062214417887511f2527c15b85b285cb28a40158143035e539c03882b5045e08a450289ff0f9e4e8c3ad888b11062214417887511f216cc0ed82d5289a15f49a682b78f0e044418d86d106a227da14ac47708a107be038841b045e08ac12a82b713f63d1c7978a1112da16bca0841db80e20ad416b4143945208bc11683dd0342050c4ce41b98a86169a0a1c02b028610145024143845e08b41ee81a1012a00ac0f78a04805701c4117802b045608b400c96f705a61cc40ed8295139628a412a87cb03725c641ef899d0ea61eb410382ef13ee058c20581170286403a0dcc7312dee0a5451487cb00e2076c4e5825505a608bc11589ff0eb6081c0dc89f705c6440a103c07113960954342841b045607541038e43144a25b431c871128623b14a06429583b61cc4b7b8071045208ac11682950e1a19ec3c182e504aa0d62386c29503b601c4114822b045a27bc5548255051a43dc34cd0ff055e41da14ac1db0e6201c4114822b045a0a544f782550d321d52355d0f7055641f234cc07103b65bdc1698731052a27bc12a822f045a5c644e382290456101c53880ef03aa199472196110c770ab4b244295845e08b41ef87532e3202541aa80710d0a08a411587cb0cf60a5431d8359a10e0aa487f429580e2106c117822b1e1244648bd825506b227844cc88d50b12244ca0b41db80e21cc4342822f045208ac11681db012a5c643ab8a81134e275454689fb0b1210343e5867b2232432c13d86aa83b71cc4b7b81db151a27ec34c867b0f05076e03887310d0a106c117822b1e8e1af40ed89cb145225b44ff8a110f961d6c2d78295144a1c3c46b89050c720e94b6e4295845e08ac386425b8452175411585dd045a43dc846827b04ee453414a913c83b75bdc1698071045208ac11681db13de2aa414687a704b643da3d3c1db155208bc11481b907ea0e9c1a4813f138d076eb7b8731045e08a433d87830372076c1fb83a7069204fc4d5478380e208a4115822d2232432c8a780ef051a3f2413c89d88e635bdc1698071045208b44f48b09143e1cc412a8a870eae2a8c14683f704b742342f0827701de096a3abc22f045608b41ef83dd0f6e5562398c22f045208ac116873115465c644df840d0eab43dc83e82ab22311cc6038822b045a0a341fb90f68e5b0fdc146914e8e2f095454346ab8d56505a386c3af26051c2e0a587cd074a1c3caa4942b0efe565a36dc229045a3e647bc82ab1f911af6117822b27c11a6654683f714e91996114822b045a3dc41548f848c7701c4172840d04aa269a31ac22f004e08b400c9719016d1796b8c89c68bc308a4115822d21ee09e484645db80e208a41158a5514ea08cc12a907c8ac308ac11682a9055e09e487f42ef80e2179c11782290baa178c11585dd145255ec10b85c5040e10d4512870713ee0eb436c89fb04aa441488d831121110b96117822d139610341fb89d92e32266212dc5d50bba096c7d88295875e194a149c2172635096e114822b2ca9081e11782292e45076e1fc840d13fd07561178229076a096a0dcc1b913ee29541fb8a70837306e41f9840913fd06e651483ef1551030e803830d215101c603880c303aa06e40ed84cf1275) (ReplayFast.packedGroup 6 0x1aeeaf28c4287c30e9c1f095c106ee1eb435d4851876a59d237dc5bb2c191bae37d86eb0b5920e620e87ed0d8920ce169891c90571ae42fa877d0cc61b8c47a884d10c2002a414c5ff266d20867698304903f162c2c28da0903b1d4c1f2481580d6533a326c64d0c8e16b2407c6f50fba0ada406c7e31dd1202e3d687b906621ac23ddc4990cda1e523d9c059258d1676866831b2141140610887e3034616d42ce85008f4f0374017479d816602d42d7478f8b36068c17247898f9e19fc20193c68f0f54cc93796f28f07180c0258473089913fe96a92e10ed602a402594e501764b7c2cd8f1709fe53623abc89d08a9139e07d84e68eab192419884e303591d2e05295c48e8b4b5407647358f7e1ec43a846218c425b3a374c3972c02515a002c0050dd1138e00284e2834b00140d24731800a4b7238bc00527dd049600281248e1b00149de46db800a5aca35ec0052df51aae002934882530014094469d800a5302043c005010d022e002808a8d330014a174667800a5072332c005258517a6002869c8083001402045e7800a4d0a2f0c0050e95030600280c08bb7001492645af800a492a0acc00502b100be002802e8b5b00142f4456988ee19520c0c7e50301158607c86b910d11166ad986b0888b5924b2c8f72879f56cc176435b84065a7a1acc1ed2e350bae201971e85d31614b9042b78ec61e3a0eac7d503a90a661d59474852f0374795425f875a3cfa12dc5f328d909661058d9e847702a4ae742398206381206bc005056a01c406b420788324af20eec2051d9d076eb28845083ab0e8c950416d874654b20a3c3952a85050e205958c81cf0a1cac140c587464f0204ac2250ccd023e1439686805707e494740278faa1cd200cc071056a0084114822b045a00640159627004e031404a87df01ce0a3487b908d028607742f0825504660b5436d835b011d050eb13802b26fa279426a84c712760254b13802b0a52277a073c02b012a589c0738529127a4df426a8a1881cf00acb138a0d098e4df450c409583b60d6407180c5004e01c41178229045608b404a80e7051a43dc89b908d04aa097c17189d103aa390c8a685f325621162073c09501ce03140138071045e08ac11689cb04aa43dc88183cf05c627dc0ea82070fa2289204ac0e70056589cabc837d0fc603140138071045e08a411581431e8e1d9c35e85411c8602541468299052e272c4958a11144a25b44fb87d10c72445c8649179088a096411d823905d60ba44844095ac4e00ac3f181430a8208bc0138229045a44dc846825b13a2025418c850d22a1050e062802700e208a42ea822b0bba08b44fd89d5051a43dc846827b0466050a073c0c5004e01c4115822d143e27a414690f704b61c5a062c0e7018a0d62073c22f045a00ac9a389ff018a252c013802100322764073808f12fa01e436d40e7845e08b401593472c4e039c4ec87df13fe009cb5d86bd0bb5039e15b80c5845e08b40159347018a2a8c01389ff0cfa1e0a062c22f045a00ac9a396270b46039a013d627045e08b40159347018a4df42b0802707d205b4073c5290b5d009e01380c52c4e00ac9be80e7156a14a42638ab0804f001406296270ac200ac9be822f045a4d1c03885e70452175401385e30456177416987e302da4a74969828d07de15a40a395b303aa0af47218cd115ba59242d686648b5f2a842638a948b5b00ac3f185612c4e08bc116934700e22a8c4f483ef04aa29a42a08a868ac3589c015937d1432031426984c7143e14a450642bd81aa228a0b6caa309a62a820a3ca6909a62992073cab909a62ad2062c2b701ce00ac1ac87df2c4e01c40108229045608b400c80c5127624f414683ef12865aec2a0808f128e095483b85610cc9031601596272af20df41ac87df25a6039c038841b045203140a389cb13c20a341f785ad03362744b5d854103aa25a44ea89eb040205240ef883310be0af43ce84b4828f589c01583590fbe4b4cabc80e700e208a4115822d028e05b412a85af051a1a622d7c07104aa08bc114822b144a28542d6819b0b5e5aec4fb82e320f20ca409a900a8b5f01c4062841b00420064047870d12d905b603880c506fa106c117822b02da28544fd85ad03363d1c35e8a110d5625b20b6c3ef02da0d6eb5d86bd14a505b61f78071051a0084114822d0032023c0b6854112f201e41ad416d80e203141be841b045e08ac1e08a6112ea3d1c2d6819b040201e452f814b1b51051eb1380e7004200642e281d50ece023c0a389fb07de294a0a3c071045e08ac12a814713ee25b417180791f0d051e038828d07de16bc4ba40e7ac4e08bc116802b268e01c40108229045600644a580e7154a0adc0a381d50ece27fc4ec897d011e295453a823300f209547b840e7845e08b4015934701ce25f415b814780560d643ef9627045e08b49a38071045208acb5d86bd13fe276452a8a7504aa08cc83b82ad210d039eb13822f045a00ac9a380e70fa64df455040e7828e08bc116802b268e252c1ac873101ce29d20a3d627045e08b4015934706fa0e8cabc8a9081cf08bc116802b268e08ac7a38a990e1e052c3ef96270452039c52a8541152257e4368816c81cf080403880c5045e08b40159347028e202c07389d88e63058c117822d00564d1c4a58071004200644ec808f00f2095433289fe8e1b)))) (q (q (ReplayFast.packedGroup 6 0x57c1bc83351e8d29e68fc91d9209e24548bd4a778b9a528a53ad1191f920a048fa404d809a04e492b4a73971e2e4c1cb8b9c94e3119c23485cd1d8d29ae6558cbf0716339a534c61b0e49299e1f4840318812996200840d07ea3762531c06f0e2d297e52f8df107ee3742530c7df0f21297e20183e91bc1297635f893f06a1296e1fd8407081231324a5d4af010520e620e88390d7e14523b6d32f2d92252a0f9c1e703e6063a3b4cfdd1fd2128c7e9464d8eda1da43264a57995e1d6c6704a558c3e182c4ec4a538fa61f2472645ff8bf617fcb1a90f294a3180435f87069297187c4a5474b808e1d2a4c8c9910f8928a620f87c5126e28a2527c131005d29362c78c44820f041c2784a4b81661cc2524c6cd0a29291e3b79534948b253c05f4a0d803a2832521c2052b111b666f88d850db237ba25dc52b097607d24b7c7e912dd28fe96485cd2b3928f640a846c9477182c13643bf8a92152c1df4a39816a2762076c5a709e603b2509d0bb142640fa2afc7190756157a51bc7dd129127ae92b8251002627aa51ac6b52b2928ce2c78f12946324e41394a2f8f8a24e438e8272945b0d9c3e2404182020102514c7690b5916de2db871f0b59117e22f862a944f0124a804a25840a2c4a508c5d71421288e310846a8e3b1c8438e85ac943f3e8c1558f7e9437012c05d4a1589a6285250cc0bb02c2253a50bc66d0f89285626a8b6e8fcf1f9c2e14a13862e45b2508c5df0e49283e2e794b88e831f443e98e208e731ce43a087c4941b00940b04a0b8f8a0f9449f8724941324fc921490192024c9a502c40d17b9277600c80c113b914ae035852a940351fc2ab49ff98920fd46ea49fd9dde048a4fdc4650aad27e62068c3293ef00dc2f888de93eb01448d349f382ea05fc0fa49f18a4a12124f7c9dd0f6e157a4f6c0a5016d10ae35c842a93d7173413949e98c4e59c24f3cf9f1f42128c7cd49e38152125c05f85d725be277a4f0c0a52a05014602891f493bf094c18781f50bb6252a4eec6f713b71f743c849d984e61c5c2ed81f493af1c5c78b49d58a663b2a4e9c1eb13a307940e549cf8f6e1eb43a849bf939e26fc62149cf8806100462d49cd838e070c0fa49cbacba0f124e4cc57080237b24e3d4f10802100c60549c5a3520cbc81b49c38de20d4a4e0c03326d526fe2068df0937b149423449bb830e05dc4a749b9830e05dc0fa49b7aa324b5c4dac93d2b79062602b8615296105e60bc818903e90c9e19390cc9367253c05d49b18e2e07d24d7c0f101d207d24d0c4e3134126a64d48b3a935b04140b049a9935234ca4d5c74f0cb251342ab49a9899e34e24d3c7eb0aad26962fe80391dad262e388898a934724fc1804755803e008400e86430ea92686336849a933f2d5c6ed84cf1bb926761ed82a4933715c424d4999899e33024cbcb55099e37024cad60516b1264e3b181ac9323138c499498f883e0cc43e2419794da34146068cf519fe065c63646e99a7a34fc69a8d250dd234e24c6cd951b1a13346c945818b1e1604629452b8a56326a4a3c9472b79262e12a838f24f926260f293c2930f10840a981f4930b085406981f48b3b5b342ce8ffa930733245958cc708a24f224c0c3a92be50f8617b83e092ff035c1654805858202c2305c06900ca07d2090c1eb25be48f434b84c280a3413c8f08fc912fe202444d805129d24762028c97f100a20f412d90cb00a23f243058ea880a3014409083270a1247e2028c0510c16204c402844d08fa11c48fa91e112ff0a249fa4121806605ac27a812101f647aa4bec3d503e925ee2ff932c91df132447749798bf64da24bbc31b2919233646692ff003525d66318f4c92e7037c95d4971815a07d24b7c71925b11e963ad83f90f4925b64b58d3b0cf234fa4b5c67d0cfe38a242ed241191629b41c58c8e9073217441c481590ba20524b4c85d25a1188642e862089c32174270496790ba5bba4b2c85d2a0d258e42e938a92c32174888495f90ba4dca4aec85d1ce9256e42e927692b321746b7495790ba3a924aac85d1e39254e42e8bee92a32174a63494f90ba5742362c85d0d891afe42e86be929b2174b68494b90ba48c24a4c85d2df9251e42e94cc928b2174a70494390ba4c024a0c85d1d3524fe42e93de927b2174a13466590ba1992083c85d020d010642e8040927721749f5405f90ba017a47fc85d11fd247e42e891e92732174991473d90ba1cf22f0c85d0bc11cfe42e873e926f217495f410190ba040249ac85d24c51f1642e87c483eb21740fa493390ba1b14a82471390ba0704a83451da4de360226fc4df0e26147237dc6fb1c6524c62ec85d10ca920a635b8828916733d44478cfe90bb24c4770885d1166140c78884ab1e6924c642e88b30a0612742508f20925f08143878f18925b1744329492b850e3d4a48ac5fb122924a619a8248923700941524919802636b248ac31b26b5244e0c1890b81de49fa484c90907320e4c5e94909972a0e5465a49038c3e195245fd2c90b9e22fa480c5cf259123ce67e8cff0b023412478c31b2da9234e2a4854b07851aee35d8c5a916b51ac1de46e984161c3c37443cd819a1a2c1e6489d827e517a0b4c0ef012700fc0b4809290e30074049486d8a961962435cce10db2337a434c01302d1217677084ad093e3cd22b5c5670ad508d61d086390469) (ReplayFast.packedGroup 6 0xa0c548826722ce277e284848492bf17e415582310d063e8c1428267295a1214470884504b6142c7af411f81e203a408f945d014e08b407880e912be277c02588df127a29124efc9010162433a4afd45d014e08b407880e912be277c4fac04b13c7237c49e80be846f00d411b49df855e0a2c2428267050e26d625591d692bf0abc05884a11f85237e2ed85af078521762558fbe823f4c9c2eb890128ba029c145822d01c612547c88267090a012c3aa8853023e442c85891b71f6a202e2fc873f806a062208fc9010162047c25090b284cf33046428cb5198e099c666449584de257cace411fa64e175c480945d014e08b407185f9055e047c025875504de3e4439f94ad11b61fd4429880b006a1252405c0b11015214e48e885d025216bcaed480b9f6e3ce47c4473f81621cfc7e34755845a56744af870c8e7f01641378f912c86490425091bc823f121408f873f006a0a1c24a473f8e7e56741ea82f712be261c500473f9b6a12ac7d9411f855e1cfc08f87552b3a257c88b47559b6a09bc886473f89563f42359c5af02b2155a0c4c2810311178e1e18215147512562f688de8927297c9d989be891f0bdc19d8a5f13e9113614489f6885b0a2446f442b844a198c21542679dd64b6c2164237850e237a111c6ad046e1134111864f25960b4c00c87830d66099c4ad880b024a297c865426784464b2c22687830d6608dc327801905a6099c4ad444d844608dc324864325964dbc2478ead0d5a006424980a90899124e9658223091e08dc32790e1093a537c86a448f8d5a088c96582370c9e123ca6f86b30925123e11b864f29be088c96590ce84cf202c0928a5f1415088e3568223015212543c1823705a254cc13386490c86193c96580e301de00642f1873f0842107c1878ce900f609e42478ee319420b8c656473f846e190c32482230032256c33684e3259d178e39f866d09c6126224ac267046e0b4432486430c9e1f94071936f092a03bc35682230152537c00c89a112924c442f182a91e0e08dc35682230927190c054936f0c92124a39fcfd31cee1cfc39e8ff12cde5c3c7de45e39daa456c7d290ff10a61cf4247831d2285088e11b864f29be088a293c6430fca149a111c267092a088a293d3112752277c3aa8948892b08dc16880a72b9629f2249c019089b26844ad426785560abc11b86490c9e1f9416886ad04ce08ac98893a90e32004c4c7945d089a2a32133c6ad01de08dc32792cb01c612ac3a1874f14fa2a64a6f85f9055643e4b14915d064a591a11bc23708ee099a1b7d1b314263d4a133c5272596099c75686af0d5a0b4c168936f046e192c32289e321c202a4058849325aa12544a185df0bc626d402580b521aa12a41b790eb2196166453249e3893a11f486a49b5817e2a6c0d189ae84cf03c416880e926de149c11b92cb04ce08ac12989b527520c3c009860b13c6278423e8291ac1e0aa493584a922b5099e11b847d04421abc35682d305a203bc9b78527046e192c32292cb01c6099c058849314de00d4b1e8a9d04f201fc4018a9f19d247f48ad829112852a7e2938a6f2c7a00d40718a9d04f201fc404889b286d2a76071852701de0b44169826701622a52537c2d101c6149c07782d3153a099e22b80352c7a185c13c807f10061fd49298a6f1e72099c9018355091e490418383bd237d29be8fe849d241d185eb30912088af59a47e9429199d2494c3fa829108ae1afc9744291a4a61fd421d805b0c2e3a4422b829114dd2a760588a93152f0aa47e44a47874a0e7c6254a0b895642fa4dac0e905a203c4747945d00d226d2293c23708fa4b2c54b8a0b148d0f960c889ae86df0f944d7852706dd2a6e29385db14d1282e15782ab152e2a321f2c1ab25c10dbe4d783e506de282a54cc2ab055e3e6254bc2d1259602c486782d101620abc547c4ab0942474a22bc61708ae099c28b835514d108dea6f8236823f0aacb228279023d2a1ea8a90d489770e941cf8dee846f4b2c11b86b32de22a1c86a8a8f097654522b3c3c3078a3d1c17b95d514be070c3cb44bb81e21ab4b828f4b095212648758567297612ea547c23725962a1c86a96f126de5452543d2cb046e2a1c523c4ab1337423c15690be897712ec4a1490fa1160ab48564821a0ee0ab483e428f9ee60ab47bc4237950e0b44b788a8f046e0a3c1299345262254cc9d4830f0bd618049b78053003a01a44d7882106ce250c4cd8223ac7e088c154849d22c1208607188212366483414183252561208607192e50506126e8a182a9234d0a3e11b8a8f150e0a3cb1f861d0cae17ac54380e3121e2a52147c0e3150e2a3c11b82d3006a088416896f11e4a4dbcb1e8a9723fa456c890843b04f2321403f8cc1051e0a3440184b30fe632b4929920301e6099c054849b06aa20845234a97ade22a5413c848f196a0fec24e92d523cd2a5687f82a92231214e87f82b104f2214c642962b198108de5438a8f15260aa411b4a9381de3e92548c283064a590a547c2ab055e2a1c546c4ab22892a2e9ac92b2951314d42334a87ade20b449934a678cde0a82532ca6514ce30dc1fb8c4c950b10842d6871d127e5672541c66f0f892a06b4b8bd694ff364c98f8d8494fb1cec3f2822d28ee263c4ad866f2971047e65a8cc7198232141fd811e937b20544de81f494030f145004a7b8e46)) (q (ReplayFast.packedGroup 6 0x4a1a249c22308d24a6c3f584930aad12ce2f9873e892714940284469844603bc16880512a663e4415980f101d20b4cad394d108d21ac4a3f87b50fbe20cc4de84b7138e123e89e90ad0556469a159c22301e203a4077842d05a20144a9982d30d46038ca3b932728ba240448f848f00d60acc49e83c310663e444e390ad234a441c8d3880b1f61123e247822305a24c9c2eb80e9014e3604a3b822d01e203bc21680512a660b4c237849309660acc1e144b384460b44a2e947701de08b4053848f264e175c0748d8100a211bc24989af07aa03c43988665085a247c480953305a6038ca3f8f911066271cafb90ad220e469cb228fb08927056402589f0891f088c1689327085a517449b87eb28ee247c2eb80e9014e3604480828b01e203bc028953305a611ac03582b307863e44133444d845218243758250885b1ebc737442b86f20dec19a83c487bf175c23742b392ae08de1bc93f706f5014611182d305a2014435887b901de563c1ef82370566436c97d8249090a56cc24991e08567563c2154237844603bc1ef80510d620b44ac7868f0f724dbc16986a301c608dc11892fb04924b2424283072b6617ac304842d089a497419a82b2889b1efc39a844c885b3f4c96a9668846f088c07783df00a21ac4168958f01e21a3c3e1936f0d46038c11b804b25aa10b44db848f13c6184c87084b3093e359c87587f513c2143c46d90f30bde18fcb08860b2cbd10b6071909b1526278c8b24237844603bc1ef80510d620b44347936f0d46038c216823713c62a1a28bc5171dfd08deac790d3046e123e24790ee885b563c86989b7046f038c84d8a93046e45921efc22326de0144358868f085a0f7c15692d509424bec50543df84460b4416980510d6203bc21680f1049256cc97d84852b1e1f0c1ef965f0c162a7c54643df81c6088c16880510d62563c21692fb01de4b24351936f0d1e0f7c2f185eb09424b5487d8aa322a5178e118958f0bc60ab453745e3a5aa257a1efd58f07be0ab496a84a123c90f7e97d83de885b088c02886b105a2563c35980e30d46088c07780510d620b44ac7842d26de1a3c14792d50942278c3cc442d8d46088c16880510d6203bcac780e3143e10b454e44ff8a06513224ac3df05562a721efc4ab22b1047e1b0816080a34dbc11182d305a21a8c3e387af0f5a1ed43ef87e50fd603bc08f805107be125486d92fb04922404242833510a6478224acfd9242a03c407480e3006a17cc1438189224e178c215945d127a271c8f043df80a23f6490a91b905120f7c86d8edd13ed0f7e7ec921501e203a407180350be6062489383df0857457c15491e087bf4c9ca2e85d709290146071842b00a20f7c97d885713c613fc86590e1093e140c93549f7996a331c666820b08064e4242bd2fb13e90f7e0718485089a27dc1188249259249741838343066a17ac159c3df14be0acc8ec91f522f647e48278857006e1ae44378189151527de07189f513c643544fb96110bc626bc54f90ca93eb43bc8b2848f855247d2226c485089a092496485cd0b9e27d4548848f147d2a466da826f23662a8488749f5a412127496a921c889b434c4fa90ef2176113486a49f580b208dc8e582832562332c1cb8cb480a310ac7d2805125f626de54b8f8080a310ac24280510eaa3e0412483351f92214e1ef8a5e8eab2a5c7d240519fda3ef46da87551f02092451f82f70676297c0284755850a594a215c0f101d208b4053945d08561d544fa93270bae2404a2e828b090a099c4db96108eab4c9c2eb890128ba029c145822d01c61254b088267090a012c3aa88532176472c4f1c5f3046d10aea2e93270bae240405880a7045a03c40748f8108ae3fb402589e3045a3ef424a8755050a214a08fc22301de1fac3f287df0f6a1eb43d7936f05a60b44351811f08562a4497d8249090a2a64552833507be2a9a014c0290aad2a9696485eb0b9a4bec242824901c62a94ae08aa794be12ac8e84aa59b6a09bc8db91ab22162a8e01b818895333e741568fc09523047c359c6b305560abc8a346b3a1220ab4860442b8d46088c16882d326de1ebc3da87df0fca1fac077811f01c610ac97d86b292bf12847cf46b389fe0a3c21684a10f3110b615585f912bd10ae351822305a20b4c9b787af0f5a1ed43ef87e50fd603bc216811f090a1acc12492c924ba0d0c19a85cf07be297c4da84a125aa10ec8a49173208e47a421591d2941712ac8e946b38d46088c16882d326de1eb43ef87e50fd603bc3d787b5023e10b4359848501c6434c54884a10f3202a45058a98953b36cc84c4a998032038c4d783e30bc6237c52f907d0062062486445e383d20d942f14a918556257e157823722991ace242843b051e092492e8343066a0f7c52f8fbf1f323d8c7e38fcb08563ea2147ca99051d10b608f80e312be10b497d84a109fe1e62216c11f01c6257c548848500322a7435989af085a2a7c500c4ab233510b696485eb049236d42558a3f05ee0cec52f904323ae00cc21646b3a592173402480e303d22804359801d01664b5c1f195d5234a466c8838aa1850227da54ec48501c6257c54e89af1417282c54fc9bf0342297a54ec48514022a6e2559628940328046da4a9194de0ab47b992fb090a124a537c85d25f63de2500c15302be155a4afc2ab0bf2257c02c82372282) (q (ReplayFast.packedGroup 6 0x309239fc0b3016a1cfa405c2f707b91f0eb82846e88bf162c22f47b587b2042418247999afa131c6bd476f87d2100461147558ede529a39fc4210bb600bc0fa810906f51c7e65f838d1b7d1bae7dc91c5050e42da359c7cd26c11a0e3ce89ae8c772e6465c83891949182666b8587180916be7a7848488bf164460242b384ea0acc1c9839b17b50ace1598a6c808b011475543cd8e3e117a159c3a507422eda062c14b01890a4612a83cc84cf107c0fa42238446099c1409113201e440ca7c911a84cf475c8fb917929f24132111cfcb1f7e3d8ca7c8fa880a3088c13387e50d621a4494d80510a9259ea133c22301de0b44028953305a60a4413392c900922404a3d92fd14c2182415985af0c7629d22d7c2b3044603bc148826705a2240496492fd00a21824024947b14c217ac0b1953305a61a8c071863b0d650ace11180ef0522099c12482d112024b2497e80510c120124a3d8a6102c654cc16986a3056616bc31dc54b14bd182602494fe8b5f4bec17789b505020a2488d9113220e497419a8511a01e245488142efa5f63f1c7c58fcb1f7e09fc7d8925d066a3d8c48a8fa885674b242f592fb01c60acc4e393b30cfe32fc1f48cb2856721744da868305dd099e148816304460d7407782d100a254cc16986a301c60064159804b092a099cb088511138e02cc2d789af08e22a7a288d61121963f248fa91190be61a0a133c29102c6088c07782d100a254cc35180e304ce124c14786090bda1442304ca9d055e2a74155914c892b1f7c35887b921090ace00c829102c6088c07880e901de0b4402895330d46038c86982b3016602d42d7893d28ba1824249828f092a144614086828567088c869829102c603bc16880512a660b4c35180e30566144431d9611138e1ace7e491f50d06446231dc2b30a22088c869829102c603bc16880512a660b4c35180e304ce124c14786b30c765952359c9c7136a1a0e30a894a8a23088c869829102c60d74077842d05a20144a9982d30d46038c3ef891f25361ac499395b3077a4b541aa85110c1358444fa84690c2a252c27f451189260a3c2888279219d1446041880324a6220490042b38446434c14880e901de10b416880512a660b4c35180e3275a3e4430482b3138e1a0c288867f14d51a0e4fa846921961cfc7e446098fbe1ac43dc95e08bc714143c8455da5362532288d0d30d061574b148aa32d110d763da87c30d61099e148822301d203bc21682d100a254cc169828b28ee029c993945d1b02175c48f89370fd60d744d7854b04ce2a7cb2a435d80d6055423742b3a64e175c0538d810a962a22148c223085a0b44028953305a60a441e183c5056608a49648049004629ec2e6806b11be11bc7a797048567088c1698291078a0c1c1e18355056603bc16880512a661a8c071835d2c2213fc4fa846900ae1854440884b24a6201c41d88db00fe4d7c31f80330bde401c9b890f288d32a54843435d85a60a441e1835505660b4402895330d460d7423485ed092612ce1408615108e2202249c82105560abc87b446986ba088c1698291078a0c1c15982d100a254cc07196332c8a2a721aec2b301de0a3a148c2b3044603bc21682d100a254cc35180e3052208a497d92c9009217342f5835d106612cc2f1435da8fe0de4386806b01523d2c237429186ba0acc11180ef085a0b44028953305a61a8c0718f9108d2124c00c891d09fe27d42388511008e141c38680a905224342288d0d30a22015c0c492e5006a4352288d0870a22405227fc7551f01124e34190bb09261572234c22301de0b4402895331f2210b41698469123a51fc1bc806b0cfe3d3c35887df197e339c1d18b9e88d3088c07782d100a254cc15986a301c61a0cb4485ed0aba062401a890e86bb088c077842d05a20144a9986a301c611a4009801d004201ac1ae92fb04924b242f580230e1a13fc41985e3a21e472c7de8aa32365008eb4a802289ff0d7496485eb08d2004c97d8021003a0acc11180ef085a0b4402895330d46038c3868833096712cc27f8567055a43d4551913e8acf441c551919a89ff450415691a489673e5c1568fb086bb0144234822306ba4a6c23289a686bb0144234822301e20b4c1ae83c3084220541689533085a01ac11b80ef09fe1ac43ef87eb153e595425944ff84460b4c1ae83c5085a0144234806b05a254cc1e1837b067203c421088151dee08dc01080ef157a56cc2f385670c1a595427f84b3995a3214146826686bb11a4010801d00260acc11180ef085a0b4402895330d46038c38688330d060d7485d910f092712cc8e5435d844603bc159846900420b440289533002610b400e870d10661a0c7c882d30d46038cb4485ed19962e5465a8ca104061f5421781490e22221c0fd886f02de0d74019818888d3088c07880e905a20144a9982d308d208a412492c900921734304846b08da4a6c7a58a7b0f6a02a41e18159005e26bc0808109069911a611180f101de10b416880512a660b4c23483c3078a1084249894f135e08dc1bd8ef700320be419c84b7005e012c30685e70d621f1c3ef87eb14ca59546568cc727b62ffa249c22305a611a41e1805102be3d3c4d386b088d30acc11180ef085a0b4402895330d46038c234929b1e961ed424989af06f220cc34185e321a62a6c85d910f0e7e472a2f1d4e5267e) (ReplayFast.packedGroup 6 0x3204555888310b62a4443a8887120a1f5403e862d07865b742108c790e66057c3918f470f4208dc1708c7107ca0f42098c74f00fb008c0288c750a9601440118c7505a60df40288023171a01346408c730406109c44388b701de150c63e807d08e24dbc068c4c718ed01f6242844f0a3e14c463c404d80a2008c2a48c7480470b4c02880d10262008c2a596d28047008c0778131009a4b2c544821505a23ec48d390ad140209e4883850b0ed90136098821501de0344011805105a60a4403e8a8d009a5b2203ec02301de0a4497d813102c60b440718fb1234a466c1408037220e54cc8ce805900fa202444d8920826303bc068802305a6014451f8fb10262469c50092fb0c0642b413c88af220d04c6077802305a21a8c07182ef02d90346011801905a21f9409886ad01de09fc10a92cb151212dc1b4931127521db438c93530026007400f80d1131e2544099852684ff03bc09886430c921ab43f2802300320b4413f92fb096e0da498893a90e322a1400f898f0a223a621b4c369050609f483e44b781de04c432186490d5a1f94011801905a242b47d891a704f2441c988953312924dbc4a584a1233d09fe098864f00460144169827f06b50da67bc82771f150d6e8cd84ab234d04c62a481310a9a05b213fcd25073e2ea20b6c02305a6014435180e31a4a09fc5d4839f153104c63f2802305a205b4535813085df09fca99848525f60a4614882ef21920a0c7e342ef850a0a247bc4291a34a42b41438fb084ff3e4497d81b90447088c7e3827d222d088e144827f1f1506e68d2919b1f6217c42b3416d8fca4f2c54b4131826242b483e827f219104c642b828504ee445a011ca9f06fa0b4c1688051004605b40118a9f037204c411183a90a8e14d40a984210d5e1ab4169805105221edc4a989ae8523108435789451bee29843748cf6844706e49658a9f05a60ef40dc86ad0262008c07782d100a22a8c0c2817b0446250c177936f0a8e0a42177cf25042a187432b8df706a20bbc00f881507b20c12177c2151d063d2ca6297050ae24cfc1ec96a084473c9402882d305a2186c39285230a762a820dcc023153e0df416982d100a205b4098816301de595497d82ee8263008c54f837d05a60b44028813102db094ca99936f154904c654f802302625bc479282d3078610841e28051259605b44a181b9289a167c2c985050a0e55843b841b9878a0f0c210837d0aae2a9c7a38e3d0a420cdc19c89f10a2905b630d83630e4637dcb4d89aa82632a7c16983c5060e0f0c01180ef06fa014454c965525f6497453d8335068634d41118d2517521c3c0a587d5085205b41ad8887129a18dc140886f2236403c88186b926b1008e54f8023155204c42a5801905a24dbc325864504a60c3c98883671286252c9d4801324b60b4c1e2847d0372141cb0741b9acd61414b07413180464b2c2a58531155203bc1698a9f078629641e2802308fa2a8c00c81b902620504283802f0152583a0dcc54301d203c416983c5078611f4322864b0d5e1ab4316837d00a200641b489430e7e26440dc86db09c62e1c28a8aaf0da2580c6958d31149a24ba1b4c37d0e120da41b189af06a212dc3688703143d2abe6978d5118365cac6ae4a1f970e287ca958d2b174e55a46984a1f943e35542c58d5c837303a407886450c9600644a1873f0db6138c0dc4aab8faa10a2554c477004703bc54f8023090a4becb2a854b13430b4c24292fb07860f14288c50b0a1259aa011c2d101de2a7ca9984712caa008c0b182ef8492595492e833506862684177894d0502144488d402385a254cc16983c3078a29ec554802302b611bc2e692c880470b4c1e282d12a66008a554c2d307860b44a9980190d264ff4554815700925c140174aa985a60f14011c42d00452a9eb788f250aae558c014872302be3b9c4a182370ee12a9669e8d2519da34cc3ea937725b610a254fc2d305a2014454f83b70762154c3a78555031a2a84a9982492ca92a8e1878e6504f23a82550d36f05212a7e3a78a9e852334946768d0b1a720a446994a9f8e4e0df407787470a922a64b2a822304912a6616982d100a2094ca99936f1a662ea46928a9919d9088e183965525f6497419a8222953b2ea469f8d390286304a54dc6b10d1e1a440024a9180a20b445488c6a95130c3c544827d04ee397254cc20326ee4b6c2134a978e6a1ac254ac54b17192a4e0288c8105a631cc3ea82d118d60e8c21488871106241442d96dd18f230bc637947f1523094ca99937726de31da546d66d1a5e0e1c68a4a8b9f1a09dc7bd4a89861e398c13c8e9e950f4bac7d94a6f8aae1c8cab74a6bad3a1ac251fca3f1a5e0e7c5d84a3f87420e945d34a1f9a5e4c7c6aa483f907e0912505cc73171a0e2463749f7ab4a27da49cc30f127127c62be89f093ef4ec42f349378bae177c392893693eb06844d749f19a4a3d3469c49e39a7e3494609972b1a6d26f621e943a936f1ac494d94d2934f054c4d7492f9a5634a4697892f174d12ee25d8bd307422f9a4d0d1d7209a47dc48a917892bf17bc0c4494d9f7e0a048894581a2120a047d944418882160462d85831c3d252e96b801d1341243e6668cc70b1e2ffa42bd10704f646920d2c1a50ae9214e8638fc5050e47ba425ca5b184a100c61848478afe16346014833803212dc0e5482187ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34ac2d580770c9e01d4b8b84c71a4d033603b86af0c5a008c028801905a6074c11b80cd170e0a9c15f857d1e9a04ec6e986d10eca298215fc7950f2e1d94368960326690a9e092874314c108de51f839f0726192432189dd174103360e98529019a0144ab541d78da25ada0e9c0cd0046014413f80770046014400c82d303a628fc1cf8393070e11645d08ba30662564a0e9c0cd00a234e402881b99e9a162c69f40cd80ee1abc316805100320b4c3278a3f019a1b6c3ca8a610afa1b4409dcf4d175a5c346aa40cd8372014416980770c9e28fc09d81d303ae01dc322864b0c9e1abc356802300a2006416980cd1aae0f0c1f68723145234720ebc4b7040610bc44588cb03ae109cb5441d7898e35120e9c05100ee193c1698a3f0372075c2138f4c8277014416980770c9e28fc09d41b980ee11dc9b741b183723d32044c7630f8901de02882d300ee3494044938100a201dc011827f2b72022603b82d300a206c451f823705a602245c3807700a2074c011408980ee06c402882d3147e022411bcd39028b0a9c7a64089846e01dc0d8805105a628fc04484b70276080c217888703f655ac107802305a60b4402880d526de1194a99947f028a530c08889f1106505160a28149127a566c68b4237836201dc2ab41d385de0e7c29392c51116232c69f9291182506c60288077293655aa09dcbad02763d3203bc54301120b4c16880510a9228fc0e98d2f174e33ac6958205046e30440d88d31054e5aa415f88c32e2e01dc42d93771a4d0afe16980511a522e9c69582051a5e0b4467596a9057e231c69388b726de113c28f41b185a201441698ceb0046576429e83f9036233d44638d191a5221bc94a80772862342211bc2d300a2074c5d38d2b040a152469787d305a233ac04482371a6214a469383e500ee4ddc42f88cb054e16f21f2c05105a6074c0448549046e34c42948d2705a233ac15f82a78afa0a9a15fcba71a52052c69582051a5e28fcb54892f118e230c0fd885b02e20a049bb423785a601445d38d2b1a5e0b44675804f00ea5c5c693807726ee217c46581be80ef094c12a947f1a1101d61698051174e34ac1028d2f0fa60b44675841b140e280c51f80230d46038c694870b0e1e01d403b858b037e077449788c71186232c36b86d30eee257c31988b710b623649bb851f0d121d5a0e9c05105a6152451f8089019a3d3411b857d03a60a9e3ef82ed0f721e520e9c05105a628fc9628887120a07ec7a6802305de074c298852083a71f6c0e981b3183630743bf9428819b01441698a3f05a235546778bad03ae1f541019717085e3504441868b019a216c15f825304aa51fc688423780a20b4c51f808905a203bc11b83cf04923e44a998495090908de0288f4d01de0b440dc82491f2254cc9b78426837301442be83e527fa109a09dc58b1765023667f83fd182d02261698051011a34941698051011a02242a18d2a81130144169808d174e06e469783c3078a0df40448c1108c234a4391815f054e0b4402882d319d62e9c697802300560fe44618d1910b608dc129953326ee04ea230c05105a60a9c0d8c14b040a16ac168805105a633ac20d8023005628cc46388cf036222dc41a851f019a113c09dd36f1a4d02261698051011a2e9c0dc83c5078610840448d2902760a9e1e78d3082770b4c0288d2f0e1e052c10782050fa616ac1688ceb0032144409f8833260a3c5c9fe8d190322349c3ad82a6811b04ec297808c88b32ecc1f68ba4811b06e404682d302760f14011805105a211641e7837d08c23d34293d56d1aad11861e184612ac61102230c3c302be1c8ca9982372ba911660dc808d05a60f0c09d8421078a014400c851107ca0a5cab542fb87da3472046c5310275022616983c302be108400c820f011203a4059873108c22684aed4089841e03ac044808d136104ee16981b9078a008c02882fb08b204ecadc827e8a4330542028d4c8277150c17d412d825a04ec0174511816602d40e188df135d11663f58458896f1f543e78d5c85f706e41be81d705f6155a0ebc2d100a235546778bad1a92075c3ea82030e1e10bc4438883116e241442d851f1d9a113c9bb936f1a810bee1be81b905a60f1407783c30842014400c8f4d096e4dbc4d0848525f61424225850b06a20d8c17d85e70c5616b448f8426896f0df40dc8f4d0afa0b4c1e28ee706fa113c7a68051084e06e41be8f4d0afa0b4c1e2802300a20b447a593fd01620f9417792c5110e22dc7a689751da6582c28f858d1829109e263858b1a8d0f96107813f1065075e6aa8bad03ae35221e8c14b277d06e60dc854900a2151469c42ef976610145c041b98a6601442dd854903724dbcab5427f9a7e101460941b98a921f941ae96b50ab905b61ff83fd183904c66ab83ff19fd039e7a786b0809b108418782551a21008e0288023009a31d203ec54718f9013603e802300a2013464080e70c5a2a4c5c6821505a631cc07785430a7e31f463c820b0e1e57c4a958c6f072e5b2409c8c6c81cf008c0288c750046014454a805105a6008c639804d19021f5403e80ef0d46038c10183a3248a3ec48d2888310b62a4488381b900ae4bec07390ac80fb01440118c7502da0df402882d3004631cc0988c811556221c48287d500fa18b4399870f0a7e31e20b6c02306fa01441698c730262) (ReplayFast.packedGroup 6 0x48b253dca7b05bd0b5e01182d6952b2a541958311230d2a5686b831521450bee6ab82fb1a551676806859c952722bc8644a91a5f21882546c69f2bc52a266ba926e87bf49bc1ef4a81804629ee9d582d494ef1f247454a73a4de036a34bc4bf08a21a5ca5d4a6b807e1ba405d49398c7654dc2668938941b02fc5068a4494b71084288941294a717349b2497594da25d45368c8b07222e3a526d50f071a3452524c03b26cd28fe2638d42943f41c492c919510e248b2288c1050a2127fe61e89ff2cf1285e1c68dce879b0f34060437f97220dfc5c94975874a25d2505c5990fe1281e63a8d3d0c7234ea501d03d21720c5c8b54a018732327a17fccf517420e7c6364267abbe1b0c084c109020a099c17f49f594da324431c8d9493e319a424c49ef87022f224eec275070632a21c9c39907262e9a4d5c39907260e045df49a7990254745c647518fba1d424d0cbd517b213345eb40898fc60222334c669142d2646281849909ea15da39acc990992324a2dcc5b909aa134c59844d1aa7e13445a584cd1699001600287349213547c5c645e79b4e131c6ce453b8a7624242f38d84931f0acc539898f074656824c7d37b1979261620684011b15260637985e092eb0e3c5da46cf8d9e02c213fc27f1a49254e3288d74809b013450548b192a62e6c4588cba92a738045fb494b8bae173c32a46cfa72649d2026c04d1a120e345d344278cde109c152469d89861efc3dc86cf0d3924b62ec892c92732e5c6518389196d24be7588c5491cf10146e848d98d3a130a466c7b9098522c61d18ce2897712ecb4748af915e0ca41889030915f45e418b904c914f1f944c7482b862a20aa3c4c5850f11225633e950c8edf1dbc607416d94b605b23b7c3fb0edd21c601d88cc83a31f540e8485f874638ea42dc7d114a507fe0ff929090af1b0ca434835884626123dac15313011e8636587b48eef094c49c476d8c4e1f1207ac41901e91cfe140952e8d33564434c4731a4de54ca386c3a516bd1c2e194832b20811ba600a92b48d17074c697468981c207d2341ca3f2261168e255849d237d14662d185188c6f0054438462b86560c5485245e7873e2ee2178ce5111620bc229fc3772b22176a29ec53f0a7916de3f994a48b53239c34045a3895212b48d9456787462ff22aec5d7003a4b5a29fca81073e0e946fe453d9972337c1d18b988a7724246484529ab221c32293c8950d01148625291ba8a33471c25591ae8a2304240fa44e18fca1d4225bcca519c2325c66f87a9195d12560fe84618f9e16a222cc25d14b9111e5248350884f0f5c1a843e787d637821f2c2b703590f3e6138d85080a36621e5d2730b4d0eae1ff8c8286631f7c3ca850514c10bbeab88bb12b4234ba169c5b70f8901de682807719e90b466918cf2857f2a7467b42a788b22e9a0b6c16d2afa34c211bc20307fe229a105c5271a5506c61378a7704d9069e34a8622828b0e6c0998d2e826302cc05a802e819b12847e6408dab3e33fa03ec55700eb13e41ab405185de2e9a026c39f070e2e8a011c05105a6008c0268c7300ea01f40d38c83028a108404689a718da0684ad4407d80a20b4c0268c7300462e3403e8c83028a0134028807d19060b4c63982d118d6008c2d1852918fa31dc0668c6d07ce0e5463892c527d20a9c44140cd80a20b4c0268c7300fa320c2d18c7d0fb6080c03a842100320334217873706fa32044f7871909c10336026805100fa320c2d18c7d05a631cc10180751116220c465885b152204c40a58c7928fe0eac0668c8080fb01d402882d3009a31cc168802307fe10141f68c6d17f631c40d082f7088d01d6028804d00ea01f4026805100460b4c6398075034e320c0a2804d00a2008c1698c7300ea069c641852901a1069e00c840507da2fec638841f03421a0a03ac04d00a201d40d393811905069e02882d3009a31cc01184052b722fea03ac04d00a231bc5c6814905a631cc1c48203004631f4962888b1106216c03a8131028b2fec1f58c710eca0ff41988c6c82630144168804d18d6008c2948c771dd63afc14583cb2b5901d6028804d18fa31bc5c682d318e60e240118c8307fe10146368bfb036231d2026c0750a8e0132066c5192d5102360a980ef130101361698051009a01d42a58d24809b008c028801905a603340a2862d0d5e01340998131011a1b6c3b281a7079e082a0d3ccff07ce3472046c1330f2a15f47a685a5011901360a286af0c5a0334011805105a60b4411b96f1009a0f3c69c820b151a0e8499a82f7034d082e1058f4d0afa0afa026c02300a2013413f43318e0629820a2c0cd00460144098833102660f940a2808c87cb08dc0988051079f14a4ab54331879e04c2153c28b2c5506e6a9984848263008c028804d046e09fa026c0cd00ea008c1698051009a04cc09a878f03723d3409841b98afa23cc78b81a11a4504ce1c983a114d901360668075042a008c028801905a60b4407781330f3a49a45468237037233bc6ab804d07da27d468e42378a9601d20e9cc1b080a357209dc3eb184103362a6807480ef1014606407580a20b4c03b80750a86349203bc075270201d401180510a8609fcadc807580ee1abc028801905a6033469580751a6234945d382050c5a193c36d8a3f1a5e1e5453087d3289501d61698051019a34941698051019a)) (q (ReplayFast.packedGroup 6 0x2f214bc9451bed01ee14b807b0fca2a5c14b807b0fca006454d43ab9f220b541ca82b50be10e561ca8c6d075631ca35ed1c9239e1dfc8e345e19c1e2dac2678e2488c7100c5c5442382d6279c156876886ff304c1fc8d1a857f1f9400c88a712a101ee14b873b0d5a1f9400c82d70f8a0afc16a807b260610dc49f81e903c607c435e866f127501ee15f82970c92006432186ad0fca1cec16b87c509c61784453874300f60dfc12589672476108c53e848e88470b4447988b2857f0a5c3f286d5052e01ec3278381052e1f9436a82970d5a0b5c00c873b00f6092c32486430bc2193c53e8165091e0afa03dc2970d5a1f9439d8019114e1d0c965807b13b90f3e21183ce87bf51dc54194b88663008c94d8eb8852f0cc42168b0d052e0b5434a92c90b9a09241ef8023093604fc5138ae5059607ac0f281f12b9a54f40e54331a5960a5e1ef829708c63e442ab947f123a1fb401183308bef26546f5446388c60a5c1ef80230aae51fc2fb891d13321abc3568023296a10d439096f888c70a5c1ef96f10aae51fc48e82cf264e2b745268ba886634a6c4cc429787be0a5c7c88c752d6a1a8c198848f199a029c56586b10fda0b5465a82b5080617c214bcb0d05aa1ab41ef8023052e2b9424789a8852f2c3416a83df0aae51fc16b96f10d5e1ab401194b905860a5c11f80bd1d72268c0d0926f0ca25b9a14bc0231d72006414b84631bee2bca586c02302ca02f256bcc9709aa2c92543d685051209f487e4a679802103466945f1a34a466c2f88b0c87972cd426a8ce0872b2cc465f83fb19390a7e602840d19c106a656b81a9150e2f5a0d4c39d072a37f2076c3cb0b4e03b40d4829e879703b453383ca92fb26b44be4ad794da361c1d18bba950f0e5c5fa455d8b4a1e5c77393fe8a43157458784af0a41274609781c1102a00ba2aed1b3238e128c8df44ef89de53621efc9d115ae12143f682d50f621ebc543891d131e51fc2ae8f0f06f20b2c985815b07be52e2543cad70fda0b543d88023150e012411f8a2712fd2c368d28fb10e7e441a543c9d115ae1ec43f682d509361ebc0118b0d0596037c5434b0daa02011c586926f1aea4c2c328859b267653241bc8b2e966310242018c8e965f13e427b835325712cb6513804912fd2b5e4e8849b0046059453d4a87847e0b2c06b80491f22123c068c0d118f901ee378834b00f624fa4e8d2cb13a127be1fa8de492eb10341fb8c3e8bef17dc4f7897493a32a1c3568ad705aa11dc4b9898f00461a0c5948b2d0d9e4b8405e82cb034604fc4e84b2dac1e4344157966f16152b5e3578ad69653141c282835295bb2b74b374a87a5962a1a586d2750b452a1e23b8b0d05aa25cc5434b0d88ee1abc21a81e525762a1e5438b0c95af52d424dc0230179123e24d8ad7091d13fe27f8bdd07ee2f32593d1b11f660a1c8574b1ba62a18fa376c6ed0dfe16b2589cfbd221e0a048e54b0fa35e129c8d6470d961e0e7c3864b0f96260e8458d49dd869652641a945f793ba25d2293c5f70a4e1122586c023161504ce0998cb519220e5c665437f93560dfca334b0b965a4a0459745a38b465a9c8d947c3a48e09ac0af87c30bb52c2663f867919052c1e181859c960b332433d8ccc96071fac9d54b01a506466a15ccc7318de31b415c8c7095ff1fb494d448d842e123257ec26905a92bee5938b32947b187451e439ba726514a099c1331bde0e6c6c241458266051467a469f8d3e49b406f96ca95f30a048874af7975a2eac5d74af5898603749d44af3814e05041a94af1949a2ec41c78ba2950f59bc2558a8695df180c99c4aed80d605644d64aeb8d3e2b92574cb2b09aa331a570cae117292b9e1c683a51b8d2b9606f82ca95c72c3c59983a3165126665958999198d2b86650839119951c8675b861d1d06195cb828601276e0d4a2aed47f03e24b8c390837885430b0457082d507c20a842ae829e8b0316048d844ff88060fa45e8428f851e13fa570c2c11d5d2b7e5e0838f17cd1c963e286210e492b76249827d051d2b6e2d882d495b35674988427795b23df413b8f8e95b30a0c13e908295af0ab4157908a95a717c42fb91ca949f16c416c4a0185aa0b7c07482ca926b12f493786228937126c85d48c98a220c12372c1ad10291b7e14190d48b8f1b942e386de8e631cc406d41418282293a3c5c0e912691ace33d82050fa6163c015840d0f161acc464872b0f4658624eec9dd173a0e145c849dd873a27721bfca0106fd2b460538acb858a572a4d5c9ab15962edc1c38bb495970e7c1c68d7095932e8403c8b36958f59cc85e4ac584ee3d72561c157086d2b0630593a8938b4ea400f8e98870713345e14381938a0e0c1c0839917810b5e20e82d6934f269c13a8bb107362e821c1cb950706328255fcf771f620abc7de49c59ae62ee41c68c909213271485643938a220c0a17fc2ff0726242255dc67d29f52ae699d92b90ca127be13a839b13dd2ade26b84d316992aa666f84d91665041e2d381070a29108e5548df10816310a16bc42305ab0b5c16a4ab5862e45c2559d30b24dd2ac60778096955f37bc31c8dec95530ffc1fe8c5a95232a442364aa789a6162c7144495880a1252552c03f260e25fa551c4d72bf92a8655084d5098e2d6a550cdf316b929ae0778a6a953f19f41584a9d89a613246cd4a998bfa) (q (ReplayFast.packedGroup 6 0x18ac0684141817a08441d387ed059e107409f85490a9614c400c89a3047e21a400a8049007e05841a884470eaa4a6c59a86930c96050450c89548dcb0aac8a241078dca041a50cc9370b591116b088445055a59524d1c869047e0e9c2188a188e67305c6ab83f91a3903360668fd288b3108400c80a9134611641a885ad06c619a2217cb71154257a412c8f4d085e221c4828733144a1c3c2658b72944b5b74716462bacaa58442228663095641fc315969912224a8caa049a3827e4eda0f7cfd303de3f324c2c4af094a417a425c0bd038e26ca18cca95063111864c2884a84130824512410f8806118205bc019005e043c05b46c78d8e268a48dc0bd008e246a5d1ccf51e9a33fa5ceca890a29298667f84d5166d111e09f9305088d207e40f8a60972f132c26a8d9a96972d342638b4a97271a54b2f4b358c8a2cd25bec471097d2dde5af8c2a903f207c2bf8da488bf117c5c98c0a969f2d3c6318c670b0a31823b6c26f0c464be43b64b7596ee2dd42c28b7c972716346704b778b1615fc5bb4b9180f22eea5c7cbc51b710f5e1eb8fe7050a3df25c6c45b11b10c5e242953300f5020682590c7062e45da004c80700120202087c717021d2e2e1908f452475251e4a388688e2707b43894a43873a290a5a7c58d169d20ae156882a96f32de469148478b76211a277c59b09dd022620e80889473083c51c4a55845629524ecc22b13b112d61c884b48eaf10ec3ab4833841e20ca41cc7ed10711c4e0f087128f7702a43dd4561863615825c4c45d16ad2e06203876f07de30da5bcc3fb07de10246ec412f827a04bc0174b47a8465652544c1cb033a068c2784909829e1f12410ca8915d50c9e19384d509a62d0a385c76f1aee208467a43279682135c6a943258afe2fc2190c70b064a0c841938ffa86430c8418f90088e17242438590bd065a3fe2169c7af05a506a60d484d5168d06e60dc8f9096032c04856432586460c741929050905342b441491a096df144417e4b4f8b222d3a5b6d04b218e0cbc8f949bf937e0f0a5afc57f0b1a30a234dc8a3097e1a6c2364a97952e36525adc9d3017124d692389348827104c2ec8c8c8217042c0174b578f4e130a5aad7051e751b1e20f82fc8c4b189436349d1838a27425a7c5871c8d2cd622d848493cf279c1f895fe9663111c9cb8a9a965b48dc26b84d316c92c967e782611ef91cbe3e9872e94e729cc2424b1b806e00ec7ad414182822972587d26f14292bc691984d32c992b8e1888329205d2a8e6cc8d851b26557461346898c160d943444a15942a2a8a1ecc36106c60f641ac81f491cf2b8c57846bb9af21aecaf68c5a8d77102c1f88de087cf1aec1f388e7078e0fe435d4afb9bda38a42028c5695e70cb48024af186562b967f7827922652b8e1958add850e09ec7ca4ac78a86196255fc27b1eb92ade7148e25099a383a3e0c7c10a292a8e5518b6d09922dba423c85b0f9a1f5c72747a781b21e9a03ad53300ea59aa304c8470c112a6e76c8350952f2d2426c8d9295073e3413d8fd0863342fc8b8831923b529f6a0792430d971b2c9d943d983ea0f641c9437b8bb60dea1e6c7b9079922e645c851e94f7214c863928323a90f9e1f38df094c3207c6d54a4d834615d23d0d4650f4118ae86b8fd504f2448a07ec62b01f91e861378a3b0f421dda51ecf8321e20a048444a05a00a0cb487849f3915e40124f3cc6707e630ea3e0d2b90b3918ae31590ed0622464a3dfcdab18560fe46be42d38f6e1efc3e082d28213042418049dda726491c57549bf875229aa4d4c639240926766168daf07f235fa4cccab7169d265609a932083cf0e845c44145828a079a4c9c253061e071c0e1860b0ea919b633692d492e3162c2bf8df90746392248dc1c513651d560e381c312c51c7613787770eca094c187826f04da28ec3bb801d003e264a1ebc283051243a21d5c3f5081a378214bc0ad1339053e33783d71236255204cc017004a3be4126407b8132153403d409989360264abc82968133126c03d813500f6126c995899900f6126c10681c92d920eac0118db50aa24c840a7809914f60b543d88b2d1f221c721d5c99900f6126c0e49321029e026401186a314f60b543d88b2d16520eaa38ecafb09aa59f2372ced324ea06ac3aa46d998aa133c627469180ae185458d429785aa1f7c04c93aa84170a5c10543979522007400f86e4852f0a5c6ff840d188d0a5e201840118cd07de05189f283cf31cc640839718d9065e38e93ac813301ec2a38098815702ac4b84099804602f403d8135004601ec35680990d22063c997898903e605544ca4099852e266434881330d22079c14b96f10d5a07944cc82d5059652e44df807b041a008c04c8031002e3adc1258f2503ee1abc316819706020f5ca3f93ad128a2984b5f870908da130c4d48abf158e1b64b61952b1c19065e1e3817f041a078491d931d032e2afc0b185351d265afc13c96c3215926fe35786ad1bee294430d8940852f1ab44cc807b0d221abc0f282d5059605fcb7881e7259652e41a9834907ae0a5a4ccc48d00f5265651e84c31d7122ce0ba8769929e4eda348c54b00f51a3e081895088c71a3c2318b828d1f100450240058d621a3c34880048e432bc4a84470d94be349468d83ed1a7d09fe4df827e80f717c403d46d58e1a2b8a2f8c0232742) (ReplayFast.packedGroup 6 0x118621d80590fed11664f78c90884f188423644218c8e1a8439e43598df638da0bcc28505063f42057c0af02f20d621f2c2871f990f6e5ff8c590c72315a1ebcab313b90eae8688ae32c1d0e5e2ff92e885a708ac036802e84bb12b42f2424da9ca2df210ac7430cb1063e1eb86ea82f315c424c415591ee0f920a8c2c9145903ae05683d51d020e4a045c2d30a59021e0a882d701d6022c0bc8019010d054604580b3016a085409a853502a20554114879d0d560934a3482490ba20ecc5ce81c308b1055604580b3016a04d40aa80190d5505560748151011604d412e854d0a8e152c29a802302f625644e681a302aa0ea41d98a9b05aa1c0c3f8842b24de2bc20aac08b026a14d42a6815104ba03a40bd89cd12b2068c4198155075a10cc21582cd0046152c0e68547072e491c36389a315e2228c3dc92f312da434419486c882ab05ec074854d0a96022c10a81350a6a0ef416a82692bb620840aa84670bb2207a09cc31b23ed022e077808a82673174632412b98ae134c62a41078f5e1edc2f1935081171534011886d0032041c10a83ab025604dc045898702a610844a786670272092401185470a9604cc1d681ad00da10d43d88b5707b6063c14843db8046038c4c141ad875a4eb43d784348267152c2a381910272044416a82691e5e04cc0d681851f210eae08385470a9614d412f802305aa0f6c76583aa87b756f4083825f05aa054c21089af01d208542a3854b0a6a253c01183ab08da20e42eb944307aa0a921cbc1db15e1041e077810683e739ac0f9920b0bea48220f9c5ed0bde48320f6c329068d05b615482af22b501de0b68076835b32d46488cc717fe1f6c9f84175931a304c1fe8d2482532ad485f41078032054410a80230a6a152c2a38175027206b44c481f3265e1ad4ade81ed00924a5c1268129069a17342e880a72a9a0c14986810683db56f435a8b2913860d241828b2f26765b9c47741ad82f606b40248460835b05ec10a815102ea04e412e894f0766008c2a5854d0a8e14d407482d5135e0eac41c8acb035a141427b86f10e0615cc3f8839707b61c920d6c3510ada109c288862507aa1f1450581ac82eb07b409b817508c3085439841ed849215342a3854b02a20854011825d03da4cbc230931b059a25b44ba8a3b2cdd118632c846105a907b645a817b02a209742a685470a9614d410a802301d20b344d7843303da1b1e4fa8a6d1922358c6b98d8f0e82262a0f6c1ed0e3a1e842ce41ed8322196412e89bf03da144436387c10afa1e7c4f787091422101c503479f8cb259546638bff2b0e211c3cf49bf8cb2167428289bf13de44bc50884070366281c4f94a1198a2307c62c8c57186a1d0431c898a93df31d42038bfe937f19644d1d6552d4526361fd8407188525d601196a288c32bc4b519393248e3e4203bc46100ed0eae9c98af086ff0dfc1d58c5b07ee30e21bfc37f1a7d25ce16b81788d1f331c3478e2292c722bc8538a9287e334641f88c1090733b2c1658aeb1579146e2fd851a8adb145454d856d16611c76137871d14a507b60f681eb0a22215a223cb810e15063e4c6892f080e51f20aac269288620e20a8c151016602d409a8447042a152c94380ef296505460778215088e063c0aa815103e2008ca72854b0a8e23be34d8af0831f142c0c741d383a6100c2008c68888f03bc223469785ae07d2223c697026a0854223822f0f3a152c28192870ba203a440fc961039607b40ce839307520c12223c697026a142410a81630a06152c2a39481250e341c2e781cb0f1e0d442ce87970342207ca5c844724d633da41cc4672bb520d62f985ef0bda43ca3b5d5bd0349179e54e85e68e630b5c522425996be09622b9d33b26160a943b585728d2f05ec10a8697083a012c522470991ce2bcc51e46c598aa37ac07f8e188d2f05ec16a8835014a012c05f468f8c723882315ccc90cf23332121c2432c6e2a622d7c8ef147e354a278c0d50d2d116641a82d4888f214c863917720963af48f7442f9a6e161469f425996ee161c6d0420984b208220a0c259028208045ae442b833e48f450889f08633337407ec67919c1034621585490a96034400c83c51ac20f043f6842f0c8a192c35680fd0d1e0d8c51440fd81a210ac2a18507085e1ab423b80191e8208fc0238b57088e03f4254831888570344298854b0a92150c1e28431085e18b4b7586ad049610ac23b80bd08b2145441c8a8888b30f143f682cf078235841be857d08b25c14a5089f101621c241b1859d14da29841478ad709e22d347918b1089e313545c84459817a070c4348d6112c60d842ce8447972e2d2a217c0d10a92152c1e287ed0a621ac42178869253a16ba217c01d0dd216ba215c0bd0b3613b45ce435d92ea27bc634414184b208245eb40d1828202f409f8531003208fc068851506ba191432592cb11a6097435786ad0d8a13c40d184e308b2529a1aec53110d2152c0a08549137e12147a796b5085a02f406888d305aa564c09f851529920d74b358a9b1dee4e7c544930b297d0d76024842b017602a439840d1828202f42a185490a9614c41be857d0b4a0344316847705aa25cc21740d1817a050435196b506ba152c2a489bf090a166c09f85430a62234c16a959301a2037c41083651399034643480db08de17342eb92c9297203442228b0a81a3)))) (q (q (ReplayFast.packedGroup 6 0x2463db87af0eee1f02041d13504f243ca03fc94f014e0d8453e40639be237a453b8c4280c321a43aa80bc80bb2dc455083a11615016e264941f0a863302022c28704b605ac9578082808300cc197803f850e22a2000ca0d215600fc8cb8061220a09ec30a80011f5e17cc8be80410d4618fc4708845030e3d52020c03f232e00047d78a0d2156018488285f300b61cfc15a804505b100c60e4821c8003466450690ab00fe00e481a803d230e0004018804500320184882803f232e185413d85f31dca1a9c31f88db0fea494c93382b501ee018c8c48f3908aa463425880a90476017409081c50081018e0318475012103de03f8a0d215600e40c1903480ff0184882803f232e185450690ab04f617cc8cc86a70c7e2384422810b0481016e01f91970d4e4662022c0ef007e465c022918900c2441402d80e30c2a2834855827b0be63ebc01a807f2c8e0624452880310121aa492988e1283219040a6838501ed01160978045230d04be0718061220a00fc8cb8a0d215617cc77280ef1f5e04bcb238307095222d48c94045810e142c022812f941a42ac0718061220a00fc8cb85f31f5e1674b2341278c3a11cc32a403f824e038c01f8993141a42ac0309105025e5bfc7d74127807e05fc0939186830f0abc8cc417f8a1600fa097c913007d049e254849d2326110c8c6403f824e00fc7d7812f0f06461a097c061220a28348558279025d00fe09380ef08f600fcb5e412780c2441450690ab024e3ebc13c812f2902461a093d035024e46640bf916f00465baa0bfca0d215617e403091052312016ca238faf290a282a093c127230e05fc81a8a0d2156061c8b7834f064611f464841878e9e523a0bfc061220a28348558279290a3eba093c127233104be2ce8f52824f283485588ff02170abc8be406180c2042c8cb861f233212ac8c3860308fa195a030c10b232e1d3c09382c1227601847d78a0d215645bc141812e80c3042c8cb8061007e46649ce848113e905de0bf88b2825f2834855917d069648ec1548c6c8217049c160913b141a42ac0978a0d2156042c7d78287006a17cc7aa883b108620f43fa88070ff207dc50690ab02163ebc1438c75233211c4505410b824e0b1c7728285016f0184115803f260e03bc97a8177030e26ec05b810b03e90a16506848d06960a12246ca0d24750a1609382c122762834855916f050a31b4097c2a922f9049e09393071f5e23cc8cb8a0d21563b94097848d060e16743c58b46825f28341158ee513e648ec2ce81c5038228ec3058365129e04ba4f9c127260e3ebc4799197141a42ac246d35f107a1fe4421880710761fd414380350be654cc0fbceb32311049e4799197141a058c0438127206a16740fb81af13e63ebca2c82d505b20eb424649f3941a42ac4f9935e83ef021c05e4127810e02f4093804704563b9410681c10c1607dc0174127810e049ca1148b3810e22ca4c9c50b230d23ce506861f04de23cc16a83a7069523ce8cc93a900d2187c1378a1911e62bbc50548ff941a42ac2ce826091e746649d4806500d2007c00e80132a6608ac50690ab1dca008c50882d51d6e23fc10889931b12167456091930f2e45f40d182af11e5286671f83af05a928463568b56941b466497d8a0b8956461a4fed49114d527d64fa9186937726ec37449f5894a4a74054918c93e74a2400146c18c161b024f7c3292515270e3d79708937f0f14aad83c28d131a2451d49a3812e01ea4c6c5ab2c1d262e11f8302930b180c48146c98d92261482a84a720a5260681684a5205516ae868816d24d60aa415784a322c10ff61fe84d31a010ff60118b370b76133c67c8cff17421f4c2d58aff19fe2e8401183fd166d16ae0118b370c5a3c0c63643fd8b5633d21fdc3fd07f6106a1ecc5910b1a355a084c3d90211259601180d0921f094c187822b130123be35c80f913f91e4e282821c8e27080c38783a31a41106e60985430836305a2d5ccf10e6d106e26984d51832008c58f43459c423d346f641998836066401185bb2d45066600c8199008e086420e808701d204041a28964883703a40cc8087008e086420e810112ca141c10e8cc700320d162a483c102621c4c0ad8946833304fc1a082cd068a0ed41d3850702220df40438023086606645ca8cc9190a2ffc6508ccb08361a140fc81490e221f4425a821d198e16ac0b788d7121e1d4c3c94199827e0e9c0238219083a021c2988a0c82ab1f8c0aa416f840a06640b748b583921e2a14dc6630535223e38182b690db18bc36e4847863653ca40fc5250c491fde69d8b3b09b234e20c6c18d14d503861d9809680bb0174070457983c215e23ebc74118b51f061b3826e8f5332ec7a68cdc8f3f2aec584479d8a4a155a3c5c0870f151c763e9871c8edf19bc15147418b221614629473d8a16121238ec7d71ab11c2e043802317ca134c5f146c78d8e42fa384c0a71b011bee2008df48de337ac2008c548dd734ec2698d388d8f444cb238fbe83a7074c701840d189503b605880ec8d571684a6446a19a72223c692466798b237bc70e972b1c55191e6f68c571c365cac714462580d605822ffc35f021117962978a708bc70d842f1415f9e8e057c2f1c0eb03e9111eac08d2c87e31dbc22383f10e1515ce019895e8ae333dc69f8d0b0f52346a2b6c08700462bda296d3171a61) (ReplayFast.packedGroup 6 0x173c208906d085212c41409519202910462f78410896327844d7884a88534164024904f2066196c21485bf0ca24b3c25845bfa0b252e481283c90952134c24e906d195e418c2df9385284a4b3a32dc049004602ec05484b1893a418a214c049209e40cc254849d20da418c4f0845707ba52ac81244118efe18ca0deca0f2591025697d92cb096201241a18341061e10a43be81bd0bea0cd418386551302089c35c8095014e289c96480bf0046173c0d794b9078e196c2088c831456356c43e86731ee9025635c877d0bea0c1c33b90532036497c1e4800b012a238c47a886d2a8119de252882b2039002e42688610d72002a2d4c0a900920d0496480bb017e173c91e8f168acb01249c244b188520d0c1a0830f066a115c258856510564b2c8184565a596408a258c6a7066a115c21481bd06860d04187830709624bec255902a89631df42fa86b910561b8c24088f50cba22ac96785591ca2407c2b284ad204112062fa85a90dc5115e3388953297110a61a092fb0956410a0dec341085206f4965904c837b0d042148343061e3a1c0de845709023d8a22bc8bf201e17d448082b50d4e1cfa214c1bd06860d0418785f5066a0c1c3be92fb05ae22fc22b90112056240496592c90d720ad482b85cf297210a47b28f570ffa212222bc1bd117e0b5c1a18341061e17d419a84570d7212c222bc1bd117e0b5c1a18341061e17d419a84570963402c48092cb25920ad481885cf297210a47b0867d0e7d115e1a18341061e1df42fa830708ae12c4319c6e326ba2482258c34306820c3c18384af037a1df42fa92cb259241ac2e794b9078e1b8c47a8861250a12948338e9d20c1115e0de845725960b5c1a08f6b090303bc4dd92c908523be222bc1bd117e0b5c1a18341061e1df42fa83072592029c2e782a508523d7430a8677044e10e4258442992020b0c07795b5034227f44dc81c712d106f61a08343061e17d419a830706fa4bec96592c908ae17342408225055a198c7448e85208640a474384390d721c6c7b184af20962484448889711a21854309900f208a54641049247139a0e9c475860f0d7217d437193630ef21dd4394863311aa209c44181bd08522ff238dce8701de26ec94e44b18b9623ac0fb448186824bec255901a88af41341569022883b3efc1568f9a85473db47d68ff110e23f4a021c023008658b469d405f95e24df49e240438046010c258896a808720e400c82cd0432021c011841d0086005400e80252a42029c098894f014a1c6c240925b14ea017c9e2404390720b3410c8087083a0a8c41e92fb28e64974021892925964b2402489af0b9e02fc2408497035e185c22b8281143d017e1fa840d080e59dc98683dd066a3662021c05f008520f641c82cd0432107438dc02301de26bc24081cd2c2112061b28a3a854720f442b883d10720b3401180ef2b7a12041518e6112965842240c83d2b7a1d2c0778839059a08640118af1039a111413692d706be1c6c1d784810b3a36542648d8c90af012405f483d8866008c0e1938315e11cd60118734907320e4011854319a11b964cd82af0dc920e6660802309923322414c0232c9d2026602854317fd201e2039654900702cc0e085db135d1f0e06087948f8323ac49145af86be215a1a7c5af00460d3a004c039134a0d1c00488428cab128432a478b865a03e435c92508cab48042568503243108e611c8a0882ef0b5c0bb45e588e217920d6c217035900860108654829f1eb40a7466585ae1992104c0651e3505060a085bb04111dde11587c28ed308ac51c441f883e25f2383c9c526211af602389d08d53083c525465580262e22231c2d70ed1053e3dc814e80a3118c028464189ae132c705463f8436164c3f340ab81560a8a099c13309a6131c62f4571895612a424e921a8acf1f443e58e2a8a43021c1dd436986d25a4a27fc4cd1b6d12e6b3a82d489635004578412f8f9604ba240c5d90b9a4dfc38340e78fd6039a187d07509020c3a246c6051205120683a8503095a41ba23dd2cf0b3602fa187c4ab20b501a6129830f1d6e019403489cc85df164c2ab40d18e862942033cecb15d6019c41c407f817a011c05d807f0152141c16b891b03e203446c484531d71034603f80d10a5e2cb2068c07f008e02ec05482d7123607c4a8088690a0e071409a813f0382142c23a895d01a211ec2a283c505dd11ee03f8b2c81a31d9c10e855680ff1434285854300fe11ec068816488f7011c05d80a9161e0b6203fc869038a0b5c09a81c1123607c4298895d0a92150c02380bb0152141ca80813f0a1a142c23a82ef01a201fc1b283dd2dae28521bad2951d960dd2177c521131a0bba23ac0bd027e0922153c4ff054d11ce2b88d3c864b162c19244438ace30221c7c38f173e32ac1c88ce6871f0e3c50b8bf8871f0e941c78bca87fb0b7c16a869505950e1635e91a923461dec8d342d196f20b446c58d0507d2360a168c77305a20fdc2018d76869f0d3c5a084c716790d3e26584d51a810a162bf858519c109ee13d8f77217242bc75a907a84f739b49418fb3124e442212dc53d09a622c2120c829235107de2fd86e283eb56cc52e4109927e04220c3c6a72171060e0118c7e82ff12e4190414d94da33fc1fe8cfa825f1a1433d94068217042c1cf83a51bad042e5e783a1179903de04380231341)) (q (ReplayFast.packedGroup 6 0xa6e0038248844f39e4a6142078bfa0026197800883e7008c03d864f012d077e73e8ac0837b187c56c417182e20abc154902482e3401c1568ff481f31b94b2040c98f4e12fa04ac00704950036003929e801717ec73d4007a59605c415186b9040e02540038033060e03242fa877d25f606f407c82db001623bc37181af11ea07dc43088ab22ae211c1fa86a70902197492f92cf0152538c2ac928d22a9002e3be85f50d720ab41e48663108e002c43188e311ea213c34086dd053618bc00685608247008c0438b9a81f3048c07c41bd8efa17d40d988ee8247081c15180c90efa05c435c8095060e0b6a07cc207054603243be85f502e21ae404a830701f2211c43081de81f34bec1038171078e0f240de915881934bec02482a302e202541a181f30246032404d80f9108e219c40b88e481f305c415186b9040e025418382db07f221c2064c2a3012a081c003803302e203e4113830705760bcc02b833510c225dc4238355079203248af924721fd0cd6448897885e710e407c82270fe61fec40888f510ca196a15dc43900b216da091c095054605c415d884710c20d0c0f98207000e0c1c09142bb840e05c41e383c9037a456a091c0490d7200cc07c881111ea048c37181af081a07dc8ad93850ce50a8e1a182a30576487c1798503093a4832179c343054648ac254955525910aee0548049259216a42e7847a85474bec1518207000e02540b880f9066a0d0c18380492596289c0f982d7017602f405280a3035e5c644ac82bb1492457215dc2ad07922ce45d2807918e10a8e97d8343259607cc0718095000e00cc1518049057633a490592c901e217343538189224654640368a45267e26ba15dc343259607cc04a817101f20c1c15d81af14910aee1518049010e4b2407885cd05ae1ad4ade8a45270a1494312846f074e5a4415e42a3a592091c2e6834325960634011833505ae12144b695870f2e114425889e10086546498e81bd1401081e97d8207068647e425591da840f4bec10381710d720254003830723b21c6c96591f50c66248443889152c761f24448816710c2211c2c88d02840f4b2c97d8207035e17d40b886b9000e0254183809d23ae0124151938505e6198c0248ce9012a001c019817101f2089c8e982bb222618a4a8c80bd01e2291204ec033095e027478084db09e63bea179c1f722890a8e2fa86b9006603e4113804f013a475c15181f70cc6451204ec5f50d7200cc28d89792c761de43ba8891013a224a151d1d1009210ec02c8613106e1ffc04d80be840f17d40b886b9012a001c01980f9044e0c1c103866305464b2c1798d0723ae1a9c09183411022522c8e842f3860e0d0c04a818d02e2001c01982070cc64b2c17982a30bea1ae423891d70d4e0d0604a8007006605c407c818d060e4db409183551026491c3fc9113129a3822179c5f50d7203e411384850a0623bc091877b0ffa2044179948923bd0bce21d843f23be13ec8ee42bb887a02845de42a382e221c404a420782e2025443885f5012a001c019817101f20c1c47781230ef620444308847078e081c0de85032295081e0de914483bf23d437140c9878e06f2003c171031a02541a180071fe23f2406481df1f4a0f244238867113225e42818fd283bf0634003833506860d0410381df0545081e0d781f683bf140c064c18d000e3f241a18095066a0d047f481b325f60a8a003d2fb068606340038fcb0bea05c47338095060e0df47df89791122226c44b8893103223ac96580c8800f0c1c04a820702e21ae43be82db03be063400381af036607dc15d84fb10563e8216dc03b0a350aee0fb8f9b083a1e2c2b28fcc800f081c0b8809510e24bec3be85f502e2063404a8335060e20ac7cd92cb08ae001a103c18d06864bec2558fd483ef012497341dfa5964bec1a1818d066a0b6c04a817101f20c1c0f981df0efa3f5401d8449149222441fc94f483bf0d0c0c6833505b602540b880f9060e077c7ea8fe500761124448886111560bcc72883c90ab23e9c2528d751fbd077e1a1818d066a0b6c0b88095060e20ac3718dbd11f60f1c44c8979037a3e6a0b8c04924b60d0c19a8095031a05c400081df09564bec256918283bf46548bd8fad232217bc019936b231e13d4254918482e30cd40b881df0a0646120efc335068600040b8850322e21df404a85f5060e13ccb5791812cae23d445588a10ab24b242e792cf094245fa0b8c095066a0d0c735830702e203ec52484ab035e159424e918a82e30cd425584f3231d032635c81f70eea4d8c3e4886112ee1c4448a814910e207e442381930cb610e404e8fc7019205c41e9881b0b963b2204ec871122a07e44308847032625dc35c80f9044e00ec21c80c907a6198c46880550e52183c103405580aa02743f940c98e2210640a480f9044e00ec21c887910f621dc437890503be23a49ac8c2f0192183c352865f05761a322e5c60f28a9001e11388f111de1ae400380330dc63f4c7e68fd111d620ac3308f9b0b96185445f8f8c8ffb47bc914877d244d1cfe9c982d48e533c544868c2e8e3717d42fd91d88cef07f464a467390561e2c901465b8bf603e435c8e728b7f2cac2658cc08a37146c00d4429adda2c82208c77f20d90256965809506860d041878335060e0634819904f1d2e41c47b686b900924bec82c92c90b9a) (q (ReplayFast.packedGroup 6 0xcf481c903f095a140c81d433d895640fa192c61d0ad10be6314806d0cbd093e023810105a5035e192837d02ca0a8406b9299049e01ec1b6898f27fe138206bc32505f20cf419d837d02ca0a8440c804925f64b2416a85cf0d2a035ca5c82cb154a0db41b582690d32138438d80a90d06583c3648423054d0c961be802308ea092494b834c857744045cf83a3197d0a861be82a10576242ca38807a8577008c325860313450a8630f82bb0d5e0df429d94b5123a1ab440c82a10cae180430183250e464a542ac92f7284a558c09f856b0f0d0c969d085568543192c15d86af0a76150c1be847d296a187c48e8019027e0c940f1879b0b5a0a8409f882a85430df4a5a86830542247428292cb06920db4334898c864b0df409f94b50a7a1a0c15088370a0a20640e592cb034652a44b88324906f04fc1be94b5123a20ae965966a8a770aec357837d296a263a15dc6af0d5a190c4158019114e192415d864f06fa14ec13788372b3a0e0241bc6ad0032229c357862f15860afa29dc2cf0a750aee1be92cb057518ee5c7863a90571ab43db847a904f270c3a84819ad72206240dc1c3016a02cc2ed865c90331694773837d2af2263a40ac013003a2bf42944813841e4f9400c81308f8b1f7c96947c38a0a25923cac1f9073a5592092c12508f51bfe3ca86ff01811c1e2c58cd684df09bc3838a848de7184c7eb46e78bfa0d420aec46b2b9a05743e246d9806a58e22c4c039134a210c40b883b11560cbc454928d0b124a4a313d2f90ac917a637986e70bd228da249c3390bc6099a02bc0e301f20a3c972805708d3124c234427b9f2209ea258c5230ddd0de636c8b20867f142403d422f8dfe08ba181c36d0c4e09cc00f85fc845f204c3ef85a527c608bc773946e845f169440987df27c60cfc4e994c90d8608bc9a887c306061bd42588393041a0f141bc44b186720de625883789027169416f83038d8608443f184351d860ce49f283028d5303a43544811888a0d3a07ad3e307bd013e02780f49007013c46b4801809e20023d5c04f0f551b7602788d48d7f434436483292c1d0bfe3058272828b0bfc2a6814487a7054c1e94653a38e1a9c8e2454f82121672217c6010b9616b2159c61d1bed0136077804c820b166ca6c404d8032083c043802306fa03a405a80b3020a01342ed947f0a52296c38d84370f5e00bc2e194b500de155c458868308ee19f47c9404d820a021c1be82b32596088c7c9804d0b620b34390838f92020ab4543404d810e1ffc33e804c8567021c15987ff123a134c98c854f171d0ace082837d010e59d42d8838f0e4219fcb374157912a340433f8dae820b0df405980b501d2083c011810524b6187c36e86bf03421d2c0ab8353037b18043a1865282af021c011837d02ae165c2d882cd0f5e24b41c981bc82af2bf44d54105841e0064159810502ae182c0d1806d03b61d2c0d080e906fa10bc96482490ba20d443bd826905aa1fbc224442f885e0a420abc0b3016a03a4043871702621974096815707010416159837d016a03a400c820f010e4a5c148842f0e2e04c432e81050202055c1a48380885f083c01181af0c1601b40d081a30386076c0c7805f089210bc10e8a5e856703a400c880300da277c1594803816602d410786bf0e2e04c43148101090a140c78b42b3841e021c011837d0c1601b40d181c30e9612140ed92fb06a60c842f3854f043a0aca3ffc087004636ec0438023073e0e1c5e347fd8f723cec451434388ee11f41a1848300f51fee92d8352825b083c09680b506a214440174243920e090a3f9c4070dd3045c18444bd81de4a7405180a512e61ba2044d351264a12f404486e48f8b1c6c75b42d785ae200a3c5c2d713711dee16b88c88edb0b5caaf40d185ae03420fac2d703e91da616b88b480c30b5c030468985ae1a2205bc2d7016d1b0616b86c0884f0b5c21345e385ae178a084c2d70211057e16b815e81d70b5c075442185ae10820a8c2d702a11d5616b8b6e88570b5c215473985ae2422394c2d70ed91af616b86bc8e4b0b5c3aa471b85ae2732380c2d71365053e16b814e8dfb0b5c54846ef85ae1c921c9c2d707251b9616b89f08a230b5c28846a985ae1aa2334c2d70cd11b8e16b8a5c8dbb0b5c52a46bf85ae1da235cc2d714451a9616b8a308d1b0b5c39c468185ae28ea305c2d70c1519ce16b89468cbf0b5c4ec465d85ae26ba32dc2d7126518ce16b88148c430b5c310462f85ae259a312c2d712b1185616b89568bfb0b5c4aa45fb85ae25422fac2d7129d172e16b86be8b6f0b5caa645a985ae25122b2c2d71285158616b891e82030b5c080455985ae1f12296c2d7145d146e16b87df0ec6251227dc2d7038204b40e2881489b70b84368811106a112e604382d8896309ac16a413b94ca04ea252c2031e5104ee20d813b0a5912769d0844889032abc65a447b85ae256a224caf100463ae221ec1f92aad0afe16b86ad057d10e61d195e6883b1bb43cb44198dde1c042d643d385ae08344d843c9800e093a1a8c351000e0d321a1c69327262bd21a0c04b1eb10c261849043209e140c256904a866b0aac941431f92820f7a184c4ab209d049e301812681b714c406d42f389720b6216dc2c927510aee37e961a82eb05d467b8d850802309a055c2d701550aa618e8309063e3fda151c39d2a4d) (ReplayFast.packedGroup 6 0x155c1ab942d00fa13ac124859d0366010c074860d11b106ce6c98b49152e133c94d8d8c83530c841a98a96834b0c24afb8323061a428204dc61d0135059e043839b0971047e23d8e5481f721747e440e58d764cec22040dda71a389a050c8210582277204dc4772a49024e01e8b1a807300ec01c951080df15e49e740539bce132c5ac404f809e2d8c5b5972b1641013e2658c4f1c0e5cac707403f80a6470a01ac2850e0e336a001c0a1007e013c01a85030006142ca64403588fe4e9a001c5030096013ca8080190142000c01a850b013601bc38b81cb04220ff201ac035009e00fc97d80a100961424285854b0a92272c1088700809f00fc97d80a10a12000c011808701de03c401a85030f2e142c2a1854910263c5ca6480410342576c4e582cd09c20e9c1af804e811b176c469403f807e023423f8092811b142497d850b06420d4c0258503013600fca8080a1000600d499585430a9226640b292bb0352123c04640b985fa1b2c180403fa5f6000c01180ef006a00fc0ed85090a16150c1a640a1a5f602f405c850b01de142405040b9817a03bc001803500965204284873d0a6203c4074808706a60d4428895bd023e1cc2050c04b0a06026c01f80352902000c027854301420c8405e802301e2076c0998cd10a2256f41a78413100d028601a8543007e000c05e802303b6179a027c04b0a06000ca4080350e7a026c00c844b09ea150c2ce869d009e02e405e404f89ea00d400c80030896012c28194810e7a026c34e859d0a8602e42818003290200d439e80a1007e13d400c844b0096026c34e854b0a92150c29892e10b3a012ca8097190f3221a400c8717039608440a6804f15420fa414840a1807e13d401a80190006112c025850329021cf404d869d0a92152c2a180a108620f12050c73d01420f041b285f50b3a286c05cc0230bcd0286025873d0136006405094c914c6072a050c73d0b3a096489787350179026e07480a316b501b6183854f064100fe281803e809f2c2ca5085b8808310cc3f8403f800600fc27a94d9149a1ee4020866c807f012cb1395bd29ca13d40d240358006140c94384f50b9e00d401f8a4d29b202a424b87b9008311441a0403fa50e173c96780030a12142c28180350f2e00fc02589d3299212fc020802312d901063808213089100d60018035017a5394aee806c806b539494385d509ea140c025876b00964b9c01f92870bd613d4281850b0a12341ca408003006a01047f0804f1fd602e47be4041a5ce00d432a8041061e419482e85692006417c35b843f0c263d5411092f0808300d497380a10082128490b404181f600cc01a809b0082484a04dc287044202fc04d970b08c1028601990e321da43a486e909724c2436421f80fb0d6e184c05082250f6502e601c86b7065e02e47f38fdb1f420aac37989bc81730cbc35b892511ea23f445588450c7a145c488404f9ed2129c7b3403fa50e173c27a85030a16142468394810096000c01f81e903e2013c97380b901ba4a1c2e780030152125c466899081bb15d401a921121d648ac910906d244e3fa490d916308760164110832f007203ec75d935e817352dc93c92cf017a1314036d4010891014e81f8423239d013e281850b299200fe94385eb09ea140c28585091a0e520401f81af0f2e013c06e9221244a439c9118fe30efe0a1c666403f809600fc05e404f80a647e201ac0350b0e1f5a01ac7411c3d000e23885091a0e11ac27a850b0f06012c28192870bd61754001804f04c603740d78035047611c42848d0708d613d428587830096140c94385eb0006098c2e6952501ba06bc01fc0f10e6100d601a922b061e47e40d980b8806b014c01f806d006a401c0d990ea80db3db40d98fe8806b014c195803f0d6e1e5c01a806d048622a441d8411081a22ac07d836b03d901b6b08828700da489c0d28b4e81bb02e401f8053a19647d47e4828700a500fe01f832b065a401a01fc0dd20e2401c7b68411006a00fa06ec0dd21d627047c040dd81f600e4945936b244e0a1c7f440b99fe243cc916830f23f20a1c07d89ee80a747c429d8308809f179423892870b9a14bc23680dd003a173c281804b0a1602fc10986f90b864b3c325400388e24a1c2f585cd00961e0c28584f508d6341c284922521ce41a4911832f0072000c2978ecb0cae11b489696111fc6014c00e89a51076494c4409447040e4ac476080bf02ce03940d7804f2515000e238846b09ea000c68390e70f06488c1318fe3050e5a8a001c4f50a1211ac23892250a1641a468390e7065e1e0c91192870baa17ac02580231d1a3f8c72c828710860d1c40b86932e0a4a6c3f280b9035e4a2c00180f302c627ec01744e586520cac187434788e217942244041887e088435b865f06123f148f1885323de3bf407d8e590cc2010441d884111a21de43ba88ab11d6183c30884e5100622dc5b683470a3e1b8232fc2af124623f442292ad12223da21b5cd5f02c60daa32bd4830b9a397a235c47108d6140c284879708e225b2325c7b1114511ae01192870baa17340258869047e0d0423587a708a5098e23892870b9a098a0e9c1d30d1516b64e394ee8ad3408480182ab20d914ee865858923d51046184877d0821145e7ee82ab1f3d138634081a30e51108e8e3858921750dae28b84e4869b0c841a985e6867b))))) (q (q (q (ReplayFast.packedGroup 6 0x34b41a68d4e84cb0e6463f42638a6234ea11bc15b2609072e6d888732d5106d669683fb1a0227fc2238d3b036a07a40e5854b175d072e1d183891ab20a6468941b5aab6344c1c4838b1ab215345d741ab8cc6149a0c1cae5147904f609e872b1fda05ac838413d861e05ac7f840f59d2a126a050ca8f04c900ce09e857d030600cc050957904a61f8c3dd800326a21e5c992960f28e603d42d5413d8afa060c01980a12af2094c9be8c7b0afe31f2050c18300660b540d580d3041e021c01182b500e215f49a88813264a004c00e80a1027a09a4500837b1dce178a09ed6b9078502862be81ab0306204c019935100460b5409e937d102a028466841ab830600cc2be81ab00fe08fc16a82df0d2a4d444a087df01ae0c7c0da85fb1032274c1fe81cb0776123c15c41cb8ac20ad4038826b083906d616a82df0d2a1f7c9a885590ebe2504131813f2d5a0c144e9835f07f906ae0c1803326fa06d209ec5b5027a1f1416f413d834613e478b403584a61fba019c57d046e08740c182370356162c019857d006a13b40d1889d192e04f41be81cb026a2e641ce855b0681072e1be889d192e29041248c7d131619fc2dc82cf18fa32bc643945d051a44e41ab909a827b068c10881cb027a056c0b28319234d04f60d1889d192e08441f981cb195e04f4a808ed2846f15f40c180330356162c177803505be2c2c57484ad0302152c5cc8cb90f9e08dc65c840318f90bbe01982df2742060a0d5c1ab00660f2a129c2110346056c0e54033804600cc1298ce109a63392129c033006a060c2be858b00465a8c0118cdd010e27940d18253113a1524a0f82cd01aa1db438480b3016a0c342ed84b684a7008c66e87cb010e2e6418c81a319720ac42a48237868210444438885116e23e421f933b14ae1e14368886b192e04fc18040338a8633340c18545068215f42a1821d010e008c0d7858504a62e5424083a3198a14bc0d182b10822221c0fd88b7120a18ac6618cc9046e052c38780c5287a4954a618033252639fc94642538a8633142a283410a860874043852f196a2e541298cc28563083c0e5813f0729094e42f811182221be20c1c18308be150c129859117fd094e0c1845f0357150c66641838afa060c21d82ef0c1206ac05e41b58a962ba20d5c087173206ac1a68c7d192e045c20381b5101e2e642748cd502960d0421f88bb104a1e520dac02319ba31f433e8087173207e43b1933b0aee32bc0c881b5105a2164158828d059a321a0d5c087173207e40118cdd197231f4b3f93950cfa1324443888b110a333c45b886f105e2154158828b089606440d581b5195e044408b828d192e321c38195b315d6094c22c8341087e0c0222cc7630fba14cc4a48cd50c765104652444b804633749ca8887116e021c5cc9279087e203c1a0443f89ba13a4a1e8cd485df1f842be93830876150c2c38cc50b2a15f421d85870a860b7c66282ef0b7d10ee40481838b1a060c2698c068307008c26a8b1c82fb13542698183164505ce043817d02e6118a21cc003090910be26e85b488571644aa3840527e5056e03f813f0392070409a88130ce6056c29083c10a92010a0cbd6f1268a36d40cb84ba862b50a499e96a882731b0c3bd400180020c3c18483152061000609c9179065a000209cc3130271109e2ef8a690cd10f4e284850b06a1035e01180490176028c054950110d24b2c12480070936059400c96b527664bec96483fd0b9a09cc1e980d70b45108e40a8698863f1f7c18f43038f5e0c0a057c669015d104e07792b683c317340f04285802a0a1201ec03d0db11046101843881c3010c07040eb83d603aa010c01f004101ae03587768737068c215437585ee0dd20f0c5d9171903ae0f080ea86e7263c48e82f706e504ae3bd8350810b16ec1cd8023010a163409543e9808659d21a3c187217502161cd857d0b7611241a3808508a20354011801909da2364ad28aa6810b0d1c2dd84490736068c3b6820f0c660fa43b185b509de02142ee813087d30e6c0118aa687370d1c2dd84490afa2cb41cd82ef8ec61a4c6cb92a709220064376851b05dd0e6e26a858b16d50dae72f8ecb00f50d1e26a84d30afe2d8c0118e1a86830d1c1a0434d8ec6166440643478b760d34554834719c50d5e1859016869b008c2698ce2868f008c26a8b328683337c2a18cca86375bd4648430d816602d406a82191da624f4b8c81db0bb62bb2180c0030a290bf63f188f727f61e42177c9f705d90aae224845116590a1601280a712fd098e381813f06a1096605180a50f15090e19e8329234d08ee4878750844b1ab421742219c4a3d346f842138892008c316864f00ba580c5b84207a752597c35841ed965a528475c409d8636027202bc7d50fa234b2021c29b0086015c260821d03da035404384330ffa14bc17785a103b656f421341ed8a8a015e02b81df80461baa02bc057059a010c06a870880af03bc02b407d8172167202bc023039a0b3402180d500fa06cc22282cd0086035403e81b30006434c02b41b3aa66188c261407d81de00641d780230cb20eb41d382cd008601f410e85071036077c222953309e206ca0efcc9108b237ec184407d859a0ebc011865900fa1114b51407daa6601f20d9c43308620d942fa865d0d12077c94d82d880fb0eb41af8365075e0e9c219822b14de) (ReplayFast.packedGroup 6 0x1962055c505015503466fb85dd0bb21414159860111b202ae28689d2811314142a180d9011202ac0de40c9a3fe128490340ab811203642a1801908ee02f411f8a150156032425f804703d6517a055c0bd0152048405d804728bd022623e82130fda0b3c32280890a86036400c848308ee1d0c30092c9017a21a410892d70d5a07b403d80d10a1a0e9c29889d3299202ac21392bb131a0d3a109c54301b211dc36882d52726152c0a082131541022604480190db64fe2044c54301b202242a180d9037b11dc16e9393142903662a180d882db4b8405040d981b2021c011848308ee11f43a186012672561472a850508a24b540b6850d0786583c52c8833028505b6011808704b6146206cc02308ee11f43a186012b0a3954282845125aa15c4166960f25964344993816d069d02263f1801908ee06f450a81e101b20222066d66901990ac637383bc82570e9c095426d8b8209b214bc1d7274a01643e784152dba147c389870f0bde52b430986d311b61fe43fa88d105ea237434387aa851b2d4c26a8daa84b33adcaf78259283505ce0ad8173146901063a6804084db10c410f426b88621a5a134c9971b8509961f8876500ed08964ba8ae883db1abc11241e788161ba20ecc0950e9e04dc14741cb858e261c17f41b39b2229fa032c26d00ca06ca05cc0b9042e021c0bd8700826f4c9cac796f10d6102e62a381370a6a0eb42a587ed077202e404380bd0a0a0b944e9839b08a6112205cc087017a1e3c2a3804b042e04dc29a82cf075a004c00b80150a961fb41d983b902f602ac05c971903962e742d287250dfa528424c8427136d072e2ec85df08da4b3c0f640ab8c2a24dc05540dd81ba2da2091d655055e584208acb8303ce2dfa084c4310211043e51a8308800b1f9400240c182b64cc2015c1cb0b72099460380c119ca043c65d812301c601541468cdd0f9a07642d88341059a57640158c891932231c46181fb10de241443a93d319620f84653871104d64eeca188c2f07221cbc08a895e83b303046728265180e01542068269024607e40878cbb010e06641848831076a07641a0428d821e32ec3f78543008509a61328c07018233940878cbb0afa163c10e8cdc84cb043c65d80c119ca021c00c82cd1072322402a80d50f3e1c24186872d196103060878cbb0182301c28095790b4a010c409883904c711740ed40c1821e32ec0608c9900aa048c20381172cea0664184410f821e072e2a18cc8821f043c6038cdd0396502467241cb99ba043c6038425010e5a0ca10931f110e222c2c181fb105e336440788b1021e301c09181cb2a1632620e5cee7021e301c2be81cb19ba5a0498f41cb8b3e164c672972b19b1043e0198425010e072c087953704c616843d442638066072c131879f23e1098e0e58ce5084a0fb415881a11961072e043937d103233740198f4c821f043c6588123040633943ad83ed19ca00cc3cf93cc821f043c1a085450a925a8a087c1a1084a021c393810f19ca16944df935105e6072c409410f82460e8c0d082030ee6098c09f95931e2e1d4c2be80550f3e043a131c123074632641ff8b7b110e221448288f900664c220eec7c903f218d401541d9874e329c00380c10086150c672885b19ba18d419941d7840622e464a40c1ab660064b3a88510fc620e40eb8043000e0e9c07484511e8607d40f086ef0ec2030423b8471083218320ebc1992ce9072e009801d04d214a20dfc351078106d6337829683270a944bf416f8276202c03b4149860e2e2a097cce1190e04bc6574143869e1bec09941139c4e0e8c6f641059652141c4e5405580aa04142a4828d175e05246ac410585721baa02ac2b9051a2ebc08281f9035e098c6a5814b144228746a9858d036a05bc0df8d5b03fe1f3451988c71186231408a811303f621d447c93a5039635640a184170eb61e942d993d103260fe4917927126c6015447a41cb83f207fc46381fb274a230c45e8905116e28cc3e6870f03ba1b4c36b943d0a3e5b7402c86130396139c456889f098e11520e5d39b05d2122c3ab41bf82de34046a98105035e16340da82631a960a345d781f902961dcc1a68d4f037e356438e870f062a076479181fb116e4e9428f84df00b2131c08c41bf82de34046a98105035e16340da8851064d05be6a981050b1a098c6a5828d175e052c08b816f1ab215243754105820a0bbc6ac41058836041415c8d52820b098c6a5828d175e08143e981051ab620640df8d2d0a02353c2bf81d7062906fe14681051ab620645d782631a961cdc7a688870afe22dc6a7842f287904163e9828d175e08141318d4b029606fc2c588c7120a0a8c68081051a260e440e5826502dd04161468baf037e233c44687371a5a098c6a587d3118e24141518d01116e147c22788c3117a162c102814b07c2150468f87b1082e04146a784c7275e066c6a184870cea2002082c2631a960a345d787d3037e231c48282a31a02233c44687371a5a15043d688b7287a1374082426589b60c520a1c2631a960a345d781ff118e07ec3f4814b1a3e050c68083b507c2165c6898b4318fe0e3403c942a82870a345d7826502850bbe2a48d3a836b34b498f81b51e990ae62a18d3a851b151c043854b0fed05261d28c7e804f0e8c0a4802703a21294a188573298509ae1c8843c83b3221c463873703b2)) (q (ReplayFast.packedGroup 6 0xb7c6f680111c4200d403996ab1a76272498f40738022388401a8e1b0892076c05a80b31a7601cc0ce81a105a6377c410875d1ad501ce0088019016600d422481db0d7a3c5c013c011004e38a40398ded03fe100c69d407380e6004401a8e1b008602140c881950336315c6ef94b508925b9c3d882bc810b140c2be80111c4201cc0438be5040a009c7148333118622f402180351c361d642b18487005634ec042804d0b4502167148c57081a0c7a039c0111659009e2d28c570afa00447108505165a009c1f48dec804f021c5f284250fb64c7c7a6814707d60df4a9d8d951bbe270cae14011804e38a42cf80271c521f849c18b670a8a389c0428c57002237b40138547032e19dc4438905116e07ec4418be503fa00d470d81952ba610542978e1502961c4c0ea81d7274a137cb6e880100e6031c08c4027802237b404280270a8e2f92042c0111bda151c5f28203006a386c9be8e290a8a065c3c4805480233a5401a8e1b18ae03d40088e28806b02142a280c51bda021401a8e2926fa315c3f0829717ca14bc70a8e2703aa223c6ca40c5810a00d42ca8e28806b0a5c042852f1c2a164c0628545022200d46f6411197ca389c3e4814b0746044411340c5852e2f9406280271bd90a5e2a38084818b031404241138ec616649794085810a1354710408596ce02146f682a31c52500414b4085822638a404280c5022602147148c571c42163c3e6808717ca07e4166844901aa25b43848d031da6377a042c1130086021c00c81a30b36087444e896d1c421124042876d016a02cc8e385db07010a8e5b3808717ca009c10781a30b360a8c7768d948547021c5f287cf07fe2dec443890503fe14bc2a28e150546389a14bce210b321d8c0898ded11820afc042834483ff0acc7104113808655e462b808717ca010c1a6802b1b2a28d418640c598ae03d470d85930439009e10187cf0ee6109457d92451116232c62b81ff18ae5cac21287730c8e080c3e78afb248a220c43a8887120a21bc45b81fb111a2b34567852f0b2638542a28e270226031414b81d5287a01e426e802726760bc42d98dde83ff07fc7104075aa6650b403a4213842627721bac54913a90dce011956b125e0dcc2068401156e59d4b0e437381de008c148964e86d7086416683a70d010d5e077832f8872112207bc0870c76008c49c80f70ffe0e3427f4327a366472c8878eb51f790c7e7108c57001e38a218cc02306271514563430f9a221334686430d822e0e6419e42dd8a8a0b72127d53301a609c40788047049e01ac2fa430b820e0dda180c8270dee4ffa17fc04705ae176c39842f581aa021c7388d810a3a4c2c1668373123a263c295837485d32b845738ade848b091403b42159642136462b417f800605c68eb84ab23e905a619791f702d2143c4da4169895a47ba0b2c60b1ca5024616080910429025e0bf81a480bb05a423f805d004605c4a7e405d804605a404b82e902ca11e439f805c812f15242a6809685df0a941fe42e98a86151c04bc023012d0b9e23e8964822b0454523844281a34aac06888410b921f0207ac773084a015420682e716ce021c5f2854512da07e407a8e8a85cf06bcb8540f58ace0b9c3e48def01ea389a173cdf101ea38a2157c2af1c49065e0cb95d685bb12ec04382df032f12ec00c837d057e0b740cb82d50a8e173430180230bee4e4c29a836a85bb008c15f8b5905aa2c0c26a8dea857f0b7425d8087057e0b9c26a8e2285cf0b741d0822485bb151c25d42bf96560e845b442b988f211c403d80db81b65bca154c52f1c2d06960d282a9067a0ca4189909e800b00640024065a7260192157cdeb16ca388c6c995fb1c250346157877d01a106ae3be81aa856b54cc9d484388567021498f424584ca276a116c07703420b42005c313001507163cb850706a1070611684210c9a4f6200dc5c711ea23ec3fa889908aa006c8fe40578fb2015c6974101872e02248694071a62601fc08082d501a601c2080c07f01d20912038c2b500e207140e08047020218cc34b802f0262199404d852501520ff4033800314e50916108810103820064319813100fd039e23b853701cd08560538ad105aa1dbc219855883a30d7c21884330f4106a605c82d4829f2aac443890503a1030e06190ba82070c8c1859032803f1fa404481030e9e10d40f181e50a92007c16781a904961234b45968d06a210dc165814f0b5106a63a7801f0a9216c416787ef020602240d4401f8fd21d3c21a81e30206022410a84371c7e1c6430f92d70026007c12287fb057d09163a78a4e842b17143a78549156216c4a40931100f60b620f9c03d048907265648c6c82072d440448103076a16c403f41038e9e17142ad89190fde0854081948103e60b3c0e441f385b24ea40f942158e9e16c2081c2150e9e1714081855b2b2908563a7923a84270b1439c41ed83da084c187832b1eb5084e194832d1f0507b618482e7065e3de20f5c6710ba5072654b84d108ee4e4a0dec1c9069105c605485a28243279c3df40d99fba09e489540d18bf220fa055c0070789022e0b88308807300e47fe40898112022c0118214811702f40448df70e865bc428280ab01a24b5427b8a4d0116294c9be8448811718046fb85dd05661d0cb7885050a1a532427b808b0e0603642ab93a10cb1036630d89610c4e) (q (ReplayFast.packedGroup 6 0xac077803f044a000c668848508ba01c402b81310a22034c2698c7d0cfa030a069c0b304924a5c09640c381860d2464b405789a6279200dc0ef0036083c02b80d31f2251fc00c92fb016a0b5c40d92c9252e17445ce40d3807e03dc06a80d32a660d5a07bc01b041e03bc05a80b305f210e407b4057807e015c085806506ad042e02b801b01de3e4497d848501ef083c01f802306ae0aac035c7b1086a5a4202bc01b041e03bc04392471f2201c4124929701d24b241a885d10a221dec40f893c806f00fc0ef401b807e008c00d803700ae0154035924700ca15b41c6830e80d703dc011803f00ae015400d80ef02160b340a2855f00d6134c105410b95b603de02b8037003603bc04386830e42269c166967507c254cc07b92fb00d612141bf40f781de0b340928219007e021c07780292ac6063c98d844080af03bc00d805700d705fc14480f480af00dc115801b007e008c02b85b100d61c6407b807704ca1d442f482f281ef157c532829903d2078c0b2816e80d7021c31d924700ca045c07b4057806e006c077803f00ae014410c82cd086a54cc3d8845100d606c421c837280d7006c01b805700a2086421a87b101de0b34a998451007e021c011810b04ea01aa085c01b006e015c0288219086a1ec407782cd2a66114401f808700460f841ae83a500d710e4adb4057807e59d40884037803603bc0438223006e015cb3a8683131e247408a8f0f07ea042a02bc037003603bc111803f010e008c0288219086a1ebc3d6805700aa1c844d395c100b3134c3994057803603bc7c88223006e0144166838f1f25014601f808700461a0c0e9853d1162045402886b3057500de00d80ef1f22088c04383010b6201dc028813b073e0e34787871f13f2342200dc01b01de00dc02b805925f60c042d8923900ee09fc09d8485248e54cc314871905ee570414e844d139d016602b811901de0d1c14391cb000612ac59340578036008c2a48010806f006c0778f91060216c497d835b0a9209fa00dc01b006e046402b86a715f1015e00d80ef1f224bec02c8580806f006c0778f9125f6160402b803700b312ac8e5405781de006c7c892fb004601541ad8fbd055a07dc7cb403781de3e4497d858115a6038c01b81890956443a00dc057027e006c02c92390d4e0ab445f914080b34bec077802300221214a9982cd248e09c40248249252e03c4127806b06a217d417b83030845006e02b92fb01de008c8d38249252e006c0088485248e54cc12782cd06a20bdc4ff401b80ae04fc94b91cf04920c1c0778fbd25f646cc01b91cb234e00fc01186390c62054c24291b90d1e0f6c02c84cd081a006a0a9d2472a66093c166835105ee4cd209fc057007e008c02a813f2396052e31c84d31aa904fe011805525f61a9c25591b0823303bc7dd86a71f79015e08c80ef00ae049600181b880af03bc1488119059a0b04247805700062c9a02bc023007e01541a38057010e2e1c298826107f60ca41958d2f174e525c694411981de00fc04385570232491ca998523059a0a44aea827f2b8605d208cc119023711443d885972d21046601f802315e103ee043802301f61144adb4117873e0e1c04383830ffd0446043802304b503ee01180e3130611441cf961c807f00fc97d8543004603ec088801101d2046c91c803f0092150c3f782290436045c9be80b32d8a1c3427d893d02321be40ac94d51aea147208dc0fb022203a42a18023002200fc3f79239022e4df4b62870d02321b3c2d14119807e086cb8c893d06761aaa08bc04904fe57543b281f729fd0446965803e81f7150c3f782dc808b038c0b88309008a432a047c0b51036275a01fc5450a8600fc3c985090a0a03ec28c403f8a8a150c10d8087007e1fbc4c7937f004625b4b6291a6807f1fbc18383530a8615140118659007e021c127850704ae12ec4b680ef01c6472c7de90bb011e46e2087c0ef01c6482482c8fd3008a435207dc087097500fe01f80fb00461fbc087969105aa11445008285104218fc2a182f4821f008c2a1964a807f03ec01183190056043c28484f50a16140c19e803f0ca61a9c0c391cd0b124702087c0ef0632150c07d80232802038c13d8b05020703bc071832681f703bc01183131f21030e50981030185020e0418ff081eb000c07d40cf99ee346c69c8d3d258234da063c019024903164b285568103020401192cc81034c940408796810b0f0405c83bc81030224176407382a601744ca403596d6135471240278be617b48654011806a00440138073010a315cb558d3b018e010c0628d95080e47c40b9829b284609641848081218e2db47e28117023608f411980890b5e05a43489114818f009c0638ee7010a01cc063829317ca34ec62b8d95080e045c08740c79a76021462b8e29081a004471087cd006a50cc70d40c5810a315c0398027002238841da83b3000e0e9c7738e2717ca37140ee8e28810b0044042808716590216039802717ca02146ef81a11d8629040ad889d1c52156c6ca8e27073a14341c2408580e6009c01a8085018a1f8cb5895790f76365414d86bf0c0e1e5a062c027006a386c0088e210afe38a402a896b07ee47c2042cbe5010a04fc6ca83ef00a9021609f8d95006a386c0088e210afe02147138a43019e38a2042c3c7060e01cc108802727ca1d9c9f38dc480e7) (ReplayFast.packedGroup 6 0x106c01f83d880c7006c02182cd00c6035438484d300360a6c06a802300aa093425480f880c700fc081405781de0b3400d8ec328ba0a6c3f18043006e00fcade82b50f2e022402f8810806f00cc011803f19a20354015801b0536013401b82cd0e1210cca5484d30036066401f82250046334402b80871732301467087f3192e56cc7a1801b2b660e9c1da81f5057a5c142288f3b0ddd00de01f804d2b7a008c66880d5044a00ac04384d319722e6460287d901fe051cb0980f105aa335c64b8caf0f7a00da02fc01b0086035400c81e10dfd015e01f877308be015c053805f059a02c4ae582bd1071017e043803f170e015c1458773004600ac00d837d0b5a134c3b98cb918fa03f4444891680af015c011802b09a60b34011802b0f961dcc01f80871732301463e80fd03f210340978e8b270d015e01f801b06fa021c5c38057197230142028917111620bc9eb81bb195e06549c340578046134c015404b8a920076011801d0021011690e82871fb900fe01f80230a86004201fc543003900de769865105ee107a00ec01d0cf2015a00ec045007e00dc00e801b06fa021c5f4804b0a8a38ac2c9852f2706385c3d8806280af00742a28045007e007400d837d010e008c2c9852f27061eb43d880572c42587c44388b700be15dc0c8842b278a31645c28c5100c7114422781d680bf021c00d80430156008c32c80ef09ba13dc27c805f1396584202fcb95068250f466140578036010c0d180b501661974028c01911bd011601b8045009600fc00d837d010e13245ef8e0704061e24699404b8992383a022c0370046012c4b680448097007401b85450036010c0ed844f007e1f641be808715aa2fa470f8e2b03ae385c23286a918b603fc4f14045803a151400d801d03b6113c01f837d010e01142c28be11c3a14bc0eb8e10808b007400d804303b6130406a803f006e086c1be8045009602d417c882105a9012e00d8043010e5884629827f1da101160d784052e5612543338cc50f4608d201fc037003a006c021808700462f4c6f884c90cf2379c0228c430b2207e42a286591bde00fc13f8062807f151400d80430046164c01f40458036010c2608aad016a0114a1281a30e9a237c3b640458036010c6f8821b004637a42c285a10fce073401fc481244d00dea00801d8892006400d804306fa008c269870b2c5e032c3ec888b110a20bc42a801d006e012c05a86eb0de21b1454f828b04ba3b4cb11401d81aa006c0218023003a029405480b32e0a1bac34d86c50f724ee201bc01b008658bc1be870b0196220c43a84d300461bac05f803f02b200da01fc0d5041e197449e81a3033a076c9c782d3104100de2698e1300461bac33e801b008658bc1be870b0196221c437888301aa07a42ed8dc30e2a36c41708037272649bc22b8066806f1f6420a87091ad21a140e786dd103a377200dc051003600dc01f808700462fac66883a50089006e00d8057003600dc23e85a280af008c96a866d2b7e047a028c01b00d600da026c17d18f900de01b92cb003500de01b80ef0036008c026803f01c601444c281270c32260c281827680a300dc00d80230cb200fc04380512b6e20a41cf801f2c39014601f80370046006c32c80510b625a441ba80fa80a3008c01f96a3006e03bc02680510a0e09da028c03701de014402b827d05063fca02bcac51eb50146077966f006e01442558a8a80a300fc0b5870a806f006c0118659007e16c40288057006e01c455b403780be006c01186590b6200da038d69108a100de01f8023006e100cb12405f80a2006c01186590b62013401f807080af014400d80230cb216c4026803f00be015c038d1a700221a8433d822080bf014400d80230cb216c40268089007e0e1411040578036008c1928605013619642d8803f00be015c224405f965201da02bc0d50e35014600d80230cb216c43a4873b126202243b987972b0e276c3b1876500a2049c30e83250c0a052427980572baa06bc107805f0b6e1b9415e40578482466a028c01b0112008cac3803f05550136038801b011215f43cb8051007e03dc02680c30046042c10592cb003e523c02b410b80a200fc07b804d0207008c2c68132818700fc011802b1ede0a7c2668a66809b008c0268cd080a303dc028804d01850146028801b0046007c2cb86590f620a52028c01b011201c42be8797259603dc028824502760b5439d87490696544c10940f78afa000c28c40d3a97219ac1ef407180e200fc0118cd10187006c035803f12e901c600d92cb01de01c41b4801b0046196401f8adb05920dd4155407180364b2c23e805680d711dc08d40578afa03bc25684a90a321b7c7e940458a920d6200dc0f1003600fc0118cd1008a01acb8240458036008c01f8057000600ac42b80bf008e011403884d318fa19f40814071803600fc1128023003600ac077803f010e134c0198c7d173219f4087854906820e7409e8f530a0a43aa022c057017e011c42b801b007e089407784390046334422d95bd000600ac96b82731ca609c4166804500e20db411d811102320d1c06191cb2366090c49540c38d4e450419a91b080e3006c01f802300560c2c1b8823b02220d1c1b786a72362280c7a940458036015c011802b0b5a1e7c0779239008a03d202bc057003600fc01180d519a1015e10780230036)))) (q (q (ReplayFast.packedGroup 6 0x40408782eb0e221d6cb0382e106a21b440a740278172009c11682e4804f04d406b817f004e0b940d189d3017208340d7816303662a0416a87b10fca0ef4025859d0a1200da025c5e306be0b2a01bc3090252167408e84f7218a25ec8ba403392de019a017c037002100960b18ab08047000c85f40218a96008408f83428043000c57f970301b21a4c35887c72d6a0bb403f81810a6200841be80c50f860f1453580ab07861b4427b830700d653644e9959308a64c2c01182a704ba52a453d4023804a52a4592804d00f2008c02883150095009606a803300f203d414784d505f5008601085050a322bfcb81818100bd0086010869315fe5c0c176807f0302017c28c80490afa0c841a9835b174601dc20181028043009434980212e0a00ba02fc53d09aa02f2012caff2e0610b403f8017004a02d418b807b01be0b044ee853f021a144428a81c700bd047e04482e68237185c25584a12239046666680790085024e0bf828701e900f60a886a48073024c01e8038806f19042648036822f4c3c06682870ca9006e00d82ee806b006c01a411580360852060c01b0181044e00d82ae8223006c1bc410f8036267a06ec01b01b9042e00d81c8820b006c18d410380360a32080c01b04d103fe00d85e081fb006c13640fb80363832027c01b009d014e00d805281ef006c0ae40f1803608ba00cc01904dd03be00c852c81db006c2df40e9803610a2034c01b00d101fe00d807e81c7006c23a40618036018206cc01b0281035600d8b748197006c59640c980362662061c01b10d102fe00d8b0a817b006c36a40bb8036285205ac01b1e7902ce00d85b88163006c31b40af803627b204fc019114d026e00d9500811f006c7a4408d8032138a043c01b047d020e00d96be80ef006ca284071803602ea035c01b0179019e00d82de80c7006c16c405f8036087a02cc01b1631015e00d8b48805f0064017405180362d02025c01b1689010e00d8b6a8083006c58a403780362d82011c01b167d007658b801b806e083c00d815b0096008c00e82630a92010a011c003003a150c1a7805125c2010433e80230ae2015c24f9202804700dc00e8543069e010433e84c909a6014497080190006006c01185a50386206c71a816d1b96100c2048df50bce0b3441c836b1ada095430b404180a24b8401b801d0a860d3c00d829b0032021c0118beb00060df40208205098e38bc2bf80570b4a206c71c816d1b9a1f343c484090b7a37d42f388c7076a12d471b4057800615c40644051806e006c0ad820f0097068c04f4041806e02d400e80410b4a152402881a30a02012c32e4051804600742a18e310006391497084890ae247fc25692028083008c01b801d0a8638c41a7801b0536000c0778e4d25de01446fa82cd008210cc41c816d1c8a4b842048489019a179c87082870a820364988921c80a300dc00e8543069e02cc05a8019010e008c5f5801b06fa109410187891c8a068c046865c809700dc05980510035010e00c80e9003600dc0ad820f010e04c404788130a22015a020c037003600fe2cd8252806f008c025803f1caa006c044808700860f1407480f101560f0cade8041297200dcad98797020a280201bc04b007e006c0438043078a0f0c07880e9011256f402080ab29020404183803701de038c09d805913961b1c255940480b3010c00d808700960f141e180f101d200fc04495bd008204eca40801905fe02a4050404185ee0d443a5866507b900fe00d80870086012c055803701de00fc07a817f00060a1c85f84ab219500fe021803f0046050c02c865d00865a4415e82d501d2021c00d804b01560f0c1e2803f00461d2c02f89cb06ce02bc020878d1dcd017e57581eb29720f5422b405980860b54043801b009602ac1e18037007e03bc011836506c2595402c8aeb02850166021803f0046115c937814280af14140df40438036010c07782cd006e00fc011805f00c6035414d95bd0e120ad402b85a71da60164b2a84450e66134c02a4059807e017c02b85a70036010c03180590cba019c02384fd270a15ea033c0ef0432018c06a801b0086017c02b8023003e24b41668709007e169c76985052b7a0ad414d803702560e4c2ce8157280a2674269812080b311dc27840578036010c03180ef059a56f415a829b00be015c01b8023225e502c00f8e5500360354011803f05360b3438494a900aa010c03392cf1da60162033c4772bb9018e03180570036010c07782cd006e00fc011829b2b7a0d3c15a94a9225e029c99381c11ca9018e00d80630086017c282803f0b4e008c27985070a9224b472a87450432006c074812b00cd018e01f805f0036010c07782cd006e10e4a99829b069e03b4222405f82261f8c031806b00be1e5a035c7e30a0a561c3c88b550579018e00d803f04321ad414d8057059a0d3c035806700c61c0c2fa81550cb901ae761945d2951018e970801b008603bc16695bd056a589c35a829b0fc6021c2a48067074e018c381870502c20f343c84063803600fc011834f008603bc16695bd056a0a6c01b8e55264e0a3c234827900c5019e01f808700462fac1a781330ed21fcc2f34063acca520407c40578afa015c01b801b01de019c14d806300860b3401f8023169e4bbcade82b52c225014044801f1caa020c993877f1da6378c1fa8c6680cf) (q (ReplayFast.packedGroup 6 0xc841a9804e803b0074014804109aa009a020c06b1d2a008a014c4d7003b00a400e854300810076269801c80af102c0bf404f809e015c2a1801080af135c027854300ad01ee082840b01d101de2058409083501d600f803480e7167c10e802280df150c02688ed005901a60798a4880875adc01185050a021f8c3dd4031804a19ec008402580d23894012854717d100960128ccd074a38ac03485451c490096021820100d23894008811900de009403487ef1c4900960128de100d238940398075006216845204075823201cc03a807701ea366462d84071a7d01de0b18a6a804b0464012807300ee01d600883b50ace01d203bc02500e60464021820100f63724411807680f701a4712804300220ebc6668e2b2aa20aa203bcd9900d238946e482e32b92392c70b85391c5501d6021820100220ed41d38ccd1c56372431c954e80e70464021820100d238940378010804b046401280d880df37c43ec83d1055101a602184d9002100ce0348c54800b00140194069800a0452008c0050021019e002868e80cb001406e402b800a00aa02ac00500a9018e002816680c30014375402f800a00ba02ec0052d15016600283da80a70014503404f800a0322026c0050175012e002892c808b0014059403d800a073201bc0051ca900d60028658805b00140314029800a0162013c00517e5008e0028066804323dc3f183ad0c5d006eb08877d003328f456e8182800b001400c80b129d6001400c8ab1004e017200cc005003201742a584128033001400c8a6a80131b8c0954005800a002408f800929be002403f80050e9e022496586ad0d5e008400d80b9059e10c409b806d00460e9c082828f19ed008e00480050e9e006c03f8089010a00a41a8401b80360024002874f2de201fc044808108924b540118547078a0f0c1a882f707ce0282011c01b0939008600d8009000a1d3c03f808103ca008c029802d0a8e5bc47928089078a0f0c1a882f706c615943b8802129b60f9a016c1f1059e0182011c4490037002435780050e9e5bc403f80892596006c061806b00460b3c10380290b3a0d44082808503b23d1c9d0814c8053002435780050e9e0b3c09b80c3040e021c03586ad259600a476981a12dce4e8411280cd023609e498740298bfa0e9c2fd402381120f141e1807705aa0d4457582f7297100862b580a08037001400cc0b9006e01aa007c03d0595002e2be90d10016003c2518044801f07bc14392088017195425784a707c90026004800501020a6c0058439001e5c0c0768081000a002414d800b0872000c00797030fd61ac4adf80190036045cb08401b80d22e4a00cd7032d6a362410e806f009d003e1988225089200d43f287ed27260f0c1e28557005201d43c0400b800a0a6cb5a800300120204035800f00160cc411284490fca1fb41e183c50f3a0b54ac980df0e361c3412e8852801f030c01080f701ce02fc06d80050536000c222961124ea045a005d6b50fd65c0c35c86212b7a01346c44009800a0024025806a80130014004854b004d002600280b9010200242a583ce8013020400280b900320ef41aa8249030a003c0b186a3061203d40bf88350966002c00493dd003616742a88c908013446c004907c803706141be93dd0b3a152c551400b82fe03d4b2a828727ba432c86680230016428200cc249000a02e404087e5076215542a98f052536069c01383cf0059003e03280810032294c0029473031614142a585470a6a006c00280b901020f3c041811305aa56f4b2a846d0412072c261819101fe003c0884065800a02e43d88a8080331d1c002c06500e60014044807f0e76035c965807b06a6027c324864f0fca0064167808c80f70014a40807a81af1ab4002c00500c901ce2a2806580d64e84001806b00ca01cc58682d501ae01ec16080fb011201fc15080d92cd60c84247810a81f72c3416a807b058201ac032807301ae1a8c07d8531032e0364247808e81f7155c01082b90909019603585f101f604d4106932f000601ec03292470d820cba07dc0fd161a247406c82d501ae03ec047807f091e04041a940fb961a247416a80d701f503f6586891d05aa035c08180fb81fa000c03d84850582022403f848f01f5040e06c8b0d05aa035c047810500fe123c190810185820cfa07ec471248e01ea07dc0390d460c8407d80fd217a42bc84581ab215903f63518261236a03448cd40fba366098485d40f7818600841a780e70871039634692a481b303640018fb281b312ac7de40cb81ae48e4008409d850e447a029d3cf0cb1013e0278052811b190c12586490fca1ab404e855905a2023419081b2818f152406c80c70195036637a95870139031e37a81b6813b031c176400b8016027206ac09b29fd00ee0c580fc801700ec00540c5826a4caa032d24700c902f609a81768033187c00c40b58afa039203bc0ab1395017e2588558809b03dc233404b8a96012a01bc54b006d012e1d98037804e019a016d6552ca5009e0bd85470892006c05c802d0e35006e09a80b90a8e00dc172808100960ec4013819f034602044e996f11e4a1dc42b283670035012e025874f0102151c013404b835204d405c82e5033a020401b85470d2a009c04486af056100de09a820d2609009e05c8027041a08dc1db83a906fa1c3409a82d507ae03ecab5957501fe) (ReplayFast.packedGroup 6 0x3e0048053011e3dfa004c03d006a003c11880370012022402e400f807a013c01c8049001e00dc2898026809300dc0048231010100e611880370012017201bc03d006a013c0048037011201fc1a8403580fe00d201bc00f0012013c01c83d3006d00e6011804f074e10cc004807f06a201ac06180410e061a94139803f25f100de130804c806b0024b66803501120a1c4574035801212f407a832906223d82004c003001100a601a802c8013007c004802d005200d62a18477006900a600480750045002600f8008801f001425e82310245002601684bd009200240278023086210cc01e80370072003c91f82390592239a007c04f06521394007802880730024027803d006e0ca4024835f02e600a201bc4bd012500a625e8231006d00261188049005a0c1c19c8337004610942188433074e00f401c82c7059200a40044049809601fc024404d809a09e404e404d897a2a0a01bc037050e2afa01cc4bd04620e5c0f9884110fe23ac01c96552c22006c00c840f078e1b3413080d10b8e595c4d44049897a013c024833d065208c41488b00809700f4013c027060e0982013c4bd0462009a024c31d00c90116029896280871514030403d808a150c0238c74806f401480982791ed5006e00d9654806b4e4c1a7402b89ca2812013c179164d007e0098022803b10cc084401380d6004c024804f005a00d4020807f0422010c02d801d05860b1405382a500da19bc072401d8026013c016801d00de010401e803500fe0014043802b088a022400f804b160d004e0168035008201fc00181af060e5b7c0098089006e012c1a88027072e52e41d380f9011601a418240138026026c0264013805a00740378041007a004c00a804d054a175c298846f08710136016801d00de010401e8035000a111401540498866016a021c0430059011e00e802c8087010c9378073009900f60029388806b000c9658049097a00742988485000a021c04d80c3151a25fa00ec03d003a1c9c01a800501da011c575403d8046017c01e8073000a1124575926f00824c2a01ec031007a009202fc011003a18e43938035000a018c575844900e600c402f91ca80c700743938035008d017e25e8f92808f011c0028023035a008c0238163058a0b0c00e872700e2189421983b3030a02b40da80eb009e01f42ce85cb0a8e017c031407d809e008c97d93ff05fa00c4012840914f101c60118047058601c403e8217017a01040408139004d01c60238023042e0b0c12480bd00821d540404047897a0b14161801d0e4e001403880850aae0234041947f008e0ba43f19579020e036439c80e901960244203804e81231c0c0e2407d858a4b240538041013201f2041c0070862020a046c071003a1c9c05580470aba07da042c07100461fbc003925704a200542e780410549020e002815f078101c605382c3097a021406082c5003a1c9c0028023086610c4020807101a60a9424987b701060e9c7a392a500e6155a041c0230866172c00e8727000a0f0402f869f01da020c3818030810b0074393800500461fbc2ab947f00fe0104a5c8081004e04e42ef82110d6a0c1203ec0050b9e091c0c9405d869648ec027401d897a01742a2807d00e600c401a801d068101f602e8073004a00c40118545068200f601e84bd00f900f601e800501065a94070808480cb0c8c184405d80ca031c0128031005a008c2248225272612f4041807d008e187402e407d800a0254003807c810b10240274083800a01d4b08407d809e102453a4047897a00c400e8225005f1fbc011401d800a3e4c589400f858e099a002c01d000a008c00783a7126a00bc03e808900060074011800f074e491c01682c7086210cc16485cb010602dc242400f803a00b4163807d004610c421982c90b96020c05b8003011200140239247126a1d1c1e08547001d011e00e802d058e011c0018091000a0d94035871b1319020e19c85fe803b008c0209435003902061a481a5009d0076011807d008e518c035821100fe022c2478041051e05ac00e8989018a097c02d8139037901f60238023005a01fc02082c9058e01c6013843308620022023c023008e08440354047804601240718047005a0b1c16492c90b9a4a5c124804901c622fc06189e104e624ec1a8404780e201ac052945e801301b4004804e801f12142244005900a008c01682c9058e001421980a900d6030c4f4800f01021b92002c02d058e008c0028805252e123c778806b00fe010402d828f0422022c1a4816b02721ed400e4005800a02a40248070800b02a403580c30006001403e860d008e008c21989e9005a19a437282c901de020679d8252808f02a40388047004d01f6061861f05b600dc01a820925aa11dc2614005800a007c0114005815201c4023806b010e2014002808100fa013a040c06b2dbe008a02dc21100fe0104124804f004e025c28293e4808301fc014c0292592012412485cd07c20104ade81f710ae02bc13983e301461ee4165802c808300a414d8049296a1eb406a40298102150c014402b80b600aa014c0810a9602042a48083005201ac52081a104221414061804107c20d444d68085127901060278041010b00b406f804c810714c4040402980d600a45204081805a01ac0d08a41005e49bc2cd96e680830c1c2ce83c106c209aa014c505004f))) (q (ReplayFast.packedGroup 4 0x8c005800d0a0a0056183958700421672006c00b0002008c02383b9075a001c183807f1d861e5ca3780448017008c1dc83ad000e0c1c03f80030002009400585050b3a007400640118012431c03d8f7c801b006c112400b80120c1c00286bb08162ae402c844121d10016004817f218e019c2c78058800700040038073004a004403b80090cf2432a000c06f0536000c003807f004600042a5854900160054002400b807e000c003830700fe10cc218801d007a0f042ce836506ce14142fa86e500160eaa000c003000e000400680158a0a00f4004829b2c2241fc257912e801b0a6c03f8005807a0024b2a802b03da0064140832d1fe500060038307004e01fc006801d0a0a0004183800d003a01fc282859d007627ac1b283af075a00b401e8005060e0b1c34b925700aa106c00a80170c7205545d881e71ab9003618383bf06be00dc2a4807f001a167201bc54b2a61009e01b9473006e009c003830713d610cc21883c900fe14c428a802d06ca0b1c16481510d2e15bc32d4037800e0c1c03f8027003a16743a38007060e01fc013801d12c600f400285430296015200ec1d1058e0b2400e40278a92001c183929e800f013c0c68023076a0ecc0038027006b011c00740278012013c0c68023007a0e9c0038003090a491cb0884ab20fd) (q (ReplayFast.packedGroup 3 0x260008003008e008c2198007060e0df40048073018e4ffc20d805311ee0adc06740098002011c0118007004a00241dc85450016023c07a400b881600ca004c001004a001c023841b00a6015a001c0010046001c0018009018e011c0078047018e04d400a805301e2258a004c001000e00940048043000e0c1c0008023004a00240028001001d00161d683b9008211ca001c0010016000c06380348007001c183807f0046000401280030a0a167400e801b0079000e003800100460094005830700fe000c0028747007a167400e8780800b00140124009801200c420490ca800b004400284412a9602d2005c00700fe) (ReplayFast.packedGroup 2 0x1180130046000c000802900e9000e017801f0006134c02a400380062eb42a58d388007014463e816300f229ac06c83a51a7215246aa4001831a001c1838003001200049ff96b6800300040238023000e0c1c0128005011e010407a83f31a35)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35261 : (runProg 6 (evenMask 217) (s35261,get4 s35261 0) p35261).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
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
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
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
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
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
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6517 := (m.poolC false [29, 45] [30] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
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
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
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
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h38 h40 h70 h84 h86 h88 h94 h104 h106 h108 h118
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u102 := (R u38 Z1924 38)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35261 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3327,Z7047,(R u1 Z3 1)⟩,⟨(R u15 Z763 15),(R Z4268 u86 86),Z7745,(R u15 Z763 15)⟩,⟨Z1514,(R Z5065 u84 84),Z1514,Z1514⟩,⟨(R u113 Z2569 113),Z5750,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R Z165 u36 36),Z3613,Z7179,(R Z165 u36 36)⟩,⟨Z980,Z4450,Z980,Z980⟩,⟨Z1860,(R (R Z5206 u84 84) u86 86),Z1860,Z1860⟩,⟨Z2775,Z6118,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z437 65),Z3858,Z7320,(R u65 Z437 65)⟩,⟨Z1285,Z4716,Z1285,Z1285⟩,⟨(R u106 Z2172 106),(R Z5337 u86 86),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3009,(R Z6519 u94 94),Z3009,Z3009⟩⟩,⟨⟨Z605,Z4080,Z7591,Z605⟩,⟨Z1396,(R Z4905 u86 86),Z1396,Z1396⟩,⟨Z2351,Z5530,Z2351,Z2351⟩,⟨Z3197,(R Z6762 u118 118),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3436,Z7078,(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4303 u86 86),(R Z7838 u118 118),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5102,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2632 113),(R Z5783 u36 36),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3647,(R Z7216 u94 94),(R u1 Z213 1)⟩,⟨(R Z1071 u86 86),Z4498,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u40 (R u38 Z1927 38) 40),(R (R Z5237 u36 36) u84 84),(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,⟨Z2855,(R Z6190 u94 94),Z2855,Z2855⟩⟩,⟨⟨(R Z483 u42 42),Z3882,(R Z7360 u118 118),(R Z483 u42 42)⟩,⟨Z1301,(R Z4758 u36 36),Z1301,Z1301⟩,⟨(R u108 Z2217 108),(R Z5361 u86 86),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3062 127),(R Z6564 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4130,(R Z7637 u94 94),(R u79 Z647 79)⟩,⟨Z1412,(R Z4938 u86 86),Z1412,Z1412⟩,⟨(R u106 Z2387 106),Z5577,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u63 Z3237 63),Z6789,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3493,Z7117,(R u65 Z63 65)⟩,⟨Z887,Z4352,Z887,Z887⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5137,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2671 u36 36),Z5858,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R (R (R u70 Z299 70) u86 86) u102 102),Z3756,(R Z7239 u94 94),(R (R (R u70 Z299 70) u86 86) u102 102)⟩,⟨(R u88 Z1156 88),(R Z4558 u36 36),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2027 u104 104),(R (R Z5269 u36 36) u84 84),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2943 113),Z6278,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u106 Z505 106),Z3992,Z7431,(R u106 Z505 106)⟩,⟨Z1328,(R Z4795 u86 86),Z1328,Z1328⟩,⟨(R u108 Z2278 108),(R Z5393 u86 86),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3110,(R Z6666 u118 118),Z3110,Z3110⟩⟩,⟨⟨(R u70 Z702 70),Z4180,Z7675,(R u70 Z702 70)⟩,⟨(R Z1444 u84 84),(R Z4981 u36 36),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u108 Z2493 108),(R Z5609 u36 36),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u127 Z3259 127),(R Z6830 u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3553,Z7149,(R u65 Z117 65)⟩,⟨Z935,Z4402,Z935,Z935⟩,⟨Z1800,Z5183,Z1800,Z1800⟩,⟨(R u49 Z2706 49),Z5970,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z349,Z3800,(R Z7270 u118 118),Z349⟩,⟨Z1235,Z4638,Z1235,Z1235⟩,⟨Z2096,(R Z5309 u84 84),Z2096,Z2096⟩,⟨(R Z2989 u42 42),Z6434,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z562,Z4046,(R Z7466 u118 118),Z562⟩,⟨Z1370,(R Z4860 u36 36),Z1370,Z1370⟩,⟨Z2318,Z5419,Z2318,Z2318⟩,⟨(R u127 Z3152 127),Z6735,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4234 u84 84),(R (R Z7703 u94 94) u118 118),(R u79 Z742 79)⟩,⟨(R Z1496 u94 94),(R Z5016 u36 36),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2535 113),(R Z5671 u36 36),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3293 127),Z6870,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3359,Z7052,(R u1 Z9 1)⟩,⟨(R u15 Z767 15),(R (R Z4274 u36 36) u86 86),(R Z7766 u118 118),(R u15 Z767 15)⟩,⟨Z1518,(R Z5071 u84 84),Z1518,Z1518⟩,⟨(R u113 Z2576 113),(R Z5764 u36 36),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨Z174,Z3617,Z7187,Z174⟩,⟨Z990,Z4460,Z990,Z990⟩,⟨(R u38 Z1873 38),(R Z5219 u84 84),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u63 Z2821 63),(R Z6127 u94 94),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u65 Z449 65),Z3862,Z7333,(R u65 Z449 65)⟩,⟨Z1289,Z4726,Z1289,Z1289⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z5341 u86 86),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨Z3018,(R (R Z6527 u94 94) u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u108 Z609 108),Z4098,Z7604,(R u108 Z609 108)⟩,⟨Z1400,Z4919,Z1400,Z1400⟩,⟨Z2358,Z5540,Z2358,Z2358⟩,⟨Z3201,Z6767,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3452,(R Z7096 u94 94),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4310 u86 86),Z7850,(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1628 u24 24),Z5110,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2636 113),(R Z5787 u36 36),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3694,(R Z7225 u118 118),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1081,Z4510,Z1081,Z1081⟩,⟨(R u40 (R u38 Z1935 38) 40),(R Z5245 u84 84),(R u40 (R u38 Z1935 38) 40),(R u40 (R u38 Z1935 38) 40)⟩,⟨(R u40 Z2876 40),Z6219,(R u40 Z2876 40),(R u40 Z2876 40)⟩⟩,⟨⟨Z488,Z3902,Z7374,Z488⟩,⟨Z1305,(R Z4773 u84 84),Z1305,Z1305⟩,⟨Z2230,(R Z5367 u86 86),Z2230,Z2230⟩,⟨Z3073,Z6591,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z659 79),Z4140,(R Z7642 u94 94),(R u79 Z659 79)⟩,⟨Z1423,(R (R Z4942 u36 36) u86 86),Z1423,Z1423⟩,⟨Z2401,Z5582,Z2401,Z2401⟩,⟨(R u63 Z3244 63),(R Z6807 u94 94),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3503,(R Z7122 u94 94),(R u70 (R u65 Z67 65) 70)⟩,⟨(R (R Z911 u84 84) u86 86),Z4360,(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R (R Z1736 u36 36) u42 42),Z5145,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2684,Z5868,Z2684,Z2684⟩⟩,⟨⟨(R u15 Z315 15),Z3761,(R Z7245 u94 94),(R u15 Z315 15)⟩,⟨(R u88 Z1162 88),(R Z4574 u36 36),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u40 (R u38 Z2033 38) 40),(R (R Z5274 u36 36) u84 84),(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,⟨(R u113 Z2955 113),Z6290,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z518 15),Z4000,(R Z7436 u94 94),(R u15 Z518 15)⟩,⟨(R Z1335 u94 94),(R Z4816 u36 36),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z5404 u86 86),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R u108 Z3114 108),(R Z6695 u118 118),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u70 Z715 70),Z4188,Z7684,(R u70 Z715 70)⟩,⟨Z1452,Z4989,Z1452,Z1452⟩,⟨(R u49 Z2518 49),(R Z5616 u36 36),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3265 63),(R (R Z6837 u94 94) u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3561,(R Z7161 u118 118),(R u65 Z128 65)⟩,⟨Z960,Z4410,Z960,Z960⟩,⟨Z1813,Z5192,Z1813,Z1813⟩,⟨(R u113 Z2738 113),Z5990,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u88 (R u70 Z382 70) 88),Z3820,Z7287,(R u88 (R u70 Z382 70) 88)⟩,⟨Z1241,Z4676,Z1241,Z1241⟩,⟨(R u106 Z2110 106),(R Z5315 u86 86),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u106 Z2994 106),Z6454,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z577,(R Z4054 u84 84),(R Z7567 u94 94),Z577⟩,⟨Z1377,(R Z4866 u36 36),Z1377,Z1377⟩,⟨Z2330,(R Z5469 u36 36),Z2330,Z2330⟩,⟨(R u127 Z3163 127),Z6744,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4242 u84 84),(R Z7711 u94 94),(R u79 Z747 79)⟩,⟨Z1502,(R Z5020 u36 36),Z1502,Z1502⟩,⟨(R u113 Z2540 113),(R Z5712 u36 36),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3297 127),(R Z6879 u118 118),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3412,Z7058,(R u1 Z18 1)⟩,⟨(R u79 Z787 79),(R Z4290 u86 86),(R Z7792 u118 118),(R u79 Z787 79)⟩,⟨Z1525,(R Z5077 u86 86),Z1525,Z1525⟩,⟨(R u49 Z2596 49),(R Z5774 u36 36),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨Z189,Z3632,Z7193,Z189⟩,⟨Z1027,Z4470,Z1027,Z1027⟩,⟨Z1911,(R (R Z5225 u36 36) u84 84),Z1911,Z1911⟩,⟨(R u127 Z2837 127),Z6154,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z459,Z3868,Z7342,Z459⟩,⟨Z1293,Z4737,Z1293,Z1293⟩,⟨(R u106 Z2180 106),(R Z5348 u86 86),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u63 Z3025 63),Z6540,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z618,Z4108,(R Z7628 u118 118),Z618⟩,⟨Z1404,(R Z4924 u84 84),Z1404,Z1404⟩,⟨(R u38 Z2368 38),(R Z5546 u36 36),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R (R Z3225 u94 94) u118 118),Z6776,(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨Z35,Z3458,Z7104,Z35⟩,⟨Z864,Z4316,Z864,Z864⟩,⟨(R u88 Z1649 88),Z5114,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2654,Z5832,Z2654,Z2654⟩⟩,⟨⟨(R u65 Z239 65),Z3704,Z7229,(R u65 Z239 65)⟩,⟨(R (R Z1100 u6 6) u24 24),Z4522,(R (R Z1100 u6 6) u24 24),(R (R Z1100 u6 6) u24 24)⟩,⟨Z1977,(R Z5255 u84 84),Z1977,Z1977⟩,⟨(R (R Z2906 u104 104) u118 118),Z6230,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u106 Z495 106),(R Z3934 u36 36),(R Z7395 u118 118),(R u106 Z495 106)⟩,⟨Z1311,(R Z4781 u84 84),Z1311,Z1311⟩,⟨(R u108 (R u106 Z2270 106) 108),(R Z5372 u86 86),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R Z3095 u44 44),Z6619,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z677,(R Z4152 u36 36),Z7649,Z677⟩,⟨Z1430,(R Z4950 u86 86),Z1430,Z1430⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5586,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3250 127),(R Z6818 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3525,(R Z7127 u94 94),(R u65 Z71 65)⟩,⟨(R Z915 u86 86),Z4368,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R Z1786 u36 36),(R Z5151 u36 36),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2694,Z5875,Z2694,Z2694⟩⟩,⟨⟨(R u79 Z331 79),Z3765,Z7253,(R u79 Z331 79)⟩,⟨(R u88 Z1218 88),(R Z4580 u36 36),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u40 Z2040 40),(R Z5289 u84 84),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z2965,Z6334,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z543 79),(R Z4010 u36 36),(R Z7443 u94 94),(R u79 Z543 79)⟩,⟨(R Z1339 u94 94),Z4824,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u108 Z2286 108),(R Z5410 u86 86),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3119,(R Z6702 u118 118),Z3119,Z3119⟩⟩,⟨⟨(R u15 Z730 15),(R Z4198 u84 84),(R Z7688 u94 94),(R u15 Z730 15)⟩,⟨Z1470,Z5001,Z1470,Z1470⟩,⟨(R u113 Z2527 113),(R Z5653 u36 36),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3269 63),Z6845,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨Z141,Z3578,(R Z7170 u118 118),Z141⟩,⟨(R Z966 u84 84),Z4418,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u108 Z1846 108),(R (R Z5196 u84 84) u86 86),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2745 113),Z6015,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u88 (R u70 Z393 70) 88),Z3830,Z7291,(R u88 (R u70 Z393 70) 88)⟩,⟨Z1259,Z4692,Z1259,Z1259⟩,⟨Z2135,(R Z5327 u86 86),Z2135,Z2135⟩,⟨(R u106 Z3001 106),(R Z6487 u118 118),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R Z590 u44 44),Z4062,(R Z7578 u94 94),(R Z590 u44 44)⟩,⟨Z1387,Z4881,Z1387,Z1387⟩,⟨Z2341,Z5510,Z2341,Z2341⟩,⟨Z3175,Z6748,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z751 79),(R Z4252 u84 84),(R (R Z7728 u94 94) u118 118),(R u79 Z751 79)⟩,⟨Z1506,Z5050,Z1506,Z1506⟩,⟨(R u49 Z2544 49),(R Z5716 u36 36),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3316,(R Z6883 u118 118),Z3316,Z3316⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3420,(R Z7071 u94 94),(R u65 Z22 65)⟩,⟨(R u79 Z792 79),(R Z4298 u86 86),Z7812,(R u79 Z792 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5085 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2621 113),(R Z5779 u36 36),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3639,Z7199,(R Z193 u84 84)⟩,⟨Z1038,Z4490,Z1038,Z1038⟩,⟨(R Z1922 u102 102),(R Z5232 u84 84),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2847 127),(R Z6163 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z473,Z3878,(R (R Z7351 u94 94) u118 118),Z473⟩,⟨Z1297,Z4748,Z1297,Z1297⟩,⟨Z2203,(R Z5352 u86 86),Z2203,Z2203⟩,⟨(R u127 Z3051 127),Z6558,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4122 u84 84),(R Z7632 u118 118),(R u15 Z632 15)⟩,⟨Z1408,(R Z4933 u84 84),Z1408,Z1408⟩,⟨(R u106 Z2380 106),(R Z5550 u36 36),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R (R Z3229 u94 94) u118 118),(R Z6782 u94 94),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3467,Z7108,(R u1 Z43 1)⟩,⟨Z878,Z4324,Z878,Z878⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5128 u36 36),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2665,Z5836,Z2665,Z2665⟩⟩,⟨⟨(R (R u70 Z295 70) u102 102),Z3722,Z7235,(R (R u70 Z295 70) u102 102)⟩,⟨Z1142,Z4542,Z1142,Z1142⟩,⟨Z1990,(R Z5264 u84 84),Z1990,Z1990⟩,⟨(R u49 Z2921 49),(R Z6250 u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u106 Z501 106),Z3976,(R Z7421 u118 118),(R u106 Z501 106)⟩,⟨Z1318,(R Z4787 u86 86),Z1318,Z1318⟩,⟨(R u108 Z2274 108),(R (R Z5378 u36 36) u86 86),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3101,Z6658,Z3101,Z3101⟩⟩,⟨⟨Z694,Z4172,(R Z7658 u118 118),Z694⟩,⟨Z1439,(R Z4969 u36 36),Z1439,Z1439⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5604,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3254 127),Z6825,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3531,(R Z7135 u118 118),(R u1 Z92 1)⟩,⟨Z924,Z4380,Z924,Z924⟩,⟨Z1796,(R Z5155 u36 36),Z1796,Z1796⟩,⟨(R Z2698 u84 84),(R Z5947 u118 118),(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨(R u79 Z341 79),Z3774,Z7261,(R u79 Z341 79)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z4626,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u40 Z2050 40),(R Z5304 u84 84),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2978,Z6402,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z551 79),Z4034,Z7450,(R u79 Z551 79)⟩,⟨Z1356,(R Z4849 u36 36),Z1356,Z1356⟩,⟨Z2295,(R Z5415 u86 86),Z2295,Z2295⟩,⟨(R u63 Z3127 63),(R Z6711 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z736 15),(R Z4206 u84 84),(R (R Z7695 u94 94) u118 118),(R u15 Z736 15)⟩,⟨Z1492,Z5009,Z1492,Z1492⟩,⟨(R u113 Z2531 113),Z5662,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3273 63),(R Z6854 u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨Z158,Z3593,Z7175,Z158⟩,⟨Z973,(R Z4432 u36 36),Z973,Z973⟩,⟨(R u108 Z1853 108),(R (R Z5202 u84 84) u86 86),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u38 Z2767 38),(R Z6023 u118 118),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u1 Z414 1),Z3847,Z7297,(R u1 Z414 1)⟩,⟨Z1264,Z4708,Z1264,Z1264⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z5332 u86 86),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u106 Z3005 106),(R Z6510 u94 94),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u108 Z600 108),Z4070,(R Z7585 u94 94),(R u108 Z600 108)⟩,⟨Z1392,Z4898,Z1392,Z1392⟩,⟨Z2345,(R Z5522 u36 36),Z2345,Z2345⟩,⟨Z3188,(R Z6753 u94 94),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z759 15),(R Z4260 u86 86),(R (R Z7732 u94 94) u118 118),(R u15 Z759 15)⟩,⟨Z1510,Z5056,Z1510,Z1510⟩,⟨(R u49 Z2548 49),Z5746,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3320,Z7041,Z3320,Z3320⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3351,Z7049,(R u1 Z5 1)⟩,⟨(R u15 Z764 15),(R Z4269 u86 86),(R Z7746 u118 118),(R u15 Z764 15)⟩,⟨Z1515,(R Z5068 u84 84),Z1515,Z1515⟩,⟨(R u113 Z2570 113),Z5752,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R Z166 u36 36),Z3614,Z7184,(R Z166 u36 36)⟩,⟨Z984,Z4452,Z984,Z984⟩,⟨(R u108 Z1864 108),(R (R Z5207 u84 84) u86 86),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2806,Z6122,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z440 65),Z3859,(R Z7321 u94 94),(R u65 Z440 65)⟩,⟨Z1286,Z4718,Z1286,Z1286⟩,⟨(R u108 (R u106 Z2173 106) 108),(R Z5338 u86 86),(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u106 Z3010 106),(R Z6522 u94 94),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u108 Z606 108),(R Z4084 u36 36),Z7593,(R u108 Z606 108)⟩,⟨Z1397,Z4910,Z1397,Z1397⟩,⟨Z2352,Z5531,Z2352,Z2352⟩,⟨Z3198,Z6763,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3437,Z7079,(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4304 u86 86),(R Z7840 u118 118),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5103,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2633 113),(R Z5784 u36 36),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3649,Z7217,(R u70 (R u65 Z221 65) 70)⟩,⟨(R Z1072 u86 86),Z4502,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u38 Z1929 38),(R Z5239 u84 84),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2859,(R Z6192 u94 94),Z2859,Z2859⟩⟩,⟨⟨(R Z484 u42 42),Z3883,Z7361,(R Z484 u42 42)⟩,⟨Z1302,(R (R Z4768 u84 84) u86 86),Z1302,Z1302⟩,⟨(R u108 Z2223 108),(R Z5362 u86 86),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3063 127),Z6566,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4132,(R Z7639 u94 94),(R u79 Z648 79)⟩,⟨Z1413,(R Z4939 u86 86),Z1413,Z1413⟩,⟨Z2390,Z5579,Z2390,Z2390⟩,⟨(R u63 Z3238 63),Z6790,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3495,(R Z7118 u94 94),(R u65 Z64 65)⟩,⟨Z888,Z4354,Z888,Z888⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5138 u36 36),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2678,Z5859,Z2678,Z2678⟩⟩,⟨⟨Z300,Z3758,(R Z7240 u94 94),Z300⟩,⟨(R u88 Z1158 88),(R Z4560 u36 36),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2028 u104 104),(R (R Z5271 u36 36) u84 84),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2947 113),Z6282,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z506,Z3994,(R Z7432 u118 118),Z506⟩,⟨Z1329,(R Z4796 u86 86),Z1329,Z1329⟩,⟨(R u108 (R u106 Z2279 106) 108),(R Z5394 u86 86),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R u108 Z3111 108),(R Z6667 u118 118),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u70 Z706 70),Z4182,(R Z7676 u118 118),(R u70 Z706 70)⟩,⟨(R Z1445 u84 84),Z4983,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R Z2504 u104 104),(R Z5613 u36 36),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3261 127),(R Z6831 u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3557,(R Z7150 u118 118),(R u65 Z118 65)⟩,⟨Z938,Z4404,Z938,Z938⟩,⟨Z1808,Z5186,Z1808,Z1808⟩,⟨(R u49 Z2707 49),Z5982,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z353,Z3810,Z7279,Z353⟩,⟨Z1236,Z4642,Z1236,Z1236⟩,⟨(R Z2104 u42 42),(R Z5310 u84 84),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R Z2990 u42 42),(R Z6442 u118 118),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z565,Z4048,(R Z7484 u118 118),Z565⟩,⟨Z1371,(R Z4863 u36 36),Z1371,Z1371⟩,⟨Z2319,(R Z5421 u36 36),Z2319,Z2319⟩,⟨(R u127 Z3153 127),(R Z6737 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4236 u84 84),(R Z7708 u94 94),(R u79 Z743 79)⟩,⟨(R Z1497 u94 94),(R Z5017 u36 36),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2536 113),Z5704,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3294 127),(R Z6872 u118 118),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3394,Z7055,(R u1 Z12 1)⟩,⟨(R u15 Z768 15),(R (R Z4276 u36 36) u86 86),Z7767,(R u15 Z768 15)⟩,⟨Z1519,(R Z5072 u84 84),Z1519,Z1519⟩,⟨(R u113 Z2577 113),(R Z5765 u36 36),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨Z178,Z3618,Z7190,Z178⟩,⟨Z1023,Z4464,Z1023,Z1023⟩,⟨(R u38 Z1879 38),(R Z5222 u84 84),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u63 Z2826 63),Z6130,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z450 65),Z3863,Z7334,(R u65 Z450 65)⟩,⟨Z1290,Z4728,Z1290,Z1290⟩,⟨(R u108 (R u106 Z2177 106) 108),(R (R Z5342 u36 36) u86 86),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u63 Z3019 63),Z6535,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u108 Z610 108),Z4100,(R Z7610 u118 118),(R u108 Z610 108)⟩,⟨Z1401,Z4920,Z1401,Z1401⟩,⟨(R u38 Z2362 38),Z5541,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3203,(R Z6768 u94 94),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3454,Z7097,(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4311 u86 86),(R Z7851 u118 118),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1629,Z5111,Z1629,Z1629⟩,⟨Z2645,(R Z5788 u36 36),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z232 65),Z3697,Z7226,(R u65 Z232 65)⟩,⟨Z1083,Z4512,Z1083,Z1083⟩,⟨(R u40 (R u38 Z1936 38) 40),(R Z5246 u84 84),(R u40 (R u38 Z1936 38) 40),(R u40 (R u38 Z1936 38) 40)⟩,⟨(R Z2881 u24 24),Z6223,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u106 Z489 106),(R Z3911 u86 86),(R Z7375 u118 118),(R u106 Z489 106)⟩,⟨Z1306,(R (R Z4774 u36 36) u84 84),Z1306,Z1306⟩,⟨Z2235,(R Z5369 u86 86),Z2235,Z2235⟩,⟨Z3086,(R Z6595 u118 118),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z660 79),Z4142,Z7643,(R u79 Z660 79)⟩,⟨Z1424,(R Z4944 u86 86),Z1424,Z1424⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5583,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3247 63),Z6812,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3505,(R Z7124 u94 94),(R u70 (R u65 Z68 65) 70)⟩,⟨(R (R Z912 u84 84) u86 86),Z4362,(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨(R u106 Z1752 106),Z5146,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2685,Z5869,Z2685,Z2685⟩⟩,⟨⟨(R u15 Z318 15),Z3762,(R (R Z7246 u94 94) u118 118),(R u15 Z318 15)⟩,⟨Z1181,(R Z4576 u36 36),Z1181,Z1181⟩,⟨(R u40 (R u38 Z2034 38) 40),(R (R Z5275 u36 36) u84 84),(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,⟨(R u113 Z2956 113),(R Z6306 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z519 15),Z4002,(R Z7440 u94 94),(R u15 Z519 15)⟩,⟨(R Z1336 u94 94),Z4818,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u108 (R u106 Z2283 106) 108),(R Z5405 u86 86),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3115,(R Z6696 u118 118),Z3115,Z3115⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z4190 u84 84) u86 86),(R Z7685 u118 118),(R Z720 u94 94)⟩,⟨Z1455,Z4990,Z1455,Z1455⟩,⟨(R u49 Z2524 49),Z5628,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3266 63),(R Z6838 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3566,Z7167,(R u65 Z129 65)⟩,⟨Z961,Z4412,Z961,Z961⟩,⟨Z1814,(R (R Z5193 u84 84) u86 86),Z1814,Z1814⟩,⟨(R u113 Z2739 113),Z5991,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u88 Z385 88),Z3823,(R Z7288 u118 118),(R u88 Z385 88)⟩,⟨Z1242,Z4680,Z1242,Z1242⟩,⟨(R u106 Z2112 106),(R Z5316 u86 86),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z2995,Z6470,Z2995,Z2995⟩⟩,⟨⟨Z579,(R Z4056 u84 84),Z7575,Z579⟩,⟨Z1381,(R Z4867 u36 36),Z1381,Z1381⟩,⟨Z2338,(R Z5470 u36 36),Z2338,Z2338⟩,⟨(R u127 Z3164 127),Z6745,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4246 u84 84),(R (R Z7721 u94 94) u118 118),(R u79 Z748 79)⟩,⟨Z1503,Z5032,Z1503,Z1503⟩,⟨Z2541,(R Z5713 u36 36),Z2541,Z2541⟩,⟨(R u127 Z3298 127),Z6880,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3413,Z7065,(R u65 Z19 65)⟩,⟨(R u79 Z788 79),(R Z4292 u86 86),Z7793,(R u79 Z788 79)⟩,⟨Z1553,(R (R Z5078 u36 36) u86 86),Z1553,Z1553⟩,⟨(R u49 Z2597 49),(R Z5775 u36 36),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3633,Z7194,(R Z190 u84 84)⟩,⟨Z1031,(R Z4476 u36 36),Z1031,Z1031⟩,⟨(R Z1918 u102 102),(R Z5227 u84 84),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2840 127),Z6158,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z460,Z3873,(R Z7343 u94 94),Z460⟩,⟨Z1294,Z4740,Z1294,Z1294⟩,⟨(R u106 Z2182 106),(R Z5349 u86 86),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u63 Z3030 63),Z6546,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4112,Z7629,(R u15 Z621 15)⟩,⟨Z1405,(R Z4926 u84 84),Z1405,Z1405⟩,⟨(R u106 Z2375 106),(R Z5547 u36 36),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R Z3226 u94 94),(R Z6777 u118 118),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3460,(R Z7105 u118 118),(R u1 Z37 1)⟩,⟨Z875,Z4318,Z875,Z875⟩,⟨(R u88 Z1650 88),Z5116,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2656,Z5833,Z2656,Z2656⟩⟩,⟨⟨(R u70 Z275 70),Z3706,Z7230,(R u70 Z275 70)⟩,⟨(R (R Z1102 u6 6) u24 24),Z4524,(R (R Z1102 u6 6) u24 24),(R (R Z1102 u6 6) u24 24)⟩,⟨(R u40 Z1978 40),(R Z5257 u84 84),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2912,Z6234,Z2912,Z2912⟩⟩,⟨⟨Z497,Z3950,Z7396,Z497⟩,⟨Z1314,(R Z4782 u84 84),Z1314,Z1314⟩,⟨(R u108 (R u106 Z2271 106) 108),(R (R Z5374 u36 36) u86 86),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R Z3096 u44 44),(R Z6623 u118 118),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z690,Z4160,(R Z7650 u118 118),Z690⟩,⟨Z1432,(R Z4951 u86 86),Z1432,Z1432⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5587,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3251 127),Z6819,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨Z88,Z3527,Z7129,Z88⟩,⟨Z917,Z4370,Z917,Z917⟩,⟨(R Z1787 u36 36),(R Z5152 u36 36),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2695 u84 84),Z5907,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u79 Z334 79),Z3767,Z7254,(R u79 Z334 79)⟩,⟨(R u88 Z1228 88),(R Z4584 u36 36),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u40 (R u38 Z2044 38) 40),(R Z5291 u84 84),(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,⟨Z2966,Z6338,Z2966,Z2966⟩⟩,⟨⟨(R u79 Z544 79),(R Z4012 u36 36),Z7445,(R u79 Z544 79)⟩,⟨(R Z1340 u94 94),Z4825,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u108 Z2287 108),(R Z5412 u86 86),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3124,(R Z6703 u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z731 15),(R Z4200 u84 84),(R Z7689 u94 94),(R u15 Z731 15)⟩,⟨Z1471,(R Z5002 u36 36),Z1471,Z1471⟩,⟨(R u113 Z2528 113),Z5659,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3270 63),(R Z6846 u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z146,Z3579,Z7171,Z146⟩,⟨(R Z967 u84 84),Z4420,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1847,(R (R Z5197 u84 84) u86 86),Z1847,Z1847⟩,⟨(R u38 Z2756 38),Z6018,(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨Z406,Z3832,(R Z7292 u118 118),Z406⟩,⟨Z1260,Z4694,Z1260,Z1260⟩,⟨(R u108 (R u106 Z2163 106) 108),(R Z5328 u86 86),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨Z3002,Z6490,Z3002,Z3002⟩⟩,⟨⟨Z594,Z4064,(R Z7580 u94 94),Z594⟩,⟨Z1388,Z4890,Z1388,Z1388⟩,⟨Z2342,(R Z5511 u36 36),Z2342,Z2342⟩,⟨Z3177,Z6749,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z752 79),(R Z4254 u86 86),(R Z7729 u94 94),(R u79 Z752 79)⟩,⟨Z1507,Z5051,Z1507,Z1507⟩,⟨(R u49 Z2545 49),Z5728,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3317,Z7037,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3432,Z7072,(R u65 Z23 65)⟩,⟨(R u79 Z793 79),(R Z4300 u86 86),(R Z7813 u118 118),(R u79 Z793 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5086 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2622 113),(R Z5780 u36 36),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z194,Z3641,(R Z7200 u118 118),Z194⟩,⟨Z1048,Z4492,Z1048,Z1048⟩,⟨Z1923,(R Z5233 u84 84),Z1923,Z1923⟩,⟨(R u127 Z2849 127),Z6166,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z476,Z3879,(R Z7352 u94 94),Z476⟩,⟨Z1298,Z4749,Z1298,Z1298⟩,⟨Z2204,(R (R Z5353 u36 36) u86 86),Z2204,Z2204⟩,⟨(R u127 Z3056 127),Z6559,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4124 u84 84),(R Z7633 u94 94),(R u15 Z634 15)⟩,⟨Z1409,(R Z4934 u84 84),Z1409,Z1409⟩,⟨(R u106 Z2381 106),Z5562,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 Z3233 63),Z6783,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3488,Z7114,(R u1 Z44 1)⟩,⟨Z879,Z4326,Z879,Z879⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5134,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2668 u36 36),Z5853,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R (R (R u70 Z296 70) u86 86) u102 102),Z3724,(R Z7236 u118 118),(R (R (R u70 Z296 70) u86 86) u102 102)⟩,⟨Z1148,Z4544,Z1148,Z1148⟩,⟨Z2016,(R Z5265 u84 84),Z2016,Z2016⟩,⟨(R u49 Z2926 49),Z6254,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z502,(R Z3982 u84 84),Z7422,Z502⟩,⟨Z1322,(R (R Z4789 u36 36) u86 86),Z1322,Z1322⟩,⟨(R u108 Z2275 108),(R (R Z5379 u36 36) u86 86),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u108 Z3105 108),Z6659,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R Z695 u6 6),Z4174,Z7663,(R Z695 u6 6)⟩,⟨(R Z1441 u84 84),Z4975,(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨Z2454,Z5605,Z2454,Z2454⟩,⟨(R u127 Z3255 127),Z6826,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3536,Z7136,(R u1 Z104 1)⟩,⟨Z925,(R Z4384 u36 36),Z925,Z925⟩,⟨Z1797,(R Z5156 u36 36),Z1797,Z1797⟩,⟨(R Z2699 u84 84),Z5958,(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨(R u79 Z343 79),Z3793,(R Z7263 u118 118),(R u79 Z343 79)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z4628,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u40 (R Z2055 u36 36) 40),(R Z5306 u84 84),(R u40 (R Z2055 u36 36) 40),(R u40 (R Z2055 u36 36) 40)⟩,⟨Z2980,(R Z6406 u94 94),Z2980,Z2980⟩⟩,⟨⟨(R u79 Z555 79),Z4036,(R Z7451 u118 118),(R u79 Z555 79)⟩,⟨Z1364,Z4851,Z1364,Z1364⟩,⟨Z2300,(R Z5416 u86 86),Z2300,Z2300⟩,⟨(R u63 Z3128 63),Z6731,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4210 u84 84),(R Z7696 u94 94),(R u15 Z737 15)⟩,⟨Z1493,Z5010,Z1493,Z1493⟩,⟨(R u113 Z2532 113),(R Z5664 u36 36),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3274 63),Z6859,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨Z162,Z3595,Z7176,Z162⟩,⟨Z974,Z4438,Z974,Z974⟩,⟨Z1854,(R (R Z5203 u84 84) u86 86),Z1854,Z1854⟩,⟨Z2768,Z6026,Z2768,Z2768⟩⟩,⟨⟨(R u1 Z415 1),Z3848,Z7299,(R u1 Z415 1)⟩,⟨Z1265,Z4710,Z1265,Z1265⟩,⟨(R u106 Z2167 106),(R Z5334 u86 86),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3006,(R Z6511 u94 94),Z3006,Z3006⟩⟩,⟨⟨(R u108 Z601 108),Z4072,(R (R Z7586 u94 94) u118 118),(R u108 Z601 108)⟩,⟨Z1393,Z4899,Z1393,Z1393⟩,⟨Z2347,Z5524,Z2347,Z2347⟩,⟨Z3194,Z6754,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z760 15),(R Z4262 u86 86),Z7733,(R u15 Z760 15)⟩,⟨Z1511,(R (R Z5057 u84 84) u86 86),Z1511,Z1511⟩,⟨(R u49 Z2549 49),Z5747,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3323,(R Z7042 u94 94),Z3323,Z3323⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3352,Z7050,(R u1 Z6 1)⟩,⟨(R u15 Z765 15),(R Z4270 u86 86),Z7756,(R u15 Z765 15)⟩,⟨Z1516,(R Z5069 u84 84),Z1516,Z1516⟩,⟨(R u113 Z2571 113),(R Z5762 u36 36),(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R Z167 u36 36),Z3615,Z7185,(R Z167 u36 36)⟩,⟨Z985,Z4456,Z985,Z985⟩,⟨(R Z1867 u104 104),(R (R Z5212 u36 36) u84 84),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u63 Z2815 63),(R Z6125 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z446 65),Z3860,Z7331,(R u65 Z446 65)⟩,⟨Z1287,Z4720,Z1287,Z1287⟩,⟨(R u108 (R u106 Z2174 106) 108),(R Z5339 u86 86),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u106 Z3011 106),(R Z6523 u94 94),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u108 Z607 108),Z4090,(R Z7595 u118 118),(R u108 Z607 108)⟩,⟨Z1398,(R Z4911 u36 36),Z1398,Z1398⟩,⟨(R u38 Z2356 38),(R Z5532 u36 36),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3199,Z6764,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3439,(R Z7080 u118 118),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4306 u86 86),(R Z7842 u118 118),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1606,Z5104,Z1606,Z1606⟩,⟨(R u113 Z2634 113),(R Z5785 u36 36),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3651,Z7223,(R u70 (R u65 Z225 65) 70)⟩,⟨(R Z1074 u86 86),Z4506,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u38 Z1930 38),(R Z5243 u84 84),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2860,Z6194,Z2860,Z2860⟩⟩,⟨⟨(R Z485 u42 42),Z3885,Z7367,(R Z485 u42 42)⟩,⟨Z1303,(R Z4770 u84 84),Z1303,Z1303⟩,⟨(R u108 Z2224 108),(R (R Z5363 u36 36) u86 86),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3068,Z6567,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z657 79),Z4136,(R Z7640 u94 94),(R u79 Z657 79)⟩,⟨Z1414,(R Z4940 u86 86),Z1414,Z1414⟩,⟨(R u106 Z2393 106),Z5580,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3242 63),(R Z6791 u118 118),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3496,(R Z7119 u94 94),(R u65 Z65 65)⟩,⟨Z889,Z4356,Z889,Z889⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5143,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2679,Z5863,Z2679,Z2679⟩⟩,⟨⟨(R u15 Z308 15),Z3759,(R Z7242 u94 94),(R u15 Z308 15)⟩,⟨(R u88 Z1159 88),(R Z4568 u36 36),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2029,(R (R Z5272 u36 36) u84 84),Z2029,Z2029⟩,⟨(R u113 Z2952 113),Z6283,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z512,Z3996,(R Z7434 u94 94),Z512⟩,⟨Z1330,(R Z4797 u86 86),Z1330,Z1330⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z5395 u86 86),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3112,Z6670,Z3112,Z3112⟩⟩,⟨⟨(R u70 Z708 70),Z4184,Z7682,(R u70 Z708 70)⟩,⟨(R Z1446 u84 84),Z4987,(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R u49 Z2509 49),(R Z5614 u36 36),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3263 127),(R Z6835 u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3559,Z7159,(R u65 Z126 65)⟩,⟨Z940,Z4406,Z940,Z940⟩,⟨Z1809,Z5187,Z1809,Z1809⟩,⟨(R u49 Z2712 49),(R Z5986 u94 94),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u40 Z360 40),Z3813,Z7280,(R u40 Z360 40)⟩,⟨Z1238,Z4644,Z1238,Z1238⟩,⟨(R Z2107 u42 42),(R Z5311 u84 84),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z2991 u42 42),Z6446,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z568,Z4050,(R Z7486 u118 118),Z568⟩,⟨Z1375,(R Z4864 u36 36),Z1375,Z1375⟩,⟨Z2326,Z5442,Z2326,Z2326⟩,⟨(R u127 Z3154 127),Z6738,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4238 u84 84),(R Z7709 u94 94),(R u79 Z744 79)⟩,⟨Z1499,(R Z5018 u36 36),Z1499,Z1499⟩,⟨(R u113 Z2537 113),Z5707,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3295 127),Z6873,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3395,Z7056,(R u1 Z14 1)⟩,⟨(R u79 Z785 79),(R Z4282 u86 86),(R Z7768 u118 118),(R u79 Z785 79)⟩,⟨Z1520,(R Z5074 u86 86),Z1520,Z1520⟩,⟨(R Z2593 u118 118),(R Z5766 u36 36),(R Z2593 u118 118),(R Z2593 u118 118)⟩⟩,⟨⟨Z180,Z3619,(R Z7191 u94 94),Z180⟩,⟨Z1025,Z4466,Z1025,Z1025⟩,⟨(R u38 Z1880 38),(R Z5223 u84 84),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨Z2829,Z6131,Z2829,Z2829⟩⟩,⟨⟨(R u65 Z452 65),Z3864,Z7340,(R u65 Z452 65)⟩,⟨Z1291,Z4732,Z1291,Z1291⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z5344 u86 86),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u63 Z3023 63),Z6537,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u108 Z611 108),Z4104,Z7611,(R u108 Z611 108)⟩,⟨Z1402,(R (R Z4921 u84 84) u86 86),Z1402,Z1402⟩,⟨(R u38 Z2363 38),(R Z5543 u36 36),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3215,Z6769,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3455,Z7099,(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4312 u86 86),(R Z7852 u118 118),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1630 u24 24),Z5112,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2647,Z5824,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z237 65),Z3699,(R Z7227 u94 94),(R u65 Z237 65)⟩,⟨Z1085,(R Z4514 u36 36),Z1085,Z1085⟩,⟨(R u40 (R u38 Z1938 38) 40),(R (R Z5248 u36 36) u84 84),(R u40 (R u38 Z1938 38) 40),(R u40 (R u38 Z1938 38) 40)⟩,⟨(R u88 Z2892 88),(R Z6226 u118 118),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z491,Z3915,(R Z7386 u118 118),Z491⟩,⟨Z1307,(R Z4776 u84 84),Z1307,Z1307⟩,⟨Z2241,(R Z5370 u86 86),Z2241,Z2241⟩,⟨Z3093,Z6615,Z3093,Z3093⟩⟩,⟨⟨Z669,Z4144,Z7644,Z669⟩,⟨Z1426,(R Z4948 u86 86),Z1426,Z1426⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5584,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3248 127),(R Z6816 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3517,(R Z7125 u94 94),(R u65 Z69 65)⟩,⟨(R (R Z913 u84 84) u86 86),Z4364,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R Z1761 u102 102),Z5147,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2687,Z5870,Z2687,Z2687⟩⟩,⟨⟨(R u15 Z320 15),Z3763,(R Z7247 u94 94),(R u15 Z320 15)⟩,⟨(R u88 Z1216 88),(R Z4577 u36 36),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u40 Z2038 40),(R (R Z5276 u36 36) u84 84),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u113 Z2958 113),Z6310,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z531 15),Z4006,(R Z7441 u94 94),(R u15 Z531 15)⟩,⟨(R Z1337 u94 94),Z4822,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z5407 u86 86),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u108 Z3116 108),Z6698,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4194 u84 84),Z7686,(R u15 Z726 15)⟩,⟨Z1464,Z4991,Z1464,Z1464⟩,⟨(R u113 Z2525 113),Z5629,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3267 63),Z6840,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3572,(R Z7168 u118 118),(R u65 Z130 65)⟩,⟨(R Z964 u84 84),Z4414,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1815,(R (R Z5194 u84 84) u86 86),Z1815,Z1815⟩,⟨(R u113 Z2743 113),Z5995,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u70 Z390 70),Z3827,Z7289,(R u70 Z390 70)⟩,⟨Z1247,Z4684,Z1247,Z1247⟩,⟨(R u106 Z2115 106),(R (R Z5317 u36 36) u86 86),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u106 Z2997 106),Z6478,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z586,(R Z4058 u86 86),(R Z7576 u118 118),Z586⟩,⟨Z1382,Z4879,Z1382,Z1382⟩,⟨Z2339,Z5484,Z2339,Z2339⟩,⟨(R u127 Z3165 127),(R Z6746 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4248 u84 84),(R Z7722 u94 94),(R u79 Z749 79)⟩,⟨Z1504,Z5033,Z1504,Z1504⟩,⟨(R u49 Z2542 49),(R Z5714 u36 36),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3299 127),(R Z6881 u118 118),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3417,(R Z7066 u118 118),(R u65 Z20 65)⟩,⟨(R u79 Z789 79),(R Z4294 u86 86),(R Z7794 u118 118),(R u79 Z789 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5082 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2598 49),(R Z5776 u36 36),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3635,Z7196,(R Z191 u84 84)⟩,⟨Z1032,Z4482,Z1032,Z1032⟩,⟨(R Z1919 u102 102),(R Z5229 u84 84),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2841 127),Z6159,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z470,Z3874,(R Z7349 u94 94),Z470⟩,⟨Z1295,(R Z4741 u36 36),Z1295,Z1295⟩,⟨(R u106 Z2187 106),(R Z5350 u86 86),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u63 Z3037 63),Z6547,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4116,(R Z7630 u118 118),(R u15 Z622 15)⟩,⟨Z1406,(R (R Z4927 u36 36) u84 84),Z1406,Z1406⟩,⟨Z2377,(R Z5548 u36 36),Z2377,Z2377⟩,⟨(R (R Z3227 u94 94) u118 118),Z6778,(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3463,Z7106,(R u1 Z38 1)⟩,⟨Z876,Z4320,Z876,Z876⟩,⟨(R Z1655 u94 94),(R Z5117 u36 36),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2658,Z5834,Z2658,Z2658⟩⟩,⟨⟨(R u70 Z284 70),Z3716,Z7232,(R u70 Z284 70)⟩,⟨Z1129,Z4538,Z1129,Z1129⟩,⟨(R u40 Z1983 40),(R (R Z5258 u36 36) u84 84),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u49 Z2917 49),Z6242,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u106 Z498 106),Z3954,(R Z7397 u118 118),(R u106 Z498 106)⟩,⟨Z1316,(R Z4783 u84 84),Z1316,Z1316⟩,⟨(R u108 (R u106 Z2272 106) 108),(R (R Z5376 u36 36) u86 86),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R Z3097 u44 44),(R Z6624 u118 118),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z692 u6 6),Z4168,Z7651,(R Z692 u6 6)⟩,⟨Z1433,Z4966,Z1433,Z1433⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5598 u36 36),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3252 127),Z6820,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3528,Z7133,(R u1 Z89 1)⟩,⟨Z922,Z4374,Z922,Z922⟩,⟨(R Z1788 u36 36),(R Z5153 u36 36),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2696 u84 84),Z5915,(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R u79 Z335 79),Z3771,(R Z7255 u118 118),(R u79 Z335 79)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z4586 u36 36),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R u40 (R u38 Z2045 38) 40),(R Z5299 u84 84),(R u40 (R u38 Z2045 38) 40),(R u40 (R u38 Z2045 38) 40)⟩,⟨Z2969,(R Z6342 u118 118),Z2969,Z2969⟩⟩,⟨⟨(R u79 Z545 79),Z4026,Z7447,(R u79 Z545 79)⟩,⟨Z1341,(R Z4828 u36 36),Z1341,Z1341⟩,⟨(R u108 Z2288 108),(R Z5413 u86 86),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨(R u63 Z3125 63),Z6706,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4202 u84 84),(R Z7693 u94 94),(R u15 Z732 15)⟩,⟨Z1490,Z5004,Z1490,Z1490⟩,⟨(R u113 Z2529 113),Z5660,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3271 63),Z6847,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨Z149,Z3589,(R Z7172 u118 118),Z149⟩,⟨Z969,Z4422,Z969,Z969⟩,⟨Z1848,(R (R (R Z5198 u36 36) u84 84) u86 86),Z1848,Z1848⟩,⟨Z2762,Z6019,Z2762,Z2762⟩⟩,⟨⟨(R u1 Z408 1),Z3842,Z7295,(R u1 Z408 1)⟩,⟨Z1261,Z4696,Z1261,Z1261⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5329 u86 86),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u106 Z3003 106),(R Z6494 u94 94),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u108 Z595 108),Z4066,(R Z7582 u94 94),(R u108 Z595 108)⟩,⟨Z1389,Z4894,Z1389,Z1389⟩,⟨Z2343,Z5520,Z2343,Z2343⟩,⟨Z3182,Z6751,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z757 79),(R Z4256 u86 86),(R (R Z7730 u94 94) u118 118),(R u79 Z757 79)⟩,⟨Z1508,Z5052,Z1508,Z1508⟩,⟨(R u49 Z2546 49),Z5729,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3318,Z7038,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3433,Z7074,(R u65 Z24 65)⟩,⟨(R u79 Z794 79),(R Z4301 u86 86),(R Z7815 u118 118),(R u79 Z794 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5087 u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2623 113),(R Z5781 u36 36),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3642,Z7201,(R u1 Z206 1)⟩,⟨Z1064,Z4494,Z1064,Z1064⟩,⟨(R u40 (R u38 Z1925 38) 40),(R Z5234 u84 84),(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨(R u127 Z2850 127),Z6170,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z481 u42 42),Z3880,Z7354,(R Z481 u42 42)⟩,⟨Z1299,(R Z4751 u84 84),Z1299,Z1299⟩,⟨(R Z2212 u44 44),(R Z5359 u86 86),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3057 127),(R Z6562 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4126 u86 86),(R Z7634 u94 94),(R u79 Z645 79)⟩,⟨Z1410,(R Z4935 u84 84),Z1410,Z1410⟩,⟨Z2384,Z5563,Z2384,Z2384⟩,⟨(R u63 Z3234 63),Z6784,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3489,Z7115,(R u1 Z45 1)⟩,⟨Z882,(R Z4332 u36 36),Z882,Z882⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5135,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2669,Z5854,Z2669,Z2669⟩⟩,⟨⟨(R (R (R u70 Z297 70) u86 86) u102 102),Z3733,Z7237,(R (R (R u70 Z297 70) u86 86) u102 102)⟩,⟨(R Z1153 u24 24),Z4548,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2024 u104 104),(R Z5266 u84 84),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2932 49),Z6262,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u106 Z503 106),(R Z3986 u86 86),(R Z7423 u94 94),(R u106 Z503 106)⟩,⟨Z1323,(R Z4791 u86 86),Z1323,Z1323⟩,⟨(R u108 Z2276 108),(R (R Z5380 u36 36) u86 86),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3106,Z6662,Z3106,Z3106⟩⟩,⟨⟨(R Z696 u6 6),Z4176,Z7664,(R Z696 u6 6)⟩,⟨(R Z1442 u84 84),Z4977,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R Z2477 u44 44),Z5606,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3256 127),(R Z6827 u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3539,Z7141,(R u65 Z115 65)⟩,⟨Z926,Z4392,Z926,Z926⟩,⟨Z1798,Z5168,Z1798,Z1798⟩,⟨Z2700,Z5962,Z2700,Z2700⟩⟩,⟨⟨(R u79 Z344 79),Z3794,Z7268,(R u79 Z344 79)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4634,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2083,(R Z5307 u84 84),Z2083,Z2083⟩,⟨Z2987,Z6410,Z2987,Z2987⟩⟩,⟨⟨(R u79 Z556 79),Z4042,Z7452,(R u79 Z556 79)⟩,⟨Z1366,Z4855,Z1366,Z1366⟩,⟨Z2313,(R Z5417 u86 86),Z2313,Z2313⟩,⟨(R u63 Z3140 63),Z6732,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z738 15),(R (R Z4216 u36 36) u84 84),(R Z7699 u94 94),(R u15 Z738 15)⟩,⟨(R Z1494 u94 94),Z5011,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2533 113),(R Z5668 u36 36),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3291 127),(R Z6861 u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3598,(R Z7177 u94 94),(R Z163 u36 36)⟩,⟨Z978,Z4440,Z978,Z978⟩,⟨(R u108 Z1858 108),(R (R Z5204 u84 84) u86 86),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u38 Z2769 38),Z6106,(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u1 Z426 1),Z3849,Z7304,(R u1 Z426 1)⟩,⟨Z1282,Z4712,Z1282,Z1282⟩,⟨(R u106 Z2169 106),(R Z5335 u86 86),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u106 Z3007 106),(R Z6517 u94 94),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z603,Z4074,(R Z7587 u94 94),Z603⟩,⟨Z1394,Z4900,Z1394,Z1394⟩,⟨Z2348,Z5528,Z2348,Z2348⟩,⟨Z3195,Z6760,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z761 15),(R Z4264 u86 86),(R Z7739 u118 118),(R u15 Z761 15)⟩,⟨Z1512,(R Z5062 u84 84),Z1512,Z1512⟩,⟨(R u49 Z2550 49),Z5748,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3324,Z7043,Z3324,Z3324⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3357,(R Z7051 u118 118),(R u1 Z7 1)⟩,⟨(R u15 Z766 15),(R Z4271 u86 86),(R Z7764 u118 118),(R u15 Z766 15)⟩,⟨Z1517,(R Z5070 u84 84),Z1517,Z1517⟩,⟨(R u113 Z2575 113),(R Z5763 u36 36),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z172,Z3616,(R Z7186 u118 118),Z172⟩,⟨Z986,Z4458,Z986,Z986⟩,⟨Z1871,(R Z5218 u84 84),Z1871,Z1871⟩,⟨(R u63 Z2820 63),(R Z6126 u94 94),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z447 65),Z3861,(R Z7332 u94 94),(R u65 Z447 65)⟩,⟨Z1288,Z4724,Z1288,Z1288⟩,⟨(R u108 (R u106 Z2175 106) 108),(R Z5340 u86 86),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨Z3013,(R (R Z6526 u94 94) u118 118),Z3013,Z3013⟩⟩,⟨⟨Z608,Z4092,Z7596,Z608⟩,⟨Z1399,Z4917,Z1399,Z1399⟩,⟨(R u38 Z2357 38),Z5538,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3200,Z6766,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3451,Z7095,(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4308 u86 86),(R Z7849 u118 118),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1627 u24 24),(R Z5105 u36 36),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2635 113),(R Z5786 u36 36),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3690,Z7224,(R u70 (R u65 Z226 65) 70)⟩,⟨Z1075,Z4508,Z1075,Z1075⟩,⟨(R u38 Z1932 38),(R Z5244 u84 84),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u40 Z2871 40),Z6195,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨Z486,Z3886,(R Z7368 u118 118),Z486⟩,⟨Z1304,(R Z4771 u84 84),Z1304,Z1304⟩,⟨(R u108 Z2225 108),(R Z5365 u86 86),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3071,Z6587,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z658 79),Z4138,(R (R Z7641 u94 94) u118 118),(R u79 Z658 79)⟩,⟨Z1421,(R Z4941 u86 86),Z1421,Z1421⟩,⟨(R Z2398 u102 102),Z5581,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3243 63),Z6792,(R u63 Z3243 63),(R u63 Z3243 63)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3498,(R Z7120 u94 94),(R u70 (R u65 Z66 65) 70)⟩,⟨Z910,Z4358,Z910,Z910⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5144,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2681,Z5865,Z2681,Z2681⟩⟩,⟨⟨(R u15 Z309 15),Z3760,(R Z7244 u94 94),(R u15 Z309 15)⟩,⟨(R u88 Z1161 88),(R Z4572 u36 36),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u40 (R u38 Z2032 38) 40),(R (R Z5273 u36 36) u84 84),(R u40 (R u38 Z2032 38) 40),(R u40 (R u38 Z2032 38) 40)⟩,⟨(R u113 Z2953 113),(R Z6286 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z513 15),Z3998,(R Z7435 u94 94),(R u15 Z513 15)⟩,⟨Z1334,Z4815,Z1334,Z1334⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z5396 u86 86),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u108 Z3113 108),Z6691,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u70 Z712 70),Z4186,(R Z7683 u118 118),(R u70 Z712 70)⟩,⟨Z1447,Z4988,Z1447,Z1447⟩,⟨(R u49 Z2511 49),(R Z5615 u36 36),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3264,(R Z6836 u94 94),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3560,Z7160,(R u65 Z127 65)⟩,⟨Z941,Z4408,Z941,Z941⟩,⟨Z1812,Z5189,Z1812,Z1812⟩,⟨(R u49 Z2719 49),(R Z5987 u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),Z3814,(R Z7281 u118 118),(R (R Z374 u6 6) u24 24)⟩,⟨Z1239,Z4648,Z1239,Z1239⟩,⟨(R Z2108 u42 42),(R Z5312 u84 84),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z2992,(R Z6450 u94 94),Z2992,Z2992⟩⟩,⟨⟨Z576,Z4052,Z7487,Z576⟩,⟨Z1376,(R Z4865 u36 36),Z1376,Z1376⟩,⟨Z2329,Z5463,Z2329,Z2329⟩,⟨(R u127 Z3162 127),Z6740,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4240 u84 84),(R (R Z7710 u94 94) u118 118),(R u79 Z745 79)⟩,⟨Z1501,(R Z5019 u36 36),Z1501,Z1501⟩,⟨(R u113 Z2538 113),(R Z5709 u36 36),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3296 127),Z6878,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3397,(R Z7057 u94 94),(R u1 Z15 1)⟩,⟨(R u79 Z786 79),(R Z4284 u86 86),(R Z7774 u118 118),(R u79 Z786 79)⟩,⟨Z1522,(R Z5076 u86 86),Z1522,Z1522⟩,⟨(R u49 Z2595 49),(R Z5767 u36 36),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R Z188 u84 84),Z3620,Z7192,(R Z188 u84 84)⟩,⟨Z1026,Z4468,Z1026,Z1026⟩,⟨Z1886,(R Z5224 u84 84),Z1886,Z1886⟩,⟨(R u127 Z2834 127),Z6146,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z455,Z3866,(R Z7341 u118 118),Z455⟩,⟨Z1292,(R Z4734 u84 84),Z1292,Z1292⟩,⟨(R u106 Z2179 106),(R Z5346 u86 86),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u63 Z3024 63),Z6539,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z612,Z4106,(R Z7621 u118 118),Z612⟩,⟨Z1403,(R Z4923 u84 84),Z1403,Z1403⟩,⟨Z2364,(R Z5545 u36 36),Z2364,Z2364⟩,⟨(R Z3224 u118 118),Z6775,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3456,Z7103,(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4314,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1631 u24 24),Z5113,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2652,Z5829,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z238 65),Z3703,Z7228,(R u65 Z238 65)⟩,⟨Z1094,(R Z4516 u36 36),Z1094,Z1094⟩,⟨(R u38 Z1941 38),(R Z5254 u84 84),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u88 Z2903 88),(R Z6227 u118 118),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u106 Z492 106),Z3922,Z7392,(R u106 Z492 106)⟩,⟨Z1308,(R Z4780 u84 84),Z1308,Z1308⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z5371 u86 86),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R Z3094 u44 44),Z6616,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z671,Z4146,Z7648,Z671⟩,⟨Z1427,(R Z4949 u86 86),Z1427,Z1427⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5585,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3249 127),Z6817,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3521,(R (R Z7126 u94 94) u118 118),(R u65 Z70 65)⟩,⟨(R Z914 u84 84),Z4366,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1765,(R Z5149 u36 36),Z1765,Z1765⟩,⟨Z2690,Z5872,Z2690,Z2690⟩⟩,⟨⟨(R u79 Z328 79),Z3764,Z7249,(R u79 Z328 79)⟩,⟨(R u88 Z1217 88),(R Z4579 u36 36),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u40 Z2039 40),(R Z5288 u84 84),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨Z2961,Z6326,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z539 79),Z4008,(R (R Z7442 u94 94) u118 118),(R u79 Z539 79)⟩,⟨Z1338,Z4823,Z1338,Z1338⟩,⟨(R u108 Z2285 108),(R Z5409 u86 86),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u108 Z3117 108),Z6699,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4196 u84 84),(R Z7687 u118 118),(R u15 Z728 15)⟩,⟨Z1465,Z5000,Z1465,Z1465⟩,⟨(R u113 Z2526 113),Z5652,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3268 63),Z6844,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨Z139,Z3575,Z7169,Z139⟩,⟨(R Z965 u84 84),Z4416,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1817,(R (R Z5195 u84 84) u86 86),Z1817,Z1817⟩,⟨(R u113 Z2744 113),Z6006,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u88 (R u70 Z391 70) 88),Z3829,(R Z7290 u118 118),(R u88 (R u70 Z391 70) 88)⟩,⟨Z1248,Z4688,Z1248,Z1248⟩,⟨(R u106 Z2116 106),(R Z5323 u86 86),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z2998,(R Z6486 u118 118),Z2998,Z2998⟩⟩,⟨⟨(R Z588 u44 44),(R Z4060 u86 86),Z7577,(R Z588 u44 44)⟩,⟨Z1383,Z4880,Z1383,Z1383⟩,⟨Z2340,Z5509,Z2340,Z2340⟩,⟨(R u127 Z3166 127),Z6747,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4250 u84 84),(R Z7727 u94 94),(R u79 Z750 79)⟩,⟨Z1505,Z5043,Z1505,Z1505⟩,⟨(R u49 Z2543 49),(R Z5715 u36 36),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3300 127),Z6882,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3418,Z7070,(R u65 Z21 65)⟩,⟨(R u79 Z790 79),(R Z4296 u86 86),Z7804,(R u79 Z790 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5084 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2610 49),(R Z5778 u36 36),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R Z192 u84 84),Z3637,Z7198,(R Z192 u84 84)⟩,⟨Z1037,Z4484,Z1037,Z1037⟩,⟨(R Z1920 u102 102),(R Z5231 u84 84),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2846 127),(R Z6162 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z471,Z3875,(R Z7350 u94 94),Z471⟩,⟨Z1296,Z4747,Z1296,Z1296⟩,⟨Z2189,(R Z5351 u86 86),Z2189,Z2189⟩,⟨(R u127 Z3050 127),Z6555,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4120,Z7631,(R u15 Z631 15)⟩,⟨Z1407,(R Z4929 u84 84),Z1407,Z1407⟩,⟨Z2378,(R Z5549 u36 36),Z2378,Z2378⟩,⟨(R (R Z3228 u94 94) u118 118),Z6781,(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3465,(R Z7107 u94 94),(R u1 Z39 1)⟩,⟨Z877,Z4322,Z877,Z877⟩,⟨Z1659,Z5127,Z1659,Z1659⟩,⟨Z2662,Z5835,Z2662,Z2662⟩⟩,⟨⟨(R (R u70 Z294 70) u86 86),Z3719,Z7234,(R (R u70 Z294 70) u86 86)⟩,⟨Z1141,Z4540,Z1141,Z1141⟩,⟨Z1989,(R Z5260 u84 84),Z1989,Z1989⟩,⟨(R u49 Z2920 49),Z6246,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u106 Z500 106),Z3970,(R Z7412 u94 94),(R u106 Z500 106)⟩,⟨Z1317,(R Z4785 u86 86),Z1317,Z1317⟩,⟨(R u108 Z2273 108),(R (R Z5377 u36 36) u86 86),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3099,Z6626,Z3099,Z3099⟩⟩,⟨⟨(R Z693 u6 6),Z4170,Z7657,(R Z693 u6 6)⟩,⟨Z1436,Z4968,Z1436,Z1436⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5600,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3253 127),Z6821,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3530,Z7134,(R u1 Z91 1)⟩,⟨Z923,Z4376,Z923,Z923⟩,⟨(R Z1789 u36 36),(R Z5154 u36 36),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2697 u84 84),Z5943,(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨(R u79 Z340 79),Z3773,Z7256,(R u79 Z340 79)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z4588 u36 36),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R u40 (R u38 Z2046 38) 40),(R Z5303 u84 84),(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,⟨Z2976,Z6346,Z2976,Z2976⟩⟩,⟨⟨(R u79 Z550 79),Z4028,Z7449,(R u79 Z550 79)⟩,⟨Z1343,(R Z4839 u36 36),Z1343,Z1343⟩,⟨(R u108 Z2293 108),(R Z5414 u86 86),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨(R u63 Z3126 63),(R Z6710 u118 118),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z733 15),(R Z4204 u84 84),(R Z7694 u94 94),(R u15 Z733 15)⟩,⟨Z1491,Z5008,Z1491,Z1491⟩,⟨(R u113 Z2530 113),Z5661,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3272 63),Z6852,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨Z155,Z3591,Z7173,Z155⟩,⟨Z972,Z4426,Z972,Z972⟩,⟨(R u108 Z1852 108),(R (R Z5200 u84 84) u86 86),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u38 Z2763 38),(R Z6022 u118 118),(R u38 Z2763 38),(R u38 Z2763 38)⟩⟩,⟨⟨(R u1 Z411 1),Z3843,(R Z7296 u94 94),(R u1 Z411 1)⟩,⟨Z1262,Z4704,Z1262,Z1262⟩,⟨(R u108 (R u106 Z2165 106) 108),(R (R Z5330 u36 36) u86 86),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨Z3004,(R Z6495 u94 94),Z3004,Z3004⟩⟩,⟨⟨Z599,Z4068,(R Z7584 u94 94),Z599⟩,⟨Z1390,Z4897,Z1390,Z1390⟩,⟨Z2344,Z5521,Z2344,Z2344⟩,⟨Z3184,Z6752,Z3184,Z3184⟩⟩,⟨⟨Z758,(R Z4258 u86 86),(R Z7731 u94 94),Z758⟩,⟨Z1509,Z5054,Z1509,Z1509⟩,⟨(R u49 Z2547 49),Z5739,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3319,Z7040,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3434,Z7076,(R u65 Z25 65)⟩,⟨Z810,(R Z4302 u86 86),(R Z7817 u118 118),Z810⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5092 u36 36),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2624 113),(R Z5782 u36 36),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3644,Z7215,(R u1 Z207 1)⟩,⟨(R Z1070 u86 86),Z4496,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u40 (R u38 Z1926 38) 40),(R Z5236 u84 84),(R u40 (R u38 Z1926 38) 40),(R u40 (R u38 Z1926 38) 40)⟩,⟨(R u127 Z2852 127),Z6186,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z482 u42 42),Z3881,Z7359,(R Z482 u42 42)⟩,⟨Z1300,(R Z4752 u86 86),Z1300,Z1300⟩,⟨(R Z2214 u44 44),(R Z5360 u86 86),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3061 127),(R Z6563 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4128 u86 86),(R Z7635 u94 94),(R u79 Z646 79)⟩,⟨Z1411,(R Z4936 u84 84),Z1411,Z1411⟩,⟨(R u106 Z2386 106),Z5564,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u63 Z3235 63),Z6785,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3491,(R Z7116 u118 118),(R u70 (R u65 Z62 65) 70)⟩,⟨Z886,Z4350,Z886,Z886⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5136,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2670 u36 36),Z5857,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R (R (R u70 Z298 70) u86 86) u102 102),Z3739,(R Z7238 u94 94),(R (R (R u70 Z298 70) u86 86) u102 102)⟩,⟨(R Z1154 u24 24),Z4550,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2025 u104 104),(R Z5267 u84 84),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2940 113),Z6270,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u106 Z504 106),Z3990,Z7424,(R u106 Z504 106)⟩,⟨Z1324,(R Z4793 u86 86),Z1324,Z1324⟩,⟨(R u108 Z2277 108),(R (R Z5381 u36 36) u86 86),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3108,Z6663,Z3108,Z3108⟩⟩,⟨⟨(R Z697 u6 6),Z4178,(R Z7665 u118 118),(R Z697 u6 6)⟩,⟨Z1443,Z4980,Z1443,Z1443⟩,⟨(R u108 Z2492 108),Z5607,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u127 Z3257 127),(R Z6829 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3542,Z7148,(R u65 Z116 65)⟩,⟨Z934,Z4398,Z934,Z934⟩,⟨Z1799,Z5169,Z1799,Z1799⟩,⟨(R u49 Z2701 49),Z5966,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3799,Z7269,(R u79 Z346 79)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),Z4636,(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2095,(R Z5308 u84 84),Z2095,Z2095⟩,⟨(R Z2988 u42 42),Z6426,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u79 Z557 79),Z4044,(R Z7459 u118 118),(R u79 Z557 79)⟩,⟨Z1369,Z4857,Z1369,Z1369⟩,⟨Z2316,Z5418,Z2316,Z2316⟩,⟨(R u127 Z3151 127),Z6733,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4222 u84 84),(R Z7701 u94 94),(R u15 Z741 15)⟩,⟨(R Z1495 u94 94),(R Z5013 u36 36),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2534 113),(R Z5669 u36 36),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3292 127),Z6862,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3602,Z7178,(R Z164 u36 36)⟩,⟨Z979,Z4448,Z979,Z979⟩,⟨(R u108 Z1859 108),(R (R Z5205 u84 84) u86 86),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u38 Z2773 38),Z6110,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u65 Z434 65),Z3854,(R Z7305 u118 118),(R u65 Z434 65)⟩,⟨Z1283,Z4714,Z1283,Z1283⟩,⟨(R u106 Z2171 106),(R Z5336 u86 86),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u106 Z3008 106),(R Z6518 u94 94),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u108 Z604 108),Z4076,Z7589,(R u108 Z604 108)⟩,⟨Z1395,(R Z4904 u84 84),Z1395,Z1395⟩,⟨(R u38 Z2350 38),Z5529,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3196,Z6761,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z762 15),(R Z4266 u86 86),Z7744,(R u15 Z762 15)⟩,⟨Z1513,(R (R Z5063 u36 36) u84 84),Z1513,Z1513⟩,⟨(R u49 Z2551 49),Z5749,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3325,Z7045,Z3325,Z3325⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35261 ok35261)
