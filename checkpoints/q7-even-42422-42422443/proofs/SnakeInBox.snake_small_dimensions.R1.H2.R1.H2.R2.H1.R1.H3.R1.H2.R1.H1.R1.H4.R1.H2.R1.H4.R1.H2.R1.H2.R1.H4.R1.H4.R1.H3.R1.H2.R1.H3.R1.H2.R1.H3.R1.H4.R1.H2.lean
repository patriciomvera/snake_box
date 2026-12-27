import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1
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
private def s25001 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 136347495596048) (lf 90117) (lf 90117)) (node (lf 57727112224777) (lf 1062942977796333610) (lf 57727112224777) (lf 57727112224777)) (node (lf 14832853149) (lf 8560235087493820203028) (lf 14832853149) (lf 14832853149)) (lf 3473689)) (node (node (lf 9195012228) (lf 9297969746852769595420) (lf 9195012228) (lf 9195012228)) (node (lf 31339772796967) (lf 8707493781512778776584) (lf 31339772796967) (lf 31339772796967)) (node (lf 16577781959) (lf 9002983975657512042532) (lf 16577781959) (lf 16577781959)) (lf 3342667)) (node (node (lf 83418980840616371454885892) (lf 102262098051116) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 5973270597) (lf 8560181037701221892104) (lf 5973270597) (lf 5973270597)) (node (lf 16846315731) (lf 9002893911361545863218) (lf 16846315731) (lf 16846315731)) (lf 3539327)) (node (node (lf 10478164980977407000588) (lf 765686709819359240) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 64327403610133) (lf 8117513225325939146764) (lf 64327403610133) (lf 64327403610133)) (node (lf 16980598971) (lf 8707836089169320017990) (lf 16980598971) (lf 16980598971)) (lf 107214463991860))) (node (node (node (lf 1335435) (lf 963853888912687128) (lf 1335435) (lf 1335435)) (node (lf 59926403964965) (lf 134148203995192) (lf 59926403964965) (lf 59926403964965)) (node (lf 106994141370981130044981282) (lf 8560036937906308562980) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3260709)) (node (node (lf 11476885643) (lf 7516553256) (lf 11476885643) (lf 11476885643)) (node (lf 66524279136281) (lf 6125057697579801018376) (lf 66524279136281) (lf 66524279136281)) (node (lf 7449976939) (lf 7305793449980110340134) (lf 7449976939) (lf 7449976939)) (lf 3391835)) (node (node (lf 5838659591) (lf 819754093865517108) (lf 5838659591) (lf 5838659591)) (node (lf 12175328519691862294538) (lf 7231790286609372577804) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 136905641320629) (lf 1062957271447273528) (lf 136905641320629) (lf 136905641320629)) (lf 89620398571544)) (node (node (lf 778267) (lf 765688908842614796) (lf 778267) (lf 778267)) (node (lf 135804116164759) (lf 7305649324896429572116) (lf 135804116164759) (lf 135804116164759)) (node (lf 139105067245789) (lf 8560280160873489334360) (lf 139105067245789) (lf 139105067245789)) (lf 13087146068))) (node (node (node (lf 10000343173) (lf 9150395792063801491480) (lf 10000343173) (lf 10000343173)) (node (lf 32439284441139) (lf 945866978798223434) (lf 32439284441139) (lf 32439284441139)) (node (lf 1876069) (lf 8560090981101837107236) (lf 1876069) (lf 1876069)) (lf 3326259)) (node (node (lf 5301739535) (lf 1116992771199516712) (lf 5301739535) (lf 5301739535)) (node (lf 16845856923) (lf 8707610875103090622472) (lf 16845856923) (lf 16845856923)) (node (lf 13429734148749317144620) (lf 909820588183715882) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3244397)) (node (node (lf 48932092846089) (lf 9298276004821570879540) (lf 48932092846089) (lf 48932092846089)) (node (lf 14832672909) (lf 8560027917512914272268) (lf 14832672909) (lf 14832672909)) (node (lf 16712130743) (lf 990910671452045368) (lf 16712130743) (lf 16712130743)) (lf 963877533110681628)) (node (node (lf 1351843) (lf 81370236256276) (lf 1351843) (lf 1351843)) (node (lf 16711885015) (lf 8560054943508725055508) (lf 16711885015) (lf 16711885015)) (lf 115457138689183988937637950) (lf 810733698323546128))) (node (node (node (lf 10134560903) (lf 85767544438812) (lf 10134560903) (lf 10134560903)) (node (lf 64324987412517) (lf 1062970465587028060) (lf 64324987412517) (lf 64324987412517)) (node (lf 15906676933) (lf 8560172045895129923620) (lf 15906676933) (lf 15906676933)) (lf 3293509)) (node (node (lf 12013723795) (lf 119854284357672) (lf 12013723795) (lf 12013723795)) (node (lf 614467) (lf 909801896486043656) (lf 614467) (lf 614467)) (node (lf 1657395039200723052) (lf 8560262121186212380714) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3408249)) (node (node (lf 10537361555) (lf 136347495825486) (lf 10537361555) (lf 10537361555)) (node (lf 8929206034056095482002) (lf 891789696731381772) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 113643749955258445145505848) (lf 7969939303522319876164) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 119859854393384)) (node (node (lf 56628540153895) (lf 990882084351082532) (lf 56628540153895) (lf 56628540153895)) (node (lf 1126020867820241098) (lf 990873288056438804) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3178765) (lf 119852807585808)))) (node (node (node (node (lf 155659) (lf 1135043453861691408) (lf 155659) (lf 155659)) (node (lf 10920940896786378424328) (lf 990889780932476978) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 16980353181) (lf 9002983966861419020308) (lf 16980353181) (lf 16980353181)) (lf 3391773)) (node (node (lf 1138699) (lf 85769423847452) (lf 1138699) (lf 1138699)) (node (lf 135801968418983) (lf 6272559592575707807752) (lf 135801968418983) (lf 135801968418983)) (node (lf 1908841) (lf 8707908128071660404772) (lf 1908841) (lf 1908841)) (lf 3490127)) (node (node (lf 86321931657349) (lf 136347495546924) (lf 86321931657349) (lf 86321931657349)) (node (lf 5973270537) (lf 9002956938666584981512) (lf 5973270537) (lf 5973270537)) (node (lf 68727597867123) (lf 8560235103986494619698) (lf 68727597867123) (lf 68727597867123)) (lf 13086588944)) (node (node (lf 121506572230805) (lf 882780300131205128) (lf 121506572230805) (lf 121506572230805)) (node (lf 64327135043605) (lf 8707836057283482812428) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298289549712696230074) (lf 8707908146763358076998) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 1116991671687995444))) (node (node (node (lf 1089541) (lf 1134990677302902808) (lf 1089541) (lf 1089541)) (node (lf 1351139264859291684) (lf 972885278027612228) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 1876163) (lf 765702100364902436) (lf 1876163) (lf 1876163)) (lf 3211559)) (node (node (lf 1155085) (lf 837768490630152232) (lf 1155085) (lf 1155085)) (node (lf 66524279021593) (lf 7231862342004387381256) (lf 66524279021593) (lf 66524279021593)) (node (lf 16040960235) (lf 8560181054193896308774) (lf 16040960235) (lf 16040960235)) (lf 3244381)) (node (node (lf 12282175639) (lf 1116991671688085556) (lf 12282175639) (lf 12282175639)) (node (lf 1663173) (lf 8559955859918876213260) (lf 1663173) (lf 1663173)) (node (lf 9298276040563618513076) (lf 1044943972181000248) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 107212584894488)) (node (node (lf 86441664369572614215221262) (lf 882782499154460684) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1108004270018969750) (lf 8117306064141126238228) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 16980549853) (lf 9003074076237361938520) (lf 16980549853) (lf 16980549853)) (lf 1135043458626453624))) (node (node (node (lf 11074117765) (lf 83568521494552) (lf 11074117765) (lf 11074117765)) (node (lf 100617462112403) (lf 1062960569982378058) (lf 100617462112403) (lf 100617462112403)) (node (lf 7047258149) (lf 891802890870915108) (lf 7047258149) (lf 7047258149)) (lf 3211577)) (node (node (lf 1224988445433233416) (lf 119852807864360) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1532061) (lf 7305676339897124077576) (lf 1532061) (lf 1532061)) (node (lf 16980484331) (lf 1044928579018096682) (lf 16980484331) (lf 16980484331)) (lf 3375473)) (node (node (lf 84122774184073) (lf 1135007169977679926) (lf 84122774184073) (lf 84122774184073)) (node (lf 50033618231379) (lf 8560036924712169029644) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577781943) (lf 1044956066809086008) (lf 16577781943) (lf 16577781943)) (lf 1135014318951071772)) (node (node (lf 1351717) (lf 945837291984273428) (lf 1351717) (lf 1351717)) (node (lf 136354006220952) (lf 7231925398996240449556) (lf 136354006220952) (lf 136354006220952)) (lf 16779231470) (lf 2953117712))) (node (node (node (lf 13355835527) (lf 810733698323677212) (lf 13355835527) (lf 13355835527)) (node (lf 64325255864341) (lf 1099008059235991647) (lf 64325255864341) (lf 64325255864341)) (node (lf 15369543845) (lf 8117459195324550135844) (lf 15369543845) (lf 15369543845)) (lf 3227975)) (node (node (lf 14161436819) (lf 1135043453861691432) (lf 14161436819) (lf 14161436819)) (node (lf 1663171) (lf 1044909887320424456) (lf 1663171) (lf 1663171)) (node (lf 7986913395) (lf 9003001993354556440618) (lf 7986913395) (lf 7986913395)) (lf 3539321)) (node (node (lf 12550627475) (lf 1135024762163740756) (lf 12550627475) (lf 12550627475)) (node (lf 48933972369429) (lf 990868890009927692) (lf 48933972369429) (lf 48933972369429)) (node (lf 136905775456473) (lf 9002956971651933814852) (lf 136905775456473) (lf 136905775456473)) (lf 136352529055784)) (node (node (lf 10847144912192639614982) (lf 882796792805621798) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1126020317460381850) (lf 7305793440084505690132) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3375377) (lf 98961684070416)))) (node (node (node (node (lf 1204357) (lf 702645112269930520) (lf 1204357) (lf 1204357)) (node (lf 10994736881380184383522) (lf 108858027065400) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 1810649) (lf 8707908119275567382548) (lf 1810649) (lf 1810649)) (lf 3522845)) (node (node (lf 2885804043) (lf 9298275991627431346204) (lf 2885804043) (lf 2885804043)) (node (lf 135252212596886) (lf 7305577260705321746440) (lf 135252212596886) (lf 135252212596886)) (node (lf 8121032745) (lf 882796790993584166) (lf 8121032745) (lf 8121032745)) (lf 3293523)) (node (node (lf 810733705035423890) (lf 136347495596076) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 7046995977) (lf 8707854069482969071624) (lf 7046995977) (lf 7046995977)) (node (lf 68727329169461) (lf 9003056040948131495986) (lf 68727329169461) (lf 68727329169461)) (lf 117660831105040)) (node (node (lf 121506572181645) (lf 972852292678778888) (lf 121506572181645) (lf 121506572181645)) (node (lf 103367511432038939215052822) (lf 8707908114877520871436) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727329366109) (lf 9003074068540780544074) (lf 68727329366109) (lf 68727329366109)) (lf 107214598209590))) (node (node (node (lf 4630585349) (lf 83568521216024) (lf 4630585349) (lf 4630585349)) (node (lf 1958059) (lf 1098986069003329604) (lf 1958059) (lf 1958059)) (node (lf 1892547) (lf 8117333094534983532580) (lf 1892547) (lf 1892547)) (lf 3522857)) (node (node (lf 24740957921293) (lf 981883680853491752) (lf 24740957921293) (lf 24740957921293)) (node (lf 1531963) (lf 8560027915313891016712) (lf 1531963) (lf 1531963)) (node (lf 16040943819) (lf 8560280133385698639910) (lf 16040943819) (lf 16040943819)) (lf 3318163)) (node (node (lf 12282159239) (lf 98963563380788) (lf 12282159239) (lf 12282159239)) (node (lf 14832722117) (lf 6567779557548658819084) (lf 14832722117) (lf 14832722117)) (node (lf 1135043461982748852) (lf 1044946171204288568) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 107212853018652)) (node (node (lf 10335993998) (lf 972854491702034444) (lf 10335993998) (lf 10335993998)) (node (lf 8120901719) (lf 747678905762365460) (lf 8120901719) (lf 8120901719)) (lf 1056887) (lf 810731499300257808))) (node (node (node (lf 13221798021) (lf 83570400591896) (lf 13221798021) (lf 13221798021)) (node (lf 8929043885775664726162) (lf 1044950569250971730) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7852564549) (lf 990882084149461028) (lf 7852564549) (lf 7852564549)) (lf 3440955)) (node (node (lf 1204243) (lf 117653516222504) (lf 1204243) (lf 1204243)) (node (lf 1482909) (lf 801715504221143048) (lf 1482909) (lf 1482909)) (node (lf 7584211023) (lf 7969876238833885413418) (lf 7584211023) (lf 7584211023)) (lf 3482023)) (node (node (lf 84122707067016) (lf 117653516222542) (lf 84122707067016) (lf 84122707067016)) (node (lf 102158438020455122562727954) (lf 7969759128750899150860) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 66528306077785) (lf 1099005860212703288) (lf 66528306077785) (lf 66528306077785)) (lf 107214463729704)) (node (node (lf 88255274414891845003001860) (lf 1062930883168428052) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 104576584825608357357961242) (lf 8560090972305744085012) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3162371) (lf 119852807553040))) (node (node (node (lf 7305658333200028598407) (lf 963856087935975452) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16443154611) (lf 6272523563778688778248) (lf 16443154611) (lf 16443154611)) (node (lf 7047274535) (lf 9002920925262728740900) (lf 7047274535) (lf 7047274535)) (lf 3424585)) (node (node (lf 29139004497941) (lf 963869282075574316) (lf 29139004497941) (lf 29139004497941)) (node (lf 125357547602052) (lf 7748515291257270468616) (lf 125357547602052) (lf 125357547602052)) (node (lf 8255332403) (lf 882803388063350834) (lf 8255332403) (lf 8255332403)) (lf 3391869)) (node (node (lf 8043618171440365453450) (lf 1135043453861691476) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 64327135158341) (lf 7305793435686459179020) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905708339416) (lf 8560280149878373056580) (lf 136905708339416) (lf 136905708339416)) (lf 107214597963820)) (node (node (lf 31338833174565) (lf 1044926379995160614) (lf 31338833174565) (lf 31338833174565)) (node (lf 68725718605853) (lf 8560172037099036901396) (lf 68725718605853) (lf 68725718605853)) (lf 3490065) (lf 1135006070465789968)))) (node (node (node (node (lf 1204359) (lf 819738698689347608) (lf 1204359) (lf 1204359)) (node (lf 12550758539) (lf 120952453587000) (lf 12550758539) (lf 12550758539)) (node (lf 942181) (lf 747687701855387684) (lf 942181) (lf 942181)) (lf 3522847)) (node (node (lf 11476770955) (lf 5234851880) (lf 11476770955) (lf 11476770955)) (node (lf 31339772813337) (lf 8117233999950018412552) (lf 31339772813337) (lf 31339772813337)) (node (lf 136355080093924) (lf 990883183661088806) (lf 136355080093924) (lf 136355080093924)) (lf 3424599)) (node (node (lf 1237015) (lf 119854284357676) (lf 1237015) (lf 1237015)) (node (lf 1663051) (lf 9003074032256896827400) (lf 1663051) (lf 1663051)) (node (lf 112434528969722038816768052) (lf 945863679390810168) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 138551552344080)) (node (node (lf 270363) (lf 1098953083654496264) (lf 270363) (lf 270363)) (node (lf 135804250415303) (lf 6272631656766815633428) (lf 135804250415303) (lf 135804250415303)) (node (lf 14020102025499227553884) (lf 8707854110164899299410) (lf 14020102025499227553884) (lf 14020102025499227553884)) (lf 107214866874426))) (node (node (node (lf 2483200005) (lf 1134990677302935576) (lf 2483200005) (lf 2483200005)) (node (lf 16040419471) (lf 990900776048754758) (lf 16040419471) (lf 16040419471)) (node (lf 1925283) (lf 7231925407792333471780) (lf 1925283) (lf 1925283)) (lf 3326251)) (node (node (lf 10537246859) (lf 100060793061416) (lf 10537246859) (lf 10537246859)) (node (lf 12550824091) (lf 7231871349203642138632) (lf 12550824091) (lf 12550824091)) (node (lf 15772246187) (lf 801734195918815274) (lf 15772246187) (lf 15772246187)) (lf 3260771)) (node (node (lf 1253401) (lf 9298122882434240004148) (lf 1253401) (lf 1253401)) (node (lf 1613965) (lf 7453223273088327909388) (lf 1613965) (lf 1613965)) (node (lf 7986667575) (lf 990907372917112888) (lf 7986667575) (lf 7986667575)) (lf 878301993364799516)) (node (node (lf 303139) (lf 1098955282677751820) (lf 303139) (lf 303139)) (node (lf 5973385241) (lf 9002758786880050085908) (lf 5973385241) (lf 5973385241)) (lf 1007727) (lf 83570400100368))) (node (node (node (lf 4764803079) (lf 1116976278525575192) (lf 4764803079) (lf 4764803079)) (node (lf 31339638579237) (lf 1044953867785855064) (lf 31339638579237) (lf 31339638579237)) (node (lf 16443580645) (lf 7305793448880598712356) (lf 16443580645) (lf 16443580645)) (lf 3547567)) (node (node (lf 10134659219) (lf 138546787287080) (lf 10134659219) (lf 10134659219)) (node (lf 516155) (lf 8707664918298619166728) (lf 516155) (lf 516155)) (node (lf 70926084186217) (lf 8560181056392919564330) (lf 70926084186217) (lf 70926084186217)) (lf 3277173)) (node (node (lf 118757524668552) (lf 138546787287118) (lf 118757524668552) (lf 118757524668552)) (node (lf 1089990970954113218) (lf 801717703244398604) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 113643749955258445950943320) (lf 8117459212916736180292) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 13086867496)) (node (node (lf 125355399856260) (lf 891802892548751396) (lf 125355399856260) (lf 125355399856260)) (node (lf 138003542139035) (lf 891794094777892884) (lf 138003542139035) (lf 138003542139035)) (lf 3285391) (lf 100059182366736))) (node (node (node (lf 2751602697) (lf 1134992876326191132) (lf 2751602697) (lf 2751602697)) (node (lf 16443154581) (lf 7305541231908302716936) (lf 16443154581) (lf 16443154581)) (node (lf 15638257863) (lf 8707809048879858073636) (lf 15638257863) (lf 15638257863)) (lf 3195211)) (node (node (lf 83417800140907063963435012) (lf 100061195714604) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 126458200121538) (lf 8707745983091911983112) (lf 126458200121538) (lf 126458200121538)) (node (lf 16443662547) (lf 1062947375842525234) (lf 16443662547) (lf 16443662547)) (lf 3539325)) (node (node (lf 51129237020685) (lf 630578720997998600) (lf 51129237020685) (lf 51129237020685)) (node (lf 64327672078421) (lf 9002893890470824935436) (lf 64327672078421) (lf 64327672078421)) (node (lf 8255135803) (lf 9003074065242245660740) (lf 8255135803) (lf 8255135803)) (lf 7516553251)) (node (node (lf 57728185999399) (lf 882798991828877354) (lf 57728185999399) (lf 57728185999399)) (node (lf 1567320846287716380) (lf 8560199058696801173524) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 3293461) (lf 119852807864336))))) (node (node (node (node (node (lf 155653) (lf 138546787287056) (lf 155653) (lf 155653)) (node (lf 57728185999369) (lf 1098971775352168490) (lf 57728185999369) (lf 57728185999369)) (node (lf 16980353243) (lf 8707809040083765051412) (lf 16980353243) (lf 16980353243)) (lf 3490073)) (node (node (lf 83572078723204) (lf 819740899725983772) (lf 83572078723204) (lf 83572078723204)) (node (lf 93696104730989123407855638) (lf 9002641686692668473352) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16577781927) (lf 8560280132286187012132) (lf 16577781927) (lf 16577781927)) (lf 3359055)) (node (node (lf 83418980840616371656237060) (lf 5637783596) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 7047012421) (lf 8707754990291166740488) (lf 7047012421) (lf 7047012421)) (node (lf 16846315699) (lf 8560181060790966075442) (lf 16846315699) (lf 16846315699)) (lf 107212584452112)) (node (node (lf 10478164982626875768844) (lf 801715506838388744) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 64327672045637) (lf 8560235083095773691916) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846315739) (lf 9002983994349209714758) (lf 16846315739) (lf 16846315739)) (lf 981891933230809140))) (node (node (node (lf 1597579) (lf 981868287690604568) (lf 1597579) (lf 1597579)) (node (lf 59926403964941) (lf 891820484734795844) (lf 59926403964941) (lf 59926403964941)) (node (lf 1892581) (lf 8707610890496253411364) (lf 1892581) (lf 1892581)) (lf 3309861)) (node (node (lf 13624369291) (lf 136347495268392) (lf 13624369291) (lf 13624369291)) (node (lf 31339638497305) (lf 6272631650169745866760) (lf 31339638497305) (lf 31339638497305)) (node (lf 7315742795) (lf 7748515307749944885286) (lf 7315742795) (lf 7315742795)) (lf 3440987)) (node (node (lf 5838921751) (lf 9150422829054728552500) (lf 5838921751) (lf 5838921751)) (node (lf 99740291233317385788735498) (lf 7748299120674179547148) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 139104933028069) (lf 1098986069003108408) (lf 139104933028069) (lf 139104933028069)) (lf 107212584615960)) (node (node (lf 188431) (lf 801717705861644300) (lf 188431) (lf 188431)) (node (lf 1108004270019068102) (lf 7453223277486374420500) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16980599029) (lf 9003002018643323879512) (lf 16980599029) (lf 16980599029)) (lf 136352529055828))) (node (node (node (lf 11074084997) (lf 9297969744653746339864) (lf 11074084997) (lf 11074084997)) (node (lf 92487031301390908245950482) (lf 972888576562495562) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 7315726437) (lf 8707664933691781955620) (lf 7315726437) (lf 7315726437)) (lf 3359031)) (node (node (lf 1171595) (lf 1135007169977434152) (lf 1171595) (lf 1171595)) (node (lf 138001260109979) (lf 9002758780282980319240) (lf 138001260109979) (lf 138001260109979)) (node (lf 13429788193594314407980) (lf 945849385739550762) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3260781)) (node (node (lf 84628054144109948558278664) (lf 100061195911222) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 15906611341) (lf 8707601870102859120652) (lf 15906611341) (lf 15906611341)) (node (lf 16577880279) (lf 1044953867785797688) (lf 16577880279) (lf 16577880279)) (lf 981891931620196380)) (node (node (lf 1368227) (lf 882786897200971796) (lf 1368227) (lf 1368227)) (node (lf 14564384921) (lf 8707628896098669903892) (lf 14564384921) (lf 14564384921)) (lf 2056439) (lf 85767544340496))) (node (node (node (lf 11208302727) (lf 981870486713860124) (lf 11208302727) (lf 11208302727)) (node (lf 64324987412501) (lf 1098999263142862940) (lf 64324987412501) (lf 64324987412501)) (node (lf 15906676901) (lf 8707745998485074772004) (lf 15906676901) (lf 15906676901)) (lf 3342661)) (node (node (lf 14161207443) (lf 1135026961187029032) (lf 14161207443) (lf 14161207443)) (node (lf 680003) (lf 945830694041878536) (lf 680003) (lf 680003)) (node (lf 1657395039200723048) (lf 8707836073776157229098) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3424633)) (node (node (lf 10537361547) (lf 1135043453861691470) (lf 10537361547) (lf 10537361547)) (node (lf 51133264076883) (lf 909804095509299212) (lf 51133264076883) (lf 51133264076883)) (node (lf 113643749955257345633878072) (lf 8117513256112264724548) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 10939662376)) (node (node (lf 56628540137479) (lf 1044925280483532836) (lf 56628540137479) (lf 56628540137479)) (node (lf 990912328639266970) (lf 1044916484390191124) (lf 990912328639266970) (lf 990912328639266970)) (lf 3244301) (lf 7516553232)))) (node (node (node (node (lf 77978150488493595035746308) (lf 702645107438092312) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 1044932977064927282) (lf 1400875) (lf 1400875)) (node (lf 778331) (lf 8560280123490093989908) (lf 778331) (lf 778331)) (lf 3440925)) (node (node (lf 1006739467) (lf 1116978477548601372) (lf 1006739467) (lf 1006739467)) (node (lf 135801968320663) (lf 6567707497755597504520) (lf 135801968320663) (lf 135801968320663)) (node (lf 8121098345) (lf 9003056033251550101540) (lf 8121098345) (lf 8121098345)) (lf 3162451)) (node (node (lf 99516071190661) (lf 138546787237932) (lf 99516071190661) (lf 99516071190661)) (node (lf 7047012361) (lf 8560262102494514708488) (lf 7047012361) (lf 7047012361)) (node (lf 68727597867093) (lf 9002956961756329164850) (lf 68727597867093) (lf 68727597867093)) (lf 107214597963792)) (node (node (lf 10537361549) (lf 891787499385962504) (lf 10537361549) (lf 10537361549)) (node (lf 1761367) (lf 9002983962463372509196) (lf 1761367) (lf 1761367)) (node (lf 2072701) (lf 9003056051943247773766) (lf 2072701) (lf 2072701)) (lf 1135014320561684532))) (node (node (node (lf 872488965) (lf 810731499300421656) (lf 872488965) (lf 872488965)) (node (lf 1351139264859242508) (lf 990899676537126980) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 1876131) (lf 7231889378995314442276) (lf 1876131) (lf 1876131)) (lf 3424553)) (node (node (lf 15944059559947) (lf 98961281417256) (lf 15944059559947) (lf 15944059559947)) (node (lf 11511308765289750364200) (lf 7305649318299359805448) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 16846266603) (lf 8560235097389424853030) (lf 16846266603) (lf 16846266603)) (lf 3277149)) (node (node (lf 14429659287) (lf 1135006070466002996) (lf 14429659287) (lf 14429659287)) (node (lf 1810635) (lf 8707529812508821061644) (lf 1810635) (lf 1810635)) (node (lf 1135043461982863540) (lf 1062958370958917688) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 107212585173016)) (node (node (lf 1269911) (lf 891789698409218060) (lf 1269911) (lf 1269911)) (node (lf 1108003719927611542) (lf 8560027921910960783380) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16980484317) (lf 9003056064037875679324) (lf 16980484317) (lf 16980484317)) (lf 702645106632753168))) (node (node (node (lf 13221601413) (lf 963853888912998424) (lf 13221601413) (lf 13221601413)) (node (lf 102816619585683) (lf 1098989367538212938) (lf 102816619585683) (lf 102816619585683)) (node (lf 7852630117) (lf 909817289648832548) (lf 7852630117) (lf 7852630117)) (lf 3277113)) (node (node (lf 1224996691971784716) (lf 7516831784) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 2072763) (lf 7969759126551875895304) (lf 2072763) (lf 2072763)) (node (lf 16980484325) (lf 1062942977796014122) (lf 16980484325) (lf 16980484325)) (lf 3408241)) (node (node (lf 119307280507029) (lf 9298276005921082507318) (lf 119307280507029) (lf 119307280507029)) (node (lf 102158438020456222141603906) (lf 765688906225369100) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577650871) (lf 1062970465587003448) (lf 16577650871) (lf 16577650871)) (lf 10939105320)) (node (node (lf 29140078370853) (lf 972858889748545556) (lf 29140078370853) (lf 29140078370853)) (node (lf 1794139) (lf 7305712375291212873748) (lf 1794139) (lf 1794139)) (lf 8658067577) (lf 98959536488464))) (node (node (node (lf 11208417415) (lf 819740897712635932) (lf 11208417415) (lf 11208417415)) (node (lf 64324987297813) (lf 5460866824533992112136) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003074085041038983332) (lf 8560181053094384680996) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3260743)) (node (node (lf 1220629) (lf 819754091852234796) (lf 1220629) (lf 1220629)) (node (lf 1728707) (lf 1062924286098341896) (lf 1728707) (lf 1728707)) (node (lf 7852679251) (lf 8707908131370195288106) (lf 7852679251) (lf 7852679251)) (lf 3187075)) (node (node (lf 14698111123) (lf 119854284357716) (lf 14698111123) (lf 14698111123)) (node (lf 51132995625029) (lf 1044912086343680012) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905641238745) (lf 8560262135479863541828) (lf 136905641238745) (lf 136905641238745)) (lf 138549404860456)) (node (node (lf 12282290311) (lf 909818390569893926) (lf 12282290311) (lf 12282290311)) (node (lf 1810525) (lf 7748515297854340235284) (lf 1810525) (lf 1810525)) (lf 3408145) (lf 981883680853491728)))) (node (node (node (node (lf 1335429) (lf 9150287705672744402968) (lf 1335429) (lf 1335429)) (node (lf 10994736873683535806474) (lf 111057050353720) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1802456) (lf 9003056024455457079316) (lf 1802456) (lf 1802456)) (lf 3359007)) (node (node (lf 5033517067) (lf 98959536521256) (lf 5033517067) (lf 5033517067)) (node (lf 135252212498582) (lf 7453151213295266594824) (lf 135252212498582) (lf 135252212498582)) (node (lf 136355080093924) (lf 909818389160460326) (lf 136355080093924) (lf 136355080093924)) (lf 3342675)) (node (node (lf 810731505810817156) (lf 138546787287084) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 7047159817) (lf 9003001974662858768392) (lf 7047159817) (lf 7047159817)) (node (lf 112434676557187077582389332) (lf 9003074055346641010738) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 119859854393360)) (node (node (lf 14832345237) (lf 990866691188293640) (lf 14832345237) (lf 14832345237)) (node (lf 119311441748167) (lf 9003056020057410568204) (lf 119311441748167) (lf 119311441748167)) (node (lf 114852675792889672658419804) (lf 8707836095766389784658) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 107214598438966))) (node (node (node (lf 1409392645) (lf 963853888912719896) (lf 1409392645) (lf 1409392645)) (node (lf 1368207) (lf 909835982755938374) (lf 1368207) (lf 1368207)) (node (lf 1892515) (lf 8560054952304818077732) (lf 1892515) (lf 1892515)) (lf 3162411)) (node (node (lf 9887580933094851559428) (lf 98963563118632) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11585104751532957909018) (lf 8707601867903835865096) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16040943787) (lf 8707908129171172032550) (lf 16040943787) (lf 16040943787)) (lf 3514795)) (node (node (lf 14429642887) (lf 1116991671688134708) (lf 14429642887) (lf 14429642887)) (node (lf 14832722061) (lf 738667308461096972) (lf 14832722061) (lf 14832722061)) (node (lf 2023543) (lf 1062960569982206008) (lf 2023543) (lf 2023543)) (lf 89620667007004)) (node (node (lf 2214830105) (lf 990868890211549196) (lf 2214830105) (lf 2214830105)) (node (lf 5973401625) (lf 7231871355800711905300) (lf 5973401625) (lf 5973401625)) (lf 1056879) (lf 837753097467133968))) (node (node (node (lf 7231862348606289805445) (lf 1116976278525345816) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8929061900174174208146) (lf 1062964968028889170) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 7852564517) (lf 1044925280483213348) (lf 7852564517) (lf 7852564517)) (lf 3506491)) (node (node (lf 3422724115) (lf 119852807913512) (lf 3422724115) (lf 3422724115)) (node (lf 2072757) (lf 7231925392399170682888) (lf 2072757) (lf 2072757)) (node (lf 1958123) (lf 8560172049193664806954) (lf 1958123) (lf 1958123)) (lf 3506545)) (node (node (lf 972861642219094152) (lf 119852807913550) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 102158438020456222074355730) (lf 8117333081340843999244) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 66528306077753) (lf 1099008059235991608) (lf 66528306077753) (lf 66528306077753)) (lf 107214597963816)) (node (node (lf 88255274414894044026257412) (lf 747687704472633380) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 121510733439179) (lf 8707664924895688933396) (lf 121510733439179) (lf 121510733439179)) (lf 3187075) (lf 7516520464))) (node (node (node (lf 1122313) (lf 981870486713892892) (lf 1122313) (lf 1122313)) (node (lf 134702322573461) (lf 6567671468958578475016) (lf 134702322573461) (lf 134702322573461)) (node (lf 6912794663) (lf 7969939285930133831716) (lf 6912794663) (lf 6912794663)) (lf 3490121)) (node (node (lf 46731190542357) (lf 98963563118636) (lf 46731190542357) (lf 46731190542357)) (node (lf 1630279) (lf 7969876220142187741192) (lf 1630279) (lf 1630279)) (node (lf 7718199347) (lf 972875381952938034) (lf 7718199347) (lf 7718199347)) (lf 3416479)) (node (node (lf 1286173) (lf 1117010363386036310) (lf 1286173) (lf 1286173)) (node (lf 46734814781461) (lf 7969876222341210996748) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905574121688) (lf 9003002007648207601732) (lf 136905574121688) (lf 136905574121688)) (lf 13086867500)) (node (node (lf 22542605918217) (lf 1062940778773078054) (lf 22542605918217) (lf 22542605918217)) (node (lf 68725718556701) (lf 9002893894868871446548) (lf 68725718556701) (lf 68725718556701)) (lf 3522833) (lf 100061195714576)))) (node (node (node (node (lf 1335431) (lf 837753097467265048) (lf 1335431) (lf 1335431)) (node (lf 15771984011) (lf 120952655151160) (lf 15771984011) (lf 15771984011)) (node (lf 876647) (lf 7231871364596804927524) (lf 876647) (lf 876647)) (lf 3178789)) (node (node (lf 13624254603) (lf 5637505064) (lf 13624254603) (lf 13624254603)) (node (lf 66524279136309) (lf 8559955857719852957704) (lf 66524279136309) (lf 66524279136309)) (node (lf 16644907238) (lf 1044926379994841126) (lf 16644907238) (lf 16644907238)) (lf 3473751)) (node (node (lf 3691192343) (lf 136347495825452) (lf 3691192343) (lf 3691192343)) (node (lf 12175328519692063694914) (lf 6051198665889813790732) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 112434676543674628493180980) (lf 972885277557686328) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 878287699444989976)) (node (node (lf 270351) (lf 666609717040283660) (lf 270351) (lf 270351)) (node (lf 119311441649815) (lf 6567779561946705330196) (lf 119311441649815) (lf 119311441649815)) (node (lf 14020088513050675347548) (lf 9003002015344788996178) (lf 14020088513050675347548) (lf 14020088513050675347548)) (lf 1135014320964337722))) (node (node (node (lf 4630683653) (lf 6715425574329711493144) (lf 4630683653) (lf 4630683653)) (node (lf 16040386703) (lf 1044943972181205062) (lf 16040386703) (lf 16040386703)) (node (lf 1990851) (lf 7305712384087305895972) (lf 1990851) (lf 1990851)) (lf 3391789)) (node (node (lf 10537246853) (lf 100061195714600) (lf 10537246853) (lf 10537246853)) (node (lf 16845856947) (lf 7969741112153366380552) (lf 16845856947) (lf 16845856947)) (node (lf 1941613) (lf 9002812842170206535722) (lf 1941613) (lf 1941613)) (lf 3309923)) (node (node (lf 31337759285257) (lf 9150566944242804670516) (lf 31337759285257) (lf 31337759285257)) (node (lf 1941725) (lf 7748371178268217606156) (lf 1941725) (lf 1941725)) (node (lf 16712130803) (lf 1044950569250865208) (lf 16712130803) (lf 16712130803)) (lf 878304192388087836)) (node (node (lf 319523) (lf 738671709124853780) (lf 319523) (lf 319523)) (node (lf 66526426865689) (lf 6567806583544469602324) (lf 66526426865689) (lf 66526426865689)) (lf 1007711) (lf 1116976278524854288))) (node (node (node (lf 2617368583) (lf 9298275989428408090648) (lf 2617368583) (lf 2617368583)) (node (lf 31339638579221) (lf 1062968266563772504) (lf 31339638579221) (lf 31339638579221)) (node (lf 15638241477) (lf 7748515306650433257508) (lf 15638241477) (lf 15638241477)) (lf 3178821)) (node (node (lf 10403094675) (lf 117655261069352) (lf 10403094675) (lf 10403094675)) (node (lf 516151) (lf 9002812823478508863496) (lf 516151) (lf 516151)) (node (lf 13577380161132323242088) (lf 8707755008982864412714) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3309941)) (node (node (lf 3959660571) (lf 981902372551442510) (lf 3959660571) (lf 3959660571)) (node (lf 981902380672499858) (lf 8117369110137863028748) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 113643749955258445950943288) (lf 8560181070686570725444) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 13086916648)) (node (node (lf 1026919682161262724) (lf 909817291058266148) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 138003407855819) (lf 909808493555810324) (lf 138003407855819) (lf 138003407855819)) (lf 3293443) (lf 102258474057744))) (node (node (node (lf 2751668233) (lf 810733700471226396) (lf 2751668233) (lf 2751668233)) (node (lf 134702322458773) (lf 7969624018563054534664) (lf 134702322458773) (lf 134702322458773)) (node (lf 15638257831) (lf 9002956954059747770404) (lf 15638257831) (lf 15638257831)) (lf 3244363)) (node (node (lf 83418980732527781374738436) (lf 100063074762796) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 117661100425350) (lf 9002893888271801679880) (lf 117661100425350) (lf 117661100425350)) (node (lf 16443662515) (lf 1098976173398360114) (lf 16443662515) (lf 16443662515)) (lf 3359103)) (node (node (lf 10477894764999764770828) (lf 666607518017028104) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 51133264076821) (lf 8560181039900245147660) (lf 51133264076821) (lf 51133264076821)) (node (lf 16980599027) (lf 7969939304621831503942) (lf 16980599027) (lf 16980599027)) (lf 7516741676)) (node (node (lf 57727112241161) (lf 909820589593149482) (lf 57727112241161) (lf 57727112241161)) (node (lf 1567320846287667228) (lf 9002920916466635718676) (lf 1567320846287667228) (lf 1567320846287667228)) (lf 3326229) (lf 117653516222480))))) (node (node (node (node (node (lf 90119) (lf 1135026961187029008) (lf 90119) (lf 90119)) (node (lf 10920940888539839889416) (lf 882803389875388466) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 2072797) (lf 9002956945263654748180) (lf 2072797) (lf 2072797)) (lf 3522841)) (node (node (lf 10201669766) (lf 85767544750108) (lf 10201669766) (lf 10201669766)) (node (lf 93696104730989123407757334) (lf 6051198663690790535176) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15503777959) (lf 8707854084876131860516) (lf 15503777959) (lf 15503777959)) (lf 3440975)) (node (node (lf 86321931657363) (lf 117653516173356) (lf 86321931657363) (lf 86321931657363)) (node (lf 4765294601) (lf 9002902895471056437256) (lf 4765294601) (lf 4765294601)) (node (lf 16309182643) (lf 9002902918560800620594) (lf 16309182643) (lf 16309182643)) (lf 10939072528)) (node (node (lf 86322065875085) (lf 74771019005960) (lf 86322065875085) (lf 86322065875085)) (node (lf 51132995510293) (lf 9002956940865608237068) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846250203) (lf 8560280150977884684358) (lf 16846250203) (lf 16846250203)) (lf 107214464221236))) (node (node (node (lf 1597587) (lf 83570400231448) (lf 1597587) (lf 1597587)) (node (lf 59926403915789) (lf 909834883244310596) (lf 59926403915789) (lf 59926403915789)) (node (lf 1925349) (lf 9002758795676143108132) (lf 1925349) (lf 1925349)) (lf 3326245)) (node (node (lf 13624500363) (lf 138546786959400) (lf 13624500363) (lf 13624500363)) (node (lf 66524279119913) (lf 6567779555349635563528) (lf 66524279119913) (lf 66524279119913)) (node (lf 7315742763) (lf 8560172046994641551398) (lf 7315742763) (lf 7315742763)) (lf 3539291)) (node (node (lf 10268893331) (lf 98961684283444) (lf 10268893331) (lf 10268893331)) (node (lf 14698504331) (lf 7969660049559096819724) (lf 14698504331) (lf 14698504331)) (node (lf 136905641205941) (lf 972886377069330488) (lf 136905641205941) (lf 136905641205941)) (lf 878300893584719896)) (node (node (lf 778263) (lf 76970042261516) (lf 778263) (lf 778263)) (node (lf 972895731106496662) (lf 7748371182666264117268) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16980599021) (lf 8707908156658962727000) (lf 16980599021) (lf 16980599021)) (lf 138551552344148))) (node (node (node (lf 13221568645) (lf 9150404799263056248856) (lf 13221568645) (lf 13221568645)) (node (lf 92487031319405306755432466) (lf 990902975072010314) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 7852597349) (lf 9002812838871671652388) (lf 7852597349) (lf 7852597349)) (lf 3424567)) (node (node (lf 1171591) (lf 102262098051112) (lf 1171591) (lf 1171591)) (node (lf 1126002723126591642) (lf 765686707202113544) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 13429788191944845590572) (lf 972870983906426922) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3309933)) (node (node (lf 84628054252200188107210772) (lf 100063075008566) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1062970471896088716) (lf 9002749775282748817420) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16577880247) (lf 1062968266563715128) (lf 16577880247) (lf 16577880247)) (lf 107212853608476)) (node (node (lf 1400995) (lf 891794096455729172) (lf 1400995) (lf 1400995)) (node (lf 136903762043033) (lf 9002776801278559600660) (lf 136903762043033) (lf 136903762043033)) (lf 2056431) (lf 981870486713761808))) (node (node (node (lf 13355786375) (lf 85769423487004) (lf 13355786375) (lf 13355786375)) (node (lf 31339638464533) (lf 1062977062656868447) (lf 31339638464533) (lf 31339638464533)) (node (lf 16443547845) (lf 9002893903664964468772) (lf 16443547845) (lf 16443547845)) (lf 3162439)) (node (node (lf 12013756563) (lf 136347495825448) (lf 12013756563) (lf 12013756563)) (node (lf 1614019) (lf 972852292208754696) (lf 1614019) (lf 1614019)) (node (lf 1657395039200706664) (lf 9002983978956046925866) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3449251)) (node (node (lf 12550643867) (lf 117655261069396) (lf 12550643867) (lf 12550643867)) (node (lf 48933972369477) (lf 945832893065134092) (lf 48933972369477) (lf 48933972369477)) (node (lf 136905775554793) (lf 8560235113882099269700) (lf 136905775554793) (lf 136905775554793)) (lf 13087146024)) (node (node (lf 10847144904496058220550) (lf 1062939679261450276) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1126020867820241050) (lf 1062930883168108564) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3293453) (lf 136347495268368)))) (node (node (node (node (lf 1106053) (lf 702645107706527768) (lf 1106053) (lf 1106053)) (node (lf 32438613270539) (lf 107756703440952) (lf 32438613270539) (lf 32438613270539)) (node (lf 778327) (lf 8707854076080038838292) (lf 778327) (lf 778327)) (lf 3473693)) (node (node (lf 2885787659) (lf 1134992876326518812) (lf 2885787659) (lf 2885787659)) (node (lf 100617260679318) (lf 666607515399782408) (lf 100617260679318) (lf 100617260679318)) (node (lf 66528037642281) (lf 9003074047650059616292) (lf 66528037642281) (lf 66528037642281)) (lf 3227987)) (node (node (lf 6641530511650192507012) (lf 117653516222508) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7047159877) (lf 8707836055084459556872) (lf 7047159877) (lf 7047159877)) (node (lf 68727597867061) (lf 9002983983354093436978) (lf 68727597867061) (lf 68727597867061)) (lf 13086867472)) (node (node (lf 14832345243) (lf 909801897895477256) (lf 14832345243) (lf 14832345243)) (node (lf 48934106587207) (lf 8707854071681992327180) (lf 48934106587207) (lf 48934106587207)) (node (lf 68727732084845) (lf 9003074066341757288518) (lf 68727732084845) (lf 68727732084845)) (lf 878304194132918326))) (node (node (node (lf 1409359877) (lf 819738698689380376) (lf 1409359877) (lf 1409359877)) (node (lf 1400999) (lf 1044942872669577284) (lf 1400999) (lf 1400999)) (node (lf 1925351) (lf 7305676355290286866468) (lf 1925351) (lf 1925351)) (lf 3457321)) (node (node (lf 24740957888523) (lf 98961684070440) (lf 24740957888523) (lf 24740957888523)) (node (lf 94300641405253634983526424) (lf 7969732104954111623176) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 15906726091) (lf 9002956955159259398182) (lf 15906726091) (lf 15906726091)) (lf 3293533)) (node (node (lf 12282159251) (lf 963869282075836468) (lf 12282159251) (lf 12282159251)) (node (lf 1941707) (lf 9002677717688710758412) (lf 1941707) (lf 1941707)) (node (lf 1117027414004498612) (lf 972888576092618808) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 1135014318682636312)) (node (node (lf 1269903) (lf 909804096918732812) (lf 1269903) (lf 1269903)) (node (lf 1777753) (lf 8707601874500905631764) (lf 1777753) (lf 1777753)) (node (lf 1139548161054703836) (lf 9003074078436385194076) (lf 1139548161054703836) (lf 1139548161054703836)) (lf 83565568262160))) (node (node (node (lf 11074183301) (lf 981868287690915864) (lf 11074183301) (lf 11074183301)) (node (lf 6863008549520194945170) (lf 972892974609006674) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 7315693637) (lf 945846087204667428) (lf 7315693637) (lf 7315693637)) (lf 3359035)) (node (node (lf 1224996691971784712) (lf 136347495546920) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 16980074677) (lf 8560054936911655288840) (lf 16980074677) (lf 16980074677)) (node (lf 138554371817700) (lf 1098971775351849002) (lf 138554371817700) (lf 138554371817700)) (lf 3441009)) (node (node (lf 119307280507017) (lf 102262098264122) (lf 119307280507017) (lf 119307280507017)) (node (lf 102157552558725185994768402) (lf 7231889365801174908940) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 9150697582724241866934) (lf 1098999263142838328) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 13086588968)) (node (node (lf 88253503491431971867082756) (lf 990873288258060308) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 51133398278219) (lf 7748434233061047418900) (lf 51133398278219) (lf 51133398278219)) (lf 8658067569) (lf 100059182333968))) (node (node (node (lf 13355901063) (lf 85767141818396) (lf 13355901063) (lf 13355901063)) (node (lf 12148170917) (lf 6051162634893771505672) (lf 12148170917) (lf 12148170917)) (node (lf 1892455) (lf 8707755005684329529380) (lf 1892455) (lf 1892455)) (lf 3293511)) (node (node (lf 15944596496403) (lf 98961281417260) (lf 15944596496403) (lf 15944596496403)) (node (lf 1613893) (lf 1098953083654176776) (lf 1613893) (lf 1613893)) (node (lf 7852679219) (lf 9003056036550084984874) (lf 7852679219) (lf 7852679219)) (lf 3219847)) (node (node (lf 14698111115) (lf 136347495825492) (lf 14698111115) (lf 14698111115)) (node (lf 64327672045651) (lf 1062926485121597452) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905708437736) (lf 8707836088069808390212) (lf 136905708437736) (lf 136905708437736)) (lf 138551552344104)) (node (node (lf 15503646887) (lf 972868785353195558) (lf 15503646887) (lf 15503646887)) (node (lf 68725718605909) (lf 7969876226739257507860) (lf 68725718605909) (lf 68725718605909)) (lf 3440913) (lf 98963563118608)))) (node (node (node (node (lf 1597573) (lf 83565836828696) (lf 1597573) (lf 1597573)) (node (lf 90068884532266470469812234) (lf 115455096930360) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 843877) (lf 9003074038853966594068) (lf 843877) (lf 843877)) (lf 3440927)) (node (node (lf 9597722763) (lf 100059182366760) (lf 9597722763) (lf 9597722763)) (node (lf 1107986125593821334) (lf 7748299118475156291592) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 136355080093924) (lf 945847186716295206) (lf 136355080093924) (lf 136355080093924)) (lf 3359063)) (node (node (lf 810733704834072708) (lf 117655261069356) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1477237858288320520) (lf 8707908112678497615880) (lf 1477237858288320520) (lf 1477237858288320520)) (node (lf 112434676557187077582389300) (lf 891820483057057848) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 13087146000)) (node (node (lf 14832345229) (lf 1044909887320743944) (lf 14832345229) (lf 14832345229)) (node (lf 135804250415315) (lf 9003074034455920082956) (lf 135804250415315) (lf 135804250415315)) (node (lf 14020102025499227619436) (lf 9002984000946279481426) (lf 14020102025499227619436) (lf 14020102025499227619436)) (lf 1135014320695902262))) (node (node (node (lf 2483134469) (lf 83570400264216) (lf 2483134469) (lf 2483134469)) (node (lf 1958055) (lf 945864779774967878) (lf 1958055) (lf 1958055)) (node (lf 1990891) (lf 9002776810074652622884) (lf 1990891) (lf 1990891)) (lf 3195179)) (node (node (lf 9887652990688889487364) (lf 1116991671687872552) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11585104751532957843482) (lf 9002749773083725561864) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16846250187) (lf 9003056034351061729318) (lf 16846250187) (lf 16846250187)) (lf 3162467)) (node (node (lf 14429905047) (lf 1135006070466052148) (lf 14429905047) (lf 14429905047)) (node (lf 1810629) (lf 7231862344203410636812) (lf 1810629) (lf 1810629)) (node (lf 8121147479) (lf 1098989367538040888) (lf 8121147479) (lf 8121147479)) (lf 107212853051420)) (node (node (lf 2214830097) (lf 1044912086343999500) (lf 2214830097) (lf 2214830097)) (node (lf 66526426882073) (lf 7748380189865518874644) (lf 66526426882073) (lf 66526426882073)) (lf 1056863) (lf 83568118398992))) (node (node (node (lf 1105927) (lf 1134990677303263256) (lf 1105927) (lf 1105927)) (node (lf 8929061901273685835922) (lf 1098993765584724050) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6778560549) (lf 1062939679261130788) (lf 6778560549) (lf 6778560549)) (lf 3522875)) (node (node (lf 5570207763) (lf 7516880936) (lf 5570207763) (lf 5570207763)) (node (lf 2072733) (lf 7305712368694143107080) (lf 2072733) (lf 2072733)) (node (lf 1958119) (lf 8707746001783609655338) (lf 1958119) (lf 1958119)) (lf 3539313)) (node (node (lf 118757524684948) (lf 7516880974) (lf 118757524684948) (lf 118757524684948)) (node (lf 120410953375891) (lf 8560054939110678544396) (lf 120410953375891) (lf 120410953375891)) (node (lf 66528305946681) (lf 7748524331441874059332) (lf 66528305946681) (lf 66528305946681)) (lf 107214866432040)) (node (node (lf 98967120789636) (lf 765702102982148132) (lf 98967120789636) (lf 98967120789636)) (node (lf 138003542139091) (lf 9002812830075578630164) (lf 138003542139091) (lf 138003542139091)) (lf 3219847) (lf 136347495235600))) (node (node (node (lf 22541666230281) (lf 85769423519772) (lf 22541666230281) (lf 22541666230281)) (node (lf 12148056213) (lf 630578718380752904) (lf 12148056213) (lf 12148056213)) (node (lf 16040927463) (lf 8117513238520078680100) (lf 16040927463) (lf 16040927463)) (lf 3539273)) (node (node (lf 46732801155093) (lf 1116991671687872556) (lf 46732801155093) (lf 46732801155093)) (node (lf 5839118407) (lf 8117450172732132589576) (lf 5839118407) (lf 5839118407)) (node (lf 16577896691) (lf 990889780730855474) (lf 16577896691) (lf 16577896691)) (lf 3441021)) (node (node (lf 15944730714125) (lf 9298276023513268551766) (lf 15944730714125) (lf 15944730714125)) (node (lf 64327135158293) (lf 8560172032700990390284) (lf 64327135158293) (lf 64327135158293)) (node (lf 8389615707) (lf 8707908145663846449220) (lf 8389615707) (lf 8389615707)) (lf 13086916652)) (node (node (lf 57727112241189) (lf 1098969576328912934) (lf 57727112241189) (lf 57727112241189)) (node (lf 1567320846287716436) (lf 8560181044298291658772) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 3178773) (lf 5637783568)))) (node (node (node (node (lf 1597575) (lf 83568118530072) (lf 1597575) (lf 1597575)) (node (lf 1053944578863022218) (lf 127550328922168) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 942183) (lf 7969741127546529169444) (lf 942183) (lf 942183)) (lf 3195173)) (node (node (lf 11476787339) (lf 117653515894824) (lf 11476787339) (lf 11476787339)) (node (lf 31339772715033) (lf 8707529810309797806088) (lf 31339772715033) (lf 31339772715033)) (node (lf 16644907236) (lf 1062940778772758566) (lf 16644907236) (lf 16644907236)) (lf 3342681)) (node (node (lf 5838675991) (lf 138546787516460) (lf 5838675991) (lf 5838675991)) (node (lf 12175256455500754599946) (lf 6272559594774731063308) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 112434676557187076642734132) (lf 990899676335603768) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 89620398538776)) (node (node (lf 778273) (lf 738667311078342668) (lf 778273) (lf 778273)) (node (lf 135804250415255) (lf 738671706507608084) (lf 135804250415255) (lf 135804250415255)) (node (lf 14020102025498824900700) (lf 9003056058540317540434) (lf 14020102025498824900700) (lf 14020102025498824900700)) (lf 13087146062))) (node (node (node (lf 4630814725) (lf 810731501447970840) (lf 4630814725) (lf 4630814725)) (node (lf 130853293572238) (lf 1062958370959122502) (lf 130853293572238) (lf 130853293572238)) (node (lf 1990819) (lf 7969795170742057713700) (lf 1990819) (lf 1990819)) (lf 3162419)) (node (node (lf 85771370446980) (lf 963870381587218472) (lf 85771370446980) (lf 85771370446980)) (node (lf 12550758555) (lf 8117315064743311228936) (lf 12550758555) (lf 12550758555)) (node (lf 62129722662957) (lf 882798990016839722) (lf 62129722662957) (lf 62129722662957)) (lf 3342691)) (node (node (lf 48929945329673) (lf 1116991671688364084) (lf 48929945329673) (lf 48929945329673)) (node (lf 1810573) (lf 7969732107153134878732) (lf 1810573) (lf 1810573)) (node (lf 16712130791) (lf 1062964968028782648) (lf 16712130791) (lf 16712130791)) (lf 107212853329948)) (node (node (lf 352291) (lf 747678908379611156) (lf 352291) (lf 352291)) (node (lf 8120901657) (lf 765693304271880212) (lf 8120901657) (lf 8120901657)) (lf 974959) (lf 1134990677302771728))) (node (node (node (lf 4765048839) (lf 85764860084252) (lf 4765048839) (lf 4765048839)) (node (lf 64325255864371) (lf 1098997064119607384) (lf 64325255864371) (lf 64325255864371)) (node (lf 15638241445) (lf 7969876235535350530084) (lf 15638241445) (lf 15638241445)) (lf 3227973)) (node (node (lf 12013707411) (lf 1117010363385823272) (lf 12013707411) (lf 12013707411)) (node (lf 565315) (lf 882780298319167496) (lf 565315) (lf 565315)) (node (lf 13577380161132323242088) (lf 8560235099588448108586) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3252619)) (node (node (lf 6107144219) (lf 1135024762163740750) (lf 6107144219) (lf 6107144219)) (node (lf 1089988771729391762) (lf 9002812825677532119052) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 113643749955258445950812216) (lf 8707755023276515573828) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 117658683621416)) (node (node (lf 1026919682161262724) (lf 945846088077295652) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 120410684874907) (lf 945837291111645204) (lf 120410684874907) (lf 120410684874907)) (lf 3318163) (lf 5637505040))) (node (node (node (lf 83572078723204) (lf 810733702350274588) (lf 83572078723204) (lf 83572078723204)) (node (lf 1098977826827436180) (lf 8117197971152999383048) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16040911047) (lf 8560262117887677497380) (lf 16040911047) (lf 16040911047)) (lf 3260747)) (node (node (lf 83418980840616371656237074) (lf 1116992771199516716) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 126457193447558) (lf 7969885227341442498568) (lf 126457193447558) (lf 126457193447558)) (node (lf 16577880275) (lf 7305793456577180106802) (lf 16577880275) (lf 16577880275)) (lf 3383707)) (node (node (lf 10478164982626875818004) (lf 738665112055087112) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 64327403610181) (lf 8707754992490189996044) (lf 64327403610181) (lf 64327403610181)) (node (lf 16980599019) (lf 8560235114981610897478) (lf 16980599019) (lf 16980599019)) (lf 13087146028)) (node (node (lf 31338833158153) (lf 990885382885965866) (lf 31338833158153) (lf 31338833158153)) (node (lf 1810651) (lf 7969939277134040809492) (lf 1810651) (lf 1810651)) (lf 3375385) (lf 119852807913488))))) (node (node (node (node (node (lf 155655) (lf 136347495825424) (lf 155655) (lf 155655)) (node (lf 10920940896786378440712) (lf 891810589130145842) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1810589) (lf 8707836061681529323540) (lf 1810589) (lf 1810589)) (lf 3375389)) (node (node (lf 10201669764) (lf 963856087936253980) (lf 10201669764) (lf 10201669764)) (node (lf 100617327796375) (lf 6124985639985762959368) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076870068535266164902) (lf 9003001990056021557284) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3457359)) (node (node (lf 99516071190675) (lf 7516831788) (lf 99516071190675) (lf 99516071190675)) (node (lf 7047159879) (lf 8117513223126915891208) (lf 7047159879) (lf 7047159879)) (node (lf 2007157) (lf 9002920932959310135346) (lf 2007157) (lf 2007157)) (lf 13086556176)) (node (node (lf 10537361557) (lf 74773166489608) (lf 10537361557) (lf 10537361557)) (node (lf 64327672045589) (lf 8560262104693537964044) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846119099) (lf 9003002008747719229510) (lf 16846119099) (lf 16846119099)) (lf 1116991671687872547))) (node (node (node (lf 7158066364012550996100) (lf 1116976278524985368) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351104630041640972) (lf 945863680263340100) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1990885) (lf 6567806592340562624548) (lf 1990885) (lf 1990885)) (lf 3162407)) (node (node (lf 7453250302387237781643) (lf 819754091852234792) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 66524279119897) (lf 738665109437841416) (lf 66524279119897) (lf 66524279119897)) (node (lf 7181262891) (lf 9002893904764476096550) (lf 7181262891) (lf 7181262891)) (lf 3178845)) (node (node (lf 10268893319) (lf 963869282075787316) (lf 10268893319) (lf 10268893319)) (node (lf 1053962173196812426) (lf 8117234002149041668108) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1135043461982863588) (lf 990900775847247928) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 878304192119652376)) (node (node (lf 778255) (lf 76972189745164) (lf 778255) (lf 778255)) (node (lf 1108004270019068054) (lf 7969732111551181389844) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16980549869) (lf 9003056061838852423768) (lf 16980549869) (lf 16980549869)) (lf 119859854573658))) (node (node (node (lf 10000375941) (lf 9297978751853001097240) (lf 10000375941) (lf 10000375941)) (node (lf 102816619602099) (lf 1044946171204460618) (lf 102816619602099) (lf 102816619602099)) (node (lf 7047258181) (lf 882795691481956388) (lf 7047258181) (lf 7047258181)) (lf 3522871)) (node (node (lf 10035172900632860393480) (lf 5637783592) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1532085) (lf 7231889363602151653384) (lf 1532085) (lf 1532085)) (node (lf 13429788193594314358828) (lf 990885382684344362) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3285391)) (node (node (lf 84628054252200188107210760) (lf 1116992771199762486) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12322920488879339913230) (lf 747674507715854348) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577781975) (lf 1098997064119550008) (lf 16577781975) (lf 16577781975)) (lf 1116999920441557020)) (node (node (lf 1466531) (lf 909808494965243924) (lf 1466531) (lf 1466531)) (node (lf 16711884953) (lf 801722101290909716) (lf 16711884953) (lf 16711884953)) (lf 2023663) (lf 1134992876326060048))) (node (node (node (lf 11208351879) (lf 1116978477548240924) (lf 11208351879) (lf 11208351879)) (node (lf 64325255864357) (lf 1099005860212703327) (lf 64325255864357) (lf 64325255864357)) (node (lf 16443547813) (lf 7969885242734605287460) (lf 16443547813) (lf 16443547813)) (lf 3211591)) (node (node (lf 14161240211) (lf 138546787516456) (lf 14161240211) (lf 14161240211)) (node (lf 1630403) (lf 990866690986672136) (lf 1630403) (lf 1630403)) (node (lf 1990771) (lf 8707854088174666743850) (lf 1990771) (lf 1990771)) (lf 3506553)) (node (node (lf 14698127515) (lf 1117010363385823316) (lf 14698127515) (lf 14698127515)) (node (lf 64327403610195) (lf 972854491232010252) (lf 64327403610195) (lf 64327403610195)) (node (lf 136905775554777) (lf 8707809066472044118084) (lf 136905775554777) (lf 136905775554777)) (lf 136350381572136)) (node (node (lf 88859811120682653817520134) (lf 1098968476817285156) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1126020867820175514) (lf 1098959680723943444) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3326221) (lf 138546786959376)))) (node (node (node (node (lf 1138821) (lf 702645110390882328) (lf 1138821) (lf 1138821)) (node (lf 10994520700901422022666) (lf 107758515421240) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 778319) (lf 9003001981259928535060) (lf 778319) (lf 778319)) (lf 3490077)) (node (node (lf 5033271307) (lf 1116978477548830748) (lf 5033271307) (lf 5033271307)) (node (lf 135252212596902) (lf 7231790284410349322248) (lf 135252212596902) (lf 135252212596902)) (node (lf 7584161833) (lf 9002812839971183280166) (lf 7584161833) (lf 7584161833)) (lf 3277139)) (node (node (lf 702645114753925252) (lf 7516880940) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 5973254153) (lf 8560280116893024223240) (lf 5973254153) (lf 5973254153)) (node (lf 66528305913909) (lf 9003001997752602951730) (lf 66528305913909) (lf 66528305913909)) (lf 13086916624)) (node (node (lf 10537312397) (lf 945830694914506760) (lf 10537312397) (lf 10537312397)) (node (lf 103367511432038939215151126) (lf 9003001976861882023948) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 70926889558125) (lf 8707908148962381332554) (lf 70926889558125) (lf 70926889558125)) (lf 107214598160438))) (node (node (node (lf 2483101701) (lf 83568118562840) (lf 2483101701) (lf 2483101701)) (node (lf 1400975) (lf 1062957271447494724) (lf 1400975) (lf 1400975)) (node (lf 1990887) (lf 7969759141945038684196) (lf 1990887) (lf 1990887)) (lf 3506473)) (node (node (lf 15944059559941) (lf 963869282075574312) (lf 15944059559941) (lf 15944059559941)) (node (lf 11511308765289616048152) (lf 8117306057544056471560) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 15906726059) (lf 8560262118987189125158) (lf 15906726059) (lf 15906726059)) (lf 3342685)) (node (node (lf 14429642899) (lf 981883680853753908) (lf 14429642899) (lf 14429642899)) (node (lf 1663117) (lf 6125057699778824273932) (lf 1663117) (lf 1663117)) (node (lf 1135041812513980596) (lf 990902974870536248) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 89620666974236)) (node (node (lf 1237135) (lf 945832893937762316) (lf 1237135) (lf 1237135)) (node (lf 5973401685) (lf 9002749779680795328532) (lf 5973401685) (lf 5973401685)) (node (lf 1056891) (lf 9003074085033454960744) (lf 1056891) (lf 1056891)) (lf 83565836697616))) (node (node (node (lf 13221666949) (lf 963853888913047576) (lf 13221666949) (lf 13221666949)) (node (lf 8929061901273753084066) (lf 990907373118521426) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 7315693605) (lf 972867685371543588) (lf 7315693605) (lf 7315693605)) (lf 3391803)) (node (node (lf 1224996691971768328) (lf 138546787237928) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 16980074653) (lf 8707628889501600137224) (lf 16980074653) (lf 16980074653)) (node (lf 1957999) (lf 7305793452179133595690) (lf 1957999) (lf 1957999)) (lf 3457393)) (node (node (lf 119307280490633) (lf 981886980865081402) (lf 119307280490633) (lf 119307280490633)) (node (lf 102158438002440724053245970) (lf 7305676342096147333132) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2039929) (lf 1062977062656868408) (lf 2039929) (lf 2039929)) (lf 98966985670696)) (node (node (lf 88255274378863047984037892) (lf 1044916484390510612) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 50033349713947) (lf 7969795161945964691476) (lf 50033349713947) (lf 50033349713947)) (lf 8658034801) (lf 5637472272))) (node (node (node (lf 13356032135) (lf 85767544471580) (lf 13356032135) (lf 13356032135)) (node (lf 12148170901) (lf 6124949611188743929864) (lf 12148170901) (lf 12148170901)) (node (lf 7047274567) (lf 9002902910864219226148) (lf 7047274567) (lf 7047274567)) (lf 3342663)) (node (node (lf 15944596496389) (lf 98961684070444) (lf 15944596496389) (lf 15944596496389)) (node (lf 11953940565910645915652) (lf 7305793433487435923464) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7986896947) (lf 9003074050948594499626) (lf 7986896947) (lf 7986896947)) (lf 3375485)) (node (node (lf 14698373275) (lf 138546787516500) (lf 14698373275) (lf 14698373275)) (node (lf 51132995624981) (lf 1098955282677432332) (lf 51132995624981) (lf 51132995624981)) (node (lf 136905708437720) (lf 9002983993249698086980) (lf 136905708437720) (lf 136905708437720)) (lf 107214463729708)) (node (node (lf 1035927981061849222) (lf 990883183862710310) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 51133398294557) (lf 8117450179329202356244) (lf 51133398294557) (lf 51133398294557)) (lf 3457297) (lf 1116991671687872528)))) (node (node (node (node (lf 1138823) (lf 810731499300388888) (lf 1138823) (lf 1138823)) (node (lf 10994736881380117200906) (lf 118753631862840) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 876645) (lf 6272640672762163413028) (lf 876645) (lf 876645)) (lf 3490079)) (node (node (lf 10403029131) (lf 102258474057768) (lf 10403029131) (lf 10403029131)) (node (lf 31339772813353) (lf 7969660047360073564168) (lf 31339772813353) (lf 31339772813353)) (node (lf 15638249700) (lf 972868784883171366) (lf 15638249700) (lf 15638249700)) (lf 3408215)) (node (node (lf 810733705035423876) (lf 1117010363385823276) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 1477237858288304136) (lf 9003056017858387312648) (lf 1477237858288304136) (lf 1477237858288304136)) (node (lf 112434676557187077582258228) (lf 909834881834975288) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (lf 136352529055760)) (node (node (lf 990878240020267148) (lf 1062924286098661384) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 119311441748119) (lf 6125057704176870785044) (lf 119311441748119) (lf 119311441748119)) (node (lf 14020102025499227619420) (lf 8560280157574954451026) (lf 14020102025499227619420) (lf 14020102025499227619420)) (lf 107214866595898))) (node (node (node (lf 4630618117) (lf 1116976278525018136) (lf 4630618117) (lf 4630618117)) (node (lf 1958031) (lf 972886377539240006) (lf 1958031) (lf 1958031)) (node (lf 1925315) (lf 801730897383931940) (lf 1925315) (lf 1925315)) (lf 3309867)) (node (node (lf 9887652997285959254020) (lf 1135006070465789992) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12550824107) (lf 747672308692598792) (lf 12550824107) (lf 12550824107)) (node (lf 16846250155) (lf 9003074048749571244070) (lf 16846250155) (lf 16846250155)) (lf 3228003)) (node (node (lf 7896026202252887867526) (lf 9150548929844295155764) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1941701) (lf 7305649320498383061004) (lf 1941701) (lf 1941701)) (node (lf 8121147447) (lf 972892974139195448) (lf 8121147447) (lf 8121147447)) (lf 878300893853155356)) (node (node (lf 2214797329) (lf 1062926485121916940) (lf 2214797329) (lf 2214797329)) (node (lf 8120901717) (lf 8560036929110215540756) (lf 8120901717) (lf 8120901717)) (lf 1007735) (lf 83568521052176))) (node (node (node (lf 2617319431) (lf 9150548914451132366872) (lf 2617319431) (lf 2617319431)) (node (lf 1482805) (lf 990910671653404760) (lf 1482805) (lf 1482805)) (node (lf 15906709733) (lf 1098968476816965668) (lf 15906709733) (lf 15906709733)) (lf 3350935)) (node (node (lf 5570453523) (lf 136347495596072) (lf 5570453523) (lf 5570453523)) (node (lf 138550948823196) (lf 8560090965708674318344) (lf 138550948823196) (lf 138550948823196)) (node (lf 62129856946281) (lf 9002893906963499352106) (lf 62129856946281) (lf 62129856946281)) (lf 3178869)) (node (node (lf 118757524684936) (lf 136347495596110) (lf 118757524684936) (lf 118757524684936)) (node (lf 133605361344659) (lf 9002776796880513089548) (lf 133605361344659) (lf 133605361344659)) (node (lf 66527500640313) (lf 7969885260326791331908) (lf 66527500640313) (lf 66527500640313)) (lf 10939383848)) (node (node (lf 125356406513826) (lf 882795693293994020) (lf 125356406513826) (lf 125356406513826)) (node (lf 121510733439131) (lf 882786895388934164) (lf 121510733439131) (lf 121510733439131)) (lf 3252619) (lf 98959536521232))) (node (node (node (lf 1677860873) (lf 1116978477548273692) (lf 1677860873) (lf 1677860873)) (node (lf 16443154597) (lf 7231754255613330292744) (lf 16443154597) (lf 16443154597)) (node (lf 16577798375) (lf 8560235096289913225252) (lf 16577798375) (lf 16577798375)) (lf 3162443)) (node (node (lf 46732801187861) (lf 1135006070465789996) (lf 46732801187861) (lf 46732801187861)) (node (lf 98531217821735768159698950) (lf 8560172030501967134728) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16846332147) (lf 1044932977064607794) (lf 16846332147) (lf 16846332147)) (lf 3473789)) (node (node (lf 18143888187405) (lf 1135043453861691504) (lf 18143888187405) (lf 18143888187405)) (node (lf 51133264076869) (lf 8707745985290935238668) (lf 51133264076869) (lf 51133264076869)) (node (lf 8389615675) (lf 9003056050843736145988) (lf 8389615675) (lf 8389615675)) (lf 119859854393388)) (node (node (lf 31338833174537) (lf 93462716678186) (lf 31338833174537) (lf 31338833174537)) (node (lf 1567303803656110108) (lf 9002902902068126203924) (lf 1567303803656110108) (lf 1567303803656110108)) (lf 3277077) (lf 117653516173328)))) (node (node (node (node (lf 1204363) (lf 83568521183256) (lf 1204363) (lf 1204363)) (node (lf 24741897609229) (lf 129749620613176) (lf 24741897609229) (lf 24741897609229)) (node (lf 942187) (lf 8117315080136474017828) (lf 942187) (lf 942187)) (lf 3227941)) (node (node (lf 13624270987) (lf 119852807585832) (lf 13624270987) (lf 13624270987)) (node (lf 66524279136297) (lf 9002677715489687502856) (lf 66524279136297) (lf 66524279136297)) (node (lf 1925227) (lf 1098969576328593446) (lf 1925227) (lf 1925227)) (lf 3359067)) (node (node (lf 5838659603) (lf 1135043453861691436) (lf 5838659603) (lf 5838659603)) (node (lf 12175328513094792527882) (lf 666609714423037964) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 139104933028083) (lf 1044942872669356088) (lf 139104933028083) (lf 139104933028083)) (lf 107212584583192)) (node (node (lf 221207) (lf 747674510333100044) (lf 221207) (lf 221207)) (node (lf 135804116164807) (lf 7231862348601457147924) (lf 135804116164807) (lf 135804116164807)) (node (lf 139105067245805) (lf 9003074072938827055186) (lf 139105067245805) (lf 139105067245805)) (lf 138551552344142))) (node (node (node (lf 9463472261) (lf 810731503327019032) (lf 9463472261) (lf 9463472261)) (node (lf 1466419) (lf 1098987168514957382) (lf 1466419) (lf 1466419)) (node (lf 8929278100447367282850) (lf 8117369123332002562084) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3309875)) (node (node (lf 1171471) (lf 100063074762792) (lf 1171471) (lf 1171471)) (node (lf 16845856939) (lf 8560036922513145774088) (lf 16845856939) (lf 16845856939)) (node (lf 68727060930605) (lf 891806189405798442) (lf 68727060930605) (lf 68727060930605)) (lf 3178861)) (node (node (lf 48932092846101) (lf 1135006070466281524) (lf 48932092846101) (lf 48932092846101)) (node (lf 1941645) (lf 8117306059743079727116) (lf 1941645) (lf 1941645)) (node (lf 16712130775) (lf 1098993765584617528) (lf 16712130775) (lf 16712130775)) (lf 107212853379100)) (node (node (lf 417827) (lf 801722103908155412) (lf 417827) (lf 417827)) (node (lf 12691900403601495457816) (lf 7969759133148945661972) (lf 12691900403601495457816) (lf 12691900403601495457816)) (lf 909407) (lf 85764859985936))) (node (node (node (lf 9597689991) (lf 810733698323644444) (lf 9597689991) (lf 9597689991)) (node (lf 29140480991253) (lf 1044956066809110620) (lf 29140480991253) (lf 29140480991253)) (node (lf 16443613413) (lf 8117450188125295378468) (lf 16443613413) (lf 16443613413)) (lf 3260741)) (node (node (lf 14161191059) (lf 1135024762163740712) (lf 14161191059) (lf 14161191059)) (node (lf 581699) (lf 891787497708126216) (lf 581699) (lf 581699)) (node (lf 1657386792662171752) (lf 8707809052178392956970) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3375481)) (node (node (lf 6107389979) (lf 119854284357710) (lf 6107389979) (lf 6107389979)) (node (lf 1089990970752647314) (lf 882782497342423052) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 113643491687329514818043960) (lf 9002902928456405270596) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (lf 117660831105064)) (node (node (lf 1368103) (lf 972867685841567780) (lf 1368103) (lf 1368103)) (node (lf 138003407855771) (lf 972858889278521364) (lf 138003407855771) (lf 138003407855771)) (lf 3326211) (lf 117653515894800))) (node (node (node (lf 83572078723204) (lf 9150395794262824747036) (lf 83572078723204) (lf 83572078723204)) (node (lf 1499191) (lf 8559919828922833928200) (lf 1499191) (lf 1499191)) (node (lf 16040911015) (lf 8707836070477622345764) (lf 16040911015) (lf 16040911015)) (lf 3293515)) (node (node (lf 83418980840614172431630340) (lf 102259816349740) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1035945575395639430) (lf 8117459179931387346952) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577880243) (lf 8560172053591711318066) (lf 16577880243) (lf 16577880243)) (lf 3408255)) (node (node (lf 10478164982626875817996) (lf 747672311309844488) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 48933972254741) (lf 9002902897670079692812) (lf 48933972254741) (lf 48933972254741)) (node (lf 16980599003) (lf 8560262136579375169606) (lf 16980599003) (lf 16980599003)) (lf 138551552344108)) (node (node (lf 57728185999397) (lf 1044928579018416170) (lf 57728185999397) (lf 57728185999397)) (node (lf 16980353243) (lf 8117513229723985657876) (lf 16980353243) (lf 16980353243)) (lf 3424537) (lf 7516880912))))))
set_option maxRecDepth 524288 in
private def p25001 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6e422c8d4708ae3514220842b084a36c40e882211c1238920e7c33115ca382c2308d45059a11846a2833115ca175c64b805708e2388462782010372387c70481cf0c36174c31381e4859b0cc457285d7192e015c23884891c42313c10081b91c5215cc70f8e1b1a5a351c220842b084e36c430d85d30c4e1ad40f385d904fe13b47248cf304a2095416688a30a1222922ebc33115ca388462782011c3e110471384611a8a388c6d8861f0bae1b0470d8d2d1c52351c7238dde9c4708841168cc49c430cc457284691c15387e018802f1c5a346a70dce1f0652346a709ce330c3d17de1c4838306e22f7c6a08d3701be17da705c3111a35381e1008db08ccf164426245f78852109c1b88e12866317dc6a284611a36384419845f7866217dc62784691c4118ce214842305f917de25d83311c5212240e4846b1c0e122425d8e29039211ac1988e091a8e1104696809b16ce00d42fb86330ba6186c70d8e4b04c233ca2fbc3311a5a029466284a51c1206e404482128bb30b842518420866338a46a38667085610a471e8c4f1c8217dc68d8045004e39247058bdf007211846a281b9088239147118cc5094a08840e9861b0c42174c2ec86330db2084c715809306623502724c4eb09da34dc0748cf29c8b38f46278e0b17be00e47148d470cce39040dc844103a218842ec86d90bee346c2308d451c8a38ae2c883870a35382e7268cc51c1638a46a386671c7a313c720842b085217dc68d8045004e037467981b909da11042308d451c56186c2e980df1a6e39241b68d410d6a0b8c238842109460cc61988d2c9c9b38f462781b91c52351c333842b085239042fb8d1b008a009c06e8cf309da034422084611a8a38ac30d85d30c7a090c13f80df1a6e1ad41718423094a108423881ef192d38c62158425044238c2715ce4b1c562d9a725c1b9006a08940e94e498c42176436c851b1c8f1644722c3351a81390e25184c09c8310ac214826b04c22f7c679804101ba009a2fbce3d189e00f416e81b91c52351c22085f7007e01045b38bdf04d637ec33085dd0c4637d40e8821f1c4633122fbce3d189e00f40dc86671c52351c220842b0852009c71f865f0cc217642ee85f70c46390c6628e2303a209ac7204e43807a390c068821f16ce38ac5ef80bd04d60e240b981009c8706e40e98df51c8309845ef80dd19e538fe16e8dfb05de2f7c1b880df1a6d38f6333842b0852010c01381d500fa041c6dd81549c6308746624e2b831e02f2333c42b001a38ac71884691a3600ec3338bde9c6338ac62780351c622d9a71dc0bd1c7306140d84e3780c2017c15e81b09c6b1974719c6dd0d8138ae7158063192e073c68d806506063492718c06100be003405e8e2f831606c20e7c1bb1c52351c220842b084a11a42308c4f1a8a07d40e781d1044238961308e25198938ae0328d250606346c7158e2d88d2313a715c0651a4a11bc0318c970c36174c3138055037607d40f24e0d9c1a18ca714c4651c4f387c68d4e25843a0adc6794e2383ea382a710ce111a35387e214842306060c446928ae500ca0bf270ec5d90db2146a70dc45b1a8606e4220842b0852109c6fa8db103a62f7c10081f504ae013c06e8ae5192e094c1288063050e0ae401380c3036138666278225097600d46a381b9088210ac21382dd05da11ac70d8e191bea074c6798bdf04ae037412982b1056e331404684a5042a18cc2e9865b0d7e0bbc28884c49c370b742208429084e186c31185d30bba19dc33082ef1bf60e0c1b88bdf1a8234dc06f835f07960f4c696808f09460c8270cc1bf0882117422c8c4f1a8e089413081d29c2f152c09a82909c2b025c6ff4e119c2234941828e0315c9384e69b83d306bd38462118023002e0bf2707c6771c1b1bac32d4e0b845a325a704c221044a331404c8b669c0f11846a284a305c211a462784651a8e110421380890046007c19c8b67044a0cd46a085911bbe1afc2e9867706420f2c1e6835f1a6d38160bc80b69c07005c00780809c0319dc375861a9bff005c007809500fe37f60a481b09bf7114401d838905dd37e6281858704a537de1ba80d5020137d6229826b03a537ce2a58135074d37c617184eb01aa0d426f7c1011bdb188436385f69bd719dc37585e09bd315942e44de7823a14d40a38de58ac21b9e30186b30dcd378e2bf83e4822f11740eb4111822e00440884087813202f2042c087001a02126f0c493098f15a42e444c3898e105c2614ddf8946131206dc0db01b206c26eec63d0dd61b5a6dbc1c704e636da6edc12902a119b6358866c9bb3170427186fb1baf1bf43644dd58dd619da332c5d30cc9374e37586329ba304ac0d84dcf8382199a347c5d90d1d199e13a81d48bab17543334dcd8cf61b743464dcb88ba07626e4c6350c6d371e2628dc58cee1bac35f4dc38382075233fc0dd022918d62ee867e8c5318a4376863483b307040ec4dc185ca0bc26dfc6eb0c4d07760e081dc9b7b037c08a45ef8da217ba099c12f0266009a098c131025a009a6ddc127024a009a6dcc16707c914c603781ee8a5714c4213852a86c736e41b183771a3136e668d836b1a6d36de06e84fb04a136d61c1836b1a7d36ce1818311061a2bf26d8c1b9039d01ae033806b036100ae6d88db3005600bc58d4db39b622a1401a8a6a9b6300b4019803914d9) (q (ReplayFast.packedGroup 6 0x2ed46b746d9889638aa333c44b0ccd057e205815e8c4f070c31346d185ba3902359c2251c451ac601d8e368d13129c70c4659807237d2166c1b90599142601d8508869f00fc04041cd83720732108c1bd042108560de8214842f06f410b4213837a084a191c2e106450a1616d828483cf06ec0f341e5837607920f4c1bb03d10c7e170831e83a306e40e841d38372074a122c1bf04890bbe16e82ee85ef0b8c1a742df85be0bda1a5c2e306950d4e1718352869b0b8c1a646158cb2185232ac6590ca9191e32c86468c63196431846058cb218122f9c6590be506a635981a88c1f1acc30746738d661a222f8c6b30be1195e35986728c071acc301400b8cae002a312c6570c49179e32b85e68c83195c32045db8d62176a356c6b10d59179635885e48d231ac434846cf8da21b3a343c6d10d0d18b6368862c8d331b9434c46718dca19c2363c6f30de11a8637986a08c9f1bcc327463b8de618ea35cc6fd0d71177e37e85de8d3f1bf434f46958dfa1a52341c6fd0d05193637e864c8c871bf432146bd8d8e1b62355c6c70d55192e363864a8d531b74354467b8dba19ea2f1c6dd0bc5192637686488d6b1bac35a45d18dd61742345c6eb0d15170638085c08d771bfc2e046b98df61702210c6b908411ade35b84208d6b1ad421046198d7a108230bc6bb084106a630b81a88c2b18640d446138c2a06a22efc6130351002e2ef800a8bb7176c00545d18ba2002a159c2d905650ad616c82b487a3102c1e8438f881a0e3a1c8c40d07210d1e2078346863b0b8418e432185c20c8218dc2e106350d46171835085e30b941784e6183863982738c1c51ce139a61758e6883ab07040ea4e45894e39126ebc5051bad37ee16e8dfa9c97113c725463380ca18ca6fcc1c71bf1045e0e081169d1f116c6e041d78382075a193c2e9064d0d66175835883df070c0f7421d838a0872126c1c7049909460e3825086c30bac1b0435b85d60d6a12ac1c704a9093e0e3824e84a7071c12942ff85ce0bfa17ec2e705f90be617382f885f70b9c17d435f85d60d7a6b0c2e71ac13a3623185dc9caf071472b4e1188ce3842028c1c100a1175e0e385d69c3f034c1218e1f02013a2e0c981108bff1b942ff4e89830e06c2315c6e50c551916372864480cf019c0d84e878a323a1633086da995b0e244994bb3976632b2741c5f90db53a06241847b0ad908ee2e4823b03613586037848505fd328e06280c3004d2ff600a842903b12fb62a0812905212ed65da836707020df45f54bb5976a0dd41b88bec976b2ff41c48d6086bb0bac1ae4bb397662ed41c48ca297670dd41b88bb29cff056c0be4d6386ea358a73ec38906ea3592308c457093115e632c861082bf057c2bc834907a1397672e8c5b173e0dbc62f42f1808a0bc273dc12905191b8e37286e2892b11ec24a4e79808201f273bc46303b138b62348e2c9adf2fcc6b783691ad139d66078d7306e6366a739c5c30b590d76282835c995b2ee46568373194d0d76074835c9ce30ba425c843e9cdf011c0434e6d83560542735c4a5011a108410986bd0c73195c31c4e6981be0d7a733c015003a01f2732c47f1cc1398e00c807c9cc3018c0f7447f890611fc2e44243837e090a72fc2eb01be0d7272ece5d174a0dac5d44e5d870a0dcc63a4e5b85d60d72041c041029e020a72cc2e708f20bf272bc4b9014a087272ac5cb0a1a165a107c1bd011a083a729c4d509a610fa728c1bd011a08526b5ce511ad60c2c6ab4e0d84463832728c311060a35fa409c8130f7602c441b4e4f9c9e050409e8b1e9c9f2d9c09d8b248bc3374c2f04e4d8b8615c2724c12b074d391e01b8e409c8b06f404982149c8311341774e0d889a129416e81bd011a00dc10a8e0d05dd1986358866083b706ac0ab405188d201440ed45f98d6217e20eac04903a938fe15485189c7b16a42954e3785ba05e46fd85091c63198c2fdc6570bf538b602881d8960f2c1c589837115e938a6714838706de2c22714cb0706ea2c4a713c42d085e1622298c4850a61189e22b847b0c4d389637886f30d9538460e0827b1c21388e22784a5037a023472582131c43374c30d4e1f8c7a17d270dc6270b91386604982128c7b1bac31e4e11809a076a705ce0b03fa07dc60d4e0b992207cc6234e099c12114c2278d789c13318c2258c649baf03a41b0428385b60a0a304c6f30c111b0609581568cef375c34146278afa15ec21f4531838614c22fbc45d0bbb01240ec45d98b0e17222ebc50501d209422e9c4f5087e14f4296450984c60e240698100859b11240e841cf8882073c6a1845d08b6313c68d81b9007a174c166850903a50b360e78d4308ba313c22b8d4508b2116c68d85d3059a38645b3842b085208847048e231c62331464b82bd03e608bc572803f1c6e06c46dd807c8ba7073c6a184591a8e188c2ee86610bae33cc27685090c36174c33b863d08b6346c22e84571a8a0b74627803d037211042158429084e10941778e3f1c220dc42fb8d371a5a0d7c25183cb064200240498245198a0ac410e45d7839e350c22d8d1b08ba116422b8d451c322d9c16e8c4f007a351c2208dfb17be09bc023818f1c7e0452284c1cf1a86116c68d845d08b2115c6a28e1916ce313c6a3825704d609845ef8cf301ba0cc6023818f02290b360e78d4308b6346c22e8c4f007a) (ReplayFast.packedGroup 6 0x3b5e2a58ed69e9b00f40e94dc7811e128c6e3831e9e9700d40178a76893b09cc24e4f499c760bba156c0d705593d1e23c82f8855b13cc1a8409185020ab202dc6bd0d85002e0dd809100b6002a7a2c5a91e7d3d0e2128f41886a149a79fc2790a553cf66df81e4898312942604f3b80ca020a79cc0111cc53cde1128db09e6b12943334f33879a0c82709ce1309813cc600684231b813cbe03180829e5b18dc2f28f049e5713e472d4f2984ce0742373c00d03b1051637381449e4f1af428c4529886a14a2792c00d0032044a791c5a70a5d3c8604680b49e3f00bc13082cc9e3b129435a46918d22188a78dc44f03a6384c6ef4f1988b2125a78bc08f1e2b188c2f280b69e270e4c788c06505fd3c3e04984a706413c3604780b68a2b188435e85149e1713e4293449988b215ac293842f09313c26074850504a938fe0278e8e8bc7178c05a46c98d92138a36bc46703b118fe27680d31e12090c31f863d0bf21b5c71f80fe9e130a7414f80ff1d061462783c4fb049d3c1604680b68bc7178c30f4f03807203fc6f681d09e030e4c72f4eff87263bf623c82fe9df7037c0894ef98d7a188277bc4270022077277ac46505e13bce27685189de3116c1784eef89f239a2776c9231b6113fe28184fe9dd715dc2cc4ee98a6a0ec42ac41538256054a773c16f0b0e0f92772c15b0aee0aca14ac549052918663128618849304c4013824905213b8e26884e09dc32bac09e8be49dbf0a8408d853705093b7676e8d4f0aaa36ba76ec5510aae354a76dc48b11d13b6625f859c9daf04d41d54ed581ce038c0d84ed3891e0c524a7c5770aea253a0b2c16503613a8603b8ea0893b13ec296449b8936108c24e4ed1807e02f2764cec902d60932767c077028d3b262eb8ec9049d3b3625b821c9d9715d42cc4eb99d7205f26fcc2531bf214141f24ec98a060f92763c5c31bf20a42762c12d05193b0e00280b685b3048c16c4ec181ba0932323c1350751170609583a885b3103416c853904820a0c32385c09d7f0bac17483e29d7b17340da84bf126f02c46fa4685926e1a1254bca97019939060668e4102f93aee2bc817e9d73183c32946f982b615dc37c817e8bb7015c23885da9d6f011c05e4eb58bce198a759c0410c2e009a03ec61700f93ac624082fe9d5f04a40aa4ead829e0442755c425086a14b2754c46703ad3a9e23181dc9d4b11642964ea382c2058c0134ea18236051a33ac5f30ce93a7e27c8e5e9d3b123c03c84bd1bce033a74dc1b1050e08f274cc48f00f2399270cc5430b9113fe27f85c896a301340ee4a7d806e02da15ac15b0aee0ad24a0c4651b8124f60848105004d24de34c839092670f0c360492980ee0332491c6250cc523d60d78150916b161c1f446f98b3215e62bc86f890ff2d441128ce2908305fc3f7ce4101951e2609482928f0f118c0eb417b82ce0f9a076c17b05aa03b2380c44f044a392c2d9ce13098903b643f88b5127a05ec07682cb11ea248c0ad87ef091e1c0403c85e90be216cc32686d30b5e0ad411084bc82f724f445a89410f0e173420384130fde24a447a807909a2123c25f8e1909b606dc36988410ce60f0c0bd89368f0f21fc45a893d128223d425f848f097a1b4c2f887018fde06d403c8a7c8b6706d453e89290be2134436984e289cb05bc2c383e689bf03cc0be44bd89ca16cc26f40ed92660b54076422b88b21262113c15b02fd03b643f80ed126622d43f781b5080a104c1e18079126e29f42f4868302f508362bf83e682f724a449e80c101df134417a834681db21fc49988b510821c041f587ef00ea06cc3c4878708260eb453e85ed0bd619c431586090c760b2c47a89230162089c115815b041a05ec07780f301da24f424784bd062a0c5c10282ef00ba174432d4e97808638aa499c93307d6250445a84131d320f0c49b893d0fde24a42e6848f1d2d3a6645a884100f61fbc0db88f51c33386449e8929091e12fc0608e9309c93a5e26880c105ea138c33b8346962705340d8493b85ea0c52499c93b0fde2c4c74b86fb12653a5e0c58e95807e388e30b8080926724ec3f78b131c463a541e1814f0a5624cc20881971752321c0b3816106ea0d6c63a4e959cd624ea589c8b500f22c4c49d4e23916a210403d893b010a2c4e711805103ae370c233804d162639ae20384129277250443f8e6b12753a460ae857506920f4253ec0cd018224a249dce91116a21fc3f7807911ea02c449d852b126629f40a786fb10fe1fbc47a80b108222ea459f8c8707120ce462f4a7d88222abc0ea8a7c927702c40da8413019e17ac304817f02ba24ea749cde701993a4643f89411cd61c02656c0c109a20bd40668347152f1a0c2f44701952e021445a884100f61c0402881d71b86119c0268b1388222bd45898cad15312a5e45a884100f621fc088893301e60ee40428a969cd70fcc4994e6188f63982318c6310da939960668de709c539062f7860c9c771a3c32f4e37835e055a31cc6390c3138ae22e81dc8c2f017c03081b08bb7176c30b4e23880e2aba70cc5cd127937d606584e11bcf17cc36a493b87fa24ea6b7c01700f91c06420887f116a044449980f3150a01d43f746ff88ae125237ec0c101991bee0218dc28de703a428282528de3003400c81148ddb011c71d46eb837a39aa372c1c31cc90ed61da8de68dbb))) (q (ReplayFast.packedGroup 6 0xee4488505d877a0edc418505b81ea143c0a24723838e0bac282843e8e431c84391843ea0b319cc0774c3d84c630f248bc91707620ebc4884917921a0edc48b4d7f9136228c80785b1076e35fa82bcc6b060a318282ac44f1b611a1606086848b63122c24888a08ac721a4415883101ee20322afc5630b62157a829c167032d41462858596a09f143c28688d8a09b03d4430468582461a12825c50b0a1a20f20bec5970af205f2824c51101d9411e17a8c6a9fff143428588ac8d0b0bd429c86849f8b32a4652431789220c5a2aec46908ce35e20a2c1450ab93f0e6208c3b061606621c7c123071d3e467e18f9110f93f0e07880f312613e4607a888890d33e447ff88689f2303c407988ee98833f0c7e28c41191506660cc8f90a08b0b1c12a827c9883098c1358c40a0870b2c16982528d0b1a141a35041877a0ee44b646578cae24ea26dc5cf09b540fe1f383e102d6396a370c6c70dc13f167e18baa98773f1461d503d87fe0f9a6b5c1a3068d2bce6b58af2a0770c441858c58a07300f4177503781b604da81ac53705421582819c0e5036140c62c686b8a05f11cc16f416982de05a41af502d826a0a4a815c3c10ae1408601e81d09e7b3cf430d46578cae1b4a6c4cb151aea0c146c44f6388e63d8a7afc0e52041380676a835e9b03057475d8eca9abb36046ae83091ad93606182830f1b0106660e48f5f153e097c56d41839c020c820c0c1810332060a814c26b07123dfa7a7c2711e9d409e1d883b7109d3a861318b98987731bc5d08263187518a604b86288807100c2d642c582de0b126f2c5371bca3a827c8cf5f156936ce2868f9095e72c2c6d98af2960b2c1458b830315f540960b7816705ad408e036839b05fd408615c8252a03f2fc47e38c12a03b172c286855c9ef300347bc501b854e224a314c18b0179079631481e4a03316444895015a02a4064554830115554066184830f18b135be0078d6ea02f0f0c2e05015955a31741828c66a01f403c44c5013805a2aa2808c2bd0439403e17a889ca01b0a841548894a0170bd41c8500981ba0942803c30b06223572802c5531b51400e47789130a1a2442800c01f01790d8676a83609fff03d44374ffd80ca396226dc4db0ac23fee37186cc9ff31444287891e9fef019417e4ff589da034c1224ff38202002405b4ff181a6090a7acc0351eb118fe134863e8dd7088c3754ed98b9a3b62750c1b71d413fbe0728fc09eff11547bf4fa188923e8279bc0351e6d3eb601c8fac9f4f117c7d34f6183723d827f6c03705dd3a461f78e909fc7088c7f14e07805e381a7a5c03d1e953fae1e184129c8f0b747234689837a1a227f4c0431b953f9e6128b970712306a7f2c455070a3dfa1e8c37507a13f8e0468fe1894a084a7efc04d03263f7613a81149fb7036c08a4fd98082053c0894f9b888e00f47cd46478a96191a7ebc4590ad612527eac47508ee1722048c1f104b20242141c53705053f4e132826915693f46218842909253f3e03682fa9f9b06ac0cb44b189620c9a7e5c47d05f93f2603481b09f8f0e0c1c48c0a9f8b3f14130825f17ed3f165e5826b1a093f0e7e18d1104d62f427e1c26104be304a654c311060a32a2033c47f03de049c0334fc189fe094a7dfc6a90d193ef61a483ef17fd138625f85cd09c13eee06084d1068d3ee627d85269eff00f47bf4fb7813208727dac5c50b591fbe06087ef044d0f4601c826b07a1090e27682429bdf00e46f781d09f6709944494e6f831e39ba7d8c46704ee075a7d7c45f095e3e9a7d6c26503a13eae01f8f5d80c60202710c3cd1eba3cca32cc1b90cb23884344466d8cda188a7d4c27700a13e9e2d384cc9f4b063c75b4f65808607620dfc63d037e1ad4122849f1ec93e8e0c781109f4308040e84f9f9df207427cec0dd04e60cc27cdc1ff03a13e6612b83309e3f080478f4f2388be3c8a7cbc467009209dc0ee4f1d837a110c78e4f9584ea07527c9c2dd07063cd471a8e469f23143c4b74f7588be169c7ba4f8f81ba043275ac2ef1d6a02da720c1b51c81398e0208e6302253e36238805703f60792703c4491c0d3e2e2248db09f1301040404dcf809a373a7c3c88b016220027a6c4af04393b7e02182d11b853a0e0a780848d4b037412946a3895e133232ac449006a074a30ac3cd0559146627d80dd04e6094a284c4551e9913c67828eb50da10f462758e831bed002e27685fb08a20b74131850901a6146c28c81b302ba13c4122824307e20f4408d86a30d4a191432a86151dbe002c15a43b585520ed2000c4a30d1a1a3c33d865f064200043684f8588ca3e0e0278dc09f03387432f4f7f85de248c7a64f3584463cd27bec43506c13d467a886628973029425c83269ef713ec1294f79802e02f2776c03d1dda0bba7bbc0dd02253a0e741851a9eeb13ec2974f7381be0d826ebc2eb1bad3dc60218e769edf09ac0e84b5188c62d427b6c4631ed709d45a84f6980ca0bea278c4f10aee09127b3ced51cb53d96158821c9ec701740f24f33811e3cca7b0c2250cb12b3e10f8ace9ebf3d7c130826315093d7e545826b15493d7620f83509eb70adc72b4f599bde392a7abc2b704393d562bf83e09ea7023c05a4f4f856e094a18fc08f09460c7a728c4a50446394217bc0ff0a320bdc09c8f4e8d271a4c7a8c5fb01fd3d3e1c5854f0791) (q (ReplayFast.packedGroup 6 0x30e3f5840702e6104c16882d5075a0f1c1e1849b0a5643f416480c3032e3f340a8816702c605847b48edf1bda253c16c83d1119e23a488388de87a30f44076891f12c625dc4ba81cb091e411a1e8c939054a12446a88be318a60f4469d42d99ed206b4295849b05b2196411a80631fde02044b0804511ba440232cc23d0b8e12c4149824d12c2237432c8337220125860768c4112c230ea32cc65911bb124462042d99ed206b429588dd05b1253e72b821d095e1094178834491bb3da4295849b046a018c7f7808111ba011487a897318810b6624d823d0b8e133c149824d11ba43d484385cb118a22fc46d894f05360b6246ec0ed11ba30ea843d08721e90426009801b0101030e24d8105029604240a781871b8606c40618233045e328c8798aa1087210ac3b587630e96133487f505b8916416c5ff4659892219648818b9319da1acc64551078722239a880c4912206437c88050f5915e22ac1c888b292e7122c87688e721ea238246ec8dd05ea23324b0c48f12e60bd44b0510580d20bea49cc92b12720e4449f51038a161434880c931124a0e444964bff8b9e2ffa6cdc3ed0692366a87fc4bf159e18b4551848b061603b46c6826718d943f617482e5086e10a42668344872313442e7848b09c61b343698699072137b61ad83591daa140427e82370b9103e66f680f8a1f335c41b78d64872319cc1c84f4188be3d0426650f789f20d6282cd0590da5437e86f8d76a0cf10cc83347eb880e1fac2095093884610b4266507b839612341528c528fd70f1c24d83c3075a02e405d840705a20ce419790f321f2063c6e18151035604a484982d50a563f0c07690fd20f60f8c85c90ff21ee43d43f5507b824a0bac83d50ff87c642e487b807921ea22c287ec925124224b449887e921f7134434250f98316388a849c1c7024a04a484950f7916e01e43f850f587da142c73a50f3a0fa358417c8fcf05f610b4034816521e3087411e50ef80ca0202876c8d709162352875c1b501623602081c4ab099903f622a837301aa3c0a001c103000603f2860c479092d42ce24784bc87a3114c1e850a388aa430284dc191216540f625d909aa05b15fc81e455d88c615727d0c02f1f413cde2278f369b1f152c8164ceb844a30a260fc1f903fe307a64fcc9f03ea315a615cc991a9207d46284b9188ea116c24b4b4d969a08941118c2a969b2d341108b348cb336bc6c78c89182233ac32c862d9912428c5c846018c5a1802874c6dd176a0dfc1b28c04a1cf118417850e585de438e1fa90e18d52197286fcd9d06e6304a86ed0dd216f42dc5d750dd86e20e245d24b8982f2040400480b283d301740f4487f90fe2e2226dc48d09b518e625386390d11436e23a90d988ba125a86bcc5304423322419c83307660ee44864ce3844a4052665ca7f03f229ba560cccb162a07e45604ccb840607dc6594c2f999631546178ab29997332c61781f11581332e57581f3193930be0fe81f718452a8e62a8b6d043e332a538caa314e121fe43f8c2f04462cf2551c223044a2a8a5c4cce31712087c63f50d594ea0c445af50d387060bba53cca79060629fa6c5c311060a362a868c491091e25b2584c38306d62c22867cb4103e62d22866c1fd03e6327a865c1f718494326006810ea18f29bc0fa8a7ea18b2d040fd8b2ea18731d45d48375190d31c66388689186942f62288c8a98432f5c5f3837117b92a866108abf15622a840fc8aa6957f42f40ff81f1157d42f685e8ae89843430c10181f703fa3082861cc9b183207ec6294c9b840207cc64d50c1889a111c64450bf8892113c22a8d74a17b07d455b50bba1760e241b98d3ea177348c1ba8d18a17342e45478a9506e22a7a85cd0b907120dcc58450b995f60dd457850b786e631ea85ac4ed0a3542ce0239084a163196c6ea8320a15f13ac28d50ad98b62e7c1ba8c64a15711d4854c457092d429e5728c4f03e6325a852cc971a8607ec5724a7194e2088453650a3843e33aa567ca81159e2aca43fc22110fd42865d3813b189d36ee6dd81569b270d941be8b089acf364c6b68d7906ce359a6c9cd9306ca0df46cf4d939b520dc46c945b3844a16ca845c5052115427e01c8a8ea13b113c0e8509b889a382284ccac504422a9a84bccbd0442311a83dd07b1b7542566a7822518a52ffe24584e297df2ffc1b88bee96f70c145bd509384a210ec6dd42838506067c15950918de63b5a0f3c05d03cd137e1f984dea11f0f0c0aa508d867a104a845c0e906bd0eae6b583aaa05f01748175089807e01fa592cba7006a2c9282ac03520a934966928d430606346a843c48b1881421606f810ea1072eb41318c42a10313ec128502784c22f4a42bc85707660ef41dc896690af409c42983af10ad41fe00f8252a0fb11f417c507b887a396a6b9cd731b560c0c6c350799b0a0c146b85077812e02540d8404b809602f283ac0e5057209326b5c06905f90e4629a82f51ad60e42839c0a1036141c61888a7aa0df007c0874145854205126d1c5531b45416e7fd855e8777047429a83bb054e416a0a2c5cb03660eec079850b028941b607988aca0d70124043506988ea125a833c01b05f9051608d8537028905f61f9817ca0cb12a426650638386071c14750618dde165a75ccee502b63ae282fcbdf08222f82419c831075e20ca82ed05d106e) (ReplayFast.packedGroup 6 0x29cc62683cd189529ce15282a3052e1d1c38d8bed0e711dde6438c3f04ba314200ecbfd036a1ddc0588a73003a2d6c5c74a738ea23a743c2401d81620ba4175801d0eca1e9c0e58b3b079a2ce200ec0b1036a007400a808114e635cc74e87589ae7030406585e90be21a0c3698fbb061612f23bbc7770ede35cc1f787749ae72ff400e842905ca10c400a82e70102125c8b58aab1ae6099c8b6517985d20bac7aa517785ca0ba41a251758182134475e517382560e928b8c0f70a2205f28b7cd9706e6302a8b6cd4906222b9a75fc1671d7d45ae17282e722d335c457a9167861635628b2cf7b0de603946f151638a820a3c11a85c8a0c315d474885cb0a161a7c83045018a020d628b0c12b078a05528afcc651a4609945f9515d8022003c0c68170a2b72f8c68f83731a75440e81282c11c4d3c46240853f1e2130e661c9102a2b312a425585c8a2af13e42974ba798122e9c1308bce90233e4440880f7107d42fe292846a8a5310942944c7398ba31cc1b98ba6a147171c2b84c63a17e428c631844318c1455628f8523087d454e63e8553190140168028da4a2a3239415388b2a29f34641b38d2288cf119c13d852ea29b09dc295514b88a2111c6a8514998a6154462b5147968205e45d54ed3825614fc1e283a68b2719c476944dd8b26389426e5145a28a1f2403d87aea28b01e403b8814a207451463243d387a6422a82dc3b720b53cb67968e50a167354c8a38b6e95a70c2c569509183e63cda6f5c42f084e124a6c0c4650a5d058e12b8162952f15043c4494f9bd6091c5f6485587e23602429d0911c2d213e21284350a5d090e1c18fec83c718f40dd84ed01a61ad42e881e30485095627f82549093036c089811502963a22418c2b904a9066e22a8fec819f010488140c98192066c067480f929e158237bc0c1152e3eea32bc85110621edc32b880f016206d437b8855097e42ca37bc7b70cae203c05886f710a606d440f8405082621241d683c1091e01e442780cf0cea24ea859ce9d103d1bde3db883110a2195c40780b1036a212406084d10196379c5ff46cf8dee1b3c27046578cae214241ec423085e14ba32bc2d510aa20f44298831097e1edc40f8407082621241d683c100f2123c8598657109d20f6168883105aa215441e904b0a9e14ac40f81cb054a315c6e181d503ae0b240078b6f084a118c10e8d53228f088c6664e01a08e3802839c09d20e542ee2a08570984342ec6104fff9ffe22da81bd037036145160e48c391a02097c5f950bd88aa112468f5033889a111c2288dae9b07111c85e4d379a3634dc1b98bde9aaf360c6ab4cd5885a10942494b77825a40cc2a08290969b2d3466a8c63043e2dda709c44f1c263cda115c56b0455062606d80411fb6044c0c48dfca28712942625141809a372a857c56b09353e7e2298f9f215d407622b84cc9b07360c1b88d7a9e7b03541ba835189d60d4236fc6df17aa0dc45e646df87120dcc68541e58dbe105c20a81e504251b7e6d885970c36106c321cdd30425165e79e8db0850714342bb85cb04820a6c14186ef0b2e0fac29b86df203a0eb420942838c861934141513f87da057a350c6a10d2d29ce5398a8304c229b289ec2711c2d22d60b688b49d773aec2cb513b88ca149a6dcc4f709f236e289cc4791e2144de22c8526a24b28bc77a89969bcb0ba422f9124916b05ac0134585854237920b7c16f1169160e2c18585087d44d6207840b12a544ce2a78610a0df003c83751319e0210bc789512f8706295a896d10f225705e4894c67d224f1aac1fb469d8c4a1a72892c4ad087d44764d7911d135625e42178f1313610c8e207840b0126129c1915107a226441c88a51238032043a890cf0114a53ca60ff8f28a23f371c2888e4aa21f103c205910ea23b26bc4cd89ab1e0226c288dc38904d6000a88ac40b22294466205840d09d60d2a7dfc40b081a13ac1b691191f7e0d2a88cc40b0b220db41fa51178032396a71dc40b081a0dc42758e3b0da144562c883f49c7738ec1a55113881e102c251831aa22307fc7d6510f811e0c72886c17907ed442e205840d01aa0d32884c31d220f3754353510381be009a880c3d706be0d6c2a185c0a1ff128c1904da78a9e142c2958da691bb0f1446e4639837a18e287ac0431eb9415e2a085c8a06b072c25f8c549bcb0ef46f243b5836e01d41da4cd3877a40d2242c06f0909333e29f856c987330e4135826117912b1e6678cd306162b1a81dc1a3018d2d6e59f826116b52aae555903b20ad43ce3e58077102d121624282fc95572ac4554830315553b3603d80790f610afe15f8ecc98732e7c1318c38a10f13fc127504fa09e1e943d4850f0f15413e82487a30a1a1e02824c50b2091411e28084fd0b913fee1b68c5a98eb0dc463a4ba987060e245d44fef88f607ba7e6c6e11ca93b7e27b84f50b913b3e0da80b102fd24de0da89369d4314f429d843e9bdb3fec5ff4d479a6e351c1b88d1a9bd704a42a08bed02aa14642b74d9d9ea637ac18f4975836e3b3a4b9c04d1b85258e29f812b0b8224cc0aa8961808243ba4a7c5bd09c524e658d82631661237e7508c2691bb14fc1d448cf85f241f43f5c4810b910ec67ea849282c7413c0b1439187620e4232cc3c708250f461b583831b390b6686f8e7d203d058e07688d70a2223a20b0c48b1165)))) (q (q (ReplayFast.packedGroup 6 0x1d0600a8eb28c4f0054313473f802a386a2e9c0150ba504c600a8130826700540994027802a009a21fc015087d1cf62458ee88e7724e45a24667883e199a39cc53f22c20f1413c856e88672f8c0fa8b9c885710ac2194737965e088c60b44338866125a39acb4703ea2daa175c36b05d51cc62248f28887b10f455f41dd807a0772397c0e51061090e22882428e5b11546c1472b8892444238ec099057d1c1600a80131945002e205800a8d9f00cc5c444df8366137a341c4f91ecd10f60fe8c9a838300dc782410983ee3072065c12b11b902f65d6825b1885008664e8d4f03ea315200dcc9703ea350a009c021085610cc24b80c30036004c03f80bd20ce071c0e0842b0872070c16a82d11542133421e874f0e961c747e180771f461caa05ec1c10856070c2198497017900860e0842b038610cc0848497004202f65508704804304242158433092e004c01080bd0382070c0658aa10e95032e2158433092e04240e081c301962a8439740cb836a02c436787630eae13440608ebd01961dac2f485f1080a1a0c369841301de2ffc3ae83c10ecd1cae0e081c50c911ca60608ebc8e07173c49b46cf8382070c38190c714d91a865a38b3303e629d20afc6a102bd14e629c86ce887b10f4215852e8b2b173425f85948b3b134c11e459b8b3a16bc2cd469585ea1a0c34a83470b7a402a393c3931ac11c9641f84bf10851c862b385c88dbb020c70a806100be1bb2011c38506e634e200ecbb50dba0074011471f808a020238dcc4f1a8a08846624719878e1c2238bc30b1a291c561818b608e273f14654830b19411c4656f830315d11c3e18283111a511c3684c8aea8e170f1c4a7438f8a720e3a384c405082519265388ace8c3b192430e47078622336237cc54105251b3e1c786a1227d18661fe83e08c2b10441a245858b9e122c2c2438f86920e3a304caf515fe0c0c58744dd97322eec1308bc488770a8c15480ec818f17a40634437a29e0df41b28d3e886306ac0aa442998ae333410f8b6e881306d475c42eb807a1154175438d844a2d9a175cf490c290ba622a902085cf150414742e598ce0c0c63e42d9881a102c1a940918a9e0242141c1b9089e128c30c81d283cf115477641dd88aa36c20b7c5c30add04361e68f0e804b11cc0f3402398120dcc6ca401d875a43a200ac01d02de008c203843b04fe009408682510852005439b81dd0e6a1cc40e587370876009421482e5002a0bac20287490e7e04542978511216e30e2086c2d3021906362e780c109a212347324023803a05bc011818d05a6008a0c6c16f003a04361f582d10e7a1d243a284d10e6a173427086cb0d8e0b1c141873a8047008c08682d9085210dc266801503ba0fac21d8025086206340c982c904a60ba417387210e521cb439387251cce1c7c39581cb097e15dc55985cd09a240d4841820309b90ba63c787950f261dc4174878c85cf04a473d823303610b66214801505ce0bac39c87371dae1d040ee87310e8a1d24214843705ce0bac39a84cd039612fc6368c79071a104463f410d804610a400a810d05b2102439b81dd0e621d147e8907b0e690b6608682d50e8d043621d802505aa1c6c39c904317d9008e16c81390046399c214801503ba04e401282d50e6e0434398807505462a34553826b0b522bb2011c609085200540ee813905b2399c011877f0eda072c03a82a3154d008e304813905b20fac733802300ea1d64398874d05921d943aa82e98b9a13443678282804710a400a81dd004610dc37c87310e9a065416484cd05d21d9237cc429002a077415186f9085200540ee843b004a1cd4553819305922a34129825f15a11be60e58aa68c1310a400a81dd02720b6401184370e6e1e2c3b78e670ea201d40ca82c9099a1e14174c21d097e2b3a0b7c01d0e0e0b640b7874d0ee603043bf81b50efa13442e68e9882df10a421b84cd05b202c40b98023002a02f40da83eb05d20bac5fe86f90f3a030406585eb0c123b3c113815d0f3205bc3d346f985b202c40da83eb0e161c2437c879f0fde1e6a37cc0b1036a173425f86f922ea1e5a385c75922ea1db2384c2eb05d205bc16c82c7016206d4384878b0f06173425f88548e1310ec214843103962ccc5a18297054a12fc3ca87a90a8214bc24b856c8e0f101400e4703a18a080486742d98e1a1014384871509a20fac38c85cd097e0ff438986cf1d950a0e25f8eea803b007414187171fa21c3c38a848b0e1a134417382eb05b20bd43888ed71fd61c2c24585cf0e0637b466942d985ca0b9c1758d851ab60dac6be42838e2a1c34214843105ce104c1e086590e22399c3818707092e0bd403d848f1601007600e8ebf08760094214843708622ff416a84cd05920b442c482530506458c3a98497087610a42978ebf199e1d0c16c4753885210dc2668bfd0eea1d6c3c087a10f221e9414b90348e870b94174818f06890b6617282eb1cba308416c874304ce07fc3a8428388760b5421482d10a5e10dc16484cd17fa3afc17282e705d63f448279177031e1d7c72e8c2105b21d0c0ff8ed70ea21db43b4875305061d523afcfd117fa1dd43ad87810f4241ec3d1474385ca0bac72e8c2105b207fc3b687611b361d7a00ec023002a02f487e917717fa45e425d843b004a0ba417585a705a6410c00e87350e621d0c39b81cb0eee) (q (ReplayFast.packedGroup 6 0x3bae22f8eea9e2b2b9c6a4820118a13bb606d810e9dd73b7c2934ecf80762c6a243c547090d3b2e6488c4703ea347a60dc1f903fe306a65ac1f11969378e39a8b3286af0d5c6f14ebf997a2d7c10f8c4696ab08841128b549d7b108c2178526814302846b7407180e21d3275dcd2116be088c65e4737954619240fe81f70e6e30ba42aca6b10aa35ca75cca75154e08945754cdd844a348263bc20303fa18b4619cb41044630ca5c1cb8318ee087c66e439b8eba0e6c0d84eb398fe333c46746e785f20bec21186e69d4729dc3838223158d3a866628d4504462d9a675c309166d2156112885498fb31f41018aac95472a8c750822319d53a86599822116950e366a2838d189d3a4e83b8fa497eb41bc7d24a6b94d62fd2743c199217222b262cc7cf18b21f2a255c4ab0b11399e05090109ccb01dc3ea4af5870e2bd23c1c3890f05394e7ea84969c43028410e4e1b88ae161a2b0c5cf0ac138662288455207a32326fac01d0cad37b661d8c39060a06626eec38317ad36ee22b8611212616941d84d9b8b8e15ba36ccddd0db136566908aeb060a34aa6b7cb131add0f6616083d922b936262d3845f0b0f456426642c58b0e0b12294c45f0a5213326c1c4cb099215123e6c7cd05321eb209bc017026d20467c8881110a12e2e5c38553171535f63ae82fe9adb3b7c29684230a992dee2a285c894f3315c61b8263173929de53b8a7906222dea66dcc5519b62f926accb0d1ada0c446d24b7588fe07ba5b8c5c908fe15140f74a7796e22dd41858a769aab14c489e8d60825f175c0974c81870a24da635c937071239d262ccc391cba24dc12f86de987b38642a3843e976b172c3ad42e598b20b925d3cba7176a30f46404c5998d631641838c6098d70c341808c6a96ff0c441858d551abe0db46ac4a8396fe2de41828a8298f308742168c789ae7301c54e813f161934fe76e900494d7393c535813f14f533ce8238f6697eb393c53a4be996ce15445b54195832a021a54dca9b070a0e1c6914a9b9a3a0e246a64a9187062f82547c47d05f915262a48bf115360c145fa45498a920c441818a908a932a3c1858be88a8b15242a2843e99b7097c67c4c79886a1532636cc4718a60c0c6244c5d955a31f41888c5c826f007c09b4b61873a1722581c0db030e31e257cc5a50b912b363088de1095631b2564ca7516be0c145b04ac79b12401c57c830316051c1e5638acd0e0e2b22566c303060a2b3266cc39305f5334e3a4856c9953052c0d84b73970e41c45b94ca3a1aa2daa64dc4630d4531b663684cc980f050409d8c0689ff13fc1449159087d32166a98d4b070e2f923a5c1ef0e9604c40d84c7f8b8615b263cc137036131b63a4873e87370e6c17d4c6781ba009a621c15d0aea3aea61fc46522ad30c66188c3f0f6203dc3d54c3f81e603d43e04c318f6e1fa407887c2985b2ff43114c1d8e9a0f9260bc58307c12ff601985f90bca3fca0e6cf15039911de37c829308ee124a5f7cd3902f22d925f5c45300723dba5ddc44f08a630525bec0351ea5178e11285e28307128c0c147738ee62e525a7c4ff04a12cde59b8b4f16fa087c66d4b4f844208945a744b5896a0c9a3cac3df0b911ade32c849a8beb03540bc80330f2a17d40804421811e178a1a8c44b09460b841e684eb0d6e108433d868f06a12ed65d3826b04be34325c4cb3318a205e45ce4b5b864a0f8a5a1c25f04ca33ca59bcb3718da088c6164b3f98622cfc1118c84967708846244b39825206c257fc10702161c12364c6950d912b3e22b90c087ff0adc37943d587fe104a1cfc39f07aa0f5c2e4875d1f95214e1f988528b37142c1f9859a957f04ac8474ab388aa40e2539c705047929c673d894f9b1e0d7249ec2631fe124e600f8112926f24dc49c8c0507062faa49cc36b06da2fca49bcbef181d248e2a0856c91bb03042688e988c4f115c3138102916b117c42784cc90ab215409ec8b5028204f45ce48b5954e04fc5424855a1422ab2429c5cb20a120c60ad85771d750d8682383608fdf3c2419484e48fd71d242b747a98eba0bf23d3c1c30b3e132423f843e8f4b00d40198b9c8f471aac1fa47a189f63d3a3cfc1390109178e72580350bc51e762178427092d091627982448f3710bc2964799856e0b5a278c22309e11e5e02081148f2b37543458e208f2737ec32d863d01a613b47f884511bf61e0c32f82a11e4d1e4611091428f1f3df41934351a1fe00241a8478d88a6098485a43a389da0e8a3c5c48b091e219a3c2c44700760bba3c1cdfb00763d423c0c2e908aa248c81c477f8182134425f8df48efb114474390388eef095c79140c7836e031a3bad08304d6409a3b9cb2b04d62d0a3b8cb95043e33ba3b7c4c909961d221d2c5250a4210fa1d1c451070616447c086d0825f0e8c09783a48edb2ccc5b7826116b11dae1358bc6880715fc20147698a7e15ba3b3cc270446310a3b2c22319191d8e8a18dc51e1d1d86186887e8ebf1164297475d80da3f223adc3f121d50e8e1d186470a8609423acc8530eaf12146c747558b8e15b2063c0c1023a01dc34a80c68ea73a4c5ff4751809e3bea3a7c47b092d11f623e87ea82bf057c1c74015802a4552067c015019d160e00a85828e9b005445a474b802a3a8a3a4c0151d411d1e00a8dba849300541244745802a24f23a1c0151ca5) (ReplayFast.packedGroup 6 0x15c429f853d05f2145a06cc14101b2196419a814101b2056432c8da509664234499879d1cbe38dc0ed8b3902ae049c7f78f4f01b645042a7871908560944220901514de14746b38d5d15b222b228ec2251506099c2d088b288830e3428e8c491c9e3d22215c14101b210ac21681590cb23694259856f0e92110484689330f3a397c71b81db1672055c0938fef1e9e450409c854f04ae09bc28e90151e9629bc157c2af0c3a074228ec38d086e3124727851c896709e427b8de881b3036409ec335082503660a0842b085a036408b845d0e922e1a06cc79d085a05046d2908d082639ac20283fd10aa15bc0b7853f0a82233c1ac80d9102641bc74582c7043a12ca06cc38d154610dc1178e670cae06c409e80d9219240da42ac79d08b237a43af8497058e389a409c8551be905061248413066a42340a0849b02b2373c0ab89331f9e145e5638ce314ed05060a082498676104a0a0c24910fe373c7d88e2d093642340a08ea114f62c3428b88271a7e207c5b9822319ca334228bcacb14f50506209824910fe373c7d88e2d093642346b6840707fa419c0a08a6b199637d411982351c0105060a088130aaa34fc2ab822319d9050628b813f0282088c5444249849221fc6e78fb11c5a126c209822d046208bc55d83fd1c022bcc6fa801d09021f3c46b88d50b0a22ea124c87f1b9e3ec471681c9093635b442b8413045a08c41178d8f07fa3804124901a90ff126c8468c5d18ee35b443f4c5d893642348408413066a31746ac50819ada126c1168aa09adb35b41dc90809adb35b432b5081876e209a83fd09516d541466a7831115d50e861d08f66890312142404d6d877a235a675c04f1fb52bbe1898aee8e7f168c6b685c8896721fc6758648838b071425983a50e7d30be13c875e8537228c44a829b112529be5378c2e9e9f11e46be4a6fa02a29bc727c225159136966cd845920d133866708a74821345047f7810899c32dac1008b3291fb0a9414b88fc989331245534c078f2a06c25dfd06117ae0e046914b8784ee15ba084c109214d12066c782f91f9e12041494acb84062e1c5654abba14a301c5df8aba98bb2dcc1128c5c995f14fc17f4b87970e088c6704c0783f207dc5854bbf840607dc6574b0d9c9e301c09d8223177d2b2e6d28203161929ee5868a7b04462b2a63ecf4f18fa07fc8284d739ae6332e665820303ee2d224a3c9470cad04f65358517044a04f263bcc771545092600e89471be9061e5ba800d0492061c035507b801a448a838c545051d32860fb8309061e328261ac45d0e9d29be0f881fd044a29ba3b2cb450eca30d2833c1c9203541861be837f17cd3f265f28bbd04462c7a770c4bf10b512ce25984b71bd1253e4a78f089ae72dac53a81fb168d33e60c78bf48a3b31546a98cf91f92348228bcd731dc10926837810f003209240f744198a3a106428b46779dc619dc7dd475b897e17343ad4be997d22dba828c1fd1615413e11f8e1691832304413829b1031230615388c09e93354c62a826b04c22f948048cf895b3096456c41099e92042281ecbb103e62a3281ccaed206b433462b4c7798ee1922813c1f1150d408625f89348e7f159439f4c49861231222d0c4bf116d13de27b85a10ebd1cfe39f8edf0ebd407e25f84bc8b2b12fc2ca8e250979406e80d8313061e314c7168d1ea0372a9c5748e2d061a2b727e3cfc7087620dc152882a955b2b9c2c88aea905b2ab4151829710592ab640a8299112904260848aac91bf0384129484588760a9442244dd89ba237c12f826b19753f4621a8fd09ad343748564d6388a636ba694cb2103a530ee1f3835e907703b441d80ed114e0a8440b494b853a252a49bcd63126e0e1c6b448df91be30d25d3cc3b174d20ee154883a9a4b34a4692501197c6314c12f8cf68b3f117c8ac859f09991e563ca8e0081cb4204070c0e501c206c20b0c0ed09220582422c2971089230621d82991181379e37e8de71dc53f1e451901b1029372680f8fc71b913b0e0bc8ec2a00f12d42589056a00b415c5ba4ff38546195a41dc29f107534a67f98d1f060234a27f9c307061a3452590c03d16413f1e80f8fc7070a36aa4a3c2a9053a251a3c9c3890f2509262a082488e271c4c629442d885a109424b4ecf806e3b3a590c03500722c827f8c0350b2d3f4621384cc9f9313b43be478b8f16223c24888649b9335dc1c38d7088ff389c23f4b3d964a00cc59e4b5b8d12372478742e585da0b923d3c4cb0f4d1e4e13187928f23113c3c8473d8b9e1cf2278c03709e117f628185fc82db05b45ad4fc5884e0d7a320c26d056e109c212907f0439002e320800a9f230fbc8304f8188764542796c2231e59384e1128e128c730b8431c4f7d81ce44024b1c3c512c5092683182488dd713b43754ce5977e0e246724f6f9ede2f5c1b48d189edf0d941bf8bdc8e5f1cbc13e41318522418c0984d6986de32046b441698a0a05a43794f51851a0a4c0e385449ceb00542b747139efe347a1d3c713157104ce09983a69ac739d46358d63126d032e065812b078a3ff40ab4c3d987a172261dcc3b060230e22fec2bb049d042e34a85fc820f042c08380269c17382c56e4f4f989e350c1008ae49e9307f40f88aba858b3b9c1ae82c49e5311f46be428385c20a0a793c8cf10662bca2fac36f0be9029e0d580a70261))) (q (q (ReplayFast.packedGroup 6 0x171c5ff86d30ce61efc26a880d10da0e447dd887105e6405a26ac7bf021621dc2678bff0da617c403b81b70dfa21b2085c4cf10ea042c1e387bf10da030438c88790b9a428c24480cb09c6416443844d380f22172085c80d02160f04438811d075a1efc03b81b710da0e9606086fd0d2a17a2085c10b091220343df8077036e1efc43a84cf10da1bf42f884130da6138c20285cd10f1042e26984d50b8e15c44068733075a0f04438811d0eaa0e9443487bf10da01dc0db80c10216050a1a8c47106a12cae6238cdd16bd0a3e831828f09f610fa583c2bf160d08562528214853b0a74490459d9f5e16747d34b1d895a3e9a58dcb1d1656088458d4e1996423b3a704c76f099239d26a0cd1b03ce313a1b1c3631a3a34e41b28d409c0340b427282d69beb02140334df186d62aca6f7c26f0cfd37a601a8db09bcf098c7fa4dd98022006404044878726121a580c30f06022c025bfcaf116fe0f4202dc5910832016c6ef4da79cae0d124bbc48f12ed30f62d284c91879369649b841100390e5e1cb8f66896b100c25a85ac9b472d5443f4d978b6e156a69bcf6f1a6d16ce22785b31e6d364e7f58f7d22e50a562178f5f0529362e17d8f3105f135fe04790fe9ad30d7413e4bb398422ecc0f88d6899572dcc13e4ca5976e32ac1b98ca49aef43448764d71a0923fe447b4d6d9eaa05c26b3c391118d359670c8e088d271a4c6f8415f87de057a6b1c3c70935357e68e802317c12a965528f14996308d457c4b0f8c922d34188862c94f729ec58781f7196135767e188928f37108c3cd4d59866e1c1a6abd0331aae35dc2258d749aaf110c2228d789a7719245a68305166d34b668f8d511a7634b45f14d4783e23292696c0d50f0533961f085a520491c1e5558707043e29da671c70f1556099c5414b8784c22e1a3c7cd6120fa08f2051c0e70145167e2e1859e8147028c1ee878e990335245f1817916d52d5e5ab8c2a9867155c6d14b558c5a19241858b368ee7087c11087728aa311142a8462d8c5a30cc5aa862c976b074484e8d6287f705e41fd45518aa2144a5abcc8303e232c2323c4d7206118061108b56828f06dc03a82090c02051a097c647025d2e8e5cc8b1b17460234253821691af1f3c46b8860912302c444848d791ae23645da88d295f70dbc68c47c586ca2e921f6c3ed0f890f461e88afa95ff06bc57f8154955f0cec19683e2954b2a9458781ff155d31ae06a836f1bdd1dfe2e6877e884331ac1f58c8086af089421040c78766031a0b5c16b06ad319e0e38c66801700ec00546c989a21b223a5c1c30e95078e13181e2908306d44204c4387e2310a1a8c36d06a113fe0e384fe99a3162c6d340a1813a0282635c2ed18d532061768c8099971af420c4caf8a1621e25c0cc21151207e45d940a78a8a029a593cb27171e0dd45c045e1811a3c142f08212994f0aa444d41cd806a0732583c2310b911c0e6da8d22814f029c14846a58182134438141658d4a4024094816495e32bc45834ca195da2b741b88ae2818b03146964c759a9a35042a88d4898bf018c38f4c079ebe065a57ecafd0e5a31942228c60872b0e5c1ca8c0698bb01947e54ad586062b52038c3fd00e20f92624c03100762a125c3cf4b08a6074c77c878c96e7038412a4939801e24e228ac4530a2a074a584c4710b2d0b0e0d882c311bd14062bf850095fb1cb422984491aed2af657e8abd16112c361e082fa9617411c72f4b059db6239a1e8c3d116092c267fd8c64960b35941b68d7695fb321c63a8c5e95f736ac6b883711b2d2bc65848af106da2bea56cc16707c505060db81409597319457d81f3194d2af61c1836b18f52aee2e68de694db29b41018b40954b07f41018c82952309a45414a89a1be39f4600837117e12a0e5828d8b1abe0c2c6bb4a7b83f2080c55e4a6f82c63ffc0764917835a3ca247ec07915ed23062aa855717251e262a28788845711e411548bb8022400214dc29b11fa03b414f88ea912f052c83b8eb68ffb03747e047178a7e40aa388c7c30ffa0fc4401470f8e2e1c3c388487f912a229444b889b113e14e444e4857958e1c1c1108aaa90ab14f465748458b461c8241dcad1062233da3e6c7cd0f9501c60d581ad00e120ce54d8bd715222f9a38bcd1f0e2e2b72409ccc906222b1230ed0d71a9d029e0d780a68b633a3455040d981b2211441d45a1806200f4553451da12e348228bcaeb193a07ec6a74437886e351a259caed04d62a32220d04706b110ae215826704ba2a92215cadb04b22ad206cc8c11075019e09e8066818b34c42a88d3480cf10ac062844102b2373c71b81db167224cc06c8e4d00ce3ca4550889d11360ebc5794441885603140ac8dcf02ae24cc06c8fcf1afe036448b8c7c8857031406c9145085639342b8853f1e4d10ae06c905d161604262d888a3091e246a062c13d093636943ce842d082603640098e6b0e120ff442a856f02de14f429f85410e92233c1ac845d0856007422080c503b6055c0338127202a0424807889d075e355a084c01d021232840f88d931571061e20585750b9a134416d8dd8818b233c06c914520de04440c382c7043a08f406284b3201e205444e83b315f912ce06c88330211110621b81ce8857226c48787dd10de244c48181b50283173446e40d9849204f40a080d90ae63ec4846814101b2) (ReplayFast.packedGroup 6 0x8c45e2821f03c9252e5c9894a97772eec5fb8c5d002618cc7fb8f69187a424a5ddccdd172733ec1948bfb066a303c19b8c1506722cb45c98bbb03052e4e5c98879153e116c0f9874f17712e4e5c9833916592e4e5c9832917f52e4e6418a9f19762ebc8738c151a163cdc30d8dd5044a304c2248b928307023c79b8d070305342e6418a9f19762ebc60981f518be2ee2683c4a3044a15641f885b29a0b11243408dd50c4a1afc7c5848f1c85320e64183371829320e19c8b2d182638b45d7822508860804703861b1baa320a680cdd30d1133ee7168bae99db00fc8774cdd97e621e41818c1299972a7c43c8c129993131c0334cbb9c5a2fcc43c8c13008632be877830317ed21e643c8ef117e521e643c8c09195e126c788856e995f0c045fb4cad878e0212641c32917f62e4e251808f0ab216cc190833507e2303a4a5c31117e5230e12c80b490b7451c641484799da2e4c10f8c8a90532be416b478fa20a1e3a381c8290e063532414c8291a720dc468e48299b6a0db468c42a1908e20a446182a111d1211e423894b10b5211e154829f108d32ae2e185c70ba504ce7698132994b00dc75a4c8f870a31ce01d81011c620bba030c06100be38e244bd09b0322225a622c457212631142494c5b8796422a475c8ed0fae23ac47990fb11e1077e0ef8c72979b07c40ff8ca48473077c132825917920d945e6409d813a08e23a3c0130e821d1a622c5691c35306e60d8eca985718b459bcb3706062d320e2c2310389307e576826115a11e6612b879897ff09b437d4bf58eaa248c6554bd597aa413442f4bd581e241b20a9c35f06b239a46ec8152826f04dc8394b57912e2fd2269c23d14e606bc2694adb835e055210cc01f001e086453948779bf609a4665865e90e71e6c17e41d188a600bc13381fd03a114a62d38528901b019403f46df83e23eb205ac877188a02d464786df03e233ea36fc877188a2034311866110e6340455986df15b60c4418783051a22343468288751a160dac5ab487587263d1a36fc80d0c46198443b8c4510e6340455988751a220c341818d0d1a0a019404186df16bb0e4c7b44875901a188c3308877188a21cc6808ab3010a126c3ce8dd916ba34341bf887512c22f525aece83078a396c36f48799ac60212439c87910e6344c5ff8877188a113c406861f1c66186c6ea8329066a341c687808f1bbe15641f890fe90e70cdc439833f16b921ce68088731a22203430d8dbf016a323c5678f631a0921ce40686230cc20c34686887316af1044687487390ee311422a8fed06220e1456d830310e60194682480d90ee311460f8b5d1e6e344c40681dd066e3402406cb571a2221dc6228c1f16ba3cdc6898457043e32ec35185a51019307e43b8c450672340422a81dd067e344c1108cbb01323e945ea8fad19f52d5e5ab8bff1a0221dc6228303061a0c446828d0d15b60194439872b19f52ffe43b8c4506722d7411283371a252d5e43b8c45089207746f48d0110f30ce45ae447b8082053c84240b590f2344423d822d197608d405a8b5d16ae2b6c0338bff1a26184431384c697ff21dc6228cfb03fa00bc22782211b62186c6e98689065e341a5abc0b51f562d7205accfb045a32ec05a8adb00c62ffc5ab8d1297ff21e46888e6108f618443139162816b21e405a8d1090f308b465d8877188a2ffc56d8c1f043e21e45ae4c1f90ee31145ff8adb045a32ec703861b1ba61a246838311065234025ffc06310ee31141168cbb19f607fc0408cfb10ee311401f804116ba2f5413e821f1f652d5e0408877188a00fc0208b5d17aa0994359487986220ce46804105820a22ea05ac877188a2cec6898225005e08b443c8cbb0c6e374c04685e50c3602d403c8f3690f308b443c4b3b88f642a246bc043010121de46b8b3b1a0a21dc1828ada967721dc56d8e2d1a020c446888a9b88ba430246bce2d1a0121de43b8fe91a2121de0218e2d10ee340243ccfe3197521de87783031a0921d66828307060234447788d0090e7020c5ea4871807e18a4711486f807e18a46ff8fa48ba717243908eab0ba504ce755852d0ba613e4099416589f609cc0b28f7690db37640a8486b997e2cec695486988b61d3a42ec7590791203622b8e528f8b386417747bf9536417c6ee8be68e7f0e5c0d847339fb2053c79c47198af616b234ad0e105dd1a1663f85ac8ce7120476b4559806a3c5c6f44239857e08e42e4455791ae226a269c04102a90e861d081b086d330ac60f8b5686930b1c0b842f3843e3322103d1490aae155464541df83be0dfc3e241df98b60da45cf410b808643ba077c5d71dce3b22065c875040e032c43b85cf0916077c406886f09a61efc27186cd0da619cc0658877076e21b406080ef10e20f0c0858709195d042e33886e3062a15641798533202d032e436886f03be203408583c70cb20ff4439868501963d1c438844105ea0d241d78d7a8d0b077c406886f078e1efc85d871710d621c41d786848c6319641e385a90ae5134e26987be8b0b04741d9897489ab1cfc29541df90da217443a87bf03be21c40db80751959077e3df81df10ee06dc43a83c110da1c2443c85cd11ba21720efc1df10ea081e268886c83bf1efc0ef886b0b0a21d20efc20703be363a103c0770a9e21d442e810917fe0aa43188206821721d40858877099e)) (q (ReplayFast.packedGroup 6 0x372428fc8ad126221ec3f489250b9e06d446e44d58f7e03dc02b826717510a6e07184050e12057c280824d05a6014414d83ab02120f0c62084b48537101407183370b5a15f42bd840306720b4c02880a705aa1c240af8501049a0b2c1af8685045a08bc15f8e211c060e6c5508fc3115a1f2c42f80b11645038e202870902be140412682d30026141c2d385a301c6014477a8465067225047558cab0ba600340078b07099e08d47e58aa120e22d5444d88a111460a6c82d43ab810a147a1aac25904ca2f445e4830317950a363878f6518d9038e2d185a7014e0b54202870902be140412682d305960eb4755828d001a003c547821d1d520d54042887107863cac0718e7b07562cdc5d243ab8196042442d83ab096a09641328bd0896b03b447988ed072223c21d5d01122b61c4a1aacea91d56003c10e800d151e0eac1e48ddb06a90eae54783c310ae147a146c15f080a1c24280824d0dae0b4c75585a30b4e0b2c16a828d010a0f2428f875901b20eac118821d16c241ca1d5caa31ef22a3c387428d8dae0b4c75585a30b4e0b2c1e188cf051a376c26a823106ab215c14d870e851b0eb40a688711c06020410e8063051a038e61588eb0536042480840a785aa1014384815f0a02093416980130022007c00c88bb014e0eac2d18941068a3aac1938c1d01c60d5443683c882d7007c755852d02d60c9a1d5c2d5080a057c2808709049a029c45d801f00220b4c1d685ad1ce612d415f8131068a01446ec868507560f0c28f46858c5a13740b0464984ce015a053c8bb0032007c00882d30596004c2d38337065a132426585a51d4e3d340538a8f117600646ec8b7515421c1c6ae424d85a60b2c00986490992132c2d2824d01c208dc5bd9086849b3f0412682350eb21e241e4464985960b4c32490431ef61c62324c0e11bb208dc47a885d210d147e8a281091f8e2ba2280c15f09350eae475810918810a767db8da6849f06bc1d54199926224b41c8892482bf004c384851f0e120f1c04282cb05aa0b4c08883c1002610143b786850b5a3d1c3ce81170a02057c119886911be24dc32b8ded0fd223bc496892510f602c4063415f8e120f0420282d500260b4c165876f0b5a140434281170f3a39cc7da83c7010a04441d68a97047a06bc37c85fd02be0664475870d0c920ce449b8e87053a195a0afc40505aa004c16982cb0ede3ed438483c1078e39cc342879d152e08f40d786f908060eb4127807900ee206c40588210cae208c0af8818849f1c24202824f0ad6169c422424f85960b4c38483c70782004c20282d5049e1dbe26484cb0ede20a48348cd2849f0b2c16a82d31862044434285ad08063ed47398f47010a15ec2808bb90f9a2a5c12787df01961f747de87e0952f08bc58388df05ce04da3e6c23310d2237c54b424f847a06bc37c824f0f9a0ce454bc9371bda1fa23e6caa30e6e1f32422c0130d0a147e291851f0e862112494c1b712510b0e020867e82531c2c54b8bc502522a5c5f6823305852f1611a905696233a2c2094b0988922c22367cd371a811aee07985488c9f004412581308c8b0f042094045808a43ba260c2210981182e1c1805688d311a47b2458f80ee180c2f8903b12e9050e0da81810c1618342ff85ef2076050a2c6c17904d617ec2f386250d9e000c03a8bea85ef13ac1ba80d505ed146e43280b11141136e15484da8943081c8a98c4e8867195c40580f7102d0ad627c8f00850b3f542b841a987263caa0bac4331761046e0bc8b1081170e2401d82dd09da034c28d8e470f0631cc2c7858d0cb6197c0d981750c7a1af449e8de71de6046c15a85370ca2194c327864503521aec142808b0942078a349c0d50d2520162768e1e80b7112c02d451b8896146c7428e468f8f00446e547759bb20d7a3b9c7110f8e0fbc402473b916e12fc44944dd89ba1dcc3b2873b04461dd25dcc1171f6215b22d7c5af1b2d102670684f108123c825d7c2f108463c4a5d2c22d0c592e4e1388f7a8307113c0c14b85889a390a14ac1ab05292cb61e18d92901b0114406450385da3862005c38900150b0e28182c2964f013c6de4b23964e2c8c02b836f17092c8e1b6838716452a561b68a94953f430c54f8baf06de31ea54fc36d070e2e921d8c4cb07623f54704494b8ce60f22179c2f318a50d26168834890f3351c6304421844233320f2cd05063d041e0838e7880af015c6048b9317e60c3c1868cca80af015c5d78879153e2e4c5f983111826117424b847903c9015e2108bfb17262fcc43c8a9f06220c146098bf708f2252c596841100ae2ee40fe8be680af104460784792046015c60a8b9317e608845e2871d04623784212822f1f6e38bc15b8f79016a3bfc1758c049773079c49b839305f1252e02b8c1510f22a7c5c98bf3089a2f9c0fe81830822303a210c879153e015c60a8b9317e6252c609830517ee11e42428bb905f207cc197832b07262cb42108bbb844a079a43ccbbb165a00fc43c8c13172632bc5f94bbb977632ec5d78879182607fc5f34bbb8822015c60a8cbb175e089443c8c1317262fcc0f38303126e2d745fb4acf85a6311202bc05719762a7c5c98bf306220c146098acf17ed07961828bf680af2f9c5dd8a9f175e07f44a58c1308ae0cfc596832d17f6023c5c98bf3007a1d3c5dc805700ce31146dd85a5098e) (ReplayFast.packedGroup 6 0x11ec4d0ca2d061626224ccc40f081a11b416f805500b2020c4c4492d881610d4213892d131211ec0b983f90b161332496c427081e10341858059145a0b7c23988cf8e9e27a21fac2491046021c22883f510520dc41c1833b032a21d65278875147222867808393085e0be243ac3051d06264a1fac2491046022419f808713360fd41c1833b13650fd61fa886d882226ca1fac40f08161034436865b0cbe19946ea868b0d560c7418d911907ea001420d89af0b160b7c0f289aa90db2acc7b6899c90bb0df489747318e62283a411c089066e0cb419f8087135a28944e3882306762912411c40b04860e0c32d865f0d161aac88c83f7148205cc42e8a33060a263423d882290bb21741c182430cb61a2c88c8a410b1609240f2cfd11e01022619b832d067e021c205808903ca28941c4887483cb021c19f832d066e02240f2844510da233c04488a10cfa443a450c08903ca111443686ab114223c6205910c8113103c20589a9135a37ec32d863d1baa0c8c18e831b1342022424f821d05620adc6f389a290f310444d841e591e221e44d489ad136a115c19d8dfb1366196c32f8dd50d560c8c0f289a10b161a8a43cc8f1081621e45128875867637ec52288750cbd23c61c488cf870e228619d8a2a90f321e4228882890f3102c19d910f225628aa43ac179224d21b61c4882890d3102c4c6912d1325217620582430706438a42dc4111471211618189aa9053443c7078fec9047114401b82ef0cb637548878a43060228ca2e0c6250d5d080e2e0897d0406278a2e0c1ff03fa26520f2c40b07e906561c183891399021e0ca8999010e29a419b8a31060a0c4451f8a6708f2079486c89e683cb021c534819513320cdc518832d14960cfc4dc910f1baa196c1888a67060a28fc19d8a631be20c3c52a887514b906560438a6921ce28c40ca81e513ce1704525833b067e298c4dc910f1baa196c0cd8df106ee15f452a913114b91706043832d14d107960438f7114d1065651f808714d2439c518840f081a0cfc19689b91496443c33c83030baa299c22b874f205e27d2043c195010e279c54d8a67010e279c2e08999062207922e0c195010e042c4f34509863e37145c24195810e279c51f819514ce0c0c0f24195947e021c4f3819513320c140f2ce2d1461065677885c11461021e0ca81e51462021c1828a3e810f06540f28a310622299c23c830f14ba021c4dc8225090a104417c89f514c60e4c0f981e706d62952043c0870c3637548898822810f0654017844f010e36c40fe8a20810f113c11080871406011c116805713ea1b7c51041e583ca0ce44dc41e58a12299c22d81e5032a103c18f86810e9e189484889f48a1308940ca840f1c0e186c6ea831f03cb0ca45254195933206544dc8035044a113c2dd840f034206742da81e514ce3bc451888290656292c18f8dc70d0237542f386250cb63c3428491711fd920a67788a31032a26e41128a631ffa28fc414830114b920a67418a2100ae09947f241e5832a26e40f28a31066a0ca45318a4b030607d441441e5832a26e401a8225081e2114531832b03ca292a422c1951372211431186611c8e15f41bb830314ba3cec51f4845832a26e479b81ff144117062e08a3e9053317c4fa466d88de103c20681f500ba36c433682de832b0654411c32f149517061818301010a299c6b18a5c832b00fc207840b081a128c18d86790baa43bc1a78a3f00aa018c16f847313e9021e207840b04420cbc5018a4b010e0ce40c78195094605cc5188a63063615f4894439f878639242e0839f0cb1206e13681169033117c2e940f9807203e40e9480b98f22c1a11ccd3703be08e412c8b43179d1ff657987fd061a2c023fec7fd06120c1c57b47fd95de356a3f0c1b518851f360358b748f7f24c46d9896c8f1714346a847898b4617223b7c49b1aee31043b5c51f01d91d6658d8223044a2e6238cc2cd17691c4e6088bab044a2ca2384cc4b189a0f346284689843e1a2237ccc95168e2ec464985f519311b5e53c86d700ae097c05a46d784c21daa342c44f0d09046e54e811b15011a162258c568cff38a402b8a95153115ee54f8b23043e08942bd45ada0e60afa2bdcbc319ce0dbc66f45018b4e3baa0afc15f1bc513567658c1b10f1093e12781f103fe32ca0afc15f03e207fc5a4429b812a025c6b7424f991207e4611415f968207e4597407d8356053403e40e384e619fa053c2d5080a1c240af82d3014e3ab407180511c7e3e1419b8339164e3e0c7398ceb084608bc1278d6b04662a845aa824c81c71c2416a82d3014e057c202811107860b4c37882fb0222052c5ab8ead0596004c24d8dcf15561c3c071824d0e0e08c41178e5720e62c2c06d8d6d1951093644e88a111320e4445140e39b9e2a8407181ff03fa08d425a87fd04b22b5a071caa1045a08d463b88290b4a360c5ba40a785a6135414d80e3014e057c16a824d01da15ec28f424d85a6135437d829b01c61014384815f0a0209342d6868500ae1b5c12e8bd117920c4454546d79aee2f8a342c68504d2098c6bb8cf68d0b02d412d860b9aee35422d6c2d309aa0a6c07180a70af715ec6d2457d870a182a2bdc78703ae100c7e244d58536038c16a84050e12057c280824d075a15ec6208c391aee13543c5457b8536038c28082d302be101416a80ed02c2))))) (q (q (q (ReplayFast.packedGroup 6 0x17dc4e9c089010e27944ef89bb12fa44540418f2f0d4e01944e986650bc627624dcc089010e00f434a89d1132e1b7452d49618112021c4b089d1132e3e544f28fab13e6287c0f882670f0125860438695061a00f4180892d12c225ec7ca897c92c325844cfcffd13b125867ca810b138924b64e78f9513c5208e043841b00b202244db89b312f20e0c7df91150e621a9c01d803d0cca267487a899f0bc644744d5830d1ffa26d234ac4510d291d4e043845105de197c35585c1222a293c5228a390146295a398c08708a2016404489b713661a5634a911482f7026c04c817a8db726542fb897c8d8743bc51e46a98112021c52d89cb148600ec1c485c08ccf0c344da830f098625e22e0d1131c1e1b422a8c30f12f1130e1808ffd1355106e02c8089010e0cf419589b7135226b488986810cfa3754312868f0cb637ec4cd841b156644644ce8367135d106e02c808706e20df44d789b101be106c7ef899c883701640438193134e11ec0e8897887033d841358c2c86cf037c7ef4059810e1cc4225836700b200dc71d82ef1052197c3559115070229041958a4e87030d9c02c80870e62112c414841b09860cac4e38381089620a41878301131a258451944c3806e112c177865f0d56445433186250cb619946e98829148a130c725825704c2282437983ff056239444fe441b810e1cc41b38059006e112c177865f0d56445433186250cb619944148f6108362914261c4c30aa1106e1b3841a8aa3278452b8509061e264a284c10b21ea28e42f189ee8987028c2088a3913c20c142f1899321ea27ba1c0c411148501661b38731010e0e042618329066a01640758e2d0b810166043873106ce0e0426183350652291488a86ad0db61aac36185910a12271c71f8e2d00b2291c4ed8a43044a199c2a845c193b629144e391150b823d82284c4c307020d9c39880870a12290488c868d0d52445419a8a448a130ca4261c381144a0d9c3988089010e103c2618a2b0b22445435586c31e6a27e425c840388062562261c87507030d9c0438731081e0c7c33e86ab222a0e04515841b881e102c1fe895287030cd4207831f0cfa1aac88a868f2232293c1c08e2d13c10e06207831f0d0218942f38035044a3d847258f0d139a095c0b98b2686cf1cc4043840f0836130c1b3885d145638b419489e1104629121b3c4c30e62021c1b3850907020cd406f875310eb0cac5124753881e1d4c411c31f0d0218942258225223d0e06284882307020cd44e14823866a28a2284c5bf081e06740d385b5006e0e241be89cb01be21d41958a43063e367428486811d3218940ee882290eb0894411cfdf13bd0d9e19a8367006e0df471d8a4c86cf28a41b38a268ea73f7c4eb45e3881e103481744c38986106c0438731082228ac0ca80371c7621d228acb130109130e20d8731010e38b426185110822103c4f08e4b0c36375418f83291489130e39880870896106c716840f066a0ca44f0892d1489106e04387310896103c2c8838306da0e1c20d8059144e38b419489dd125a290220dc37907061644225840f145238b419489df125a290a02cc731010e16441f5844b0152103c02c841b1c5a130c4dd83291371130e716840f06523e0c2138f0113b224b4519441b8112288c051834480b31644225840b1046270c06f841b13ae130c1fc86a70cca01647418988898701340b98fdc80b30164207840d06160b7c5168473186a27a220dc591044a00d42df840f033a069c2068a0f04ce392c380861b0c3e106c20f86651c66145416f84c3000a01643a985e290470ca4716840f104626ec4dcc9c7125b08946e348239c5a103c2068e3f1046276c4f1831f1b8e11bc33c82230baa275416f822d00ba274a411c40f006a08946e38a470cda27ac797830b13191cc60448087081e102c2068731145e24b452d8823066a29841b6838714a627447c183291c7e109c5248a651e02023c18e8a3d0cf211bc2ea82df061601540418996904702244968a5b0e6228bc4dc8a3d06522924411808f0112021c207840b13320c744e8867d009e1a3c6e09119084e44824dcc089137229944968a5b0e6228bc19a8a6113ce0ca452449e78112021c207840b011e266418e89d10cfa1a3c355911907ee0c2c529817308f6265a4ccc08f081e102c4cc49b981121cc4517840f081638fc4e8833514c20ca4524808f13334424478492d81121cc451789b9133228f41838a650652116c4968a48937302240438379114126660448731145e0ca45248999008a265a496c08f01121cc4517840f081624b24ccc08f01121cc4517840f08160c4c532845b125b0c7433e86ab1f06274447888a1866a2982398c0890e62296c1868a65060228f47fe830f132d1cc6043845101121cc451e88a114a6028c52488290706208a051c39305f6028c3ae48a1811222840434731810e02243988a5311430dc488c868f0cbe090c411473181120c144cb87311047104453047318112021c20582430706197c35583f702e605e423d89d087eb089470343d787ae1cfa0bdc9f906462892044c33707ea0924043832d10460cfc4d4808913860cec515910f0d0219f433c86250d1e1aac2ea801302f6289c1b6911882f71cc44508a23145624b44cc817a8e63115c2318a2d13ae00d4398417b81be0d7c4508a23087e160c254817b159a) (q (ReplayFast.packedGroup 6 0x44941a9898c883b290c1a98a5a883729041a98a52880328f41a98a3287f301644be89df13ba0c2c27c8e5b07262762156ca4714ca0d4c71689e2838b07ec19481fb1de201642328f8500c2102c7d4802b055a0cd43a78401138e263452289db13d605e40f982251e6e186c31186650d16179435685e30cce3c141fc8a33148227ec2c58479038a3c2a200c059081e102c18f83530cfa26ec4f086ab02f226641fc837b0b1612644ef42ad80b23e1418c82ad11410c662168fa6855b01644e88a4913320dec8578a5a83f7018402c81fb145a11643a789e90632289488786790baa178c511847921b2124c4eb8565083a28bc1568e1a8633016418c8b1d145d0c6602c8459092e016422c874f13d211e451185e30cde189402c8a0f1f62275c11281f120a907ee34a8a2f00c201640fd862108363cdc0ff8a0e83f71a3c18c8a250d2a28bc2e084011456018402c81fb131215445118fb113ae283c2378443081e103401a822503fe3e2c336861b0c4627a433285e51e5e0b7c76189c283f70164207830b1446121405189e9144e07ec33389c3141e12046db84c311710c6634a831908f51a562e0805908be0ab42cf868da0ca1c847a0466786de442a2e0ca29062626241838a230aa3122402c8ff70aa2168c23e447b80c211ec517455180b23fdc7b487171d79130e1408a048803100419d8a2e88f7016420e841b9f62275a200c061081e106c4c4832b144a107418f89d70cf21754200441b8836275c195841d86a6289220dc41b145a0c4c2088a28883721d461a89e9081e0c7c33c85d521b2178c23c8a22880343d44f485e30216288a1a9c40f063e375435f86810c4a179c2df819d034e16d422782251e6e2df474c8e428637100482940899f0a0162030c0590112266c0308f8513510b66708805880c3199c030419588f23c6402c408789e6035c16c406193620184043897880c326c402c806109320c444da408781123a0c4cd40618112266c02c858b010e0654205803d1566018432f87a31365021e04389b706360164205840d09ce13e427d89af13460dac06b89b306a60cac34689ad080719ec889431b80b2100c18d89af06d621b218dc0890636266a043c0590b4e021c02c8089133612644da833b13660dac4d784f906373c0442242ad8b4e0162043c059055a169c044899b00b23a7c1c989ab0932021a156c05908be02244cd840f081610344d7841b0cb619946ea868b06960ab41a6841f083a139c4d180070636071c139851905be26b46f2852f0b0211f44d5441b80b202244cd8ab3032b38444ce408980b206540448403a15e26d20e8c40b070a00ec22690e4811302244d581d1060626a20e8c0591dea0c2c4bc4089811225e418889a9065238b419b89ad133a26dc88986810c4a1cac4d34089832a02244d980591dea26a41c287850cb61a2c8858b5d135d06564d881951352074418689b483a326c40ca89a9098626c40ca85511351065602c8ef508ca25e418489ab1b8200341898e5913690226044833513510226044837f10f1022619a89a900760182043c3031369018619d832b136e17044d6405980b201840ca8087066a26ca043c059032a07444cd8089136e01840438387220e0ca44d641d1832a01640e889af011226dc0308087066a3efc4d941d183a2018402c8089032a26dc0438335065226cc88389ac83a3018402c8089032a26dc043840b080626740e88979066a0ca44d989ad06f2164488989b10cfa11ec355817307f1100e716806083a301640ca80611c7e26d40278089136e021c2058329066a26b44d991130b221a0433e86250d563c7c1fc89a302e637ba0cac33900c301640448087083601842018195135228bc515838713863e544eb86950c36074450746959baa0cbc1b8d11314490656201806108360164044808707060dc40ca885d14c226cc5278f9513c21a5430d8dd5060a444c51c80a314891a560e88a1a8807018420d80870806114401887310d523e5441186c305de1a54331862503a11b0e20d840300c200c43988089125a298234ac08701121a5450f46a98836100c03080310e620224043840b0d8626e418783051baa1a2c4b09119065e1d4c6fd8a490d52298452986630cbe0c8c39386250d5628044f983f702e641ac4f281f317d526e620180610062021c228865b05dd2586044808714721a5451e48238112021c4f0869513c91b0e0448087139a1a544e84403810e0224517841b14561644207840b0806254a030c41b00b2022404386c3135228bc5158061220e0cbc51240618d86262420d8a2b00b226a40438379070e0db451489c300c2289a361c41b010e208c361838306e2065442e8993149e0186041806108f51b0e411841b01121b0c5308961139a3e544f0803d12592586044841b14c200ec496c5c1065e2912361c8230112021c496803b0d2a265c01f896114b60c0436149618112021c01d869512c229947d589f3007e26e451e85e30cca196c6fd49b980ca44e41e1807e92c300fc043803b0d2a004c044830d0606296c51e806500fe04e40a69077143e009c13480d10f0524b64118089010e25844dc892d13aa00f44e98f951396274488a8fbf0d4e27246ea83032226271405189c693ab02240438695060627444cb8a5b1e7628f2496c089010e2994496803d0d2926e641189611372) (ReplayFast.packedGroup 6 0x26344c08df3064636dc33e82cf130501b604f898b000e396403680690dd900260098007008e385404f8007081e102c206832f1566196c6ea868b069a0024068831d004e0194519407f800e011c04f8059146a263c52880652272385422c801300fe041c09941a5800e0d941bb833d149d067618682d913c60674187897c833b027c16c899e81f70cfc52d409f81f6069c003809f145207ec33c85d50bc606944f4409f800e0cbc05980fb013e19a433d830114b6444c521409f81f60c142f18301013d040601781f31b6103ee114805901f612642c580b3000e102c19e8101045629847eb819d13e627442f183850f4619aa080c007067a08a4182805901f612642c5821702020b7c2f186690cf6444c4c68a45033a07444e342df92fe27bc0ce81d1137908a610b81a7144a03ec0598a2f00b2116488986790baa178c46740fb800e03ec19f81a7045103ee16f8217034e03ec5168a2506e2178c4f48a0f21ea0c244eb4371880619a2184cf2f13861cac30d8dd503f503ee00382df042e0c0c52391130cf217542f180fa85bf0b7c181830513290b7e0d389a08457069c11580b3145d08ae18280b3132d08a61fa8a2e842f0cbc00341fb800e0cfc1978371145d071602c8f97000d044e07180c30225069e19c8006834b0c247d589888227001c02c81a5008e044c13983391409069600381a18672270a0cec6dd000d04067eb805881f73eac4f840b3867e001a04fc00713223eac4f6400786f60cac0034061861a0c0418789cf138a3ff44bd400788260dcc1bd8061038a102c1cf8007013e05e41fb86a70d561a2c32f86671c8e0cb41bd8a3d0146294a04fc09f038a01644e283d512f60c4411589ce800f01840e283ad06f6027c02c81fb000e273c19689d11c8e107432d400780c2071401b85bb081e102c0d0819d034a069c206817907ee1a9c35786ab1ba619942fd85e70cbe0c147238ab31fda105c20a82df000a001c53e80b3020203ec06685ed0bd217ac2ff864d0c7625d412d82b3042e08a21cfc37306f60714030839f07aa28e41818a5f08861994196865b1c8e29821eac05900ca3f2c3198b0d151e3b7c89a857f0a4d0e7e4c981c5073e0c4452f439fa15e01621b9c1c507f210041c2837314ae293c2038a3907aa0714200838507f2295c1b98a4f080e28e402c84f900c211642b584990a5a169c12b839f088619bc3128e4b04ee2782221c0590bc63f5c4f7440187f2027c0e289cd13960dac4e48407138a07ec20089ce883b19942f18fd71379101e051837a8803016404f83f9215e272a1fcc09f07f207121bdc09f038a101c20e837b07f30dfc1bb89cc86f70184203837b221e375432d86790baa107404f81c515660c04187840107f226ea200c99908021424434437b883a0eb4203809f038a01842058a45138e0dec0bc83f70d56197c5598301061e276c519810b10d11076203809f00c2071402c840b083a29144e38a4302f20e141fb86ab0cbe1e148578a46883b101c0308059221e19f4355841d088642bc0e280611052111c04f8a5f11e2273a221c407013e071422189cd06d6272423d89cf062225ec1818b5d138911ee20381c505da11ec02c4443880e07141768059070a0dcc527844314be11ee24c85a70689110e20381c50622264c1818b5d1471107604f81c500c2295c4e5838511e1106e1b9910a880f0ff4203437b813e07141bd89c6880f16fc207840b033a069c2da87f912be3a6446443f9938a042c4bd43f5860629921eac1fb14bd0e7e04f81c513a20e14530437b86fe290a1a9c3c502210b3e347808682fb3734043409f80b2103c205840d059e027c777895b078604ac8b98e490a8e3fdc0ab409f80b20b3c04f84f91cbe0f0c1a983d51e7d027e04f82cf01d60ff40618f5507c205f42e183c31c910d4e29f839e859f103c2058013059e10441fe8407162221343fc895320de41ec03b83b9020e2642167c09f038a0bb402c840f081610341a282790b4e0ab4088852b15b2104c1e0895a813f016413c809e82fb016428385bb081e06840ce85b5081a2544443817d12b9027e1958059013e04440b2c659014e14aa04fc059065605a40b2809f038a0bb4207840d05aa104c061852b109e0f0424c884b12720c9c4938db91cf21fdc233870f00ee2aac12c898282d31bc40618f2482cb05942958b0d0825059616a81110cb221ca04fc09f00b20714176851904e613ec6db81c702ca00340208169059e14bc2c083258e86415a167c05908be11645328311132d05a613984fb093a3a943cd845f05fa2b1a0b2c5190592038a04fc059065614641398db702d23b9c04f8165001e0164207840b081a0c9c4ad8eab078237ca04fc059081e102c206809f064e256c3228eaa82d301640e280610a320ac413984fb01ba071c01b8eef02d20c943a0835302e63cb43d082cf13021d7c18889fe86a701646db84fb1cbe04d413981110786055a0b2c16501c500563af84f71faa0052156c4f904f23c8a0fdc303038b01840fd81c500b20ca419b82ad1dea01647c2837b138e27441a98e2d13750dee02c833506f621a41fc83f51f5210064f0899913b50fe6530899914910fd6205835307ea291431181790d5a0fda1bdc05908ca38b46e0801106f629144f0835314c10dee02c837b06de0fe420d84f91cb610741c984010616))) (q (q (ReplayFast.packedGroup 6 0x80c1e98bda841b015c5ce8bd7044200f436b823f1566198c32e85e71c661e442c88be108122c7c1998bdb00ae2e745eb81f3177a129411084530dae024c1018ab30c86196a101c5111842316c3b141f38dae095c0f941fb97ae015c5ce84530dae095c11281fb177a0adc1ff8e5718422f6c723808f094619746528e3302e613142c5879883f72f5c5ce822500ae114c36b8257094a02340fd84c50d7e1b146e98661042a391c15886f3184107ee12b858b0a2213c4706817305620b5a0f9c2b71f6e10d411788de83d3095c29581630222015a0e8c5fd20ea1f320e2c1c501a212ca0e2caa71fa62a120d4c11d036e01dc1d241a789c2389476c41a5993e35420d0c1f91849025e42f88930f9622cc45b875b116101f61248231045a0cfc2578337045e399c7d7833b0362029c80e832d00fa086416382b705921394583839d06c2145455080971fb624dc62c889b11aa218446c875b11a5025e0298097022101f6257833704920cec053901d1fa2399c11781b11f5e08b419f84bb1e9a003c03e8aa10e7e2abc0d082d7034a24dc5fa8556834b32a477641a185a221240cb419d8fa2227c46488e111c645d4431419580c63e220c2cce9171e087c643417d88e607a20bdc04d04f6119c16a8114803b3d9c00e416b9ece24da09fc11d0d9104ce77a857282272d7c1868b6a820f188420f8e1c805f00bc84f40e9807203a207dc36d06de015a074cbeb0c4617e430d868b04d63e7c79e83f11bed039e01f908901c718a430b40d184ca1922059c45121a5028e04c8ed0813f38d43c84095812a16a420940958b4e13ec04a80112085026e144823a812f32a45898052812b09c404a82cb1e0d02562d4809701360d1404f82710b5213ec12991650129027e138809f0a4613ec7af824b0e0a1cfc59c894a813f168c27d81c7013e0c9427d82710a59027e04d80970b520d1427d82710b46071c12880ef003e12c42e9409b89f609c416582530022250204bc2cb09f609c416a88bb04a5025600f8327200e10940b540918512120c0f7801904a9022e0098742811305240a580668003000404540878002191a041c0010c2501fe00085de80db000435c406198ce04c202cc35b1dee0d62023c06b03dd002625790730439001e1008a8c8003001c0ca8000800f016404f800700123e5c4ec4009813e002451b885b013e001c00083391446002451b80b3147a01642b58459008e28d427c91370a5a162c0e882791389011e04f8009146e00040038339144601642b584591be2196c345841b010e271424e8a068003027c003800100c2027c000807f147500060008009008e020c0368047000201cc0e2840f0822022452f8a1d14a2080c1b588c6811301fc023406d808e00040e2806d0622278a036c009038a0004039806d18fa1c9c21e406d808e00040368311143901b602380010012016403681a9010501b602380010012037c074806d05d21884188864b14b2273c5058727011204ec04889f080db099412c89be808f00040e28059081a01b40d38411145a275c5078a2b0402011c513839303521c9c1ae89e91d8a281414088bc808f069c5168001038a275c1008449141e02544e1804701ba281412c80870d223e82023c1a71386001c7cc8059034e270c0038047145a00040e289d71f42186c34580870226281204ac265027603541b78f028113104402c84f9072606a405183590032039c1068ebd05fd020e1888a5880ff0c44000c0890012027c003840b00fe285c4c38a11082201941978a1b0106284c4e0833f16ba0e1450f8a150002442a03fc089012a111c0e28009013e016403f8991131625f410184111326025c3118661156637c41c2898f056a25ea04bc00700b20ba47d6825912f63e744c1407f8112025422381c50012001c03f89df03fe025c34086251f5a21bc4e540978012001c1978a43222603ea03fc09f000e01fc04b86dd1389025e04a81c5013e022403f89d90e56188c3308097070a216a04bc0890f0a025604f8007147633b44ca4089838a027c02c806d01123bd451189d700ca07ec04186811386283c312872b145902260038339131101b60048007067228a2004c089061e0024068809b0db6001a004c0d10136025c004808906fe01642068455012a265422c8987027e1d3c036897f0a9e1b7c34e83be81a30c34044409b80fe025e04f80951316021404f80951316001c00480eb075a0d3c0938154812b0c3c044c09f000e01840d38007011233b44c44089834e0c4c0ca8a2c8013001c00481a10012041c00381330026025404481850eba1d12044c00902660eb404a808901a2001c0238059144e07ec33e868f010e038c5024095800e016404a809b012e2ce46e88db71d3e06741a0817b144e05f4502419d881e102c20683e312b504ce02c81331f0a01640038047210a069451382730339069600380471df63e3c513819d940a05f40fd4133831e001a083c09f000e018619c8a2280130eb40038059001213e403080471cbe034483b812b031e4212068c007008e016427c8e5f0026037c01380d10d821d1c0328b2c81a3426c209407f99da001a004c00900fe034418689ce81a3027c7fe89c480ff0024187897a80db116423c84928013067418683ad061e069403f806d00122652036c09f000e0164004898b00da005c04d80991dfa) (ReplayFast.packedGroup 6 0x37c27c817a8107030434c80828293158c088800680370834572801b00c61c7c1068ae50036018c1a78249039e0834572801b1eca08b438d8cc51a8a1d3c6a18d1b189e115401e8b671fc6374c30d86bf1f16123c260401b841a2b941078c97039e085c6a18471189e006c1248d45089e37d46ec8e03043201040a480810e0a01543768b67071a3fc210cc20d15ca083c6fa8c4f039e085c00d8d430492000c56d84311d2a37441c681090d9e428c67942178026021424d9069085a37647018749160e134a107c20d15ca073c7b2420d80e6019a011cd5f00462bea101cc1f154d08061e08e6a83e700f4624403b807600e480941979c7e0ce419a82011de207cc22d8b91092e332488181968403116c3a78ef103e601442b585691c7e0eb41948337066a0ce45c884970f3a33246e086b70782003c0088e5b0376440c15f83e305ce080439b84dd012d08068a281c511d507ce71682c70ad638fc13e8329066a116c3a7894f03e6125c0fdce271fa907ce13e81c7182e0f8c21781ab08ee1cba0eec75916362eb410f8bc283873b3487941bb8b920aec7e040fb81f6367c1c38c0282ef098c40240e984de402206ac2671185021e388877307e60fb2018c3c51cb5000e0018031067238b45994031866a0ce404380070392000c62f8ef102be2da45b2836f01d23bd40184087800e000c62f8ef121ce3bd4018808701aa188435e833916d20e1c2c8878d16b2422c1ae8d8f0fdd035613580390e3221c439a4087a1ce0ce45b6400398be3bc48738073000e00cc06a8ef500620cd40dd81c904d60ca40438d4f193a00846428003059a2ebc30d8d2b1b7e3d8a043c00704d600cc1128f610c4617940438bfd1e1a0e1c6974087800e3d8430f8e330c363754112826b08a6072401980a902f205dc6408a1919320da4697847109460d5c141831f1c8616cc27486fd09b2021c2f4400384d607240198d4f0042352c6a282cd02f2188c18385f91a56000c09c880c83770cd487381bb1c5a31520ddce2d1dea00c40548ef1000e314c6288b89070e1644178842701aa3bd40548ef121ce06ec4468e730ada222c24888608377414c3ba40d59dea03520bac44f044a156206ac17518be3bc40188335065238b400380d51a720e1c0e140d5800e00cc05480d509d60dd40dd822504d63d6437c8179190211c41418d2e837731446298c19189606ec1a841c381522fbc6268225070105d60038ef50062439c69e83350652352c69985f504d611a462a403182ea2bb419a80071a9a00c41948d348063439c6a98e2d0d0a315c7788c5f034a00c20bac1751c5a315a0bac1c9066a35340ba8d510672116c5b783291a6a0cdc6a981830e9e40d20bac3351a9a001c2248201065234d4018c33916de00c40bc855880632dbc0e48429044a01f46a94007800e00c419a8bd6806300c45f2833b000d00c60038031067a2c7a018c03117c60c44546803117c60c0c5ec8085157e3da2018c175151a00c41878bde806305d4546844d05da0b7424d856b00ae00c45ce845d21b643640ec84c708da206c00782bf178e1bac5de417582ea126c04282ed2272042c86083c5173a11645ef822520c207ea0bac17517be0c045ec41758822001e0ba8bd7000e083c0ba8bd7000e436423c8bd9060a3fa454641759c5a001e0ba8007151a080c24d400782ea001c0188b9c82eb001c5eb8be302ea0c445464175841a2f645f081dd163e001c5eb81f3173a070c242821702ea2f7c1bb81e68387070c0ee80070689085e5ce8217090a05d40f34217890a085a106c1dd163e001c5eb81f3173a083454681c317ca0c0c1808be317be126c2b5883303f707ec7bf420d860a2f5a101c6590109001e0ee8b1f173a2f8419b8be5000e060c1948bda800f08345f18203000d083622d874f1de240f20f9cb9d044a08645f241dd867e07cc0ee833917ae42bc5f18229041a2a32114cbe3007e43bc1818bd883e70ce45eb8229173a00f45f08be500ae20cc2c880b30cc6197c32e86250d7a38cc3c88bbd03e60ba420c822d0a9e126c0ba422986722f5c2fb820f97c60c441818a8d02162f620eecbdf06722f5c1878301151a33b45ec41c383863dc40ee8ef117ae2e7403e820f1779070e11481c3046a08ac76f87a71e8108ae2cf8063200908a673086ff0c4e2f12107c03d08aa0cb419d833f17b62f8458f808f094e087c1098b5b0bc218dc1f786611fd907767b8817521ce07720e1c22d177a070c19f8b1e83873dc43d28057173a2f8c224833b17c2070c32d80b30451070e5f08f71173a018c0e18dd321ce2f5c10784cb0992169411a8b70841f087c046857d1efe329412b817305ae0ac41074229a1ce2f5a0eec33b067e0cb458f8bdb1ee22e740ee8219843e01f45de41dd963e2f845eb845503ba079c2ac861b10660fbc6ea845f0b4e3c3c3518bbc842f3174032832b1fee2f8417d848706d62f72101cbe5066a2f841948bdb18be080c0c18e2d1739080e7168174820309dc294403197ae0c145ec8479006242a45f24031842e2f5c1878bdf045211540e480310da2198c31282191efe04041018bb1045a2ef210cc22104322ef2114c411106508665eb830f060a2f7c5ec8479204608c42d684c719aa08bc73381b0842f01cc10ad0af00cd08361888bd684072e74110805708a61b5c1068c211066)) (q (ReplayFast.packedGroup 6 0x17ec31286bd02fa08146948b83108e0bdc6058bf9021a2f020b1c19b11aa359c468401d9aee0b5c3b782b104a23d7c15d809b0ed608ec068801d02c6322a00ecafd09aa057c3e2865b1ba600741528f868477001c629826b1aa108ae0538fd0845336ec8558c450ad22be210cc4af045e399c589421780ae02d412d86d6841f083c2b38d88841f14042548fa683c7078c6058bf106d630020f1d0f9070a45ba059c76d01aa02cc5a241c7996a322a0dec3750d25066e45180a711d2066c43380c3104e23943ea88cd036e399425f8aba8337239405388e911461f548ba88cc830f146c064416f904a01dc3e94133827214ac03b849b010a2c5a097c04f1dd9042e00d837f000d03a61f183e103563b1a071cb8d043e339a059c25d166102b60098dd91c061d0200ec0d1003902565df801a803b31c41348ba2802b0054656801d0a4a1d3c10b401d802a32b42168e031bb2004c0b78d9b20ae398400e8741035a0b1c878401d802a32b46cd816f20ae004c21687eb08ba1e746ec9044802b004c3ce842d010a196400a8cad1c0637640b78d9b0ade1da482b85331e2200740d6874115b500766ec879d04a20214009842d0cb2005474b8ef10912062400e840507fa2e9c4928931124224bc0c38934806700cc04a83c7010a00aa019c503006600ac77883ad0a0600cc099802a812b2c9401c8b3c80672c8459a8033173d024e546825f012a2b42037c00d01c5002e056810b0126002c0f183371d7e02cc10f8cc700de10a42cf8fa704f20ab4196849f087212a440c8363198633040cd8e0f1e6501be056810b03c60cdc75f800b012602cc10f8cc700de0bcc074830d003503a6121865f0d7a196c3458383043e04bc074842f1fa20cb42c58cc10f1a32e42828cc306060f3465f834b07160be2074c21f037a330c1818cbf065a33041758cb9090203a20decf01060632fa097c4e709d613b46618cb91e0209bc65f873306162b12037c45700de31146dd85a520d2131a037c32d1982023c121865f0d7a196c6ea838300de330c79982eb093e32e480e81c70b4a0ec2037c32d198237540de849f086a0c8409783cb09da3dcc0378cb8837b115c80e858b0b4a1e347ea8723197104be1968cc11baa11540dc82dd06421ad41e5846d226611543be851304c2162c65c8fd11bae01be13780e9025e363c0378e588167002c0568c29011a042c1968c4b094e024c62881e3066e3afc0598c4d055a10a4121865b0cbe1af41c18451037a0b7410c842f09ce3f4427e858b0d6a144c2a78cb10c22306423882f2816700dc1b5810d1baa196c17780b3088e083c214421981be0ab4214835f04860f2c85841e383c60cdc08541e3800e02b4085809300163afc0f18455043e331c0bc83851fda198c2fd82190852163488d879f15890866003821f198e05e422f80951972034c12f821883c702b408580930016078c22f80951f4e10d45c48c511d7e001c61b80d30eee08666478447041f0c6417941e3815a3afc005809318a230a43d28007021610a405986b10cb630dc6ea832d18963c3c1e5908b0e1103fe07f8fa6815b042c05681139f4e09dc07fc4351e4502b60858e2d0126002c19684631ee23dac003803301fe05e40568d1d198e2b9c6978d4d094e37ec32d821908a20b740038cf5060a078c6938485193103fe085846301fe0b4c0eb40ff8016042c2318f6b000e38b40498833065a3dc484984cd093e075c0ec8067188a095c136800d01fe00cc56e8d1f1a46345c65e8cf1088a0b8404781bd09da034c70f85db04fe07bc64840ff800e452c63980d31075024e19d810a8017042c19d810b16960cdc5af80ff16de11440de8b690706083c00d832d16c6024c253800b0226196c32f86bd1baa0c84114810d07962d942828dd704de03a43ab812e84532d7c5b7845105ba2d6427686b508da08a412b8b510ed908a65af8b6f08a23bcc2a7861117d1044e5af82ef156600a45998dcb0225002e253809316d22dbc5af89a5000e37ec32d86630cbe375435e8321021a0f2c5b2908b16b2034c131800b0f05083e0858b4b066e03fc1968b6916de2d7c5a58b63041e001c1148f6d166508a6253809307062acc32d865f1baa1af4190810d07962d9406f908b06be2d647e8858b0f19083e5a58b63094e024c5b48b6f16be03ac6fd865b1baa0c8408683cb16ca083c0428dd9157e0d6a107cb5f16de37ec3318625041e2ccc5f58ce116761a82107c20f1945086613681d6841f2b3c08b40ff81fe3ec459940ff88be0cb45b184a701260cec19b8b690b3e2d7c22a803d0b4e4194107801b06ee0bbc32d8dd5064204341e58b651dde001c07f809516b103fe01e845506ee0bbc33185fb04be034c07f8139010a29aa107c7211f723c2c5ac82eb16c9042e10c810b041e2d7a085c219154608a41158a7502161c52115c31104530bb410c8aa316d63fa422e90c11591086655182191f6242ca10cc219041e3aea10cc23b1546086413681170452088c4094219954608ec115822319721144131821884770bb41148aa320a211748608d948457373c7e442298a0e2a8c7f486fb02162ffc2348d571b9e095c75d8007043234ac1818d4e8433088c4fb80011971083e7168aa2841b104400d41cf9ae2400a026c04d02b210c4711404d808601340ac409584e213ec04a852e82f7) (ReplayFast.packedGroup 6 0x3e0429585cb0776015c46d81350a96063c744801f12e60274214408985a2022205ac8e705aa022603188648103018c061886480c72354040819b02e61f4c28d81b5014e239c2e583f30a16310c41888e1118a018c41282c7116614ac07b805707fa02247498b8e80c7020416380628103029c46a817311ce007c04082c7118a1f4c28d81b507e6089c30685ef016a03c44128025878e0cf401240f181e60ee40a140b58fa619640b781868103007c47387d31166235407b83f3010219642098825075a050a040c8e7116623541f981730fa6146c07b81810c0e1a7c1fe88e11d22236c032c9630379018e45980f1027205cc0f4405f80822afa026cdd3042101167958d68804b104c06181390a9e04a44b1802500ce092406a8dd9008a393485185710c620cd476f86e5049e3c44631804d04ae2bfc85f8279047a3cac738843100660fa402f80630042057c26a82e5044a3dfa031c89b033a23543e788610eb6236202fcd3703be2f34157404d80ce03542b88f11025239343728631214601146ec8249004a258c20980c3169e0ff419a850700ce3764795804d0f2e08e469b81df179a025a026c3eb07fa013402f88f911360a5c692405f80be231c46a81a711b1017e26a81cb05c9013604b8935126223bc25f8020808b0054656857280871d941128600804b373c0264017802e32340128daf008602040328d8d008a0c0c2ae4045802e3d946464025802e3fa46464017802e1c7c0228d79010a04e40a780571aa6034401280fd1b3e03546d7830316ba3632012cd5303fe03546d74017810a005c08a8063196e01946c6805f008a04e458983390049005e08a8063196e01946c6805f008a021409c8b131aa607c40688017004b354c06881f100ae07246b28d791f5a03f430d8d9f1b7e009413f8281016a141439785d6802f0ca408a8057172a047c0bc83eb0032005c6c8808f0bea07346cf821f05e233bc2128427057e399c61d411f866a36b208ace83008b04547788daf1b520c1c0228d8c822b35e46d480d5061a36ba084ca8507122ad2057c2f905f610bc88b40ab94da07fc0fe8a7e810744f4298401f810620d400f89150fc606a448340838106030c06540838106029c48e40838156243c00f8915075e020c057891a81071f8c0da890f003e245432c812907fa23ec48c890705b60e3c0ae8082815f243c00f8915075e02ac3f18535120e402c06082f50d2e1a6c363868710a616e41a340ab921e0fcc2c587e3003e24543bd87790346067c091811f024223ec094891b0a1601647c88841123202bc05583fd0ba2104c48384810c360bd46348d87093236142488f8a803f042400f8835078604f2084c90f003e20d44b1801f106a0424479891b0a1e0f0c20980c304e61b0455f8e3d09360b0c02080b50942045412c80df086d042600f88350786104c1f587e30186032c0da82d3058e247455f89010e7203ac2bb8e7f123615e4429401f803e0b540a283c10fc6243c48e891b0a160b440848132828b39ac00fc14511e6029c09c82d70292152c6c78e17003e08d40dd4145814e247406582c71202056c0a288fb02fa194c30784df121d051609c8145123606f61e08df4828b029c48e80cb028a243a0bec17d1c2d052647d8299029105f611f82471dca24020b1c6d7042e099c0be411788c6161a043c8591dc220da02cc2730272030c1e183c71c5a373c20880a7229a126c02c86fb17fe010c87a8f651c06376446b8257058e39ec213880b00be29cc7b384cf126e35dc0b18d2d010e0a7c44189490fe6250c4a281b50b962372043c911100225b44ab89710e52222a02cc27301860f0c1e38dcf014e376c47a8e6d07360164163827b082238b4043829d0436202a043c273078e029c8a683c31b9e376c13d8e2d1aae104408b8937018623d4736839b00b209b41638257027235dc0b18d2d010e08f43e680470846389c0ec83cb00521524541863f037a3422043c5c5046a0f9453d80870a922a0c03c8af70f262b5a08bc27307860f1c6e780a71bb623d4736839b02a2049413d914d082238b40fc823b06b617141188deb07ce08d419781171b923a8c084411782c61c3c5418ac71d46406453d405984f645342088e2d022e0b5c0e781f900b208c416241cf926e15243878a83158e09a40e790210f7d09ee8498fd108c615342c342739b9e01346fa426181c607741c28b4c84bb2f542194143816201dc0a142218e1e0d5455541a789a2069a06ac015093502ce06a80b30eca09743b340e3967e038c110822516a5094e76e8d3f003501ae119806b0e9506a61d981a8849f14f4142403d835a1e52017c03d005d007e00f864e8497117424a423b835e0e5a115c2ed0f89086667283e28043093c010420f871221da102c1f5161107e61ca8cf2838f13f41d0410d829a04341c484d4803b007404241a5969e0a240dd41a185aa0b441648fc104a6109c832417d84ba09a45cd414d834a071c0ff81a0821b001c08681ff03f22e5a086cbab03e22eda00ec8711bb208640a6814f1ee2083c03984bb04520f1c1e180c321ce10441158e5b1b4a35dc053832d003a095c13e82c7208a08fc13f816302fa0434400896d12ae25c44b385cd05ea19da0bec6510d9a12f4444894d1dca25ba086cafd075a19c43158317062a140c3e2865b0cc6197c6df8dd50d16)))) (q (q (ReplayFast.packedGroup 6 0x29c7e88f5f01ba3804845816901fe36940128015124a1fa4477887b0d4a03b207fc0d9067e0374053816904923f447af8411065a3804845878700fa0cdc80489230ce612d40cc800a81bb068406e80fe82d3029c849824901b23f447af87a90f0e0cdc00e8ce281ff092420882d51fa2301a06cc78701fe090419b833f049210440b480a700fa036400588ef0e0620cc0f287330e1d03661208337049205a40cc87171c2e0f0c06c4199814e3f44849832d067e092420882f9048a08644918198848b0d6472f84e506360b5a10cc0a721260be4196824908220864123824f033303b41228198849f0f1c01281111b49091e05383ad01860b241e4802507a22af40ff8080848b36943998b7e848308a4124416981fe09042d282d502c60924756833702d2044454783c71b76338a120c0ff02c605a41248733066e311484982fd19c5017e042805f21dd08fe1db8cd084772fa44608b8a844f31d46198dab0aaa368210dc0d122be09a45cf42178b5e3952108c1b3036a1eb2104c3c701aa05620becd8f14e205f41e44201818602120f9cc2704462cc201dc24904e6423403380d520fd00be0f9802f0075004e009907080e3004c03841fd802615120fbc013182d033e00980ce83e3004c2c141e980261d320f0c0130e81009e009802683b3004c21f415d89da1b6449e4149829207dc0fe8b968293409c54240b5816a315a090cc4704d6348a04ac0951066308476a814881932a8406380c915da057455a40c9a19a032205eccdb024202f20e7cf850005073602c808483972afc17d40df81be01040448efa837f18541958e57097208bc77383dd073506f631e80d3127a13b40f081be80871d940218770813b027467f8ad319f906ee19c8a7483530e6475841a785363b4204fc09f0da1067e77a8c2a833b2d343b0862c830f15dc42941818c1241e4188916682ff0cfc53b416f94ea2b1410f8aa6821b095c07f4109867a1392018c10d006205fc06a816f021207c455c8389150d04260848aa882df05fc0b78aca82ff07f40fb8fe682df04240aec1f1158500c60868bb302de1e74003809502ba02146ec803082fb363c1ae82e682df126c086415d9c160e2481c415b8aa6066a0abd06f02e104de09b8b0682930f5c1af41478916123c0cd4145a1761504063856e80d301a4164814520463a220a2c2d508fa389c0b3839a80d3063c79d80691f9639642428b0d05fa0bec5478487045e108c7c184111b9e0b5406182c91c4e0b4456c83ab065a2c3a06bc0d70489047e08f8f76820b0cc40828fa2828712dc7a1872100cd04ce3aa8ccf1615000613180008253322c632830318dd048e2cf845f0d1902f605e8c548243099412c8bd2815702ac670411984fa0b1c78440c583060312064d0cb2069031e06390af1be9031e06a80c70f3a42bc6178158818f116424d856520d21e22011c023000d00ee01d8b9e80ff05e47b68006807b01f40054025804a195c00a80a7007a0b4403f89351006244c46c81cb1fe601d424782090c5e180c2c2820112d101fe01e82d1004a195c00a807f040239ac1d680c701922544492811d118e3fcc0e5848f028d032600a80250cae00f403f8201018e12fc0db85cd01823b8c36985f101e20332063c90d0352240a03fc03d0fba009400a82011cd61fec1d6807e807b029c0128015007a200c3ee8df5075a0f043fd807f8fea134417a84e10f9e03c42c986cc807b009432b803d0366029c00a807f0b9a031c48188dd1135031e05884bf0efe3a74463407f8cae25640d481bd12d100f605380250cae00543e1888d036e173443088dd110900960128658802b01fc063801507fa196200ac063002a24c4090803c818f0054498806312da0a9405387bf0a56126c305407f814e25ac4b7812111120fc40ae87ff12aa030403f8840807b20440888ff3000d005600a896d00c600f414f812111121ffc00f80b1093635dc03c8ae910e22daa01ec2d312de00544b680630ffe25140638851055203244b28e171b1e09b4116801f093635dc17982d312de251403180c710a20b1c4a68577024222240ad87ff002a25b406489651c2e08fc1598653026a152c6c782a9036a08cc11a81b1007a37cc1d6858e8193172c24883b4818f005403187ff024222240da890f0162031c1f58413075a0f0c6bb895512ca01e449d86750df9031e0908889058e25340ad80c880ff02c44874015824222243ff801510a237d400f83c1016225940638954802b018c3ff8079024222240da8659078e1c2c4a282db07fa25544b580c10dfa05742f4807f0232048c0ab8965002a1c5a090c1210ffe030c4288077036e095c4aa86fd035217b44b286e3040225b415382d512da41043df8d770abd0486168893081931ffc0da817f0c1a17bc064807900c5047e0618dee822b1d440618b26815f0e4c05740fd9b922a0c2a48389070e459c5418af50a9103d61a986f105fd03ce54f8225164503c6078807b00f21eda078c7cf00ee207a05ac4211aa5027604e8ad515ad027618283111a0502260618796810322dc45488a7115e22c429c88ac80c7020441288d5013a22fc04488b30532018c43280f5000e0b2473188c51d8209040b78ad0813b027404088250fa637d41e088db0352232a04ec06310ca02d446a808911661444040882501ea162c3e981b70336) (q (ReplayFast.packedGroup 6 0x1540678d1880df0cbc5af803d0c36347c02d8cf1006e348462390bd0372095c12f800701be346417184f30d6a3c7424f8cbd045e399c6fe8e62807b00dc6908c47007a3cda036c00319e2000400c801d188e42f468b806d16be01bc65e807d011e00e403f407d80fa186a047c1d304be01fe437800680fb000c0008019003a3402037ccf1003a311c85e8e6f0146001c0b980d304be03e409c80e680db000c0008019006e348468b84a305c233c400e8c47217a347c0dc8a0d006a023c0378cbd00fa186c311861f1baa1794719831f1afe02dc7a98e43098a03042ba81b5019a136426b86f70bd201b423784ef0d6901f66238f37045a1352037c0030032311c6788001006e348400e90bd1a3e01bc725825704be001c02080df00b63464279863880df085c30d405b88de43bc68a403d9eba135201bc01d188e347c19f807d197a2d7c10080cb006e095c1248ead0822001c0bc8d1c806f2d7c32a861b1ba60cb43448d16803b007419f803c803b311c85e8b2b0a3a00fc737809901460cf4003817300de08b468e802709aa08bc76a80e11a3233c412f8c6a803700741244019839a0002001ce2d0002000c741800100323bc40e7857300360cd419c8329006e066c103823b018a089a01bcef100060ce419a801b18be073c2b980850652030c6ec814d02be0da42c88379006e1e5c12b810709423e1c02d40379926312c0fa8d30803300040018e830002439c0018f851de2317c2b982530042066a000c00115ba006419b8aea8033000456e80191c5a2a9a00cc07f0032085401b800115ba006423280eb14ea12ec0e4809f158a12940468fe10d6618dc12b86350126000456e8335022a0ca45738ae31e662b8200cc1c90032071457680eb14ea00d425d809f00022b7419a8329155a3c6c570401980022b7402780eb14ea072403f8e3f003200dc3598ac481d7000419c8adc813f000456e83391d7101fe0008add0376000456e833506522b9c0c18ae0806f08b421e401984ae047c0d2400180022bac19d801915da00045758ae70706029c01b8257067e01fc5538f7f01ba002a03fcae700322bb40008aeb014e0cfc53a832d15c2023c1c184511936002c03f8ca480330854574801915ce0c341064019806e00641c28279000d00de00080d915d500660008aeb02260064573800115d6117c2d58037154e1a8c0b78f7f04ae036201bc01915ce00041a18aea80330064000833f15d500660008aeb003201f40008aeb00322a9c0b7810d1efd006610a8ae9088e29d47f6865f0d56198c2f3800115d63db400383fb02f2162c64d8ac500160702000c0011b9e0bb404f81e714ea00dc573844d09762a9c75c821900322ab41c18243170e19745688e331bbe0adc72b8ae0813f00040c78b5700cd00de00084bb01ea0cac57080371f2a064455385a11566196c6e98e6f158a1c3404f8e451efe162c158825705ad00de0008dcf01ea0cac57084a30002043c53a8e4715c6023c32d8dd506420f3c18f86630bce00dc1f580eb09762a9c75c8b7d1e1a030472040f581ea043e19e816706560bb425d810f15da0df430a801a82cf0cf40878a750002391c32d8663065637543128ae1011e43fc1e5908b06ce2a9c0d28e4a821f0004176850702f60cf45538219003103d6571836500360bb4650821500021c3c13c85a903263d1441e80f480330bb40f3800109762bb4064821515d2018c0a3870f061a006c30a8411161a196425c800d0032043c0b3875c80030bb40de80011f622bb2000c1bd000e2b744c2821f14ea079c105800115a209b432081d6843f06f42fb8222837b12ec10f870d045a12ec10f8eb90e1a2a9c38e82310132019c0038add089a0b7455b8223042a131c57681c5048237ec3c0865b037a33547ab8ad0843f2a9c0038add047a29d410f8219177640a4064424195ba2bb4650838907060df40038ae7112e006a11ecaa7044608545768add2052001a111cadd047a2ba4033822316ae01a41818ade847b2ba4114c0251aed088e0038385067a2b9a10fc0eb043e2b720f3cadd03ce03ac11e821f870a090408541e7843e2bb410a8ac514ea088c56e8007045238445538219087a079a114cadd14ea2b1411184a5006e087c576821515d211347f185e11ba61afc8a1830d07e608a2120c41115cd08a61068ae6843f29d45628add1f262b9c1208007047a08a410f8aa6847b2b1456e8a75047a391a120ca75158a2b746fd823d842e196a114c50706ce328210ccadd14ea08640638aed045a2b1410fcfe30d6618dc6e986610d7e2acc28887908433121438742179ba63f8a0edc08501c6451457841ad8b9612340d685bd0b723f342ad41ad8b96138c36686cb0dc61b1c10b41a384b20272071c04301c60e0c5a641998916173c1de81990daa1ba440741998be6181449481a312e903ee0cc8b4c81e703cc07d8c0d1b320dd46d64189835606b40aa818903b5080e0618b0282bb098c0ae40918b8e024200bc017163107f61388f748003112c00041e58f32058a04dc287013506962158202834307f41474107889e392c0838700833307741c4804282a32de4632821f19ad049e47a81511bb6049c0f7823c82073f4408184cd095a40fa0b4c1f91dad037664d807c81b303647ba80dc81ff08d40d240dd849208a419b832d067e092420880d90976) (ReplayFast.packedGroup 6 0x2c5c20881cd010a37640448dc918be0532019c017000603b401d85cf0056029c44081b5006623744954017814e036401f80c30076000c29580ed0916005c42187252096126c6d740178076000c076802b033201dc154803b0006029c2958a6f0e76005a01fc0c30076000c076802b10563f1c0cc403b805600ec061883f0006029c49f90490a56021424d806300ea058458b403b8006029c49f90490a5621f41f9803b0006126c0b08daa8077029c49f800301da104424d8161047d00d600180ed005600540cc82a9115900ce05388b68057000c07680a70fe21fb43e5848d093600ac3e080c30f621f5c21d84bf01b2353a015c02b014e1fc41f987e8805703b43f687cb091a029c3f885cd0fae00ac25f901f0f621b2c21d86c7007616641d685b70b72136a018cdab08223342015c0a70fe21fb43eb84bf01861f04245901f0d961b1c2cd87e8804714dc14f848d0ac1002e01f87fc8007002c001841104e5000e0128013004600ac6fa908d00660514124854f027205540ac8adb041210c409280730ae239342b98c630f9a071c00184f503be2f34157825704a208e2015c023001637d41fe8067015a380c6ec83490311008e208800a80270cd4005c02508260eb432c8065014e021400582d1058e004c015827520f633e48378031124615b463f8755026621548028aa100462dfc19b812f045e00d2018cc451c7e1e742168e5f043a076a015c013001600942098065014e00ac3ce8197126e0d7472d87c704f900ae009800b058e104c32c8085004a01942b68c7f0a7600ac71689371ece245c01f402b92460b44042904517ea046445d822f0cfe24dc8a283370af5004e00582d104ae104c32c8085004a0eb4032854f014e048c2b3827904ee031c290852501161c84009833912820ca40078d8b160e2d548a280cb023600ac44e88150f922264108811d074900ae01580ab154a05e41f98a851e362a4a011c01f112a22743e490fb1131004e063827704f2048c12b80850026011487b83db11761852009c02f18c6078c72e806d00460b3415786210c960aac13f81370f1e215c35d80ca8017104c32c8085014e03640098939022204146e780690592002c2b380c71f0a14645838d3b003e00c444988ed11ee20ac0a087d68063451403f80008017196400981110592373c08289391e4a0364012841300ca002c2a08061124638fc58380110f3a396c0ed400b8cb204440348dcf020a3c9405380d9010a0eb403282031d8208bc11b82331616076c71f804f18fe2a84038808110fe02cc0054013814e03642098659010a00940328031002601443ce8359032e24da028c755088219fc49b8051067203cc8a240138062104c32c8085004a01940538567018e213c41e8fb121ee004c76f85c91b02162403682c9058209746be85488027019483e86590026104c2b381371f62029c063803101b202141d68235046e2a84072808f067202341648da2811b097404b800703ba20b2009c0310cb202140128065014e15042408013018e213c7d890f701262ddc046842708ca01b404d85c522c602645c9409ba0ae162404cc2c904ba1522046c83d109e07640d082351dbd004e2a08923085a02642118e8103f63f5415d80128063104c32c8085004a01940188541011a248c216809908463a0423a82951ea2004c2ec812d1bf102663ce84970126116c0b5408d8a823ec4046816d1dce024c5bb8f7b01d204c4197832900a5024e0d7823305250236341823302f900c607784130cb2021401283ad00ca029c0468489215e1e7404989371cb63d9c00880bf046638ac0b1803100c622bc45b88171156173409f40938f3a014474781630022070c72d867e811b03bc012865908260194053808d0ace20f47d8813705f2023c61f8465065207da047c0d90826196404283ad00ca088401a88ea811b19640428c7f0ada3acc29d903f065200fa01ec491007901fe0d18aaa80fb2eac1348c8a80f712343c5406f911e02c4403406d9cba078c0ff802280bb2a8c13281dc80b71ef425f87b880ab2c142488976807f104407e403d828e018a01cc91f11222022001c10b000500de03d80790f7500d642b833916a9009e76f913a803b0cbc08440199562089453f40058a1636ba001c00101aa000c00c8001000a2d7c01f801d188e347c43790ef000e345401c8fab192201741024005800a000c0008019006e348400e8c47217a00d4013822d197a00f43594027804e00040018019006e348468b84a3003a311c85e8c9109aa37a40ba87c91c26186c0da8dbf1baa0c7c7b186f6804f001400180010032009c65e80371a4212941978b5f011a311c01a801d217a1acc1098dd30c363cdc26a803d894a02341098dd30d7e18dc2f28257016e450c0b9858b05ae0aec15c809b03a1009e7ad80058006000400c80371a42007462390bd1a3e33c4036832f16be00d40138041000e097c72586230bca00f465e822d192213542388597000a0cac7028d1c807b311c1978b5f006e348467880270082001c12f86b2804f0cbc5af8cf1006e348400e8c47217a347c01e861b1ba601bc01384d5045a0152013c05b1b7e374c1978b5f00fa009c02acfe31979009e1978b5f006a08b40528c910b2e3d8c02a8d15004e072c79c407d8c7a0cbc5af80350d6632f41168e57014a3244158859701ae))) (q (q (ReplayFast.packedGroup 6 0x9400c800b015e2a2200ec0090c5a395c30a401980c600940048019097e32243c08d748033029c46c4007801a0044012854f09360024007907f0c3a314c0038d5110e200747db8339045e10f41358435012a1e0468f400d8022153c24d81cd1c5a3ec46e78029002e075c6e180190846003417e402984e610446e78fb11c5a073400880250a9e126c004825704da00a40008d4f000e347c6a88cf71a9200b41d1402984da01647d88dcf04e610447168011004a153c24d8dc9039a029c00480150dce2b1c0c08a83007e164413f82a0802b029c004800f1b1e03c400a82a1097e2c52012c54f0079008610080a1057e073411780851bb22c4c0a782bd02e2395c05383c30c32011416b401b80121c4a008c00300210066019870e8027002400c8b148023004c16a819b0936030c1688037010a005c00080110546021a009c19b0936003c053801300ce00445508e2d1b9e3ec4208801b004212043c78933072600dc5c08947000100860cd849b03021c3c2a48a830b220154404820f11f9006e0078aa10022002483581bf1ae6060454185910071004e0cd849b0012003c0e68e0300423b440af806f097e00e2008c009001e2b0428b400981b20b1c00480a9014e424c008854f0c220364007801b00ce00ec01281c91c5a3db473b84631f6209b4009828d001615240148a83013a0cec028879305020e9a012c0a701b20b4400d8067212600442a78611004a356201dc0a701b9002605390930022153c30880d9066e006c033817f05a2408c0098009004b029c06c90931fa2003c3c782fd0f5212046b583c320f616743974013814e326c08b83990f1d004600880a701b2424c00780030c220b4400d819b00de16c46b940118006029c849861101b2003c124801b03362a847168c9b1eda39dc2318117020209b400690650352049c38781470a922a0c04e80370f262bda007c013049200441e18d61066e000c24d822d001e009400d87068023004428380a70026424c7e8800f04660364168803b03de011c0068eed0e5d00ee009803b014e036416882c70022141c1248485003608cc11a822d21263f44007802502d2010406d826f1cbe010c2e1828b036218640ab4043814e0a442e481ab09560ff41f1404183d601340488e9b09fe172423084ab00a607a2009c22d001e009455180130022000c24d804880270044283800f004a08b40018c5f1eba0354020862d01f635da008c00f004a0044009822d008600d613c80a70069004e053909300220364854801b04f2121419b8a82802308b400780250022012c124804280230044009813d018e0044116800f004a07f40ce4013845a004c063800f014e00940918271009e0214587404b8022004c00780a7004a08b4021842902a2311406c872d108e095c025822b0cc618947cd84850251012e007822d004a054402b838508220612009c00f004a004c19b822d0085004e053846500263ee2008c00f009a029c0088257116a00440078025045a012c0ee825b1545013e05383c70a550046007804d002e029c0018235004e08b4063800f004a3554008801b033d0046063800f004a1c1a007c0a70466013c3c38e7708c6045c849826d001a003c00881ef1c2e0a2c0d8834907fa040a028c09d0a921e4c0bb817922d1013e716803b004a1854139404b80ba07cc05e404998ee056c3164025867a0074025803b046a08cc0fc80250092062c16a80b901762b6423f806a8093007405382d6804b08b419c8025018e0cfc02582d1034e012442b822d004a020c3c7404b9f56019a012c049045a00bc00e82350466013404885c901c203fc12a82871d36062c0f69077009e012c1a481f107be24dc012849b067e11aa027c3d90c51013613e8163002d012602486291f2a0cf40e68233046a17742118e8d1f2e17dc716822d0362011c09a827f1d361e3c01fc18115062b1c04e815d0a9100ee01d832f0006092c1968e2d039a08b42428ea280770cb4197822d007608b401f832b0652035413082290c5900fe0ca832d045a0cbc01dc03b06522c3a01dc22d065a0cbc194832b018e038c012849a806b000c295403395221522017c10505a22d5c4378066803b423400e82c916ad007600e82c703a90076846833905920b2c1638f79002e069c0178507215e0364019801d006a215c15b8220806b0b1c165883d05f9007603180a901961f2445285cd0fc2007444f4033858e423416481a7005e42bc00b88bb06722a8407f8485044100be19c82c7002e0b2416581e51176058c07f80d91ef207140178033006a147405a8dfb04d6196c60c8dbf060a3e344358e5918a500d6068821b04d20c441828c8b1cb231ba019c1c5000e034410d8311060a01f472c8ba0805f0b240658339005e0b1c00b82cb03ca22ec0b180ff01b200cc003805702922294288889a80670ce415880f70066032444d40339aca09a4135812118aa30a417784a5009a196a018c0310f561ee43d780a70f7a016c3da84d100061eec27086cb0d8e166c3db40318006029c16880170f7a1eec28680310f72122c2ca87ae8063029c3de857705921eca015c50d0359005e00180ed002e00ac061851e8057005c01a8656802f00cc015800301da0edc01d848b2092005c053852b10be126c1f980308057000c07683b70076122c82480a70a5600ac03c849b19a2) (ReplayFast.packedGroup 4 0x360008005049a00261e180090d81000600780a7000a00040cd801f0fca20dc48f81b7000f173446e8908800302140008025093602140038b17014e0014006850b114a0aa441c400d800a329c32b4007801a00440098031000a0b4400f88150196173c00388dd105d004e00282a9201a44f41264011810a0002006c00f010a0034000400f800a4512006c0051f8d002e295807a8013017c1e1812b07523fac8b9854307fa054a003c1b5036600c2002c011004a153c24d8009001a001c017862d045e036c00280851c06078401080c3057a05c41fe8412800b001c00880250012153c24d800d005e18b411780db046241fc01a80a7001e019c550801300c607e400280c3029632a483985ad057a05c472b8618800b0044012854f0936002400783c901e2363c15084bf0009001e05380110a9e001c2958007001a029c00880250a9e126c00482c705a200a4033800b003a3de400c861d10ae10440e582fb19b2078c00a4019814e08c40a18fb68017002419c862d0462009a003c00d002200942a7849b0012003c02680070032005c16380291542002c03183390c5a006c009822f046204ec5b98d8f1bb620841c8881c80530044012854f093600240428e0310e22afc316880b00423aba00cc0d100f9002e006800f0022153c24d8aa100ce)) (q (ReplayFast.packedGroup 2 0xac1f5816500f5003e053890a8013002c00681b500f2063405380051216000400482c7001600340da8079031a0014481850b11fe240c48281870dc21cf2005c00d0b9e0094053849b000a1f9c00582c70fb61f741db850b030e1bd437786e30046193477487d91dca413c3ef400b814e1f9c00b82a50015) (ReplayFast.packedGroup 1 0xc004819b0002030c0538005003e1f9448f80cb036a001a004c005003e000406180050196002c00681b500f20634000849b000a00240078017054a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25001 : (runProg 6 (evenMask 217) (s25001,get4 s25001 0) p25001).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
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
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 27] [30] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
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
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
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
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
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
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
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
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h84 h86 h88 h94 h100 h102 h104 h106 h112
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u112 (R u104 (R u102 Z2058 102) 104) 112)
  have u120 := (R u112 (R u104 (R u102 Z2070 102) 104) 112)
  have u72 := (R u112 (R u104 (R u102 Z2071 102) 104) 112)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u87 := (R (R u88 (R (R (R Z1231 u72 72) u84 84) u86 86) 88) u120 120)
  have u96 := (R (R u88 (R (R (R Z1234 u72 72) u84 84) u86 86) 88) u120 120)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u32 := (R u96 Z1606 96)
  have u92 := (R u96 (R u94 (R u88 Z1643 88) 94) 96)
  have u80 := (R u96 (R u94 (R u88 Z1646 88) 94) 96)
  have u128 := (R u96 (R u94 (R u88 Z1647 88) 94) 96)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have u23 := (R u87 Z1129 87)
  have good : Claims4 f s25001 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4887 u72 72) u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z986,Z6343,Z986,Z986⟩,⟨(R u112 Z2378 112),Z7160,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3436⟩,⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z5114,(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1343,Z6729,Z1343,Z1343⟩,⟨(R u113 Z2634 113),Z7286,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3670⟩,⟨⟨Z484,(R (R Z5360 u86 86) u120 120),Z484,Z484⟩,⟨(R u36 Z1820 36),Z6853,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u113 Z2955 113),Z7596,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3886⟩,⟨⟨(R Z696 u30 30),Z5971,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z2152,Z7023,Z2152,Z2152⟩,⟨(R u127 Z3154 127),Z7789,(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4396 u106 106)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4931 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1083,(R Z6491 u92 92),Z1083,Z1083⟩,⟨(R u49 Z2524 49),Z7185,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3493⟩,⟨⟨(R u65 Z237 65),(R (R (R Z5205 u84 84) u86 86) u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1404,Z6748,Z1404,Z1404⟩,⟨(R u49 Z2701 49),Z7353,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3735⟩,⟨⟨(R u15 Z530 15),(R Z5514 u106 106),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R Z1896 u38 38),Z6891,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2995,(R Z7650 u92 92),Z2995,Z2995⟩,(R Z4058 u86 86)⟩,⟨⟨(R u15 Z734 15),Z6043,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2231,Z7044,Z2231,Z2231⟩,⟨Z3209,Z7843,Z3209,Z3209⟩,(R (R Z4664 u106 106) u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4977,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1236,Z6607,Z1236,Z1236⟩,⟨Z2541,Z7224,Z2541,Z2541⟩,Z3561⟩,⟨⟨(R u15 Z309 15),(R Z5245 u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u94 Z1483 94),Z6777,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R Z2776 u38 38),(R Z7426 u92 92),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3813⟩,⟨⟨Z585,Z5586,Z585,Z585⟩,⟨(R u102 Z1968 102),Z6914,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u127 Z3051 127),(R Z7678 u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4168⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z6123 u92 92),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u112 Z2274 112),Z7079,(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R u63 Z3247 63),(R Z4754 u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5066 u84 84) u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1297,Z6695,Z1297,Z1297⟩,⟨(R u113 Z2573 113),Z7254,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3639⟩,⟨⟨(R u65 Z446 65),(R (R Z5304 u84 84) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6821 u92 92),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2883 u24 24) u40 40),Z7480,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3859⟩,⟨⟨(R u79 Z645 79),(R (R Z5835 u103 103) u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z2135,(R Z6973 u92 92),Z2135,Z2135⟩,⟨Z3096,Z7754,Z3096,Z3096⟩,(R Z4236 u84 84)⟩,⟨⟨Z926,Z6219,Z926,Z926⟩,⟨(R Z2342 u111 111),(R Z7114 u92 92),(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3372,(R (R Z4794 u72 72) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4903 u72 72),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z996 u24 24),Z6435,(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R u112 Z2390 112),Z7166,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3452⟩,⟨⟨Z194,(R (R Z5175 u106 106) u120 120),Z194,Z194⟩,⟨Z1382,Z6733,Z1382,Z1382⟩,⟨Z2647,Z7290,Z2647,Z2647⟩,Z3686⟩,⟨⟨Z496,(R (R Z5395 u86 86) u103 103),Z496,Z496⟩,⟨(R u36 Z1827 36),Z6873,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2966,Z7620,Z2966,Z2966⟩,(R (R Z3988 u72 72) u86 86)⟩,⟨⟨Z704,Z5991,Z704,Z704⟩,⟨Z2156,Z7029,Z2156,Z2156⟩,⟨Z3175,Z7794,Z3175,Z3175⟩,Z4415⟩⟩,⟨⟨⟨Z35,(R Z4936 u84 84),Z35,Z35⟩,⟨(R (R Z1098 u24 24) u30 30),Z6551,(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨(R u113 Z2528 113),(R Z7190 u92 92),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3500⟩,⟨⟨Z247,(R Z5223 u84 84),Z247,Z247⟩,⟨Z1414,Z6754,Z1414,Z1414⟩,⟨(R u113 Z2727 113),Z7367,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3745⟩,⟨⟨(R u79 Z544 79),(R Z5564 u103 103),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6898,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z3013,(R Z7657 u92 92),Z3013,Z3013⟩,(R Z4092 u103 103)⟩,⟨⟨(R u15 Z741 15),Z6063,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z2240 u111 111),Z7049,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u94 Z3222 94),Z7848,(R u94 Z3222 94),(R u94 Z3222 94)⟩,Z4732⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5029 u103 103) u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1264,Z6623,Z1264,Z1264⟩,⟨(R u49 Z2545 49),(R Z7229 u92 92),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3582⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z5287 u84 84) u103 103),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u96 (R u94 Z1529 94) 96),Z6784,(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨(R u102 Z2787 102),(R Z7431 u92 92),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3826⟩,⟨⟨Z593,(R Z5637 u106 106),Z593,Z593⟩,⟨Z2084,Z6929,Z2084,Z2084⟩,⟨(R u127 Z3062 127),(R Z7682 u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4188⟩,⟨⟨Z864,Z6147,Z864,Z864⟩,⟨(R (R Z2292 u100 100) u106 106),Z7097,(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,(R (R u127 (R (R Z3263 u95 95) u111 111) 127) u128 128),(R (R (R Z4768 u72 72) u84 84) u86 86)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5074 u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1304,Z6711,Z1304,Z1304⟩,⟨(R u113 Z2577 113),Z7261,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3645⟩,⟨⟨(R u65 Z452 65),(R Z5312 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6826 u92 92),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2914 49),Z7485,(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3864⟩,⟨⟨(R u79 Z656 79),(R Z5842 u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z2140,(R Z6978 u92 92),Z2140,Z2140⟩,⟨Z3105,Z7758,Z3105,Z3105⟩,(R Z4248 u84 84)⟩,⟨⟨(R Z943 u23 23),Z6255,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R Z2347 u111 111),Z7128,(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3392,(R (R Z4819 u72 72) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4918 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1045 u23 23),(R Z6459 u92 92),(R Z1045 u23 23),(R Z1045 u23 23)⟩,⟨(R u112 (R u104 Z2491 104) 112),Z7170,(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,Z3458⟩,⟨⟨(R u1 Z206 1),Z5192,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1390 u92 92) u95 95),Z6739,(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R u36 Z2667 36),(R Z7333 u92 92),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3704⟩,⟨⟨(R Z508 u106 106),(R (R Z5401 u86 86) u106 106),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R u36 Z1834 36),Z6879,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2984,Z7631,Z2984,Z2984⟩,(R Z4028 u72 72)⟩,⟨⟨Z715,Z6011,Z715,Z715⟩,⟨Z2214,Z7034,Z2214,Z2214⟩,⟨Z3194,Z7817,Z3194,Z3194⟩,(R Z4444 u106 106)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4945 u86 86) u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 (R u87 Z1159 87) 88),Z6567,(R u88 (R u87 Z1159 87) 88),(R u88 (R u87 Z1159 87) 88)⟩,⟨(R u113 Z2532 113),Z7198,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3515⟩,⟨⟨Z261,(R Z5230 u84 84),Z261,Z261⟩,⟨Z1447,Z6761,Z1447,Z1447⟩,⟨(R u113 Z2738 113),Z7392,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3756⟩,⟨⟨(R u79 Z555 79),(R (R Z5569 u106 106) u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u102 Z1955 102),Z6904,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R Z3017 u106 106),(R Z7664 u92 92),(R Z3017 u106 106),(R Z3017 u106 106)⟩,(R Z4124 u84 84)⟩,⟨⟨(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111),Z6083,(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111)⟩,⟨(R u36 Z2250 36),(R Z7056 u92 92),(R u36 Z2250 36),(R u36 Z2250 36)⟩,(R u63 Z3233 63),(R Z4737 u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5039 u106 106) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1285,Z6663,Z1285,Z1285⟩,⟨(R u49 Z2549 49),(R Z7234 u92 92),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3593⟩,⟨⟨Z406,(R (R Z5292 u84 84) u106 106),Z406,Z406⟩,⟨(R u96 (R u94 Z1538 94) 96),(R Z6806 u92 92),(R u96 (R u94 Z1538 94) 96),(R u96 (R u94 Z1538 94) 96)⟩,⟨(R u63 Z2814 63),Z7448,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3830⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R Z5817 u103 103) u106 106),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z2108,Z6941,Z2108,Z2108⟩,⟨Z3085,(R Z7686 u92 92),Z3085,Z3085⟩,(R Z4200 u84 84)⟩,⟨⟨Z888,Z6163,Z888,Z888⟩,⟨Z2318,Z7104,Z2318,Z2318⟩,Z3317,(R (R Z4779 u72 72) u84 84)⟩⟩,⟨⟨⟨Z139,(R Z5082 u86 86),Z139,Z139⟩,⟨(R u94 Z1321 94),Z6716,(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨(R u49 Z2598 49),Z7271,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3654⟩,⟨⟨Z471,(R Z5334 u86 86),Z471,Z471⟩,⟨(R (R Z1762 u100 100) u106 106),Z6842,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u49 Z2930 49),(R Z7568 u92 92),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3874⟩,⟨⟨Z669,(R Z5852 u106 106),Z669,Z669⟩,⟨Z2144,Z6992,Z2144,Z2144⟩,⟨(R (R Z3122 u92 92) u128 128),Z7763,(R (R Z3122 u92 92) u128 128),(R (R Z3122 u92 92) u128 128)⟩,(R Z4264 u86 86)⟩,⟨⟨Z972,Z6283,Z972,Z972⟩,⟨Z2358,Z7134,Z2358,Z2358⟩,Z3397,(R Z4825 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4924 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 Z1063 87),(R Z6477 u92 92),(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨(R u49 Z2511 49),(R Z7176 u92 92),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3467⟩,⟨⟨(R u65 Z226 65),(R (R (R Z5200 u84 84) u86 86) u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1397,Z6744,Z1397,Z1397⟩,⟨(R (R Z2697 u84 84) u100 100),(R Z7339 u92 92),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,Z3719⟩,⟨⟨Z512,(R (R Z5409 u86 86) u120 120),Z512,Z512⟩,⟨Z1871,Z6883,Z1871,Z1871⟩,⟨Z2989,(R Z7646 u92 92),Z2989,Z2989⟩,(R Z4048 u72 72)⟩,⟨⟨(R u15 Z726 15),Z6027,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2223,Z7038,Z2223,Z2223⟩,⟨(R Z3201 u30 30),Z7838,(R Z3201 u30 30),(R Z3201 u30 30)⟩,(R Z4504 u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4951 u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 Z1171 87),Z6587,(R u87 Z1171 87),(R u87 Z1171 87)⟩,⟨(R u113 Z2536 113),Z7217,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3525⟩,⟨⟨(R u102 Z282 102),(R (R Z5239 u84 84) u103 103),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u94 Z1479 94),Z6769,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2745 113),(R Z7411 u92 92),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3771⟩,⟨⟨Z565,Z5576,Z565,Z565⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6909,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u63 Z3037 63),(R Z7674 u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4140⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6099,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u36 Z2257 36),Z7067,(R u36 Z2257 36),(R u36 Z2257 36)⟩,(R u63 Z3238 63),(R (R Z4748 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5054 u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1290,Z6679,Z1290,Z1290⟩,⟨(R u113 Z2569 113),Z7248,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3620⟩,⟨⟨(R u65 Z434 65),(R (R Z5297 u84 84) u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6816,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2870,Z7458,Z2870,Z2870⟩,Z3847⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (R Z5822 u103 103) u106 106),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R Z2130 u106 106),(R Z6959 u92 92),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3092,Z7737,Z3092,Z3092⟩,(R (R Z4224 u84 84) u103 103)⟩,⟨⟨(R (R Z913 u84 84) u86 86),Z6199,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z2331,(R Z7109 u92 92),Z2331,Z2331⟩,Z3324,(R (R Z4786 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z5087 u86 86),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u94 Z1333 94),Z6722,(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨(R u113 Z2623 113),Z7281,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3663⟩,⟨⟨Z480,(R (R Z5345 u86 86) u106 106),Z480,Z480⟩,⟨(R (R Z1812 u100 100) u103 103),Z6846,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2946 113),(R Z7576 u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3879⟩,⟨⟨Z689,Z5955,Z689,Z689⟩,⟨Z2148,Z7000,Z2148,Z2148⟩,⟨(R u63 Z3140 63),Z7768,(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R (R Z4301 u86 86) u120 120)⟩,⟨⟨Z979,Z6311,Z979,Z979⟩,⟨(R (R Z2372 u38 38) u48 48),Z7149,(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,Z3418,(R (R Z4878 u72 72) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4888 u72 72) u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z990,Z6347,Z990,Z990⟩,⟨(R u102 Z2382 102),Z7161,(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3437⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R Z5120 u106 106),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1364,Z6730,Z1364,Z1364⟩,⟨(R u113 Z2635 113),Z7287,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3680⟩,⟨⟨Z485,(R (R (R Z5390 u86 86) u103 103) u106 106),Z485,Z485⟩,⟨(R u36 Z1821 36),Z6854,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2956 113),Z7602,(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z3976 u72 72)⟩,⟨⟨(R Z697 u30 30),Z5979,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z2153,Z7024,Z2153,Z2153⟩,⟨(R u127 Z3162 127),Z7790,(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4404⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4932 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1086,Z6535,Z1086,Z1086⟩,⟨(R u113 Z2525 113),Z7186,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3495⟩,⟨⟨(R u65 Z238 65),(R (R Z5206 u84 84) u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1408,Z6749,Z1408,Z1408⟩,⟨(R u49 Z2706 49),Z7356,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3737⟩,⟨⟨(R u15 Z531 15),Z5530,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1897,Z6895,Z1897,Z1897⟩,⟨Z3002,(R Z7651 u92 92),Z3002,Z3002⟩,(R Z4060 u86 86)⟩,⟨⟨(R u15 Z735 15),Z6051,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z2236 u111 111),Z7045,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u94 Z3210 94),Z7845,(R u94 Z3210 94),(R u94 Z3210 94)⟩,(R Z4668 u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4978,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1259,Z6611,Z1259,Z1259⟩,⟨(R u49 Z2542 49),Z7225,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3572⟩,⟨⟨(R u87 (R u79 Z340 79) 87),(R Z5246 u84 84),(R u87 (R u79 Z340 79) 87),(R u87 (R u79 Z340 79) 87)⟩,⟨Z1492,Z6778,Z1492,Z1492⟩,⟨(R Z2777 u38 38),(R Z7428 u92 92),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3814⟩,⟨⟨Z587,(R (R Z5625 u103 103) u106 106),Z587,Z587⟩,⟨(R u102 Z1970 102),Z6915,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u127 Z3056 127),(R Z7679 u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4172⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6131,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u112 Z2275 112),Z7080,(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R u127 Z3253 127),(R (R Z4761 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5068 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1298,Z6699,Z1298,Z1298⟩,⟨(R u113 Z2574 113),Z7255,(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3641⟩,⟨⟨(R u65 Z447 65),(R Z5306 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6823 u92 92),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2884 u24 24) u40 40),Z7481,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3860⟩,⟨⟨(R u79 Z646 79),(R Z5837 u103 103),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z2137,(R Z6974 u92 92),Z2137,Z2137⟩,⟨Z3097,Z7755,Z3097,Z3097⟩,(R (R Z4242 u84 84) u120 120)⟩,⟨⟨Z937,Z6223,Z937,Z937⟩,⟨(R Z2343 u111 111),(R Z7115 u92 92),(R Z2343 u111 111),(R Z2343 u111 111)⟩,Z3375,(R (R (R Z4796 u72 72) u86 86) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4904 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1023,Z6439,Z1023,Z1023⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7167,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3454⟩,⟨⟨(R u1 Z195 1),(R Z5176 u106 106),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1387,Z6735,Z1387,Z1387⟩,⟨(R u36 Z2664 36),Z7291,(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3697⟩,⟨⟨Z499,(R (R Z5396 u86 86) u103 103),Z499,Z499⟩,⟨(R u36 Z1828 36),Z6875,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2977,Z7622,Z2977,Z2977⟩,(R Z4000 u72 72)⟩,⟨⟨(R u94 Z705 94),Z5995,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z2189,Z7030,Z2189,Z2189⟩,⟨Z3177,Z7795,Z3177,Z3177⟩,Z4420⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4938 u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1102 u24 24) u30 30),Z6555,(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨(R u113 Z2529 113),Z7192,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3510⟩,⟨⟨Z249,(R (R Z5227 u84 84) u103 103),Z249,Z249⟩,⟨(R Z1416 u32 32),Z6755,(R Z1416 u32 32),(R Z1416 u32 32)⟩,⟨(R u113 Z2731 113),Z7385,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3746⟩,⟨⟨(R u79 Z545 79),(R Z5565 u103 103),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6899,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R Z3014 u106 106),(R Z7658 u92 92),(R Z3014 u106 106),(R Z3014 u106 106)⟩,(R Z4112 u120 120)⟩,⟨⟨(R u79 Z747 79),Z6067,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2241 u111 111),Z7050,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u94 Z3223 94),Z7850,(R u94 Z3223 94),(R u94 Z3223 94)⟩,(R Z4733 u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5030 u103 103),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1273,Z6627,Z1273,Z1273⟩,⟨(R u49 Z2546 49),(R Z7230 u92 92),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3585⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R (R Z5289 u84 84) u103 103) u120 120),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u96 (R u94 Z1530 94) 96),Z6788,(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R u102 Z2796 102),(R Z7432 u92 92),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3827⟩,⟨⟨Z595,Z5652,Z595,Z595⟩,⟨Z2104,(R Z6934 u92 92),Z2104,Z2104⟩,⟨(R u127 Z3063 127),(R Z7683 u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R (R Z4190 u84 84) u86 86)⟩,⟨⟨Z875,Z6151,Z875,Z875⟩,⟨Z2295,Z7098,Z2295,Z2295⟩,(R u63 Z3265 63),(R (R Z4770 u72 72) u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5075 u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1308,Z6713,Z1308,Z1308⟩,⟨Z2593,Z7262,Z2593,Z2593⟩,Z3647⟩,⟨⟨Z459,(R Z5327 u86 86),Z459,Z459⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6827 u92 92),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2920 49),Z7486,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3866⟩,⟨⟨(R u79 Z657 79),(R (R Z5844 u106 106) u120 120),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z2141,(R Z6979 u92 92),Z2141,Z2141⟩,⟨Z3111,Z7760,Z3111,Z3111⟩,(R Z4250 u84 84)⟩,⟨⟨(R u87 Z960 87),Z6263,(R u87 Z960 87),(R u87 Z960 87)⟩,⟨Z2348,Z7131,Z2348,Z2348⟩,Z3393,(R Z4821 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4919,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1046 u23 23),(R Z6463 u92 92),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R (R u112 (R (R Z2503 u80 80) u111 111) 112) u128 128),Z7171,(R (R u112 (R (R Z2503 u80 80) u111 111) 112) u128 128),(R (R u112 (R (R Z2503 u80 80) u111 111) 112) u128 128)⟩,Z3460⟩,⟨⟨(R u1 Z213 1),(R (R Z5194 u84 84) u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1392 u92 92) u95 95),Z6740,(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R (R Z2694 u100 100) u120 120),(R Z7335 u92 92),(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,Z3706⟩,⟨⟨(R Z509 u106 106),(R (R Z5402 u86 86) u106 106),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u36 Z1838 36),Z6880,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2986,Z7632,Z2986,Z2986⟩,(R Z4032 u72 72)⟩,⟨⟨(R u94 Z716 94),Z6015,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z2217,Z7035,Z2217,Z2217⟩,⟨Z3198,Z7835,Z3198,Z3198⟩,(R Z4460 u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4946 u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 (R u87 Z1161 87) 88),Z6571,(R u88 (R u87 Z1161 87) 88),(R u88 (R u87 Z1161 87) 88)⟩,⟨(R u113 Z2533 113),Z7199,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3517⟩,⟨⟨(R Z269 u38 38),(R (R Z5232 u84 84) u120 120),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1470 u30 30),Z6762,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2739 113),Z7395,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3763⟩,⟨⟨(R u79 Z556 79),(R Z5570 u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u102 Z1959 102),(R Z6905 u92 92),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z3018,(R Z7665 u92 92),Z3018,Z3018⟩,(R Z4126 u86 86)⟩,⟨⟨(R u15 Z759 15),Z6087,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u36 Z2251 36),Z7058,(R u36 Z2251 36),(R u36 Z2251 36)⟩,(R u63 Z3234 63),(R Z4739 u72 72)⟩⟩,⟨⟨⟨Z87,(R Z5040 u106 106),Z87,Z87⟩,⟨Z1286,Z6667,Z1286,Z1286⟩,⟨(R u49 Z2550 49),(R Z7235 u92 92),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3595⟩,⟨⟨(R u1 Z414 1),(R (R Z5293 u84 84) u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u96 (R u94 Z1539 94) 96),Z6808,(R u96 (R u94 Z1539 94) 96),(R u96 (R u94 Z1539 94) 96)⟩,⟨(R u127 (R u87 Z2847 87) 127),Z7450,(R u127 (R u87 Z2847 87) 127),(R u127 (R u87 Z2847 87) 127)⟩,Z3831⟩,⟨⟨(R Z613 u80 80),(R (R Z5818 u103 103) u106 106),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z2109,Z6942,Z2109,Z2109⟩,⟨Z3086,(R Z7687 u92 92),Z3086,Z3086⟩,(R Z4204 u84 84)⟩,⟨⟨Z889,Z6171,Z889,Z889⟩,⟨Z2326,Z7105,Z2326,Z2326⟩,Z3318,(R (R (R Z4781 u72 72) u84 84) u120 120)⟩⟩,⟨⟨⟨Z141,(R Z5083 u86 86),Z141,Z141⟩,⟨Z1324,Z6718,Z1324,Z1324⟩,⟨(R u49 Z2610 49),Z7278,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3658⟩,⟨⟨Z472,(R (R Z5337 u86 86) u120 120),Z472,Z472⟩,⟨Z1765,Z6843,Z1765,Z1765⟩,⟨(R u49 Z2932 49),(R Z7573 u92 92),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3875⟩,⟨⟨Z671,(R Z5860 u120 120),Z671,Z671⟩,⟨Z2145,Z6996,Z2145,Z2145⟩,⟨(R (R Z3123 u92 92) u128 128),Z7765,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩,(R (R Z4284 u86 86) u103 103)⟩,⟨⟨Z973,Z6287,Z973,Z973⟩,⟨Z2367,Z7136,Z2367,Z2367⟩,Z3399,(R (R Z4831 u72 72) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4925 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u87 Z1065 87),(R Z6479 u92 92),(R u87 Z1065 87),(R u87 Z1065 87)⟩,⟨(R u49 Z2514 49),Z7178,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3488⟩,⟨⟨(R u65 Z227 65),(R (R (R Z5201 u84 84) u86 86) u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1398,Z6745,Z1398,Z1398⟩,⟨(R (R (R Z2698 u84 84) u100 100) u120 120),(R Z7340 u92 92),(R (R (R Z2698 u84 84) u100 100) u120 120),(R (R (R Z2698 u84 84) u100 100) u120 120)⟩,Z3721⟩,⟨⟨(R u15 Z518 15),(R (R Z5415 u86 86) u120 120),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1892 u38 38),Z6884,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2990,(R Z7647 u92 92),Z2990,Z2990⟩,Z4052⟩,⟨⟨(R u15 Z728 15),Z6031,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2224,Z7040,Z2224,Z2224⟩,⟨(R Z3202 u30 30),Z7839,(R Z3202 u30 30),(R Z3202 u30 30)⟩,Z4512⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4966,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z1174 87),Z6591,(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨(R u113 Z2537 113),Z7218,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3528⟩,⟨⟨(R u102 Z291 102),(R (R Z5240 u84 84) u106 106),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u94 Z1480 94),Z6774,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2753,Z7422,Z2753,Z2753⟩,Z3773⟩,⟨⟨Z579,Z5579,Z579,Z579⟩,⟨(R u104 (R u102 Z1964 102) 104),Z6911,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u127 Z3045 127),(R Z7675 u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4144⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6103,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2258,Z7069,Z2258,Z2258⟩,(R u63 Z3239 63),(R Z4749 u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5056,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1291,Z6683,Z1291,Z1291⟩,⟨(R u113 Z2570 113),Z7251,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3632⟩,⟨⟨(R u65 Z437 65),(R (R Z5300 u84 84) u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6817,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2880 u40 40),Z7459,(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3848⟩,⟨⟨(R u15 Z621 15),(R Z5823 u103 103),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z2131 u106 106),Z6967,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3093,Z7738,Z3093,Z3093⟩,(R (R Z4228 u84 84) u106 106)⟩,⟨⟨(R Z914 u84 84),Z6203,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z2338,(R Z7110 u92 92),Z2338,Z2338⟩,Z3325,(R (R Z4787 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z5108 u106 106),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1334,Z6726,Z1334,Z1334⟩,⟨(R u113 Z2624 113),Z7282,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3665⟩,⟨⟨Z481,(R (R Z5349 u86 86) u120 120),Z481,Z481⟩,⟨(R (R Z1813 u100 100) u103 103),Z6847,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2947 113),(R Z7577 u92 92),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3880⟩,⟨⟨(R Z692 u30 30),Z5959,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z2149,Z7006,Z2149,Z2149⟩,⟨(R u127 Z3151 127),Z7782,(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R (R Z4303 u86 86) u120 120)⟩,⟨⟨Z980,Z6319,Z980,Z980⟩,⟨(R (R Z2374 u38 38) u48 48),Z7151,(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,Z3420,(R (R Z4883 u72 72) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4897 u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z993 u24 24),Z6411,(R Z993 u24 24),(R Z993 u24 24)⟩,⟨(R u112 (R u102 Z2388 102) 112),Z7162,(R u112 (R u102 Z2388 102) 112),(R u112 (R u102 Z2388 102) 112)⟩,Z3439⟩,⟨⟨(R (R (R Z192 u72 72) u84 84) u100 100),(R (R Z5165 u103 103) u106 106),(R (R (R Z192 u72 72) u84 84) u100 100),(R (R (R Z192 u72 72) u84 84) u100 100)⟩,⟨Z1366,Z6731,Z1366,Z1366⟩,⟨(R u113 Z2636 113),Z7288,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3683⟩,⟨⟨Z486,(R (R Z5391 u86 86) u103 103),Z486,Z486⟩,⟨(R u36 Z1822 36),Z6855,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2958 113),Z7604,(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R (R Z3982 u72 72) u84 84)⟩,⟨⟨Z702,(R Z5981 u92 92),Z702,Z702⟩,⟨Z2154,Z7026,Z2154,Z2154⟩,⟨(R u127 Z3164 127),Z7791,(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4412 u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4934 u84 84) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1095,Z6539,Z1095,Z1095⟩,⟨(R u113 Z2526 113),Z7187,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3496⟩,⟨⟨(R u65 Z239 65),(R (R Z5207 u84 84) u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1409,Z6751,Z1409,Z1409⟩,⟨(R u49 Z2707 49),Z7359,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3741⟩,⟨⟨(R u79 Z539 79),(R (R Z5559 u103 103) u106 106),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u102 Z1906 102),Z6896,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z3006,(R Z7655 u92 92),Z3006,Z3006⟩,Z4068⟩,⟨⟨(R u15 Z737 15),(R Z6053 u92 92),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z2237 u111 111),Z7047,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u94 Z3212 94),Z7846,(R u94 Z3212 94),(R u94 Z3212 94)⟩,(R Z4672 u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4989,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1260,Z6615,Z1260,Z1260⟩,⟨(R u49 Z2543 49),Z7226,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3575⟩,⟨⟨(R u87 (R u79 Z343 79) 87),(R (R Z5255 u84 84) u120 120),(R u87 (R u79 Z343 79) 87),(R u87 (R u79 Z343 79) 87)⟩,⟨(R Z1499 u95 95),(R Z6781 u92 92),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2778 u38 38),(R Z7429 u92 92),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3816⟩,⟨⟨Z588,(R (R Z5635 u106 106) u120 120),Z588,Z588⟩,⟨(R u102 Z1975 102),Z6916,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u127 Z3057 127),(R Z7680 u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4180 u120 120)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6135,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2278,Z7081,Z2278,Z2278⟩,(R u127 Z3254 127),(R Z4763 u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5070 u84 84) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1302,Z6703,Z1302,Z1302⟩,⟨(R u113 Z2575 113),Z7256,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3642⟩,⟨⟨(R u65 Z449 65),(R (R Z5310 u84 84) u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6824 u92 92),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2885 u24 24) u40 40),Z7482,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3861⟩,⟨⟨(R u79 Z647 79),(R (R Z5840 u106 106) u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z2138,(R Z6976 u92 92),Z2138,Z2138⟩,⟨Z3099,Z7756,Z3099,Z3099⟩,(R (R Z4244 u84 84) u120 120)⟩,⟨⟨(R Z940 u23 23),Z6227,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R Z2344 u111 111),(R Z7116 u92 92),(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3378,(R (R Z4797 u72 72) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4905 u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1031,(R Z6453 u92 92),Z1031,Z1031⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7168,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3455⟩,⟨⟨(R u1 Z200 1),(R Z5177 u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1388 u92 92) u95 95),(R Z6736 u92 92),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨Z2665,Z7292,Z2665,Z2665⟩,Z3701⟩,⟨⟨Z506,(R (R Z5397 u86 86) u106 106),Z506,Z506⟩,⟨(R u36 Z1832 36),Z6876,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2978,Z7626,Z2978,Z2978⟩,(R (R Z4020 u72 72) u103 103)⟩,⟨⟨(R u94 Z707 94),Z5999,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z2191,Z7032,Z2191,Z2191⟩,⟨Z3182,Z7796,Z3182,Z3182⟩,Z4424⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4939 u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R u87 Z1156 87) 88),Z6559,(R u88 (R u87 Z1156 87) 88),(R u88 (R u87 Z1156 87) 88)⟩,⟨(R u113 Z2530 113),Z7193,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3512⟩,⟨⟨Z255,(R (R Z5228 u84 84) u106 106),Z255,Z255⟩,⟨Z1418,Z6759,Z1418,Z1418⟩,⟨(R u113 Z2732 113),Z7387,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3747⟩,⟨⟨(R u79 Z550 79),(R Z5566 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z6900,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R Z3015 u106 106),(R Z7662 u92 92),(R Z3015 u106 106),(R Z3015 u106 106)⟩,Z4120⟩,⟨⟨(R u79 Z748 79),Z6071,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2242,Z7051,Z2242,Z2242⟩,⟨(R Z3224 u128 128),Z7851,(R Z3224 u128 128),(R Z3224 u128 128)⟩,(R (R Z4734 u72 72) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5031 u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1282,Z6655,Z1282,Z1282⟩,⟨(R u49 Z2547 49),(R Z7232 u92 92),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3589⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z5290 u84 84) u103 103),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u94 Z1533 94),Z6790,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R (R Z2801 u86 86) u120 120),(R Z7433 u92 92),(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,Z3828⟩,⟨⟨Z600,(R (R Z5690 u106 106) u120 120),Z600,Z600⟩,⟨Z2105,Z6936,Z2105,Z2105⟩,⟨Z3068,(R Z7684 u92 92),Z3068,Z3068⟩,(R (R Z4192 u84 84) u86 86)⟩,⟨⟨Z885,Z6155,Z885,Z885⟩,⟨Z2300,Z7101,Z2300,Z2300⟩,(R u63 Z3266 63),(R (R Z4771 u72 72) u84 84)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5080 u86 86) u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u94 Z1319 94),Z6714,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2594,Z7263,Z2594,Z2594⟩,Z3649⟩,⟨⟨Z460,(R (R Z5332 u86 86) u103 103),Z460,Z460⟩,⟨Z1712,(R Z6828 u92 92),Z1712,Z1712⟩,⟨(R u49 Z2921 49),Z7487,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3868⟩,⟨⟨(R u79 Z659 79),(R (R Z5850 u106 106) u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z2142,(R Z6980 u92 92),Z2142,Z2142⟩,⟨(R (R Z3119 u92 92) u128 128),Z7761,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩,(R Z4252 u84 84)⟩,⟨⟨(R u87 Z961 87),Z6275,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z2354,Z7132,Z2354,Z2354⟩,Z3394,(R (R Z4823 u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4921 u84 84) u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1048,(R Z6471 u92 92),Z1048,Z1048⟩,⟨(R u49 Z2509 49),Z7172,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3463⟩,⟨⟨(R u65 Z221 65),(R (R Z5195 u84 84) u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1393 u95 95),Z6742,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R (R Z2695 u84 84) u120 120),(R Z7337 u92 92),(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩,Z3716⟩,⟨⟨(R Z510 u106 106),(R (R Z5405 u86 86) u120 120),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R (R u36 Z1843 36) u40 40),Z6881,(R (R u36 Z1843 36) u40 40),(R (R u36 Z1843 36) u40 40)⟩,⟨Z2987,(R Z7643 u92 92),Z2987,Z2987⟩,(R (R Z4040 u72 72) u120 120)⟩,⟨⟨(R u94 Z717 94),Z6019,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z2218,Z7036,Z2218,Z2218⟩,⟨(R Z3199 u30 30),Z7836,(R Z3199 u30 30),(R Z3199 u30 30)⟩,Z4468⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4949 u86 86) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 (R u87 Z1162 87) 88),Z6579,(R u88 (R u87 Z1162 87) 88),(R u88 (R u87 Z1162 87) 88)⟩,⟨(R u113 Z2534 113),Z7201,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3519⟩,⟨⟨(R Z270 u38 38),(R Z5233 u84 84),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1471 u30 30),Z6763,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2743 113),Z7396,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3765⟩,⟨⟨(R u79 Z557 79),(R Z5571 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6907,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u63 Z3024 63),(R Z7666 u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4128 u86 86)⟩,⟨⟨(R u15 Z760 15),Z6091,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2252,Z7062,Z2252,Z2252⟩,(R u63 Z3235 63),(R (R Z4743 u72 72) u103 103)⟩⟩,⟨⟨⟨Z88,(R Z5041 u106 106),Z88,Z88⟩,⟨Z1287,Z6671,Z1287,Z1287⟩,⟨(R u49 Z2551 49),(R Z7236 u92 92),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3596⟩,⟨⟨(R u1 Z415 1),(R (R (R Z5295 u84 84) u106 106) u120 120),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u96 (R u94 Z1542 94) 96),Z6809,(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨(R u127 (R u87 Z2850 87) 127),Z7451,(R u127 (R u87 Z2850 87) 127),(R u127 (R u87 Z2850 87) 127)⟩,Z3832⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (R (R Z5820 u103 103) u106 106) u120 120),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z2122,Z6943,Z2122,Z2122⟩,⟨Z3087,Z7735,Z3087,Z3087⟩,(R Z4208 u84 84)⟩,⟨⟨(R (R Z911 u84 84) u86 86),Z6175,(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z2327,Z7106,Z2327,Z2327⟩,Z3320,(R (R Z4782 u72 72) u84 84)⟩⟩,⟨⟨⟨Z158,(R (R Z5085 u86 86) u120 120),Z158,Z158⟩,⟨(R u94 Z1331 94),(R Z6719 u92 92),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u113 Z2621 113),Z7279,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3660⟩,⟨⟨Z475,(R Z5338 u86 86),Z475,Z475⟩,⟨(R u36 Z1770 36),Z6844,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2940 113),(R Z7574 u92 92),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3876⟩,⟨⟨Z676,Z5862,Z676,Z676⟩,⟨Z2146,Z6998,Z2146,Z2146⟩,⟨(R u63 Z3127 63),Z7766,(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R (R Z4288 u86 86) u106 106)⟩,⟨⟨Z974,Z6291,Z974,Z974⟩,⟨(R (R Z2369 u38 38) u48 48),Z7142,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,Z3412,(R (R (R Z4876 u72 72) u103 103) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4929 u84 84) u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1074 u86 86),(R Z6483 u92 92),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u49 Z2515 49),Z7183,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3489⟩,⟨⟨(R u65 Z232 65),(R (R Z5202 u84 84) u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1402,Z6746,Z1402,Z1402⟩,⟨(R (R (R Z2699 u84 84) u100 100) u120 120),(R Z7341 u92 92),(R (R (R Z2699 u84 84) u100 100) u120 120),(R (R (R Z2699 u84 84) u100 100) u120 120)⟩,Z3732⟩,⟨⟨(R u15 Z519 15),(R (R Z5416 u86 86) u120 120),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1893 u38 38),Z6886,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2991,(R Z7648 u92 92),Z2991,Z2991⟩,(R Z4054 u84 84)⟩,⟨⟨(R u15 Z730 15),Z6035,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2225,(R Z7041 u92 92),Z2225,Z2225⟩,⟨(R Z3203 u30 30),Z7841,(R Z3203 u30 30),(R Z3203 u30 30)⟩,(R (R Z4640 u103 103) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4972 u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u87 Z1181 87) u95 95),Z6595,(R (R u87 Z1181 87) u95 95),(R (R u87 Z1181 87) u95 95)⟩,⟨(R u113 Z2538 113),Z7222,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3553⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R Z5241 u84 84),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨(R u94 Z1481 94),Z6775,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2766,(R Z7424 u92 92),Z2766,Z2766⟩,Z3774⟩,⟨⟨Z580,(R Z5584 u120 120),Z580,Z580⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6912,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u127 Z3049 127),(R Z7676 u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4160 u103 103)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6107,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z2262 36),(R Z7070 u92 92),(R u36 Z2262 36),(R u36 Z2262 36)⟩,(R u63 Z3241 63),(R Z4750 u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5057 u84 84) u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1292,Z6687,Z1292,Z1292⟩,⟨(R u113 Z2571 113),Z7252,(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3635⟩,⟨⟨(R u65 Z440 65),(R Z5301 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6819 u92 92),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2881 u24 24),Z7476,(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3854⟩,⟨⟨(R u15 Z622 15),(R Z5827 u103 103),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z2133 u106 106),Z6970,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3094,Z7739,Z3094,Z3094⟩,(R Z4230 u84 84)⟩,⟨⟨(R Z915 u86 86),Z6211,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z2339,(R Z7112 u92 92),Z2339,Z2339⟩,Z3326,(R (R (R Z4792 u72 72) u86 86) u106 106)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R Z5112 u120 120),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R Z1338 u92 92),Z6727,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u113 Z2632 113),Z7284,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3666⟩,⟨⟨Z482,(R Z5350 u86 86),Z482,Z482⟩,⟨(R (R Z1814 u100 100) u103 103),Z6851,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2952 113),Z7588,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3881⟩,⟨⟨(R Z694 u30 30),Z5963,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z2150,Z7007,Z2150,Z2150⟩,⟨(R u127 Z3152 127),Z7784,(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R (R Z4304 u86 86) u120 120)⟩,⟨⟨Z984,Z6335,Z984,Z984⟩,⟨(R u112 (R u102 Z2376 102) 112),Z7158,(R u112 (R u102 Z2376 102) 112),(R u112 (R u102 Z2376 102) 112)⟩,Z3432,(R (R Z4884 u72 72) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4901 u72 72) u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z995 u24 24),Z6415,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u112 (R u102 Z2389 102) 112),Z7165,(R u112 (R u102 Z2389 102) 112),(R u112 (R u102 Z2389 102) 112)⟩,Z3451⟩,⟨⟨(R (R (R Z193 u72 72) u84 84) u100 100),(R Z5166 u103 103),(R (R (R Z193 u72 72) u84 84) u100 100),(R (R (R Z193 u72 72) u84 84) u100 100)⟩,⟨Z1381,Z6732,Z1381,Z1381⟩,⟨Z2645,Z7289,Z2645,Z2645⟩,Z3684⟩,⟨⟨Z488,(R (R (R Z5394 u86 86) u103 103) u120 120),Z488,Z488⟩,⟨(R u36 Z1826 36),Z6870,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2965,Z7611,Z2965,Z2965⟩,(R (R Z3984 u72 72) u84 84)⟩,⟨⟨(R u94 Z703 94),(R Z5983 u92 92),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z2155,Z7028,Z2155,Z2155⟩,⟨(R u127 Z3166 127),Z7793,(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4413⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4935 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1097 u24 24) u30 30),Z6547,(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R u113 Z2527 113),Z7189,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3498⟩,⟨⟨Z244,(R Z5222 u84 84),Z244,Z244⟩,⟨Z1410,(R Z6752 u92 92),Z1410,Z1410⟩,⟨(R u49 Z2719 49),Z7361,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3742⟩,⟨⟨(R u79 Z543 79),(R Z5560 u103 103),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1923 u103 103),Z6897,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R Z3012 u106 106),(R Z7656 u92 92),(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z4076⟩,⟨⟨(R u15 Z739 15),(R Z6055 u92 92),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z2238 u111 111),Z7048,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u94 Z3221 94),Z7847,(R u94 Z3221 94),(R u94 Z3221 94)⟩,(R Z4700 u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4990,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1262,Z6619,Z1262,Z1262⟩,⟨(R u49 Z2544 49),(R Z7228 u92 92),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3579⟩,⟨⟨(R Z375 u40 40),(R (R (R Z5285 u84 84) u103 103) u106 106),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u96 (R u94 Z1527 94) 96),Z6783,(R u96 (R u94 Z1527 94) 96),(R u96 (R u94 Z1527 94) 96)⟩,⟨(R Z2779 u38 38),(R Z7430 u92 92),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3823⟩,⟨⟨Z590,(R Z5636 u106 106),Z590,Z590⟩,⟨(R Z2002 u40 40),(R Z6920 u92 92),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z3061 127),(R Z7681 u92 92),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4184⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6139,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u112 Z2287 112),(R Z7095 u92 92),(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R u127 Z3257 127),(R Z4767 u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5071 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1303,Z6707,Z1303,Z1303⟩,⟨(R u113 Z2576 113),Z7260,(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3644⟩,⟨⟨(R u65 Z450 65),(R (R Z5311 u84 84) u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6825 u92 92),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2912,Z7484,Z2912,Z2912⟩,Z3863⟩,⟨⟨(R u79 Z648 79),(R Z5841 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z2139,(R Z6977 u92 92),Z2139,Z2139⟩,⟨Z3100,Z7757,Z3100,Z3100⟩,(R Z4246 u84 84)⟩,⟨⟨Z941,Z6231,Z941,Z941⟩,⟨(R Z2345 u111 111),(R Z7117 u92 92),(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3380,(R (R Z4798 u72 72) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4914 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1044 u23 23),(R Z6455 u92 92),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7169,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3456⟩,⟨⟨(R u1 Z201 1),(R Z5190 u120 120),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1389 u92 92) u95 95),Z6738,(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R u36 Z2666 36),Z7331,(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3703⟩,⟨⟨(R Z507 u106 106),(R (R (R Z5400 u86 86) u106 106) u120 120),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u36 Z1833 36),Z6878,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2981,Z7629,Z2981,Z2981⟩,(R (R Z4024 u72 72) u106 106)⟩,⟨⟨(R u94 Z714 94),Z6007,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z2212,Z7033,Z2212,Z2212⟩,⟨Z3188,Z7815,Z3188,Z3188⟩,(R Z4440 u103 103)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4944 u86 86) u103 103),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 (R u87 Z1158 87) 88),Z6563,(R u88 (R u87 Z1158 87) 88),(R u88 (R u87 Z1158 87) 88)⟩,⟨(R u113 Z2531 113),Z7197,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3514⟩,⟨⟨Z258,(R Z5229 u84 84),Z258,Z258⟩,⟨(R Z1420 u32 32),Z6760,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u113 Z2733 113),Z7389,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3749⟩,⟨⟨(R u79 Z551 79),(R Z5567 u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6901,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R Z3016 u106 106),(R Z7663 u92 92),(R Z3016 u106 106),(R Z3016 u106 106)⟩,(R Z4122 u84 84)⟩,⟨⟨(R u79 Z751 79),Z6079,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u36 Z2244 36),Z7052,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u63 Z3232 63),Z7852,(R u63 Z3232 63),(R u63 Z3232 63)⟩,(R (R Z4735 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5036 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1283,Z6659,Z1283,Z1283⟩,⟨(R u49 Z2548 49),(R Z7233 u92 92),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3591⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z5291 u84 84) u103 103),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u94 Z1536 94),Z6791,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2806,Z7444,Z2806,Z2806⟩,Z3829⟩,⟨⟨Z606,(R Z5699 u120 120),Z606,Z606⟩,⟨Z2107,Z6937,Z2107,Z2107⟩,⟨Z3071,(R Z7685 u92 92),Z3071,Z3071⟩,(R Z4198 u84 84)⟩,⟨⟨Z887,Z6159,Z887,Z887⟩,⟨Z2313,Z7102,Z2313,Z2313⟩,(R u63 Z3269 63),(R (R (R Z4777 u72 72) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5081 u86 86) u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u94 Z1320 94),Z6715,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R u49 Z2597 49),Z7264,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3651⟩,⟨⟨Z470,(R (R Z5333 u86 86) u106 106),Z470,Z470⟩,⟨(R Z1737 u38 38),Z6839,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2927 49),Z7488,(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3873⟩,⟨⟨(R u79 Z660 79),(R (R Z5851 u106 106) u120 120),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2143,(R Z6981 u92 92),Z2143,Z2143⟩,⟨(R (R Z3120 u92 92) u128 128),Z7762,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩,(R Z4260 u86 86)⟩,⟨⟨(R Z967 u84 84),Z6279,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2355,Z7133,Z2355,Z2355⟩,Z3395,(R Z4824 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4923 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1049 u23 23),(R Z6475 u92 92),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u49 Z2510 49),Z7173,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3465⟩,⟨⟨(R u65 Z225 65),(R (R Z5196 u84 84) u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1396,Z6743,Z1396,Z1396⟩,⟨(R (R (R Z2696 u84 84) u100 100) u120 120),(R Z7338 u92 92),(R (R (R Z2696 u84 84) u100 100) u120 120),(R (R (R Z2696 u84 84) u100 100) u120 120)⟩,Z3718⟩,⟨⟨(R Z511 u106 106),(R Z5406 u86 86),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R (R u36 Z1844 36) u40 40),Z6882,(R (R u36 Z1844 36) u40 40),(R (R u36 Z1844 36) u40 40)⟩,⟨Z2988,(R Z7644 u92 92),Z2988,Z2988⟩,(R Z4044 u72 72)⟩,⟨⟨(R Z719 u80 80),Z6023,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z2219,Z7037,Z2219,Z2219⟩,⟨(R Z3200 u30 30),Z7837,(R Z3200 u30 30),(R Z3200 u30 30)⟩,(R Z4484 u103 103)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4950 u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 (R u87 Z1165 87) 88),Z6583,(R u88 (R u87 Z1165 87) 88),(R u88 (R u87 Z1165 87) 88)⟩,⟨(R u113 Z2535 113),(R Z7215 u92 92),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3524⟩,⟨⟨(R Z272 u38 38),(R Z5234 u84 84),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u94 Z1478 94),(R Z6767 u92 92),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2744 113),Z7397,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3769⟩,⟨⟨Z562,Z5575,Z562,Z562⟩,⟨(R u104 (R u102 Z1962 102) 104),Z6908,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u63 Z3025 63),(R Z7673 u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4136⟩,⟨⟨(R u15 Z763 15),Z6095,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u36 Z2256 36),Z7065,(R u36 Z2256 36),(R u36 Z2256 36)⟩,(R u63 Z3237 63),(R (R Z4744 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5045,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1288,Z6675,Z1288,Z1288⟩,⟨(R u113 Z2568 113),(R Z7237 u92 92),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3613⟩,⟨⟨(R u1 Z426 1),(R (R Z5296 u84 84) u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u94 (R Z1551 u86 86) 94),Z6815,(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨Z2860,Z7452,Z2860,Z2860⟩,Z3842⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R Z5821 u103 103) u106 106),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z2128,Z6945,Z2128,Z2128⟩,⟨Z3091,Z7736,Z3091,Z3091⟩,(R (R Z4222 u84 84) u103 103)⟩,⟨⟨(R (R Z912 u84 84) u86 86),Z6195,(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z2328,(R Z7108 u92 92),Z2328,Z2328⟩,Z3322,(R (R Z4785 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z5086 u86 86),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u94 Z1332 94),Z6721,(R u94 Z1332 94),(R u94 Z1332 94)⟩,⟨(R u113 Z2622 113),Z7280,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3661⟩,⟨⟨Z478,(R Z5339 u86 86),Z478,Z478⟩,⟨Z1791,Z6845,Z1791,Z1791⟩,⟨(R u113 Z2943 113),(R Z7575 u92 92),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3877⟩,⟨⟨Z682,(R Z5872 u120 120),Z682,Z682⟩,⟨Z2147,Z6999,Z2147,Z2147⟩,⟨(R u63 Z3128 63),Z7767,(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4296 u86 86)⟩,⟨⟨Z978,(R Z6301 u92 92),Z978,Z978⟩,⟨(R (R Z2370 u38 38) u48 48),Z7144,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,Z3417,(R (R Z4877 u72 72) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4930 u84 84) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1082,(R Z6487 u92 92),Z1082,Z1082⟩,⟨(R u49 Z2518 49),Z7184,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3491⟩,⟨⟨(R u65 Z233 65),(R (R Z5203 u84 84) u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1403,Z6747,Z1403,Z1403⟩,⟨Z2700,(R Z7342 u92 92),Z2700,Z2700⟩,Z3733⟩,⟨⟨(R u15 Z525 15),(R Z5417 u86 86),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R Z1894 u38 38),(R Z6889 u92 92),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2992,(R Z7649 u92 92),Z2992,Z2992⟩,(R Z4056 u84 84)⟩,⟨⟨(R u15 Z731 15),Z6039,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2229,Z7043,Z2229,Z2229⟩,⟨Z3208,Z7842,Z3208,Z3208⟩,(R Z4648 u103 103)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4976 u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1235,Z6599,Z1235,Z1235⟩,⟨(R u113 Z2540 113),Z7223,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3560⟩,⟨⟨Z300,(R (R Z5244 u84 84) u120 120),Z300,Z300⟩,⟨(R u94 Z1482 94),Z6776,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2768,(R Z7425 u92 92),Z2768,Z2768⟩,Z3810⟩,⟨⟨Z581,(R Z5585 u120 120),Z581,Z581⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6913,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u127 Z3050 127),(R Z7677 u92 92),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4164 u106 106)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6119,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2265 u48 48),Z7077,(R Z2265 u48 48),(R Z2265 u48 48)⟩,(R u63 Z3244 63),(R (R Z4752 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5059 u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1296,Z6691,Z1296,Z1296⟩,⟨(R u113 Z2572 113),Z7253,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3637⟩,⟨⟨(R u65 Z441 65),(R Z5302 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6820 u92 92),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2882 u24 24) u40 40),Z7477,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3858⟩,⟨⟨(R u15 Z634 15),(R (R Z5829 u103 103) u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z2134 u106 106),(R Z6972 u92 92),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3095,Z7740,Z3095,Z3095⟩,(R Z4232 u84 84)⟩,⟨⟨Z917,Z6215,Z917,Z917⟩,⟨Z2340,(R Z7113 u92 92),Z2340,Z2340⟩,Z3327,(R (R Z4793 u72 72) u86 86)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),Z5113,(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨Z1341,Z6728,Z1341,Z1341⟩,⟨(R u113 Z2633 113),Z7285,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3668⟩,⟨⟨Z483,(R (R Z5355 u86 86) u103 103),Z483,Z483⟩,⟨(R Z1817 u103 103),Z6852,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2953 113),Z7594,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3882⟩,⟨⟨(R Z695 u30 30),Z5967,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z2151,Z7008,Z2151,Z2151⟩,⟨(R u127 Z3153 127),Z7788,(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4312 u86 86)⟩,⟨⟨Z985,Z6339,Z985,Z985⟩,⟨(R u112 Z2377 112),Z7159,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3434,(R (R (R Z4886 u72 72) u106 106) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25001 ok25001)
