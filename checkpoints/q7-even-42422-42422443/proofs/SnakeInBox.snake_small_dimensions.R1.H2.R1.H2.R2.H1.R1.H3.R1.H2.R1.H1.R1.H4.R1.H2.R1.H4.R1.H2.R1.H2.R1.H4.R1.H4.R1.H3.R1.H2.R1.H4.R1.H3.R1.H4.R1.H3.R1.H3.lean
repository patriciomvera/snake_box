import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1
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
private def s30643 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260743) (lf 6789167522324991524902) (lf 57349)) (node (lf 10805813393) (lf 7084252365015470014480) (lf 10805813393) (lf 10805813393)) (node (lf 680003) (lf 860268901815189512) (lf 680003) (lf 680003)) (node (lf 13429788193594314408036) (lf 1062977068226936936) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 22541666230281) (lf 3539327) (lf 8707746006181656166450) (lf 22541666230281)) (node (lf 1941675) (lf 819754091852234776) (lf 1941675) (lf 1941675)) (node (lf 61028197556295) (lf 1098955282677751820) (lf 61028197556295) (lf 61028197556295)) (node (lf 13724918087124272316468) (lf 8117396129536604045320) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 3422724115) (lf 927848736091652124) (lf 8707854105766852788298) (lf 3422724115)) (node (lf 33538930286613) (lf 981870487116922908) (lf 33538930286613) (lf 33538930286613)) (node (lf 121510733439179) (lf 122606687060006) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153060609606975708) (lf 9002812825677532119052) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12550627467) (lf 102265520914490) (lf 12550627467) (lf 12550627467)) (node (lf 66524816023577) (lf 927840485727911988) (lf 66524816023577) (lf 66524816023577)) (node (lf 7852630117) (lf 120952655151164) (lf 7852630117) (lf 7852630117)) (node (lf 3326229) (lf 945837291111677972) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1335431) (lf 3318163) (lf 828753594928267302) (lf 1335431)) (node (lf 10773348921001831055364) (lf 8855220860888101011472) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1035941177349128326) (lf 1004411577682149384) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175194347) (lf 8559919828922833928200) (lf 16175194347) (lf 16175194347))) (node (node (lf 10403029131) (lf 878300893047848976) (lf 1044936275599523896) (lf 10403029131)) (node (lf 11745452199) (lf 1080969471201902616) (lf 11745452199) (lf 11745452199)) (node (lf 925793) (lf 1004411578487455764) (lf 925793) (lf 925793)) (node (lf 7986798647) (lf 8560199052099731406856) (lf 7986798647) (lf 7986798647))) (node (node (lf 29138736029715) (lf 102265520603176) (lf 29138736029715) (lf 29138736029715)) (node (lf 134702591025317) (lf 98962489376808) (lf 134702591025317) (lf 134702591025317)) (node (lf 6241869853) (lf 1004418177033715754) (lf 6241869853) (lf 6241869853)) (node (lf 2105535) (lf 7453367388276404027404) (lf 2105535) (lf 2105535))) (node (node (lf 85837127663781805736280084) (lf 107215269593152) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 94905178124558541550600218) (lf 7600923351756606799930) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9003074085041038983332) (lf 990899682979577924) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3309861) (lf 9003056024455457079316) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630683653) (lf 3309929) (lf 9002893904764476096550) (lf 4630683653)) (node (lf 819750800901554310) (lf 9298023783451228373008) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129207314800843) (lf 1004384090159480844) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507192107241) (lf 738665109706276872) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10537279629) (lf 107212048367632) (lf 9003074058645175894072) (lf 10537279629)) (node (lf 131954281660560) (lf 864776894657396764) (lf 131954281660560) (lf 131954281660560)) (node (lf 1728661) (lf 1004396186398179364) (lf 1728661) (lf 1728661)) (node (lf 8255135803) (lf 666609714691473420) (lf 8255135803) (lf 8255135803))) (node (node (lf 1677910035) (lf 878301994572759086) (lf 1677910035) (lf 1677910035)) (node (lf 93696104730989123407757334) (lf 1135012667535654952) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827035) (lf 909832140035276850) (lf 1827035) (lf 1827035)) (node (lf 8658034785) (lf 6789140490831622602772) (lf 8658034785) (lf 8658034785))) (node (node (lf 270359) (lf 138549404860502) (lf 270359) (lf 270359)) (node (lf 35738221977629) (lf 1080969471202164800) (lf 35738221977629) (lf 35738221977629)) (node (lf 15503777959) (lf 1044943978019749958) (lf 15503777959) (lf 15503777959)) (node (lf 3227955) (lf 801730897652367396) (lf 3227955) (lf 3227955)))) (node (node (node (lf 2617319431) (lf 3424633) (lf 8707746001783609655338) (lf 2617319431)) (node (lf 10920940896786378440740) (lf 85764591550488) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 6241738765) (lf 891789698409218060) (lf 6241738765) (lf 6241738765)) (node (lf 7718199347) (lf 765686707470549000) (lf 7718199347) (lf 7718199347))) (node (node (lf 11745222791) (lf 10939531288) (lf 7453376426261984362564) (lf 11745222791)) (node (lf 8929061901273753084066) (lf 837755299040804892) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 65426781003847) (lf 945846088077295652) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727329366109) (lf 7231871351402665394188) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10330428896601853558792) (lf 1080962877555081268) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 31339772813337) (lf 9297996778346138517550) (lf 31339772813337) (lf 31339772813337)) (node (lf 1925351) (lf 909832140437930040) (lf 1925351) (lf 1925351)) (node (lf 3326211) (lf 8707628896098669903892) (lf 3326211) (lf 3326211))) (node (node (lf 1237135) (lf 131954482544752) (lf 1237135) (lf 1237135)) (node (lf 1564847) (lf 119854821277786) (lf 1564847) (lf 1564847)) (node (lf 7315742763) (lf 1099000918181838922) (lf 7315742763) (lf 7315742763)) (node (lf 3350935) (lf 1062939679261163556) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155655) (lf 3195219) (lf 7748398214159633039398) (lf 155655)) (node (lf 1335331) (lf 8855139796094808195088) (lf 1335331) (lf 1335331)) (node (lf 1728707) (lf 1004393985495842824) (lf 1728707) (lf 1728707)) (node (lf 16175177957) (lf 1099008064269221996) (lf 16175177957) (lf 16175177957))) (node (node (lf 9740061028098951421956) (lf 119859854393379) (lf 9002920932959310135346) (lf 9740061028098951421956)) (node (lf 1351821) (lf 98964099989528) (lf 1351821) (lf 1351821)) (node (lf 131405532717199) (lf 860280997248581652) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104664576181) (lf 882780298319200264) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5570256915) (lf 981891931620196380) (lf 8707908153360427843666) (lf 5570256915)) (node (lf 64325255864341) (lf 1080949679992864796) (lf 64325255864341) (lf 64325255864341)) (node (lf 138003407855819) (lf 1004418176765280294) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056887) (lf 7453313345080875483148) (lf 1056887) (lf 1056887))) (node (node (lf 1286173) (lf 107214866939962) (lf 1286173) (lf 1286173)) (node (lf 105565532897460) (lf 9298140896832749518900) (lf 105565532897460) (lf 105565532897460)) (node (lf 7852564517) (lf 134153237332028) (lf 7852564517) (lf 7852564517)) (node (lf 3375389) (lf 1098959680723976212) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597579) (lf 3473761) (lf 8560118003799113007142) (lf 1597579)) (node (lf 15369412773) (lf 8855247882485865283600) (lf 15369412773) (lf 15369412773)) (node (lf 1908935) (lf 945830694914506760) (lf 1908935) (lf 1908935)) (node (lf 16040943791) (lf 6124985639985762959368) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624270987) (lf 878307490117713936) (lf 7453367412465659838520) (lf 13624270987)) (node (lf 16040452263) (lf 1080977167783411736) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 945837291984273428) (lf 1728595) (lf 1728595)) (node (lf 135805928259766) (lf 9002956938666584981512) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 10182836929063844724740) (lf 5771911208) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1098979476296319140) (lf 864791188308672552) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 68725987057693) (lf 1062954526829281322) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056383) (lf 9002893890470824935436) (lf 2056383) (lf 2056383))) (node (node (lf 121506572230805) (lf 113260637192270) (lf 121506572230805) (lf 121506572230805)) (node (lf 138001260044443) (lf 9298023806540972556346) (lf 138001260044443) (lf 138001260044443)) (node (lf 7047274567) (lf 1044957722250641476) (lf 7047274567) (lf 7047274567)) (node (lf 3326247) (lf 747687702123823140) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074084997) (lf 3211631) (lf 9002920926362240368678) (lf 11074084997)) (node (lf 8486322024707295297670) (lf 9298086833846011674640) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 981897982089117834) (lf 1004393985764278284) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 17248952557) (lf 8117306057544056471560) (lf 17248952557) (lf 17248952557))) (node (node (lf 3154255887) (lf 107212852920344) (lf 1044942872669356092) (lf 3154255887)) (node (lf 63225878470707) (lf 85769960357916) (lf 63225878470707) (lf 63225878470707)) (node (lf 14161584277) (lf 1004403882979688484) (lf 14161584277) (lf 14161584277)) (node (lf 16980598971) (lf 6125057699778824273932) (lf 16980598971) (lf 16980598971))) (node (node (lf 5838921751) (lf 95668451147822) (lf 5838921751) (lf 5838921751)) (node (lf 101717107859607) (lf 6443155496) (lf 101717107859607) (lf 101717107859607)) (node (lf 876645) (lf 990896933328093234) (lf 876645) (lf 876645)) (node (lf 8657838145) (lf 8117306064141126238228) (lf 8657838145) (lf 8657838145))) (node (node (lf 516119) (lf 1080983768276009050) (lf 516119) (lf 516119)) (node (lf 11658630518499585720348) (lf 9298239982621621616704) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 66528037642341) (lf 1098987173548294214) (lf 66528037642341) (lf 66528037642341)) (node (lf 3359031) (lf 828752495416639524) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9597689991) (lf 3187075) (lf 8560118010396182773810) (lf 9597689991)) (node (lf 10994520702000933650442) (lf 85768349646872) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 565261) (lf 945860934504169484) (lf 565261) (lf 565261)) (node (lf 16443662515) (lf 8707628889501600137224) (lf 16443662515) (lf 16443662515))) (node (node (lf 1187857) (lf 138551552344088) (lf 8707773037675025088580) (lf 1187857)) (node (lf 1482805) (lf 7600923335263932383260) (lf 1482805) (lf 1482805)) (node (lf 12618104422856248573974) (lf 1044940127917113380) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 114852675792889672658419804) (lf 8707610877302113878028) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 3959660571) (lf 864791194952532022) (lf 3959660571) (lf 3959660571)) (node (lf 66524816023607) (lf 6863008549512073887796) (lf 66524816023607) (lf 66524816023607)) (node (lf 1990891) (lf 1044940129259290680) (lf 1990891) (lf 1990891)) (node (lf 3293449) (lf 8560090972305744085012) (lf 3293449) (lf 3293449))) (node (node (lf 8191210140627507527822) (lf 702640708586242064) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 11806208975238779568160) (lf 138546787582048) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040960235) (lf 1062964968028889170) (lf 16040960235) (lf 16040960235)) (node (lf 3473729) (lf 8560172045895129923620) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359063) (lf 9002776811174164250662) (lf 77978150488493595035746308)) (node (lf 417827) (lf 837748699420753936) (lf 417827) (lf 417827)) (node (lf 1613957) (lf 105012487749640) (lf 1613957) (lf 1613957)) (node (lf 1957999) (lf 6051162634893771505672) (lf 1957999) (lf 1957999))) (node (node (lf 1138699) (lf 107212047581200) (lf 8560280139982768406578) (lf 1138699)) (node (lf 129753781928076) (lf 1080963973643681816) (lf 129753781928076) (lf 129753781928076)) (node (lf 1071978770998018190) (lf 860288693830090772) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16980549813) (lf 1062924286098374664) (lf 16980549813) (lf 16980549813))) (node (node (lf 12013707411) (lf 1080971123422527516) (lf 9003074078436385194076) (lf 12013707411)) (node (lf 64324987297813) (lf 1134992876326813724) (lf 64324987297813) (lf 64324987297813)) (node (lf 9224371956933029675162) (lf 1099000915765919782) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 974959) (lf 9002839847275296391180) (lf 974959) (lf 974959))) (node (node (lf 33537319477269) (lf 927848738507571264) (lf 33537319477269) (lf 33537319477269)) (node (lf 12886417590) (lf 1080962874669400116) (lf 12886417590) (lf 12886417590)) (node (lf 15638241477) (lf 1004411581708681284) (lf 15638241477) (lf 15638241477)) (node (lf 3359007) (lf 8707745989688981749780) (lf 3359007) (lf 3359007)))) (node (node (node (lf 872488965) (lf 3162467) (lf 990883183661121574) (lf 872488965)) (node (lf 25841275035655) (lf 7084387473004291375120) (lf 25841275035655) (lf 25841275035655)) (node (lf 15637979273) (lf 1044940126038065160) (lf 15637979273) (lf 15637979273)) (node (lf 8855513644349823500462) (lf 8117233999950018412552) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7453250302387237781643) (lf 89619862044688) (lf 9002893914660080746552) (lf 7453250302387237781643)) (node (lf 8781505959233624260750) (lf 1135026961187029016) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12470404365078690807826) (lf 1044940126843371540) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 13872528070710259515496) (lf 8707908112678497615880) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10537312403) (lf 10939531304) (lf 10537312403) (lf 10537312403)) (node (lf 1499191) (lf 864793387331960872) (lf 1499191) (lf 1499191)) (node (lf 139103053766813) (lf 860288695843356722) (lf 139103053766813) (lf 139103053766813)) (node (lf 1958079) (lf 8560235083095773691916) (lf 1958079) (lf 1958079))) (node (node (lf 121506840682637) (lf 113262784872526) (lf 121506840682637) (lf 121506840682637)) (node (lf 1126004372998013082) (lf 1080966172667281466) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16040927463) (lf 1098986074036666436) (lf 16040927463) (lf 16040927463)) (node (lf 3260715) (lf 8117315080136474017828) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13221601413) (lf 3539313) (lf 9003001991155533185062) (lf 13221601413)) (node (lf 31338833174537) (lf 8855419019271705673744) (lf 31338833174537) (lf 31338833174537)) (node (lf 614469) (lf 1004400582834143244) (lf 614469) (lf 614469)) (node (lf 7986913395) (lf 6272640657369000624136) (lf 7986913395) (lf 7986913395))) (node (node (lf 3154239495) (lf 102265520603160) (lf 1062960569982206012) (lf 3154239495)) (node (lf 92487031319405306755432466) (lf 6715425576528734748700) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 2007237) (lf 882795693293994020) (lf 2007237) (lf 2007237)) (node (lf 16846250171) (lf 7453223273088327909388) (lf 16846250171) (lf 16846250171))) (node (node (lf 13745439023113) (lf 1135014320159031342) (lf 13745439023113) (lf 13745439023113)) (node (lf 7010591510958326464662) (lf 131948912312360) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 843811) (lf 1098983324385181746) (lf 843811) (lf 843811)) (node (lf 141304157569216) (lf 6567788569145960087572) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 1319063) (lf 1135026965952036954) (lf 1319063) (lf 1319063)) (node (lf 1564735) (lf 1080977167783559246) (lf 1564735) (lf 1564735)) (node (lf 13282196222757368004648) (lf 1004423676739420234) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3359035) (lf 8560118002699601379364) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208351879) (lf 3506557) (lf 990889780730888242) (lf 11208351879)) (node (lf 12550791339) (lf 98959536488472) (lf 12550791339) (lf 12550791339)) (node (lf 7315628101) (lf 990868890211549196) (lf 7315628101) (lf 7315628101)) (node (lf 9224480056519836713138) (lf 7748434226463977652232) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731956877) (lf 810737553593761820) (lf 8707854102468317904964) (lf 9731956877)) (node (lf 64325255864371) (lf 864776898415689756) (lf 64325255864371) (lf 64325255864371)) (node (lf 51133398278171) (lf 1098983323445657636) (lf 51133398278171) (lf 51133398278171)) (node (lf 114852675792886373586534460) (lf 7231889365801174908940) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 6107127819) (lf 100066497658934) (lf 6107127819) (lf 6107127819)) (node (lf 35737953542185) (lf 7084387492795500675124) (lf 35737953542185) (lf 35737953542185)) (node (lf 1990819) (lf 107764957872188) (lf 1990819) (lf 1990819)) (node (lf 3293453) (lf 7231952420594004721684) (lf 3293453) (lf 3293453))) (node (node (lf 4362346525) (lf 864770297587499024) (lf 4362346525) (lf 4362346525)) (node (lf 11806492703664705568800) (lf 122606687084582) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040943819) (lf 1099000918718709842) (lf 16040943819) (lf 16040943819)) (node (lf 3178821) (lf 8560199067492894195748) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 7453286337776762372134) (lf 1335429)) (node (lf 1466531) (lf 1080943082922639376) (lf 1466531) (lf 1466531)) (node (lf 12027736550504384708614) (lf 882780300131205128) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449960495) (lf 630578718649188360) (lf 7449960495) (lf 7449960495))) (node (node (lf 2885804043) (lf 107212047712272) (lf 9003056040948131495986) (lf 2885804043)) (node (lf 61026049810447) (lf 102262634922008) (lf 61026049810447) (lf 61026049810447)) (node (lf 647185) (lf 122605479100436) (lf 647185) (lf 647185)) (node (lf 8121147507) (lf 8560172030501967134728) (lf 8121147507) (lf 8121147507))) (node (node (lf 14161240211) (lf 1135014318951071772) (lf 14161240211) (lf 14161240211)) (node (lf 99517816152213) (lf 837768490630152232) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510321755) (lf 882810541734133802) (lf 6510321755) (lf 6510321755)) (node (lf 2105595) (lf 990868890009960460) (lf 2105595) (lf 2105595))) (node (node (lf 51129237020685) (lf 107215269396544) (lf 51129237020685) (lf 51129237020685)) (node (lf 33539064422427) (lf 9298023804341949300790) (lf 33539064422427) (lf 33539064422427)) (node (lf 15906676901) (lf 1004413780731969604) (lf 15906676901) (lf 15906676901)) (node (lf 3178789) (lf 8707773011286746021908) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1409392645) (lf 3342691) (lf 7453367402570055188518) (lf 1409392645)) (node (lf 88859811120682653817520134) (lf 7600923328666862616592) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6107553867) (lf 1098983321566609416) (lf 6107553867) (lf 6107553867)) (node (lf 70926084186217) (lf 6125057697579801018376) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 9887580933094851559428) (lf 107212048171024) (lf 8560280143281303289912) (lf 9887580933094851559428)) (node (lf 16174669969) (lf 131949449314328) (lf 16174669969) (lf 16174669969)) (node (lf 1089990970752647314) (lf 1098959680724262932) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 13872528070710125199416) (lf 6124985642184786214924) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 12147990677) (lf 13087211560) (lf 12147990677) (lf 12147990677)) (node (lf 65424633258023) (lf 927847081589604392) (lf 65424633258023) (lf 65424633258023)) (node (lf 794719) (lf 882810542271004722) (lf 794719) (lf 794719)) (node (lf 8658067569) (lf 8707908114877520871436) (lf 8658067569) (lf 8658067569))) (node (node (lf 990879889489084564) (lf 13087014998) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 68723839311931) (lf 927847082797678656) (lf 68723839311931) (lf 68723839311931)) (node (lf 16040911047) (lf 945864779774967878) (lf 16040911047) (lf 16040911047)) (node (lf 3457327) (lf 6789167521225479897124) (lf 3457327) (lf 3457327)))) (node (node (node (lf 7231862348606289805445) (lf 3309941) (lf 8560118005998136262698) (lf 7231862348606289805445)) (node (lf 57728185999397) (lf 1134986279256850448) (lf 57728185999397) (lf 57728185999397)) (node (lf 6241738821) (lf 122604942229516) (lf 6241738821) (lf 6241738821)) (node (lf 7986896979) (lf 8117315064743311228936) (lf 7986896979) (lf 7986896979))) (node (node (lf 9731956871) (lf 113262784528408) (lf 1098999263142838332) (lf 9731956871)) (node (lf 133603213615283) (lf 810733701276532764) (lf 133603213615283) (lf 133603213615283)) (node (lf 14832672917) (lf 1004411579561197604) (lf 14832672917) (lf 14832672917)) (node (lf 68727732084845) (lf 6272640659568023879692) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 31337759285257) (lf 107214464008244) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076653868811560468630) (lf 138546787581992) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925349) (lf 882810542673657912) (lf 1925349) (lf 1925349)) (node (lf 3219847) (lf 8117315071340380995604) (lf 3219847) (lf 3219847))) (node (node (lf 1269911) (lf 13087211616) (lf 1269911) (lf 1269911)) (node (lf 516143) (lf 131948912312406) (lf 516143) (lf 516143)) (node (lf 131957033582820) (lf 1062960569982378058) (lf 131957033582820) (lf 131957033582820)) (node (lf 3522875) (lf 909817289648865316) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13356032135) (lf 3408255) (lf 7453367409167124955186) (lf 13356032135)) (node (lf 15772115115) (lf 6442778648) (lf 15772115115) (lf 15772115115)) (node (lf 1695823) (lf 1062954524816015372) (lf 1695823) (lf 1695823)) (node (lf 68727597867061) (lf 9002812823478508863496) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10805715081) (lf 837759151358033948) (lf 9003074065242245660740) (lf 10805715081)) (node (lf 29140480991253) (lf 8855364982673246896156) (lf 29140480991253) (lf 29140480991253)) (node (lf 104576584825608357357961290) (lf 801731999512805414) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 141304224653533) (lf 7231925394598193938444) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12550643867) (lf 1135014320695902262) (lf 12550643867) (lf 12550643867)) (node (lf 66524279119913) (lf 864790090944610356) (lf 66524279119913) (lf 66524279119913)) (node (lf 7315726437) (lf 122609103093820) (lf 7315726437) (lf 7315726437)) (node (lf 3178773) (lf 9002839851673342902292) (lf 3178773) (lf 3178773))) (node (node (lf 6509830169) (lf 79172890460176) (lf 6509830169) (lf 6509830169)) (node (lf 1597507) (lf 129755190755423) (lf 1597507) (lf 1597507)) (node (lf 15772246187) (lf 1062970465587028060) (lf 15772246187) (lf 15772246187)) (node (lf 3293509) (lf 9003001990056021557284) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 90117) (lf 3293511) (lf 765703200144965670) (lf 90117)) (node (lf 12953329821) (lf 7600761199080276983824) (lf 12953329821) (lf 12953329821)) (node (lf 1614019) (lf 1004384089891045384) (lf 1614019) (lf 1614019)) (node (lf 139104396091627) (lf 1062977070374420584) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 79790579942186610048679940) (lf 107212852977692) (lf 9002893911361545863218) (lf 79790579942186610048679940)) (node (lf 11476967565) (lf 864790088797028376) (lf 11476967565) (lf 11476967565)) (node (lf 43435743043599) (lf 1099000914021089292) (lf 43435743043599) (lf 43435743043599)) (node (lf 13724936101522781798452) (lf 8560117987306438590472) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 5570207763) (lf 89620667351068) (lf 9003002010946742485066) (lf 5570207763)) (node (lf 64325524332597) (lf 8855419025868775440412) (lf 64325524332597) (lf 64325524332597)) (node (lf 138003542139091) (lf 1004410480183771174) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153060609606910172) (lf 828739301277106188) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 14698111115) (lf 1080966176089964602) (lf 14698111115) (lf 14698111115)) (node (lf 66524279021593) (lf 8855364995867386429492) (lf 66524279021593) (lf 66524279021593)) (node (lf 7315693637) (lf 127556167467068) (lf 7315693637) (lf 7315693637)) (node (lf 3375385) (lf 990873288056471572) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1597575) (lf 3375457) (lf 7231952430489609371686) (lf 1597575)) (node (lf 88255274414891845003001860) (lf 7084360451406527102992) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630405) (lf 909832137216704520) (lf 1630405) (lf 1630405)) (node (lf 16175194343) (lf 8707493781512778776584) (lf 16175194343) (lf 16175194343))) (node (node (lf 11476770955) (lf 819744752043212816) (lf 1062950674377441336) (lf 11476770955)) (node (lf 11745452175) (lf 105561169854488) (lf 11745452175) (lf 11745452175)) (node (lf 794641) (lf 909832138022010900) (lf 794641) (lf 794641)) (node (lf 7986667575) (lf 8707773004689676255240) (lf 7986667575) (lf 7986667575))) (node (node (lf 29139004497941) (lf 107214866432040) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702591025301) (lf 1080962874132037672) (lf 134702591025301) (lf 134702591025301)) (node (lf 68725718605853) (lf 990896932791222314) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056439) (lf 8117450174931155845132) (lf 2056439) (lf 2056439))) (node (node (lf 85837127663781805736280076) (lf 1135012670153392192) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 102816351084699) (lf 864793389479493690) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892455) (lf 990899676537126980) (lf 1892455) (lf 1892455)) (node (lf 3326245) (lf 9003074038853966594068) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630814725) (lf 3342697) (lf 7748542329347709157414) (lf 4630814725)) (node (lf 1035927981531652258) (lf 927820694518611984) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 120410416439435) (lf 860277698176778252) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194349) (lf 7231862342004387381256) (lf 16175194349) (lf 16175194349))) (node (node (lf 10537246853) (lf 1134996725959720976) (lf 909834881834975292) (lf 10537246853)) (node (lf 1466419) (lf 981870486713860124) (lf 1466419) (lf 1466419)) (node (lf 14832787653) (lf 860285396368900132) (lf 14832787653) (lf 14832787653)) (node (lf 16980599027) (lf 7231790286609372577804) (lf 16980599027) (lf 16980599027))) (node (node (lf 3691192343) (lf 878304193596047406) (lf 3691192343) (lf 3691192343)) (node (lf 101717107957927) (lf 113256140750888) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827023) (lf 1004413779524010034) (lf 1827023) (lf 1827023)) (node (lf 8658034753) (lf 738671706776043540) (lf 8658034753) (lf 8658034753))) (node (node (lf 778273) (lf 138551552344150) (lf 778273) (lf 778273)) (node (lf 68723839311925) (lf 105561170116672) (lf 68723839311925) (lf 68723839311925)) (node (lf 9076870068535266164902) (lf 1062958376529264710) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3277107) (lf 7231925407792333471780) (lf 3277107) (lf 3277107)))) (node (node (node (lf 4764803079) (lf 3449251) (lf 8707854088174666743850) (lf 4764803079)) (node (lf 1400875) (lf 837755296490422296) (lf 1400875) (lf 1400875)) (node (lf 7315480589) (lf 1004411577950584844) (lf 7315480589) (lf 7315480589)) (node (lf 16577896691) (lf 7231889363602151653384) (lf 16577896691) (lf 16577896691))) (node (node (lf 13892706439) (lf 13087014936) (lf 8707755023276515573828) (lf 13892706439)) (node (lf 8929043885775664726162) (lf 8855274910680699322396) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 47834326425623) (lf 1004418176631062564) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727329366077) (lf 7453232280287582666764) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10330428900450345598984) (lf 1135006073083625524) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 66524279136309) (lf 9298023799943902789678) (lf 66524279136309) (lf 66524279136309)) (node (lf 1990887) (lf 945860937456959544) (lf 1990887) (lf 1990887)) (node (lf 3350935) (lf 9002776801278559600660) (lf 3350935) (lf 3350935))) (node (node (lf 1826967) (lf 1135039058432458864) (lf 1826967) (lf 1826967)) (node (lf 1581121) (lf 1135026961187078234) (lf 1581121) (lf 1581121)) (node (lf 7449960491) (lf 990907379560972370) (lf 7449960491) (lf 7449960491)) (node (lf 3375425) (lf 1098968476816998436) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 155659) (lf 3277139) (lf 8117333095634495160358) (lf 155659)) (node (lf 303139) (lf 702640714760290320) (lf 303139) (lf 303139)) (node (lf 1613893) (lf 860280996443275272) (lf 1613893) (lf 1613893)) (node (lf 16980517101) (lf 1099008059235991647) (lf 16980517101) (lf 16980517101))) (node (node (lf 9731907719) (lf 10939531331) (lf 8117513246216660074546) (lf 9731907719)) (node (lf 1941669) (lf 837769590141796376) (lf 1941669) (lf 1941669)) (node (lf 1071978770998051014) (lf 1004396185324437524) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16443662517) (lf 945830694041911304) (lf 16443662517) (lf 16443662517))) (node (node (lf 5570453523) (lf 89620667432988) (lf 9003074072938827055186) (lf 5570453523)) (node (lf 33538661720085) (lf 85769960816668) (lf 33538661720085) (lf 33538661720085)) (node (lf 120410684874907) (lf 1004423674323501094) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056863) (lf 8117396131735627300876) (lf 1056863) (lf 1056863))) (node (node (lf 33537051025429) (lf 1135009371618508858) (lf 33537051025429) (lf 33537051025429)) (node (lf 105565532897460) (lf 1080962874132398132) (lf 105565532897460) (lf 105565532897460)) (node (lf 6778560549) (lf 134155384815676) (lf 6778560549) (lf 6778560549)) (node (lf 3391773) (lf 7453367392674450538516) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1335443) (lf 3490145) (lf 8707691956389057855526) (lf 1335443)) (node (lf 1026919682161262724) (lf 810727105817378832) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1630345) (lf 1004418174752014344) (lf 1630345) (lf 1630345)) (node (lf 16040911055) (lf 6567707497755597504520) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476885643) (lf 927820693310300176) (lf 8117450199120411656248) (lf 11476885643)) (node (lf 96218744414351) (lf 113257751363608) (lf 96218744414351) (lf 96218744414351)) (node (lf 50033618214931) (lf 1004418175557320724) (lf 50033618214931) (lf 50033618214931)) (node (lf 66528440393833) (lf 8560280116893024223240) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10182836931262867980292) (lf 13086933032) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1098979476296319124) (lf 100062001020968) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 8389369885) (lf 1062972119015325738) (lf 8389369885) (lf 8389369885)) (node (lf 2023663) (lf 8117477196528920117260) (lf 2023663) (lf 2023663))) (node (node (lf 121506572230797) (lf 113262784675918) (lf 121506572230797) (lf 121506572230797)) (node (lf 855786745484361882) (lf 927843784262795322) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7047274535) (lf 1062957277017636932) (lf 7047274535) (lf 7047274535)) (node (lf 3424553) (lf 7231871364596804927524) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13221568645) (lf 3285391) (lf 8707809049979369701414) (lf 13221568645)) (node (lf 31338833174565) (lf 79171280355344) (lf 31338833174565) (lf 31338833174565)) (node (lf 1053955576127045770) (lf 860280996711710732) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 17248952553) (lf 8560027915313891016712) (lf 17248952553) (lf 17248952553))) (node (node (lf 5301739535) (lf 13086556184) (lf 1062957271447273532) (lf 5301739535)) (node (lf 92484965266054652776169490) (lf 1134992876326158364) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1810629) (lf 105014366797860) (lf 1810629) (lf 1810629)) (node (lf 16846315739) (lf 6789140486433576091660) (lf 16846315739) (lf 16846315739))) (node (node (lf 12282159251) (lf 107214061436974) (lf 12282159251) (lf 12282159251)) (node (lf 135802102669479) (lf 131948912230440) (lf 135802102669479) (lf 135802102669479)) (node (lf 942181) (lf 1044940128856637490) (lf 942181) (lf 942181)) (node (lf 17249050865) (lf 8560027921910960783380) (lf 17249050865) (lf 17249050865))) (node (node (lf 778263) (lf 1080983770423492698) (lf 778263) (lf 778263)) (node (lf 11658900736126696767540) (lf 1135012667536113728) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 66528037642281) (lf 1098987168514957382) (lf 66528037642281) (lf 66528037642281)) (node (lf 3424567) (lf 7231952429390097743908) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10134560903) (lf 3219847) (lf 9002839868166017318962) (lf 10134560903)) (node (lf 10994736881380318601250) (lf 1080949679992307736) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 893021) (lf 945832893937762316) (lf 893021) (lf 893021)) (node (lf 16577880243) (lf 9002776794681489833992) (lf 16577880243) (lf 16577880243))) (node (node (lf 1140957193) (lf 89620666974236) (lf 8117513256112264724548) (lf 1140957193)) (node (lf 33538930286643) (lf 8043645193033766928412) (lf 33538930286643) (lf 33538930286643)) (node (lf 1794139) (lf 1062954526426628132) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658419772) (lf 9002758782482003574796) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6107144219) (lf 107214598225974) (lf 6107144219) (lf 6107144219)) (node (lf 31339772715033) (lf 7084369478396991160372) (lf 31339772715033) (lf 31339772715033)) (node (lf 1925315) (lf 1062954527768805432) (lf 1925315) (lf 1925315)) (node (lf 3326217) (lf 8707664924895688933396) (lf 3326217) (lf 3326217))) (node (node (lf 1318945) (lf 79167521751056) (lf 1318945) (lf 1318945)) (node (lf 11806492703664705601592) (lf 105012488036360) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16846266603) (lf 1062972121699680338) (lf 16846266603) (lf 16846266603)) (node (lf 3506497) (lf 8707745998485074772004) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1106053) (lf 3424599) (lf 6789203551122010554406) (lf 1106053)) (node (lf 1351843) (lf 864770297587630096) (lf 1351843) (lf 1351843)) (node (lf 1630279) (lf 74773166522376) (lf 1630279) (lf 1630279)) (node (lf 7584211023) (lf 6124949611188743929864) (lf 7584211023) (lf 7584211023))) (node (node (lf 1812045835) (lf 734172510832263184) (lf 8707854092572713254962) (lf 1812045835)) (node (lf 1433647) (lf 100063611633688) (lf 1433647) (lf 1433647)) (node (lf 8781650092016033906830) (lf 1004403881905946644) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443547829) (lf 1098953083654209544) (lf 16443547829) (lf 16443547829))) (node (node (lf 12013723795) (lf 89620667629596) (lf 9003074085033454960744) (lf 12013723795)) (node (lf 101716973740197) (lf 837765192095219752) (lf 101716973740197) (lf 101716973740197)) (node (lf 9224371956933029609626) (lf 860285396771553322) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 974943) (lf 882782497342455820) (lf 974943) (lf 974943))) (node (node (lf 51129505521685) (lf 105564055715904) (lf 51129505521685) (lf 51129505521685)) (node (lf 12886417588) (lf 7084387493895012302902) (lf 12886417588) (lf 12886417588)) (node (lf 15638241445) (lf 909834881834975295) (lf 15638241445) (lf 15638241445)) (node (lf 3440927) (lf 9002893894868871446548) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1409359877) (lf 3195235) (lf 1044926379994873894) (lf 1409359877)) (node (lf 30239724199943) (lf 837748701971038224) (lf 30239724199943) (lf 30239724199943)) (node (lf 1908873) (lf 1062954524547579912) (lf 1908873) (lf 1908873)) (node (lf 1974385) (lf 8559955857719852957704) (lf 1974385) (lf 1974385))) (node (node (lf 1155085) (lf 107212048089104) (lf 8117477220718175928376) (lf 1155085)) (node (lf 1581231) (lf 131948912312344) (lf 1581231) (lf 1581231)) (node (lf 12470512451469747699730) (lf 1062954525352886292) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 13872528070710259515448) (lf 9003056017858387312648) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12147925139) (lf 13087014952) (lf 12147925139) (lf 12147925139)) (node (lf 31339772796967) (lf 102261024309288) (lf 31339772796967) (lf 31339772796967)) (node (lf 16980353181) (lf 1004403883919212594) (lf 16980353181) (lf 16980353181)) (node (lf 9445859000902036996286) (lf 8560280119092047478796) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 121506572181645) (lf 1135020368882270286) (lf 121506572181645) (lf 121506572181645)) (node (lf 9224227823600260169882) (lf 1135009369001033786) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16577798375) (lf 1098986069003329604) (lf 16577798375) (lf 16577798375)) (node (lf 3309867) (lf 8560036937906308562980) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11074183301) (lf 3178869) (lf 8707908129171172032550) (lf 11074183301)) (node (lf 57728185999399) (lf 9298140877041540218896) (lf 57728185999399) (lf 57728185999399)) (node (lf 761931) (lf 860288693293219852) (lf 761931) (lf 761931)) (node (lf 8255348851) (lf 6789149491433807593480) (lf 8255348851) (lf 8255348851))) (node (node (lf 5301723143) (lf 107214866432024) (lf 1044950569250865212) (lf 5301723143)) (node (lf 102816619602099) (lf 6862999529118679597084) (lf 102816619602099) (lf 102816619602099)) (node (lf 1613973) (lf 1004410480049553444) (lf 1613973) (lf 1613973)) (node (lf 16846119099) (lf 8117306059743079727116) (lf 16846119099) (lf 16846119099))) (node (node (lf 31337759301653) (lf 837768497676632116) (lf 31337759301653) (lf 31337759301653)) (node (lf 9076653869361651925158) (lf 8053850152) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 942187) (lf 1099000916571226162) (lf 942187) (lf 942187)) (node (lf 3162371) (lf 6789149498030877360148) (lf 3162371) (lf 3162371))) (node (node (lf 1319055) (lf 131952334995552) (lf 1319055) (lf 1319055)) (node (lf 532543) (lf 113257751511118) (lf 532543) (lf 532543)) (node (lf 13282196226605860028456) (lf 1044946177043005514) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3391803) (lf 8707691955289546227748) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355835527) (lf 3539325) (lf 1044932977064640562) (lf 13355835527)) (node (lf 11745452171) (lf 100059182333976) (lf 11745452171) (lf 11745452171)) (node (lf 6241689613) (lf 1004423672578670604) (lf 6241689613) (lf 6241689613)) (node (lf 2007157) (lf 8117369107938839773192) (lf 2007157) (lf 2007157))) (node (node (lf 9731956873) (lf 878300893853155356) (lf 9003002007648207601732) (lf 9731956873)) (node (lf 33538661834789) (lf 9298023790048298139676) (lf 33538661834789) (lf 33538661834789)) (node (lf 67626072694859) (lf 1098968476817285156) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067245805) (lf 8117333081340843999244) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 6107389979) (lf 1080963977066709046) (lf 6107389979) (lf 6107389979)) (node (lf 35737953542169) (lf 837768493180338228) (lf 35737953542169) (lf 35737953542169)) (node (lf 1597603) (lf 107758515421244) (lf 1597603) (lf 1597603)) (node (lf 3375377) (lf 8117396136133673811988) (lf 3375377) (lf 3375377))) (node (node (lf 6509830173) (lf 927820693310210064) (lf 6509830173) (lf 6509830173)) (node (lf 12953526433) (lf 105015709261880) (lf 12953526433) (lf 12953526433)) (node (lf 16040943787) (lf 1044956072647655516) (lf 16040943787) (lf 16040943787)) (node (lf 3195205) (lf 8707773020082839044132) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597573) (lf 3440987) (lf 8117369124431514189862) (lf 1597573)) (node (lf 1351717) (lf 79172890591248) (lf 1351717) (lf 1351717)) (node (lf 15503843527) (lf 1004410478170505224) (lf 15503843527) (lf 15503843527)) (node (lf 7449927727) (lf 7231754255613330292744) (lf 7449927727) (lf 7449927727))) (node (node (lf 5033287691) (lf 783715955024183312) (lf 9003074055346641010738) (lf 5033287691)) (node (lf 61026049777679) (lf 1135009369000722456) (lf 61026049777679) (lf 61026049777679)) (node (lf 7584096335) (lf 882810540257738772) (lf 7584096335) (lf 7584096335)) (node (lf 8121147495) (lf 8707745983091911983112) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161436819) (lf 107214061027368) (lf 14161436819) (lf 14161436819)) (node (lf 134702322573477) (lf 864790088797028392) (lf 134702322573477) (lf 134702322573477)) (node (lf 68725987057755) (lf 1004410480452206634) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105591) (lf 1044912086343712780) (lf 2105591) (lf 2105591))) (node (node (lf 51131384569877) (lf 1080969474624847936) (lf 51131384569877) (lf 51131384569877)) (node (lf 32439015923739) (lf 100063611977782) (lf 32439015923739) (lf 32439015923739)) (node (lf 16443547845) (lf 945863686705791044) (lf 16443547845) (lf 16443547845)) (node (lf 3195173) (lf 9002920916466635718676) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483134469) (lf 3539303) (lf 8117450189224807006246) (lf 2483134469)) (node (lf 100617059360903) (lf 864770299735310352) (lf 100617059360903) (lf 100617059360903)) (node (lf 7181393995) (lf 1098953083654496264) (lf 7181393995) (lf 7181393995)) (node (lf 7584194665) (lf 6272631650169745866760) (lf 7584194665) (lf 7584194665))) (node (node (lf 9731940491) (lf 1080953530431176720) (lf 8707854095871248138296) (lf 9731940491)) (node (lf 1581201) (lf 138546787581976) (lf 1581201) (lf 1581201)) (node (lf 1810643) (lf 1099000914557960212) (lf 1810643) (lf 1810643)) (node (lf 2056315) (lf 6272559594774731063308) (lf 2056315) (lf 2056315))) (node (node (lf 12147925125) (lf 138549404860456) (lf 12147925125) (lf 12147925125)) (node (lf 65424633258007) (lf 105559559241768) (lf 65424633258007) (lf 65424633258007)) (node (lf 778331) (lf 1004410480989077554) (lf 778331) (lf 778331)) (node (lf 8658067553) (lf 9003074034455920082956) (lf 8658067553) (lf 8658067553))) (node (node (lf 990879889489084556) (lf 131952334995542) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 33539064504349) (lf 8855365002464456196160) (lf 33539064504349) (lf 33539064504349)) (node (lf 16040911015) (lf 1004418178912763974) (lf 16040911015) (lf 16040911015)) (node (lf 3506479) (lf 765702100633337892) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1105927) (lf 3252619) (lf 1044928579018129450) (lf 1105927)) (node (lf 57727112224777) (lf 1080943083460100112) (lf 57727112224777) (lf 57727112224777)) (node (lf 7315480645) (lf 882810539720867852) (lf 7315480645) (lf 7315480645)) (node (lf 7986896947) (lf 8560036922513145774088) (lf 7986896947) (lf 7986896947))) (node (node (lf 13892722831) (lf 10939449368) (lf 1062977062656868412) (lf 13892722831)) (node (lf 102816619585683) (lf 8855247889082935050268) (lf 102816619585683) (lf 102816619585683)) (node (lf 16443482261) (lf 909832139095752740) (lf 16443482261) (lf 16443482261)) (node (lf 68727732084797) (lf 6567788564747913576460) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 84626873552489231146975240) (lf 981891933230809140) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1515577) (lf 6862999539014284247086) (lf 1515577) (lf 1515577)) (node (lf 1990885) (lf 1004410481391730744) (lf 1990885) (lf 1990885)) (node (lf 3285391) (lf 8560036929110215540756) (lf 3285391) (lf 3285391))) (node (node (lf 1269903) (lf 138549404860512) (lf 1269903) (lf 1269903)) (node (lf 1581247) (lf 8053850198) (lf 1581247) (lf 1581247)) (node (lf 1925227) (lf 1062972121162809418) (lf 1925227) (lf 1925227)) (node (lf 3178813) (lf 945846087204700196) (lf 3178813) (lf 3178813)))) (node (node (node (lf 7305658333200028598407) (lf 3441023) (lf 7748515314347014651954) (lf 7305658333200028598407)) (node (lf 8633913991695749628042) (lf 131948911853592) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5302214727) (lf 1062926485121916940) (lf 5302214727) (lf 5302214727)) (node (lf 13724936103172250681444) (lf 828737102253850632) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 720655664502898824) (lf 878304192388087836) (lf 9003002008747719229510) (lf 720655664502898824)) (node (lf 64324987412517) (lf 9298086840443081441308) (lf 64324987412517) (lf 64324987412517)) (node (lf 104576584825608357357961242) (lf 1004400584578973734) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139104664527069) (lf 7748434228663000907788) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14698127515) (lf 864793393975787578) (lf 14698127515) (lf 14698127515)) (node (lf 66524279119897) (lf 8855301945472603127860) (lf 66524279119897) (lf 66524279119897)) (node (lf 7852597349) (lf 115461539381308) (lf 7852597349) (lf 7852597349)) (node (lf 3195157) (lf 882786895388966932) (lf 3195157) (lf 3195157))) (node (node (lf 4362346513) (lf 702640709391581200) (lf 4362346513) (lf 4362346513)) (node (lf 565315) (lf 134153237332063) (lf 565315) (lf 565315)) (node (lf 9224444023324234301610) (lf 1062972122370768988) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3342661) (lf 8707908128071660404772) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 155653) (lf 3342663) (lf 7231889380094826070054) (lf 155653)) (node (lf 12953329809) (lf 8043483056850111528976) (lf 12953329809) (lf 12953329809)) (node (lf 1630403) (lf 860277697908342792) (lf 1630403) (lf 1630403)) (node (lf 16175177963) (lf 1099005865245966440) (lf 16175177963) (lf 16175177963))) (node (node (lf 9740061023700435124228) (lf 107214463729699) (lf 8707755013380910923826) (lf 9740061023700435124228)) (node (lf 15906201765) (lf 98962489376792) (lf 15906201765) (lf 15906201765)) (node (lf 131405532717255) (lf 1004392886789505044) (lf 131405532717255) (lf 131405532717255)) (node (lf 13724936103172250566708) (lf 8707691939896383438856) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 3422740499) (lf 107212853395484) (lf 8707908148962381332554) (lf 3422740499)) (node (lf 31339638464533) (lf 981870488727535644) (lf 31339638464533) (lf 31339638464533)) (node (lf 138003542139083) (lf 1004411579695415334) (lf 138003542139083) (lf 138003542139083)) (node (lf 1139548161054703836) (lf 7231952416195958210572) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 14698373275) (lf 1080971125435793466) (lf 14698373275) (lf 14698373275)) (node (lf 94300641436780481776877608) (lf 98962489655348) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 7315693605) (lf 129755190755388) (lf 7315693605) (lf 7315693605)) (node (lf 3424537) (lf 1044916484390223892) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1204363) (lf 3408225) (lf 7748461264554416341030) (lf 1204363)) (node (lf 10773348927598900822020) (lf 7600869285471334072336) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15637995717) (lf 1004413776705437704) (lf 15637995717) (lf 15637995717)) (node (lf 16175194319) (lf 9002641686692668473352) (lf 16175194319) (lf 16175194319))) (node (node (lf 13624254603) (lf 837759150552727568) (lf 1098979471933276216) (lf 13624254603)) (node (lf 16040452267) (lf 1135012667535654936) (lf 16040452267) (lf 16040452267)) (node (lf 925713) (lf 1004413777510744084) (lf 925713) (lf 925713)) (node (lf 16577880247) (lf 9002920909869565952008) (lf 16577880247) (lf 16577880247))) (node (node (lf 10182728842672787832836) (lf 105564055535656) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 134702322458773) (lf 1135006070465789992) (lf 134702322458773) (lf 134702322458773)) (node (lf 8389402717) (lf 1004423674591936554) (lf 8389402717) (lf 8389402717)) (node (lf 2056431) (lf 8560172032700990390284) (lf 2056431) (lf 2056431))) (node (node (lf 85837127663781805736230924) (lf 113262784593998) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 138001260109995) (lf 8855301948771138011194) (lf 138001260109995) (lf 138001260109995)) (node (lf 7449944167) (lf 1004423676336767044) (lf 7449944167) (lf 7449944167)) (node (lf 3162407) (lf 6272640672762163413028) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9463472261) (lf 3178861) (lf 8117477210822571278374) (lf 9463472261)) (node (lf 1035923583015338118) (lf 8855364976076177129488) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129206509461643) (lf 738667311078342668) (lf 129206509461643) (lf 129206509461643)) (node (lf 16175194345) (lf 7453223270889304653832) (lf 16175194345) (lf 16175194345))) (node (node (lf 702640716170477700) (lf 1135014318145765392) (lf 945863679390810172) (lf 702640716170477700)) (node (lf 32439284441139) (lf 85768349745180) (lf 32439284441139) (lf 32439284441139)) (node (lf 16443482323) (lf 1004400584444756004) (lf 16443482323) (lf 16443482323)) (node (lf 16980599019) (lf 8707529812508821061644) (lf 16980599019) (lf 16980599019))) (node (node (lf 5838675991) (lf 107214061355054) (lf 5838675991) (lf 5838675991)) (node (lf 101717107957911) (lf 1080977167783411752) (lf 101717107957911) (lf 101717107957911)) (node (lf 12987084341976450695200) (lf 945860937054306354) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8657969249) (lf 7231862348601457147924) (lf 8657969249) (lf 8657969249))) (node (node (lf 221207) (lf 119857706958938) (lf 221207) (lf 221207)) (node (lf 68723839311901) (lf 1135012667535917120) (lf 68723839311901) (lf 68723839311901)) (node (lf 1908841) (lf 1062958370959122502) (lf 1908841) (lf 1908841)) (node (lf 3309875) (lf 8117369123332002562084) (lf 3309875) (lf 3309875)))) (node (node (node (lf 2617368583) (lf 3506553) (lf 9003074050948594499626) (lf 2617368583)) (node (lf 32438747488267) (lf 864776894657298456) (lf 32438747488267) (lf 32438747488267)) (node (lf 761925) (lf 909832137485139980) (lf 761925) (lf 761925)) (node (lf 16846332147) (lf 8117333079141820743688) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892968591) (lf 131952334995480) (lf 8117477227315245695044) (lf 13892968591)) (node (lf 8929061900174174208146) (lf 837755300651417628) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 12617996332616565440534) (lf 990896932388569124) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 68727329235005) (lf 8117315066942334484492) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10330428900450345582600) (lf 1135014320561684532) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 35737953558569) (lf 927837187193028654) (lf 35737953558569) (lf 35737953558569)) (node (lf 1892547) (lf 1004418177973239864) (lf 1892547) (lf 1892547)) (node (lf 3211529) (lf 6789203541226405904404) (lf 3211529) (lf 3211529))) (node (node (lf 1564815) (lf 1135039060579942512) (lf 1564815) (lf 1564815)) (node (lf 35738222010401) (lf 131949449314400) (lf 35738222010401) (lf 35738222010401)) (node (lf 8255266859) (lf 990907373118521426) (lf 8255266859) (lf 8255266859)) (node (lf 3408193) (lf 7453367401470543560740) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 548875) (lf 3293523) (lf 8560054953404329705510) (lf 548875)) (node (lf 319523) (lf 9297861653864642740240) (lf 319523) (lf 319523)) (node (lf 1459221259480481796) (lf 860285394489851912) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16980484325) (lf 1099008066416705644) (lf 16980484325) (lf 16980484325))) (node (node (lf 9731907717) (lf 138551552344099) (lf 8560235103986494619698) (lf 9731907717)) (node (lf 1941645) (lf 864791188308672536) (lf 1941645) (lf 1941645)) (node (lf 999912930287337614) (lf 860285395295158292) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16980549861) (lf 990866690986704904) (lf 16980549861) (lf 16980549861))) (node (node (lf 10134659219) (lf 107212853477404) (lf 8707908158857985982556) (lf 10134659219)) (node (lf 64325524299813) (lf 1134992876326617116) (lf 64325524299813) (lf 64325524299813)) (node (lf 9224371956933029675210) (lf 1044957720237375526) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007735) (lf 8560117989505461846028) (lf 1007735) (lf 1007735))) (node (node (lf 51129237069845) (lf 1135014320964337722) (lf 51129237069845) (lf 51129237069845)) (node (lf 105565532897460) (lf 98964100350004) (lf 105565532897460) (lf 105565532897460)) (node (lf 15906709733) (lf 891820491177246788) (lf 15906709733) (lf 15906709733)) (node (lf 3490077) (lf 8117450179329202356244) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597587) (lf 3514795) (lf 882796790993616934) (lf 1597587)) (node (lf 1368103) (lf 9297969740255699828752) (lf 1368103) (lf 1368103)) (node (lf 1908933) (lf 990896930509520904) (lf 1908933) (lf 1908933)) (node (lf 16040911023) (lf 666607515668217864) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624369291) (lf 927831143100301328) (lf 8560172056890246201400) (lf 13624369291)) (node (lf 131403384971431) (lf 6443155480) (lf 131403384971431) (lf 131403384971431)) (node (lf 63227757748243) (lf 990896931314827284) (lf 63227757748243) (lf 63227757748243)) (node (lf 70926621122665) (lf 8707854069482969071624) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10182836931263069331460) (lf 119857706909736) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1098977826827436180) (lf 100063611633704) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16980353243) (lf 1098983323848310826) (lf 16980353243) (lf 16980353243)) (node (lf 2023647) (lf 8707773006888699510796) (lf 2023647) (lf 2023647))) (node (node (lf 88521223348365) (lf 1080977171206242382) (lf 88521223348365) (lf 88521223348365)) (node (lf 1126004372998078634) (lf 927843785873408058) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6912794663) (lf 1062957271447494724) (lf 6912794663) (lf 6912794663)) (node (lf 3162411) (lf 7453232293481722200100) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10000375941) (lf 3457393) (lf 8560280133385698639910) (lf 10000375941)) (node (lf 22542605918217) (lf 1080943082923016208) (lf 22542605918217) (lf 22542605918217)) (node (lf 1053962173196812426) (lf 1004396184787566604) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1153054011731837160) (lf 8707601867903835865096) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 3154239499) (lf 107214061027352) (lf 1098986069003108412) (lf 3154239499)) (node (lf 92487031319406406334308386) (lf 6862972507520915324956) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 2007261) (lf 122606552842276) (lf 2007261) (lf 2007261)) (node (lf 16846315707) (lf 738667308729532428) (lf 16846315707) (lf 16846315707))) (node (node (lf 12282159239) (lf 1080959579020197934) (lf 12282159239) (lf 12282159239)) (node (lf 100617327796375) (lf 119853210615848) (lf 100617327796375) (lf 100617327796375)) (node (lf 942183) (lf 1062954527366152242) (lf 942183) (lf 942183)) (node (lf 17249050817) (lf 8707601874500905631764) (lf 17249050817) (lf 17249050817))) (node (node (lf 86441664369572614215221262) (lf 119859854639194) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 11658900734477227950108) (lf 113256140816462) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 13282196226605860044900) (lf 1099000917913403462) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3506487) (lf 7453313358275015016484) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11208302727) (lf 3391869) (lf 882803388063383602) (lf 11208302727)) (node (lf 10994736874783047434250) (lf 85769960259608) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 761869) (lf 1004418175020449804) (lf 761869) (lf 761869)) (node (lf 16846315699) (lf 801715504489578504) (lf 16846315699) (lf 16846315699))) (node (node (lf 10035172900632860393480) (lf 107212853018652) (lf 8560235113882099269700) (lf 10035172900632860393480)) (node (lf 31339638579237) (lf 864776896805077020) (lf 31339638579237) (lf 31339638579237)) (node (lf 51133398278219) (lf 1062939679261450276) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658288700) (lf 6789167508031340363788) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6107127827) (lf 981884785264377910) (lf 6107127827) (lf 6107127827)) (node (lf 66524279136297) (lf 819754096281436212) (lf 66524279136297) (lf 66524279136297)) (node (lf 1925283) (lf 1098983324787834936) (lf 1925283) (lf 1925283)) (node (lf 3178765) (lf 9002812830075578630164) (lf 3178765) (lf 3178765))) (node (node (lf 2214830105) (lf 810727101253746704) (lf 2214830105) (lf 2214830105)) (node (lf 96718788228421268288241696) (lf 105012756471820) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15906726091) (lf 1098993770618060882) (lf 15906726091) (lf 15906726091)) (node (lf 3522881) (lf 9002893903664964468772) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1138821) (lf 3490135) (lf 801731997163995174) (lf 1138821)) (node (lf 1368227) (lf 927820693310341136) (lf 1368227) (lf 1368227)) (node (lf 12027736550504854511682) (lf 122604673794056) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7584210991) (lf 6272523563778688778248) (lf 7584210991) (lf 7584210991))) (node (node (lf 2885787659) (lf 878287698908119056) (lf 9003001997752602951730) (lf 2885787659)) (node (lf 25841409253391) (lf 1135007169977434136) (lf 25841409253391) (lf 25841409253391)) (node (lf 794703) (lf 81368088805396) (lf 794703) (lf 794703)) (node (lf 1135041812513980596) (lf 7453367386077380771848) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 14161207443) (lf 107212853674012) (lf 14161207443) (lf 14161207443)) (node (lf 101716973740181) (lf 864786790262095912) (lf 101716973740181) (lf 101716973740181)) (node (lf 9224371956382669815962) (lf 860288695306485802) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 974911) (lf 909804095509331980) (lf 974911) (lf 974911))) (node (node (lf 33537319477261) (lf 981890282822516800) (lf 33537319477261) (lf 33537319477261)) (node (lf 1531963) (lf 9297996782744185028662) (lf 1531963) (lf 1531963)) (node (lf 16443613413) (lf 909834889686761540) (lf 16443613413) (lf 16443613413)) (node (lf 3490079) (lf 9002902902068126203924) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483101701) (lf 3260771) (lf 1062940778772791334) (lf 2483101701)) (node (lf 56628540203047) (lf 8855274904083629555728) (lf 56628540203047) (lf 56628540203047)) (node (lf 127556637982856) (lf 1062972116733624328) (lf 127556637982856) (lf 127556637982856)) (node (lf 62129856946281) (lf 8707529810309797806088) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1946296333) (lf 981874338628845584) (lf 8707773031077955321912) (lf 1946296333)) (node (lf 1433745) (lf 8053850136) (lf 1433745) (lf 1433745)) (node (lf 12470512453668770955282) (lf 1062972117538930708) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 13872496543863466164280) (lf 9003074032256896827400) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 99516339626117) (lf 131952334995496) (lf 99516339626117) (lf 99516339626117)) (node (lf 31339772698647) (lf 1080966172666970152) (lf 31339772698647) (lf 31339772698647)) (node (lf 138553297944732) (lf 105015306321970) (lf 138553297944732) (lf 138553297944732)) (node (lf 2105473) (lf 8707854071681992327180) (lf 2105473) (lf 2105473))) (node (node (lf 720662262378037388) (lf 119859854393430) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 35738222026805) (lf 9298239979323086733370) (lf 35738222026805) (lf 35738222026805)) (node (lf 15638257863) (lf 1099000917779185732) (lf 15638257863) (lf 15638257863)) (node (lf 3326251) (lf 8707610890496253411364) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13221666949) (lf 3195253) (lf 9003056034351061729318) (lf 13221666949)) (node (lf 57727112241161) (lf 1080943082923098128) (lf 57727112241161) (lf 57727112241161)) (node (lf 893003) (lf 1004403881369075724) (lf 893003) (lf 893003)) (node (lf 7852679251) (lf 747672308961034248) (lf 7852679251) (lf 7852679251))) (node (node (lf 5301985295) (lf 105564055535640) (lf 1044956066809086012) (lf 5301985295)) (node (lf 100617462112403) (lf 7084360458003596869660) (lf 100617462112403) (lf 100617462112403)) (node (lf 2007189) (lf 891817740586237988) (lf 2007189) (lf 2007189)) (node (lf 9298289549712696230074) (lf 8560027917512914272268) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 18143619751945) (lf 878304193998700596) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076653869361651925142) (lf 138546787385384) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 106994141370981130044981282) (lf 105015708975160) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3187075) (lf 747678906030800916) (lf 3187075) (lf 3187075))) (node (node (lf 1564833) (lf 131954482479200) (lf 1564833) (lf 1564833)) (node (lf 516155) (lf 1080977168320561230) (lf 516155) (lf 516155)) (node (lf 16175145191) (lf 1044957722653294666) (lf 16175145191) (lf 16175145191)) (node (lf 3440955) (lf 9002839860469435924516) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11208417415) (lf 3359103) (lf 1062947375842558002) (lf 11208417415)) (node (lf 15772016811) (lf 102258474024984) (lf 15772016811) (lf 15772016811)) (node (lf 7315431437) (lf 1044940126306500620) (lf 7315431437) (lf 7315431437)) (node (lf 68727597867123) (lf 8560090965708674318344) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9731940489) (lf 819744752848519196) (lf 8707908145663846449220) (lf 9731940489)) (node (lf 33538661834773) (lf 8043708243428550230044) (lf 33538661834773) (lf 33538661834773)) (node (lf 50033349713947) (lf 1099000915631702052) (lf 50033349713947) (lf 50033349713947)) (node (lf 139105067180253) (lf 6789203536828359393292) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10537361555) (lf 107214598504502) (lf 10537361555) (lf 10537361555)) (node (lf 66524816023605) (lf 8855274923874838855732) (lf 66524816023605) (lf 66524816023605)) (node (lf 8929278100447367282850) (lf 122608700391484) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457297) (lf 8560117993903508357140) (lf 3457297) (lf 3457297))) (node (node (lf 2214797329) (lf 79171279847440) (lf 2214797329) (lf 2214797329)) (node (lf 17248559289) (lf 107764958093380) (lf 17248559289) (lf 17248559289)) (node (lf 16846250187) (lf 1044957723861254236) (lf 16846250187) (lf 16846250187)) (node (lf 3227973) (lf 8560280132286187012132) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1138823) (lf 3490139) (lf 8707664934791293583398) (lf 1138823)) (node (lf 10773132748219717271556) (lf 1134986279256391696) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 13893165191) (lf 891817738707189768) (lf 13893165191) (lf 13893165191)) (node (lf 7449731119) (lf 7453115184498247565320) (lf 7449731119) (lf 7449731119))) (node (node (lf 5033517067) (lf 878297594512916496) (lf 882806686598266936) (lf 5033517067)) (node (lf 11142328850567594852366) (lf 927847081589604376) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 6510206993) (lf 1004410478975811604) (lf 6510206993) (lf 6510206993)) (node (lf 8121147479) (lf 9002893888271801679880) (lf 8121147479) (lf 8121147479))) (node (node (lf 7748434236364146507923) (lf 107214463729704) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322573461) (lf 927840484519739432) (lf 134702322573461) (lf 134702322573461)) (node (lf 53332555816989) (lf 891817740988891178) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105583) (lf 1062926485121630220) (lf 2105583) (lf 2105583))) (node (node (lf 51131384569869) (lf 1080971125838446656) (lf 51131384569869) (lf 51131384569869)) (node (lf 67623924949035) (lf 1080963974181027894) (lf 67623924949035) (lf 67623924949035)) (node (lf 16443547813) (lf 945863680263340100) (lf 16443547813) (lf 16443547813)) (node (lf 3227941) (lf 8707854076080038838292) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630618117) (lf 3178857) (lf 8560172046994641551398) (lf 4630618117)) (node (lf 127005875364007) (lf 8855301925681393827856) (lf 127005875364007) (lf 127005875364007)) (node (lf 50033081278475) (lf 1099000913752653832) (lf 50033081278475) (lf 50033081278475)) (node (lf 8657969257) (lf 6567779555349635563528) (lf 8657969257) (lf 8657969257))) (node (node (lf 10537246859) (lf 1080971122617221136) (lf 9003002001051137835064) (lf 10537246859)) (node (lf 1974465) (lf 810733698323644444) (lf 1974465) (lf 1974465)) (node (lf 1728709) (lf 1004393987374891044) (lf 1728709) (lf 1728709)) (node (lf 8389615707) (lf 6567707499954620760076) (lf 8389615707) (lf 8389615707))) (node (node (lf 810733704834072708) (lf 138551552344104) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 93696104730989123407855654) (lf 1080969471201902632) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778327) (lf 891817741525762098) (lf 778327) (lf 778327)) (node (lf 8658067521) (lf 6125057704176870785044) (lf 8658067521) (lf 8658067521))) (node (node (lf 990878240020267148) (lf 131954482479190) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 68723570860085) (lf 9298086860234290741312) (lf 68723570860085) (lf 68723570860085)) (node (lf 16577781959) (lf 990900776048754758) (lf 16577781959) (lf 16577781959)) (node (lf 3522863) (lf 8560054952304818077732) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1006706695) (lf 3375481) (lf 8117450191423830261802) (lf 1006706695)) (node (lf 57728185999369) (lf 9298239956233342550032) (lf 57728185999369) (lf 57728185999369)) (node (lf 5033730061) (lf 882782499154460684) (lf 5033730061) (lf 5033730061)) (node (lf 8255332435) (lf 8707610875103090622472) (lf 8255332435) (lf 8255332435))) (node (node (lf 11745222795) (lf 13086933016) (lf 1099005860212703292) (lf 11745222795)) (node (lf 133603213631667) (lf 9297969746852769595420) (lf 133603213631667) (lf 133603213631667)) (node (lf 16443285653) (lf 1004413778584485924) (lf 16443285653) (lf 16443285653)) (node (lf 70926889558125) (lf 6789149493632830849036) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10330320810210796666888) (lf 98966986031156) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 35737953558581) (lf 6863008546213539004462) (lf 35737953558581) (lf 35737953558581)) (node (lf 1876163) (lf 891817741928415288) (lf 1876163) (lf 1876163)) (node (lf 3293443) (lf 8707610881700160389140) (lf 3293443) (lf 3293443))) (node (node (lf 1564827) (lf 138551552344160) (lf 1564827) (lf 1564827)) (node (lf 1564859) (lf 138546787385430) (lf 1564859) (lf 1564859)) (node (lf 7449976939) (lf 1098989372571549770) (lf 7449976939) (lf 7449976939)) (node (lf 3277117) (lf 990882084149493796) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1122313) (lf 3473791) (lf 8117450195821876772914) (lf 1122313)) (node (lf 1400997) (lf 8053391384) (lf 1400997) (lf 1400997)) (node (lf 7449731143) (lf 1062972117002059788) (lf 7449731143) (lf 7449731143)) (node (lf 112434676557187077582389300) (lf 7231952413996934955016) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1204243) (lf 864780749122306076) (lf 9003074066341757288518) (lf 1204243)) (node (lf 64324987412501) (lf 981870486714236956) (lf 64324987412501) (lf 64324987412501)) (node (lf 104576584825608357357895706) (lf 860288695038050342) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445872513900345131228) (lf 8117369110137863028748) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12550627475) (lf 107214866661434) (lf 12550627475) (lf 12550627475)) (node (lf 35737953443865) (lf 864790092555223092) (lf 35737953443865) (lf 35737953443865)) (node (lf 7047258181) (lf 122609640030268) (lf 7047258181) (lf 7047258181)) (node (lf 3277077) (lf 891794094777925652) (lf 3277077) (lf 3277077))) (node (node (lf 6509830161) (lf 6641530507245635469328) (lf 6509830161) (lf 6509830161)) (node (lf 581699) (lf 860264503768612872) (lf 581699) (lf 581699)) (node (lf 1941613) (lf 1098999263142862940) (lf 1941613) (lf 1941613)) (node (lf 3162439) (lf 9003056033251550101540) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 286725) (lf 3162451) (lf 7453250308979743342630) (lf 286725)) (node (lf 105563922071696) (lf 702640713149677584) (lf 105563922071696) (lf 105563922071696)) (node (lf 1663171) (lf 1004392885984198664) (lf 1663171) (lf 1663171)) (node (lf 16980484331) (lf 1099005860212703327) (lf 16980484331) (lf 16980484331))) (node (node (lf 9740061028098481635332) (lf 13086933027) (lf 9002902918560800620594) (lf 9740061028098481635332)) (node (lf 15906201741) (lf 1080962874132037656) (lf 15906201741) (lf 15906201741)) (node (lf 113813078204559) (lf 1004393986301149204) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980549875) (lf 9002839845076273135624) (lf 16980549875) (lf 16980549875))) (node (node (lf 3422773267) (lf 981874339434151964) (lf 8560280157574954451026) (lf 3422773267)) (node (lf 64325255864357) (lf 9298140883638609985564) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510733373595) (lf 1004413778718703654) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153060609204256988) (lf 7305739392490930634764) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 8043618171440365453450) (lf 102265521111098) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115288719541) (lf 981883681256456244) (lf 106115288719541) (lf 106115288719541)) (node (lf 7852564549) (lf 129757338239036) (lf 7852564549) (lf 7852564549)) (node (lf 3490073) (lf 1062930883168141332) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1335435) (lf 3440993) (lf 8117396146029278461990) (lf 1335435)) (node (lf 12148056197) (lf 810727104206766096) (lf 12148056197) (lf 12148056197)) (node (lf 13356277897) (lf 945860934235734024) (lf 13356277897) (lf 13356277897)) (node (lf 16040943823) (lf 6051198663690790535176) (lf 16040943823) (lf 16040943823))) (node (node (lf 11476787339) (lf 864780748316999696) (lf 7305793459875714990136) (lf 11476787339)) (node (lf 11745419407) (lf 113256140750872) (lf 11745419407) (lf 11745419407)) (node (lf 7584096273) (lf 945860935041040404) (lf 7584096273) (lf 7584096273)) (node (lf 16577781943) (lf 8117513223126915891208) (lf 16577781943) (lf 16577781943))) (node (node (lf 10182836931263069331474) (lf 107215269134376) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 828761849185206420) (lf 837769590141796392) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 6510321693) (lf 1044940128319766570) (lf 6510321693) (lf 6510321693)) (node (lf 2056415) (lf 8707745985290935238668) (lf 2056415) (lf 2056415))) (node (node (lf 86322065875085) (lf 981897981551394894) (lf 86322065875085) (lf 86322065875085)) (node (lf 138001260109979) (lf 864793391090106426) (lf 138001260109979) (lf 138001260109979)) (node (lf 7986815079) (lf 1044942878508122180) (lf 7986815079) (lf 7986815079)) (node (lf 3309863) (lf 6789149506826970382372) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000343173) (lf 3244397) (lf 8707773021182350671910) (lf 10000343173)) (node (lf 1035927981061849222) (lf 927820696129224720) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1053962173398212802) (lf 1004392886252634124) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175177961) (lf 7748371176069194350600) (lf 16175177961) (lf 16175177961))) (node (node (lf 1171471) (lf 89620666875928) (lf 990899676335603772) (lf 1171471)) (node (lf 32439284424723) (lf 1080949679992406044) (lf 32439284424723) (lf 32439284424723)) (node (lf 16443400389) (lf 860288694903832612) (lf 16443400389) (lf 16443400389)) (node (lf 16980599003) (lf 9002677717688710758412) (lf 16980599003) (lf 16980599003))) (node (node (lf 3691175955) (lf 981891932828155950) (lf 3691175955) (lf 3691175955)) (node (lf 135802102669491) (lf 113257751363624) (lf 135802102669491) (lf 135802102669491)) (node (lf 843877) (lf 1004418177570586674) (lf 843877) (lf 843877)) (node (lf 8657969217) (lf 7453223277486374420500) (lf 8657969217) (lf 8657969217))) (node (node (lf 516123) (lf 119859854442586) (lf 516123) (lf 516123)) (node (lf 68723570810909) (lf 1080969471739166784) (lf 68723570810909) (lf 68723570810909)) (node (lf 66527500754985) (lf 1062972120894373958) (lf 66527500754985) (lf 66527500754985)) (node (lf 3326259) (lf 9002812838871671652388) (lf 3326259) (lf 3326259)))) (node (node (node (lf 4765048839) (lf 3539321) (lf 828760191998033970) (lf 4765048839)) (node (lf 58827831894059) (lf 981870486713761816) (lf 58827831894059) (lf 58827831894059)) (node (lf 892997) (lf 1004413776973873164) (lf 892997) (lf 892997)) (node (lf 16443662547) (lf 8560054936911655288840) (lf 16443662547) (lf 16443662547))) (node (node (lf 7600842263877932630150) (lf 13087211544) (lf 8560199085085080240196) (lf 7600842263877932630150)) (node (lf 8929061901273685835922) (lf 9297996768450533867548) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12618104422856248672278) (lf 1004423674189283364) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68726792364093) (lf 8560036924712169029644) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1269787) (lf 837769597188259894) (lf 1269787) (lf 1269787)) (node (lf 35737953558553) (lf 1080959575597514798) (lf 35737953558553) (lf 35737953558553)) (node (lf 1892515) (lf 990896933730746424) (lf 1892515) (lf 1892515)) (node (lf 3260681) (lf 801722101559345172) (lf 3260681) (lf 3260681))) (node (node (lf 1826959) (lf 138551552344184) (lf 1826959) (lf 1826959)) (node (lf 70922862567481) (lf 1135039055815114848) (lf 70922862567481) (lf 70922862567481)) (node (lf 7181262891) (lf 1044950575089516626) (lf 7181262891) (lf 7181262891)) (node (lf 3440961) (lf 8117450188125295378468) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 286739) (lf 3342675) (lf 8707628905994274553894) (lf 286739)) (node (lf 352291) (lf 810727101253877776) (lf 352291) (lf 352291)) (node (lf 1876165) (lf 860288693024784392) (lf 1876165) (lf 1876165)) (node (lf 1135039063399416036) (lf 5460866824533992112136) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 79174032212100) (lf 89619861536784) (lf 8707809056576439468082) (lf 79174032212100)) (node (lf 15906152589) (lf 100062001020952) (lf 15906152589) (lf 15906152589)) (node (lf 1071978770998050958) (lf 1004400583371014164) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 139104664461493) (lf 1044909887320457224) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10403094675) (lf 1080953531236483100) (lf 9003056064037875679324) (lf 10403094675)) (node (lf 64325524299797) (lf 9298239962830412316700) (lf 64325524299797) (lf 64325524299797)) (node (lf 8191345281055680184474) (lf 1062972118746890278) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1007727) (lf 8707691942095406694412) (lf 1007727) (lf 1007727))) (node (node (lf 33537051025421) (lf 927847087293972544) (lf 33537051025421) (lf 33537051025421)) (node (lf 12416630964) (lf 1135006070466150452) (lf 12416630964) (lf 12416630964)) (node (lf 16443580645) (lf 891820484734795844) (lf 16443580645) (lf 16443580645)) (node (lf 3522845) (lf 8560172037099036901396) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7158066364012550996100) (lf 3539297) (lf 909818389160493094) (lf 7158066364012550996100)) (node (lf 30239724216359) (lf 819734305072136208) (lf 30239724216359) (lf 30239724216359)) (node (lf 1613961) (lf 1004423672310235144) (lf 1613961) (lf 1613961)) (node (lf 16040714415) (lf 7231790284410349322248) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624500363) (lf 927848735286345744) (lf 8707746009480191049784) (lf 13624500363)) (node (lf 131403384938639) (lf 119853210615832) (lf 131403384938639) (lf 131403384938639)) (node (lf 12470512453668972421186) (lf 1004423673115541524) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 66528306077753) (lf 9003001974662858768392) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 99516339626131) (lf 119859854393384) (lf 99516339626131) (lf 99516339626131)) (node (lf 1098979476296204436) (lf 1135007169977434152) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14832853149) (lf 1099000916034355242) (lf 14832853149) (lf 14832853149)) (node (lf 1958111) (lf 9002920912068589207564) (lf 1958111) (lf 1958111))) (node (node (lf 121506840682645) (lf 1080977173353726030) (lf 121506840682645) (lf 121506840682645)) (node (lf 1126004372998078618) (lf 9298140900131284402234) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 108203214782563847118569510) (lf 1062972120760156228) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3244331) (lf 7748380198661611896868) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11074117765) (lf 3482023) (lf 8707854085975643488294) (lf 11074117765)) (node (lf 57727112241189) (lf 981863890047156240) (lf 57727112241189) (lf 57727112241189)) (node (lf 8634058124478159274122) (lf 860285394758287372) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1990771) (lf 9002749773083725561864) (lf 1990771) (lf 1990771))) (node (node (lf 5301723147) (lf 107214463729688) (lf 990902974870536252) (lf 5301723147)) (node (lf 92487031301390908245950482) (lf 7600842270470639566876) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1810581) (lf 882810541331480612) (lf 1810581) (lf 1810581)) (node (lf 16846250203) (lf 7231862344203410636812) (lf 16846250203) (lf 16846250203))) (node (node (lf 100065692762246) (lf 107214061633582) (lf 100065692762246) (lf 100065692762246)) (node (lf 135801968418983) (lf 1135026961187029032) (lf 135801968418983) (lf 135801968418983)) (node (lf 843843) (lf 1062972119552196658) (lf 843843) (lf 843843)) (node (lf 17248952513) (lf 9002749779680795328532) (lf 17248952513) (lf 17248952513))) (node (node (lf 1319067) (lf 1135026963804553306) (lf 1319067) (lf 1319067)) (node (lf 11658900736126696718364) (lf 981897974907617358) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 13282160193960349040680) (lf 990902981514461258) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3277113) (lf 8117396144929766834212) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13355786375) (lf 3416479) (lf 945853783786094642) (lf 13355786375)) (node (lf 10994736881380117200906) (lf 1134992876326060056) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 892941) (lf 990896930777956364) (lf 892941) (lf 892941)) (node (lf 16309182643) (lf 7231925392399170682888) (lf 16309182643) (lf 16309182643))) (node (node (lf 79724190736521) (lf 878297595318222876) (lf 8560280149878373056580) (lf 79724190736521)) (node (lf 31339638579221) (lf 8855301932278463594524) (lf 31339638579221) (lf 31339638579221)) (node (lf 67626206978131) (lf 1062972118612672548) (lf 67626206978131) (lf 67626206978131)) (node (lf 114852675792889672121417788) (lf 765688906493804556) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3959644171) (lf 981891933365026870) (lf 3959644171) (lf 3959644171)) (node (lf 66524279136281) (lf 9297978767246163886132) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990851) (lf 1099000916973879352) (lf 1990851) (lf 1990851)) (node (lf 3244301) (lf 828743699323617300) (lf 3244301) (lf 3244301))) (node (node (lf 2214830097) (lf 819734300642705424) (lf 2214830097) (lf 2214830097)) (node (lf 11806492703664705601568) (lf 122606552866852) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15906726059) (lf 1098993765584724050) (lf 15906726059) (lf 15906726059)) (node (lf 3547567) (lf 8117477209723059650596) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3539287) (lf 7231925408891845099558) (lf 1204357)) (node (lf 1400995) (lf 79171279978512) (lf 1400995) (lf 1400995)) (node (lf 12027736546106338197510) (lf 882810539452432392) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449960527) (lf 6789032397843495747592) (lf 7449960527) (lf 7449960527))) (node (node (lf 5033271307) (lf 89619861667856) (lf 8707908135768241799218) (lf 5033271307)) (node (lf 61026049810471) (lf 864793387331960856) (lf 61026049810471) (lf 61026049810471)) (node (lf 925775) (lf 105013293056020) (lf 925775) (lf 925775)) (node (lf 2023543) (lf 8117450172732132589576) (lf 2023543) (lf 2023543))) (node (node (lf 12013756563) (lf 1134996726765027356) (lf 12013756563) (lf 12013756563)) (node (lf 134702591025331) (lf 819754091852234792) (lf 134702591025331) (lf 134702591025331)) (node (lf 1810525) (lf 122606955495466) (lf 1810525) (lf 1810525)) (node (lf 115457138689183988937637950) (lf 945832893065166860) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 33537050976269) (lf 105564055797824) (lf 33537050976269) (lf 33537050976269)) (node (lf 33539064487979) (lf 864791192066850870) (lf 33539064487979) (lf 33539064487979)) (node (lf 15906676933) (lf 909834883244310596) (lf 15906676933) (lf 15906676933)) (node (lf 3522847) (lf 8117477200926966628372) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630585349) (lf 3309923) (lf 1098969576328626214) (lf 4630585349)) (node (lf 88859811084653856798556166) (lf 9297996761853464100880) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 1098953083654234120) (lf 1663051) (lf 1663051)) (node (lf 7584211049) (lf 9002677715489687502856) (lf 7584211049) (lf 7584211049))) (node (node (lf 1946263557) (lf 89619862126608) (lf 8117513249515194957880) (lf 1946263557)) (node (lf 1974447) (lf 138546787385368) (lf 1974447) (lf 1974447)) (node (lf 16309248211) (lf 1098983322371915796) (lf 16309248211) (lf 16309248211)) (node (lf 13872528070710259417144) (lf 6051198665889813790732) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10537312389) (lf 131954482479144) (lf 10537312389) (lf 10537312389)) (node (lf 65424767508519) (lf 1135009369000722472) (lf 65424767508519) (lf 65424767508519)) (node (lf 1826911) (lf 122607492366386) (lf 1826911) (lf 1826911)) (node (lf 8658067577) (lf 9003001976861882023948) (lf 8658067577) (lf 8658067577))) (node (node (lf 8117288054694580748428) (lf 10939531350) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 35738222026781) (lf 1135009369001230394) (lf 35738222026781) (lf 35738222026781)) (node (lf 15638257831) (lf 1004413780866187334) (lf 15638257831) (lf 15638257831)) (node (lf 3359023) (lf 9002758795676143108132) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221798021) (lf 3277173) (lf 9002812842170206535722) (lf 13221798021)) (node (lf 31338833158153) (lf 79172891050000) (lf 31338833158153) (lf 31338833158153)) (node (lf 614413) (lf 105012756185100) (lf 614413) (lf 614413)) (node (lf 7852679219) (lf 7231871349203642138632) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731956875) (lf 107215269134360) (lf 1062970465587003452) (lf 9731956875)) (node (lf 133602945179827) (lf 8043591149838238384156) (lf 133602945179827) (lf 133602945179827)) (node (lf 16443482309) (lf 891802892548751396) (lf 16443482309) (lf 16443482309)) (node (lf 2072701) (lf 8707601870102859120652) (lf 2072701) (lf 2072701))) (node (node (lf 31338296188949) (lf 927848737702264884) (lf 31338296188949) (lf 31338296188949)) (node (lf 9076653869361651826838) (lf 131949449314344) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1892581) (lf 122607895019576) (lf 1892581) (lf 1892581)) (node (lf 3195139) (lf 7231871355800711905300) (lf 3195139) (lf 3195139))) (node (node (lf 1826977) (lf 10939727968) (lf 1826977) (lf 1826977)) (node (lf 516151) (lf 119853210615894) (lf 516151) (lf 516151)) (node (lf 16175145189) (lf 1062960575552520266) (lf 16175145189) (lf 16175145189)) (node (lf 3506491) (lf 882795691481989156) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13355901063) (lf 3383707) (lf 1098976173398392882) (lf 13355901063)) (node (lf 12550758539) (lf 105557411561496) (lf 12550758539) (lf 12550758539)) (node (lf 7315628045) (lf 1044957718492545036) (lf 7315628045) (lf 7315628045)) (node (lf 68727597867109) (lf 8707664918298619166728) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10805715085) (lf 878301993364799516) (lf 9003056050843736145988) (lf 10805715085)) (node (lf 64325524299827) (lf 927827291588378652) (lf 64325524299827) (lf 64325524299827)) (node (lf 67626072694811) (lf 1004396186532397094) (lf 67626072694811) (lf 67626072694811)) (node (lf 141304224719085) (lf 801717703512834060) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10537361547) (lf 1135007172595253302) (lf 10537361547) (lf 10537361547)) (node (lf 31339638497305) (lf 9297996781644673400884) (lf 31339638497305) (lf 31339638497305)) (node (lf 1876069) (lf 122608834625596) (lf 1876069) (lf 1876069)) (node (lf 3490065) (lf 8707691946493453205524) (lf 3490065) (lf 3490065))) (node (node (lf 4362346521) (lf 1080943082922508304) (lf 4362346521) (lf 4362346521)) (node (lf 1153027620231119008) (lf 122608834625599) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16846250155) (lf 1062970471157170268) (lf 16846250155) (lf 16846250155)) (node (lf 3260741) (lf 8707854084876131860516) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204359) (lf 3539291) (lf 9002812839971183280166) (lf 1204359)) (node (lf 10773348927599102173218) (lf 783705506442493968) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 15503777927) (lf 891787499385962504) (lf 15503777927) (lf 15503777927)) (node (lf 110620845065368920025317422) (lf 8117197971152999383048) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 9597722763) (lf 810737552788455440) (lf 990893079265771576) (lf 9597722763)) (node (lf 11142328850567594819598) (lf 105559559241752) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7583948817) (lf 891794096455729172) (lf 7583948817) (lf 7583948817)) (node (lf 8121147447) (lf 8117477194329896861704) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220629) (lf 107214597963816) (lf 1220629) (lf 1220629)) (node (lf 101716973625493) (lf 98961818288168) (lf 101716973625493) (lf 101716973625493)) (node (lf 8389369947) (lf 1004411579963850794) (lf 8389369947) (lf 8389369947)) (node (lf 2105567) (lf 1098955282677465100) (lf 2105567) (lf 2105567))) (node (node (lf 85837127537679366701088780) (lf 105564055994432) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 94905178124558541550665754) (lf 1135007169977974838) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15369543845) (lf 1004418178778546244) (lf 15369543845) (lf 15369543845)) (node (lf 3260709) (lf 9003001981259928535060) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2483200005) (lf 3211625) (lf 8707745999584586399782) (lf 2483200005)) (node (lf 127005875298439) (lf 864770301345923088) (lf 127005875298439) (lf 127005875298439)) (node (lf 58829174300683) (lf 860268902083624972) (lf 58829174300683) (lf 58829174300683)) (node (lf 13577380161132323242088) (lf 6789140484234552836104) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9731940485) (lf 89619862323216) (lf 8707908139066776682552) (lf 9731940485)) (node (lf 1974417) (lf 837755296490520604) (lf 1974417) (lf 1974417)) (node (lf 2007251) (lf 860280998322323492) (lf 2007251) (lf 2007251)) (node (lf 8389615675) (lf 6789068428839538032652) (lf 8389615675) (lf 8389615675))) (node (node (lf 1237015) (lf 878300895061114926) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 105561169854504) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778319) (lf 1004411580500721714) (lf 778319) (lf 778319)) (node (lf 8658034801) (lf 6567779561946705330196) (lf 8658034801) (lf 8658034801))) (node (node (lf 990879889489035404) (lf 13087211606) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 68723570860061) (lf 105559559422016) (lf 68723570860061) (lf 68723570860061)) (node (lf 16577781927) (lf 1004423676470984774) (lf 16577781927) (lf 16577781927)) (node (lf 3162419) (lf 6789203550022498926628) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1543577607) (lf 3408249) (lf 8560172049193664806954) (lf 1543577607)) (node (lf 10920724715757726105608) (lf 1134986279257047056) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 7315628107) (lf 1004410478438940684) (lf 7315628107) (lf 7315628107)) (node (lf 8255332403) (lf 9002758780282980319240) (lf 8255332403) (lf 8255332403))) (node (node (lf 13892706443) (lf 119859854393368) (lf 1099008059235991612) (lf 13892706443)) (node (lf 6863008549520194945170) (lf 7084387479601361141788) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1098999269451923604) (lf 945860936114782244) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 70926889558077) (lf 747674507984289804) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 10330428900450345598996) (lf 107214464090164) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 31339772813353) (lf 7084387489496965791790) (lf 31339772813353) (lf 31339772813353)) (node (lf 1876131) (lf 1004411580903374904) (lf 1876131) (lf 1876131)) (node (lf 3318163) (lf 9002758786880050085908) (lf 3318163) (lf 3318163))) (node (node (lf 1826971) (lf 131952335061104) (lf 1826971) (lf 1826971)) (node (lf 1564855) (lf 1080983764853325914) (lf 1564855) (lf 1564855)) (node (lf 7315742795) (lf 1098989367538212938) (lf 7315742795) (lf 7315742795)) (node (lf 3326269) (lf 1044925280483246116) (lf 3326269) (lf 3326269)))) (node (node (node (lf 22541666164743) (lf 3506559) (lf 8560172053591711318066) (lf 22541666164743)) (node (lf 1400973) (lf 138546786926616) (lf 1400973) (lf 1400973)) (node (lf 5302181903) (lf 1098983321835044876) (lf 5302181903) (lf 5302181903)) (node (lf 13724936103172250681396) (lf 7748461248061741924360) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 1812111379) (lf 927831143905607708) (lf 8560280153176907939914) (lf 1812111379)) (node (lf 33538930286629) (lf 85768350122012) (lf 33538930286629) (lf 33538930286629)) (node (lf 104576584825607806998102042) (lf 1004403883113906214) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1153060609606975724) (lf 8707664920497642422284) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14698111123) (lf 981891933633462330) (lf 14698111123) (lf 14698111123)) (node (lf 66524816023593) (lf 9298023803242437673012) (lf 66524816023593) (lf 66524816023593)) (node (lf 7047258149) (lf 120959097602108) (lf 7047258149) (lf 7047258149)) (node (lf 3293461) (lf 909808493555843092) (lf 3293461) (lf 3293461))) (node (node (lf 6510092321) (lf 6862891436130552741904) (lf 6510092321) (lf 6510092321)) (node (lf 614467) (lf 1004379691844468744) (lf 614467) (lf 614467)) (node (lf 8389533805) (lf 1099000919389798492) (lf 8389533805) (lf 8389533805)) (node (lf 3211591) (lf 9003074047650059616292) (lf 3211591) (lf 3211591)))))))
set_option maxRecDepth 524288 in
private def p30643 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf7c1ab435987be0d621d9c3dd07650eb61ee83ac87570f741d54247842a091a121c2150485092610a8248a263085c89842df84320b7a171c21905c512e620484b884830854120435187be0d421aac3df06a90b9e10c82e685c3086417042e584320b9213dc21704f5108620284208897101c225444d880e113228ac5410a2914462a085108a1f150428745138a82144a893c407224d47a6202920e8ae715cc8f451ab8b3a46aa02bc21300ad06fe10c81be90ab085442a5231808e478409e522f82020b3c8da812aa45b057c413878590c61e12122c5c1048948ae020840ca45304ac913d1c10819489608191e4a447158c34a47ab90c61eaa910c7cd102b20b440a47cb90c61f2a90fc1790369487612082430026155c115521b8d02486620692178ff2216290ac10123c9484e3bf8858a423060c89642af8e660abc0f4520f80f21704210520d84321b2436182e6a417038406e802e881b0fec20652098aca008c8c752078a721d242a2520583e20edc0b481a0a407060c06b81e88f1f1fbc3c751f183fe47c2594c6c90759188631186210ae92a36413886190c62182493c927151a29dc1b48a72951b0e041b78b28924f0e0c1b6837f1519235e46b88cb0702249a46bc38306fe235a900c0c1037947f67478e21032e38ca718d1fd1c62066c0ce8e0e9c6338c40cb8e1ea3ff16dc2ec51fd9c5a38640cc8e8ca3f701b48fcc047011d47961fd8041025247042064b97972e47928fbc177017a06d28fac74b0c161bfa8f9c93911ce020446049a1927226841be88e6a3e314e43a4854522f60fba8f7c4070bf215d28f6cf591dca065c81851eb956a2d4c0408a56a3d315940118246875f0f741d751e7809201b404747b58fc21ed25cbcb9706fa0d9c5964b97967e0dac5cb51e5952629f41b28aa2a3c7006c011808ea3c3007c04751df80da091a8eec5bf0b761cca167c211059d476e36483ae87ef1d341fb484190821da64108768a3b308542db8242a3af032414f43b187ba0ec28eac3dd0d920ec28e9c1790375474639b86790dd9473e2be85d0a39b18b4314857496fb083c04a826e96db15f42064a8988da11a422b90e486bb0d745448b7d16d60e045b64b7d86ce0dbc5be4a8986ba2a2454083691505472e029813ca3930f7433286690759471e107809d04dd1fe641087f880af167c02b822aa38b167434a477f90421dfa8e1c64b0c8a1cca8e0c7fb0f031f843c051bf88e211cc71151bd8ac2158c36a51338b8244ca8ddc74d0e0546e639e83ec8e0f030405e870700e200ba8d5c213064a46aa8dbc2891e2546d63df8778a36710142a18420a3630ac405480e5089546be04e826c8f7f21a43df51ad84260c7c8d5c053045546a606d80faa34f469c12b82511f55469e811824d1f9546968d285890b0a43e28d2cfeb0b023fb28d1c11b09710cfe1eb833ea3431d943f9517987a645e28cfc40500e603942104245842a01e41548244a33b0d0c899519b814a11228ccc17b02ee11228cbc7e30f6f21dc3db519583aa079407d5193904a1e2e437878aa3231b143618574a31f0854122518d814a112a899c2152265462e2fa844b088e009c3658574a3130f6c1fb51878b1e17628c2c6c70a621c0a8c1c16b09f9460630a822f053d123e2a180e5091d45fe052844ca2fb1b2c25b8510a2f71fac415c82d105545e60ff83f0a2ef0f7436886210e6506fe337811b05c506f60de81cf037d45d617e9173820204aa8b8c57f044545be2d68067083145b6126916b844245a604291678f361d964358764a2cb1fc420651638e961bf28b0c8470f39457e40888770f05457612d8220843f082c10f515b841600ec11251598416455e18682248feb1fd4423c85b108d455618691538dc61a0a3adc75b10ae1a0a8a8c66d0da60b928a7c103025545362c483110449452e0f981cd0a8a1e4443b8822a293100432a81030969451e09591458f3e1df6425877ca287051434e914182c61adc89fc787105a2192896c6c70a211d7e203875e90ab16dc1a48075048d1d7e2fc80af08951d662bd87650ed21d643af885510821a042a685d0a22f1b441d6410f821e04340f4448f8c5e123a383c1a7035a02f40f4810d222d1c1638287190e0d445e10a80c5005e069c0d691169007086418e912c8f53150c24747638ec61ea23fec82110051d563aa87fca27b001c00085ab046d44e6003800505ee44e23d6c8690f59202e3ad880aa27716a420b483f8eb220fa89cc3970cae0b423e1c75b0f851ffe3ac87fe8f4b21a43d251378f821ebe42d87ae8eeb213c3ba5135829a052c017513380f2091a1f7c3d307dd44c605382a304f544be18a811105c50d761ae912f06f60d8c546512f86ba2e5c1b08aa286bb0dd41ae8373152544b6088866905c544ae0e881d9037544a689490ab08ba42ca894c46108e642a2893c17702f61132892d125216a11d4854512588c611748575121880e100c89090d1224711d4861512188c61174865511f83a6076c0dd511da17a0c347e742218416088288dd11d2236447c7f182ed20ed447688e830305d60bfc7e3511f85e20c1c7e0511ba236447688e82f7061a3efa88ecfd505e641aa88dcfc920ce0bec852511986e60dd4473511780ea07a275bd117223200c401a8eb6a233445c713803b1c1d445e0198039007e384288ac1ff07d9) (ReplayFast.packedGroup 6 0x2b4c1dc8adca61704a48a2882ca61316a4983c06308314c1609491450445473e2d491cea607198408584b2a6030f741ef82e105be156c97fc01704554bf632b8680a4f303a493c52fba44213a297cc0490b3a08aa97bc3df07c24bd60368240a5e70f0c43652f187aa1afc41a5253a4a60882935c66d24d54bbe51184a316f14bb635f86eea5d700fc10e4555901615528b3c08722ce088a974c69d028a1d040fc815f0f061e1c408886509d21adc20992e78b8a10d2972c1850da614428c1c73b23054b8e06b80d9005d4b860b486bf073d4b7e3538358a5bb1a8c0a48340a5b714a40d152d9828a1a7427352d78f461e5a96ac2c30ce60cb2439c3bf10e54b4e1b781430d3e0d02968c51b14dd4b3e0fc8162a59b1a7435952cb82ea06d208ac119022a07a2583c5250a4e146458352c98a4a149c5374bd3827206d252bc1f707861cf41b983ec948f2f4c52b8495148d2f4e251849917a54b1e39e86bd0a3e4962962c3dd02f207a293fc0e30c4a49fa961c1790761296e9618be514b612745ea52c3a586129c24f8bd2a587295c24d8a46a58318bc0728490a57f0ba4958911aa46b07fc91a52bda57a295c2508a5aa57b128c2528be4a4eb05e493a52bb8f224ae63c2815aa56f165434a52b580c208e2959c72322a20d52958c11105bd460e2a291830dd94abe25c84dea55b1024203850ea557007c09e52a9a542058a953c17f03d14a9628992a383b61ea2439c1690d7e21cc0d152a18f0a1e4294fc1db0a251ece3bf87b2a53306f488f81bb253203ea94ec7290e054a6e28d9206a533011c0459272a4a349441f852978da209e41d85295808e45940175293808e4a468b2808ea51f460c2a2528d9d1a40c41268fdca51714a48f852898f0a4a1e3f383f0a50b107424652839d224a0681a824d1fc149fe20e8490a4fb0fbc0d1927b8f1a1faa93cc633058149de929840ca4eb09c48ea527382ea05dc017527182f606ea937c175026206e2936c71b0e461c0a935c66b0e6549a610191d2a4cf1744932c83f0f35498e3a98799044949860b483b7034549061e29240a4bf1cac158525d82d21afc1d0525b8e7a49661f786ef24af215c3f252558446494e3d187faa4a3475c0b1524fa26a0d5a926c6d30a29492e3048574a49302fc05d802e9723013406248738dde1e3c4394b8d82e613f2515cb8d1722128c515524780da463a922c5b7231d490e0a28162a4831cf41f7523f82f6144a91ec1db01f548ee35e84fca47307c491b4b91972212845c652378e8e0fba91ac74907dd48ce024822aa4231b1c28948518fda2142901c7530fe145b6024916ca3af1e1c3f54a2b857e28aa8dcc61d053d46c63c08796a35f202c3fb518b8d7a13ea8c1c857104945d63fc87948f6b1ed43cb517180a645b62c9822aa2cb01a403581e8a2b316342ec5155839a20e28a6c6250921452e00e808ea277161c90d51158b1a47fa5cbc6250c9921a635e886896db046c33782e493431bb42c086ee8e0f013438349278b0e4592157c3e1055d235e29c914a9103101c8d8487f806a45b243ec58922a921ee2a0920290f300dc5b6487791ae268243ac3d923ad21be4938b9690db0f4c8dc486b8bce46ba434c53b2305218e1fe913a90b700fc8a6484f8b124562416c20b22e12086203918a903b01048ba42cb84220b2a10ec20b04390fc61e983f0853b0f6414e426b841e09aa137c20f04dd09b6107826c882b0ff420a441987fa10621a0c3d7068108e61068238846f083411b429f87b20a7a19ec3d70679088e105822284d3083c134422584160892168c21105a10b3610882cc8fdf0f4c88a43ed87a60fb21f5c3d307d50fa61e983e889671004259441787fa105a257c401095d12c620084b089fb14ec27e44f98a7613e23c9c7ef0f251fb63f787ec8fb31fbc3ec47bd8fde1ef20e6c82d03991e36416878c8fc320b440e4777905a1dda3c3c82d0f0d00463f080108fbf1f843ef47a38fc21e8a3b5c7e10ed51f1e3f087c68ebb20843ae477190421dc2406c82110192136427884c8f73213c3dc481390c6204a42bc86f10d91f4e43787d2906b21dc41a476190ee1d8240cc8771031204643b88108fa321dc3e847c990ee1f22425c84b10ad1f7642587dc8f9f212c3e7476f90b61dba30fc86b0c3d20c643488308ea721a43a9480790d2201a38bc87d0e2d21264408716907721e438b483990fe1c5a41bc87b0e2d20d643a87168c3f212430f45af907616ba2aac8350aa920ce4198554906320c42aa4797907215523cac8370aa907363ca81cc8f271e5c0e647918f2607323b0c791039900463b080108ebb1d7400847578eae00423a9c7530021455e105858122ad0e7e1ea839e87430f541d044ff8a7613fa27dc53b09f5139e29e84e689cb14f427244e98a7a13a225ac4010969151629c8544a41f1504908520783fe481a594c3dd165144b62a0912c87ef0f6c1fb51df842a477a8f7c21723dd476e1ee91daa33b17048ce51798e9245e28e3c5e7238d46662039198a337101c8cd51a38cde468a8bfc40722fd454610c9150a31b101c8c6516f87fa45ba8bec54122f9445e1ee911685630f84158422b842608aa249c543092514362a0850c889f101c2274449880e1122223c407088d44be10c912e891b150c246448b8a86122a248c54309210d4e1ef835286af)) (q (ReplayFast.packedGroup 6 0xfec1ef83e10bc20904121935b003a15842d18d4b08b6374c225844d08f2105c3ff88330cc211c46f385011be50a166618da70b0e160c7028e01183a2a2c1428d26983b08541ef83e106424872545ccc31b4e161c7028df71b824bdc61880370a9635a454593511a9630746c14a8b9ad230c41ee83df07b60ba418d83251a96360c658839702b2040454b8a8b05a20d943e2876924f1330e97b821507ba07540ee83df07c215e42be857b1b5636c460b8241048648748d5935b051e00742b08321193634e462d81b504f635646b88159032e34641cb8a62983b0bac9a24bfb9b9e2fec60e857f0afa333a60ecda70b1633a25fdcdcf19fa330c68e8bfb25ee307265fc7cb0f2130766fb8dc11b4e30c4031804307be0f84120824326b600742b085a31a960f741f0827b1a4e08946c18799072e1eb43aa91c7082e374c23c844a981715843074bfb99fa373c68e8cc317f632fc6618d1d26ba010c1fd820b07ba0f7c1f0825b0482090c97b935b19ca00742b08c0d04f6195c60582250f321d5441885e7183932fe6e78cfd269233f46e78cbf26aa088a65fc79b107e33f46fb8dcf1b1a16a42e883df07b61abc1c88d5897f733f46e78d1d197e2fec661935f26c3010c993535f9b9e33f46d885950d224d7c9a4c25b26914d7e67e8df71b9e36342d483df07c2087c3cc879b0eaa20fc2e786330c1e15842f682491b2a016c23d8416a6ab00d49a4535387ba0f7c9a5c11105cd4d1e0a292cd227f44fc0af4d1d87be0f6c4378391198d32fe65f83df07b60d7468e527980c6021a66dc03f02b2095c8b34cbf97f6330c6788cbf24f2336c9868d69268e0a0469353479b064d161ee83df07b60e5c5b88b6906d228aa93cd27925ee30c293cccf126ba096497b930d181d33c61ef83db06ba0e346ac4cd58ad21a52661c2e926a2330c6678d3905e635c2661ccd505d24d446618cf1261a331a929c7531b871db405c4cf185d6332a66ac2e9197e0bcc66a8043081a494c97b8c1099ab4bdc6c1825b182132fe9a88d4b2686096c97b8c0c97f72fec65f82e926a23354174935107be0f6c6788cc305e234761c58cc699e30ba49a882fb26a5335666782fb1a7132fe6fb83e107b632fc6c68da7199e16a497b8c1700c6096c01a82230f421e6c3b4883f010a49e42e74cbf97f637dc9aa8657269632fc66a8cdb1bee370c22d8cf1268e178499f8d1c997f4d2c65f8ceb268a336e021825b24a6103265fd34b0b52195c10883fb07ba0f7c1f0935f25ee30140318241048600742b0827b197e178422d879519b6337e3fe8cdf08954d7e32b83dd07be0f849ae825b0482090c97b8cf1003a15842f0827b18154d569aa935b87ba0f7c1f0935b04814d760219359a4ee088a5fdc3dd07be0f845fd935526b24d6e00f82e70ac6090a9acc3df07c209029abc06302b2021a9aacd3926a7119c6a6535187ba0f7c1f082e105be158c00f8248a62f0f741ef8db1262e34e25fdcbfb1b4e4d2e6748e0125ee30c49a5934f88ea31d29a5d34b08b6374a9a6c0a304f54d2e6fb8dc100c6010c6fb8dc107be0f84121934b100a1e8c11282f31b054d2e2b085a3231a337e23c841697f72fec66f9349a5ee305a66fccdf268b4bdc6194cdf88b64d1c99f93450bc2337a9a2c45b268e33c43309344a68f4bdc611534587be0f84120824325ee00742b08c27089a14042388c2c99e3116c1fd8ce5042220cc3ff8c1d9bee0f7c1f0824104864bdc02d801d0ac23074611844b08f2218a672cdf707be0f842d185a9049201b460e4cdfa5ee302a5fdc2111bee0f741ef83e117f6096c1208243199e33546788ceb00b600742b085a307f609ec65f85e108b6336c225847910c61ffc66f883297f737dc5fd8ce51b1a33549a1c04324ee0882672d343199e33ac22d8cdb0b520ff4108933f197e17849a2879519bf198466f8471098a33929a2c0370ff210329a1c5a900c600d411087990f421e6c3aa8769107e4d064318085093e173a929c03524a54cfe1ee83e1261f17e4057827a97f70f741e883e11b6237245fd8cf11c120fec021933f1a5a11d422d8c7f1bba0294987533f8b52018c10885e104421e643d0879b0eaa20c43b4883f10c61064330865f0cb6021c2e785d10c264b6439f881510714cf64188799043d4cee93285cea67317844184dcf9b9e33f299bc80b1001499e2bf926710594cd629f80d503994cbe04387650f360882996c75d0f41373e9968dcf265e4cc639481dd097a132c2884dcf89a60f7c1ed84cb1b9e114c43783911ac137de1ef83e10b8201e41244dcf9b9e32b422a84571bee31bc1478ce526664cc408181011bc64c7c6a4533387be0f848ec533187be0f6c6f992f7185a096c98583911acd4c2e01f830502b24c2a997c3df07c2111c2248561003a0922996c73103ca0f7c1f0849108361074124532b8bda45fa994c01d01894c9e93b8224882b16a420a53258a0245fa991c197025533f699083df07b621bc67e532187be0f6c1c8531f87ba0f7c98ec11b0cde0b9a98dc5ed0c1d4c6642386008007000c002826f226e0b421b3c65702020d9c16787c50f7e1dfc429812907021a021b3c36906ce04a49098680a62f19a41704b77876e2dda98ac397262717845be5311872e0b423b7c76f0f394c3e2fc827aa61b0f7c1ed838ca443488496e4ad595aa) (ReplayFast.packedGroup 6 0x2ebe5d78bb30a3a2b9a5adcb5b045e2c62675c2d10f8e1e5a3edc7bf0fb532463a186b31887219c3f683f080cb083404c806500212b461ee83df07b62da45b583b715a1194e3b187fa8107020c3298c1d988630746674c398ea61de260ec467051a33aa5fdc28d0dfd194e5fd84670ca530061ee83df0cd20c6c1704bfb85160a2463c4bf386264c025f6c3dd07be0c649584beb82b24792329c28918b5020e16182850106162c2c493171b620ba418b831d1ab235c464d824b007e2fcc97587a10efe04ac0cd84cd1b41020e1428c1d0106010c5f58bfb187e194c63f8c271922314a329c083183a34b45f58bfb187e4c7c634810317da010c1ee83df07b60c4432a8c010446374c3d0879f0efe212c094812b0d021a0c0f6865298030c4498f8c6917da0a141068c3897f730045fd4c39849630e2648cc911a953006021821b263e0f7c1ed9321180235b4339831104461e843bf8d890312453c6b1832f06b93626339821b07ba0f7c653832f05bd35b6600804319224d62653c017004a0312648c3dd07be0ba418282e10cd235b2600c28504960a342338d6a97f72fec648804307be0f6c1c582e9264d2fee98f8ca700860a141258c9705fe088c3cf884b17f632dc32a887d1b112fee1ee83df0cd20b9c0128017018a07540ee84cd03712fae5458bea97e703f45fd465386de0e0432983bf1725194e339931f05860f741ef83db06de0e045c9816909be145c0d187890fa20e7c97086530d052fae0418043183a34b498f8beb17e62fb46348c3f18a6374c6138c7e97e73004021931f07ba0f7c9908bf31ac6040c6e98d6d0cd20b8417482231aaa1e843bf812b033613346b34dd3862237b41114c0181d20a1407a8c011b9f01842564beb850a09345f58c3f01ea30025f5c28500864c7c1068beb17da31a46298c2718fe0c4461ccded10b5309e1ee83df18712fae142824d184e0c445f54c2781ea309a61cc669062e0b82613c3df07b6303c61c831707152fae142824d00864c7c11280f517d637b46134083983a34b498f82c3050a2fd462d8d9b193600fc6e98dcf1bce020c6f68223049a37726f6c65502061004142820d07a21e643d0879f100e1dfc42584b3096a453c09486810d061a740a286bd0a4605ac0f687370d6e450c43280610fc207343a9809b09f9020e074803f18b6020c1424de781d20b0c6e9803f050a4c5c6d883171ab2020e12582230f421da40418ddd81ea305a041c06102b2020a6e9c2e906224c5a6e7c28d1b5635c401f931f1b360f741ef82250f421e7c3bf884b1b9236c433482e7002e00948a781890189372632a9152983b0a141ee83df10064d4c958864f05d20c5460e8c5b1ab2092c10f879f109635c46d8828d10fa36aa6e0c3b90cf930761ef83dd25620c5417482c3183a0f7c1ed8dc110de35526e0c0431abb49dc4274c1d80860a1460e8d4b84964d62696c28507ba0f7c1278d4b008634b46ae92b09ac31abc3404d2d9a9634b461f8043050a093c1ee83df1ac232dc33482e11abb0ba46ae4d61a63e329c02183fb050a16ac10683dd07be0f8432a8d6105d20b7c17080250ad209ec6448927106217846c4c28d196534b66a58d2d1ac3010c142824f1abb49dc4164d2d9a96010c14285ab049e4c7c1ee83df07c20ba418882df05c203f4012864f0ad219a413d8c7f1a5a37b411083fb050a08343cc8807106212d42f085e709d638249958ddc9a970b0c1ee83df1a960ba495893170622326a6a5c285049e087c62d8d4b051a36aa2f7c3dd07c217bc9a64d4b850a093c2d5879b107e349a6a0c5a900c64d0269ec5a91a4f18ec2e74d1d87c20f6c1604841810a21042e74d158bc2177c693933f1ba5344e1cb800299fb312c99f8c6499cb16a42e74cdf87c20f6c8ca864d0581330e1f08c3187b646541604c1d87be35b44018d30981b0e5c68c428599fa4ccc1424bfb82060f741ef931f05ce19a46f64833a34210323dac095012e346499f8d94895b00dc20691a101090a166e78cfd17f62a2c419828525ee37dc10a83df07c20904121921d26b6016c00e85570ac2168c2568c17181e30348d68c1d180230e40208d12895b0f741f083df04861584120801d04f6085490e82e90b46155c02d935b15160a146fb84ad1b1a356469c8d1907fa46b460e8211193636c46b881010cae0e5c3da82d11b2a337c3e244ad87c20f7c1218561048200742d18563003e016c9ad8215243a2a2c41982851bee00dc2568ce51a2634543308cc31aba30c46b14cc387c20f7c1218561048200742d18563003e016c6fb8c1d1b9237b4618ccc30e52077420b8479089630c268ac21107f60f741f083df04861584120801d04f6085490e82e90b46016c6fb840d0fe21d543df88311a2a307465b8d2d1b1204049884d1587ba0f8413d8d5d1a2a105c2f3847908963582689cce507be0f6c1c886730655339610883fb07ba0f8413d831f2356357468a8d6d1aaa195c1cb87b51ac2112c23c886319871d54658c7f108191ed62f387b5238d12b601b8df707f60f741f083df04861584120801d04f6168c2b1801f00b64d6c142872903ba34f4689820f081a1fc43aa8417083211e42258d410bce02744188753095a3514618c4b90976144a545c3df07b621ba419c83305163802419c2851b4e09f4693820f1bee370497b8c3100c6))) (q (q (ReplayFast.packedGroup 6 0x48b29b1d33b04414d7e088813ca6b311ec5e753558f7e0b322e6c5cd0fe54d4e1cb8d3ca2bb15fc8ae53518afe088298bcdc723d2343a916d22d099e4c5a9a6c5ab0b524d2665e91e919b14d160ff874907e24cfe8bd9206a62f48b465284cb08ba3272916d3172459321e2a185ab0b52321c8f48ca0a62f134c98b8473267d4d062a185ab0b52341c8f48db6a67f11846cc53338a8616ac2d4932b9a0647a46c85327882610d26e6c5431a2247a46e6531f82220b9298bcdd109a611746d2525d8a8616ac2d48d0b23d236fa916ccaf08c232928adc57f22b537d62768da08b9b20fc2e6431d8cd2044418e82e49aff218441b4bcf80ce16b420b4af58caa2abc8a74a8d8a82150c23d84ed15e91f660fc87410a8a2a3435b40658cae1e042c383fb05fa207408086830d0207b40b58d7f05a20b3c29184fb077e050c40d881f0f961f643c992d300ca49720a4c5370a82150c5eb8bcf02924b640698dd590261e426d4c14503f21cec916854498ef0e0c8a144e189c2375463b8df508b636a2975c74111ad4b4603791b2a39701843a94df589c2375463b84cb08be37d263bd1cb25a231da3adc75b0fed472e8e58df509c2375422e92eaa39713848e54e038a82150c2248447004a15a425c44e18a82150c270919b18ed17e62a08543015e17e422744e38cd20b92270c4e1228e380a270c4751b52132c23b8df489071b5c29a448189c61384241848122a94c4e26686fea623135c37f530189422aa2069c0cf01a61d4a975c4cb1b514b461468e02a47b495c37552138a8249628e5c4611ba946d61ac838e95631a443804aafa4261a0a533ca67236a2abc2948ab0a36b14742918ab6a343496426f4d5d8616359a192cc770afa31646ae83251882010420687fb0f021e8c6f691b519061334639819b02560c2c8d051b598b20c3c11191a09bdb150407e8103020231b4628866f09710c961928c7718b215f40eb81df099e13542608c730376320c63686e50caa37b420687f710961a0c18682f7188e314408891ca9bdb010c8d0432598ee31642be81e30e3e075c3968325008601046238c4125a20c6462a918906aa21ba192c2e918ee357462c857d236a315420687fb0fe61e043d1883f044637b462386af19060c9418d8c4118a20404095819b099a31ca8dac2e91aba31642be92d126b2311a6aecc590afa46d462a923d05d24b4462380431aba310419183151906314432b840d0fee212c34184cf0dca31ca6aecc5925a2311c02192eb062e357464152eb823e31649688c4700860ba41968c51020213342068c730ff6066c3c0812aa5a30ba418f8321062631046418c51008249e632b8101081a1fc43fd87f70f7e1e0493c523da47a2ffc12d91a0a47b166462380430b32311c62c857d247a31041859326a4b310248d145998b3248ca91ed1b518aa0a2c623824f189247ec8e7c2bb072546d612c91a18516311a631cc6323d231228a3c5410a8637de2f684469bdb15f42a191cf18c647a462485ab0ba11bc639d86f09bc71b4c0c283b0952f0f141df8a969b931cf435e92589aff197c35f82d09af714943598d6d951a1512533ca6725a229a26b1d1b505a135260e7923c9a8b0a848c74d3d85a244dc989480d901a1f1269ac72b0c99348e1878197229d32ce363850c995b0c2c0cb91470449328e2f6844a991b17e42264c898af234f4084d2650441024e200810901261d4a637c5a900c6105a634c30f1b92065c42c877f229d30fe25a933710c52e661a1824696df1b2437f4b6b8b564ad25b4c5a90ba11a3e34786fe96c700ec01a8e1a96b709dc0c083aa8bdf042c17982d11bda0892001c0030a96087c3cc87ad0f7e17ba001c2cd00061f0c3cf821c95a300fc1cb810104de1ec43d687c30f320b442a582248bdf0b341658553001609ba1c6cc1d010637dc021858b16d20e346278c3f18ae0be408082250f321e843d187bf0efe04ac0cd8b9918de0b44262866118d10e365b5838d05e60be464b438d96d6162c021838d192e089408087990f42201c3bf812b097e13346bd91a11afd0e365b5858b00860a141ef83db044a1e643d088070efe2d8c56883330bde0404095838d1ac517be14283dd07c217bc644839716b52d8e021858b044a1e843bf87990f5a1e8c5b58b630bde32241cb91c719461ca40ee84bf099a14449958cac96c71a443df83fb07c20f6c080812b0336133425f8de30cc20b441678397077e0edc6918d6d16c52dae2c58043191a34d418582250f421dfc6a2819b099a3522568c3dd03aa07741ef83db15a12da6659927c95a32b445b48b6b037214cc1dc8b6ea4fb162c9b05279909649de168881d077e1a0a6a2c12b020612fc6a2521d8b16359e02182249ac712fc2668d631ace46862908da0a2a71d0c1f68dd39a5a1aca659cdd3191a0c446a84cad995a11c46594df7983a020c62d8d39050a326c6fb8333264235626fbc10105f200fc1468dab04fe16146b88d19044a0e5c3cc87bf059537ce2c4865704460b3c6f6c7bf0f31379e22d8c789bbb07c493e4dd385f60be465b4da18216198425a4d89a66a20e25ccc39719fa312c08083fb07be0f841ed819b077e0edc637845b18f21bec5cc8b63059235b6142820d07ba0f8411a82330f2e1d4c2ed809104f5352e00582d08bdf4cfc2f78ca308b632ca696c7ed10cd) (ReplayFast.packedGroup 6 0x1fe2d585a900be4dd402d82e90b463414044934d24664be42ad8dcd06120bf467f807f02ad022617c830502ae357c67f407f9a0a0d0c171801f1731017e2d485ab0b8a054c999805f007a0c94631937326d5017e2d485ab011237340a99333006e016c5fb85a70a8e153429b854105fa10343f887fb0fee201c3c0876b1096055c9098c2100fe040c2598125096a06240b5805f0b8e19ec36b85230a6a497203fc5ab0b5202246e6805b05fa055c9098c2102a64ccc01b8547081a1fc4403854d024212d40aa85a90b56054c99980891b9a016c187812101362fdc0a885370b4e153401b8547081a1fc440382fd02ae484c61084b309d2205c3c988130fe620fc2d2854f0aa205c427a84f70ea64d0441b914700fe1ab49b586390ba5055e2a18156813700dc2a3840d0fe2153c2a8805d0ea6026404d93410bf2345a044c5a90b56054c999803717ee169c2a3854d0a9e154429b854309aa321c26684bf081a497461087f10206201c25984b509da13c49a085f9011205540a884e9102e1e4c02e8753013233da044c5ab0b5212fc61084cd24ba153426a8c870206054c99980370a8e10343f88807096a13c425987fb0ed61e045fb85a70a6e049428e805f0b8e2ad202fc089010e07bc02f805d1baa13a21a0c05b0b8a0c1c184937a82a717141a084230b5216ac0a984d11b99054e02d85a9061e35da02dc5a90b56171402d9333085e4dd40a9834189a632920a9c0330b5216ac02d9333097a30842d585a900b64ccc2118d7702a637342a3833d0996497219ec19b0dca2bd20a9c05b09a24cca067c25b0445016e9be80410b5216ac0a9835b17ee169c2a3854d0a9e15442d185370a860cf46e6840d0fe21fec40387810f9a47a48d9842b00b64dd41a08cfb24260c5c6108103096a12cc8f2812b0ea605ac0a284e902aa4de40678dd48f9b4df4020854702a616a42d5833d1b9a10343f887bf06b6169c2a685a31a0a1b6c8ef9375068234fc334831705c6007c1234341808210343f888070f7e04048f282cf02a20d043e684bf102a308427484b28db70cc41a18d3f02020b3a19ed37d008249549a685a90b56054c2d385a50a8e15342d1921b0d5a171c19e8d05236610ac02d9375095a03ac1448c62867b010420687f710961a0c90d835b17ee14dc2a191e90db620dc3e5937f1a7e0cf41898343162d4dfe020840d0fe21efc08082cf25a6479236dc54323d21b6c6bb4bf78a862fdc8f48bf0a4ab151c2a69254a6fb16a42d585470a9a17140298ca5269a13540218dcd24ab486c20685c724a94dee029934c9b7734146afc06d1731302601f812890b335dc8f48d0082af34fc8f48cfa82a716ac2d48cff1812484c0a9937502ae00cc610810310b130862a18d0923d236ea0abc1570eb317149b841578b8a055c6af8ca482af16ac2d48cff1b9a1abc0a9937504ba00cc0ac885900121d6404341538b5616a467f85470a9a357c6438c2102a63734357842f24364cca0a9cc09242616a42158dbb1abe321c61081030b5633fc2a684d12666054c3cc87a1100e1dfc25a812b0a42133492e4153a42616a42158dbb1842040c5fb85a70a8e15342a785510a6e10348f287f10ff6055c0a988070f0212d4259812b09d205ac40b879301a64de418d934d04b2088a9bcc5431702133428e925ca6ef167418d9232984301042179332981316ac2d48cff0b46078c39683551abe321c6048d0526ee00cc8ef8c20a6ef16ac2d48cff1abe321c6048d0503c61cb41aa85a323be357c64385a90b5633fc6048d3f02024dd442cc1590b5216ac2a3854d17d604a4999877f09a221646b0cd611b9930262d585470a8647a42158cfb1812108c080815923ca4cca9bac543184247a46044d5f89aa357a9b9c5410a86116c8cd93409abf171408f8053269a16ac2d48cff0a8e15346e686af09a64ccc021921a99ff150c6af91e919fd318e2a18c62864b0a34652803d064a134c62f534d8a864d329b8c4d51949459e0309166a6df03d48fd4ca5807a3104652828d1969329601e8c410a82150c22a8ca4a6db15042a180a5089d4ce62a08543233532968cd8ca480a70a24029803d1c07133c6204baf841e15e499c40538e4e1c7c1458703051600f4029828918e631f43738c5880a7380c01e80530e4e075c0ef8541051209f463983b1189a06ec62c8baf072e3144088831905ca156c115536786e648b60af91d707d9380e01e8cb18512310201ed22d228e00f46588e03099611d464e4e03996200f423b8cae996300f42678cb099ef347c8f48cf69a5713546e64cb189a611d423b8da4807b138465a803d0afa15ec7018dae807b13849168cb50eda33bc2608deb0bf234ac9b580b30a82150c22385db26da36bc01e8cb1041e4d9a9b6c5f909b237ec69587270e3e075c0ef85412356015c70686fd06320ec46c381bb1a9e0e5c3728baea6cb19546b04e0389ba3832645c2e904551db691684e126ca322c2378cb526d61db47018deaa6d7150c2d585a9262d1db62a08543041615fc3b693670bb6111a3b6c095007615fc2a085430eda1e64110915b22ba093c1748c351a1e011c8fd80e9017206242249369804a04f29b3c4010f5a20c45be86610caa0e546a7831d1c1921fe030887e9a4b4b5c8ae4c8ba45a17e49b28c8b0bf234ac23b84751a4a136468d5365a28e)) (q (ReplayFast.packedGroup 6 0x1fec3d687a308f635942e2803d0afa12fc0518ce31aba35f2051c32101460a2c13e8d471bd635f498a8d2088f7171401e803900be15f420687fb0f461dac3c0848304b20974671847b1855120e01c93571856088c671847ba5f24ddc1748d7d1a8e065c8b94223860a088a1a0c07f18550c962ce8321045505262e2805f08160194209814883c70c5c051419399ce066c666418d831a33141858d36831b0be417a8ccc81471c9c0ef866906860b8c170801f0145052621a807f808a01fa032c5c500ca329401e8c4900a632f42608d090afe082c02f83fd00b60634688865509a6340c0a4840d0fe220c42a783251a1d06362e2937100cb078c68185c5029215f420687f710961fec3c080651a12064c68584cd1a2206341878d00831b19542a0818c867b11ec43141e38996342c0c9c4531a0e4ce4624914708de343a032c065097a340a032c05f07fa17142be8149081a1fdc42587fb0f021fc43df85410812468c67d82110952064c5f88537097612fc6858d1105fa195c03241938a82040c0808d0924b233ea0a4c0410086014c65e4121868234ea051c24105420ec204dc4971685022610984a903c6077c396804900da05c49bb92f91aea0d5469d811d05d215cc1208661005e09cc144828b1a36317c9a98dae80bf017c2bc812101120a2c272405f80be4dd42e2808909ca014c019809b0146373426584bd1842108c6df8d77024b0c3c19e40a389a2026e04d8c21097e026c6108543014647a42a383fb00be4dd443c87f710961fec3f885c5011213940298033029212ec685409b8a86028c8f48547013613342328d0a813712a405184050a8e0fec02f937510f21fdc42587fb0f02171404484e500a600cc08f85411b9a137c04d8125031b453c34181578312120a092c08909ca17140c980528147151c1fd805f26ea21e43fb884b0ff61fc42e2808909ca014c0518033024a37340a48dbf097630840c681570aa2064c8f245519a0a017c9ba85c501121394029815919fe0c4c1a0c343071d064e1878340831b0fec43c87f1100e1efc17e8beb23ca05442cf41499b9a1e043df854707f6028c08f8bf70a6e150428b84df081212a48d1809b02ae084417e8065903a486c8f28683059e06340c980650a520522092cd050a8e0fec02f937510f21fec3c087f10b8a022427280530066016c2ce84bf184213346df812502b233fc190822b002a15441c7834302ad154640385410a8608443308df5106236dc2ed844e824b028c092819b068113962a193488243150c98b40898b8a1394652808909823082044c5c509ca00f4631805f26ea00d42bf820b00b610040908dcd0caa154469285db26da02246db455189ca171401e8c630a8647a414681211b9a195420085c509ca00f4631805f26ea00d42bf820b00b6343c692854f8bb6177c9b68d068243100427285c5194a048426e85468243017c9ba803510f204843fd45478a864caa272c0a300be4dd401a825b0afe150c2a382230f321e843cf87bf100e1dfc3fc884b26164c14095854f19fe05448f4855102ae167c61085a709ca37cc25f8dcc8b4f24a443c84bd1b21139691084e48b3f198416784b325ba1a8c97d45518a8647a402f937524260d0c6108573080221e46c884d11b9a026c34184b50a46132c6df40a3820604040518c210cde055a2a7cd0500be4dd412d80350afe088c3d087f9081a108c681454786160d0227ac03522b90d062a18858850f45146044153806a210c090c7a322b9017e2158d770856054c631805f19b20a2c2378dc680bf017c2b185c50afe04820a9c42b00be15849b68db7051a11546e341218eda028c01f8cac8147150407e81030972308204dc5410caa195c61091a302ad02262f385df1a3e0a1c6e3405f8b8a4b44682821500da017c0ab92130136308467f808919b2014c02491df248e0a4c9bb8dcd06121abc32a8a2b05aa0b5c051857b0d02364442984030b3e1eb40178575012209cc2ed826d1a3d028e32a857d0082486a044c05f02ae026c67f92d11a0a17140518089060e34ac65240a380be055c04d8cff04b215fc105921318421004968805b0b8a028c68f81531b220d0463193391b6e179c0908ca509ba373432a933c86834b440a98d9100be055c04d8cff04b215fc9098c210076088c3cf884b09a24d946e64153a5a2054c631845d08ea36dc8a38dc682a74b442a0854323360d02051c05f02ae4b44682806d042a17140a9803d194a318c0238111014600bc2018d910bf20d062288db682a74b442fc8db700be055c04d8cff04b215fc01f82230f421fe4090840d1b21048602f81572426308404d8cff25a2048426886551b99048620182590afe00fc111879f10961e64105921318421004682821500b620c42ed85df1b8e165c2ba86691ac1017e9688d0500da078c39682c300be0d54123405fa5a234148ef924700be048466c81711b9a0bf40b88dcd0af6054a0b8c32125f1054e68286570db61f143fc842f24563642090c05f007e0be42bf82931a0a048463182a11a3e025411287990f5a1efc13685530db504860228d0500ff01b407a808e80bf34142e2803d194a4dbc631405b8b8a168c2d585a900b6017c9ba92d100fe014c652934d0242055c17d8d2a824317142d185ab0b52017c9ba92d100fe329404d8cff068234aa04dd2d11b75) (ReplayFast.packedGroup 6 0x2b6c1db8b74a6170f041da8ae2a3cb15948f253058be2112a66dc0a1013e07a250ac4a3092a285240bccdb102d4bee0ec8354a5f3266424a8990a5c30e042938ca4a5b714740b588d6a54f102497289d0990f0b6464344b78a5e12da950c52d030d4a6634886fea51f145c26f526184320d6292ec1f107820fb292ac5630ad218c20d0c123078207b41f687e70fd61e143c681a0a4830dcc51547db8fb60f32916c35506a605348c7517b8e76048c294917aa443209c2a24dd38702295c33c8dd2a24b1cdc892521b823e067a892c1f3224947962b58630a3bf013409e51b38b7210d28d1c17923270b4c1d75181842a08641a95125878e44928bdc1ed0a8a209c41287850f1606860d0815ea24b14a433c91250a8945ce2d885d8a2d300d48b484f488f718ac23d515f85b20eba62ad0d118aa432a25bc4b70cdd45760fb8123078248b2384c2d706a91ae6408885d0d6d1ad635c87090d69451634e86b6a27f039c0f45125904e209443088570d661c348e85105a2be4b3a7f7c07d264d3a8694792ec9beb14c491f4df3a27e1aca5b2c4a309322d926f5c4bb0a2937560f687370a524a3c3784dcda3261512037c06f0919371e169832c9b7714a41e28ca49b6f0b4c8ed4d7f83b20d626b4c143067d1d5e04287650ead2f565ea849517c913a634e84e89acf1cc4397872b06b20e8c0f44d618d3e0dbc35b4d5fa542057a6aec11703d1351e8928f0f1e0a116c7844d458dce1b8c85e4d3f9d623a842318e209a67040c2594d2b806a13d403191689a4f4c643ce468fa20a3ce422e90f483830f1443641658e4a1c74347416182ca07040b041a1838a0682692cb83145212745c54d239432348650a8d1f8936285a550caa106f62f1a68dc3831541318e6318feb08d23b5a5ddcbc1092a2eea687cc891fe63fac22c8ff69a1b01e48c74d0b88e23b3a522ca45092a2952684c3ed1a0f34b435b4d058e6e19e43594d038d3e050c8aa4cff80da01ac1ac4cfb8d7a20d23fec7a70ffa45ba67bc0331c85336e3f683ec997b04441714cad821e04f2652d20722f61daa644cc891fce117c7f24c8988b611c47f74c8782f20eba636cd7f0d6d31a678a845b1e25318e233846f1d9d315622e8f1c98131f246044c39987204aa626c2010369312602086572275308632b810105a1028e08080a2981321743594b998ab6155c1a18b9917ef007c1734707842a1c1a493c3fb124d17be33085ee95a30bd4568436786120d9a5f8c03b19112dae2bc8d2696c70bec6f94a8d8b0231a24c5c30519b524a60f992da91030f8444045db8b62176a2a8c1f30aa1078e28e81e2819f15fc06748dd8076088246dc57d245521e601c8d2290d70f6499a486387b2460242dc31f2619216612a8b6a906f010c5b14833877e4b8240ac1f124811fbe1fd88788f9b083c435476d8416216a3b5c7490fdd1d9e08f80528eb3036c8a6472d80ca343236dc6db0e5a262c1db89168e5b0ee41e288f88db725ec4d183bf11f91ab610092988d0316c42d987328cf716dc6a2433f8d3e0cfa337c17b0a2118e62f8844e8bb717a42c685748ba701cc0f445c78b5608da2d3c285049e092c6b4459fa4d60b922b9c1f702bd154628e85448a9f236c46e857489cb1394238854788b6433a272d0c708be430a241c3b5076e2b6223dc6270ae90d062a092a6864b080c8c441e382d6078a111c1f30341078e0f981a2832707c4930418d8e824b32090c82f0fda45e2051c657059d02262e2937109a2028c0448cd30afe12fc6cf8103007e048462f8cad1ae9052633486948243028c268806500be048403f8c1a8243104c2e2807d0869022626885c500a6047c0a480a3097e019402f8d9f0206022460d80330242356c0ac93570ece1df409483011ae904860298321064a013c62f811f03ae077c6ba81b5032e2af417a81208293028c25f80650e4e075c0ef85c50292014c8d584d11b3e040c0448c1b04ba356c190828903c606d462f8d3b075e09f46ba819705ea346c1cb8ad282931d6405184bf00be075c0ef811f029206346698ce32672135c66e8ce70372064c546418d823e028c25f806500be075c0ef825b068201fc60d8c152672135c6128c2f0372066c5464149829215fc01f84bf09a2367c6ba8c5f020632b20a4c4d119a5028e2e2857d0292028c0c6822304b211ec6668c47007a00e40cb8103060248a223dc25d0afa17140298041020610343f887fb0f7e1e0423d854725f24ddc1748d3726463142111c18d0146052402f857d07fa1714111821b00a6010408184e5081a1fc43fd87810a8e4ddc2414547982a151c5ff4223831a028c0a487590afa0104081840d0ff61e043d18223199a311c2a3c3012645139601b805f0afa20cc9ab447b8206198417791e506d60b3a0c6c5c508f61354652804100be15f420687fb0f461e043f880a3029201941fe81e30906086c0c68d668907040c0208483188e33340c6932289071efc02d828b04fa120c69b8d871a2e19845d7448382060104241866105ea0b440958397032e3132241cc5108ea353a23dc0a3029215f439381df0b8a315401e8039020610343fd878108f633242ce8d57032e04ac17482f5045634cc00b866905ca09f41d8447b8b8a052462a803d007215f40518103195a355a051c1490afa12fc03285c518da00f401c840d0fe2)))) (q (q (q (ReplayFast.packedGroup 6 0x17d422353e58a661c129f1c5d50bae4642096c6910e09022604484e0824f04b40028126977b082c1268061265a08725d0c3b9157d2ba65748ba1077e2ef29cecac116820efc5984b0f87722c3a9a4d39d26910ab61568d5ca7c32d542918ac4951b00e4546539f8bfa4e7a9b5c74126d54cf639f933c8e131a943844d6986de35a2067c035019d12de36584b6990f1b346434df58d8e37d2686c5c11a19120629f848099d708446754d7b8e6e35ea94cc691065d176e392871d0bb64a629e8c46f08aa3c22796cf2d08ce11bc22a8f20a78f4f1c233846f1e094f1e85784691e1d4e9e3a085449fe3115485445db8d22176c1458ff0a6c3094c12c8fb0a617409c85c824f1f9d176e15f85db274d47de250849713513cb6796845708d243a2796cf2708a23cb27c7c0ab0746045c0c34ed18b6218c2758c16323ae0fa26aec06d277d142e056850b030d176e15d85da974b4d4c0cb8f5690a3114476845db8d220a2c392871d0c1a0ad43808ba51f1e08642ed847b0e5f0b5c1c845db8e4a0a042ed82b5174a023407c808b01e60a2c38e8701277e3e3c98593e5062a47dc92e8d5d0a2e10cc21793c70bfa0d6c17487310e5e184492a8eb105ce0d149f081e9015a21449f1858726c24f4476653e583020ec29f1d0dd206e093c7f153e190a24f7e8168fd7049e43227c7c4cf06593d5e7a28f57049e3e3a9a9cee11d9e093c7925219a0763f9c12790ee9757161c02092190d0921465dd934517564d4c1db885117614f5e9eb809b8942026a9e3c0f50bb70afc2ed51fd86fe2ad25d6ce31175a067412d93c8975b40cc8fe93cf032e3d2c1268f5a90a321442e584971759396672c93c704b6093482653dd899e4ed6145832ea74f1c9438e9298a70316ec121485190a24ea25d5caf7076e2eaa2edc7250e3a4a6414585db0d223fc6392871d274d2fee1698b288d1304ec02c45db8e4a1c7494c82b5174a18342f482bb17f61a242ed93a30e5618ac1c8835905ae08642ba45db8bb61a44392871d09961c02758d3d717764d1404d46898c1a1c9439582150b763fc4121938106861a2425e86709c434ed459e4e139c42094c7094e5da7ba3ac41298e5ca7bb09741289052a7b7164c8b953d9a7b63f4c9ec8e4ca7b74f6c9ec824b1cb94f6e742824d20554f6612b82511f694f5e5a2849516a13a0e74190531ff609347584e839d0639341278e5c9d07096c74153d59cf64f4e810825521412146428863ea7a33f5c22e8fd8a41f483c6514e599cb239241278eaaa79f3b541268ee6a79b08141fb53cb9c26093c71053c99daa095476453c79fea09547d853c5a2e610d29e1c23b0721394e72983909fe316ec2ec93c49f673fc412a8fac9d073ed412a8ffa97f71a44392871d17f5396e1978e5386860cb271ccfb31ca6392c71c82531c7d394e72982590496396a729ce531d053ece9e1825d04a2095c7d953c5848a10d29e1d3c31f4e09547e853c384b6093481453c188a2119c7f953bf8b76463a9a9c497161146ce2dd82a9231d394e1278e528bb717a492a863126a6176c8d94e718caa195c73853bd9fd23eac12a8e42a777399c1278e50a77319543415033a0663a3c720824f1ca940ce8198fdf04aa3ea2819c24d04b640ca9dbc5cb1a594ed659a83b7158d4ebe1db93aea7672cec56283b716654036313917f16e93ef67de825504b63e927decfbd049a4032985c21926154ec6020913a9c5f00fc717539f8b06469292ed39f24b94ebe0b48ddca75b3c3c22b90b4a4bb4cac92e4d2d8e8634b41f853ab82d6147411153a98e8e0fc29d3c701274b133c197463f8e8e18fa91bc7470c7e214491b53a383a2078407d53a1a742119422990c2a743433c22890c6a73f4cac0fb81f114d14e769ce83b9078a2b829cecbb3076e2c329cdd39b07720f14572539b96220edc5db53998b2a0522520c9ff148117ce398872f0be609ec99380a703d10e7e19f81c5073d4e5e29686fc9a5b34b435a53959a5a34129c9ca41078e288a9c8c067047128c609c81bc93ff27fc50083bf14614e3e29488d6a71b1a24196538b87760ef4579536b8e864daa9c4c04501894e1e1e38bb2834b048c0d249ff87720f144ff4bd189322f429c2c5e90c1d419e7b7906705f23f229c1c68b06514e062f4937d8c1a15d251ec4a114794c2e6ae802e82cb1c94985860b02ca18829bdd37b26fa28fc1bd89f0a6fb0dcc1ba89f8a6f728ac511838113d94bee16992fb075d28b651683c3078a27f2516ca0d078228b29bcc7250e3a1bfa9bbc019004e03129bac41d00f54ca60099328a6e707441ab53718376133c0da536d825e06d29b5c73717893a862948ea0a6cb0b4c5ad4d5d8e621cbc0898d5ca6af09dc058532781564c9a9a9c5670ada18c29a6c74307d92e962028ba4a6932bb45d183bf17894d063d28858a3cb1bfc2668702974b101c8f28b7581b61232577cb7516f62e941dd8aeea67b1d043a18bc0a66b125c57b46b98d724b62684c7431a11036606c807aa2d700d48b5533386f64492581c5270a322c0a995c1ff03e607e453253278be609ea550caa116f54c8e06c814d00f54c6617a906a97932f2457783bf17494c5e8528f6f05fa419a985c68923e949ee1da83c107862b9a92eca9f03da2bb28aec14522b906961e0925d24f606925ddcbbb0942125c5dc4b75a616) (ReplayFast.packedGroup 6 0x35c25aecd5907ba0f7c1f083db16ba2d7c1b28b1298bb0f741ef931d18022fb46cd8db1151a326a566c1b5032e2b32617c5ab0b9d0cf61ee83df062a0b7a167c6571b6108e623484651e6902260fb81fb13e900262d5833304a6174441e87a50f7e08e400482ce807b00f499c808918e500f601e8ce71ba20cf46fd828908c631ca421c20f012a1d4a19ec03d0516339a032c2e900ad00f642184e10afe00f4032833d0c760a346fd484398ba10b46d2433d80ca31746d293391ba2016c2e7883d10861d543d1822109ea00046178427067a36fa62ec54300ca1504228919b1ba130a62538b4280cb31cc0328dd10113451c2378dfa80cb115c639403d89c2096c1278c2f011201946ff803d062249f42178da4807b32bc01e936f18e52fe632a84b497b7165c98d4bd980a203125b4c57f04b613d49328b6897af29ec563812316450e7e1b182c50d3e1afc1cf885d1a092bfe10181b8873f1f243e8839e955b14a40f991828c5b0f8431687328a2b080406081ba8387070c6d9417f830605fa263c0451971070e0e184c71bbe1c7438c84d1097e133428a92e50cde2f6c22086f718e214e4263874f269214f457f8c6b17b914fe37692572699145624585150f5114de13f8de2898f070c29d853d0a722f5c4dc89b718ba131c5ee86870d8e1a3423d92a5088215d463d85390a7a070c2638bdd0a762f5c62e86c703b612fc28844c78a7a14e46148bd90dae317429d8bd70386129452580db0a6e14fc2638aac8a6f14e429e8c5d185232045ec85ff18c21b5c4db89b90a762f5c0e18537088212146388bdb17f2166c3318574990314e429e8bd9094a292c06d85ff0dae14ec5eb81c316ea1244220872518e22f6c6fc84c70a5619bc57f4c718b2a183a630c5390a7a18ac2528a4b083612c2614cc5d0a7214f44db89b90a762f5c0e186251852318457f84b702f6144c6388139037218940e98c7b88361242638c625185212dc36b86948a27072c2ba84410a25318629c853d18c23174635c52b1b0131861e282bd177d317626681c2988b061436983ae834b0dcc0d24c298b2a163c3264c1f86b646225edcc1f17b5306650b84a516a12f6e6f78da2955b1ea45568c190c4a4e145ed4c1f88ca37f2404c4070b2a202260cc1c30b2a166c5568bdb9bb211446d64aad88aa119c6cb417f82fe00ba28ac1db090e1452405c20123511ffe9fb85748e27076c28a470b8d8e1452365c48b091a1c9494f453f8a1a143c39292a2882b061492641cb8d961b3c2ba41c38a7214f420a8aad17b614f429c81c307062d220e1c53d0a72070c5df81cb0576292c0408b4883871c4c0e1870b0702341a258c0db092112be056844c83971c4c0e181cb0e16450220ac4b1095e119c20a87ff08aa11bc62e8d970a7a14e429f917f0a5a2f743718d728a7f14fc29e85391bbe11045e64801856a343220ac415084612bc2338800882b12bc23384150ffe20062358da28fff12bc258846b0ffd10562578467082a132c6c74415895e12c423384151002202c25d84cb1c0d12be60c84af188920262f68574895f12c425787ff8846132c25e8dbd235e3792257c4b1084610bc26984bd08da30a4257880f10121e8c3ff8415183e327c6308dcb051e335a614cc291b7231ac6548415100a1e8c6e5828f19c1311660c8c4510121ffc20a84231b89311670584b0983330642348c19188a12c42bd8c7b18e233cc021828919d931c62328de9097637e2622c4b108d21194146857b18e212ec6358cf300860a2c1468c44983336b41468c5d096230646c78415100a1e8c1458cd11ae600ec4274c19851a12c42158c5d183214ec29e85390516334427a8c8108ae11b46ce8d971b4614045eb51af882a200440584ae985312f46144c1f8846307a705c4af097a37a2640cc810f31381e2578d9c9bfb11ac6d64def88ce37e26efc53b0a7a14e45eb4dcb8622033a6d9c53f0a7a14e45e64cf3881a46bc257c6550a7614f42574c818caa14ec29e8c80997302940174c81900e12ba258d403197214ec29e8dcb1b660104234846508ce11446408dfd1c16377c2f693251bde040c258880b0fee10342c5828f19e5372e2168e07280632e425e8def1b964cdc9845407813e02943d444158a7e14f420a53098a7614f408184b09b9714f4217842318764c246e554058eaa4c22a01d40308d2119c640828d1c15373e1268dcea807134c6d94087849a00d411087a10ed2018404354018cc20b3a9ffc6e30b0218029fed2330aae491a9aac24b0666087400187990aa64d529d5c4a7093e2e02925d30f0f51475e302924a98ef07d40408c76991b02bc64651b99f3a3e4422c8f988cc719943318732987f04bc09a920a8cbb03548dc4637878a4eaa2b9c74903fe0fc43f388610d3a1adc0a291d707021a743a481ff0a720f4c24d8637268a0fc43f387e30f0a204c41a857309d24b6432e84ef0206018c61f51d78702475a388c7110d6d4fee944815ea6fb181c9be51d7a59e475c8bc44e9828a13a2621c74106ea310c0c653f9870245e2273c61d07b214ec3f387eb0fc6204c435883509ee139a9fbc02708994fd662984691ab14fce1ef839110de169c66353f1878a37729f7c5bd0e654fb610a82b0a4bf497c1ac53eb8c2a20d29dbc37f276d341e68383f0a7d3074c0ed80c1189a4db409a92e2a7cf)) (q (ReplayFast.packedGroup 6 0x498a2efc20b0b0a177c96b822496ef34645bb4dcb81920354450899912ad3716169835306a21c8c32d4dc183ee1d0c9284d97a80a1fc260bc307182d1c2e38589c68b5b16b49c8499d8e461bfa4ccc405080e2dd2454c52d1b2d1c2e20384090e151d6620288a925f237043ac899c9153266425188a89b8312844cc4dbf880a101c6954d9d9b1e367448c4dbd86ee0dec49c4991856a26426dcc52f1a4136ce5c98b5e9b630d2c1234dada792096c9e74dab90721a744594da7839e46226d2ce831cb21b9c8194da384060fda4e5c9371396275428d8e5893230acc4c84d9d9b3a27724d7c49d094e26ba6cec51d13a1366e39f8c778b9631da6cbc407081232ca6cac4a3093226aa6c7cd8f0a4614a44e34d8f921a146c4844d8d816a2b7a4c8c2b71321360609c84de9ae70b4c19449919ab226444ce849f115135c61df92ec9ab318bc202840701ca124a6a5c1d903a206e269ec405080e18942494d39823e4fea695c625091534860bd92ac9a37138c5b68117225934661e28acc96ef2b3493d8b7699e733cc1868b5e99e733cc7a782f71e7d33ce17a830f1f8d33c637c86f50e6531ae63590ac99db0b4c1c94ce783024d5a670c3b925d9335e23a845d1bad142628484de8bd317a42f5873299ab050c1b792ce99a336ec4fd4ccf99b644fa65fcde30a6932e61bd8b1a9793162c9a14bb5894a3482587c32307252b8e5e48b0f15c60f145da4b0f876e2c3a657ccaf1fd611447f94caf88ce11547f24ca98ab233525a2cb45093a2d4264fc12f0659111606f844494532e2c2518a2881bb0f8406e80ad03d12ea61e38ba896df1d345b74c2f907e30ba64dc46f1dc1322e45d849913590b361668c8b1e7132062338c8099170b342338f24990311548734bb989322ee25a1c499168531ee024808e98e7195c1684c6b88d23c32630c4691d9531761498d0c98b7062c07f812a984f0e5c6a5826e888b11143d44c178b164d72606c6fb18e12aa624e8aa897eb0e0c0a2910509d1002632b82f10011049e913812697e7164c8d64bc784fa0ac25dec5f50a0a11325c9c2fb061a0c447b34b5f96be0be4185907696bf3e241798f6c96bb050c65f8d68962b0edc91c4adf82d20efc0d14ad584b634aa569c4d703712b3656a927b27162b7a508c0e905811f3e2c98c8a8f6b49ac17347938ab6183a3b8d12b23691dbe153918e8cfb0f5c0a187928cbf197c5598497154d197e24a93008cb707641d745e58e7a05ac2918ddc8bc71a941ab835905ae0e4a1f3c6cd22bd0f9636491ba87a301842be84ac873f0ef41cf43cd82f614c48c2828d03750f261bf9178859f0b3c79d84671e510e1618a839286d305840fb9288867311b42358f26866f042ca00433588ae11a47f242cf88d211bc87c42cd88d211bc87a42cb8e5635741ab42978bda113211cc2391e0a1144784423988d2115c854423588ce08e2119c58b0afe42b210fc5830afa161c88940b9807608943b780b8843b1634083860e832b0dfc68d414795720df45e341078ac215642ec41058ace157c2ec40fd8ada157c30740938ad615743074087842e4fb2005c2d506a1001693981b4800735c41ee83e107ca33c41748105199e0a1410683dd07be000c1cb8d39263a020c6cd87b5007610040028db1184e0c746ac8c9b0496040c10e8bbd0f32305c3a9806708563632002c10500060e5c69c8083199e00ec1ef83dd263a366c67882e9050a162442786550f321e843cf87a50efe212c3e7887919360c546ac824b000a002c3578da7086610a460b8d8d0b5a4ad2005cdc1070900160828ccf00060e5c69c808307be0f7498e8d9b0076213c3d0877f10f2326c67882e9062a3564142824b0f3e212c3cc87ad0caa162420087b5041a0da40028831046a09b2002c3e107b6099c58a4003a6420f7c1ee80031a724c746cd8401020a333c041803b0f6a33c41748285041a2fd41e88d59049608743cc87a10f3e1eb43b887dd04d209bc14b82950bca00141198337066a1d7404980fd05ce19a46d8800b032a073441c83e70dbe0f2a005c3cd01720f2436f81fb22a900160828ccf050a356412583dd07be2c9a001ccf105d204146678285000a4c846ac824b0666087c2a48002800b33c41748105199e0a143cc87ad0f7e00146ac8107010e154c16882cd001608bc134400586664d5400282ca810f1e640838549010d041e3df87ad19e20ba40828b7d04de0e340058323059e0b42043c35b0f321efc3d68cf105d22fd414283dd07a20f6c2a985e30bca178416882cd0016051c0808107067209a414a8b31010e29d40fb92ba810f0f6c1ee8b311b560a3462d8105199e2fd414283d1010e2cd415f80eb1421021e3a38839039a07dc04343e59a324c3c140827f1b2a36ac2318c5a86d30ee41b4867c820b2d7c69c8acd17ea0a141ee83d107be0f6c5698d5906660a2462d828b04fa30346b88dab1a322e4c175931507ca0f9c14b82950f621f0c16582cd020e041432f865b22a92b4e5af8d3910b6326c0808ad305d20c846d8865716be34e4145827d051230346d58d191a7a316a569c85b19362d7c69c83dd03aa07741448c0d1ae206d462d82f5032e2b4a566cb5d159a2fcc69c4acd96ba35c442d8c9b07ba07540ee83e1051230345668c5a96bb2d745af8d39181b09f46068d7096bf020c1458dab18ba) (ReplayFast.packedGroup 6 0x201c3fb8bf909661fbc35e84e91072018c6378d93087a1d4a124c1f90e76100c2028409139624140a292cf02be01f411bc11f09be145c2a2882710c24b9c35b41c186b60e041c1875911da0aec44c83250e9e129449b416f82de0e0c1b7891e82df07e439d84030812070426f85170a8a209c430816f19aa058c0a2896a8383047c09c815f028623da0b7c1f90e7614e417483f9080610243e5816f049207040a1869f1ad23584969815f0d660844080857b04aa16ac030811f0066453c26f87790a2e1e943df88310a8a171c11b88230c324bc20e0c73b02de092440982e90806102447b813909be145c0e08103006604ac3bc8755100e12cc2749145092a31ba124c6590cea1aca0e0cda912d505be3e5881303f20ba496c816f02be050c4b5416f83f21cec29c84030812047c01984df0a2e1514411882f038203fc09587790f7e05bc4da817312d608de34f8d6918e61aca0b7c3f9080e102420a852f11f6220c47b816f23964b4a0e0c8190a2e00cc2038409231626d420a852f11f6272c47b92f10d6e35a433e92d305361694080805d04aa08dc095877f0f4d00a601188e913ce07e43a080290a2e15144138823105e1e1440988610fda092448c852f13a2070448c813905d205cc4c689c325b20ae44bc82d306560e1c6f942b983161d040fc836f19aa35840a8815f006615ec57a4249880e1024124816b02d2274420a898c849323a40fc89e70e8200a428b8545105e1fb441181c191d2062c4f381f90a7203544a893f9132103561ec87610192035477d402991d2062c4f3874103f22234011853907f2100c20484df023e04e448c8029104e20943c288130f16070415c819f0492057c0ae8381070600c44c8895107b2270c96d92d9019a032406884ab0ead09260e08405080e10244e892a7255a14344c681db0d761c941ea9205092626444e189b30492254215cc527123107060b3816b255a2742014c74103f214e42028407081215444e892a7255a14344c686cb02ce1aec1ea89b3093a126c4e188c513ca051434e82b91b122542011c673004623a44f381f90e8200a42668d2113a2070428c85448383209c43085468053008c4f388e90ce624642668029132225440e088650a8f05441c1893c83831d040fc8405080e20ac2a889d1255a1b2c0b389b310d6062e0a289c280531d040fc8381005205460c689c280532194433882b0fda15441f692a7076e2632011c673135e1334011899103fe00a40a888c913960e046bd4151880e10241e28dbb0a5232541c086bb0d7a143446f4029880e102448a83c50a52325435d86bd0a1a2732011cc1f135e133439d8673080e1024011850d1b3a00a43ac932b240e209c412882f10c2215c3f68151122a27341e28de882a3054446489cb07021aca0a8c3c5038237a41c088de805319cc39d877503f2151441388611baa19cc2a387750e76062c15d91e30052054444c891b01920f6446b4151a3c600a40fc8545104e1e140a8894f113a0e0c040816282a30f640fc8545104e218433991e30052235c06380c901aa230445783830d6a34f42e588bc8053047c014801b02a2031471840238ce61aec01192ad1b3a325435888c9078a1d643bac2bb1bf91ac633986bb192a1cec0fc8545104e20a443087751baa0f140cb87590d62253c15d91f31182032407646b18e7619cc0fc8545104a215c37485fd104e218449586b30d620e0c1ec891a925719cc34e8f810d6a171415d920923c624ac6d2832105123c2a7c0c38312551ac60fc8545104e218441185390d6620d435883830c6a0af449b4dd5922a272c359838311d9272e34e890480471c9435d873b0a721014203816703b6124c0118529119224544778905120207e41ec8249828a1a746c44023839e1c6435d8673192a008c3ac9207078a209c4648915120a21841c0818c8047008c2b2918906420e1c12482bb057a478c8c38e59113223b44e583bf1245272e2038409082a129c4e54d898c3a36222a3c403080e102464a86bb0d7a14344e6890911be37542a390c6935f307c33984cd0a4a26ba6ffc17915fd26be08f9201135e37f62518890935f047c900873b080a101c0fc8545104e20bc43087ed1bfa076c0bc848d0942291c6ff8759057a26bc45e4dff87024d349668dfe9bfb4804202840703722bfc0e98759091a291c1c092cd1bf937ce9fc8758983f133460f81391be53ca69a389b49be7149420184071f1a11447cb4c1f89aa307a64acaad230607e44644c1f8e7610142038409183e3dfc7be8c951f023e0c2948d8f11924ab428681f902ce076c35d8725092624142408900983f1cec3398403080e307c6ce8f8d1f2e37cc464890903f21af42a2882510ae116c3744df3880e3e5c2018f8d0e7619cc0f98545104e2094430885708b61ba438686bd139a1acc497838311bd307e39d840708121054956850d039e1c6460f83bf0772232448a89050eb205140fc869d23120d6c6f94c1f8e76262446988fb12fa1a740a281f9078a37cc60f87589df723144cc89b29c17122c46c4e0785761d626ffc3b912f9375e3308dd69bfb22cc24e89a49bf70f4c1ec8991129537e64d58d59129537be2378efa9bd31af439e86ec9bcb025c2f3826e9bbf0f4c1ec8991127d37660ef87329baf042c1cb82d1226e471a6e8c17907553466105803b012e))) (q (q (ReplayFast.packedGroup 6 0x48c253849d0052244200dc2bb00460ba400d802d027a05141bd853d080610240af87850f0e209c4328093274e063428b867309bd024e15d8023121a37ec45c800f1abe059c0b5870a804707b40fa8894800f008c4ee80070ade157434a802313ce0504049851712ca23a44e1853d02a20f8c4c8895107b20dec0c5874103f2151441388230f0a204c06a815f25b2048c48c8db913a20af427b93eb13c9024e4b288e913860f8c4c8802d0806006c20484df023e04f410182bd1b7227441bd818b01261e0c090815e812725444f286150e7e14ec0a883d90806101c408883525b21aec36084f309de263488190cf23a64b0c1868093050632247fb41518d3a270a0a0c023000e25944f388e906f6062c2b7855d0d2a100c20487590e8607dc0a08d3909bd05060fb837b0316145c4ee8ca5274e209c3c2886102be0c3c0a8412183f22772011c1c50242001c0e0802311ce238c1068d0510ba1cdc1ec8405080e14e489288c91b72237c35e88350c2218747054023800e04840e0856f0aba1a542018405081209240d0875903921cdc33c802303f20ae46dc814109be047c79493470a36151487d90f3104e1e1443081610d6a365c3f74141857a07e433c87370a2e15144138861031a0aec0a088b285731cdc01684030036102409e89cb09be341428b8d6c804706843ac8023057a27520e4c2bd13c212844ec41a18492001c09081c10ade157434a83c30342072448a42498ade15740038695024207041e3917b13b2006c0168189027a048c1e386791f1107060e0893906f6232a0e2c121038a44644c888cd06f6253a0e2c1210ade15740038695038a239c4a789910e7a09220e4cdb9139a276428d8ca4838b04842b7855d000e1a5439b8679038a0f0c0e4869d259a374c43387ed0ed6238a0e4c56f0aba15ac2b2854f03430f0c33c8737080610246e981a103ee1c344e5853f1b72145c26f811f0a3e3ca20e2c679132223344a5894503f21a746bd4121800e233c0908991127e072446782b914561cdc4428ddf12be07e44ac81451b960d9c4ad851b25b61514413882b0f0a204c43081c486cf377c2038409082a36e44aa88f302d24e3a15cc40708121afc35e8955082a256a090c00714560e044af81210571071629c873707f21a740a2818d1b524b648a28839259e19dc33a81c48573481c28d8dbb12b636e4479424994ae1fac41581a1122a36e44ec929b139906860168403003610240c481a1027a4a3a106c56f0aba15ac2b2869d0a9d07260e08dbd1239070607f88e706f2233a07fc377070628aa014cdbf1201001e003802913aa0afc45c8dbf1b2902de3a783248053001c011c4971356266425288b8801f032c0648df8800f100c2038409004600a40038189001e02dc20a853509be047c07f81c1139902de0078029000e14a439d81f30a8a209442b878b10461f440c481c90eb20f146dd92e113121afc56f8833240a32544d080b706cd0726294873b03e6151441288570f16209c43081c9131225f449182bd070626142e5914483930efc56f8d710bfa44820e3c38705a60caa0e0c52902de36a44da416f870624ba07fc5290e7607cc2a288250f1618dc3ac80ff0576230425382bd13c103fe39d852902d607cc2a288250f1618dc4c886bd0eb203fc0cf88270f0a0af40a0814501d605720a0c4a7137903fe07f82bb057a22f207fc73b0a8a20ac29c82bb113a0f6430a8daa801f00a400380230a521cec0f98545104a1e2c0c48403080e102400788911b1a02d4469841511be14d40b5921b09bd003e2028407092a2dd446c400780521cec01184030812001c464813909be145c29788df0d7a003c24a88d8801f239c29c856f0aba15ac2b28405080e356446683d91332153c448869d03fa15140078822800f00a401184030812001c48a813909be145c29789cd137e07e439d85451046209c3c2814501fe1c543518975028205b624a89b0828307e429c8d591332253c46080c90ec205cc4c482d306560d6c8f992ce81ff1cec2a286bd104614e42028407092a26c46ac894f07b2003e41a86110915001e0fc80290e76008c29c8403080a101c20480070f061e1440888270a8a145c26f81391396363c20a86cb11f62404978847d09d22412003c1f900521cec01182e907f2100c2028407081205bc0e082490272137c28b852f0a8a209c41188611032001c34c869b0d3a221c4da800f0d6a19dc0a092cf02be00cc07f87790efa1d5441887f70876103498390e081ff04ac8a7816d2315003e34e870d03f21cec2a2882f0fda209442b86ab0dd217fc4de82bd1be5001e0fc873b0a8a209c43088130806101c35b80ff000e003c10682111112221c0a28da909d24b3c09587790efa1d543fb8c6f0fde10e483c9039068642a207fc73b03f2151441388610d6619dc33a86b71046206440983f9038e1c3c2d28141259e057c01981c525b226d48c584f901fe10ec8d8812a838b00cc2d28103229e1de43aa8807106212cc30b8c6f09d105061fc81c5028a05044da918b247612cc21d8554838f1cec0fc8545104e218435b86b310462064409882b0a72071c25582b902c607240a2843c895707e439d8545104614e40af8da9039210f667d89b4838f4b644da86bd2316071c41c42b9806619d4413881310560fe420184070206453c3bc877d0eaa) (ReplayFast.packedGroup 6 0x3360b0815f078a265429183c70956086410b83ab02f210e43718287019a057415f85ff13350a1e0b08215042e402c80884d7033e401422d9006819b084c0b08215019a3ec47db84d71f56067c22d8fac833f001c2b8855f0ada159c3ff40cd800e178410982170bfa0a440598161072a15c410c855f0ada08542b38585019a406c80f84d7202e48743cc87ad238e1ffc80c40cd82c2057c4ca853b0432085c1d58167075a1aec1ca808709de13ec40f878f033e2b4401f8101019a089433e828689df198468985ee887325a41e288f487d724941e288ea83c7057c04383eb03c608bc21c43eb8432085c1d58179075a1aec2558161042625a44b683eb11e9078e0af81e30873086410b83ab02f20eb435d81610426249449688eb07d707c429185e509e2496a0f1c15f0432085c1d5817903c623f439e836507d61f9c3e592dd1205078e0038215042e08641d581db075a1c9435d816102be15c42af856d0ace078c27784f7132a1ffc81784390f52263a27bc1f124b513be0b085290a4627120f1c52b0426057c0b08219042e0eac2fe82910166059c0f189950e7a4fc20f1c21302be085c2fe82910166179427780b303c6265a277c0b30bca085c10c83ab03b60eb439280870f121edc40c865d10d2263c21b87a882bf0aec0af44ab8432085410b83ad07561c8c6bf415f89560af40af88c3094e278a0afc4f709de0af42558213042a151445d81fd0a8e27240b08983020a11f40af86e7077e145c741890f051a13e22a3c1fd0abe159c28d85d902bf1cec10c8213042a085c23e8e3902be25841de83c713063744487415f86b6084c1c389df11ca25cc0af92208a8b128425544f9840649c227bc2bd095613ce44b84a7126913c62fe80b3052113be0108019011d139e1098215042e400c1268fba89cb183c14844b3a6ee0a4219fc219042e0cfa255c8b71262238404082bd13b6275c49888b7004200644e98739011e23840fa81050426085471c835b0b96450c4db447f811e157c2b385d908fb084c10a9032880f33846e48406887b12544e9443b92160edc4c04405914e22941db889287ab40ac85f824f1fa5021e1ea82b7056a021c2028c8a882b084c10a84099b5a4f2c7084407916a05844524405892e1294456408781ca18bc0434403849e3c6a1fcc60b05220afc9bb43d587aa0afc44d84a312910fb686c8fdd05f641c2124c11f05fa09221eac94d094225221e9c08f20650ece10c855f0ace41cc83a86470bb10dde1a983510e360d9e0e89188867f399c1cb8e74857304e419642498432084c5af8fe2846f40dc7f1824d1d2505860c28160841b149c9d741c98c520ac2049c1ed106614a43eb882b0125071e391871b1b4e0eba0afc69f02861e143e5886102be35a4359811f25a907160d981c1814a2e420d0c5ab0afe093c2e8418d8c1619320c5ce711cf21984754416f877e2dfa0b6d02f08ae3b7a0b0c219042e1b4c1d9415d83e207bc45341518a521bba0a0c587081903561009370819708148c440c78e4a1c02049c73b0a8900b68948f0a80531c8c380401b89ca4344865845921ad003e0fb93a8800f001c4ec800f000e006c4d888c1094e36fc4f0401b800e003c460849d13b1003e00389d9000e10142038b7502d9001e003801b137a128400740238afa236c2d491748037003c0038dbf092a2692007c9b9000f00a401680071152100c204814500361a44007890903da008c3c188230126137c08f816f02bd024e4548517274e271a011c007115200b4007890903da006c0a2853d0f9220440118093134e35644a383d90ec2059c0b4897f1b6e476c4b782c306de0cfa049c8a9092a271a011c4e9000e22a400780c7080a101c23f848d134d003e016809301aa032c01181410ee6243445c800f016a03b20a0c023028a14f44868dfb117205ac0078760824305146e040d58126032c45c80811265032e0498007028a1a740908e070e8607dc4cc89ab056a252c27383f08127001c00d8691028a00b434e8403080a10243a081f90126266406580d5024208dc0af412186b60e049e6875881ab01f4967835b279a21da065c1f90e82051429e87830f0a204441392d909d24e9c2a884f101aa240423f87908127006c01680070126047c06584a31129032e0fc8741028a05ac2a8851d104e20943c2878b02be05740cf838301d62262049c1f90e821a440a2853d0806102426f8517274e209c417881309d2032c0b58093080a101c063847f091a128c45740cb904e1f2c411889501aa04843b080cb019224046ac88ee8243059c0b988fb23b636dc1618d6911ed03561e983d9132223ba049d2db0cfa0f4c1ea83d913221d644a181c71281006e00d8092805b006c003802d0127257c04984a31141024e4af8405080e2dd424a8956805b14cc20184090d22360200dc01b0053238c25184951122266446c401b828a0dec34e800700361d643a181f722ba00a4943837b0f0a21840af830f0d6500a60fb874306f6100c20483ed26ce1f9c3f5811f10c220ac359867309be145c29992071219006e17480070ade00b400d82030a6600a40dc8d4b037a05e41728da307c62644049828d24d900a6003801b0a660ba426a8028812748248da40298ade00b43a687010d920b9439187051b460f8c4c8828d24121dc200dc0070576006c0918895121a)) (q (ReplayFast.packedGroup 6 0xa4c1608219042e02d45948921010e229406488f903e6084c3058291016609243f5877701da020446842498792261a111c219042e02d459482bf03c712844c141678d220ca20afc4652195057699680ce82a310dc109821508ae11542288151051a3f8481a81672196093c21890da82a3084c10b82910c8e078a05ac0b502be054445384a3132d05460af82bf019b266c2508996816b033405a815f010e0a4c109855f0ada085c0a882c10c1e0a4406086db044624ec49088eb08a60572111c15f010e0a4c1608213042e157c2b6860f0522030436d80f508aa059e15c8e9082a3054415f88c30946276a0a8c0b5019a0afc0a88213042e1cf4111829101664ddc0c481610772059c3f587e50eee215c124836508aa4bb2124c3b90a4a47c20b0c1611301088e06682bf02a2008400c828d0c8e115c047841483c7084c10a816d08063b320a8c897094624c207ec7e11719033605a80cd01fa05444ed83b91301054607e8223057e078c1dc81508447057c04382930582057c36d82130abe15b410b80c109c903f60af86db0426157c2b68217132e0a1c14882490445033606680b502be03f44d188fd12f6265c292815f13461cec35f8925010e0a4c1098215042e0a1c14885fd25da21c43f08b8d132a05ec29790311fba145412782c10c8e4352143c0c10447128c45340fd819a03f448b89db044607fc49d80870426085c14881e313c6185414341e3857e078a143c5fd0426157c10a89e3263648dc817824f1fb1088e06081e38946230a07ec0cd0e7a059c3f587e50eee215c07e81e3044602cc14380c10a4a0a341b2c087116e03240fd80ed08d60ae6109821525010a1e292890a8447084c10b82910e7a059c3f2885701fa078c2af856d0446092615f860e8447084c10b829102be021c1498021042a0064160864707a5078e292893082cf0fbc91a81f711c103f639e80cd016a086410980fd0dda19cc8f8890b13ae474415c895c82c3058447c40fd8426085c35f898111f2058414885fd03fe1cf407e84a3057e101a0b0c0c102a3128c45240cd816a057c0c486db019a05440b4897b251626020a8c15f016a062436d80cd02c21fac4388815132e054439d81f30a5237320a8c213042e25ec4cb86bf0e7624a4278815082c31e340af80b503121b6c0668161132e059c49441618f1a08641098217102a1f9442b8161130214a449482230166047c14885fd0de219cc1968953172609247e0416782be084c10b80b30a8a0a420b0c52b02bb20543f288570e7a05a4109821719c213c46ee40cd82be02d40c486db019a057c4d191f113b5033629389da816b057c0438219042e05841d683ab09561aec0b38179019a268c49d8977139e245c1b2822f016a057414384fc82bb206c3e592dd138102d604380cd127612ac4bb822f02be268c1b28219042e0eac0bc891702c2273c0b38213016a0a4405981e307820a1c22a815c850f14744ed41e383e208541f490350fd61e3422f81a2816b033449d84ab12ee086410b83ab02f2245c043822f042a0a340f180b51dbd078e066893b095625dc10c8217075605e448b828d010e08bc10a81e3016a3b620f1c0cd02be268c10c8217075605e448b83c112c624ec2558977051a021c1178365042a179c04e81e3050e02d476d8edd1dd62b441918eb8816b157c2b6860f057e02d44614287842608547648fa71f6e065c1918f3c83c70e548e387ad0f321ec43e180cd02be268c10c8217075605e448b83c112c624ec2558977051a021c1178213042a19cc19681e31d92067426784d683c7086410a884f227200ec76d40cd8432085c1d581790956057c04381e307d610e411780cd11fa0d9414384ef051a086410b83ab02f2057c47e83c311e20584276853509ed13b648385710056085437384ed0972412a27bc2190426085410b901b20163ec4813815d0bc202743718ad120a20c8c7ac44ef8786021c0b0822f051a067c1ca82190426085410b90471f5a401c80c86e70dc616142f09045209213bc2629042850f057c10c8217075605e40f183eb095610e406688fd06ca021c0b0822f02ce0eb435d839504260a440cf88fd078623c410c8213042a085c1438ec91db63b6477184fb1dba179c04e87b10f5a2b443e187991d720c8c7759139109d0a1e47e83c3010e241c10c8215042e0a1c27b803b0a8e401c80c809516fa152430c85ef017213fc43a87bd103d151e10a8217238e151c29a900a8a8f241c2b8802b042a085c27684b9201113de1098215042e3e948e38fac850f241c2b8802b042608543d687990a6a0a1c7d88fad09da12e47d742878abe15b410a915b0c1e191c28f904c819b021c0af8219042e0eac0bc81e307d612ac21c822f02c20e541098215078a0f1c4ca8523019a0a1c14884f7033e151c2a28ec88a8f0f1c10c8215042e151c76d8ed91dc613ec2f3809d0f5a2b443cc8eb9243a13647704547878a15162af856d0c1e02d415f88a689f7085410b8ed9238e3b8a27bc007042e0f140b089950a460f1c0438219075605e41f584ab087208bc1ca85710abe15b410a856720163b948f684d70f321eb46f287ff2089135e10982151f623b9401d921d109e40ec26e9050850f0a340aec161072a08641098215042e3ed480e900f209e067c82385e7013a471c56887ad1eba1e6426c921d207d) (q (ReplayFast.packedGroup 6 0x2d410b82bf0576086459480cd03de0ed40f185db041a47dc21e89ac841b036c3d441ef930612844c041e392c212844ae419f800e02d400c85710abe15b42b391270ffe14c428a418d926a12844984167831a128c0b3418d800e059c05a80d10e9600642b8855f0ada159c30591850ffe12644d48625172e10a4245416782ce02d4068874b0032229c3059185116a225c0c688b70a324d120c6c37d111d05ce0a292a882c300640c48219042e02d459482130c1605841484167857a03460688219042e02d459488a5094a260a068c0b5003203446d1835b0e9a080c1e6808707b2059c45d89351392032429d8173137623940a281f501024aa20b3c0d1016a00643a68203079a129444b88b50d82006405a874d04060f3445a853b010e18546d1835b07b222c445f869d0e7e172c63640d1810e0a4c16040198432085c05a8b29010e0f6410a818d01a200640b382bb033e26044858931116e0e641cb81ef045e032467c89d716ba23820cfc4a104ce14e40b382bb05720064068818d0432085c05a8b29010e0f644c188bb07320e5c06489df16ba23920b3c2b9019a086410b80b51652034421d82b903c6086410b80b51652034421d82b907d1006610c8217016a2ca404383d9033e059c00c82bd0c160afc4b488fd0806229c064899307de23544cf814525d5059e0cf80d10432085c05a8b291302242c4b889970776059c4ae4019833e034410c8217016a2ca41068019130625cc4cd83bb12c2059e1c381668033067c0688219042e02d459480190492088c2024249810e0a4c5084019833e08340688219042e02d459482bb0032129c45140198042084c10a8019011e041425388a5112e0eec71c8387113d083647e890f05761d1447588c71226224c63b8902833f034410c8217016a2ca421d819f07d2086410b80b51652034421d819f03c70edc0f1419f816a182c1f1819f11ea23ac1f7934506fe244a0cfc217016a182c068821916520f8c1db896712420fbc99f824881a3086410b80b51652084c14380d1033e259c47a820d12d21d2414c874b0c160a4405993af0a2e147438186c712d90a662508972841b0aec15e88a3094e25ca0cfc0d10432085c05a8b29033e083414c897b05760af41e442998432085c05a8b29010e0a6411789208533086410b80b51652078c10c8217016a2ca404382bf114a032414e420d8432085c05a8b29010e084c30a83f91305067e06882670a72063405a808707b208641098215042e083480a839b033e185414c829f246a1fac0e6814307f2239214fc02100320a7c4cd82bb08fe24d214fc0b50c160b1a0cfc219042a083480a818d073a0e6c04380d104ce14e41ec82c505920a7c3dd833b039a067c0a182bd11a90cee3dd87b9039a0cec38b42c981a202d404380c90592182c11184a11175088e15d822285930344163c213042e0a449bb82bb07a50b1610c8215041a4054162818d073a0e6c04380d10a720f6410982170e9248d414e87e3019220d434b82c7052240d40599377057e11ac2508ddd121d0b1e05a860b07d208546808285016a149c2509031117625842ed8cf0853b48d48cb829e841b0344163829d010e08bc05a820d0c160d92106c7490426085c14880b3041a23aa163c087045e0aec15e84f2853b021c117892484cf07fc0fe81f311fa0aec449419f8e821d144ef40d1850e25c40c680870432085c05a8b29130209940cf829d04ce222c36b8213042a0a34498822f202a3ea481a82c9058e0b140688e5501ea4dda068c585010e08bc104825b006a08943cc879d0ea620c442380d100c6186c350860110c61ef42d7429d810e085476f822f1261067e05a8087042a02cc498822f08da05b4818852d033d0a1e0c68219042e02d459480870426085414e8287132e260448581f1080e22dc15f89d30c2a1d1c58a87eb0fda0cfc05982910bfa24c491b84690b8a40cc21793de867f086410a89b70a7a07c410b80b5165226040b4808707b2275c34e8849073a405477b8295051a0cfa203c287042e02d410980e926ee0a4430584a513a50cfe05a808707b2086410a878d039a068c09f833e880725ec0b488fc87a70afc1114287853a02d404382930426085c1e9828705810fbe05a8087052608642b3851724da1c1491683eb8d220e4a1e9c29d057e088c8f8852707d10cfe1ac851724d90a76010801905760af4047810508fa13cc4984167816a08641098166831b063415e818d053a24c449a82bb094e225a14ec18d042e008400c82bb067e274c047829d13ae04142e58e66867f063410c8217016a2ca415d833f0793260c25388a4867f008400c808f0426157c10a8567042e0a747288e3b1cc2093c2ec833e853b084c2af82150ace085c2ec8fbc831b06344cb82b9044712844cd418d8446086410b80b51652021c1e983b7121623ac3a483eb0e960afc20280c9093a23fc312818d0b8a244c1e4837f0fce1f8c43087b70e220a721f5c22307a60edc48583e98942243a1e9c223010e0a4c1098215042e400c7dd83d3121624c40b481f109ce092c1278e6107d21f8c3e882b907420b044e9870f01ea48dc2378eee87a7085c1098fbb042a400c2af856705720d9412785d920b50d9625089348573085c10983f901690a1e30584b28447086410b80b51652260410c8217016a2ca4111897b010e) (ReplayFast.packedGroup 6 0x14c40a087f710961a0c36b8c9302061fec3c0812b031214d2029c2890a9213bc01e84cb099e014c21c81df03ce1c7c0eb80fb02b203ac4f589f906fe46244f841598022310462f8c831bda1002029c4ef007a133c2658531097610e42a481df0022056429c8053193a32ac21485870caa3284031913b070612b40758cb088730a245ff84ef007a133c60184bb1856132c60d85310a9230f40a087fb0f0221e460a44018b0e2faa0efc2890a26077a147d1ff06b1077e14581de8457491415b91fe83bf075c0ef81b509de00f4393871f0a82152437f8534841f13bc265803c813b132c66940238c764d8a008c5490046004467a8d8b0616153c65d4023802213bc01e8023199a0c442678c9880470044186830f0a9e3212008c4fd09de00f40088023098a484c6a94023802213f40118d530b3a13f41748057045634ec0278c510a82150c23a8d4f1bee11746a1402380220ba439381df0a82150c13e83b10046164c02b822b002a005c02782e509c615a46418db5089e11746f040238e4e077c13e83b100220ba404e805700a600e414784e1004637c46978c3d1b6a1004081820f012a017c90187ee851f151c174817100ae16646da84751c1902760088547013a05c429e409d8e4e077c13e83b100220ba402b84e100b6151c17480231be2320c6978c3d1b6a1004027828f0fde10e470687f11a221e945d78255256a193c19882e080470ba42ce85448023151c28985410aa2496428d8053061e157c62c82831a2e083c2a085470a26154492c851b00a60c3c2af8c591afa040c32a840109c215ec02d855d0f2e008c60a803300be004404e93391af1008e2a085470a26154492c851b00a60c3c6be8655080213841748057246635d42ab802325a235da2afc5410a8e144c2a892590a36014c1878d7d0206195420084e10af6016c174803904fa345c10780950aba1e543ae805f182a015c2cc8d7508ea361a2aec5410a8617842f38d871bee35e22a8c4fd1a6e0c3c647451b85d2164c2a3822b0026146c027916d0a26015c2988551061e35f460a8d7518b235dc20081030b0e018c20687f1108609f468b455185d2164c2a3822b009e144c02b8c9d188211d41458cb48a8f151c17485491ade355c186830f1992324c8b880528a8b4bfc27144fd8a8e13f417b82f505e6152465d8cf50a8a1d9a27ec4fd05fa154227ec2c309f9155600992aa8a8b35bc5f98cf489fb151c6ab8c990a8a13f46668bf300a515162a28c988a8f151c2ae91ab0aaa0bbc1758c988aab0ba42a385550b2608ac00b855d0e4e077c13e83b109c646ac69b8301191d15762a382e90aaa1574184830322e232622aec5470aaa0ba48b88cbb0602362a2aac54700a60c0418485518a92362a2a3c4ef007a152426785468a9f13bc267803c8a9313bc266803c8a8f151c67a83091909151e18283071975151627784db007914f61448c828a770bf490a45399ade32ec0ac8c3c8a6314c40208037180514c664e80331835146e2a185b5084104f6023813c89fb13f46c582f31aa5144e5f987668a13191c8ac45058a362b0a093c041024d13fe15882c089fb0bec1868d3689f7195432b8ce32426331227bca0d140a146c50344f182722bfa277c4ef08a613c2277d14709dd13c6278846d051a319a02fc06100c6017a279cb550cf22d4a278c46b08a6376a277c5410a86466c235846d18f913b6282850889cf096412b8d3e84cb169c1324367952e298c1dc8a64838f0e1c0e392fb06aa1c641b344e5808a4a4226bc6570b021b8c2f0868310a61eb43df8c26898f378c17344b38a4a147c5c3443786223d920a2c143028a10da255c0770ba506160c286d3232511fe3a68ab088fb3f8c17e8fc088f7038c0174445893e347a21ec2b7261d10ee08184b488730c4c5cc822a886f1ff42d644158b724fba203c375272a4bca003c00726f9101600384c68807001c3ff43f9800e144a0e5c007039505fe003817e800b001c00243ef800e49ca1f4c00727d10f4e0038c3e879b001c92743c9800e4f8a1d9c00723ad05960038164873b001c23d439b800e1ab21ccc00725c50d9600391cc867f001c94a433d800e492219dc0070c410b260038706858f001c8c842c5800e44d2017c007005d0ae60038574853f118c23a9038853b051413342998202195c67542879f7a4eec71d426783ee3ac2132c28519d2094c66342499dba093c786423183ba37620b6c1f302d9088e1f18b7684131b1c9cb41ef8b7a1082044c1ff0111078e0528bd88017052c00541a58c4e11120cfc1110679021e0038293010e482a0c6c3d71a0505b639d8ea082c3010c4934151a01a12c207ec1f70349034612d9168819b0ed49c540b582ea4db2015c0e326e9006605a80190a66001c07e802b016a006449885710ace157c2b6874b0c1646143ff80cd02a2034207ec0b500561d2c00c860b230a0af415f8161019a05b436085190946229c44b92350fd6054407e416d894622d2068c0cd21a211ac867402b831a03440cf80cd042a00ac00c80c102d900ae10980cd005603440cf8fd90032030422b8ecc8057021c118801901a203041098217052217f405a819f1bea03a40b080cd031215c40158209049e12e408283b321a6416c78d84010216099401d925282c3058410b8219016a2ca40f7416788de3be2066c167033e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15748c748258976133c2b348239a1a10d240fc6c700a5207639287029037206c40e8fdf04ae3a3a40ec25904ba390240dd0a11f92096c73d481988ce11bc7894811850a2044128824b1809205672b824b1c8520461428c0f049a331a3ffd1a71cf9177e6938224821f0a1408743ff87fe177a3fec52f089118e63268b970c711fb638c87250c991f863f090c88b4f15ec2d347e395123c8a3f0ce8904aa40b23e8d02304aa39f23e4c17f0a1d1f0e7ee8e8d04b643523dec1d901620b120c0c1d9030219b41ac47bb8a32149c561478f8a4a1e3a1d8c3a7022e0b9a0bec3b102fa15bc1d647b989aa0e320c0c18303021b523dbc3df058a00bc01e811706b1193e327803c8f6b3b342368fdc8efb05fc2574335866a1df476747b1865a487c17347a79d0242e412d8fce8d4f352435347979cb211b423293528ba72ce424a8b3a88a711b422984651e41055e0ab85d28f2b2cec5a98b33158a1d0c9d74791969a1484562478f8a562b123c3c0ff0f0e0dc41bc8aa28f0f1e1c515478ba0463f2c12790ac8f13094c12c8faa8f0f0e0c1bf8a828efb0cd4428477588ca11a4785424984923b2a3b9c3dd00791dc67498e891c5a3124736476b8e421cc432647678e3634d23b0c35706b20c4c1c9475d8ac210823acc35719da0d623abc4d108691d2616283908b4f09542d347459f6639123a0c38306fa2bc239dc3df057219640f4922c8e7347f454f4733a7a24eb2393c72718d11cb6055802e8e4f118c891471fa06a3a4412a90da8e2f428c781847521391c565388a7706ea29f2389c4d3065d1c461b38a6e8e1f01ec1f7470b855e07a419647078cb20d62378c5fb05711afe59986bf16a91bbe2db855d0c211bb63a0873717cd198e2c3858b273e3ffa04dc3dd00a6026c33146db826600ba360c7230d811b3e2288f2a8d97045425c46c18bf6196235ed31d09bd1ace2e182b88d630abc95b464f803a193a356c2af23891aae2ae82408d4f08040db46a38cb2014a350cfd51f7e0bf47a0469b95962d0453f8b5925c22d5234cc20707220d2401e4681812e075a08ec11d005d19de2f586638d9a0ae2330c1f913e119761f08415233d196635386a50571195625086548beb17d4029465589462912327c025029d18de08a84de8c5b07a48974629955e04aa004c6af0af60022310c75f1e59187635484e08c3700643a583c90dfd18662df8db08c2f14d40e58dea8c23091c1f782c5007917e60ed85e983a606e22f3c1b1035600f22f2ce530725174e0a7803c8ba342941888f6e8b8f1a2c19745b98dee0aba2d7c5e30721169e03085ab1081167e1848fe28b3303dc078803c80df01a40374589815a00f22bac17f0a2115ce972930e8ae30e8c148456f83d20b8a1d4c3a904f515b60c0856b82fa00ba2b3c14b023915960758e9288fb36cc23e8f428927110436787130925071e16981c68abf021c158455d80ea01c401e455183b6466489386270921153e24d89f48a9300e40cc914e8a8f161c91540a385fa028a2a2c81d238205022a1c1a70079150658393448a7b03948a6453b815600f229cc6bf077e2ab2298c203243d146e188927c8a27112c22485f50a2112ae01e83ef09f5004600884aa89fb004494844e58022139220ac011082913ee0088cac81bb004406e44ef8022333a270c0110bd112d60088cf0890300443da4401802218b219fc0110b3d0b260088cda855f0044331420f80221a02105c011238507a6008926a83cf00449624115802204520ebc011067d0576008929282af00448b2415580220aba087c01123b902e600882c8813700448bb40978022043a029c0110e6500f60f4801180a611a427e801109de380c01e4011812e004202dc5530d05004602984e100b6004423484510172319c04d807f0e59026e029845108ce02e46ed824f0516026a05cc05308d2119c8a3933918f9016e029804100b6025c270857d0819016e3f9883f00b5026e029845108ce15042a18cef1bee337202dc0530022150c04d843309c2016c2be85ce813b0e042b9409788660042029c20f00a5017e0cb80b880a7014c6cc805f08ae317a02fc28d00a6144c6cc4053a28e4ce46d7846f18bd004602984ef007a017c04e805300be301c27e8c4702ae13842148cd900c6153c64283fb00622fbc00884ef007a079c0eb8543099a12ec67a8ce30b0e13ec0a08103244a4ec43f887fb0fee210c0aa88070f02212c6608d33096a453c9dc85f902d61af439b8cdd01f6025c24080eb11561d4a0abc54f190a102c018815680bf100402f820f0a9e327202fc51b006a082c27e801109de00f42a085430a6237dc1078c5f1b320ffc04b84cd097636d46cf8589020614e4270805f02b914e62a185411bee36641ff8011085236440318d188a6314c41078c5e8a6311bc1078dae8a3713bc01e851b0996306a28dc4fd17fe117423a8c25228e30d20abc01109de00f42a08cd30afa133425d87ef19ea338c3fd87f709f6040c3c0884b0d06055c09544fd89fa4ce4277803d09963664233828d1bb5144e22a8dae89fb115422884ef007a132c1468dae898b1e6c41f8ce4895b0a84148444f8ab6176221cc03524cd1006008927c83bf00d4126916680a7014c27784bb007905662c3853a80a7077c0298d6509de00f42a080110a92077c0298d6f0caa132c6ad8587099e) (ReplayFast.packedGroup 6 0xcb407783650a5a14cc1a2834705a61c642e18449030e081c01e82b9054617ea1c2c2c1072200648fd83850c4e09d432c44458ea21df42d080ef885602bc16092c107220ba444380191cb60cb41a382d706ca170c02982b9117617dc07784448d670d9415882750cb21aca077c1c903a603ba3bec42b015e0b04960839105d2221c00c828d0502328c313832d1cb60d1c16b877d0ea21384307859708891df6306872d800e0d942e14627913a221c00c804723f60c54162855b810e497a0b2c60b02ca19321b4cce7005d060622b9100815f02bc1c9410b8942125c5c040af81f203cc085808d01160064482802f08560d6c1c8872d065a02bc08f80f3091a0afc03e83688217042c07a829082170234045801901f203d408583ef26e1042e046808b003203cc07c8393120a00bc1748391066203d415f842b085e10cc0c0848d0962189c221877d236622e42ed803d26ca15dc2ad83450972042c4788902830310bc046808b003203cc07c8393120a00bc1c882bf06b601f40c08907065a0d141a3887b032a46820c0c08d0116006407980f907260e4415f807d0ea2231415a924712120cb41a3818109c218c2484c35b120f047c1b4421795c64d249a282168c2b3b0422b8f7e86d30da45dd933d0e8e2f52309c6150c262b3a26dc08d000a136c1cd4905812e044c19648f1a6921284571447d99e611f2448c89111e20cd2481cecd066f11a47eb410ba4fa042c571883926a600ec11287990f3e1efc425890320fe0cdc8764903849e172c80b92fd2081042e862906d219a4f7c789810b00762d8a480c33524fa224448088f11071240686184571e2523f647e8f2303363b0a47fd39b15e123f60ce81971f1923ee16b938c91f34864236935291ef119493e84691da50da65dd83690cbd23d637b86f30d4506061a28113068e00f401784e10302014a222c44511e70cd493e889111e34d4c127845721cd23be10a8e5b11da4e3400348ed98e21d4427042679776099c32f472d868a044c396803c8cb70b4c32d87588d9b076436648eb8ab6131a474c54f094e2aa2077c1db01de1392473c72b0d8123962ab9222918f28ac4638a2b162e0dbc53848e385ca495419f4851808248a2089c11310a122fe1b58b9e8c47188c2e1488f913a223c0bd92ae82db2c640b68b20805b44a401688bf08b23c22463c383118d0be67ba8fd105f241a2470c5f5088d1dce08b81130ee60b8246fc5f508990d7e1af8a9286c303fc1b08b2c91b7303437d8ca88c330f6c0368619248e3574462881f8e9a207a46cd255055d17d62f885f491af283c59184a7164123562f68c710b2a1d3434386f3073a1a8a45dd3051175234e1ce84b091a32c8c24b8b1c919f32a4638416d964a05b455e48cd9832128c2508a18834334949d58a250936289a084c1a10afe04223c3cb8b092a2e0a38ac7870e2a232646488cb87024902464ccb9167d153e4fb854f13e5231e1b68a80918b155c60548c388de115479548c198a611d46b548bfa2523c1245ec65909691a8e1ef86a29177208402948b98bb64e12452c6070cb206562ed84b4828f051c53d88a51679051e0ca8146916f2ad41b58b9a916b3234622930e91671244458c72b0e4a19c41ce444f8ac6113a457c3b91665085e24d8ae88237085c08d931d04ee00ba456c1d5036922ae1df8bb091532be4504849d161111166918b451a46111461448a7873a1242452c38116ad228e16983af11431c8c3ac489f8cb20f323c9c5690f25227600b91e09137226c18582f31ed1226e83982f91f0922668fd838487670d0c0f483b28b9b201c6d0457d8afa173420646ed85a60eb21c2c887008e023c1e6838519fd1b360e881b480bf0c2c02f443984b610e226bc2f709ad001600c80048a8b01042a242d98d9a0b62249c73f0dd90ec6313849283df19b41d8407780ee07ba087c22d021d225e2df8052912b0f6c9f941ff83fe310a1cdc0190735224e2478d0c912340e422b8ee0911f06c40d584e48767182400c83b30676170a446c391110e006402491e70e921d823f1d2c90fc6149c292837d1595222e1c18a3e91130c2c1868f78910f00548a5488388ce114485a48539106214a435cde324b11bc600c86f090d321a443583c3078a2b62442c30d05ee3f12406cda1101a0cda43ac35523020b1239cc73910e9174e2e9869a8f2b11b42328f128d9f149c292849515f5114e22986ce8ba71e3c3ca8ca50ba51e563c787949107119423590ae90f30e04560487786fe0df455547398e720df41c18bc290eb2cec5a9838114f121c66308fca90d72de41e38aec90d32c345e283c1171d14fe39b853e909f0d441ab82190cb10f368c083cc8feb1fd430047758eea213c2368f0490c7116c859485da146119c84e4853a176119c8554851822e00f216cc2d907590e6600c8398908313541944839908220e2427c7752155212678584572165120e424848316f20eec5d1448389060f045b9484995da120c5704841a73a0f141db8b3690732b2c5d08ac0873f2cac5aa8b2116a60e7c59948358e7a48f443646bd871a1c2a31bc6bd065905be0b78b70819b03345d4417f82fe00bc29a86368de30cec37848339066387422d8e22906711d422e8ea2905f02ac13d482984464e723f1c5250a4e2bca367c7e315121b3a0b6c3bf02d9209e3a587028abb)) (q (ReplayFast.packedGroup 6 0x31ac438857f08b220dc1104361857a0afc1b088150e71059600c874b02c91b063da90c7182e436222cc79b107e173c2d5902308d23b721b9c6c106e6116454f437386f60dcc5e14911899e1c12477c86f1b8a1c52431c35703b20d5c0e893708e770bdc1878f648d8328ac5bc8381150911661ba8ab4837f06fc488847110c50ec639185c2802304c40d38011005d06fe85790bb08b242d20bfc4c1097e0cbc0df4087857a191c21485d70c8a0afc1d880870e2a21bc39c817f05123cb42a88bd303a6453447f84a3111505fe00581390032249419781bd097e09fc05e80c3122600bc39186c124fe19bc8cd40878e76191c1d885d70baa192c322891d10ee0af449488ef1242214c42e8517124e4d14043817e924f2c6c59883bd1681248600c809b0e464b0a39dc647076221dc09c8921065d0ec62ea82b70bae191415f80190c960af4493886f0e761ce438a8647085224746e288150512032425d84cf099a14d419583b10586024c47f4815902a128c3e84927924e191c325891d10ee0af4414892984fe4f1a414c8ef10a621744148534924f191c1b0887785124f1a1b0c92510a5024e445836106fa1d041c18ba701262f2a1b0c49d10ed07ce0fe81f313d10d7e1b0835f118d20569ec8467234e2052492c4cf099a0cba491c0891a1124862668852923f2c74590849d141d14162948504923b00641e491e4923742b473e825b1f95246615b8d0c922f329c8ef49158d0e1a3415c4913818602f41e645398e2a1ce4339869110721f8c8f8869b158214e459848299bc620a2488d0ab08be42a2487c2c90189243600c82c723e9222e486837d111524364f8837f13f121de43b8a9c92172a3473f4909a13a11c4851490786524d2c197436186c2231a3fac12f0171160e2c187f5081924165a98b3b06ea2c82481c289065d23fe50a8b43142d23e669382209107220c7f890ae91df4f6423387fe8e2300641ee809b0e461bc40f483ac86cf0d9c3888aa5076e2a6a475c5f70da9238e087855c8563091c15848d59792427244cc8991c2d22e61258e5691333c3412d8eca8cbb47a432e81c8912712440719244911f083c15c488d8b2247fa43dc65906ad202631780e505611f464f58a1b0702284a3bec2c500f51d663ac8e1304ba094477347778fa242b2354c053082a1aa23accf0d1c2e095476e468583b60ac233fc36d151d152e342854b0cfd1b6e44991e88d9f04ec36d4363a5d22d2a1b0c36114fa0d8c539436186f60d82106c39d0419148e2918a4e8ba317447e446cb82260b921afc0ff06f20d7a2b3c0c908a62354651455b91ee23e21dfc4a50942289a1d9c3db0a6206d447181db0aa212321a0c3bb078e2eda19dcba527bd099e1ce848a842f31c4462868b0c39084e29a86cb09bd04562ad8114827f20e4571833b0b9604fa0c1d3a907e24cf45f2417f96e60ee45c74115885e04520b8c469219504fe47f8ba7077e2f2a08ac04b076603e41c9831f05120e4421580f302e20a2c1ad81150bb6124409f802502960d042248f2c827f0a2c382852d0116084c024802f01e6176c248828b01f20a24002925d01f203cc15f807d1e5a02b49f3803d0dfe04fc39a8bbb07e21f9c3c281630cbd04560258049076603e41c9831f0512022c0028313072203cc13e81710516084c1ad8183005e04540bf8566830703e4079808b000a0afc03e93650eb2060c43d80b1027e110c13393490d9e085a3acc53501910ece025827d00920a2c8f3808f00d601a41c88393111a0c4c92f83b305811ace96082c08097012c2adc3df0721136e98d84cd08a50e1626784d3019108d614b88eb2635021e1da83c3268a2eca025c087009610bc140827f0709012e043823507260c5c5878391057e0d6c0258291008a023c67f83b388661d9a025c2e9057e221c00c8595051a182c302865919fe023c02584cd037a114c226818507661ed493e84458f2a431a1d9d349094629044ff93450a4e283219dc83915c6172c9cd4235846a021c19d828101ea10bc1c2c4cd01910cee11a80f5052210bc0438595046a03d407c808b09b60e4c18b8391011a0cec2f686910c1d0cee15a801901e603d43de833b06b24b7c2f18723000e13341d688f127410cee2ca91b3248e158447a860e846b021c00c8887113a0b041c98317046a0e44022807f04fe1d242ad4235885e10cc043842b058200641c98391046a0a8c150868b0d261aca11ac393062e2c3c1c882910b2a13343458365046a0ac40f092df067320242294235869608f447740ed853a128c0764087810e0e4a064c235067102be2528bd0810f10cc0438391015e221c00c835b070a1d9c3f68899076647d4222804500fe0b143ac85e3085e221c02280c5011e49fc059801900fa168419d888f0c9a139439a81eb01920a7614e84a3092a28e214ecbb9147503261f887eb0eee0324076862713ea0a7452540ed892a4d142928a48819303b40648b648c4f29641dc8a32888b10bc1c88767113211147964339867243c42378f228bf719345cb9304888b0a4419682d308790ece15b8086870b021c057842b0c92190c1c880190c0a182432c889901df0ecc1964087886602bc1608391113a221c00c842b01de012c04782c5010e01b42f1840f0d6503be3be842b015e0b049608391113a221c00c85a1070a111447d87051cb6) (ReplayFast.packedGroup 6 0x1084243892e81db012c09e88c522b210d4145847b01ba1334267832d233a0a3475b8cc305020d6c3a883910662371c1a384e10c1e15dc076903302b903b600c80ed07d223c2076c2c110122eec07680af0c4d0376146804b027a23148ac84350f2611ec00c828b032a0ce406e4195886a0aec15988cd1a1a1e5a06eca3105d20e4406e848505824e8c6a488a30ab620e40ca4485856a24b206ec019048a343403c82a723d20d2472d82b50f5204cc09d820701ba00ba23dc04b027a0a2c14691cf07260acc23d447f890a10d223dc793043a4adc21a8d0d119a1e5c267894d077d0cde52c84a517cd057631b815d066d0f361e68358816b02d43d8444581be11ea200d02d049a3a2209ec13d0dee1bcc348804b00320e3c1ef893b126610d211ac4a115dd06563ca88f282bb08845e48799219240b49a08e88827b0574174819505660fd415d828d0096330c00c828b088a1bd4267832d127610d411a8401027a001a11ac4350c1a08d41468cc300320a2c20d800703d212144974445832a05741fa828d0096330c01480c708fe0d8c222415d832a0acc1fa82bb051a012c66186070c1a0064145835b071e19640ae85bd0c624f1425a45bd818e1c04222c81f27ce114a0aec0190c1a181c32c823506c614cc26784b522e610d4242815c86c7031c49c881f0836122c0d7c49101be0a5a0cac391051a012c0d7828b0c1a181c1c9801907d24e8c15a81950bfa229492e80190cb20ba41ad823506b20c5424d86c70e021cd41b185c517760fc43f4884d11ee16f430988fd088916f69a284a1092a149c57c43638ab64f5a11ad1ff104506be1c882c1051a0a2c025860d0c0e0e4c66180190cb206bc00c84cf096a23ec1b241af851a0a2c140860707262fec16080190b7a031c003823d1102114a0cac3930c0e1834025801905020a2c146839117f619640d782c1032a176c2de84b10836001a0d7c0190c1a181c32c828117f60a2c404893d047a16f400340c78e3a031a0aec23502ba30642508b5714f62f5c1b1415da06610244a4815d035d08d646b9033046a2b642508ada8ce31eec3c846379d9a2f24789423588122e9493e82348b7b1b0c01485bd11f618da2dec4c1062a19c224dd1a1065900a638d8028882b126c50144018b7a10542008c30929f483c6fb494da06610242348948835f11743a241a9835e06a401e46318dea12d420a863092970c2c1868f929293142c1878f56928f39bc80b824d1f85251672b824f1d310fa69d191951a9208041f4803c914b0f7c30688a4928709347314941976a38820cad195032924fe5518abb078a29b249ec22d050a065425a82a9058124ee10791589273006430682c70e010e9e01e83a70d9524d65d68e5891e71f0c457cfdd1792431a448cea71ce63a347328dd71d3d221683e905d21d6375c872428f8cb20a3a31fcb55115e2cea309cb090c2618fa30cc4b3171d159e0bd850e83df4d6c0f7450b9fda3a74126904087db22141f641ef84861aac0f7810e8233046428543b39c9e3ff412a8fb68677393c17b8e3c866b3d2c1878ffc846b0cec22e81971e8d0576185830d1d8e3d5c22e8f9a827b4954385404b827a0a2c025413d827a08d408a888700320a342668566827b08d408a83f3113a24a41ef828d08560cd409e815d099e15442294335886608d408a82b307ea221c494801905020a2c14683b31122001c30c852d0dea0a5c08783348c3310cc44e811509be24d430c84b8912310cc44385630d86491c380852d052e0cd619a88f311ad0cd64668335112211442348f15061a3cba1d9c433085608d408a82b307ea0fcc44e892905020a2c14688c5248e1e4c49a83b3126f11f41df43b3876632fc172493589be12e46f18b6d08fa156c46b49338d0e1bcc20a8006846b0a2c11a804b8576012a11ac38f022a0acc97a823505d20a2c1468433099e24b62ad88cc846b045415992f507ea0f6c443889d05160e3c1748281051a10cc496832d10d608d4497c8f3119924b63488216846b0a5c296823490d70cb426f886b0c6d08be5b08b37045e2e52495cb0d077a2b82442c8851ff20bcc84a47739152281c24f8af6895f17b425742e38ee60b8a494c3870229249e2e590ec877f0efc514492186fe29b2376c6d10dd906ae0d881ab09dd24768df8e9b08ee386a484c25704ba3fd2477cb19157a0edc58d48eb88ce1154861488b9212427a431c4cd120520de41b830905e23d9a41bcf8905de41da3f1c2c70dfd19e633c87e29053133c06447b58f6a355229dc0a70a752056088833e8fc73c4423490b08fa3222c3e847bda2564dc488f870e8f6b331c1798d308d8313340de468996760f0c5aa45fb9a8a430437290ba8a730e9447544599d66094c72f43cd83c21ef41138688873f3cb421e829086c311d474b43539426285c6688a1c815328b49c98a00812702a42264087810e0af41b0828b05120e7c4378715044e23bc39c82bf0ece059416680c91e5a0d4c1e68863099a0b0c29a82cf08861abc0498495168d0e7e1b0828b10ed0d8615e808706c21c541cf828d08b10e7e15e83610e2a021c9e382bd04fe38e43f6876710a6220c42e8517014a17ec3a5882912264b0c4939345073d0d860438e39057a00641b0828d0c0a1824305845910de1ce4477865910c6249429c88390fc61b0222cce390c66))) (q (q (ReplayFast.packedGroup 6 0x1654145828d0502006446d88cf0582181c37986f706ca1bdc37982c107c224ec0de86670cd247243429067055218bc4a7802d085e38e44a0416d80d613541df828b051a0a042fe86490c16190c32384cd06721ac40de889502d90d960038365021e1344440802c859724bc165830305fe3fe22a0c41b114d01ae0358647057a182c15b828b051a0a042fe87150fea05f4515936b25de02241f887e70fd61e14415881f037a1dd4217869b1bc615045c38b8f10d24b1a34dc715019a206c34d481f8a2e132c9d387bb150a2e1403e92428feb134c17047bb886a343404347b596322c941dc8b1a8f632c0c584477395da146457546efa59229a2342c6690f6a16e210bc22d050a23b41a782168cf34afc0be43d380320f4a313c5270c4d19de23588c281ff03fc46440e381c64a12155c071055519ae1ed881e8c3b08543774611842a184214cc2fd053117460be935f2235167e20e879083e707cc9d3441591521dcc253841489730d8c0ce819b1d7d105645484150ee50e7600a936886f304dc098802e82eb06e40ba817b09710d8e7b7909f03323c0a14bcb5316560dbc53c41f9894628f20f9c1f903e50156146828b052e1fd402a806b0e5a080c1c380b5090a1e4a158c5630d4a48b214bc29700d604e402a4297a76a01ae02a806b00961fd414684cb037901ae145806a817308b414280b880d70efc02a806b0f260ac488d931f052e231400c8281258619dc2cb828d05c3133c3ba4297856201ac02a82e1052e0acc38a429785021e4c4628297064a1c6c38c88c70f7648b2170c05500d61e4c158911b263e0a049618719064a1c52165cfdd060e4362158c17d077d0a5e515937b094a23da0bec17d12520a5c2cf8f42852f0c0c1808f4e82fb17444448fd5061e3d02035c05500d61fd4037406b85160efc035828d02fa01546d1871524ea446c98f866b07c2134c057862f096a1dd20bec05500df0a34242406b80aa368c160405585620a04146828b00aa4af41df806b0f260874037804b0fea0fd42cb847d0c1e4e140be82e080df2334057806f0b2e2f6c3d88483084e38e2037c8cd06f219e419b406b80aa0efc466828b05020ac415983db0e9a181c30688d707ee0d8c88d81cf03a21bd48ea893b00d6132c44c406b8032227447e82de80ab015446b879305620e1c46283f507b6012c2cb861d0c1d0156145828105620acc00c832f065204443428793043a02bc466806b0b2e01545ed839c80d7226419780470652044400c8887011e10ac037806b0f220a5c1658de3120d22664118e388d0b0a2c158892506c51556585852117c10ac614582b0895f475417342b18e5a0ac419784af0f26155488d80af05020b041f080e51266165c10386cb1bc6084a2aac72d05620cbc1df44af8e5a0ac4197871505020b041df80af0ba2202411a84831bc612bc8ea42b18e5a134c34282b1099e087448b8715246224f2158c2c10c1a0ac400c86070cb21a14396923105020efc88d88cd0aaa0b748ea800703b208f41ab4555a63e113c11a881a8563155415882c08aab1a143968793197a446c1df42b18d0a1cb42aa84cf018e0a041df911b197a24ac2b181db05611a16160872d0652134c34282d3126e133c10e828d12a21a6c4a688988d3720e434d878f213d254639c8147094e1f42342c72d09a621bc34284cf043a0a3449e894d8856252696080ae927b233444cc91b113211cc3d346858e5a134c30686850502133c0638329022204ec2af91fb226610d2342d1ff22e6113c48382710d0a475249cc271263d24de19482d70222006409d860d000e0d9411e82810abd24ce9c2931b0f51235646a8fc8925f447484f492d8a4e1464582492b997a4ac48ea879292530c1417f83071f1120de41b931691fb0b2c35148f796f60e0454348d78e5a012c265836380521d341ed8363015d189e2958626914b29044ff8a37076e2832450ce8b01d63c5a42cc41b0c56122a426c92907211cb6396875105020a2c0258597270a183c3c987f510b205f449b82e1909a0b8242cc72d0ea2012c2cb860f0fea0a2c196884d072105f62f583dd222e05f4426c3df068e1382396c72d058115962b28f1e8e5b0e4c00c87f50516012c2cb842d08461cb41c847f589a6012a3f4c5190a4e2b5a247c5f90189120e2478d0d09050e76222839d0f511cb630386591cb623ec39642ab855609023ddd2c3263d1ec600c87932636099c0574337866e12842518a5c8f23111424847359ef60c44866470187ba0b7a32ac445080a1232329c6f7126518de16988a1075918c61d28814802306b400846278a422f8a039c07301cd17a624885510bd10f4e1e9844c8c27106c21a434186822c441de8ae48b7b24ac1dd938684d30e5c13445778c5e1a8a01bc0370082389a2adc0bd018600ba2a7c22d050a1fd2241c48d0916038c9df40af8caa02ba11ac2350905121629981bc88f7194c42c444d83b6074c0da43e99bc62d6c2264339a3924ada111c345068e0e9c118803c82df05bc18681959d66093482a416f861a057612d824f1cbd04f61278e28819b04f45668223019904f6111816f159903b62a78aa7093e2aca057c0af1486125c52240dd9bc623c2025c04b027a23148ac84350f2611ec174828105160a3466180dd099a133c196919d01da0fcc15d8387016a14d4263801f0226) (ReplayFast.packedGroup 6 0x1ac60ee88ac8d530adc92246639f9a116c7e9464f9296198a320c74b0c99180e2c288f88b7346e43278f8d08be3e2a1f8c0190f790b8e985936107e104d609a80588447088c17143598e96163c37986030c8216e4447409b857e026a0f3c1e706b118a632b81010c511a9664d903e896b1dd49fa84b48cbf0afc32f837d177509be2f0826e8d370aec08a469799ae379c632468981ea0a2c9e346858e3a207217ec035265d039e17e8c2080d301a407346758696090a22ecb3d268a2d420ddc45d207d03be23a80ee835313ac406412f840206ec09781350351199e26984348cc71cd47eb464984021922330c4cb086919266a481b48aab24b42aa43b18f622c0c1d843598d960d6229cc1e90a72014a1ccc1971e4d05c69bc817083530e640d445f783b64c9c92543a99066192212bc333164d08c612c82571d3102ae05582310bee0ea22bec3470af9189e8838f3108ee442230cc6632349057e235815e8afb03642be406b80d61e9a2fec2fd21b915f693087b68ad74cd458445218e361c8c989926c89d3087c27490f70b0243d2274c5790af643e216cd11705b1107e390929c86770cec179830d1cf1085e10b841e8937092c81e4499803a1d72243c72718a9110e2c3875a887b10f47928f3908e23cca21ec43d21ea11cc886443d88ee11d487743f187e24c2a210c57f0af615e47ff441f95ba149c5c7410b82161e1a1cfc7e9073d0b6616c82b887e33fd4125904c879b2d6c06643b18a422f7a1cfc56b0a422e1a1b3c5270a322bf2143c5270ee507f63c2881324863fbc2744089811207f20e5c089039607d451d421396a217fc5aa409b813607ae15e8392839702240fe8a9e823304640c3850709bd039640c80e48357119c71141718dfe0ec43f140ef8c4e3c6a072c1711e39026e01680ef085217542eb80e5013609fc322864b057a0e440e587110355072e05983df0032029433386bd065a0ae41a385f48357243432285c5057a0e441ef835b0032239c245820b039606ac18a849b0a2e291c14e936b01124d141f887e710c21adc0f5869d0932292a0f5d145179906ae19684cf027205b400d413ba0c20254793409b81ca03bc2eb85d5057a0e4401680190522026c35291ef1e59026e322864b013604ea072c27d0626089c07785d717e60a242ea890d0c8a192c21485c5057a21341c882b7005a00640d5821301ca1a5c39183ad005a0d6c00c80c903d645343c881db104907ae1439199036a07ac523829d26d6341a143c16d0c3103962eb85d507be0394410820a8427239c1e641ab8bae17541c883df005a0d2c8c780e5003a22ec79640ef805a0af4426839107be1084077831506860b5c16a82d3073e09fc1a285a1056e18cc3f6843502ca0a1c0d588ff014a006493f85fd090e00bc15c84410186081c10941ab81660e441ef802d06b61bc42fe841f06ce06ac91f849a850f40cc74182870bc2119c9de850b1eae1db48b093fe827710f479640ef88420af442682e9005a0064221827f065a133c2608139027607045c8870526522d6c3e484db11e603bc41c4443805a20a4210832c88773a0c237840888430a2413e8313044e08a48d682bd07222134174802d00321d9c21a816512321d841e68749029a1b3401687ed075a10d41c883310c66032425d853509d6110c21085a311fe0b3c166843b0cc2095402a902c88771a6c02085470d1215f43f886750f7e201c051843b0d091a6e34d82551c6a11d4707469b9eba11d475c4689843e1a242a346598cb24322344c7f10fee1efc42580a327721a166f7908e81cb49fc8a680e503c249143b0466782722e42330ce9b1cde3a2426b8e628cb343dc83f905f09ae43d2327c47108b63e5a324ce9b1d2a118c70d41fd83fa19822b7c7010add190e7aa82fd202918be17b830f1ea1144e289850e8c4f386412a8ede893b2bec586849d1419186614e8923148d05d60ba84de8c2717ac35444b389661862304c49909462e02302ca070a4a28322fec5d50c25174e211848c8ad71fa456c411d87de0472259c4b30a322e22276c689164104c63c781311595136e3138b07161a147c58043ab87562d6c2b543679072174a1b2c243270246f444b40a784f620bc053864e86730d746aa42178a4a14ac56c41318a4e2d5205cc131017104ce7168f8504b63d0a077c7c3112201561b38081114900b601680ef057a012c268805481df00b4145828d050200641c8839301de165434884cd09a2012c15b86050c8e196410b40ef805a0e4c1c883df05160a3414080190e5a192430482b70c16181432186470cb204cc10b84d301dd085e1c98a31022a10d4686821705a60fa41e642178f2e085a099c0190d460ba41ef84cf0996396c6e3870b0daa14bc276890081df108c077402d82660af402a84d1051a00b409982bd00aa1a442ca84da826704cc268828d026613343ba873909461f4210bc8390f2a22ba099c2170c8e190c30282b70c1200b4145828d065e134c1978133027600643dd888723f610ac44f879110de112c11c4217805a0a2c14080550d220b0426a8751064e085c40480ae82db4d2425188a480d7242475582591c9100b60358595003200b41ed82bd119e0fdc0e986530d0e006445380ae805b01ac0b684d505160a341408715005a182c2669399067206f40669066805b1c54035816d09aa)) (q (ReplayFast.packedGroup 6 0x22c06380190c0e163400282bf05160a0488a844f085202b443d8d490962475433c8907021502b600293a2813b250c802408d8b0e1a0a045c08d0b1a022c15f91fe811b022c00c86f90dea0014303860d0cc247a468685772265022e37c808b0dea0a3400282bf198624ec330408b81164f7426784290df2022c0658005057e0a2c71c817d163e29c45908b23013a2c6a045c2bf0846012a002c69b0009017e1cc8f90801f07a41114005885e00141dc80f5001e10ac783400f800a0ee4234842b214d00161b4828b015a03541dc80f5086603a40028edd20523e9c809857f00760a048109001001e0e5c04a85ef00be40942648f52801f11a4811400586d20a2c05680d5077203d4045808d086601f400282491d963bd415f82bb050200647818eed07560e5c1798b3514ea2cc458c814503ee003c19387e7023e4ae2002c41306d20a2c05683b90866001483480f91f7d00161b4828108260da414583b9086600147dc80f920b10016209836905160ee4219800521423f2407cc121021100161b4828b01aa0ee42198397000a10bc234878a800b006405681c30116023415a82bb07562c4c1ec800481e7025401c8101032e210c6e14005877203d403e82bf166a2c4c53a8b31052a05140fb800f0fce1fac3c281cd02b6063c08f8005157d02b6215843301ea0ee406a83690516086407c80f30116023415f843904923b2c7838c531dba044c017842f0eea08e478285ed015a303478881610f4a16b4198815688730da41dc80d5051610e42348497085e408c7e581098076093c0844439877203d42198438892f0ee407a8433024210e62178c6a824303d41dc828b093e11a406a8439049e048221cc42f204504861dc846908720a2c03e85ab024220143aa87630f4620f42d6869f077203d424b85c911ba127e2178870892f0afc53d85cf057615ec59e81f71921048615f8bcf22de125c53d82bb02422cf221cc42f214d0da61dc80f506d10f36271817c86d310bc9e340d5893e03d404580f9236603cc15a8d0d0922491c2df85630ac2155c97a82bb25ee08541dc808d09564ff4148836910ea0354002843920ce1c9c47a83cc88730afc0854369842a044c21c83690d9512ae21780f901ea0ad497a808d011603cc97b83b9095610e411c44ab87721a244208326893f03d415a80f301160a048d98d0d092210bc3104439842a044c1a68589005d105e2b691d487730aec16bc2bf0563051c250873884db0b5c15841df8cbe4f5a087c7230e36043c33a41af8e360d1c2b740ff83a2078405d80fa819f06bc6fb4091948e0a741bf88fe80cf0ba45b640018eba3f1c048901f04da42640008e7900c2019c780806981d60342033c75d1f8e09b484c8091203e093c2d580011cf20a3427a909b0f3620fc5b5402380c215fc4c585ab049e033c0ef84390f321e6c3d2883f256a173c6b4869f0c7a3022000c75d1f8e008c01d8f0100020a3484d40018eba3f1c011803b1e0200fc7b680432106000403380190122407c13690990b56093c2bf8d510c76173c41e87550f4a44f41498427210e4d6420b908908f202940f180690aa206b434040238122407c13690990b561d747e3824f0afe03fc011909a81ff03fc234842f2105019e048901f04da42642d5875d1f8e093c2bf83b9210e019c255849f105a1e643cd8755107e105c24b85ce893f127c3ae8fc7007603d478044ab893e09b484c83b9210e024480f875d1f8e093c07a8f0117e2426c3a5911a87730ee425590828773127c07a83b88957109c24fc75d1f8e03a4048901f04da426473c806101a109b624f80e904da12ac3ae8fc70122407c2198e790b16373a255c4d32105127e13684ab093e420a255c4d304d9127e232845108d2425484481c51e010ee62348f0084db1d8428440ff851a3c02048c0ff056a00b484d84ab1cf21d747e380350b0a02443d68799044a11f4233908309b211ac84a40918772426407f82b7056a00b484d846f1e020a8482b85e1052635443e6826d2112024424f8761111a420a24fc04d038206b40d3861c877303fc15a849f095639e407f82a120ae0a4c3ae8fc709ea1e643d682b30772096c2f0826b072a41dc194911b0f6a1cd447743b98eba3f1c2558e7904b600d407f82a120ae0a4c15b82b5056613d4396879921361eb42f0826b20ee18ec59e83b90c0512ae07f82b50eb6127e016909a81ff12ac84c84c5093e39e43c3875d1f8e1d2c835832922360964538802d057603fa24fc4c5095642643ae8fc70ee613d43cc875515aa127c63747878c76426a262c4ab21321d747e384c51cf21db43b9cd0d210d131625590990eba3f1c3b9906b04b215fc03f8d0d1e02421c26288dc8ee712ac84c875d1f8e3434843876d1cf21d2c84d875b80fe1d6a3b6c57f04b6131427a47618eba3f1c23e927c895712ac780828d2136119c284c42d210512ae2db846f0a12426a06ac4ab09f6076406a475d8516426c144875b88de3c023a5c69b00590f1e3a583c7078a2c6a3a5cabd07862b0239dc711073601bc29988528e6b0e6c9f24727906e1cec98c8f788e231b546d187148e03244c8958356813b027451546d58a660e6c09640058402023404580048d7b22649eb439b805a0304299839a80df134c03784d127c917a62f4918c89ff09fc27f46b78e36267230ec2a70c39) (q (ReplayFast.packedGroup 6 0x4a637185810986040c2358e1e824f01040a04125872e147a051c09902320c841448e250146130c23a8e9c8147389423b8eae8133105c02d810102320c4c19082e90316049475480991c4a00e40cb8495025639ac3bc88071b4211d42758e9d191a132c75284611d5d026608c8321186e30ec20b805b02020ba41ad80a305a21f1c4079303024e040416887c10f5e1f143bf85e11a2609bc094812b18b602640f681728147016c08c83210145049e1418e6a824b016c20b82e90b021b8c081828900b6135c08c827d1c29040e01c81970c51028e141821880b7016c216810301460c4c14481668207119c05140d38a023232051c28b06260d6c17484170642000402d85c520ea046473b8033085a4204214908500c6034c84981630066161c20687fb0f02453c05140d38b0e10343fd87df0fe21d54372819b024a2eac0a08127079e153432887430d72106202dc3210626105c08c8103051600040a1805b08d641c202dc3210626105c08c810305160ba4000814300b6034c25e816121162a341448efc82c30c4c1908001082e0a2c08c810308d6050a069c46b20f9016e02d84712121016e0208581081a1fdc42580d302c2016a069c04101a5050e84b90751cee424c2bd8033024a423c25e84652101040e189828b0206050c265908082870c4c19080010206132c25d907b082e41b454682891df1040e20b831306420a2c10f82e90286040c428846702c70a2426c414386260c84000841700820a2c17484bb211a423c83780d38dc618ec0a085530b05016e31d805a814712ec847408d8cae023436c92fd0e6e1efc051869f02b2050c2a281ed01ce05a422f83fb00ba3a3c069816307421e0c2648bae80bb15140ac81ed0f7e039c0b480a30cae0404108804107f6034c1d085e11062017424f85a50319017602e80990ea5034e34f83d702860404108804107f61f543eb87d30f9621840e6883b26fe358406985a50c6a177414d861e8a3f1f6c07345098f7e039a02dc05b0b0506660cc819b032e3cd20cccf1d0332435a24dc49b21b1136683a81971dfd13262d292f0898b435488786e3221912e632b922e89572f1c16041b5840606d224fc67d10ce358224dc19b032e3cda24bc1970072040432b83971ac604aa24ac1010072065c98a87b30255117e2c381010cae49da08cc04906260c8418f842b022a0f6c13e82bd05760fcc217808f110e227427e811908ab038c05741198aa209a408c4443800a023a21cce931d1215147364141888605021f4c57b07d1105e144831f082e0a2c1898321087209f42658f871ed63d841cb8ec500d23e7438281bd0dca06742308ae704d23e6221cc41705160c7c762831f0516105c2348f9087d31b941f44417863e11bc144832100d2105c1898ebd09ae09f475d44218f5a1efc32b8c26882f0a2418f846f1d810fe62348ec087d7026c2ec43e98d06485c3f743d99c6a39dc75a85451d350f461a486aa878f343492284348773030432443a785720b1c27087028733212c43e436988aa0da21b7c36f06d2117c7fa845f08c60a24799436f86d2118c22d84cb1fd20a2479242df83b207440f08113068a475416f4369990211ac26590fe833f067c316408b8032105a010c6fb0115004e010801284731ca411c41af8e5606ba038c0710edd072e1ad8710811302240e54363835a056c2a14339926a40ca0c1d17903050bf602286548023013400840138026167a134d11707d108e633683a6844315ac250849515f107d6233846508a244020d8c3c716822c941e08aca82a712e41b18f0b032e3dca056c3eb0159025624d8fe880d302547d18069044102560348f93051a11a47634069885a01a203cd17d07f101a6034842f1c6d01a67d080951e9e01e476381b11f4601a427a879b107e1e843b487990eaa15fc12e80311a82108c7ca409583620a2c7d1406982a63de4034857f050213d47c48f630f3202543d6823903ea3e5211ccd0d233a0a4c1348000836308e403ccfa100f20a3431d8fa280f33e8419c8f9505fa014465b828d05123e8c7a780690b8201e422a846b1f363e7c05281e303623434153861085fb0a2415a82fc86733e843b682891e9d0bf67a78d0d00d10a5615f802c84cb0af408a423988de3b1a110c4671f2507d612d8063006a0bf4110916b16d21db40fa87990e7e4d1ca02415385163d3a068c57f006a095403080d104724d42034cf5f00c2054c0348ec682a73d7c12a85ab051a3e8c0a98b6a84731e6c2528c2e846703ac2d342238a52148a10cc3971cd507a643c8ac8831f063c53f8b2f06de2d620c7c18f117e2aea0c7c38306da2a520b0d0750dc241c20adc4cf02c2134c001815b09aa1ca41ee872107b63474060828d0dfa20e42338d8482c3134c0ad82850166347414480f5183a0a341268c3308d630b20adc1610c661354394872101660a2414686ff09a6000c0418c1d03d24c34174921d0f3a211c0c78e051b06056c9ff8e00831f0a14127818e83d30f741ef83db04ca19e419487b50671063e21082850b564cea0b0c285045a0f7c1ed843309a60e44043415b9a2a38020abc005005905162fd90a5213e1b848514121a68a2c82084cb8b057e289a07cc5190a3e2d5206ac7890f15032e0658e3f1fa23f2c1e88fa6819708cc5e48e7d10fe408a056c28d057e02b4216804a815b) (ReplayFast.packedGroup 6 0xee01884671f0d00c60188f8505163d0c02f8e2d09ea1e843fc80610b2e000c0188f8505163d0c02f8e2d09ea1e6c41f87a10ed21e643aa81330afe0a34760803b00323504236861501a23df47c185ed1eaa44cc1228919117a4c6a030c7ef1ef5017e02f842f1ef5017e14683f8806300c41468ec0806310b42348f7a80470bfc17583011e7d0026018863b0465000e001842d00120a24011805f180a0a14674825502b60f741ed828d199601f43b588390772347202fc00900060a14116873103ca0f6c07a8431051a1dac27f4023800610b4990805f0012018403e806305d2086c0ad8003050a0f740ea81dd07b6240c40883270ce62b4c41c82c3192e360c0118c1080bf01843b5805e80c701843b58009050a08b439881e507b601f403180f509fd01f600187290e424c4420f4063801201843b5821b07be0f6c98688111a3a0d7406081b11aa901861468009801201f4661800900fa465400187310e4200b4216864c80bf001468e400980061cc43908009084a109c66f80030012109c8ca802c8013000c39881e50922002402f8bfc80130794398849100061c8422b800900c210b466f8003266237da030c1e50e621244001805f800a10c402f802d0ed5017e00280ae80130794398849100061c8461180050862055c32680ae8007000c0048a8b00be012e14a804a80bf0a342348c528013017c001800900c238040318289269d018e0018e0108ea1ee2030c00900be000c1ee83e100c2018c3dc406187be0f6c600808300c20e2a041c27d0512020c13e8289118211d46c28d291a9a0e5c14283dd07be094c12b4083850a0f741ef8c57189e312c6298333072e094c59340638166018c148400980be000c14280090106026460e838d0086021204cc7210e521bfc14283dd07be0f84144827d18ae313c63c8c7f18961b8c1cb822e810b056c62b8c75189e31e463f8291061a16ac32b826307fe33f2004c00307ba0f84059800900c74c3c34b40098006002423a8085151635aa004c00300be11d405982910e421ca437f828507ba0f6c7008e091866361412a88390d622fb46a6800910b6230202fd32100be0a1411683e107b6018c160808d8866021a042c3db0229018e219919480bf02cc0ad828907190176006805680b706647c38ec5033a3e7201cc4cd07c900ce08a83f309f90036030842d00ba00cc042800d05160c7c144805e806702140068061051600cc04c808c8067018421682890072018c1fe8085001a105c019805b0202084414582e9187209f409d408d8852438a042c08d00ba105c01c803300b60ba42c39278801b016c046865700ba105c17486e30132049c02d805d082e02340308593010a18cc006828904fa11bc778400d8b020e5c2f080e70f821ebc137800d0bb2168c14c4085811a017402d82e9010a178421080a2810b0ba420b805b011a017437186570132049c0424099885a0182042c27d05d2105c02d805d011a160414480d31de10186144805b011a195c02e8417007200cc080821105160c84174809909d203940798197020643d424b812b20c21de43aa806121c60ff403185a918de30e44188479087e1d7c8744061882e01740cb803900660ba402d810102561dec3b2808d09720cc41459133207e03ac03082550109040e079819702022142079c6570066040479c8f2707d22144206812703221fc436f88730a11039602e808d0dc60a2c190809909d2016c32b841705d209f4069812709ae3bc2069c6e30205028e42293fe8133023402e8417007200cc02d82e90132160437184d70c52040c0cd84cb04fa3bca04cc08d00ba105c01c803300b604041458321063e0ba426584bd0e0a06640de812b0ef2201c04c86e509b618a4275857b2292189a04cc05d00b6105c046803900660ba4080828b0996066409587790f7e039c1cb827d20c5023602e8417007200cc02d810105160c84174808d05123cec0cb80a301a6026426584bd0e0a4444885812b09b61de427585cc81333cec0cb809921f1034e20b805d06420a2c04682891e7600e402d842d085243e487e83fb00c609f483280eb01e5028e145832105120c7c0de84cb059d02662748850811b0a24046828b06420b3a046c32109960a24237846b1e6d0176046805d06420a2c86f846721990236145832100ba437c265846b21b10176046805d051602cc072408d80ba0a2c04684cb08da435a046c46f00bb0a2c02e82891e39017602e84cb051211ac78c405d80b6105c01c82e9236e070c2c08657006605042a393b10dba1b643f8805d0fe500e602d81190516105c19080391d6a3a4404680991cd20e5c07387c50ff2151c2658e9a81330234145811900723a4420b831306420c7c1418e23032e132c1ec408d8516046401c8e9106423ad420b8ead03361b94046828308da388a046c28b02323a441908eb500b6105c17481251cd100e602d8119082e0c8418f82e901323a4c2c0808d1d1a1b841448e191c6200e4314408d89960c8408c80991d26160402d86571826084420b8313063e0ba41ad8e8908721dc41fd854702b2049c3f887fb0fee1fcc0f686dd100e1e04425808d0b8a164c8a193031d16028c73085e11062168c1f540a382323a242388e8d05160a0c069409980b6046420b82e90132028c32b85810dc6049c14481290206386a069c0d30751))))) (q (q (q (ReplayFast.packedGroup 6 0x3c2c85c8e810012409a03dc0f904962d3a037c0a9085e132c03784d31a9501be265805101e20064066828901521344211806f09a60b7c03d83ef0372080c1c88393055a156a037c4cb019a0a2405484d109a6179410183f51bfe01bc15980a281e3030405440a383ba0e1c1a180a2819b10bc268828909a605f4197805109960b7c07880a9085a108c06683bf229a01bc259806b123d03c61448423057e03d4066815109a2134c14240a9851203c4269842f09a202a2078c0f701ea03c207bc051018a027c0509329194e078c26884d3065e01842e980af057a0adc0ac824881e3108c028842d09a2199c07b80f100320cbc0308113067a0aec05d85e50efa0e42054c05109960b7c05180a902fa473c02881e30ba60e3c0578345057a0912054c05109960b7c06684230216078c14685d30e0a02bc15e86090151042e15f81510215028e02884cb084610b433382df0032103c25e80cd08fa22cc8cd80a305c60e7c03582d085c7132c211842d0cce352c05180cd097a0064207805105be22cc8cd827f05c60d5414688e685c711f41af828d00de0514259806b1649028e06684bd0032108c2078051099610b433382df1166028c028866705c617941c7834905d6473c0eb42eb88fa030415e83be85c7014433382df00320b8c6a5870f03710b8e8cd866708fa0e7c72c82d185a20afc46842df81e2027c24740cd89960332168c8ff1a56233210bc3f50ea10486197806102260d1417340cd89a610b40288423051a09fc14480191bc60b4407880f7018202ec15d84d10e0a03341c987490bca0e442be8060819b05f41978217019a1c543e1812085a3006402882d105be4ca425e87c885bf0b4425e856685a3006421180a503c615442fc8423097a103c25b88a70a250b3e185830d00d10b261578c8c858711ac72c42afa5ca4c3c2fb850e855b329c16a8c9e85372adc5ee8d9b17d107760b4817b03b90a663428640850b05f4197810a85070a6475f828d050a3dc47bb846b05050a661428f71099611b47b9428588d23afc14684671eed0a0e2658f7284df1bdc029426388fa133c1f64257873649b2129c4cd013504860908b1a849f07ec8a9424b8a4a2d32124c0190ab6053c122c20703ad08ce3318fca806b00d4717422389ee088c529851d14b1042630285270a562962054c2bf0c6628ac4f680a91446042497089fc845f2c842508b2283ab009416d827a819738e40654159868a081c0ac41b18de61bdc10881d48037343c2dc830b003505560aa81b0802302f4008412b8b1e04ac15c4163809e075a071c0e30d49049627383a904ba0dbc34740d59f9611d47e9408d8fda458a02fc429085a017c0464095a4da170c10c408f8d422d7c17d8436808f00cc047828b085e02541468469008e092204ac0950f15023e019808f051210bc9e3808f085e0a2406a82cd04a6038e23484671dd10356047842f05121a9412982cc811f00cc0718163011e049404ac0d50129058e07180330f160f54092c4cb08d60b8a071c03301c6119c1ea40e388ce023e047824b04b2414a023c04704960964773408f9ff6094c7da40479daa094c764404583b2058a019c11507e61a6c443842b057a00cc0228161011e04949c440338d3610bc0168033022a0e1c15992f50866003417482cd18c6093c93e86a48067045415d8115008e10ac44e83f3003200cc0b082fd01c615440684033806610bc01680c8813349b4342848b0cd60672019c04700660064266838f022a0fcc215822f086610bc01683f52582221c1198bbd0dfe026429a8551036902664438bbd005a141c220816300920a442d088b50d460d142448098846704541f9842b045e10cc217802d01c6122c246885918f64de40ed844d0b42185a117c04502c2076c0ec81c303ad000e00182de843f000c1e8421980060e9a0f3c00303cd08460018358841f000c30e412f800604ba007c003001d082e001853883cb000c30941df800615720eec00306c9029e00180a683af000c48741d5800624ea008c0030021073600186528387000c2f341b18006238a0cfc0030d95067600188de8227000c0894199800617d20cbc00311c1064600188d8831b000c385418b80061ab20b9c0030d3105a600186aa82cf000c2cc4163800613f20b0c00309c9056e00184fa82b3000c2774143800613820a0c003090104ee001833e8267000c164412b80060aba094c003041d049e00181d6812f000c04b40538006014a01ec00300790466016829081330ab4152809882070d2c15080aa808f045415e80ae8067000c08a842b008e046408182bb006647e421784d5013604962a884548233000c023800500660c8c217802d086600342d081db062a10ac00c84c1013622cc0574103800a48c2080c00523f503ce17683051ed103ae001853b04f5039e68693bf0961039615f81de81a70bd417b806881a3221c9c440999ace17ca041c003062a04440d780a301060d14140827f01a20264069844f020e4c7c1d283a300a600f48b98ed10b22122479640d380061914318820a81a30c548e7864b07ea113c49c82c081070c5404183f50715028e1f983928133000c13882a5102902169418fe11792432a041d12f033e1914227407d87024d32031c9150e090186196800d0655017e31292c1112500c601d8f7b00623e1c265846b1f05) (ReplayFast.packedGroup 6 0x36c03e80070042031c00984b1056a0aec073842300960084002828d27461dd42f1886e815b181c15d860d00960084014800500320a34056844b129e005425e84350eea03fc43740ad800a0a346a4828b0096008415d839b2422114c20880ad09a64a62056c7150ba20e7c424404b8012012a014c02902c20aec056402982c20a3430380210b1a0afc8b980290576033438a842d048903362c6800505020afc0b080210bb6181c14580190052033419783290222113c88a828d2746352443d84ae8053006438d85b3025600a20b0c2bf0439056e38a93c68237249426785e4811f06ac70d407b8bc2160a03cc08f02b60c1c0b04063832a0eca027c8eb21a21144865401f803e0aec15e88cc803f018c00f851707361cec0968392803f018c00f824f0a4a145c03d817b09e22c840278a7906f603d2027c17b040606e402784f9024e02dc109828d2145013e0bd84f116420ef427c85371665007e142851700c607b4127852500f6233459d8a1703f605ec00c88ff08d649fc5a4801f0baa175c03c401f94f22cec39e817b009e007c0db840f03a601f403c404f8c7e31146f192e50da6468c027811a803f03d459d8a790e72007c0fe87e6809f19bc51891a3009e31141c8817e850b07b412785251676285c0fd8b21050a1c3420380f4850b093c29284ed16422cec0f68a1703f611ac27989051069093e0f6824e84df080c0bd84f9024e06e2127ca1d09462d520f6c07b00c6145c0f641b782f603d400f87e70fca204c42b828f25ca1afc375867309e62c8409c81b700de137a0f6c17b0a29018e0988517049e0a143388063119a1b1c305882680c70aec53c81ed00c60a0415f8b5116761d1c53c80f50e720ab4002826e855b2cec89691d5051e4ecc40b406394f207b40318295857e4f5a031c73901ea2cec53c82bf1262036c03e81830fce204c1478cb30882018a147c4a925b22d22142cac5049f149c14282bf049d0a162508ac684df0a346a4424f894627ea0f8c69101ea0afc339835304de2b1459d8b5503e20f14127870d0a5614fa137c2bf09460d4a125c06f086903fe400889f01fe21ea124c107051d091e2b98c8c83672474123401180320042093c12702720e4a093c0c1057a06b40d9926f0032069c05e81270ab602e409c804d071e0b1401580ae848f387c1b08eac843f1b8c1e741f79eae0c2c9ef41d983b201a401882f71ed107660ec9073061e00020ecc2f50bf9065e2698060808b0744022411383b2087a03ec557032d010e3688112806b010c01a401f83ee01f2009c01f002506460c882b8848b12d49e34171803205c2110c1c70c6d08560e388a283cb15a40f2418387c6060a097c12f1899081600c82d883c700641d541978ac615020c0c71510de0b4c1a8416185e20c2479f415b80d20004177808e81eb2d4c07a84a3143503d615f84a116ad034607a80d080770c1417f803a82b32a844658a8706ea2ae20aaca07094a2c220a9c0c92636114a0a2c50f0a1a0764959412984e20a42089c27907590436322812a82170afc2e280911a5a291a084c4671cf903e62c981290bb103de2238499089103c60189067060a0bbc7e040ed88f61fba067c00523cd0336379826e81530acc13d8118811b0c0c180806880eb23a4076405b80b6215405485b700ea091c1a6832b248a0ad415b808d077d02a62c780750455016e2db8075248a0adc8c3805b0b6e01d492282b5005a091c1a6867b021a21540f081d1042a0a44026855b0652056a051c59323fd02362db8075048e0d3442a805b2236461c03a86a880b701d42c9822a80830ba41c74037808600da01fc041007e33da013c0f502c1002601384cb09a612f4268806f084610bc216841100b6028c8a68d2b0a7a189493f81db03a6078406f81b70152024c06786390ac202343b3874f09b60afc004805d023102a693f82bf003215d401687ec8147009c15f842300de134425e84d3099610b402d80a3011a0af4048811900ba06f40a281530939028e14a802680b7016c3af80a305021d7c04680cd015219dc79a40cd811a1d7c0548677030102a60de84da8147143414087ec80b734ac29e82c8804f108c013806f09a212f426984cb085e10b446692bd015e4b0401680a300b602a41c181bd0e0a1bbc2958336815300b405792c1037a1c14018810909b622842b284eb055e4524148880f00ba015c3c08f0305d2152202dc02d015e06f4382810909b60abc148805d00b60e0c04082831d0a385c4858e8680b706f437783370dce016a051c02d257a02bc0de80a30e0a02a402e80cd07060cdc26285cb0d5e29ac24d8068819b42ec85e90b705062a3478540a99cb2046416484828147028c02e87c281473a3486a825d213d009e26584d309a201bc211842f085a1a9c01384b1044202a402e93d70576179419c402780de132c269842f0846009c5ba80a301530aec353822101ca054a051c06f0996134c21786a70846009c5ba82210e4a1c743958d49274610b425e84d100ba4f5c051820502aa0ce2051d3d71a921c9428886a70726176c26d85e51cb1009e26584bd00de10bc6a487250a221c7439584d30d4e4e8c207842d09a2108c0cb85f1033a4b048d4862b004e081420188b10152028c3978392815317c4063860e81470074392871d0e561bf426d8009a31e0d5c43790bd2176)) (q (ReplayFast.packedGroup 6 0x2ec13f874902ce03f47419033044204bc2358e590a5a061c348809681fb0ad40368d0d01f904be15f88f081fb01bc09740b3803e0afc03b84a1057e4f5c15d806d017e01dc09880b3167629e45628b550e8e03f459085db00262b14059827f275e022c59941318dae04c40a9827f00d9054e15d806d0166001c1ad925d02a62cec56283c510da1fac3c6819303462ccc0b58de31699054e15f84a100ed01b600382bb00d904be002843480db02640368392821f0024796410180321d2207bc153169e14145a640dd816e097407a402980122262003c2bb021e001c15f8028800f04bc08080f7000e030415f885304fe14d406e885c825f01bc080412b8b261762080c2d70201043e16b810f0203001c080410f80de0b5c0038853099e218a082c0050182202a07bc2d701ee001c004887702a903de39d800700124f1c4298883017e14b408280f7191a107442e82bf011608d2080c009278d03d60048e8901ea119c74840f588d203d203ec3f300f902ae150810f05820e1c1f983f505564e0405540f5851a3862074cbf704810366074808501b103a606c80210c35036603780e901b20342074c2b702ca07ac3dd40e586e20dd407a40d98a66036206dc28703fe0d9a06cc0d900421c1206cc08500420a6203ec38702d101b60028d49056a040406c804b052201f4400800900da155c2ac80710486463c1a1801d04f60ebc39284910c4101b6400804b0032234c036407d81b201f4025800505764e8c6a4812f057e0e4410a80db025601dc07a80e509424eca072c04b000a03a405b863b0b923a447f0887f2069036e15a8291261e0afc0ad85d880fb036407282bf003204ac9eb80db00f904ae02580050875039606c804b052216d42d884b1085a188206cc007020204ac04280e50aae158400c8005274616dc43d89070b6a0364197829104ee1b3a095c0e50256001471c82bf0356106c9eb41ab800a0602095c0e5000e0a442dd8801096204aa0c0c009086904ae004862081cb001c0808005056a352400c80e5252e0ae409582430d2635ca095c2bb000a4e8c0c093c70b361c4a072c291000a0ad415d93a3261e03942ac913104f600748c781ab025638e41ab872b0f520a520d5c2b505224c3c0adc5911e59039615a8291261e040415d8019041a0394399412b90de1cca080c2b5057604040ad826d10de001c095415b800a35241f385690ac60ad415d93a302b504060028d4907ce15a42b182b505764e8c080815b80960a4413d801d231e16ba080d3830cd24e9205bc0092192040423480b68203432423390da816f0a3478d4049879a008a022c045057e0064010842f08560af444e804924fe0bf40ad4049857e10cc47f804900fe011a036c6210521012601082bd085e056c022c045057e01b463d802102020adc03f8887064e491c97a82910ac20b4c13d4045808a008415f842f086610ac3f687670c46227449281390e0206ac19385c705cd011601084330512012415f80450ece0d5c21780b710de4f1a0d5c0190042321c961817904fe09f413c83af037a0ae440185a0834300843b340f1885a026a013c1ad034e009a056c0ad0e8207a2066d157019a1e7c2a983988157044c055803c804703c4011828306160bd47df419588ce4f042328c631fee07147a64117804a005408b40cd8dc6033203dc6e300f503be07787e082ff15c401e41638e0a133c030416184aa0ea209ac227026905667fb8ed308ea3f9a0aac9250259054e27593e10a0a147456541519fee3b5c2398fea828f0da4347414386860fcc1fa81ee825704ac237846d217504ae787846b1e15049601a82248247049c8ef406982460494034830d1c4d0496185830f1c9d048e01882370622390206ac0d51d95045e139855e8217007400a844281bf2adc0408a58819b16142ef4099801a0e4a03aca5b0342105403a812306f60a0a01fc03f1e89021626680df010a02bc04c80df010a10a43594099885a02642c7808502a6037c25f8019086610a433985c523fe461c8b98107089e1354057826700fa45fc2f481db03a60784972851102c61aec38c918906b6233495e833709261ad4432885f1056215c06681f3251a1ba40aa85ff11550336292852b02a90216216864701920af404280df085219cc32284d5011217e4248810b053902162ea809901be0064219842d0b1e4ca413f80cd051208ac654808707220d6c37681f102da0214235928c8133006404c82110792209a04cc0df0132037c2148949058104160a8919a81bf0aec00382bf086610a4216858f23fe133408280c901be0e441c99323062e09240a5833c81bf0afc158885281331d3400c81b10852461c057807d01be0262086d2a10e0903fe1c391d881cf0fcc10340cd8c96043204bc1db039e025c08b806081971d3c5cb40c7824a351a056ca6512422982007c3f3001d01de466807707c6051c00f845c80ef0aec59e402d858e1d3437f402982b212841b94021805a001e00382bf001200a4002804b0576006421a85950502073446787510f2631c49c2931b028608342f5865d03ca1b6c03b835106361af2003c009051600a4002804b057e001c15a86bc800f001c0108029000a0afc5ba8bdb086900860258007000a00a401082bb057e03a4211828b0562032a010c029000a0afc2418bdb100210d2003c0ad0032) (ReplayFast.packedGroup 6 0x4c9ed410d80262b8a082c01302d1036e0098164818b004c3a840bf8026057a052c01302a5027e0098ab8812f004c559408b80260432043c013020901b600980be80a3004c5e0404980262a4201dc013012d00de009806c804b004c5b3401f80262f9200dc0131739001e0098006802b1a34090874d0cca00da001c2890042000c00b804d003e00540968691004a1d3408d801a804b00849bc806105121bfc364920d010e396c00dc27f0026059440480ae802b007c001804d002e008414483930e9a009c00a937908fa2dbc09d4015804e000c00a8289009a00940108521003e0e4c3a6819d00a2133400d401f80260a24001804d0186014400b9299003e0fdc13f81cf23aa01240f6401fa532009492e87150506009c0be8673099a00ec2aa80130042222c00f83b101b6066c9db8aec804f004c0f6402580260084363852d0e0a04b48dd84bf07264b9468d802303d9000e01284cd0026000c0128533051203c40f6802100060a240aa4003804a133c012853304fe0a2400184cd0026009c144847d03d9009e348806080070314050809f030a022c01080e703ae000c1a28691007a0e449bc874d03190096010870524da04b43468687010a00941c9874d03fe009c01b806b8026106c0574027871e0e4c1f982b3022608fc099802f24de0312012c013004e1cec0108705010a04b413f8289021e007401280a1014a0e74045921109c6008c1cf806b045d043e39d80c4816f0acc4114027821e1d3405b85330e6a095c36a80270bf2352c19282030d0e01fc0f3838e821f09fc0878533016d043e009816500421a1403f81170abe07e406281d324dd032e0dc80cb224d042e00984a30942057a06cc2e90d2903460688e8280bf017c7f686e31fd503463718063876605740314043853e06ec823401380260084021810e808b3b8c774845b1dc1004e009804481731354360404580421d7c02280430521026e19d80f4808b011400681ea8123068c21e40458086008415e800901224f1a021c0430136011406840b78216031204dc265008501ce1a3820a808701cc0218085013610b4039408782820e1c09d407b88ce40b2039c24b0026246415b82bd051204540d0804303b640cc0108e8301b20e441c9865b02da030c05e810100e6070c161405b81ea096c05b404380de010c04389190869010e03d82bd05120adc042842d010e016c021871480f70084037808700f602e426781c1037d01ee037807b0042214a03dc27f051201bc2668035004218cc0be81a5034e3f547e58fb900f63f220d3c63324fa42c4066909c834b42bc93e8fd2821304240048e7c821304240108e848213102c08441a3836609743ba417584b640f209ac0c3026900b6010802c80b7008402d411383a2044a090c0212375045601087ec813302642f240f185d21742065c569195205d204ac23d02c9017e0048fd68087396c8ec403d824200f2009c013012a017a009c0090042032c31287ed0c82069c00980f10136094c1c98115013212fc18b868b0d2610d420d8131034a06540218d4b01860062021c131004209fc02186f102da110426d88f281e306b401086250196004c0db93c71106068c07841b78e72128c0e641ad836e03c20d3c021070a1894009940703ea06aa0cac021019103c63128013010e0adc1e34095810a03c2047c095011e11bc74d405b810a134c04d85d50866134c043819500b60e1402681ad034e04cc10781de832b134c414843309a6021c15b80ab830a491204ac469011d00ee01d80951f9e0c047ee409586160c1484f403b9f1a3d2401d8282807f0e1c1598240806f1a1404a4035806e00d401f4005800a02aa08ec0050329006600c811c81bf001406f4075800a01d20b6c00502d901ce0028072840f001410340e7800a039a0c8c019032100b600c802c81530014054420d800a088a100c0190ab504660028118812b006404a4091800a02420ffc019043107f600c870683f7001425541f9800a13fa044c00501110156002805483eb00641bc41f3800a07e20ebc00503ad07c6002833683df006422241ed800a0efa0f4c0190d9d07960028916838300140e041db800a23fa0e6c0050fa1071600c88a6815f001405741b7800a22720b9c00502e506c600281c4835700145c841a3803210120c9c0051199061e00c83ee830b0014994416b800a329a0b4c0052579059e00291ea818b00140624165800a0b020afc00513ed00be00c802e82b700145094153800a28d2098c019057104be0028a1e821b00145264105800a295207ec00513e903ee00289ee81af00144fc40c1800a297a05fc005141102ee0028a0a816700145174097800a2972036c005144100ae0028a3a800f2944002c02b020a00ac060800900560804003804b000a03ec0648f2d01ae1ff2027c52f04dd00ae00380b3010a0aec1c9806d085a0ba404c8391009609fc07e802b0686179426084cf009e04bc0c2826909b607d4442404f8166001c04282bb072610b401580990bca133c174804b02be3f7493e90c6805703f40368019000e0aec1c980b3010a02fc05d874902ce025c19e827f057e041c216839100960014110802b025e463402740fd816601b405d80bf000e006415d8749072602140b3809704fe0e440258bfb021902ce0368019000e0aec04c8391072602cc0258005017e))) (q (q (ReplayFast.packedGroup 6 0x1140898039006209fc03780368063009c00e8031085a02144148060806300c42688027003a065a01cc045004e007410d8005052200e404285b710aa016c030807106c60acc1038133035500e610d8045004e0014148806f003a011c01c8127026a3744030869100fa02f4093801d00ee040400c4039822600e410d8045004e0014148806f003a061403c803f0d220e44009816d00f71a4c1024037806e021400e8047043649f403d89470116142c26b809c80fb0acc1f983f5070e077203cc18504fe009c00e8061009a06ac0f18003014249f432c8117056601f2018c04704363a0c2048475006101de9e180da808b044c1748011003a36cc022808504b6226a02dc0ff01b5010e01380110085012e023825904b60422021c01d043601e40428042808b007402380f506160bcc715401d8012007201ac42301e1007601a801d085203c201cc04700b500d601a8039003a0acc089802700960074023821b07120d0c819830b02de0114088831d024604a2022c047043601da01cc035022600e400e82b3072100e601a82e9068600de93e8030806b01fc0088038803b00d4008801c806300c412681748063011c4a2401d803a036c0a18035004e011c10d8037010a0b3c02280311792146c11b4037803a036c0a18035004e011c10d809b061600dc5e4807780ee096c09e4037806e044a04dc047043640cc0894035803a012c10d83170c320c54174804701b60f8c0a1812502261e7c3ee8035031249f4023821b0a1601ec10f808b808e026a01ac01d00960ba418b831501b60f8c1c38143022600d408a8107008e086c30c81250f3e1f7493e850b00f6022c1ca83cb0dc6026e74d824d207d022e06d83f30096029c173816b052101ee0238400806b011c10d8619024a1e7c3ee884b006a40cc741805100c60f2c1ca931d24fa03342a593b9124d007600e8011043604840428038803b007409c809a803b022c00882e9003a01fc8ec80d0803b036c17481c7003a01fc089927d015601ea00ec0db0042086c148930f0162041c054801d0cf60346089927d00f502c60108113008e031a052c3f70d6e4dca045c21b024202140458039808e009c01c82830616086c40d88d48137086c090808b810a01fe089806d80da0ba493e407b808e086c3ff91a7117101b6023821b0161011610d864e8087086c07982f88077010c022403985fe056201bc21b03ed006e00d8037116e129c03f403383c20712014c105000f042c01081130706001c0198029001221da014c113008e171401440338226001c2e28033007234340c040398226001c2e284a1094600cc06d818100660084211808b0512003401380110072171407a809b04aa01ea01cc03900da14c405283bd090a00ea01cc02126660eec01d80390149022e2118413006617140108e8301a22fd404540d18b8a096c064c4672779001e06d84a3094203242928519007603ec00340c982260e0c25087d90d3a022a059c2b30049027e1c38026803f007c1c180968137011c38f4025804a1284252812e806f027c1c1836d0165009601b84a30049020e008812080ef3d2c7ad824d1c65015e22c825d04a24152024c00302f9006e03b801b07060db4024405181a240ca008c4cf0022134c0f2819480230084269805100220322028c05102060e4c26084cf09aa05040238057004e052c08381450136044404181368137098c04d80f714ce0204106414b808e199a0a2c39d25ca0794054413782460462081c05102060acc1c9410380a2036c1fa820300ae00840938291008e0e3c267813726e249a41f8932702050146269805702820144023802701e2036c101832509aa1c6488d8435022a4c7c0bc92c304fe4dc2078d2c1015d014602882b30982133c26984d50042009c88d82cb01e2044402682910eea136c123814506bd014626784d309aa009c078804d00a1050601084d51221015e02b9171008e10d2098c5071f1d038613e82a11c7103161678334816308c448d405187261c543ba402f872606342a78098801700ac072802702720d6c0e5886f00a2031406d802f06ae002c39580e1028205940908693109d00be06d813900a2008415382a1002600bc1a7806100460a2405c402f84761c241aa82d5040212b4113802f030e02c41148199026104b6006802680a3052c0a682010d9900ae015812d00a100ae096802b1786056c54f8d9b177d056e59d8077094e056a0c6c4ad01b5003e1fa800e807300e45b74183808e39720bec0b90e6905a6194911b004d0566182803080470c9c011802682af018401340eda17e40ac07690ae824305f407ec32f004d02fe07e80be81c3038410083d281fb128407e40fb8d8e14b409040d7808e042206ac15908ee342a067c40b01aa08cc23881b11f9d02ce02484a701f5027e14b83830cfd006e00d836b013d01fe06b836b0165011e089816902ae01fc2178433278e0b340238259019e318a0b4c033022501fe219807f008e044a00cc4bf0031059613a81c882bf0a4c06d40959c9618ec726401380260252095c01302550016009800480eb004c03a415d8026085a03bc01300ed0556009819081f3004c07c4153802607c2051c0130145050600981fa827f004c768412d802607ca08dc0130305045e009813e815f004c05741158026113a083c013020d044e0098192821f) (ReplayFast.packedGroup 6 0x3c02d804b089a2dbc01d400583fa00cc057400380060044003809f00060fcc002804d024e075c0c2816b029d001601080010006133c2168012800700040038115020e0fcc1fa80b3010a10b4010800508fa01041a28347001600240008005000e021423e804101660fd41f98107022a0d141a3800b04fe11f40008025022a10b400184df02d614d46f180308017000421680210522016401b807700e607bc1d2807100a500160008007010a027c08a83f3000a01840008007020e10b40108009809e45fc03f4005800210b4003808502ae027c010800504fe05ac17384c716de14d403740078002057c2148051015d000602380070022001c26a80010016002400381131c7201241bb8021001a01e4015400d800e000408980091c720a243fa400980460062003c0470002002c00381131b4602cc0108009001a017400a8e39051201940da9127018d005662e8756801b0024000800b0166009c0908c5d0051001e023800100160034089802d1c72009c2ce80b304fa008426680070e9a0054290868703fe106c03a4007822638e42ce80d900aa47241bb800700da4f52013c113000238e4144875900ca008401380d705061ddc9e9830f08ea4302016c00b0166317421a84d1001600040598c5d001a0484014c0650869009e04680dc804b49646f18066801b011c004c001022600240108025004e38e4144800c804f009400c8c5d086900962688009801600640008021008e009c0048705014a3174330401f822600a400f4009804a008402381130012060c06e80570dc6054a004c0210002011c0898027004a018c3ac80090662035c3bb847501d9009e00580010242011403480190042009c3a68b6f0dfe00b4361807d00d605c2013c001008e044c0318021004a1d640158009004d00ae089818301ba063c3718056804f11a43bb40258032011c011cc5d03010066059800a80030084000400b8032002c010800100321cec06b802700460a2400881bd0a2e0004089802b00ca4d1438b83c301bd008e0108001004e00f40118467008500660108027003200941448021000200d2012c0470042009c00081130056057c00c881b004a0ed4084803d007e0f041e180390af2178413587ad108a18042e580bb010229b2013c02f004d008e1748022806f0ba401b40078526001a014c293005100960708024801f0ba4007401185d2004200ec01d019d017e00e805e80ff0074657407d852603a203dc01d023901e60b1802680eb0ba403a407785260752039c29301d501c6149813e80df21ac013406d85d20d7a034c32b004d018e481802680c302d4013405d85d232a202dc2e902750156174814880a34b04012404b85d24542024c319004d01161148026808700747e5403f803a3f4201ec01d1fa500e600e8fb880630ba4172402f808e044c06d802b00020384018800b005d00c6000811301b603840188289006b4f1c01a80da8063007408c8fd300de119c48d402f815a21bc1be837f01ba0edc49f8bfb1531008e2688082803303940154013803a03540a8400d899a0242002c01d18c50006023802f000a0ba4008800d00260a240da817b02ee0fcc965805d07ea02e40898019000206bc0ce8030802700e4037800505d20044006802f002600fc0114013800a0ba400883f3002611f4266801d00de004402480cb1a1d00be017806f000a006401e803f899a044c00e82891d064ef42388e58807b0a241748011004500be01c805d001a0fd40028019005e167426682b304fa00f400a85210d0e01ac0ff403d8b3a0ba40c58ca911ca1a540aa91c908fe001c243402f800a0ba401c800d07ea0fcc1c7811300ba004400c8001068a0acc13e802f007a1bfc10486c50472024c018403d85d2004400382dd05b6378c01dc535255d00e6004801900721334089801d01aa3a0a01cc00505d2004400c80238046044a01bc17f033d00c60a38161007500be077871e8003076401780d300020c3c31782551c5500be07a82550c8640da011c01d20660314034806304aa0c3c79e4019801a002405b40078b7a001c1a0401382860a9c154800e801b00141748392800b00740138047000a044c1c3800d001210d489980c91d050016089802701b60014009802302720062011c27f101202ba00cc02701b6001400980b9001a0a441528409072200ac1ad81bd0a2e4d14024802702ba00348198e8300c20144031834700e6037c0298503006d004e00e8027001a0014741801300de4ef4819845b0e8a00e413f839105a609a2009c39101b6039c013800d000a40cc148840904e20a8c01186910e0a133c47d803f0079001600280db004e003425680c3017a049c1c88077005e04041a18018800b036c013800d095a0a9c03b8173014207a406d8027001a12b4001801d01320d6c116802b0112046c3f387ab04c2097c1c8801306860cc4013800d000a12fc021807b0061010e00e8fc1008606a47ed403f803a3a0c0308705026200fa021c0430102083465281670b96021a021ca67194a025c2e58ab4807f118c3a24031803a00c201cc003004500de00e8e27151a391a018c055012a0432011c01d00aa045c725401d8042044c018801d00960ba4021401d8046086c018801d010a05a2011c113004e00dc011803109ba01b2011c031003a086c0114037843600c400e81688063)) (q (ReplayFast.packedGroup 2 0x302005c4a7053500160008003004210b4002828905c2002600480030002044c09080a3051210b4010808f04a2038a004c003000204841448021085a4f1a002c043007a007407e4003800210cc0038001010a10b401083f5020e04540018bf3051204b42c987cf021e04ac07c80a3002e16d402083f5000a) (q (ReplayFast.packedGroup 1 0x440028003000e002400081130016028c02483770035002e00380b30002001400f81130012047c2168021099e1c14005807b00bd002e00580bf0706) (ReplayFast.packedGroup 0 0x11c00080850012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30643 : (runProg 6 (evenMask 217) (s30643,get4 s30643 0) p30643).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.H3 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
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
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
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
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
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
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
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
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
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
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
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
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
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
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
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
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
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
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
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
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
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
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h40 h84 h86 h88 h94 h100 h106 h108
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u102 := (R u38 Z1924 38)
  have u104 := (R u40 Z2030 40)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u100 Z2270 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2279 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2282 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2283 100) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30643 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3647,Z7295,(R u1 Z3 1)⟩,⟨(R u79 Z786 79),Z4757,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5958,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2775 u22 22),Z6702,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨Z158,Z3886,Z7595,Z158⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z4966 u76 76),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z1989,Z6099,Z1989,Z1989⟩,⟨(R Z2989 u42 42),Z6825,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u1 Z414 1),Z4160,Z7813,(R u1 Z414 1)⟩,⟨Z1300,(R Z5183 u112 112),Z1300,Z1300⟩,⟨Z2326,(R Z6252 u94 94),Z2326,Z2326⟩,⟨(R Z3226 u94 94),Z6970,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4498 u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1413,(R Z5562 u112 112),Z1413,Z1413⟩,⟨(R u49 Z2546 49),(R Z6519 u94 94),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3420,(R Z7122 u94 94),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3756,(R Z7332 u94 94),(R u65 Z26 65)⟩,⟨(R Z887 u22 22),Z4810,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z1817 u107 107),Z5996,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u127 Z2834 127),Z6728,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3996,(R Z7640 u94 94),(R u65 Z225 65)⟩,⟨(R u88 Z1156 88),(R Z5009 u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u40 (R u38 Z2044 38) 40),Z6136,(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,⟨(R u63 Z3036 63),Z6860,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z462,(R Z4206 u84 84),Z462,Z462⟩,⟨Z1329,(R (R Z5231 u84 84) u112 112),Z1329,Z1329⟩,⟨(R u38 Z2357 38),Z6328,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3252 127),Z6993,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z694,(R Z4548 u124 124),Z694,Z694⟩,⟨Z1471,Z5655,Z1471,Z1471⟩,⟨Z2593,Z6554,Z2593,Z2593⟩,⟨Z3495,Z7171,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3799,Z7361,(R u1 Z44 1)⟩,⟨(R Z964 u84 84),Z4858,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1911,Z6032,Z1911,Z1911⟩,⟨Z2886,(R Z6753 u94 94),Z2886,Z2886⟩⟩,⟨⟨(R u86 Z287 86),(R Z4044 u124 124),Z7687,(R u86 Z287 86)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5062 u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6176,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u63 Z3140 63),(R Z6890 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z513 15),Z4320,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1366,(R Z5267 u84 84),Z1366,Z1366⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6418,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3270 63),Z7041,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4690 u107 107),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1512,(R Z5747 u112 112),Z1512,Z1512⟩,⟨(R u113 Z2636 113),Z6590,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3557,(R Z7216 u94 94),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3860,Z7451,(R u1 Z91 1)⟩,⟨(R Z992 u24 24),(R (R Z4904 u76 76) u84 84),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R u38 Z1933 38),Z6067,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u49 Z2932 49),(R Z6782 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4106 u76 76) u112 112),Z7733,(R u79 Z343 79)⟩,⟨Z1283,(R Z5134 u112 112),Z1283,Z1283⟩,⟨Z2203,Z6211,Z2203,Z2203⟩,⟨Z3194,Z6922,Z3194,Z3194⟩⟩,⟨⟨(R Z589 u44 44),Z4410,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1397,Z5453,Z1397,Z1397⟩,⟨(R u113 Z2530 113),Z6462,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3327,Z7080,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z751 79),(R Z4724 u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5864 u112 112) u124 124),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2707 49),Z6628,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3613,(R Z7246 u94 94),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3699,Z7301,(R u1 Z9 1)⟩,⟨Z811,Z4765,Z811,Z811⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5968,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u86 Z2792 86),Z6710,(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R Z167 u36 36),Z3954,Z7611,(R Z167 u36 36)⟩,⟨(R u88 (R u86 Z1114 86) 88),(R (R Z4977 u76 76) u124 124),(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨Z2019,Z6110,Z2019,Z2019⟩,⟨Z2998,(R Z6829 u94 94),Z2998,Z2998⟩⟩,⟨⟨(R u1 Z424 1),Z4172,Z7840,(R u1 Z424 1)⟩,⟨Z1304,(R Z5187 u112 112),Z1304,Z1304⟩,⟨Z2338,Z6272,Z2338,Z2338⟩,⟨(R u63 Z3233 63),Z6974,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z671,(R Z4508 u124 124),Z671,Z671⟩,⟨(R (R Z1441 u76 76) u84 84),Z5580,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u49 Z2550 49),(R Z6530 u94 94),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3451,(R Z7127 u94 94),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3761,Z7340,(R u65 Z30 65)⟩,⟨(R u86 Z908 86),Z4823,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z6007,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u127 Z2847 127),Z6732,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z233 65),Z4008,Z7644,(R u65 Z233 65)⟩,⟨(R u88 Z1162 88),(R Z5033 u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2083,Z6147,Z2083,Z2083⟩,⟨(R (R Z3068 u107 107) u124 124),Z6873,(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩⟩,⟨⟨(R Z483 u42 42),(R (R Z4231 u84 84) u107 107),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R Z1336 u94 94),(R Z5236 u84 84),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2364,Z6342,Z2364,Z2364⟩,⟨(R u127 Z3256 127),Z7000,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z704,(R Z4634 u112 112),Z704,Z704⟩,⟨Z1493,Z5662,Z1493,Z1493⟩,⟨(R u49 Z2597 49),Z6560,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3506,(R Z7177 u94 94),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3820,Z7376,(R u65 Z64 65)⟩,⟨Z969,Z4882,Z969,Z969⟩,⟨(R Z1919 u102 102),Z6040,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u88 Z2900 88),Z6760,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4052 u76 76),(R Z7694 u94 94),(R u15 Z308 15)⟩,⟨Z1248,(R (R Z5071 u84 84) u124 124),Z1248,Z1248⟩,⟨(R u106 Z2171 106),Z6188,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3154 127),Z6901,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4354 u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1375,(R (R (R Z5299 u84 84) u107 107) u112 112),Z1375,Z1375⟩,⟨(R u49 Z2510 49),Z6434,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3274 63),Z7049,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z736 15),Z4698,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R Z1521 u22 22),Z5751,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2658,Z6598,Z2658,Z2658⟩,⟨Z3572,(R Z7227 u94 94),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3866,Z7575,(R u65 Z115 65)⟩,⟨(R Z1044 u22 22),(R (R Z4917 u76 76) u112 112),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u40 (R u38 Z1937 38) 40),Z6078,(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,⟨(R u113 Z2947 113),Z6791,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z353,(R Z4120 u76 76),Z7746,Z353⟩,⟨Z1288,Z5140,Z1288,Z1288⟩,⟨(R Z2214 u44 44),Z6222,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3198,Z6930,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z621 15),Z4426,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1401,Z5509,Z1401,Z1401⟩,⟨(R u113 Z2534 113),Z6482,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3357,Z7104,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z757 79),(R Z4733 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1627 u24 24),(R (R Z5871 u112 112) u124 124),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2727 113),Z6667,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3617,Z7254,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3716,Z7306,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4772 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u106 (R u100 Z1753 100) 106),(R Z5986 u94 94),(R u106 (R u100 Z1753 100) 106),(R u106 (R u100 Z1753 100) 106)⟩,⟨Z2806,Z6714,Z2806,Z2806⟩⟩,⟨⟨Z194,(R Z3976 u76 76),Z7627,Z194⟩,⟨(R (R u86 Z1127 86) u94 94),(R Z4988 u76 76),(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨(R Z2028 u104 104),Z6122,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u106 Z3010 106),(R Z6837 u94 94),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u65 Z440 65),Z4180,Z7851,(R u65 Z440 65)⟩,⟨Z1308,(R Z5192 u124 124),Z1308,Z1308⟩,⟨Z2344,Z6292,Z2344,Z2344⟩,⟨(R u63 Z3241 63),Z6981,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z683,Z4524,Z683,Z683⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R Z5584 u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R u113 Z2570 113),Z6536,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3460,Z7135,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3765,(R Z7349 u94 94),(R u1 Z36 1)⟩,⟨Z923,Z4838,Z923,Z923⟩,⟨(R u100 Z1860 100),Z6018,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2855,Z6744,Z2855,Z2855⟩⟩,⟨⟨Z244,(R Z4026 u107 107),Z7651,Z244⟩,⟨Z1181,(R Z5050 u76 76),Z1181,Z1181⟩,⟨(R Z2105 u42 42),Z6158,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z3092 u44 44),Z6881,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z4238 u84 84) u112 112),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1341,(R Z5247 u84 84),Z1341,Z1341⟩,⟨Z2384,Z6402,Z2384,Z2384⟩,⟨(R u127 Z3261 127),Z7024,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z712,(R Z4644 u124 124),Z712,Z712⟩,⟨(R Z1497 u94 94),(R Z5702 u112 112),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2621 113),Z6566,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3522,Z7184,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3832,Z7394,(R u65 Z68 65)⟩,⟨Z978,Z4895,Z978,Z978⟩,⟨(R u40 (R u38 Z1925 38) 40),Z6052,(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨(R u49 Z2914 49),Z6764,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4074 u76 76),(R Z7710 u94 94),(R u15 Z317 15)⟩,⟨Z1260,Z5102,Z1260,Z1260⟩,⟨(R u108 (R u106 Z2176 106) 108),Z6195,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u127 Z3165 127),Z6909,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z567,Z4368,Z567,Z567⟩,⟨Z1388,(R (R Z5307 u84 84) u112 112),Z1388,Z1388⟩,⟨(R u49 Z2517 49),Z6446,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R (R Z3316 u112 112) u124 124),Z7055,(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩,⟨⟨(R u79 Z743 79),Z4708,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1553,(R Z5832 u112 112),Z1553,Z1553⟩,⟨(R Z2671 u36 36),Z6616,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3589,Z7235,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3878,(R Z7584 u94 94),(R u65 Z126 65)⟩,⟨(R u86 Z1051 86),(R (R Z4923 u76 76) u84 84),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u38 Z1941 38),Z6087,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2961,Z6812,Z2961,Z2961⟩⟩,⟨⟨(R u88 Z382 88),Z4134,Z7764,(R u88 Z382 88)⟩,⟨Z1292,(R Z5146 u124 124),Z1292,Z1292⟩,⟨Z2302,Z6230,Z2302,Z2302⟩,⟨Z3203,Z6936,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z633 15),(R Z4454 u112 112),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1405,Z5521,Z1405,Z1405⟩,⟨(R u113 Z2538 113),(R Z6494 u94 94),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3378,Z7108,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z761 15),(R Z4740 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1631 u24 24),Z5890,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2738 113),Z6672,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3632,Z7269,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,Z7324,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4781 u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1789 u36 36),Z5991,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u63 Z2821 63),(R Z6720 u94 94),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u1 Z206 1),(R Z3984 u84 84),Z7631,(R u1 Z206 1)⟩,⟨Z1145,(R (R Z5000 u76 76) u124 124),Z1145,Z1145⟩,⟨(R u40 (R u38 Z2034 38) 40),(R Z6128 u94 94),(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,⟨(R u63 Z3019 63),Z6845,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4188,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1322,(R Z5223 u84 84),Z1322,Z1322⟩,⟨(R u38 Z2350 38),Z6310,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3248 127),(R Z6988 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z689,(R Z4540 u112 112),Z689,Z689⟩,⟨Z1455,Z5607,Z1455,Z1455⟩,⟨(R u113 Z2574 113),Z6540,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3488,Z7150,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3774,Z7354,(R u1 Z40 1)⟩,⟨Z941,Z4851,Z941,Z941⟩,⟨(R u38 Z1873 38),Z6026,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2870,Z6748,Z2870,Z2870⟩⟩,⟨⟨(R Z268 u22 22),(R Z4036 u112 112),Z7682,(R Z268 u22 22)⟩,⟨(R u88 Z1218 88),(R (R Z5054 u76 76) u124 124),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2135 u107 107),Z6167,(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨(R Z3097 u44 44),Z6885,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u106 Z504 106),(R (R Z4248 u84 84) u124 124),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1356,(R Z5260 u84 84),Z1356,Z1356⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6410,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3266 63),Z7034,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z4680 u107 107) u112 112),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1504,(R Z5728 u112 112),Z1504,Z1504⟩,⟨(R u113 Z2632 113),Z6579,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3540,Z7190,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z87,Z3848,Z7431,Z87⟩,⟨Z985,(R Z4900 u112 112),Z985,Z985⟩,⟨(R u38 Z1929 38),(R Z6060 u94 94),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u49 Z2926 49),Z6775,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4092 u76 76),(R Z7729 u94 94),(R u79 Z331 79)⟩,⟨Z1268,(R Z5111 u112 112),Z1268,Z1268⟩,⟨(R u106 Z2180 106),Z6200,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3182,Z6917,Z3182,Z3182⟩⟩,⟨⟨Z579,(R Z4400 u107 107),Z579,Z579⟩,⟨Z1393,(R (R Z5312 u84 84) u124 124),Z1393,Z1393⟩,⟨(R u113 Z2526 113),Z6454,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3320,Z7064,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4716 u112 112) u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5857 u107 107) u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2695 u84 84) u124 124),Z6623,(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3596,(R Z7240 u94 94),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3882,Z7589,(R u65 Z130 65)⟩,⟨(R u86 Z1058 86),(R (R (R Z4933 u76 76) u84 84) u112 112),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z1977,Z6094,Z1977,Z1977⟩,⟨Z2978,Z6817,Z2978,Z2978⟩⟩,⟨⟨(R u88 Z396 88),Z4142,Z7768,(R u88 Z396 88)⟩,⟨Z1296,Z5169,Z1296,Z1296⟩,⟨Z2316,Z6243,Z2316,Z2316⟩,⟨Z3217,Z6961,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z647 79),Z4468,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1409,(R Z5538 u112 112),Z1409,Z1409⟩,⟨(R u49 Z2542 49),(R Z6504 u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3412,Z7117,Z3412,Z3412⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4749 u76 76) u124 124),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1659,Z5947,Z1659,Z1659⟩,⟨(R u113 Z2745 113),Z6695,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3639,Z7289,Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3649,(R Z7296 u94 94),(R u1 Z4 1)⟩,⟨(R u79 Z787 79),Z4760,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5960,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2781,Z6704,Z2781,Z2781⟩⟩,⟨⟨Z162,Z3902,Z7596,Z162⟩,⟨(R u86 Z1108 86),(R Z4968 u76 76),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z1990,Z6100,Z1990,Z1990⟩,⟨(R Z2990 u42 42),Z6826,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4166 u107 107),Z7814,(R u1 Z415 1)⟩,⟨Z1301,Z5184,Z1301,Z1301⟩,⟨Z2327,Z6256,Z2327,Z2327⟩,⟨(R Z3227 u94 94),(R Z6971 u94 94),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z659 79),Z4502,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1414,Z5563,Z1414,Z1414⟩,⟨(R u49 Z2547 49),(R Z6522 u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3432,(R Z7124 u94 94),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3758,Z7333,(R u65 Z27 65)⟩,⟨Z888,Z4815,Z888,Z888⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5998,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u127 Z2837 127),Z6729,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3998,(R Z7641 u94 94),(R u65 Z226 65)⟩,⟨(R u88 Z1158 88),(R (R Z5010 u76 76) u124 124),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u40 (R u38 Z2045 38) 40),Z6138,(R u40 (R u38 Z2045 38) 40),(R u40 (R u38 Z2045 38) 40)⟩,⟨(R u63 Z3037 63),Z6861,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z471,(R Z4208 u84 84),Z471,Z471⟩,⟨Z1330,(R Z5232 u84 84),Z1330,Z1330⟩,⟨Z2358,Z6334,Z2358,Z2358⟩,⟨(R u127 Z3253 127),Z6997,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z695,Z4550,Z695,Z695⟩,⟨Z1490,(R Z5659 u112 112),Z1490,Z1490⟩,⟨Z2594,Z6555,Z2594,Z2594⟩,⟨Z3496,Z7172,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3800,Z7371,(R u1 Z45 1)⟩,⟨(R Z965 u84 84),(R Z4879 u112 112),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1912,Z6034,Z1912,Z1912⟩,⟨(R u88 Z2889 88),Z6754,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u86 Z290 86),Z4046,(R Z7689 u94 94),(R u86 Z290 86)⟩,⟨Z1235,(R Z5068 u84 84),Z1235,Z1235⟩,⟨(R u106 Z2167 106),Z6182,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u127 Z3151 127),Z6891,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4324,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1369,(R (R Z5288 u84 84) u112 112),Z1369,Z1369⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6420,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3271 63),(R Z7042 u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4692 u107 107),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1513,(R (R Z5748 u112 112) u124 124),Z1513,Z1513⟩,⟨Z2645,Z6594,Z2645,Z2645⟩,⟨Z3559,Z7217,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3861,Z7484,(R u1 Z92 1)⟩,⟨Z1023,(R Z4909 u76 76),Z1023,Z1023⟩,⟨(R u38 Z1934 38),Z6068,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2940 113),Z6783,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4108 u76 76) u112 112),Z7739,(R u79 Z344 79)⟩,⟨Z1285,Z5135,Z1285,Z1285⟩,⟨Z2204,Z6212,Z2204,Z2204⟩,⟨Z3195,Z6924,Z3195,Z3195⟩⟩,⟨⟨(R Z590 u44 44),Z4418,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1398,Z5463,Z1398,Z1398⟩,⟨(R u113 Z2531 113),Z6470,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3328,Z7081,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z753 79),Z4726,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1606,(R Z5865 u112 112),Z1606,Z1606⟩,⟨(R u49 Z2713 49),Z6658,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3614,(R Z7247 u94 94),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3703,Z7303,(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4766 u124 124),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1712,Z5970,Z1712,Z1712⟩,⟨(R u86 Z2794 86),Z6711,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u100 Z174 100),(R Z3959 u112 112),Z7619,(R u100 Z174 100)⟩,⟨(R u88 (R u86 Z1115 86) 88),(R Z4979 u76 76),(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨(R Z2024 u104 104),Z6112,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u106 Z3001 106),(R Z6833 u94 94),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4174 u112 112),Z7842,(R u1 Z426 1)⟩,⟨Z1305,(R (R Z5188 u112 112) u124 124),Z1305,Z1305⟩,⟨Z2339,Z6280,Z2339,Z2339⟩,⟨(R u63 Z3235 63),Z6978,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z677,Z4510,Z677,Z677⟩,⟨(R (R Z1442 u84 84) u124 124),(R Z5581 u112 112),(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨(R u49 Z2551 49),(R Z6532 u94 94),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3452,Z7129,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3762,Z7341,(R u65 Z31 65)⟩,⟨(R Z914 u84 84),(R Z4824 u124 124),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z6008,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u127 Z2849 127),Z6735,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4017,Z7648,(R u65 Z237 65)⟩,⟨Z1167,(R (R Z5034 u76 76) u124 124),Z1167,Z1167⟩,⟨Z2096,Z6148,Z2096,Z2096⟩,⟨Z3073,Z6878,Z3073,Z3073⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z4232 u84 84) u107 107),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R Z1337 u94 94),(R (R Z5243 u84 84) u112 112),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u38 Z2368 38),Z6344,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3257 127),Z7012,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z706,(R Z4636 u112 112),Z706,Z706⟩,⟨(R Z1494 u94 94),(R Z5683 u112 112),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2598 49),Z6562,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3510,Z7178,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3823,Z7386,(R u65 Z65 65)⟩,⟨Z972,(R (R Z4890 u107 107) u112 112),Z972,Z972⟩,⟨(R Z1920 u102 102),Z6042,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u88 Z2903 88),Z6761,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4056 u76 76) u84 84),(R Z7695 u94 94),(R u15 Z309 15)⟩,⟨Z1256,(R Z5072 u84 84),Z1256,Z1256⟩,⟨(R u108 (R u106 Z2173 106) 108),(R Z6190 u94 94),(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u127 Z3162 127),Z6905,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4356 u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1376,(R (R Z5300 u84 84) u107 107),Z1376,Z1376⟩,⟨(R u49 Z2511 49),Z6438,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3292 127),Z7050,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4700,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1522 u22 22),(R Z5752 u124 124),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2665,Z6599,Z2665,Z2665⟩,⟨Z3575,Z7228,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3868,Z7577,(R u65 Z116 65)⟩,⟨(R Z1045 u22 22),(R Z4918 u76 76),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u40 (R u38 Z1938 38) 40),Z6079,(R u40 (R u38 Z1938 38) 40),(R u40 (R u38 Z1938 38) 40)⟩,⟨(R u113 Z2953 113),Z6792,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u40 Z366 40),(R Z4122 u84 84),Z7755,(R u40 Z366 40)⟩,⟨Z1289,Z5143,Z1289,Z1289⟩,⟨Z2295,Z6226,Z2295,Z2295⟩,⟨Z3199,Z6931,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z622 15),(R Z4448 u107 107),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1402,Z5510,Z1402,Z1402⟩,⟨(R u113 Z2535 113),Z6486,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3359,Z7105,Z3359,Z3359⟩⟩,⟨⟨Z758,(R (R Z4734 u76 76) u84 84),Z758,Z758⟩,⟨(R Z1628 u24 24),Z5875,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2731 113),Z6668,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3618,Z7255,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3719,Z7320,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4773 u84 84),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1765,(R Z5987 u94 94),Z1765,Z1765⟩,⟨(R u63 Z2814 63),Z6715,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z199 1),Z3978,Z7628,(R u1 Z199 1)⟩,⟨Z1129,(R (R Z4989 u76 76) u124 124),Z1129,Z1129⟩,⟨Z2029,Z6124,Z2029,Z2029⟩,⟨(R u106 Z3011 106),(R Z6838 u94 94),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4182 u124 124),Z7852,(R u65 Z446 65)⟩,⟨Z1316,(R Z5210 u84 84),Z1316,Z1316⟩,⟨Z2345,Z6298,Z2345,Z2345⟩,⟨(R u63 Z3242 63),(R Z6982 u94 94),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z684,(R Z4530 u107 107),Z684,Z684⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),Z5587,(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨(R u113 Z2571 113),Z6537,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3463,Z7136,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3767,(R Z7350 u94 94),(R u1 Z37 1)⟩,⟨Z934,(R Z4845 u112 112),Z934,Z934⟩,⟨(R u108 (R u100 Z1864 100) 108),Z6022,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨Z2859,Z6745,Z2859,Z2859⟩⟩,⟨⟨Z247,(R Z4028 u107 107),Z7663,Z247⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R Z5051 u76 76) u112 112),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R Z2107 u42 42),Z6162,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z3094 u44 44),Z6882,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u106 Z495 106),(R (R Z4240 u84 84) u112 112),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1343,(R (R Z5254 u84 84) u112 112),Z1343,Z1343⟩,⟨(R u106 Z2393 106),Z6404,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3263 127),Z7031,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z715,Z4648,Z715,Z715⟩,⟨Z1499,(R Z5704 u112 112),Z1499,Z1499⟩,⟨(R u113 Z2622 113),Z6567,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3524,Z7185,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3842,Z7395,(R u65 Z69 65)⟩,⟨Z979,Z4897,Z979,Z979⟩,⟨(R u40 (R u38 Z1926 38) 40),Z6054,(R u40 (R u38 Z1926 38) 40),(R u40 (R u38 Z1926 38) 40)⟩,⟨(R u49 Z2917 49),Z6767,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4076 u76 76),(R Z7720 u94 94),(R u15 Z318 15)⟩,⟨Z1262,Z5103,Z1262,Z1262⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6196,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u127 Z3166 127),Z6913,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z568,Z4374,Z568,Z568⟩,⟨Z1389,(R (R (R Z5308 u84 84) u112 112) u124 124),Z1389,Z1389⟩,⟨(R u49 Z2518 49),Z6448,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3317,Z7056,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z744 79),(R Z4710 u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5833 u112 112) u124 124),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2673 u36 36),Z6618,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3591,Z7236,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3879,(R Z7585 u94 94),(R u65 Z127 65)⟩,⟨(R u86 Z1052 86),(R (R Z4924 u76 76) u84 84),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u38 Z1942 38),Z6088,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2965,Z6814,Z2965,Z2965⟩⟩,⟨⟨(R u88 Z385 88),Z4136,Z7765,(R u88 Z385 88)⟩,⟨Z1293,Z5147,Z1293,Z1293⟩,⟨Z2312,Z6231,Z2312,Z2312⟩,⟨Z3208,Z6942,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z634 15),Z4458,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1406,(R Z5528 u112 112),Z1406,Z1406⟩,⟨(R u113 Z2539 113),(R Z6495 u94 94),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3392,Z7114,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z762 15),(R Z4743 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u88 Z1649 88),Z5907,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2739 113),Z6690,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3633,Z7270,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3737,Z7328,(R u65 Z23 65)⟩,⟨Z864,(R (R Z4782 u84 84) u124 124),Z864,Z864⟩,⟨(R u100 Z1797 100),Z5992,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u63 Z2824 63),Z6721,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u1 Z207 1),Z3990,Z7632,(R u1 Z207 1)⟩,⟨Z1148,(R Z5001 u76 76),Z1148,Z1148⟩,⟨(R u40 Z2038 40),Z6130,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u63 Z3023 63),Z6846,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4196 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1323,(R Z5224 u84 84),Z1323,Z1323⟩,⟨Z2351,Z6312,Z2351,Z2351⟩,⟨(R u127 Z3249 127),(R Z6989 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z690,Z4542,Z690,Z690⟩,⟨Z1464,(R (R Z5648 u112 112) u124 124),Z1464,Z1464⟩,⟨(R u113 Z2575 113),Z6546,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3489,Z7151,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3792,Z7358,(R u1 Z41 1)⟩,⟨Z960,(R Z4855 u112 112),Z960,Z960⟩,⟨(R u38 Z1879 38),Z6027,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u40 Z2871 40),Z6749,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u86 Z276 86),Z4038,Z7683,(R u86 Z276 86)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R Z5056 u76 76) u124 124),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u108 (R u106 Z2163 106) 108),Z6168,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨Z3124,Z6886,Z3124,Z3124⟩⟩,⟨⟨(R u106 Z505 106),(R Z4250 u84 84),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1357,(R (R Z5264 u84 84) u112 112),Z1357,Z1357⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6412,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3267 63),Z7036,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z721 u94 94),(R Z4682 u107 107),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1506,Z5729,Z1506,Z1506⟩,⟨(R u113 Z2633 113),Z6580,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3542,(R Z7191 u94 94),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z88,Z3854,(R Z7441 u94 94),Z88⟩,⟨Z986,(R Z4901 u124 124),Z986,Z986⟩,⟨(R u38 Z1930 38),Z6062,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u49 Z2927 49),Z6776,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4098 u76 76) u107 107),(R Z7730 u94 94),(R u79 Z335 79)⟩,⟨Z1273,Z5112,Z1273,Z1273⟩,⟨(R u106 Z2181 106),Z6202,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3184,Z6919,Z3184,Z3184⟩⟩,⟨⟨Z586,Z4404,Z586,Z586⟩,⟨Z1394,Z5419,Z1394,Z1394⟩,⟨(R u113 Z2527 113),Z6456,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3324,Z7065,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z748 79),(R Z4718 u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5858 u107 107) u112 112) u124 124),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2700,Z6624,Z2700,Z2700⟩,⟨Z3598,(R Z7242 u94 94),Z3598,Z3598⟩⟩⟩,⟨⟨⟨Z139,Z3883,Z7591,Z139⟩,⟨Z1075,(R (R Z4934 u76 76) u84 84),Z1075,Z1075⟩,⟨(R u40 Z1978 40),Z6095,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R Z2986 u42 42),(R Z6818 u94 94),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R Z401 u104 104),Z4144,Z7793,(R Z401 u104 104)⟩,⟨Z1297,Z5171,Z1297,Z1297⟩,⟨Z2318,Z6244,Z2318,Z2318⟩,⟨Z3220,Z6965,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z648 79),Z4470,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1410,Z5539,Z1410,Z1410⟩,⟨(R u49 Z2543 49),(R Z6510 u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3413,(R Z7118 u94 94),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z766 15),(R Z4751 u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5951,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2750,Z6696,Z2750,Z2750⟩,⟨Z3641,Z7290,Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3651,Z7297,(R u1 Z5 1)⟩,⟨(R u79 Z792 79),Z4763,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5962,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u86 Z2783 86),Z6706,(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R Z164 u36 36),Z3918,Z7603,(R Z164 u36 36)⟩,⟨(R u86 Z1109 86),(R (R Z4975 u76 76) u112 112),(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨Z2015,Z6104,Z2015,Z2015⟩,⟨(R Z2991 u42 42),Z6827,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4168 u107 107),Z7815,(R u1 Z420 1)⟩,⟨Z1302,(R Z5185 u124 124),Z1302,Z1302⟩,⟨Z2329,Z6260,Z2329,Z2329⟩,⟨(R Z3228 u94 94),Z6972,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 Z660 79),Z4504,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1416,(R (R Z5573 u107 107) u112 112),Z1416,Z1416⟩,⟨(R u49 Z2548 49),(R Z6526 u94 94),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3434,(R Z7125 u94 94),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3759,Z7337,(R u65 Z28 65)⟩,⟨(R Z889 u22 22),Z4818,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u100 Z1847 100),Z6000,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u127 Z2840 127),Z6730,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z227 65),Z4002,(R Z7642 u94 94),(R u65 Z227 65)⟩,⟨(R u88 Z1159 88),(R Z5011 u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u40 (R u38 Z2046 38) 40),Z6140,(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,⟨(R u127 Z3057 127),Z6862,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4210 u84 84),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1334,(R Z5234 u84 84),Z1334,Z1334⟩,⟨(R u38 Z2362 38),Z6336,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3254 127),Z6998,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z697,(R Z4628 u107 107),Z697,Z697⟩,⟨Z1491,Z5660,Z1491,Z1491⟩,⟨(R u49 Z2595 49),Z6556,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3498,Z7173,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3810,Z7373,(R u65 Z62 65)⟩,⟨(R Z966 u84 84),Z4880,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1913,Z6035,Z1913,Z1913⟩,⟨(R u88 Z2892 88),Z6756,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R Z295 u102 102),Z4048,(R Z7691 u94 94),(R Z295 u102 102)⟩,⟨Z1236,(R (R Z5069 u84 84) u112 112),Z1236,Z1236⟩,⟨(R u106 Z2168 106),Z6184,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 Z3152 127),Z6899,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4348 u107 107),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1370,(R Z5289 u84 84),Z1370,Z1370⟩,⟨(R Z2477 u44 44),Z6426,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3272 63),Z7043,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4694 u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1516,(R Z5749 u112 112),Z1516,Z1516⟩,⟨Z2647,Z6595,Z2647,Z2647⟩,⟨Z3560,Z7223,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3863,Z7488,(R u1 Z100 1)⟩,⟨Z1037,(R Z4910 u76 76),Z1037,Z1037⟩,⟨(R u40 (R u38 Z1935 38) 40),Z6070,(R u40 (R u38 Z1935 38) 40),(R u40 (R u38 Z1935 38) 40)⟩,⟨(R u113 Z2943 113),Z6789,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4110 u76 76),Z7744,(R u79 Z346 79)⟩,⟨Z1286,(R Z5136 u124 124),Z1286,Z1286⟩,⟨(R Z2211 u44 44),Z6218,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3196,Z6928,Z3196,Z3196⟩⟩,⟨⟨(R Z591 u44 44),Z4420,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1399,(R Z5484 u112 112),Z1399,Z1399⟩,⟨(R u113 Z2532 113),Z6472,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3352,Z7095,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z754 79),Z4728,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1618,(R (R Z5869 u112 112) u124 124),Z1618,Z1618⟩,⟨(R u49 Z2718 49),Z6659,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3615,Z7249,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3704,Z7304,(R u1 Z14 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4767,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1736 u36 36) u42 42),Z5978,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u86 Z2797 86),Z6712,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u100 Z180 100),Z3970,Z7620,(R u100 Z180 100)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z4980 u76 76),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R Z2025 u104 104),Z6118,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u106 Z3008 106),(R Z6835 u94 94),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4176 u112 112),Z7849,(R u65 Z434 65)⟩,⟨Z1306,(R Z5189 u112 112),Z1306,Z1306⟩,⟨Z2342,Z6284,Z2342,Z2342⟩,⟨(R u63 Z3237 63),Z6979,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z678,Z4512,Z678,Z678⟩,⟨(R (R Z1443 u76 76) u124 124),(R (R Z5582 u112 112) u124 124),(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨(R u113 Z2568 113),Z6534,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3456,Z7133,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3763,(R Z7343 u94 94),(R u65 Z32 65)⟩,⟨Z917,Z4825,Z917,Z917⟩,⟨(R u108 (R u100 Z1858 100) 108),Z6014,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u127 Z2850 127),(R Z6737 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4018,Z7649,(R u65 Z238 65)⟩,⟨Z1168,(R (R (R Z5043 u76 76) u107 107) u112 112),Z1168,Z1168⟩,⟨Z2099,Z6154,Z2099,Z2099⟩,⟨Z3082,Z6879,Z3082,Z3082⟩⟩,⟨⟨(R Z485 u42 42),(R Z4234 u84 84),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R Z1339 u94 94),(R (R Z5245 u84 84) u124 124),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u106 Z2380 106),Z6346,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3258 127),Z7014,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z708,Z4638,Z708,Z708⟩,⟨(R Z1495 u94 94),(R Z5685 u124 124),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2610 49),Z6563,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3517,Z7180,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3829,Z7392,(R u65 Z66 65)⟩,⟨Z973,(R Z4891 u107 107),Z973,Z973⟩,⟨(R Z1922 u102 102),Z6044,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2906 u104 104),Z6762,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4064 u76 76),(R Z7696 u94 94),(R u15 Z314 15)⟩,⟨Z1257,Z5090,Z1257,Z1257⟩,⟨(R u108 (R u106 Z2174 106) 108),(R Z6192 u94 94),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u127 Z3163 127),(R Z6906 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4358,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1381,(R (R Z5303 u84 84) u112 112),Z1381,Z1381⟩,⟨(R u49 Z2515 49),Z6442,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3294 127),Z7051,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4704 u124 124),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1525 u22 22),(R (R Z5824 u107 107) u112 112),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R Z2668 u36 36),Z6600,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3578,Z7230,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3874,(R Z7578 u94 94),(R u65 Z117 65)⟩,⟨(R Z1046 u22 22),(R (R Z4919 u76 76) u124 124),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u40 (R u38 Z1939 38) 40),Z6080,(R u40 (R u38 Z1939 38) 40),(R u40 (R u38 Z1939 38) 40)⟩,⟨(R u113 Z2956 113),(R Z6807 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4124 u84 84),Z7756,(R Z374 u24 24)⟩,⟨Z1290,(R Z5144 u112 112),Z1290,Z1290⟩,⟨Z2300,Z6227,Z2300,Z2300⟩,⟨Z3200,Z6934,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z631 15),Z4450,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1403,(R Z5519 u124 124),Z1403,Z1403⟩,⟨(R u113 Z2536 113),Z6490,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3372,Z7106,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z759 15),(R Z4737 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1629,Z5879,Z1629,Z1629⟩,⟨(R u113 Z2732 113),Z6670,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3619,Z7256,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3722,(R Z7321 u94 94),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4776 u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1786 u36 36),(R Z5988 u94 94),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u63 Z2815 63),Z6716,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z200 1),Z3980,Z7629,(R u1 Z200 1)⟩,⟨Z1141,(R Z4990 u76 76),Z1141,Z1141⟩,⟨(R u40 (R u38 Z2032 38) 40),(R Z6125 u94 94),(R u40 (R u38 Z2032 38) 40),(R u40 (R u38 Z2032 38) 40)⟩,⟨(R Z3013 u124 124),Z6840,(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4184 u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1317,(R Z5211 u84 84),Z1317,Z1317⟩,⟨Z2347,Z6302,Z2347,Z2347⟩,⟨(R u63 Z3243 63),(R Z6984 u94 94),(R u63 Z3243 63),(R u63 Z3243 63)⟩⟩,⟨⟨Z685,Z4534,Z685,Z685⟩,⟨Z1447,Z5597,Z1447,Z1447⟩,⟨(R u113 Z2572 113),Z6538,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3465,Z7144,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3771,(R Z7351 u94 94),(R u1 Z38 1)⟩,⟨Z935,Z4846,Z935,Z935⟩,⟨(R (R u100 Z1867 100) u104 104),Z6024,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2860,Z6746,Z2860,Z2860⟩⟩,⟨⟨(R u38 Z262 38),Z4030,Z7665,(R u38 Z262 38)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R (R Z5052 u76 76) u112 112) u124 124),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R Z2108 u42 42),Z6164,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z3095 u44 44),Z6883,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z502,(R Z4242 u84 84),Z502,Z502⟩,⟨Z1349,(R Z5255 u84 84),Z1349,Z1349⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z6406 u94 94),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3264,Z7032,Z3264,Z3264⟩⟩,⟨⟨(R Z718 u94 94),(R Z4676 u107 107),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1501,Z5706,Z1501,Z1501⟩,⟨(R u113 Z2623 113),Z6568,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3525,Z7186,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3843,Z7396,(R u65 Z70 65)⟩,⟨Z980,(R Z4898 u112 112),Z980,Z980⟩,⟨(R u40 (R u38 Z1927 38) 40),Z6056,(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,⟨(R u49 Z2920 49),(R Z6768 u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4078 u76 76),(R Z7727 u94 94),(R u15 Z320 15)⟩,⟨Z1264,Z5104,Z1264,Z1264⟩,⟨(R u108 (R u106 Z2178 106) 108),Z6198,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z3175,Z6914,Z3175,Z3175⟩⟩,⟨⟨Z576,Z4376,Z576,Z576⟩,⟨Z1390,(R (R Z5309 u84 84) u112 112),Z1390,Z1390⟩,⟨(R u49 Z2524 49),(R Z6450 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3318,(R Z7057 u94 94),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z745 79),(R Z4712 u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5835 u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u100 Z2679 100),Z6620,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3593,Z7237,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3880,(R Z7586 u94 94),(R u65 Z128 65)⟩,⟨(R u86 Z1053 86),(R (R Z4925 u76 76) u84 84),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u38 Z1943 38),Z6090,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2966,Z6815,Z2966,Z2966⟩⟩,⟨⟨(R u88 Z391 88),Z4138,Z7766,(R u88 Z391 88)⟩,⟨Z1294,Z5167,Z1294,Z1294⟩,⟨Z2313,Z6232,Z2313,Z2313⟩,⟨Z3211,Z6959,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z645 79),(R Z4464 u124 124),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1407,Z5529,Z1407,Z1407⟩,⟨(R u113 Z2540 113),(R Z6496 u94 94),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3395,Z7115,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4747 u76 76) u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u88 Z1650 88),Z5915,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2743 113),Z6692,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3635,Z7287,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3739,Z7330,(R u65 Z24 65)⟩,⟨(R Z885 u22 22),(R Z4783 u84 84),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u100 Z1798 100),Z5994,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u63 Z2826 63),Z6723,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3992,(R Z7633 u94 94),(R u1 Z213 1)⟩,⟨(R Z1153 u24 24),(R Z5004 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u40 Z2039 40),Z6132,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u63 Z3024 63),Z6847,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z455,(R Z4200 u84 84),Z455,Z455⟩,⟨Z1324,(R Z5227 u84 84),Z1324,Z1324⟩,⟨Z2352,Z6314,Z2352,Z2352⟩,⟨(R u127 Z3250 127),(R Z6990 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z691,Z4544,Z691,Z691⟩,⟨Z1465,(R Z5650 u124 124),Z1465,Z1465⟩,⟨(R u113 Z2576 113),Z6547,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3491,Z7168,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3793,Z7359,(R u1 Z42 1)⟩,⟨Z961,Z4856,Z961,Z961⟩,⟨Z1886,Z6028,Z1886,Z1886⟩,⟨(R u40 Z2876 40),Z6751,(R u40 Z2876 40),(R u40 Z2876 40)⟩⟩,⟨⟨(R u86 Z281 86),Z4040,Z7684,(R u86 Z281 86)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z5059 u84 84),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6172,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u63 Z3127 63),Z6888,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4252 u84 84),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1363,(R Z5265 u84 84),Z1363,Z1363⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6414,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3268 63),Z7037,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z722 u94 94),(R Z4684 u107 107),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1507,Z5731,Z1507,Z1507⟩,⟨(R u113 Z2634 113),Z6587,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3543,Z7199,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3858,Z7449,(R u1 Z89 1)⟩,⟨Z990,Z4902,Z990,Z990⟩,⟨(R u38 Z1931 38),Z6063,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u49 Z2929 49),Z6777,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4100 u76 76) u107 107),(R Z7731 u94 94),(R u79 Z340 79)⟩,⟨Z1274,Z5114,Z1274,Z1274⟩,⟨(R u106 Z2182 106),Z6204,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3188,Z6920,Z3188,Z3188⟩⟩,⟨⟨(R Z587 u44 44),(R Z4406 u112 112),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1395,Z5431,Z1395,Z1395⟩,⟨(R u113 Z2528 113),Z6458,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3325,Z7066,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z749 79),(R Z4720 u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5859 u107 107) u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2701 49),Z6626,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3602,(R Z7244 u94 94),Z3602,Z3602⟩⟩⟩,⟨⟨⟨Z141,Z3884,Z7593,Z141⟩,⟨(R u88 (R u86 Z1103 86) 88),(R (R (R Z4935 u76 76) u84 84) u124 124),(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨(R u40 Z1983 40),Z6096,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2987,Z6819,Z2987,Z2987⟩⟩,⟨⟨Z406,Z4146,Z7796,Z406⟩,⟨Z1298,(R Z5178 u107 107),Z1298,Z1298⟩,⟨Z2319,Z6246,Z2319,Z2319⟩,⟨Z3224,Z6967,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z656 79),(R Z4492 u107 107),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1411,(R Z5540 u124 124),Z1411,Z1411⟩,⟨(R u49 Z2544 49),(R Z6512 u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3417,(R Z7119 u94 94),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z767 15),Z4754,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5954,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2753,Z6699,Z2753,Z2753⟩,⟨Z3642,Z7291,Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3697,Z7299,(R u1 Z6 1)⟩,⟨(R (R Z810 u76 76) u112 112),(R Z4764 u112 112),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5964,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u86 Z2788 86),Z6707,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R Z165 u36 36),(R Z3950 u107 107),Z7604,(R Z165 u36 36)⟩,⟨(R u86 Z1112 86),(R Z4976 u76 76),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2016,Z6108,Z2016,Z2016⟩,⟨(R u106 Z2997 106),Z6828,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u1 Z423 1),Z4170,Z7837,(R u1 Z423 1)⟩,⟨Z1303,Z5186,Z1303,Z1303⟩,⟨Z2330,Z6264,Z2330,Z2330⟩,⟨(R Z3229 u94 94),Z6973,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z669,(R Z4506 u124 124),Z669,Z669⟩,⟨Z1421,(R Z5577 u112 112),Z1421,Z1421⟩,⟨(R u49 Z2549 49),(R Z6528 u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3437,(R Z7126 u94 94),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3760,Z7339,(R u65 Z29 65)⟩,⟨(R u86 Z907 86),(R Z4822 u112 112),(R u86 Z907 86),(R u86 Z907 86)⟩,⟨(R u100 Z1848 100),Z6006,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u127 Z2846 127),Z6731,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z232 65),Z4006,Z7643,(R u65 Z232 65)⟩,⟨(R u88 Z1161 88),(R (R Z5032 u76 76) u112 112),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u40 Z2050 40),Z6146,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u127 Z3062 127),Z6870,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4212 u84 84),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R Z1335 u94 94),(R Z5235 u84 84),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u38 Z2363 38),Z6338,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3255 127),Z6999,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z702,Z4632,Z702,Z702⟩,⟨Z1492,(R Z5661 u124 124),Z1492,Z1492⟩,⟨(R u49 Z2596 49),Z6558,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3505,Z7176,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3813,Z7375,(R u65 Z63 65)⟩,⟨(R Z967 u84 84),(R Z4881 u124 124),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1918 u102 102),Z6036,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u88 Z2898 88),Z6758,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨Z300,(R Z4050 u76 76),(R Z7693 u94 94),Z300⟩,⟨Z1247,(R Z5070 u84 84),Z1247,Z1247⟩,⟨(R u106 Z2170 106),Z6186,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3153 127),Z6900,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4352,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1371,(R (R Z5290 u84 84) u124 124),Z1371,Z1371⟩,⟨(R u49 Z2509 49),Z6428,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3273 63),Z7045,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z733 15),(R Z4696 u112 112),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1519,(R Z5750 u124 124),Z1519,Z1519⟩,⟨Z2656,Z6596,Z2656,Z2656⟩,⟨Z3561,Z7226,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3864,(R Z7567 u94 94),(R u1 Z104 1)⟩,⟨Z1038,(R Z4916 u76 76),Z1038,Z1038⟩,⟨(R u40 (R u38 Z1936 38) 40),Z6072,(R u40 (R u38 Z1936 38) 40),(R u40 (R u38 Z1936 38) 40)⟩,⟨(R u113 Z2946 113),Z6790,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z349,(R (R Z4116 u76 76) u124 124),Z7745,Z349⟩,⟨Z1287,Z5137,Z1287,Z1287⟩,⟨(R Z2212 u44 44),Z6220,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3197,Z6929,Z3197,Z3197⟩⟩,⟨⟨Z618,Z4422,Z618,Z618⟩,⟨Z1400,(R Z5503 u112 112),Z1400,Z1400⟩,⟨(R u113 Z2533 113),Z6478,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3355,(R Z7096 u94 94),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z755 79),(R Z4732 u124 124),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1619,(R Z5870 u112 112),Z1619,Z1619⟩,⟨(R u49 Z2719 49),Z6662,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3616,Z7253,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3706,Z7305,(R u1 Z15 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4770 u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u106 (R u100 Z1752 100) 106),Z5982,(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩,⟨(R Z2800 u102 102),Z6713,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z3974 u76 76),Z7621,(R (R Z188 u76 76) u84 84)⟩,⟨(R u86 Z1121 86),(R (R Z4987 u76 76) u112 112),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R Z2027 u104 104),Z6120,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3009,(R Z6836 u94 94),Z3009,Z3009⟩⟩,⟨⟨(R u65 Z437 65),Z4178,Z7850,(R u65 Z437 65)⟩,⟨Z1307,Z5191,Z1307,Z1307⟩,⟨Z2343,Z6288,Z2343,Z2343⟩,⟨(R u63 Z3238 63),Z6980,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z679,Z4522,Z679,Z679⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R Z5583 u112 112),(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨(R u113 Z2569 113),Z6535,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3458,Z7134,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3764,(R Z7345 u94 94),(R u65 Z34 65)⟩,⟨Z922,(R Z4836 u124 124),Z922,Z922⟩,⟨(R u108 (R u100 Z1859 100) 108),Z6016,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u127 Z2852 127),Z6738,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4020,Z7650,(R u65 Z239 65)⟩,⟨Z1174,(R (R Z5047 u76 76) u112 112),Z1174,Z1174⟩,⟨(R Z2104 u42 42),Z6156,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3086,Z6880,Z3086,Z3086⟩⟩,⟨⟨Z491,(R Z4236 u84 84),Z491,Z491⟩,⟨(R Z1340 u94 94),(R Z5246 u84 84),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u106 Z2381 106),Z6348,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3260 127),Z7015,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z710,Z4640,Z710,Z710⟩,⟨(R Z1496 u94 94),Z5701,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2619,Z6564,Z2619,Z2619⟩,⟨Z3521,Z7182,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3830,Z7393,(R u65 Z67 65)⟩,⟨Z974,(R Z4894 u112 112),Z974,Z974⟩,⟨Z1923,Z6050,Z1923,Z1923⟩,⟨Z2912,Z6763,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z315 15),(R Z4068 u76 76),(R Z7708 u94 94),(R u15 Z315 15)⟩,⟨Z1259,Z5094,Z1259,Z1259⟩,⟨(R u108 (R u106 Z2175 106) 108),Z6194,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u127 Z3164 127),Z6907,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z562 u76 76) u107 107),(R Z4364 u124 124),(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨Z1382,(R Z5306 u84 84),Z1382,Z1382⟩,⟨(R u49 Z2516 49),Z6444,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3299 127),Z7052,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4706,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1526 u22 22),(R Z5828 u112 112),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R Z2670 u36 36),Z6614,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3585,Z7234,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3875,(R Z7582 u94 94),(R u65 Z118 65)⟩,⟨(R Z1048 u22 22),(R Z4920 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u40 (R u38 Z1940 38) 40),Z6086,(R u40 (R u38 Z1940 38) 40),(R u40 (R u38 Z1940 38) 40)⟩,⟨(R u113 Z2958 113),Z6808,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z380,Z4132,Z7763,Z380⟩,⟨Z1291,Z5145,Z1291,Z1291⟩,⟨Z2301,Z6228,Z2301,Z2301⟩,⟨Z3201,(R Z6935 u94 94),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z632 15),Z4452,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1404,Z5520,Z1404,Z1404⟩,⟨(R u113 Z2537 113),Z6492,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3375,(R Z7107 u94 94),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z760 15),(R Z4738 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1630 u24 24),Z5886,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2733 113),Z6671,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3620,Z7268,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3724,Z7322,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4780 u84 84) u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1788 u36 36),Z5990,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u63 Z2820 63),Z6719,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u1 Z201 1),(R Z3982 u84 84),Z7630,(R u1 Z201 1)⟩,⟨Z1142,(R Z4991 u76 76),Z1142,Z1142⟩,⟨(R u40 (R u38 Z2033 38) 40),(R Z6126 u94 94),(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,⟨Z3018,Z6844,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z449 65),Z4186,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1318,(R Z5222 u84 84),Z1318,Z1318⟩,⟨Z2348,(R Z6308 u94 94),Z2348,Z2348⟩,⟨(R u63 Z3247 63),(R Z6986 u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z688,(R Z4538 u112 112),Z688,Z688⟩,⟨Z1452,(R Z5606 u124 124),Z1452,Z1452⟩,⟨(R u113 Z2573 113),Z6539,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3467,Z7148,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3773,(R Z7352 u94 94),(R u1 Z39 1)⟩,⟨Z940,Z4848,Z940,Z940⟩,⟨Z1871,Z6025,Z1871,Z1871⟩,⟨(R u40 Z2865 40),Z6747,(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨(R u38 Z265 38),(R Z4034 u112 112),Z7674,(R u38 Z265 38)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R Z5053 u76 76) u112 112),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u106 Z2115 106),Z6166,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R Z3096 u44 44),Z6884,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4244 u84 84),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1350,(R Z5257 u84 84),Z1350,Z1350⟩,⟨Z2401,(R Z6408 u94 94),Z2401,Z2401⟩,⟨(R u63 Z3265 63),Z7033,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z719,(R (R Z4678 u107 107) u112 112),Z719,Z719⟩,⟨Z1503,(R Z5707 u124 124),Z1503,Z1503⟩,⟨(R u113 Z2624 113),Z6572,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3536,Z7187,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3847,Z7422,(R u65 Z71 65)⟩,⟨Z984,(R (R Z4899 u112 112) u124 124),Z984,Z984⟩,⟨(R u40 (R u38 Z1928 38) 40),(R Z6058 u94 94),(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,⟨(R u49 Z2921 49),Z6769,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4080 u76 76),(R Z7728 u94 94),(R u79 Z328 79)⟩,⟨Z1265,Z5110,Z1265,Z1265⟩,⟨(R u106 Z2179 106),Z6199,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3177,Z6915,Z3177,Z3177⟩⟩,⟨⟨Z577,Z4392,Z577,Z577⟩,⟨Z1392,(R (R Z5310 u84 84) u124 124),Z1392,Z1392⟩,⟨(R u113 Z2525 113),(R Z6452 u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3319,Z7058,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4714 u112 112) u124 124),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5853 u107 107) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u100 Z2685 100),Z6622,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3595,(R Z7238 u94 94),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3881,(R Z7587 u94 94),(R u65 Z129 65)⟩,⟨(R u86 Z1057 86),(R (R Z4926 u76 76) u84 84),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u38 Z1944 38),Z6092,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2976,Z6816,Z2976,Z2976⟩⟩,⟨⟨(R u88 Z393 88),Z4140,Z7767,(R u88 Z393 88)⟩,⟨Z1295,(R Z5168 u112 112),Z1295,Z1295⟩,⟨Z2314,Z6236,Z2314,Z2314⟩,⟨Z3214,(R Z6960 u94 94),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z646 79),Z4466,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1408,Z5531,Z1408,Z1408⟩,⟨Z2541,(R Z6500 u94 94),Z2541,Z2541⟩,⟨Z3397,Z7116,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z764 15),(R Z4748 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1655 u94 94),Z5918,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2744 113),Z6694,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3637,Z7288,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3741,Z7331,(R u65 Z25 65)⟩,⟨(R Z886 u22 22),(R Z4809 u112 112),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R u100 Z1801 100),Z5995,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨Z2829,Z6727,Z2829,Z2829⟩⟩,⟨⟨(R u65 Z221 65),Z3994,(R Z7639 u94 94),(R u65 Z221 65)⟩,⟨(R Z1154 u24 24),(R (R Z5008 u76 76) u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u40 Z2040 40),Z6135,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u63 Z3025 63),Z6859,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z459,(R Z4204 u84 84),Z459,Z459⟩,⟨Z1328,(R (R Z5229 u84 84) u107 107),Z1328,Z1328⟩,⟨(R u38 Z2356 38),Z6316,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3251 127),(R Z6991 u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z693,(R Z4546 u124 124),Z693,Z693⟩,⟨Z1470,(R Z5652 u124 124),Z1470,Z1470⟩,⟨(R u113 Z2577 113),Z6548,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3493,Z7169,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3794,Z7360,(R u1 Z43 1)⟩,⟨Z963,(R Z4857 u124 124),Z963,Z963⟩,⟨Z1887,Z6030,Z1887,Z1887⟩,⟨(R Z2881 u24 24),Z6752,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u86 Z285 86),(R Z4042 u124 124),Z7685,(R u86 Z285 86)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z5061 u84 84),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u108 (R u106 Z2165 106) 108),Z6174,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u63 Z3128 63),Z6889,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z512,Z4316,Z512,Z512⟩,⟨Z1364,(R (R Z5266 u84 84) u124 124),Z1364,Z1364⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6416,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3269 63),Z7040,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z723 u94 94),(R (R Z4688 u107 107) u124 124),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1510,(R (R Z5739 u107 107) u112 112),Z1510,Z1510⟩,⟨(R u113 Z2635 113),Z6588,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3553,Z7215,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3859,Z7450,(R u1 Z90 1)⟩,⟨(R Z991 u24 24),(R Z4903 u124 124),(R Z991 u24 24),(R Z991 u24 24)⟩,⟨(R u38 Z1932 38),Z6064,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u49 Z2930 49),Z6778,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4104 u76 76),(R Z7732 u94 94),(R u79 Z341 79)⟩,⟨Z1282,Z5127,Z1282,Z1282⟩,⟨(R u106 Z2187 106),Z6210,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3190,(R Z6921 u94 94),Z3190,Z3190⟩⟩,⟨⟨(R Z588 u44 44),(R Z4408 u112 112),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1396,Z5443,Z1396,Z1396⟩,⟨(R u113 Z2529 113),Z6460,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3326,Z7067,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z750 79),(R Z4722 u124 124),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5863 u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2706 49),Z6627,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3604,(R Z7245 u94 94),Z3604,Z3604⟩⟩⟩,⟨⟨⟨Z149,Z3885,Z7594,Z149⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z4936 u76 76) u84 84),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u40 Z1984 40),Z6098,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R Z2988 u42 42),Z6823,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u1 Z411 1),Z4158,Z7812,(R u1 Z411 1)⟩,⟨Z1299,(R (R Z5179 u107 107) u112 112),Z1299,Z1299⟩,⟨Z2321,Z6248,Z2321,Z2321⟩,⟨(R Z3225 u94 94),Z6969,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z657 79),Z4496,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1412,Z5541,Z1412,Z1412⟩,⟨(R u49 Z2545 49),(R Z6518 u94 94),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3418,(R Z7120 u94 94),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z768 15),Z4756,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5956,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u38 Z2767 38),Z6700,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3644,Z7292,Z3644,Z3644⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30643 ok30643)
