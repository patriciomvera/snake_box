import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s28016 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178869) (lf 1044943972181082182) (lf 57349)) (node (lf 10994736881380117200906) (lf 112160655999004) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12396644407632502259728) (lf 8265123247394833252438) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8121131061) (lf 111056043720716) (lf 8121131061) (lf 8121131061))) (node (node (lf 109960357789828) (lf 864770297587630096) (lf 109960357789828) (lf 109960357789828)) (node (lf 135802102669479) (lf 1135020364117164072) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510157849) (lf 105014501015590) (lf 6510157849) (lf 6510157849)) (node (lf 1056863) (lf 8117450179329202356244) (lf 1056863) (lf 1056863))) (node (node (lf 3556974613) (lf 100059182333976) (lf 3556974613) (lf 3556974613)) (node (lf 516151) (lf 1008905280631341108) (lf 516151) (lf 516151)) (node (lf 140752589668512) (lf 1044950569250971730) (lf 140752589668512) (lf 140752589668512)) (node (lf 3391763) (lf 101160438923306) (lf 3391763) (lf 3391763))) (node (node (lf 270359) (lf 13691191320) (lf 270359) (lf 270359)) (node (lf 44535120437257) (lf 8855365002464456196160) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449976939) (lf 990866690986704904) (lf 7449976939) (lf 7449976939)) (node (lf 3178821) (lf 882806687403638840) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597579) (lf 3359103) (lf 1597579) (lf 1597579)) (node (lf 131954281660560) (lf 1080949680529866780) (lf 131954281660560) (lf 131954281660560)) (node (lf 8929206034056095482002) (lf 105012487602184) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986896951) (lf 747678906030800916) (lf 7986896951) (lf 7986896951))) (node (node (lf 1206980094170578948) (lf 819734305072136208) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 66524279136297) (lf 837765196256067630) (lf 66524279136297) (lf 66524279136297)) (node (lf 9224371956933029675210) (lf 134153237332010) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2023615) (lf 945837292856688660) (lf 2023615) (lf 2023615))) (node (node (lf 5838659603) (lf 819754091852234776) (lf 5838659603) (lf 5838659603)) (node (lf 17248559289) (lf 8265042165009354391606) (lf 17248559289) (lf 17248559289)) (node (lf 1925315) (lf 74772159496200) (lf 1925315) (lf 1925315)) (node (lf 3162407) (lf 909835981346619434) (lf 3162407) (lf 3162407))) (node (node (lf 1564823) (lf 1135039055815114776) (lf 1564823) (lf 1564823)) (node (lf 127556839325832) (lf 981896882375311432) (lf 127556839325832) (lf 127556839325832)) (node (lf 1957999) (lf 9003056017858387312648) (lf 1957999) (lf 1957999)) (node (lf 3293515) (lf 8560235107285029503032) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1105927) (lf 105561169854499) (lf 1105927) (lf 1105927)) (node (lf 1089971177462849682) (lf 112162400288808) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 6241689621) (lf 12818137100) (lf 6241689621) (lf 6241689621)) (node (lf 113643749955258445950943288) (lf 1098959680723828756) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 9346855575561) (lf 981896878617214992) (lf 9346855575561) (lf 9346855575561)) (node (lf 105565532897460) (lf 7379535397975390371892) (lf 105565532897460) (lf 105565532897460)) (node (lf 12839492374438441861148) (lf 107764957872188) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 17249050849) (lf 7231952430489609371686) (lf 17249050849) (lf 17249050849))) (node (node (lf 3959660571) (lf 981884780365135896) (lf 3959660571) (lf 3959660571)) (node (lf 8412634141899923931268) (lf 8265006138411358617658) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 747672310303211528) (lf 1892455) (lf 1892455)) (node (lf 3408175) (lf 7231952437086679138354) (lf 3408175) (lf 3408175))) (node (node (lf 15100813469) (lf 918833290499489820) (lf 15100813469) (lf 15100813469)) (node (lf 129207314768011) (lf 1008916275747618888) (lf 129207314768011) (lf 129207314768011)) (node (lf 70926084186217) (lf 101158828195852) (lf 70926084186217) (lf 70926084186217)) (node (lf 3318163) (lf 1044943972181000252) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122313) (lf 963849490866044944) (lf 1122313) (lf 1122313)) (node (lf 134702591025331) (lf 1135012667535654952) (lf 134702591025331) (lf 134702591025331)) (node (lf 712777) (lf 860285395295158292) (lf 712777) (lf 712777)) (node (lf 2072701) (lf 7748461254658811691028) (lf 2072701) (lf 2072701))) (node (node (lf 3422773267) (lf 1134986279257047056) (lf 3422773267) (lf 3422773267)) (node (lf 35738222026781) (lf 900818889574252596) (lf 35738222026781) (lf 35738222026781)) (node (lf 1826911) (lf 107764958199876) (lf 1826911) (lf 1826911)) (node (lf 3178761) (lf 1044926379995037734) (lf 3178761) (lf 3178761))) (node (node (lf 33537051025421) (lf 1080969471201902616) (lf 33537051025421) (lf 33537051025421)) (node (lf 8486430125394151096454) (lf 1135009369001230394) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642281) (lf 9002812823478508863496) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326265) (lf 9002902918560800620594) (lf 3326265) (lf 3326265))) (node (node (lf 127005875298439) (lf 918839887569354780) (lf 127005875298439) (lf 127005875298439)) (node (lf 131405532684431) (lf 1080987069562355808) (lf 131405532684431) (lf 131405532684431)) (node (lf 7718199347) (lf 945857082320945164) (lf 7718199347) (lf 7718199347)) (node (lf 3195245) (lf 1099005860212703292) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 90119) (lf 3375481) (lf 1098989367538090058) (lf 90119)) (node (lf 11142328850567594852366) (lf 8265069172313467502620) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7718232147) (lf 8855446079352376918102) (lf 7718232147) (lf 7718232147)) (node (lf 139104664461493) (lf 120952453726220) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1006739467) (lf 1008885487810969616) (lf 1006739467) (lf 1006739467)) (node (lf 9076653869361651925158) (lf 1008926169741606952) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1794139) (lf 1098983323579875366) (lf 1794139) (lf 1794139)) (node (lf 974943) (lf 7453376399873705295892) (lf 974943) (lf 974943))) (node (node (lf 99516339626117) (lf 13690535960) (lf 99516339626117) (lf 99516339626117)) (node (lf 1564855) (lf 7084387493895012302902) (lf 1564855) (lf 1564855)) (node (lf 942183) (lf 120953527591004) (lf 942183) (lf 942183)) (node (lf 3227925) (lf 1098979471933243434) (lf 3227925) (lf 3227925))) (node (node (lf 778267) (lf 1008919572671741976) (lf 778267) (lf 778267)) (node (lf 7047094345) (lf 963875881427320896) (lf 7047094345) (lf 7047094345)) (node (lf 8255266859) (lf 7305793433487435923464) (lf 8255266859) (lf 8255266859)) (node (lf 3293509) (lf 9002893914660080746552) (lf 3293509) (lf 3293509)))) (node (node (node (lf 872488965) (lf 3506559) (lf 872488965) (lf 872488965)) (node (lf 63225878437907) (lf 864786790262095912) (lf 63225878437907) (lf 63225878437907)) (node (lf 679957) (lf 882780300131205128) (lf 679957) (lf 679957)) (node (lf 16577781975) (lf 747678909252026388) (lf 16577781975) (lf 16577781975))) (node (node (lf 5301985295) (lf 837748703581650960) (lf 5301985295) (lf 5301985295)) (node (lf 66524816023605) (lf 918844286823890990) (lf 66524816023605) (lf 66524816023605)) (node (lf 9224371956382669815962) (lf 891817741525762098) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105473) (lf 1044916484659019796) (lf 2105473) (lf 2105473))) (node (node (lf 12282159239) (lf 927840484519739416) (lf 12282159239) (lf 12282159239)) (node (lf 614467) (lf 112162400829494) (lf 614467) (lf 614467)) (node (lf 7315726437) (lf 666607514460258312) (lf 7315726437) (lf 7315726437)) (node (lf 3375401) (lf 1044946171204288554) (lf 3375401) (lf 3375401))) (node (node (lf 2214830105) (lf 837755296490520604) (lf 2214830105) (lf 2214830105)) (node (lf 12175256455500754599946) (lf 1135019269706186824) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175194347) (lf 828743699054886924) (lf 16175194347) (lf 16175194347)) (node (lf 3490127) (lf 990893080339775544) (lf 3490127) (lf 3490127)))) (node (node (node (lf 4764803079) (lf 1008923977362178134) (lf 4764803079) (lf 4764803079)) (node (lf 33538930286643) (lf 963872580610506792) (lf 33538930286643) (lf 33538930286643)) (node (lf 5839151175) (lf 107764957872140) (lf 5839151175) (lf 5839151175)) (node (lf 8255332411) (lf 7305712375291212873748) (lf 8255332411) (lf 8255332411))) (node (node (lf 10035172900632860393480) (lf 8265069165716397735952) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1531963) (lf 9297996781644673400884) (lf 1531963) (lf 1531963)) (node (lf 139103053766861) (lf 12818448444) (lf 139103053766861) (lf 139103053766861)) (node (lf 17248821441) (lf 9002839861568947552294) (lf 17248821441) (lf 17248821441))) (node (node (lf 10537361555) (lf 864793387331960856) (lf 10537361555) (lf 10537361555)) (node (lf 98531217821735768226848834) (lf 9298059835337991585850) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040927463) (lf 828737101985300488) (lf 16040927463) (lf 16040927463)) (node (lf 3162419) (lf 8560118010396182773810) (lf 3162419) (lf 3162419))) (node (node (lf 1008911880453062800) (lf 810733702887145500) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 8634058124478159274122) (lf 981897982155374670) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13577380161132323209296) (lf 127550328487948) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3490145) (lf 1098989367538040892) (lf 3490145) (lf 3490145)))) (node (node (node (lf 40134926082057) (lf 79172890460176) (lf 40134926082057) (lf 40134926082057)) (node (lf 12416622741) (lf 1080973869248479272) (lf 12416622741) (lf 12416622741)) (node (lf 8120967255) (lf 882810540257738772) (lf 8120967255) (lf 8120967255)) (node (lf 68727329235005) (lf 9002839851673342902292) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10403094675) (lf 864776894657298456) (lf 10403094675) (lf 10403094675)) (node (lf 68723570860061) (lf 1008918478797406260) (lf 68723570860061) (lf 68723570860061)) (node (lf 778319) (lf 108858027147334) (lf 778319) (lf 778319)) (node (lf 3293449) (lf 8560280133385698639910) (lf 3293449) (lf 3293449))) (node (node (lf 33537050976269) (lf 927851479636181016) (lf 33537050976269) (lf 33537050976269)) (node (lf 44535120453701) (lf 8265042170506912530496) (lf 44535120453701) (lf 44535120453701)) (node (lf 108807456308923179341512744) (lf 7453313342881852227592) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3178813) (lf 9003056040948131495986) (lf 3178813) (lf 3178813))) (node (node (lf 126456052375686) (lf 864776898415689756) (lf 126456052375686) (lf 126456052375686)) (node (lf 1071978770998018190) (lf 138552156323960) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16443662547) (lf 1098979471933243404) (lf 16443662547) (lf 16443662547)) (node (lf 3342701) (lf 1044942872669454404) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 1106053) (lf 3473785) (lf 1099005860212703312) (lf 1106053)) (node (lf 1071961176664227982) (lf 8265105201110486532124) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 133605361377491) (lf 8855446081551400173658) (lf 133605361377491) (lf 133605361377491)) (node (lf 134706416615604) (lf 1044956066809085964) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 5033517067) (lf 918829991159250960) (lf 5033517067) (lf 5033517067)) (node (lf 1515577) (lf 1135030259721961512) (lf 1515577) (lf 1515577)) (node (lf 104576584825608357357895706) (lf 105015708942378) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105591) (lf 909808495837659156) (lf 2105591) (lf 2105591))) (node (node (lf 98966046916740) (lf 123151745089560) (lf 98966046916740) (lf 98966046916740)) (node (lf 70922862567481) (lf 7379562420672666271798) (lf 70922862567481) (lf 70922862567481)) (node (lf 1892581) (lf 1099005865245966440) (lf 1892581) (lf 1892581)) (node (lf 3375389) (lf 120952453562410) (lf 3375389) (lf 3375389))) (node (node (lf 1319067) (lf 1008923970718318616) (lf 1319067) (lf 1319067)) (node (lf 128106595147973) (lf 8855446067257749012544) (lf 128106595147973) (lf 128106595147973)) (node (lf 137454927306954) (lf 9002893888271801679880) (lf 137454927306954) (lf 137454927306954)) (node (lf 3227975) (lf 9002902921859335503928) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630618117) (lf 4496621592) (lf 4630618117) (lf 4630618117)) (node (lf 92487031319405306755432466) (lf 900818886352863272) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 7852417045) (lf 1044940126038065160) (lf 7852417045) (lf 7852417045)) (node (lf 66528440295481) (lf 81367887331348) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 13892722831) (lf 864770301345923088) (lf 13892722831) (lf 13892722831)) (node (lf 35737953443865) (lf 112161863958574) (lf 35737953443865) (lf 35737953443865)) (node (lf 53332555816989) (lf 1098983324385181746) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658067521) (lf 909818389160345638) (lf 8658067521) (lf 8658067521))) (node (node (lf 18143619751945) (lf 1080962874132037656) (lf 18143619751945) (lf 18143619751945)) (node (lf 1663171) (lf 8855401025763917086774) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 7231790284410349322248) (lf 7315693637) (lf 7315693637)) (node (lf 3522857) (lf 127550328799274) (lf 3522857) (lf 3522857))) (node (node (lf 2214797329) (lf 1080949679992406044) (lf 2214797329) (lf 2214797329)) (node (lf 129206509478091) (lf 9298086864632337252424) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040943823) (lf 81369229328396) (lf 16040943823) (lf 16040943823)) (node (lf 3293521) (lf 1098979471933669432) (lf 3293521) (lf 3293521)))) (node (node (node (lf 11208302727) (lf 79167521751056) (lf 11208302727) (lf 11208302727)) (node (lf 64325524299827) (lf 1135009369000722472) (lf 64325524299827) (lf 64325524299827)) (node (lf 118211661586583) (lf 127556167467020) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980599003) (lf 8560090972305744085012) (lf 16980599003) (lf 16980599003))) (node (node (lf 10805715081) (lf 963849493148254224) (lf 10805715081) (lf 10805715081)) (node (lf 67623924949035) (lf 7896071253637961613364) (lf 67623924949035) (lf 67623924949035)) (node (lf 123709890863261) (lf 12818677820) (lf 123709890863261) (lf 123709890863261)) (node (lf 3195139) (lf 1044926379994873894) (lf 3195139) (lf 3195139))) (node (node (lf 12550627475) (lf 102262634922008) (lf 12550627475) (lf 12550627475)) (node (lf 118211393167559) (lf 8265105217603160948794) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040911047) (lf 74772159741960) (lf 16040911047) (lf 16040911047)) (node (lf 3326259) (lf 97861904072754) (lf 3326259) (lf 3326259))) (node (node (lf 1482885) (lf 9297978754052024352796) (lf 1482885) (lf 1482885)) (node (lf 14765629642) (lf 1135020369486250062) (lf 14765629642) (lf 14765629642)) (node (lf 1990771) (lf 97861903990796) (lf 1990771) (lf 1990771)) (node (lf 3309923) (lf 7248412732) (lf 3309923) (lf 3309923)))) (node (node (node (lf 79791760605869319544422404) (lf 7084252365015470014480) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1499191) (lf 117661435084840) (lf 1499191) (lf 1499191)) (node (lf 8120885273) (lf 1044940126843371540) (lf 8120885273) (lf 8120885273)) (node (lf 114852675792889672121417788) (lf 945837291111677972) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14161207443) (lf 963856087935844376) (lf 14161207443) (lf 14161207443)) (node (lf 68723570810909) (lf 7896134304032744914996) (lf 68723570810909) (lf 68723570810909)) (node (lf 1827023) (lf 111057922941002) (lf 1827023) (lf 1827023)) (node (lf 3244301) (lf 828760191729549354) (lf 3244301) (lf 3244301))) (node (node (lf 85837127663781805736280084) (lf 1080973869248479256) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 5436416071) (lf 927853686309896256) (lf 5436416071) (lf 5436416071)) (node (lf 132506789388489) (lf 8560117987306438590472) (lf 132506789388489) (lf 132506789388489)) (node (lf 3350935) (lf 909828284765143096) (lf 3350935) (lf 3350935))) (node (node (lf 57727112241161) (lf 8043681221830785957916) (lf 57727112241161) (lf 57727112241161)) (node (lf 62128917192783) (lf 9298122896727891165262) (lf 62128917192783) (lf 62128917192783)) (node (lf 16846315731) (lf 127550328635404) (lf 16846315731) (lf 16846315731)) (node (lf 3457393) (lf 8560235113882099269700) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1138823) (lf 3375485) (lf 1099005860212736104) (lf 1138823)) (node (lf 1581201) (lf 9298140883638609985564) (lf 1581201) (lf 1581201)) (node (lf 1089990970954113218) (lf 9298239996915272777818) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8121147507) (lf 1099005860212703244) (lf 8121147507) (lf 8121147507))) (node (node (lf 15944059559941) (lf 8855247882485865283600) (lf 15944059559941) (lf 15944059559941)) (node (lf 35737953558569) (lf 810743598491795502) (lf 35737953558569) (lf 35737953558569)) (node (lf 138003542139083) (lf 111063492804650) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056439) (lf 81371108868116) (lf 2056439) (lf 2056439))) (node (node (lf 1677910035) (lf 112161863352344) (lf 1677910035) (lf 1677910035)) (node (lf 96718788228421268288241696) (lf 864791192066850870) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925351) (lf 747672307484426248) (lf 1925351) (lf 1925351)) (node (lf 3522845) (lf 107757508788266) (lf 3522845) (lf 3522845))) (node (node (lf 1269911) (lf 119854821228568) (lf 1269911) (lf 1269911)) (node (lf 127556839325892) (lf 9298239982621621616704) (lf 127556839325892) (lf 127556839325892)) (node (lf 1639371844329750628) (lf 74774039101448) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3162443) (lf 990893079265935416) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221568645) (lf 13087211544) (lf 13221568645) (lf 13221568645)) (node (lf 102816485367955) (lf 1135006070465789992) (lf 102816485367955) (lf 102816485367955)) (node (lf 958533) (lf 1098983321566609416) (lf 958533) (lf 958533)) (node (lf 8121131065) (lf 81369229508628) (lf 8121131065) (lf 8121131065))) (node (node (lf 13892706439) (lf 8265042144118633463824) (lf 13892706439) (lf 13892706439)) (node (lf 94300641405253634983526424) (lf 6863008549512073887796) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 8389402717) (lf 105015709139000) (lf 8389402717) (lf 8389402717)) (node (lf 8657969249) (lf 6789203551122010554406) (lf 8657969249) (lf 8657969249))) (node (node (lf 2214797321) (lf 864791188308672536) (lf 2214797321) (lf 2214797321)) (node (lf 125907840344261) (lf 1135007169977974838) (lf 125907840344261) (lf 125907840344261)) (node (lf 1908965) (lf 666607518889443336) (lf 1908965) (lf 1908965)) (node (lf 3260715) (lf 1098999263142838314) (lf 3260715) (lf 3260715))) (node (node (lf 6509830161) (lf 8264925057125391384604) (lf 6509830161) (lf 6509830161)) (node (lf 129206375243915) (lf 8855419050058031251528) (lf 129206375243915) (lf 129206375243915)) (node (lf 16040714415) (lf 828753594659684364) (lf 16040714415) (lf 16040714415)) (node (lf 3359067) (lf 107759387836476) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11208417415) (lf 864770297587499024) (lf 11208417415) (lf 11208417415)) (node (lf 64325255864341) (lf 963875879145439272) (lf 64325255864341) (lf 64325255864341)) (node (lf 1108007568553951382) (lf 134148203995148) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846250203) (lf 7231952420594004721684) (lf 16846250203) (lf 16846250203))) (node (node (lf 3422724115) (lf 8855446040869469945872) (lf 3422724115) (lf 3422724115)) (node (lf 137451705688242) (lf 9298023803242437673012) (lf 137451705688242) (lf 137451705688242)) (node (lf 1008927827197264028) (lf 945863686705791044) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3293443) (lf 882796793678037030) (lf 3293443) (lf 3293443))) (node (node (lf 14698373275) (lf 927847081589604376) (lf 14698373275) (lf 14698373275)) (node (lf 118210990497927) (lf 1008908579166224442) (lf 118210990497927) (lf 118210990497927)) (node (lf 15503777959) (lf 801715504489578504) (lf 15503777959) (lf 15503777959)) (node (lf 3506487) (lf 882803388868755506) (lf 3506487) (lf 3506487))) (node (node (lf 30239724216359) (lf 8855274910680699322396) (lf 30239724216359) (lf 30239724216359)) (node (lf 100949364644900102929465358) (lf 117661435363414) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7986896979) (lf 882806686598234124) (lf 7986896979) (lf 7986896979)) (node (lf 3228009) (lf 1044956066809086012) (lf 3228009) (lf 3228009)))) (node (node (node (lf 110510650499205) (lf 8264843985735028801552) (lf 110510650499205) (lf 110510650499205)) (node (lf 93696104730989123407757334) (lf 963883575726948392) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 991305) (lf 1098959680724262932) (lf 991305) (lf 991305)) (node (lf 140754468946164) (lf 7305793440084505690132) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 7748434236364146507923) (lf 85769960259608) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11658900736126696718364) (lf 963869284357554228) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 141302345474209) (lf 127550328922192) (lf 141302345474209) (lf 141302345474209)) (node (lf 3440913) (lf 101159096746026) (lf 3440913) (lf 3440913))) (node (node (lf 87971467575444) (lf 117661435084824) (lf 87971467575444) (lf 87971467575444)) (node (lf 4899528713) (lf 112163071918144) (lf 4899528713) (lf 4899528713)) (node (lf 128108541542600) (lf 891787497708158984) (lf 128108541542600) (lf 128108541542600)) (node (lf 3473729) (lf 1044936275599523896) (lf 3473729) (lf 3473729))) (node (node (lf 10920940896786378440712) (lf 9298059818845317169180) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 53331750363153) (lf 9298140911126400680014) (lf 53331750363153) (lf 53331750363153)) (node (lf 8389566579) (lf 1044942872669356044) (lf 8389566579) (lf 8389566579)) (node (lf 3391859) (lf 9003002007648207601732) (lf 3391859) (lf 3391859)))))) (node (node (node (node (node (lf 90117) (lf 3277173) (lf 108858899562566) (lf 90117)) (node (lf 1433647) (lf 1135019266753396764) (lf 1433647) (lf 1433647)) (node (lf 12396716465226540187664) (lf 8855419057754612645974) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8389566517) (lf 1044946171204288524) (lf 8389566517) (lf 8389566517))) (node (node (lf 109960827576454) (lf 900799095143464976) (lf 109960827576454) (lf 109960827576454)) (node (lf 100617327796375) (lf 981902372551442472) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120967193) (lf 882810541465698342) (lf 8120967193) (lf 8120967193)) (node (lf 1007735) (lf 8560172037099036901396) (lf 1007735) (lf 1007735))) (node (node (lf 3557007381) (lf 102258474024984) (lf 3557007381) (lf 3557007381)) (node (lf 516143) (lf 1080962874669400116) (lf 516143) (lf 516143)) (node (lf 876645) (lf 115455969452114) (lf 876645) (lf 876645)) (node (lf 3490067) (lf 990893079265738794) (lf 3490067) (lf 3490067))) (node (node (lf 778273) (lf 138552156323864) (lf 778273) (lf 778273)) (node (lf 7047028805) (lf 927847084408291392) (lf 7047028805) (lf 7047028805)) (node (lf 8255283307) (lf 1044909887320457224) (lf 8255283307) (lf 8255283307)) (node (lf 3195205) (lf 7748515317645549535288) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (node (lf 1466419) (lf 9298239962830412316700) (lf 1466419) (lf 1466419)) (node (lf 761939) (lf 860285394489851912) (lf 761939) (lf 761939)) (node (lf 7986667575) (lf 7231871355800711905300) (lf 7986667575) (lf 7986667575))) (node (node (lf 1206980094371930116) (lf 7084387473004291375120) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 66524279136281) (lf 9297996778346138517550) (lf 66524279136281) (lf 66524279136281)) (node (lf 8191345281055680184474) (lf 134148203995178) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1958111) (lf 9002956945263654748180) (lf 1958111) (lf 1958111))) (node (node (lf 5838921751) (lf 864790088797028376) (lf 5838921751) (lf 5838921751)) (node (lf 1153027620231119008) (lf 8855337975369133785142) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1990851) (lf 990866690986311688) (lf 1990851) (lf 1990851)) (node (lf 3211559) (lf 111056043720746) (lf 3211559) (lf 3211559))) (node (node (lf 1564815) (lf 138546787581976) (lf 1564815) (lf 1564815)) (node (lf 127556839309448) (lf 1008918480139583560) (lf 127556839309448) (lf 127556839309448)) (node (lf 7584211023) (lf 1098953083654602760) (lf 7584211023) (lf 7584211023)) (node (lf 3342667) (lf 945857084065988664) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1006706695) (lf 105561169879104) (lf 1006706695) (lf 1006706695)) (node (lf 1089973376486105234) (lf 100063611633704) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 7852498965) (lf 105015306240012) (lf 7852498965) (lf 7852498965)) (node (lf 2056315) (lf 6789203541226405904404) (lf 2056315) (lf 2056315))) (node (node (lf 44531361898509) (lf 1008918476381487120) (lf 44531361898509) (lf 44531361898509)) (node (lf 12416630964) (lf 918836590645035060) (lf 12416630964) (lf 12416630964)) (node (lf 123709890977997) (lf 107758515421244) (lf 123709890977997) (lf 123709890977997)) (node (lf 17249050817) (lf 828753596270444582) (lf 17249050817) (lf 17249050817))) (node (node (lf 6107144219) (lf 1008906378532012056) (lf 6107144219) (lf 6107144219)) (node (lf 1026930679425286276) (lf 8855301948771138011194) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047274567) (lf 8117315064743311228936) (lf 7047274567) (lf 7047274567)) (node (lf 3440943) (lf 7305739413381651562546) (lf 3440943) (lf 3440943))) (node (node (lf 12953329809) (lf 7896017197248293535772) (lf 12953329809) (lf 12953329809)) (node (lf 8634058124478226456770) (lf 9298167929425630068808) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 62129722695761) (lf 107756703268876) (lf 62129722695761) (lf 62129722695761)) (node (lf 3375457) (lf 1098987168514752572) (lf 3375457) (lf 3375457)))) (node (node (node (lf 22541666230281) (lf 981863889643962384) (lf 22541666230281) (lf 22541666230281)) (node (lf 12148170901) (lf 112163608395816) (lf 12148170901) (lf 12148170901)) (node (lf 991319) (lf 801722103908155412) (lf 991319) (lf 991319)) (node (lf 70926889558077) (lf 8117396136133673811988) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 5570453523) (lf 85764591550488) (lf 5570453523) (lf 5570453523)) (node (lf 68723839311931) (lf 9298059832039456702516) (lf 68723839311931) (lf 68723839311931)) (node (lf 794719) (lf 107759388057668) (lf 794719) (lf 794719)) (node (lf 3211529) (lf 91266713518118) (lf 3211529) (lf 3211529))) (node (node (lf 18143888187405) (lf 105561169854488) (lf 18143888187405) (lf 18143888187405)) (node (lf 8486466154191170060422) (lf 918844288031850560) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129453998121) (lf 828737102253850632) (lf 62129453998121) (lf 62129453998121)) (node (lf 3359035) (lf 1044932977064804402) (lf 3359035) (lf 3359035))) (node (node (lf 100067236438150) (lf 7600923335263932383260) (lf 100067236438150) (lf 100067236438150)) (node (lf 1071978770998051014) (lf 123158993502304) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 111830139851395719213236274) (lf 990893079265738764) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (node (lf 3244397) (lf 134148204101692) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 155655) (lf 3408249) (lf 120953527566416) (lf 155655)) (node (lf 11142328850567594819598) (lf 8855364982673246896156) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 63228026216531) (lf 1008923972329013334) (lf 63228026216531) (lf 63228026216531)) (node (lf 138554908754148) (lf 127550328799244) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1812045835) (lf 1080943082922639376) (lf 1812045835) (lf 1812045835)) (node (lf 9076653869361651925142) (lf 119854821228584) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608357357961290) (lf 1098969576328912934) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 909407) (lf 891794097328144404) (lf 909407) (lf 909407))) (node (node (lf 810733704834072708) (lf 113254932480024) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1564847) (lf 8264979114614571089974) (lf 1564847) (lf 1564847)) (node (lf 942187) (lf 1098999263142862940) (lf 942187) (lf 942187)) (node (lf 3277077) (lf 107756703416362) (lf 3277077) (lf 3277077))) (node (node (lf 188431) (lf 1080977167783411736) (lf 188431) (lf 188431)) (node (lf 5436416009) (lf 9298122889031309770816) (lf 5436416009) (lf 5436416009)) (node (lf 7181262891) (lf 882780299124572168) (lf 7181262891) (lf 7181262891)) (node (lf 3342661) (lf 891813886658396216) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1409359877) (lf 3539327) (lf 1409359877) (lf 1409359877)) (node (lf 92484965266054652776169490) (lf 95665565057064) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 6241804309) (lf 891787499385962504) (lf 6241804309) (lf 6241804309)) (node (lf 16577781943) (lf 9002758786880050085908) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731956875) (lf 9297996761853464100880) (lf 9731956875) (lf 9731956875)) (node (lf 31339638497305) (lf 8265042160611307880494) (lf 31339638497305) (lf 31339638497305)) (node (lf 1810525) (lf 97862910869554) (lf 1810525) (lf 1810525)) (node (lf 8658067577) (lf 9003056024455457079316) (lf 8658067577) (lf 8658067577))) (node (node (lf 14429642887) (lf 963869282075574296) (lf 14429642887) (lf 14429642887)) (node (lf 680003) (lf 8265069186607118663734) (lf 680003) (lf 680003)) (node (lf 7852597349) (lf 6567707497755597504520) (lf 7852597349) (lf 7852597349)) (node (lf 3424553) (lf 111057922768938) (lf 3424553) (lf 3424553))) (node (node (lf 2214830097) (lf 864776894657396764) (lf 2214830097) (lf 2214830097)) (node (lf 12175328513094792527882) (lf 8265069196502723313736) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194343) (lf 81367887151116) (lf 16175194343) (lf 16175194343)) (node (lf 3178833) (lf 9003002001051137835064) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4765048839) (lf 117660831383638) (lf 4765048839) (lf 4765048839)) (node (lf 31339638579221) (lf 1008908577555300392) (lf 31339638579221) (lf 31339638579221)) (node (lf 5839151127) (lf 6375997452) (lf 5839151127) (lf 5839151127)) (node (lf 8255135803) (lf 7453286327881157722132) (lf 8255135803) (lf 8255135803))) (node (node (lf 10035389081661512728588) (lf 8855364976076177129488) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 33539064487979) (lf 7379562419573154644020) (lf 33539064487979) (lf 33539064487979)) (node (lf 121510733389981) (lf 6375997500) (lf 121510733389981) (lf 121510733389981)) (node (lf 1157563658807279808) (lf 882796790993616934) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 10537361547) (lf 112162668757016) (lf 10537361547) (lf 10537361547)) (node (lf 98530627489893313900199942) (lf 1080976073238118458) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16577798375) (lf 74770817564680) (lf 16577798375) (lf 16577798375)) (node (lf 3227955) (lf 828760195219259442) (lf 3227955) (lf 3227955))) (node (node (lf 319523) (lf 9297969746852769595420) (lf 319523) (lf 319523)) (node (lf 121509793849541) (lf 1008919579919646798) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175194345) (lf 134148203560972) (lf 16175194345) (lf 16175194345)) (node (lf 3514795) (lf 115454224498748) (lf 3514795) (lf 3514795)))) (node (node (node (lf 79790579942186610048679940) (lf 1134986279256260624) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 16443187381) (lf 109959216431144) (lf 16443187381) (lf 16443187381)) (node (lf 6510272537) (lf 81370236452884) (lf 6510272537) (lf 6510272537)) (node (lf 68726792364093) (lf 882786895388966932) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12013707411) (lf 900805692213133336) (lf 12013707411) (lf 12013707411)) (node (lf 35738221977629) (lf 1080976072835465268) (lf 35738221977629) (lf 35738221977629)) (node (lf 1843423) (lf 108858899685446) (lf 1843423) (lf 1843423)) (node (lf 3326217) (lf 1044926380263669798) (lf 3326217) (lf 3326217))) (node (node (lf 51129237020685) (lf 963880277192015896) (lf 51129237020685) (lf 51129237020685)) (node (lf 4899528773) (lf 8855337980866691924032) (lf 4899528773) (lf 4899528773)) (node (lf 108807751456828358694338600) (lf 828737103596027912) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3277117) (lf 1098976173398786098) (lf 3277117) (lf 3277117))) (node (node (lf 1035927981531652230) (lf 9298023790048298139676) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 53331750412361) (lf 8265105228598277226574) (lf 53331750412361) (lf 53331750412361)) (node (lf 16443662515) (lf 107756703416332) (lf 16443662515) (lf 16443662515)) (node (lf 3285391) (lf 107759387934788) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138821) (lf 3539321) (lf 134148204101712) (lf 1138821)) (node (lf 1581231) (lf 8855401011470265925660) (lf 1581231) (lf 1581231)) (node (lf 120410953375891) (lf 1008926171352268890) (lf 120410953375891) (lf 120410953375891)) (node (lf 1135041812513980596) (lf 120953527566348) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 13624369291) (lf 7084360451406527102992) (lf 13624369291) (lf 13624369291)) (node (lf 31339772813353) (lf 131949449314344) (lf 31339772813353) (lf 31339772813353)) (node (lf 121510733439179) (lf 12818284586) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105583) (lf 9002920916466635718676) (lf 2105583) (lf 2105583))) (node (node (lf 810733704834072708) (lf 131948911853592) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 70922862567457) (lf 918839889314185270) (lf 70922862567457) (lf 70922862567457)) (node (lf 1925349) (lf 1099005860212703327) (lf 1925349) (lf 1925349)) (node (lf 3391773) (lf 127550328635434) (lf 3391773) (lf 3391773))) (node (node (lf 1319063) (lf 117655797940248) (lf 1319063) (lf 1319063)) (node (lf 110514274869385) (lf 1008911877701107776) (lf 110514274869385) (lf 110514274869385)) (node (lf 68727060930667) (lf 891787498379329544) (lf 68727060930667) (lf 68727060930667)) (node (lf 3260743) (lf 909828287046959160) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630683653) (lf 13691805720) (lf 4630683653) (lf 4630683653)) (node (lf 102816619602099) (lf 963869282075574312) (lf 102816619602099) (lf 102816619602099)) (node (lf 761925) (lf 1044909887320743944) (lf 761925) (lf 761925)) (node (lf 70926621122665) (lf 882786895388819476) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 11745222795) (lf 9298023783451228373008) (lf 11745222795) (lf 11745222795)) (node (lf 66524816023593) (lf 8265123225404600696878) (lf 66524816023593) (lf 66524816023593)) (node (lf 8389369947) (lf 1098976173398679602) (lf 8389369947) (lf 8389369947)) (node (lf 8658034801) (lf 91264834158630) (lf 8658034801) (lf 8658034801))) (node (node (lf 31337759285257) (lf 98964099989528) (lf 31337759285257) (lf 31337759285257)) (node (lf 1728707) (lf 8265123229802647207990) (lf 1728707) (lf 1728707)) (node (lf 7852564549) (lf 666607517010395144) (lf 7852564549) (lf 7852564549)) (node (lf 3162411) (lf 7248412714) (lf 3162411) (lf 3162411))) (node (node (lf 4362346521) (lf 85769960357916) (lf 4362346521) (lf 4362346521)) (node (lf 113813212455051) (lf 8265105225299742343240) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040943791) (lf 1044916484389896204) (lf 16040943791) (lf 16040943791)) (node (lf 3342673) (lf 891820483057057852) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13355786375) (lf 810727101253746704) (lf 13355786375) (lf 13355786375)) (node (lf 64324987412501) (lf 900825483422728232) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804116066455) (lf 12818677772) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980598971) (lf 801722104780570644) (lf 16980598971) (lf 16980598971))) (node (node (lf 87970662170760) (lf 8265123208911926280208) (lf 87970662170760) (lf 87970662170760)) (node (lf 94905178124558541550665754) (lf 8265006135112823734324) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103322218653) (lf 134148203995196) (lf 139103322218653) (lf 139103322218653)) (node (lf 3219847) (lf 91266713354278) (lf 3219847) (lf 3219847))) (node (node (lf 14698111123) (lf 1135009369000722456) (lf 14698111123) (lf 14698111123)) (node (lf 127007486189767) (lf 8855401027962940342330) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040911015) (lf 1044909887320309768) (lf 16040911015) (lf 16040911015)) (node (lf 3375413) (lf 1044932977064640562) (lf 3375413) (lf 3375413))) (node (node (lf 1876149) (lf 7084387479601361141788) (lf 1876149) (lf 1876149)) (node (lf 14765629636) (lf 981902380201885782) (lf 14765629636) (lf 14765629636)) (node (lf 7986913395) (lf 1044932977064558604) (lf 7986913395) (lf 7986913395)) (node (lf 3342691) (lf 134148203872316) (lf 3342691) (lf 3342691)))) (node (node (node (lf 79791760605869320014209030) (lf 7379400270195359711248) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 31339772796967) (lf 123158993305640) (lf 31339772796967) (lf 31339772796967)) (node (lf 794697) (lf 1044916484390510612) (lf 794697) (lf 794697)) (node (lf 139105067245789) (lf 1044916484390223892) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12013756563) (lf 981870486713761816) (lf 12013756563) (lf 12013756563)) (node (lf 11658630518499585720348) (lf 927840487338524724) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1843297) (lf 1098989367538212938) (lf 1843297) (lf 1843297)) (node (lf 3260685) (lf 882803388063301674) (lf 3260685) (lf 3260685))) (node (node (lf 85837127663781805736280076) (lf 109959216431128) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 57729796874311) (lf 963882483328925760) (lf 57729796874311) (lf 57729796874311)) (node (lf 1080992019110461640) (lf 828737105475076104) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3375425) (lf 101160438956088) (lf 3375425) (lf 3375425))) (node (node (lf 57728185999369) (lf 8265042150715703230492) (lf 57728185999369) (lf 57728185999369)) (node (lf 53331750412305) (lf 8265123242996786741326) (lf 53331750412305) (lf 53331750412305)) (node (lf 16846315699) (lf 7248248844) (lf 16846315699) (lf 16846315699)) (node (lf 3482023) (lf 945863681135755332) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204359) (lf 3391869) (lf 1204359) (lf 1204359)) (node (lf 1974465) (lf 8855446047466539712540) (lf 1974465) (lf 1974465)) (node (lf 981902380672499858) (lf 1080987063925211232) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121147479) (lf 134148204101644) (lf 8121147479) (lf 8121147479))) (node (node (lf 9887580933094851559428) (lf 810727105817378832) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 35737953558553) (lf 6863008546213539004462) (lf 35737953558553) (lf 35737953558553)) (node (lf 121510733373595) (lf 6375997482) (lf 121510733373595) (lf 121510733373595)) (node (lf 2056431) (lf 1098959680724140052) (lf 2056431) (lf 2056431))) (node (node (lf 1677910023) (lf 1008901980485435416) (lf 1677910023) (lf 1677910023)) (node (lf 11806492703664705601568) (lf 9298023804341949300790) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1990887) (lf 828737101985054728) (lf 1990887) (lf 1990887)) (node (lf 3359007) (lf 1044942872669356074) (lf 3359007) (lf 3359007))) (node (node (lf 1269903) (lf 1080987063388209176) (lf 1269903) (lf 1269903)) (node (lf 110514207752328) (lf 1135012667536113728) (lf 110514207752328) (lf 110514207752328)) (node (lf 1639378441600868458) (lf 1098953083654373384) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3195211) (lf 1044936275599687736) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1220741) (lf 810733699330375708) (lf 1220741) (lf 1220741)) (node (lf 133603213615283) (lf 837769590141796392) (lf 133603213615283) (lf 133603213615283)) (node (lf 565269) (lf 1098953083654496264) (lf 565269) (lf 565269)) (node (lf 8658034793) (lf 990873288056324116) (lf 8658034793) (lf 8658034793))) (node (node (lf 13892968591) (lf 8855337954478412857360) (lf 13892968591) (lf 13892968591)) (node (lf 94300641436780481642561560) (lf 7379517383576880857140) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 6510321693) (lf 101161445752888) (lf 6510321693) (lf 6510321693)) (node (lf 8657969217) (lf 801731998506172454) (lf 8657969217) (lf 8657969217))) (node (node (lf 3825410057) (lf 900819985864507416) (lf 3825410057) (lf 3825410057)) (node (lf 112713432342661) (lf 7379562422871689527354) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443547845) (lf 9002677715489687502856) (lf 16443547845) (lf 16443547845)) (node (lf 3309867) (lf 1099005860212703274) (lf 3309867) (lf 3309867))) (node (node (lf 6510092321) (lf 6862999529118679597084) (lf 6510092321) (lf 6510092321)) (node (lf 129207314800843) (lf 981894677983346760) (lf 129207314800843) (lf 129207314800843)) (node (lf 8855513644349823500462) (lf 91264834125836) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3391835) (lf 1098986069003108412) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13355901063) (lf 900799095143333904) (lf 13355901063) (lf 13355901063)) (node (lf 64325524299797) (lf 1008911876090232872) (lf 64325524299797) (lf 64325524299797)) (node (lf 1108007568553853078) (lf 860278798225293332) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16846250171) (lf 7305739396888977145876) (lf 16846250171) (lf 16846250171))) (node (node (lf 5570207763) (lf 1008885489422041104) (lf 5570207763) (lf 5570207763)) (node (lf 1126004372998078618) (lf 918844287226544180) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1135030266232520860) (lf 945863680263340100) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3318163) (lf 9002893904764476096550) (lf 3318163) (lf 3318163))) (node (node (lf 8043618171440365453450) (lf 963875879145439256) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 127008023109831) (lf 9298167921729048674362) (lf 127008023109831) (lf 127008023109831)) (node (lf 9076870068535266164902) (lf 7231925392399170682888) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522871) (lf 8560172053591711318066) (lf 3522871) (lf 3522871))) (node (node (lf 88859811120682653817520134) (lf 837755300651417628) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100949364644900102929432590) (lf 1135024767532761174) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7986896947) (lf 891813885987192844) (lf 7986896947) (lf 7986896947)) (node (lf 3309929) (lf 120953527566396) (lf 3309929) (lf 3309929)))) (node (node (node (lf 79174032212100) (lf 8855139796094808195088) (lf 79174032212100) (lf 79174032212100)) (node (lf 101717107957927) (lf 1008919572671741992) (lf 101717107957927) (lf 101717107957927)) (node (lf 598041) (lf 105014500868134) (lf 598041) (lf 598041)) (node (lf 140754468946140) (lf 7453367392674450538516) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 1220629) (lf 1134992876326060056) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 9298122882434240004148) (lf 1564735) (lf 1564735)) (node (lf 140752589668572) (lf 7248535632) (lf 140752589668572) (lf 140752589668572)) (node (lf 3457297) (lf 882806686598234154) (lf 3457297) (lf 3457297))) (node (node (lf 120957017759898) (lf 119860458373144) (lf 120957017759898) (lf 120957017759898)) (node (lf 57729259986953) (lf 1135019269169315904) (lf 57729259986953) (lf 57729259986953)) (node (lf 131957033582792) (lf 909801896486076424) (lf 131957033582792) (lf 131957033582792)) (node (lf 3506497) (lf 101162318004280) (lf 3506497) (lf 3506497))) (node (node (lf 1333122668064743432) (lf 927853683893977116) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 62127843385361) (lf 8855446074954330406990) (lf 62127843385361) (lf 62127843385361)) (node (lf 7852679221) (lf 107759387836428) (lf 7852679221) (lf 7852679221)) (node (lf 3424627) (lf 1044942872938086468) (lf 3424627) (lf 3424627)))))) (node (node (node (node (node (lf 155653) (lf 3342709) (lf 1098987168514834502) (lf 155653)) (node (lf 25841409253391) (lf 7896134290838605381660) (lf 25841409253391) (lf 25841409253391)) (node (lf 12396716473473078722576) (lf 981902374564741206) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 112434676557187077582389300) (lf 1098989367538040844) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 109960827576452) (lf 112159850037264) (lf 109960827576452) (lf 109960827576452)) (node (lf 135801968418983) (lf 1080981565829988392) (lf 135801968418983) (lf 135801968418983)) (node (lf 8120770585) (lf 1044940128051331110) (lf 8120770585) (lf 8120770585)) (node (lf 1007711) (lf 882786898073387028) (lf 1007711) (lf 1007711))) (node (node (lf 83417800140907063963435012) (lf 105557411561496) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1581247) (lf 9298239976024551850036) (lf 1581247) (lf 1581247)) (node (lf 942181) (lf 1098993765584724050) (lf 942181) (lf 942181)) (node (lf 3178773) (lf 1044936275599491114) (lf 3178773) (lf 3178773))) (node (node (lf 221207) (lf 963883575726948376) (lf 221207) (lf 221207)) (node (lf 4899512329) (lf 9298086860234290741312) (lf 4899512329) (lf 4899512329)) (node (lf 7315742795) (lf 74774038937608) (lf 7315742795) (lf 7315742795)) (node (lf 3227973) (lf 8560172056890246201400) (lf 3227973) (lf 3227973)))) (node (node (node (lf 873778601320824964) (lf 3408255) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 63225878454323) (lf 1134992876326813724) (lf 63225878454323) (lf 63225878454323)) (node (lf 680005) (lf 860288693024784392) (lf 680005) (lf 680005)) (node (lf 16577880279) (lf 747678907372978196) (lf 16577880279) (lf 16577880279))) (node (node (lf 3154255887) (lf 7896044212248988041232) (lf 3154255887) (lf 3154255887)) (node (lf 35737953542185) (lf 7379562416274619760686) (lf 35737953542185) (lf 35737953542185)) (node (lf 9224371956933029675162) (lf 860288695843356722) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1958079) (lf 990873289130475540) (lf 1958079) (lf 1958079))) (node (node (lf 12282159251) (lf 900818886352863256) (lf 12282159251) (lf 12282159251)) (node (lf 565315) (lf 900819989085880374) (lf 565315) (lf 565315)) (node (lf 1089999768121016514) (lf 1044909887320064008) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3309863) (lf 945866977925742634) (lf 3309863) (lf 3309863))) (node (node (lf 8191210140627507527822) (lf 810733698323644444) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1663051) (lf 1080976074177642568) (lf 1663051) (lf 1663051)) (node (lf 7584210991) (lf 81366679191564) (lf 7584210991) (lf 7584210991)) (node (lf 3359055) (lf 9002956965054864048184) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1543577607) (lf 123158993305635) (lf 1543577607) (lf 1543577607)) (node (lf 1089973376620322962) (lf 1135007169977434152) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 7852302357) (lf 105015708942348) (lf 7852302357) (lf 7852302357)) (node (lf 8389615707) (lf 801722101559345172) (lf 8389615707) (lf 8389615707))) (node (node (lf 18143082815497) (lf 1080976070419546128) (lf 18143082815497) (lf 18143082815497)) (node (lf 12886417590) (lf 8855274923874838855732) (lf 12886417590) (lf 12886417590)) (node (lf 139103322218715) (lf 108864469516348) (lf 139103322218715) (lf 139103322218715)) (node (lf 17248952545) (lf 8560118003799113007142) (lf 17248952545) (lf 17248952545))) (node (node (lf 3959644179) (lf 100063611633688) (lf 3959644179) (lf 3959644179)) (node (lf 1026932878448541828) (lf 864793391090106426) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047274535) (lf 747672312182259720) (lf 7047274535) (lf 7047274535)) (node (lf 3506479) (lf 828760193340211250) (lf 3506479) (lf 3506479))) (node (node (lf 15100813457) (lf 8264952078723155656732) (lf 15100813457) (lf 15100813457)) (node (lf 8043708269824413548682) (lf 1080973869785677896) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13577380161132323242088) (lf 111055640805388) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3408225) (lf 111056043720764) (lf 3408225) (lf 3408225)))) (node (node (node (lf 40133852274697) (lf 1008885487810838544) (lf 40133852274697) (lf 40133852274697)) (node (lf 16443154611) (lf 927851479636181032) (lf 16443154611) (lf 16443154611)) (node (lf 712729) (lf 860288693830090772) (lf 712729) (lf 712729)) (node (lf 68727329366109) (lf 8560117993903508357140) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 82814444134824463330082835) (lf 810733698323546136) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 33539064504349) (lf 927853685504589876) (lf 33539064504349) (lf 33539064504349)) (node (lf 778331) (lf 1098986074036666436) (lf 778331) (lf 778331)) (node (lf 3227913) (lf 1098969576328790054) (lf 3227913) (lf 3227913))) (node (node (lf 33537319477269) (lf 1135012667535654936) (lf 33537319477269) (lf 33537319477269)) (node (lf 8486466157489704943750) (lf 7600959383852160712768) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500509225) (lf 7231952413996934955016) (lf 66527500509225) (lf 66527500509225)) (node (lf 3391803) (lf 97863783284786) (lf 3391803) (lf 3391803))) (node (node (lf 126456052433063) (lf 8265006121918684200988) (lf 126456052433063) (lf 126456052433063)) (node (lf 999912930287337614) (lf 131955086524528) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577896691) (lf 1044936275599491084) (lf 16577896691) (lf 16577896691)) (node (lf 3260781) (lf 891820483728162884) (lf 3260781) (lf 3260781))))) (node (node (node (node (lf 155659) (lf 3424633) (lf 1098999263142838352) (lf 155659)) (node (lf 11745419407) (lf 9298086840443081441308) (lf 11745419407) (lf 11745419407)) (node (lf 63227757748243) (lf 9298167937122211463254) (lf 63227757748243) (lf 63227757748243)) (node (lf 1135041812513980596) (lf 7248412684) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 2885787659) (lf 79172890591248) (lf 2885787659) (lf 2885787659)) (node (lf 9076653869361651826838) (lf 1080987063388209192) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104575551798932480008470554) (lf 105015306240042) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 115457138689183988937637950) (lf 9002902902068126203924) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85771907383428) (lf 117653515862040) (lf 85771907383428) (lf 85771907383428)) (node (lf 1581121) (lf 837769594302578742) (lf 1581121) (lf 1581121)) (node (lf 942115) (lf 127556167499880) (lf 942115) (lf 942115)) (node (lf 3293461) (lf 111055640952874) (lf 3293461) (lf 3293461))) (node (node (lf 778263) (lf 113257751363608) (lf 778263) (lf 778263)) (node (lf 57729796874249) (lf 8265123235300205346880) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943819) (lf 8560172030501967134728) (lf 16040943819) (lf 16040943819)) (node (lf 3162439) (lf 8560181064089500958776) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630585349) (lf 107212852920344) (lf 4630585349) (lf 4630585349)) (node (lf 92487031319406406334308386) (lf 819754091852234792) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 7852417093) (lf 74773166686216) (lf 7852417093) (lf 7852417093)) (node (lf 16577650871) (lf 801722100888190996) (lf 16577650871) (lf 16577650871))) (node (node (lf 9731956871) (lf 7379562399781945344016) (lf 9731956871) (lf 9731956871)) (node (lf 66524279119913) (lf 927853685101936686) (lf 66524279119913) (lf 66524279119913)) (node (lf 6510321755) (lf 1044940128856637490) (lf 6510321755) (lf 6510321755)) (node (lf 8658067569) (lf 1098959680724369428) (lf 8658067569) (lf 8658067569))) (node (node (lf 14429905047) (lf 981883680853491736) (lf 14429905047) (lf 14429905047)) (node (lf 1614019) (lf 8855364996966898057270) (lf 1614019) (lf 1614019)) (node (lf 7047258181) (lf 6789068426640514777096) (lf 7047258181) (lf 7047258181)) (node (lf 3457321) (lf 1098989367538040874) (lf 3457321) (lf 3457321))) (node (node (lf 4362346525) (lf 900805692213231644) (lf 4362346525) (lf 4362346525)) (node (lf 12175328519691862294538) (lf 8855365006862502707272) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175194319) (lf 882786895388639244) (lf 16175194319) (lf 16175194319)) (node (lf 3211601) (lf 1044936275868319800) (lf 3211601) (lf 3211601)))) (node (node (node (lf 9597689991) (lf 123158389522528) (lf 9597689991) (lf 9597689991)) (node (lf 64325255864371) (lf 1080966172666970152) (lf 64325255864371) (lf 64325255864371)) (node (lf 47834326425623) (lf 115461539381260) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980599027) (lf 801722102901522452) (lf 16980599027) (lf 16980599027))) (node (node (lf 10035389081661512728584) (lf 927820696129224720) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 33539064422427) (lf 918839889179967540) (lf 33539064422427) (lf 33539064422427)) (node (lf 139103053766813) (lf 127550328660028) (lf 139103053766813) (lf 139103053766813)) (node (lf 3162371) (lf 891803990382575654) (lf 3162371) (lf 3162371))) (node (node (lf 12550643867) (lf 981886979388424216) (lf 12550643867) (lf 12550643867)) (node (lf 98531217785703672605851654) (lf 112162669264954) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257863) (lf 882780298319052808) (lf 15638257863) (lf 15638257863)) (node (lf 3277107) (lf 9002839868166017318962) (lf 3277107) (lf 3277107))) (node (node (lf 352291) (lf 6863008536317934354460) (lf 352291) (lf 352291)) (node (lf 120960038027460) (lf 1080977173957705806) (lf 120960038027460) (lf 120960038027460)) (node (lf 17248952553) (lf 828760191729549324) (lf 17248952553) (lf 17248952553)) (node (lf 3162467) (lf 120952453726268) (lf 3162467) (lf 3162467)))) (node (node (node (lf 79791760533807327459983364) (lf 6641530507245635469328) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16443154581) (lf 1135017065582231592) (lf 16443154581) (lf 16443154581)) (node (lf 8120885321) (lf 945837291984273428) (lf 8120885321) (lf 8120885321)) (node (lf 114852675792889672658419772) (lf 891794094777925652) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14161191059) (lf 112160655245336) (lf 14161191059) (lf 14161191059)) (node (lf 68723839311925) (lf 112162266611764) (lf 68723839311925) (lf 68723839311925)) (node (lf 1827035) (lf 1098987168514957382) (lf 1827035) (lf 1827035)) (node (lf 3178765) (lf 9003056034351061729318) (lf 3178765) (lf 3178765))) (node (node (lf 51131384569877) (lf 981894675969933336) (lf 51131384569877) (lf 51131384569877)) (node (lf 57729259987013) (lf 900825486644019264) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807751488355205353373736) (lf 7748461248061741924360) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3309885) (lf 882806686598266936) (lf 3309885) (lf 3309885))) (node (node (lf 31338833174537) (lf 918844285615931420) (lf 31338833174537) (lf 31338833174537)) (node (lf 62127843434569) (lf 8855401038958056620110) (lf 62127843434569) (lf 62127843434569)) (node (lf 16577880275) (lf 5369200652) (lf 16577880275) (lf 16577880275)) (node (lf 3375473) (lf 1098986069003206724) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 9003002015344788996178) (lf 1204357)) (node (lf 1433745) (lf 963856090218020892) (lf 1433745) (lf 1433745)) (node (lf 133605092909203) (lf 9298167939321234718810) (lf 133605092909203) (lf 133605092909203)) (node (lf 138554908639412) (lf 1098999263142838284) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 111061010333835) (lf 7379508356586416799760) (lf 111061010333835) (lf 111061010333835)) (node (lf 31339772813337) (lf 1135039055815114792) (lf 31339772813337) (lf 31339772813337)) (node (lf 138003542139091) (lf 107764957872170) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105567) (lf 990873288056635412) (lf 2105567) (lf 2105567))) (node (node (lf 98966516703364) (lf 8053391384) (lf 98966516703364) (lf 98966516703364)) (node (lf 11806208975238779568160) (lf 7600923349557583544374) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1990885) (lf 134148204101727) (lf 1990885) (lf 1990885)) (node (lf 3473693) (lf 134148203708458) (lf 3473693) (lf 3473693))) (node (node (lf 1319055) (lf 1135024762163740696) (lf 1319055) (lf 1319055)) (node (lf 128106595147913) (lf 9298167925027583557696) (lf 128106595147913) (lf 128106595147913)) (node (lf 68727060930661) (lf 945830694042075144) (lf 68727060930661) (lf 68727060930661)) (node (lf 3293511) (lf 9002920936257845018680) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10000343173) (lf 117660831105048) (lf 10000343173) (lf 10000343173)) (node (lf 100617462112403) (lf 1080962874132037672) (lf 100617462112403) (lf 100617462112403)) (node (lf 958557) (lf 105012488142856) (lf 958557) (lf 958557)) (node (lf 8121131113) (lf 891794094777778196) (lf 8121131113) (lf 8121131113))) (node (node (lf 13892706443) (lf 918844284810625040) (lf 13892706443) (lf 13892706443)) (node (lf 66524816023577) (lf 1008901982096457774) (lf 66524816023577) (lf 66524816023577)) (node (lf 6241869853) (lf 101159298105400) (lf 6241869853) (lf 6241869853)) (node (lf 8658034785) (lf 1044926379994726438) (lf 8658034785) (lf 8658034785))) (node (node (lf 1677893641) (lf 1135006070465789976) (lf 1677893641) (lf 1677893641)) (node (lf 1613893) (lf 8855446061760190873654) (lf 1613893) (lf 1613893)) (node (lf 16443580645) (lf 8117233999950018412552) (lf 16443580645) (lf 16443580645)) (node (lf 3195179) (lf 134148203872298) (lf 3195179) (lf 3195179))) (node (node (lf 6509830169) (lf 1134992876326158364) (lf 6509830169) (lf 6509830169)) (node (lf 129207314784459) (lf 963880279473832008) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040911055) (lf 81371108376588) (lf 16040911055) (lf 16040911055)) (node (lf 3277139) (lf 107757508788284) (lf 3277139) (lf 3277139)))) (node (node (node (lf 11208351879) (lf 819734300642705424) (lf 11208351879) (lf 11208351879)) (node (lf 33538930286613) (lf 112163071459368) (lf 33538930286613) (lf 33538930286613)) (node (lf 1108007568553951430) (lf 7248535564) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846315739) (lf 9002812830075578630164) (lf 16846315739) (lf 16846315739))) (node (node (lf 1204243) (lf 981863891657768976) (lf 1204243) (lf 1204243)) (node (lf 94905178124558541550600218) (lf 8855301945472603127860) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103053652125) (lf 891820484734795844) (lf 139103053652125) (lf 139103053652125)) (node (lf 3227907) (lf 1098969576328626214) (lf 3227907) (lf 3227907))) (node (node (lf 12550627467) (lf 900825483422728216) (lf 12550627467) (lf 12550627467)) (node (lf 113812943986823) (lf 8265123232001670463546) (lf 113812943986823) (lf 113812943986823)) (node (lf 16577781959) (lf 1098953083654062088) (lf 16577781959) (lf 16577781959)) (node (lf 3359031) (lf 97863783120946) (lf 3359031) (lf 3359031))) (node (node (lf 15302295684) (lf 7379535384781250838556) (lf 15302295684) (lf 15302295684)) (node (lf 1695823) (lf 1008923977966157910) (lf 1695823) (lf 1695823)) (node (lf 7852679251) (lf 1098976173398310924) (lf 7852679251) (lf 7852679251)) (node (lf 3178857) (lf 1044950569250865212) (lf 3178857) (lf 3178857)))) (node (node (node (lf 79791760605869320014209028) (lf 7600761199080276983824) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 30239992635415) (lf 131955086458920) (lf 30239992635415) (lf 30239992635415)) (node (lf 991329) (lf 81371108990996) (lf 991329) (lf 991329)) (node (lf 141304224719069) (lf 81371108704276) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14161240211) (lf 1008892084880637976) (lf 14161240211) (lf 14161240211)) (node (lf 11658900736126696767540) (lf 9298086853637220974644) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 6510321745) (lf 115455096930384) (lf 6510321745) (lf 6510321745)) (node (lf 3293453) (lf 97861903990826) (lf 3293453) (lf 3293453))) (node (node (lf 121506572230805) (lf 1135017065582231576) (lf 121506572230805) (lf 121506572230805)) (node (lf 44535120453641) (lf 1008918479602712640) (lf 44535120453641) (lf 44535120453641)) (node (lf 131957033582820) (lf 9002839845076273135624) (lf 131957033582820) (lf 131957033582820)) (node (lf 3408193) (lf 945857082320977976) (lf 3408193) (lf 3408193))) (node (node (lf 1333096278779019272) (lf 8855337961075482624028) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 62127843434513) (lf 8855419053356566134862) (lf 62127843434513) (lf 62127843434513)) (node (lf 16309182643) (lf 134148203708428) (lf 16309182643) (lf 16309182643)) (node (lf 3506545) (lf 9002956971651933814852) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1597575) (lf 3416479) (lf 1597575) (lf 1597575)) (node (lf 1974417) (lf 1008892086491807772) (lf 1974417) (lf 1974417)) (node (lf 1089988771729391762) (lf 1135039055815180400) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8121147447) (lf 6567788569145960087572) (lf 8121147447) (lf 8121147447))) (node (node (lf 1206973497100812292) (lf 9297969740255699828752) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 66524816023607) (lf 7084387489496965791790) (lf 66524816023607) (lf 66524816023607)) (node (lf 138003407855819) (lf 127556167467050) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056383) (lf 8117513229723985657876) (lf 2056383) (lf 2056383))) (node (node (lf 3691192343) (lf 95665565057048) (lf 3691192343) (lf 3691192343)) (node (lf 11806492703664705568800) (lf 918844287360761910) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1892547) (lf 74770817318920) (lf 1892547) (lf 1892547)) (node (lf 3408159) (lf 107759387836458) (lf 3408159) (lf 3408159))) (node (node (lf 1564827) (lf 123153356161048) (lf 1564827) (lf 1564827)) (node (lf 1044945627757707400) (lf 927853686846767176) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1639378441399517284) (lf 8560280116893024223240) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3244363) (lf 101162318168120) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13221666949) (lf 107212853674012) (lf 13221666949) (lf 13221666949)) (node (lf 837769598330101906) (lf 864791188308672552) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 958485) (lf 105013292728332) (lf 958485) (lf 958485)) (node (lf 70926621024313) (lf 1044916484390076436) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 7600842263877932630150) (lf 900799098364952592) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 106115288719541) (lf 819754096281436212) (lf 106115288719541) (lf 106115288719541)) (node (lf 68725987057693) (lf 101162318028856) (lf 68725987057693) (lf 68725987057693)) (node (lf 8657838145) (lf 9002812839971183280166) (lf 8657838145) (lf 8657838145))) (node (node (lf 84626873552489231146975240) (lf 112162400288792) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1026932878649893058) (lf 918839889582620730) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 2007269) (lf 747672307753074696) (lf 2007269) (lf 2007269)) (node (lf 3326251) (lf 134148204101674) (lf 3326251) (lf 3326251))) (node (node (lf 10805813393) (lf 7084360458003596869660) (lf 10805813393) (lf 10805813393)) (node (lf 120410416439435) (lf 9298140907827865796680) (lf 120410416439435) (lf 120410416439435)) (node (lf 1974385) (lf 1044926379994693644) (lf 1974385) (lf 1974385)) (node (lf 3490139) (lf 909835981346619452) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13356032135) (lf 112159849906192) (lf 13356032135) (lf 13356032135)) (node (lf 11363716799950966136882) (lf 1080969471201902632) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 9076798001593970114710) (lf 105013292908564) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846119099) (lf 7453313349478921994260) (lf 16846119099) (lf 16846119099))) (node (node (lf 3422740499) (lf 9298167898639304491024) (lf 3422740499) (lf 3422740499)) (node (lf 137451705688218) (lf 8043681235024925491252) (lf 137451705688218) (lf 137451705688218)) (node (lf 9298167940976811278492) (lf 990899676537126980) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 3326211) (lf 891803991053746214) (lf 3326211) (lf 3326211))) (node (node (lf 1286173) (lf 981890277923356696) (lf 1286173) (lf 1286173)) (node (lf 8486466157489772093634) (lf 1080966173204283450) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1908841) (lf 801715505831755784) (lf 1908841) (lf 1908841)) (node (lf 3178809) (lf 882803390747803698) (lf 3178809) (lf 3178809))) (node (node (lf 100617059360903) (lf 9297996768450533867548) (lf 100617059360903) (lf 100617059360903)) (node (lf 131405532717255) (lf 1008926176989413466) (lf 131405532717255) (lf 131405532717255)) (node (lf 8255332435) (lf 909828284765110284) (lf 8255332435) (lf 8255332435)) (node (lf 3342697) (lf 1098999263142838332) (lf 3342697) (lf 3342697)))) (node (node (node (lf 900799099506311300) (lf 9297861653864642740240) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 135802102669491) (lf 1080977167783411752) (lf 135802102669491) (lf 135802102669491)) (node (lf 991257) (lf 860285396503117862) (lf 991257) (lf 991257)) (node (lf 139105000128732) (lf 882786896194338836) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 1946329107) (lf 95660598951960) (lf 1946329107) (lf 1946329107)) (node (lf 532543) (lf 8265123228703135580212) (lf 532543) (lf 532543)) (node (lf 123709958095008) (lf 134153237332048) (lf 123709958095008) (lf 123709958095008)) (node (lf 3490065) (lf 891813885987192874) (lf 3490065) (lf 3490065))) (node (node (lf 120956816408724) (lf 123158993305624) (lf 120956816408724) (lf 120956816408724)) (node (lf 5436416069) (lf 8043708263219759530048) (lf 5436416069) (lf 5436416069)) (node (lf 131957033566408) (lf 74772159889416) (lf 131957033566408) (lf 131957033566408)) (node (lf 3522881) (lf 1098979471933276216) (lf 3522881) (lf 3522881))) (node (node (lf 10994736881380318601250) (lf 963882480913006620) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 62128917192721) (lf 1008919574282502222) (lf 62128917192721) (lf 62128917192721)) (node (lf 8389599349) (lf 1098986069003108364) (lf 8389599349) (lf 8389599349)) (node (lf 3506547) (lf 9003056050843736145988) (lf 3506547) (lf 3506547)))))) (node (node (node (node (node (lf 548869) (lf 3252619) (lf 111057922818122) (lf 548869)) (node (lf 61026049810471) (lf 8043708243428550230044) (lf 61026049810471) (lf 61026049810471)) (node (lf 6107619411) (lf 9298140915524447191126) (lf 6107619411) (lf 6107619411)) (node (lf 139104664576181) (lf 115454224498700) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1138699) (lf 927820693310341136) (lf 1138699) (lf 1138699)) (node (lf 7010591510958326464662) (lf 117655797940264) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12691900407449786056728) (lf 105014501408806) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 974959) (lf 9002893894868871446548) (lf 974959) (lf 974959))) (node (node (lf 99516339626131) (lf 109955994943512) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564859) (lf 1135006070466347060) (lf 1564859) (lf 1564859)) (node (lf 876647) (lf 1044956066809110620) (lf 876647) (lf 876647)) (node (lf 3195157) (lf 101162317971498) (lf 3195157) (lf 3195157))) (node (node (lf 221199) (lf 981897974504865816) (lf 221199) (lf 221199)) (node (lf 57729259970569) (lf 8043744292016778559552) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742763) (lf 1098953083654209544) (lf 7315742763) (lf 7315742763)) (node (lf 3260741) (lf 882806689282687032) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1089541) (lf 3473791) (lf 1089541) (lf 1089541)) (node (lf 63225878470707) (lf 837765192095219752) (lf 63225878470707) (lf 63225878470707)) (node (lf 958547) (lf 105012487749640) (lf 958547) (lf 958547)) (node (lf 16577880247) (lf 7748380189865518874644) (lf 16577880247) (lf 16577880247))) (node (node (lf 5301739535) (lf 8264979093723850162192) (lf 5301739535) (lf 5301739535)) (node (lf 35737953542169) (lf 8265006131814288850990) (lf 35737953542169) (lf 35737953542169)) (node (lf 9224371956933029609626) (lf 882810542271004722) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445859000902036996286) (lf 9003001981259928535060) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14429642899) (lf 112162266054680) (lf 14429642899) (lf 14429642899)) (node (lf 581699) (lf 1008918478931623990) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 1098953083653816328) (lf 1876069) (lf 1876069)) (node (lf 3326247) (lf 990902974870536234) (lf 3326247) (lf 3326247))) (node (node (lf 1318945) (lf 819740897712603164) (lf 1318945) (lf 1318945)) (node (lf 12175328519692063694914) (lf 112163608789064) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7449731119) (lf 801722100888010764) (lf 7449731119) (lf 7449731119)) (node (lf 3408207) (lf 8560280143281303289912) (lf 3408207) (lf 3408207)))) (node (node (node (lf 2617319431) (lf 13691805816) (lf 2617319431) (lf 2617319431)) (node (lf 1482805) (lf 864793387331960872) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 12818284556) (lf 1761367) (lf 1761367)) (node (lf 8389615675) (lf 7231925398996240449556) (lf 8389615675) (lf 8389615675))) (node (node (lf 44531361882121) (lf 112159850692624) (lf 44531361882121) (lf 44531361882121)) (node (lf 12886417588) (lf 837768494790950964) (lf 12886417588) (lf 12886417588)) (node (lf 123709890977949) (lf 5369225276) (lf 123709890977949) (lf 123709890977949)) (node (lf 17248952513) (lf 828753598149492774) (lf 17248952513) (lf 17248952513))) (node (node (lf 6107389979) (lf 1135007169977434136) (lf 6107389979) (lf 6107389979)) (node (lf 1630279) (lf 9298023806540972556346) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 9002758780282980319240) (lf 6912794663) (lf 6912794663)) (node (lf 3522863) (lf 8117396152626348228658) (lf 3522863) (lf 3522863))) (node (node (lf 15101075617) (lf 8855247889082935050268) (lf 15101075617) (lf 15101075617)) (node (lf 8634058123378647646346) (lf 1135017065582624840) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13577380161132323242064) (lf 5369053196) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3473761) (lf 1044946171204288572) (lf 3473761) (lf 3473761)))) (node (node (node (lf 40134926016521) (lf 1080943082922508304) (lf 40134926016521) (lf 40134926016521)) (node (lf 134702322573461) (lf 1008916274136809512) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510272585) (lf 105013293056020) (lf 6510272585) (lf 6510272585)) (node (lf 68727329366077) (lf 828743702544842772) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10134659219) (lf 837755296490422296) (lf 10134659219) (lf 10134659219)) (node (lf 68723570860085) (lf 963882482523619380) (lf 68723570860085) (lf 68723570860085)) (node (lf 778327) (lf 1098986069003329604) (lf 778327) (lf 778327)) (node (lf 3260681) (lf 9002956955159259398182) (lf 3260681) (lf 3260681))) (node (node (lf 33537319477261) (lf 112163608395800) (lf 33537319477261) (lf 33537319477261)) (node (lf 1646665) (lf 8043681241621995257920) (lf 1646665) (lf 1646665)) (node (lf 108807751488355205487820872) (lf 7305739390291907379208) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3506491) (lf 1098976173398556722) (lf 3506491) (lf 3506491))) (node (node (lf 126455515504774) (lf 8855301932278463594524) (lf 126455515504774) (lf 126455515504774)) (node (lf 1071978770998050958) (lf 1135039061183922288) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16846332147) (lf 101162317971468) (lf 16846332147) (lf 16846332147)) (node (lf 3309933) (lf 8560181070686570725444) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 127550597431376) (lf 77978150488493595035746308)) (node (lf 16040452263) (lf 8043744272225569259548) (lf 16040452263) (lf 16040452263)) (node (lf 102158438020456222074355730) (lf 1135024762164019286) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 138554908754100) (lf 134148203872268) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 5033271307) (lf 1134986279256391696) (lf 5033271307) (lf 5033271307)) (node (lf 9076653868811560468630) (lf 123153356161064) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608357357961242) (lf 101159298072618) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105595) (lf 8560199058696801173524) (lf 2105595) (lf 2105595))) (node (node (lf 98966516703378) (lf 119852807553048) (lf 98966516703378) (lf 98966516703378)) (node (lf 35738222010401) (lf 9297996782744185028662) (lf 35738222010401) (lf 35738222010401)) (node (lf 106994141370981130044981282) (lf 127550597431391) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424537) (lf 5369200682) (lf 3424537) (lf 3424537))) (node (node (lf 86441664369572614215221262) (lf 981902372551442456) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 7047028745) (lf 981890279936835648) (lf 7047028745) (lf 7047028745)) (node (lf 16846250187) (lf 882780301003620360) (lf 16846250187) (lf 16846250187)) (node (lf 3211591) (lf 891813888537444408) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1409392645) (lf 2684641304) (lf 1409392645) (lf 1409392645)) (node (lf 92487031301390908245950482) (lf 864790088797028392) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5570600981) (lf 945830694914506760) (lf 5570600981) (lf 5570600981)) (node (lf 1112522164304265398) (lf 828743699055067156) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 11745239183) (lf 918839886764048400) (lf 11745239183) (lf 11745239183)) (node (lf 66524279119897) (lf 1008918478394753070) (lf 66524279119897) (lf 66524279119897)) (node (lf 68725987057755) (lf 105015306715186) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658067553) (lf 828753594659717158) (lf 8658067553) (lf 8658067553))) (node (node (lf 963870385950048390) (lf 1008905279020367896) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1630403) (lf 927841586850152502) (lf 1630403) (lf 1630403)) (node (lf 7852630117) (lf 666607515668217864) (lf 7852630117) (lf 7852630117)) (node (lf 3506473) (lf 120952453726250) (lf 3506473) (lf 3506473))) (node (node (lf 6509830173) (lf 1008892084880736284) (lf 6509830173) (lf 6509830173)) (node (lf 120410416455883) (lf 927851482454802504) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175194287) (lf 909808493555515404) (lf 16175194287) (lf 16175194287)) (node (lf 3244369) (lf 9003056044246666379320) (lf 3244369) (lf 3244369)))) (node (node (node (lf 10134560903) (lf 702640708586242064) (lf 10134560903) (lf 10134560903)) (node (lf 33538661834773) (lf 102262634922024) (lf 33538661834773) (lf 33538661834773)) (node (lf 135804116164807) (lf 115455096930316) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599019) (lf 8117369114535909539860) (lf 16980599019) (lf 16980599019))) (node (node (lf 9731956873) (lf 8265105194513416765456) (lf 9731956873) (lf 9731956873)) (node (lf 67624059232299) (lf 7600923348458071916596) (lf 67624059232299) (lf 67624059232299)) (node (lf 139103322218701) (lf 127556167467068) (lf 139103322218701) (lf 139103322218701)) (node (lf 3187075) (lf 91264834306086) (lf 3187075) (lf 3187075))) (node (node (lf 14698127515) (lf 1080966172666970136) (lf 14698127515) (lf 14698127515)) (node (lf 98531217821732469624815622) (lf 1135019268766662714) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257831) (lf 909801896485928968) (lf 15638257831) (lf 15638257831)) (node (lf 3309875) (lf 882803388063383602) (lf 3309875) (lf 3309875))) (node (node (lf 417827) (lf 8264961085922410414108) (lf 417827) (lf 417827)) (node (lf 13758972100) (lf 113263388852302) (lf 13758972100) (lf 13758972100)) (node (lf 140753663541480) (lf 882803388063301644) (lf 140753663541480) (lf 140753663541480)) (node (lf 3195235) (lf 127550328799292) (lf 3195235) (lf 3195235)))) (node (node (node (lf 79791760605864921497911300) (lf 6862891436130552741904) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1098979476296319124) (lf 113263388508200) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 5839069209) (lf 990873288258060308) (lf 5839069209) (lf 5839069209)) (node (lf 114852675792889672658288700) (lf 81369229656084) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12013723795) (lf 927827290380009496) (lf 12013723795) (lf 12013723795)) (node (lf 68723839311901) (lf 1135019268364009524) (lf 68723839311901) (lf 68723839311901)) (node (lf 1827031) (lf 111057050402890) (lf 1827031) (lf 1827031)) (node (lf 3195149) (lf 1098969576329019430) (lf 3195149) (lf 3195149))) (node (node (lf 51131384569869) (lf 1008916274136809496) (lf 51131384569869) (lf 51131384569869)) (node (lf 40136939708425) (lf 9298059838636526469184) (lf 40136939708425) (lf 40136939708425)) (node (lf 132506789404873) (lf 8117396129536604045320) (lf 132506789404873) (lf 132506789404873)) (node (lf 3326269) (lf 891813885987225656) (lf 3326269) (lf 3326269))) (node (node (lf 57728185999399) (lf 7600959364060951412764) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535523123217) (lf 963883578008715342) (lf 44535523123217) (lf 44535523123217)) (node (lf 16577880243) (lf 120952453562380) (lf 16577880243) (lf 16577880243)) (node (lf 3441009) (lf 8117513256112264724548) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 9003056058540317540434) (lf 1597573)) (node (lf 1974447) (lf 8265123215508996046876) (lf 1974447) (lf 1974447)) (node (lf 133605361344659) (lf 1080983765390327898) (lf 133605361344659) (lf 133605361344659)) (node (lf 2023543) (lf 127550597431308) (lf 2023543) (lf 2023543))) (node (node (lf 15944059559947) (lf 918833289694183440) (lf 15944059559947) (lf 15944059559947)) (node (lf 66524279136309) (lf 138546787581992) (lf 66524279136309) (lf 66524279136309)) (node (lf 121510733439131) (lf 108864469516330) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105535) (lf 1044916484390387732) (lf 2105535) (lf 2105535))) (node (node (lf 1237015) (lf 138546786926616) (lf 1237015) (lf 1237015)) (node (lf 11806492703664705601592) (lf 8265006136212335362102) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1876163) (lf 666607512983797768) (lf 1876163) (lf 1876163)) (node (lf 3490077) (lf 909834881834975274) (lf 3490077) (lf 3490077))) (node (node (lf 1564833) (lf 1008926169741606936) (lf 1564833) (lf 1564833)) (node (lf 128106595131529) (lf 1080969471739166784) (lf 128106595131529) (lf 128106595131529)) (node (lf 13429788193594314408036) (lf 1044909887320621064) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3342663) (lf 945857082321141816) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1122437) (lf 123158389325848) (lf 1122437) (lf 1122437)) (node (lf 133602945179827) (lf 98964099989544) (lf 133602945179827) (lf 133602945179827)) (node (lf 761877) (lf 74774039224328) (lf 761877) (lf 761877)) (node (lf 66528306077753) (lf 909808493555695636) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 11745222791) (lf 7600959357463881646096) (lf 11745222791) (lf 11745222791)) (node (lf 66524279021593) (lf 1135002771931463726) (lf 66524279021593) (lf 66524279021593)) (node (lf 68725718605853) (lf 882810542673657912) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658034753) (lf 1098969576328478758) (lf 8658034753) (lf 8658034753))) (node (node (lf 3825410069) (lf 837769590141796376) (lf 3825410069) (lf 3825410069)) (node (lf 11953940559313576148996) (lf 1008906380142968886) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638241477) (lf 8559955857719852957704) (lf 15638241477) (lf 15638241477)) (node (lf 3244331) (lf 1044956066809085994) (lf 3244331) (lf 3244331))) (node (node (lf 4362346513) (lf 6862972507520915324956) (lf 4362346513) (lf 4362346513)) (node (lf 120410282221707) (lf 8265123239698251857992) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040911023) (lf 1098959680723648524) (lf 16040911023) (lf 16040911023)) (node (lf 3178841) (lf 1044942872669356092) (lf 3178841) (lf 3178841)))) (node (node (node (lf 13355835527) (lf 837748699420622864) (lf 13355835527) (lf 13355835527)) (node (lf 64325524332597) (lf 927847081589604392) (lf 64325524332597) (lf 64325524332597)) (node (lf 999917328870719638) (lf 134153237331980) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846315707) (lf 828743699323617300) (lf 16846315707) (lf 16846315707))) (node (node (lf 1543675923) (lf 9298140877041540218896) (lf 1543675923) (lf 1543675923)) (node (lf 104466155454618) (lf 864790092555223092) (lf 104466155454618) (lf 104466155454618)) (node (lf 1135030266232520908) (lf 107758515519556) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3285391) (lf 7748515307749944885286) (lf 3285391) (lf 3285391))) (node (node (lf 14698111115) (lf 112163071459352) (lf 14698111115) (lf 14698111115)) (node (lf 127008023060679) (lf 981886981401952314) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577781927) (lf 6789203534629336137736) (lf 16577781927) (lf 16577781927)) (node (lf 3424567) (lf 1098976173398392882) (lf 3424567) (lf 3424567))) (node (node (lf 1368103) (lf 8264979100320919928860) (lf 1368103) (lf 1368103)) (node (lf 44535523139655) (lf 1080981572004216918) (lf 44535523139655) (lf 44535523139655)) (node (lf 7852679219) (lf 101159096745996) (lf 7852679219) (lf 7852679219)) (node (lf 3211625) (lf 115455969345596) (lf 3211625) (lf 3211625)))) (node (node (node (lf 110510650499207) (lf 7895909104260166680592) (lf 110510650499207) (lf 110510650499207)) (node (lf 93696104730989123407855638) (lf 13691191336) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 794649) (lf 1098983322371915796) (lf 794649) (lf 794649)) (node (lf 1153060609606975708) (lf 1098959680723976212) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14161436819) (lf 1080949679992307736) (lf 14161436819) (lf 14161436819)) (node (lf 11658900734477227950108) (lf 8043744285419708792884) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 106390194929471084095471648) (lf 120952655151184) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3326221) (lf 1098976173398310954) (lf 3326221) (lf 3326221))) (node (node (lf 121506840682645) (lf 113263388508184) (lf 121506840682645) (lf 121506840682645)) (node (lf 7047028807) (lf 1080976073640771648) (lf 7047028807) (lf 7047028807)) (node (lf 1080992019110461640) (lf 882780298319200264) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3440961) (lf 990893079265771576) (lf 3440961) (lf 3440961))) (node (node (lf 1333122668064743462) (lf 900805695434719260) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 62128917192777) (lf 981897976518230094) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007157) (lf 107757508788236) (lf 2007157) (lf 2007157)) (node (lf 3539313) (lf 990899677409542212) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1204363) (lf 3539325) (lf 1204363) (lf 1204363)) (node (lf 16174817425) (lf 9298167905236374257692) (lf 16174817425) (lf 16174817425)) (node (lf 1089990970752647314) (lf 107764958093380) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7986896983) (lf 6789149498030877360148) (lf 7986896983) (lf 7986896983))) (node (node (lf 1206980094371930122) (lf 7084369458605781860368) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 31339772715033) (lf 8264979110216524578862) (lf 31339772715033) (lf 31339772715033)) (node (lf 120410684874907) (lf 12818677802) (lf 120410684874907) (lf 120410684874907)) (node (lf 2023663) (lf 8560235087493820203028) (lf 2023663) (lf 2023663))) (node (node (lf 5838675991) (lf 1135002771930857496) (lf 5838675991) (lf 5838675991)) (node (lf 12953526433) (lf 7600959378354602573878) (lf 12953526433) (lf 12953526433)) (node (lf 1990891) (lf 882780298318807048) (lf 1990891) (lf 1990891)) (node (lf 3490079) (lf 1098986069003108394) (lf 3490079) (lf 3490079))) (node (node (lf 1237135) (lf 131949449314328) (lf 1237135) (lf 1237135)) (node (lf 1044945627757707400) (lf 963882483865796680) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1639378441600868452) (lf 1044909887589253128) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3260747) (lf 1098979471933440056) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1613957) (lf 107214464286772) (lf 1613957) (lf 1613957)) (node (lf 1089973376620331187) (lf 900819985864507432) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 7852499013) (lf 105014500835340) (lf 7852499013) (lf 7852499013)) (node (lf 8121032761) (lf 81371108556820) (lf 8121032761) (lf 8121032761))) (node (node (lf 1187857) (lf 927853683088670736) (lf 1187857) (lf 1187857)) (node (lf 105565532897460) (lf 7084387492795500675124) (lf 105565532897460) (lf 105565532897460)) (node (lf 8389369885) (lf 105015709368376) (lf 8389369885) (lf 8389369885)) (node (lf 17249050865) (lf 828753594928267302) (lf 17249050865) (lf 17249050865))) (node (node (lf 1269787) (lf 927841584031383576) (lf 1269787) (lf 1269787)) (node (lf 918844288368394372) (lf 7600923351756606799930) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1876165) (lf 747672308961034248) (lf 1876165) (lf 1876165)) (node (lf 3359023) (lf 828760191998033970) (lf 3359023) (lf 3359023))) (node (node (lf 12953329821) (lf 7379508363183486566428) (lf 12953329821) (lf 12953329821)) (node (lf 129206509461643) (lf 8855446071655795523656) (lf 129206509461643) (lf 129206509461643)) (node (lf 62129856946281) (lf 1098969576328445964) (lf 62129856946281) (lf 62129856946281)) (node (lf 3277149) (lf 108857020432444) (lf 3277149) (lf 3277149)))) (node (node (node (lf 7305658333200028598407) (lf 927820693310210064) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12416622771) (lf 105561169854504) (lf 12416622771) (lf 12416622771)) (node (lf 794711) (lf 801722101760671764) (lf 794711) (lf 794711)) (node (lf 9298289549712696230074) (lf 828743700665794580) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5570224147) (lf 1080943083460100112) (lf 5570224147) (lf 5570224147)) (node (lf 35738222026805) (lf 8855337974269622157364) (lf 35738222026805) (lf 35738222026805)) (node (lf 1135028616763637916) (lf 1044942872669577284) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3350935) (lf 945847186716491814) (lf 3350935) (lf 3350935))) (node (node (lf 15944730714125) (lf 1008911876090232856) (lf 15944730714125) (lf 15944730714125)) (node (lf 7896134315035445444742) (lf 9298239979323086733370) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66528037642313) (lf 8560090965708674318344) (lf 66528037642313) (lf 66528037642313)) (node (lf 3277113) (lf 9002893911361545863218) (lf 3277113) (lf 3277113))) (node (node (lf 127005338427527) (lf 7379562406379015110684) (lf 127005338427527) (lf 127005338427527)) (node (lf 113813078204559) (lf 1080983771027472474) (lf 113813078204559) (lf 113813078204559)) (node (lf 8255332403) (lf 101160438923276) (lf 8255332403) (lf 8255332403)) (node (lf 3178861) (lf 127550597431356) (lf 3178861) (lf 3178861)))) (node (node (node (lf 900799099506311300) (lf 810727101253877776) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 101717107859607) (lf 113257751363624) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120967241) (lf 860288695038050342) (lf 8120967241) (lf 8120967241)) (node (lf 140754468896988) (lf 7748515297854340235284) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 1946361877) (lf 98959536488472) (lf 1946361877) (lf 1946361877)) (node (lf 516155) (lf 981883682867068980) (lf 516155) (lf 516155)) (node (lf 1153045214564941984) (lf 134148203995216) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3522833) (lf 909828284765110314) (lf 3522833) (lf 3522833))) (node (node (lf 120957017759892) (lf 131955086458904) (lf 120957017759892) (lf 120957017759892)) (node (lf 57729796874309) (lf 8265069192104676802624) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925227) (lf 945830694041911304) (lf 1925227) (lf 1925227)) (node (lf 3547567) (lf 7305793459875714990136) (lf 3547567) (lf 3547567))) (node (node (lf 10994736874783047434250) (lf 1080976071224852508) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12396716473473078771784) (lf 1080977168320561230) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 68727597867061) (lf 1044943972181000204) (lf 68727597867061) (lf 68727597867061)) (node (lf 3539315) (lf 1098986069003436100) (lf 3539315) (lf 3539315)))))))
set_option maxRecDepth 524288 in
private def p28016 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x433a05bc0b703bd420e17f9082a0f70c9c83d5047860e411a817c4cd205d0846185821086830cb41a044a189da128219ec32d06790f2619883c8878b0cc41e243c386620f0a1f2c4f107c90f8e27883e287d313c41f4428986120a22146c30905190a3e184828e88330ccc20c42d9860e0b6216bc30705ad1086199842088370ccc20d4363865e0d8a22ec4ef08b9116e277845a88b313bc22c428786120a1a145c30905150d96197836486c30cbc1b0435d865e0d721afc32f06bd0f1e19883c6883f0ccc20f445589de115222bc4ef08ad18562d68614895313b425444a589da1292251c4ed0945129e27684a6a0470cc481144fd89d613f227dc4eb09f513fe27584fea17714f485d505989de416282ec30920b9447601e903a821700d487e810a8e1f203c387471d8e3a063a306c5350aea146c3064ee78eee07d4395c80f0e551d5e40787569c4f389c7734ed78e7e1ca2059c0b70166009273fc427087a10e473f441d86661072711c43d0872388a713d11d1c4e111476b511d886210b4711511b835a0b840a081709fe311142188ff0a233055c05581a48e331dfc38c5117828e192c203848ea227194c16c434380720d0a69ac54f0af1348e23e847508c6264251ec5ab0b521492406c80f101924e649c8a3d120a0a744804a3d856a0a8c51e4939856e0a8415989389a2f444c691816d02de345a691cd3502d2348a88ac54f0ae9444e6978d1d02d63602888c03500f5440e74384291fe910762fa841c96332c64881510f829605e2886c6bf0cf1442e277862906ae116a773ce2b1dce10bc76d441d81ee107245ec97300c622f2246c143080e1232884c99d151e018c46d42db860e0b6a883c03700a201ea39ec7710e790d161e5834496332c64158829b14852c6652f829f1631441601f8344a207251448a829912c54406076841ea1ff00d408690fd803601ea87dc05103d143e62ab85530d4d08be0e7822ea1ef0ccc076841ca1eb194c16d4b4d96f228041708b4ca1e7161c0e6906ca0ff1afc83f43238d860c8a878c333083943be3ed86e98f821ba2876cedb006236fa875c54f03c943a6052820a85bb0c1c16e50e7860e194c16e50e5829a05ea871d0d721bd4386296856a8b6f16dc2d98524a1bf073404682008a031b1428050dd890a2eca86dc47108d611bc5e050d98b0e073404690b70402435e3da86eca1ab00ec08550d38d5a19ba821c3290b16410c86750d1860e179c2f582d8a19f073404882008f131f043c450cd8a7e00fc0ea50cb8a7a1832386c7c10e1943262e685cb0d4d197e28c851b0cbd40ae2ac902aa18f040c0b841df8d3a1a6c0ef821087cf13ac05883e6a18b0c1436481c70645430e36484fea1831b0c33d42098b4a0c0c0528208a17f1ac418c50bd89c61ae41fe84f6a17709b485750b9864a14c419b50b7811a41c285ac52f0cce1672856c6c9215942ce04881fe8e9320543a450b184d242be01d81d4a15b13ac0e38500a15702c406950a9a1523fac2999012a15314bc2988fec84ef0c0413b50a7805a0cdc03690a58dc61e0a842c2fd2109428e0168336a14307340e78ef4841f083c0f3509f89de40cc0128149034942761fe83f1117d1cfe411873ea137065c0d180d28e27207438950998c3a062a828c5c920a21e9284bc64f0c9a149284ac58f078619542925093860a0c8a848c5350ae9423e32884cd0cf542360a18490a11716942e4467f89e202ec33f508989c606ec84284f7210f1dec3e4c7cb0f9142160dd831c83170c040ec85a50416062c13c50838c96051c1695081860e196c83fc5a90d4d41f62fa80f7048105fe2f2861082fb05f40c8817ea0db143c836859ca0f7151c025834e8dc7205c37150798ca61a9a83bc5070b3141d62e1859aa0e719942ce50718052031c04e506f8a1e41b63ef88150f9941ae2e190698b0a1662833c5870b314196333859aa0c70cdc2ce90618f0a1f8e40387e2a0b705740864733a0b61cca82fc7df0b314176316812d05151e663cc905b902a1e0203fc019002601fa82cc62d025a1162385c7eb0e1504563cc88150dd9043e0b580a2810b045400a810e810702140088082a0af13ac280427f8a9e09fc2cfc05903d1166e2cf85030b3541562c2859ca09739dc1358e56a08f196c16c40e781d2039c0d247218ad6412c390467f8b720f9a19fc32d067d19f633e868f0cfd001e0038003208d1c9e27883e68dbf1b7c39347958f821e5281ed03d0e65414e34685c91042414641187eca09f20543cc478d865a0d12367c6cf0f194136196853f0689412e40a87d4a0770cb481d47b5902a1cca3b0c78f0f351d7636f876085731d7415c46d78dae1ed23ebc0070002150c1a646d38da61f5a3a6c6d70e994126014802d1bed1e3e369878ea08f16141d55045865a0d0a821c3ab0db61cea820c59d207f1e6481ec8150fbd1c8e40b8722a07714ec1a247a181d6044a36dc6db0f4140e640a87208e971d2c39bc8070e6d40de0768112a06b1f1c37dc7f30df540ce093812b004940c60948125004940be328814f094940b605280cca05701740f4461589da0ebc1f3431b85fa0c6a307c6150a2a183a814c47708ea117c4c95027832606640bd502593022f8c2358bd8a047052c0a783c6a04306540cd817aa03f1a5c347814d05b540767bc85c31ef5406e1fb83ed1795) (q (ReplayFast.packedGroup 6 0x6f406990c3204124ce3e18219146e2b5c4e48933058e021415880ff1cbd4666289851f0c21462e8ad86b10ef61dd43b887170ffe456285ec35507d140be33d867d0d3619342e787c78a6a18423e1c89b0f8e1f0c248c49115d91f1658086958d7a4662248c4d31602135433e83d307a214ec1d286110c9a17ac2f4867b0d2a1afc80f902f16062b1c57f864b028e12b424890bd0f761f123e1c7c3160d440e0e084d122f11f0e3e18ad70f8e440c5808aed22970704268817b21ca053c5638aff05c612cc7e651038f862b5c358889b036e1f1c8a582e3146e2b1c0a682dd0cba2bfc25791988f87084c54c8a3704362c0c3e3889b22062c1c2698b0103721ae43e190bd09564632881c21b04261f1c0df918b16021b2488151a18362018c066517b863605cc896c7170ef51f1e57687c7160e44b456b917b16021af451b90cd07a612ac8ccd199104145ee36084cf0cfa0f4c33d853b0c9a18423e3d12d15ae272444d81ab22b61dec3e487c716021dd43ff87170ee21ac41778aed22b212fc7e6512d9392086c1098b03146e2a648d08b070d8645ec8968b00a2f7226c0d586b90f8645ec85e51a19136084c54c8a3704362c0c4e481ab0d5a1f0c3e3919fa15a2c02269c6c109a5467629c857885ab050416a519b8292052c01242d585d20b528ccc2b11265465e0a7817aa32b1eec3d351938d221a6433d51918b3a463e37b87e8a31b05f485d867ca3172c0c44d8a9904421ae40dc81bf213228dc8c4c7c32179461e36086530cf5461631286a6a307169c1ec45ef8bde1a9a36dc6db0e054606029807ca13312ac257909902f545fe32884c50cf5456e177915aa2fb1a7c10847c7897a1abc27b47c38f8e1fc437d87c30e7e02942d2908b102a07c4066516d85de45b28bdc4ab096219ec3288afe85ab191c16a51798d8a13fa8bbc7ff0ee9421e0dd9086a2eb1b4c3f05173874a0f628b8c6c1099e44c28b7d031051945b60d684bd22d145ae32e84a8a2d30ff484351378b4644da8b3c31b227a032a38cc719103d122e1d283af15fe191424584270cdd459623b8932a2c72bb457985ad205a0f8c57cc35115f140b61d283af205a2bfa8b0c54f22bf01440f3512d838e44b22d7c5af0b9d45762a781e6a2b71ac418d51598956130c57f81430c8a123c0b884310cdd455e0a784a6a2ab168c1ec51538336034a8a8c6450921453e4e48ad7146e24cc1638085056203fc25f8e62a29b0ebc253514b8972421a8a4c1c109a213fa8a3c35107c9451607f8170a2870d441f491418d3e116a89fc1ad0d760c6a0bfc17f0d4d44f637e877a89a7134c895513b8d7a0c6a89cc03703a9421e35e831b210e13da89bc0a707b144d63f885c8a2671b343c05131838a13fa897c037214d44b627f84cf15d944ae0e084fea253087444d512782861914203848ea24b13dc891c7c90fe9448610c8082a23f169c10551198a9e43ea37fc0cd0dfe172288bc645091d40d685e90350199440e86184fea1d3070482b50c389a22bb285fc73d0e3542ce01d90a78a720752851c3d3079e0ebc26d4af988be2be284cc14f15fd4256026804f0349423636c8702a113013c14347f7831e1fe237fc6ff0fed41fe2d683e8a0e714e41d150638b5a173a821c35108b540b632287c09633029c066493981ee17d4121482b864a418a414c325214d209e1509098904b39fc881448d89ca1232087c02f021d208e297907290430bf4844481d89da446240dc4e5222d193e327907e902f0244821434586620d1240ac30321d1203e49c8b18900f13ac861480385fa42fa3f9c32521451f2e2c590b28f83139484647bd86624252115c1cf04550c7617e831c83fb07340fe4201839a08020ffc1cd03fd1dfe0db902c89ef138c27b4349864e0d221a7c327069d09e6180827883b7072c0ed420b8606082a1d5c329075508c60e78230845b073c116431985fa0c6218bc2fd062d0c5617e8314866f0c9419b434b864e0d2a1a6c3270699103e195840e8923139424843d989d20f62245c4e509151df63bf877c8eb71dfc3ad47478efe1d1a398c77f0e611bfe3bf86fe831f1f2c0c740e58f96039238bc7cb0e2d1ea63e587a88ee31f2c3de46fd8f961bf2007c771001d1dbe3b8876e8def1dc437b46eb8ee21baa3a8c7710ea11b663e086d88f631f043d846f58f821bd23f8c7f30fe11cb63f9872c8fa3203c3e847cd903a1f3236ec81d0db91ffe40e881a8f7720743dd4765903a1d923e9c8230fa51c0641187008f73208c3dc47a590461e923b1c8230ec51d5641187548fd71fac40147bf8fd61efa3b5c7eb0ed51d7e3f5875e8f5f201c3d7479d900e1e72378c8070de11eb640b87ac8e3f205438f46cd902a1b32346c8270d191ff6415868c8ff7209434647f990521a323e9c8210d19178e3ff85e28fa31fec2f147cf8ffa178a3e6c7f90bc5143e3e7850e8e3f1f34287471b8fa6143a381c7d10a1d063e38f818e8e031c6c0c740e58e06039236ec70101c9003e36e800e8db31b6400746d58daa003a368c6d1001d1b36366800ea22700f43c642d385fe0b4a16ac2ff05a9123e272848e87b713a41ed43a986520ea21d6c32907590e9e19483a6a20b0c1c8894343865a0d0a280c4eb0a010c8e1828322a2030cb488250f5860e43d2867c333220142f60dc90bca10b1af484241df8b16) (ReplayFast.packedGroup 6 0x1a741838697139a0a644d482cb05c631f48e689b4939b320415f869d060e1a5c18489cd05960b8c63e89d1239b099433c51cb857e1a74183869706120c14136826904c6322463f8c7d1902321c33c8c7b0cce0b2c5878a5105322d1a564c2e11591472604680a0a38f0b2c8e2c58721bd470e4de89bb05c6272a8dfc37b0a8601241a751bd8a760d0a641c36d0a86438255cc54d06c50b060768110857f0afc1838309236e31f416091bf157232041658c7a858343346418c890582111462d42c199120c1c184830515f20b048de8c7ca3830e5c8e242bf86120c1415f91c1060a470c63f51c58a6e0d0a8e1d1c305320a7c49151c391fe0a6c5174c8586120c1415f42c199120c24182803b03aa14e4642817f058218dc63f51c1a36e31f41848305237e32248dec24d237946fe8db8c7d06120c1485d8c5b049646f615f8c7ea37700dc8dcc53d03a946de1838309047e08f428a91b5802a07528d9c309061646c602881e2a35f0bb440151ad85fe191c3e951ab832a066c0bc5167a2ce2b2c1718ac0a2cf0b9c1768b3a975b1d543b948bb8d7606dc8b348b7917622dc5d583f5117122de1fe83f1116d22ee45d8bad07e62efa8d4c9bf15c60ba456045f3882a11722f7c5f30bdd469e348845aa34b16941fd85c8a33f1a4c82b518b838a14028c4c1990951460e0549182a2cb06f40bd5159815602b4012513da27a0c72403c1410c8e0b4a0e3c1c7100d188e315828e84f3071482b41238c46048c13c514da062009411a828a91bf237c1fb83f1175d4376151811d0c3a09e286dd0db1f5a18e480c50db8c6a18fc7d8446da1b626744b7846d1321436e86d90dd181511ce23a847312e5119e233914ca2a3157c54b44678902119a8a7c12d08b945368a68bb5090625aa8a6c46908d625ca233c47f08ce264a0a4c14902f144ee241902481e303d407881a4a263260c25e88eca1a7191425990d2a17b02e42d690bca253053416e4bff829e0ed425348df978a0fac5ff48cd919a306c46f83f317fd233646683fd07ea2ff2466c8db07e22332861c5b901760fa2576c12315d942663b28774a11b06ec89d457d918e2f8c1fe8be48af715ec288857c960f1ab40dc83fd09724622581c1ab07fa1ae425d91889603011c0ed47678ece05c257fc125050d2be6075823c95e704b422d4aed8c4609da570c3b702ae129a563c3af158d2b5e0a981a4958f1a3c34984a71393066c39347678e2e1d9a44dc0470a8a423241fc7190cdd1b6e17f87630e020b4c08b822305151abe0a1848e8d2b066c253450f8da6143a30ac3db07b2150c36d83ac89e300c419b84af813a124637b878a843f1b4c3c1417f960644a434a84f113922c0c8618b0107f20fcc5708af30b5a087c583817f032a2be41f4421f892213c20bfc4f113922b1c581817f05c6086c56b417f89e22724581817f095e2bcc10f8b0715da1afc05885ad07d206f4855817d0cfa173c1e980350a6a0e54822421f95da05fc2578af301622c0c2d68727074a13c44e490c31602087c56b81bb22761dec3b881bd0c2a05ec84c8aff027e4542257c4f1037a1a544e48b0321862c0441f83eb15c2122e0be902102f64534069417f89e2272458190c31602226c2458b070d7e05fc34e867a8917226c2789131032a06fc56b869509e2272458190c3160206e489d87750ffe1dec3b886af07e62bcc2d68aed0c2a1c9c57f84af091544c644d8b030d2a13c44e490c316020fcc57985ad07f22b8441f817d204205ec84c8def07d205240a580c706aa009401a8d80a18707048bc4ac7a1ca2b1a581cb03139213c4861889b037a44c427e8b00a26344c457984f1037a272434a883f07ee2b84855817d02f6453601a8077233544c627881bd13921a541f88b01226213ac34b817d2042039c06980350221430e4e484f10d2a0ff4580902f838213f24e4c9c915d9196e32d82dc946f00d484a8024939313c42688a368f87425403d44f189e21f0c4e491651602071427f86c1229e2c1a816c039067d272657689c9099e28de8b28b0093932bb44e484f115ae06b4583915b0ef61dc417787c323162c0451b8b03043a1f0a51bc4ab0d2a0fdc1f88ae115e602c48168af907c91f0e3e18a371136430c58186bf205d430e34a83fd16022af636084fa953319448a64a378f86226c2788aed15ae1a542678b0107fa0fe41f98b0315c22bcc35f85ad02fe173c18583090ade2a6455e82c103ca28dc14c81d918fd1f0e5838aed1136430c3e18b0122b22c0c8b1c6c509f545664e484bf0d2a0fd457990c3139213c456b81ad22b61dec3b8902d07a1430e3e18b01139213c456b81ad22b61dd43ff877b0e2e1dc435882ef22b22bb23e1c9c909e22b5c0d6915b0ef61dc434a83fd07f20fcc25e8b0322c62b82225c771028619140c7844b091d13c610c87c3113505fe34a883f07f20fcc5708af309e216b42e7856f0ae2425c0bf86788f871f0c10d8b02926743ac3e2d02b07411f0e34a83fd233d1a563e18933037a20fc10c8ad7146e1f1486184d316021a54255817d02f62bb401a814902960f4c012867d0a7601dc82250c3960e430c57651a3806a039c088514b829e131c0bd50c3a1862c043e1821915ae452c49950c38f8628dc10c8ad7126606f484c86948f8b1f0c51b821915ae24cc0de80d3204212ac3e287c31266))) (q (q (ReplayFast.packedGroup 6 0x3e02556caaf07e62ab2974cf31070e3c62973c12d051d4ab627992ac938f03fc08089c6943b11dc50e52e59c1618dc70752e39a42382c1c38df6a5c32bcc16252df832212925e2c47d08f62f1295fd2bf177e121460d52dd824e107a96dc23321e94b6608e82768da31b8c36852d7894e12840a990f0a5ab13142534b7f87da2dfa969c66b0cce3eaa968c15902a2107a967c12d051901f600d807ca59b064c22d52cb8326415a401c1ad05de200a3ddc7bb0ee9487e34d8693243d221e445888725930fc444452c7856e2582542c913152611c454252c1a582267c23b8c1aa58b258c23b8b92a58701740f34b8197020fac5c840a38d6e06cc05152c188fa11d44cd52bf8902120c5e2447388ee11ca95ec6e100dd4aee009801901014ae630e811d0fed4376028804f051d2eb6392879520f5028e86e8bad0631027e0518003013d429601690a4a56f0e540299238a14b01bc85287f2a56b17fc1548f7ca56706f40bc52b18bae0364118421f843e0cda8f8c32923e144ee279913a905714c441552a78c4a4a9a91ac08d24e948860189220a3a300a491a50298a524742691cd23205141e61839078a40b14a4902506b8a5241aa8efc30323bd45a60dc9168a24f12d4893448d896a1232957c2691909489e0f892268be718942f9480785d2201a5ffc4cb17fd456e0d6915aa29707048a54a9989922a623e5c1cd0f9547be29691eea55b29bc1f98a72a55702342c381fea553124c1e352a78a4640cc012835908b5122e0de848aa54b0ecc05a83e497f700d429d839320892bce3168af2919315242a586a6868314dc1a042778c3a09da45bc8c9116d23660a784a491971954465435f80b60d7a465c14f0822132c25248c9919623241f783fb17f5232646588c907da2362951c58d0791232e1fc83f707d6232a950c4cb083d4a7e94f83f907ee231294fc8c307f62f8294ec1bd015a069241ac8350a494a6e0d681b70366213a605c4e309ce302a94cc10111f126f64de810301fe248a4dec8e9020226f2814d029133a40a42328c0aa52f16c4292529589860ebc56384ff03220654253869b0e4d208635e882087b7029c1fa85a307b52b5e2f5860a89db13b456b5293837a42aa948c1bf21254a3e14e829b13394a3629f9100a517175c117528980a24a1e01b8080a50714f494152858a7a09ac30852038a7e00fc901528384d60752940c367208949fe13591ba84f709ec120801b245549f613590cca4f714f41329138a4f31b3c83d51e5839a14a48f2527781d6098c121851503a949d60b780a0a4e714fc85852718f161bdc8f3526f848e0212936c3d724ad49ae24880a0a4d31bdc04e526787ae1f7c827922ca4cb00d487e8110a4c70a2c40750e1870e4382003c373000d49862488336a4bf11a42b3525d806a496e0288080a4b30b2c0ef52578096151c1a652558f3a48b2929c0eb00760442928c15d0109493e28f8420a49b17ac121524b87e225fa924d1770cd9491e2f58612a247448c27b52458de21b92921c6bb0b4606dc1fa9135a26a0c72891d1230b9144d689a8778a48345dc33750d581d6435291fc0ed083548f632e815905b9454e17782e9129141e635f9078843f087c2b448db8322454a235c8db08d548ee118874b238917762ee85e105a548e62a68360a46f1a7c2e75235818e028a919c009013548c6047809ca45b023c916522f82ba321a916c585075548ae13d81e8a453194c33c52278a8a2c02912c54306f615aa911c27b048148861b58336a43f182433c514f8c5a453a820c08f0b0a41041d5521d82aa0b5a8bdc1ad22f5486e09a8070a433003411852178b0e167290ac77d1025484e3a48768a4231adc18e520f8a26147c3054c7b8a1208ba626c8010c0930f69078af918f630f42188c4c847f0c1c184823ea36f097c8db4af9860e0c241318af8a41f0c1c1848c57047f17ac132823ea41b146c28a8578a417198430548238b0e208a904c36d066d481e1bd91eca40b150c2e183730ad143be03790ef0ad1480e1d090448ec3161c64e400787ae001c3b087d6a3ff47fc3f352018a52150c1b985c30ad245d42cc51ff8dea479a8fec761075547ee18583052136173c11051f9802241128fbd1c723bb1cec37a91c8857f477435286970b9e0afc8d991f586160c1484d8220a3e70b2c64a47038f2a1c0a8f8c58b217e077a870c1f3005a1e2c3c186eb0da601c415190e08e671ccc19b51ef870e1fca071c0e30d9947b60248070a3d71bb404d51e980620cdc24891c8a3cf023404e450f8a1e15aa8f2c5870e3d40968128bd5227625e28eed1dd057d478e1848305101d47862c583aaa04b111c812846908e225f246dc4710906233a235c8d110d211ac46d51df89d202a40c7485590aa0a7442c51dd86120c2c87551db87260d0a8ecd12d02e1475e29b9112a3ab1bd405051d38a860d228e8c5c30b31473e0298362a39702442c583ac9913023c8384c87811e0282640c5e90c1531fe29b833c98fb0c2418282c498f70c1c1848c5b81ee17d41224341872e00e41a04c3f80060014100874b046127363a387fc857f472c62d8c3f057e1a741838697032e06746438c8102f231ec0b491cf139a31fc135825f191219e463e8667059627728e7cc81190e0afc34e83070d2e0c144e982cb18fa099464486790cce27aa4e6cc81057e) (ReplayFast.packedGroup 6 0xe64197917b26ca4dec294935923214d967c3843b1ccd4d469b2937d26a22de29bec2b3056e255a9bdcf850a624dea8c8cddf1e0246447c0537b9bca3c148c88f84a6a71eb43f05271a4e20cda9a8c2b113014d3600a801b01014d2e23a9352a03707e480bc72b0eed40068008fe506ee3fa2800c38306d64002751d01720360fac5e64e7f86d60e0c1be90008b7715242dd4825904a39fc21d84251d454c9621a84331fd942ae0d9897ca02f406c5f04eeb80a24d7a5acd017085e3aaa585c15505b928769a6837d07163592240c481269502be10e80ae8aa70acc4ce40af815e1a4c13c439f838a42aa057c473243e1a6c349867926120e7c30385f70aa6086434f932b11b6085405783a113ae15449618eeb1616203c8e6934f252e43d4960928f268e1aec80e8777101a4c944e78a1d0ac218743204a1d943a0b845ac532587e211dc892c47513192c2e34f82650515273e4e782e116151ae635c91250b8d154e2a98472935f05a48fb455383a6086434d86930d3e4c0433c91cd0c0e4ddc1cf93250aa60a24407869b0d264ddc33d84ab0432236c05782dd25824dec7b99351135d4dee80e89af07e211d453f537994a629ac15a8906a6eb08cc8825351904224142418a5e9dd709849a84d53a6ea29d269ec5850b0e3bfa692cd5303de34f268ccd2503de3462520ca7714aa0a745204d459dd6367c0f78d449dd707cc0f68eeaa6ef14e498451cd8d361a4c8e653018d361a4c980537594e60fc4537530da16e435c95553079d7e07c47bc40af837a4cac46d80d321564acc0bd80af261a4c1a9b9ca6514ce0fc45345371815e034a9b7cd1b070e37629b6ca9314ba0ad4489536b92d225c29b4c5650ac6267a591cb231749478604891e0a6cf10a421b90149d3b10f421a84271d39070e0e18322a6cb242453b82b514a94d8e0f88e1ea6c33964734842d1cc1154e34f85530b6e4c3c0f2535f8aa6079a107c553041d4d769ae8445085e3e929aecf8908623e0a9adc4c902b54d662e192c0a6af002c0365355851a203a9a9c46317654d4614782c4a2f7487c3038a3c94970b848bd49af94b626bc1708a4aa2471ae48914ee1a6a207cc0f68ee0a6a33e6c0f88ec2a69f3e6c76181f11ad54d367c08d6b070e3e6a240d34d08fe120448a534d92221214547534b94d611d453353498aca158c5f252e99d060e0469b4f1b9e3635346a9837f1aa13c6e974838d1e354d169a28d831aee0dfc6be5345a68a0e341c38fb4a68b3edc1c08fce927f0a7449f519180623b72450c5f511413b762c3808d232202725c0c049008e3b724b5c96708fa2e9a230c46112d5275e4eb8b80a64b1a6c3498679243e4c92994c69b0d2619ea992c607252d45ee0a0917aa60f041c9834b1585462c5298cd2eb06fe0dcc7bf4b7f96fe2f8a962c1b3056a4d1a947d2c508fa4d125c0d32926492dfe23e897c8d471a943518b6981e2106a5b0c55f0b9125ae4b5847d08ca2ed24a1d28f16c20ad44a14b6596fe2da45b28b6a96ff2e041fb8b7e88e711cc98c896f08f226729a3c6bb06394d1623a895e96470fc45ce4a1d943a23e258fcb2307e22c7a59acb350536266a9a1c0eb02193c6e1c08f1a96cb0fc45b25341826a395a995c193033e034a5adc55f0b890e7e197832d073d275e99481b3035a23d238cc71905c60bbc4eb471996b60b8450f46718c8e050438c867096c34a3c59b44f789ee28969958be493b7289417182ef13b5289651282e116c1451643788b2967b0b9c59e4b438096076a451c2ed168521c625f914490df21bc43882e911454cfe885852493d70b9417389eaa2af131c8ab486f85c60bbc437533d836606a4438533b9f3618d47cf4b4385ce2d0a966c69b264e487c51e48a181ee107a33bc4c50ced0a9e45082a711620abc42c42a7854e0aa443448a182fe224c15a8852913f4b3482b48559142215415a82a3113d228645888690536228299cc69b0d2619e298cc47d26314cde17389d4a66b041c0bc4969a66a25a44b7533587ee0fb44c4533385ca2cea5cac23324392d0635b831893cb27945a082e917294cc6076810ca65f0b8c4ea532d81620f925c8c6b50d6e2e4294cc10325314cae1f88bce9663186c30e8b30a65306ec0d781b511d125ae4b5846312e5118623d847908c2264a979c24f1e99279e5cc89e705d22d0a79fcf7d1cae094c79f446da5e625f2233c46708d94c9e303910ca5f34bf497c49dd85be0bac17689dca64b257c0d489e4a6472ddc5ba83f116e1432e86890ca96af050c0a08b56a56b0bb495a530d8a3a4c320f5c6a50d361a8c34981eaa64317ac86552ada55a221298fc05706c107ae87c81eaa63b23d4081892ea637088c841531988ee11ec5e05317803e043298ac143031d25a61f88968a6270a9c0bf53118282477a909d21305ed4c3e14582890252079a978c4bf25e14c3629085baa18f050417290c6a617053411982da9033206433753098a9215d2983c6a50d4605d4084915903494c162a48572a52f16d494b530384760b6a980c26b0cf14bfe22c845502560d8297ec333065e115297dc335079d123e11b828a828f192c0a3848ea5f340cc22d52f78bfa19ba96ec45b25ba115297acbc70c022b8a5f4cbe90c022bba979cba3090a2f8a978c66f0e331c640b852ef8c0605fa976c12d10394bae7cd8f8b06da)) (q (ReplayFast.packedGroup 6 0x7ac1cd80351512076471153c1a73e410c34f862507c64efe1d88524a76b3404216843127694ef61f183e50d3e4eee0cf845ca773139c271916b09454cb660685fd181545ae2648bd493934a5c1f1469587c64cb42d688cf07f63022251c3e307ca1a6c34a44a18942128c34d89c882b305648b54ceb97e24a545ed4bb189d213946754bafa12e1a9a32ccbaf0bfa2ec232ac6550cb214929dbc0b107d1341e683843f08864ed666f8c73276700f482253b18bfa30129d6c4e509ce2f4a98bc4e725bf138c5ea507797b617f45ec4d15854641745994bbd977a17f45dd4d0b8b5a4c12682c013262d33c62a586250a4933ae5fb85fd17f1315627284e317b930de10a918c8f3700fc8224401821e10042e1852b09d2138c1c4863507fe1eb43d887e10fb641dc2b34401821e34146858c3b021e13a42718389086a34241e58c5519e20ea43cd878f0f5a474c2008ceb018e476c61b4d1397a217f45e74c6f887a31ba685d28d021e341621c8ce299e74e4c19b4ced89d2139427384e318020d445f94ce78d8209e219fc03f067d30ee29f8c3a99a71eb43cd4cc380a64ed2659c01b0219328e27484e32761322e27284e3099613445db4c598fbe415261dcc5919c6043c61d84e909c614e466f85c307fe1eb43f09065198531e6009807a98b310e408743a989d213941d44c3b86fa14e43d7ccdf06e633541c68c2900a60d9c943410fa75a339c6518c7909d213946598c3b0f5e1eac3d9904f0dee3164063928d021e0ea4679410f8796043c6854a7189d2139c5318a6f06a229c21d3c4e909ca16141d347af8f5e345468947af996630ec68284e909c6322c3c887af25be1002645ccb318764eb46738d0509d2139c66993ad19ce14dc68284e71a6a15e4645854d20f633b2659d3ad19ce32cc8e08d12996734149d987ab0d9e32cc9d68ce70072474c67693b5872602028e9c4e909ce474a9d9d3ad19ce341427484e3080202fc68a8d13072e020a68acd0509c613a468a53ad994610ec63c5365806e01ea96fc0c718b134561ff85c31a290ea604783a89a0b0d9c6828ce707020da461d8ced217b014c9434d059a0a0e2c61d4d05a3824ee2651cd151946339c85e8d130a6e3414679803d09d213942738585074e1e6c3c792df23824eb48224cd38722334a96fcca319ce42f468992818a6e00f494050bd9a0a33cc27484e51a2a16141d3904f0fbe41aa682cca319ce34141e5928c9a0b328c673803d065a342c68a93b326ca1e3428a85371a26170c68290cf2769341668584e909c64b7c5e58be1084642f41de8d0501da00929d9cd0b1946339c01e832d09d2139c27193b3076e0ed41d793b717d640cc2118d0508224cfc8228bab0a6e4ee61c48d12a67f0cb419c933ea76f328c673803d25bf13ec81784fd0d1e4cc496f53b39a16328c673803d276640bc99893b5884634129d9cd0b1946339c27484e509ce138c6008bf3076600f42118d0501da433c28a92a720894ec65d28b9d17464ebe3629062a75b0e4461d8cd399da0d2e024834a996713a4273804100a60d2c676440f8bc2103a651cc5906fa4eb461d803109d2138c68a90b90f021e0c3da87ad07fe170c689912f04c6334c65191c719654eb601884e909c60e2c06384010f5a1e0c85c8d148adb18fc1c7856ca757135433e53a98b0a0eb29d3c02900dd43862a280470f02438481c8b00a74b0e441e5932c8b2f199c2978596841702a41054361a27214448af405d80ba0d829d1c69307d1225643f806511fd1566492806311290d862ac8360a74301a40338852a73f18a422d539d8a32144c2bc52f5a5de4bd23b3c9ad00c623aa16ac1410ece0b52977c5fd25dd4e6e2f885ed0d4d4e6631286a70be211729cbc1a9035621729cac967116a018c53153938f5e1e129c8c5e70bca1a9a88fc0a9223d4e3e2d381d91029171e2d183f50b8d4e360db80a70d76168c1fa86fea7170d448218115833e0fa203ad231022a48b2039c59b231e027a000c075000201ca9c4c53720894e1e2aa86a68c07180430153858a260f228c1d16723054e0e29f90448c0705fc3018a96946b157c51a517da2fa0a3a9c0c4d1205d2d862d28b60a67b06dc18d518396de0b7c5a44b618d662d82105c5a723064cf410549cd89d20c0c2d389cd04154dfe28d8572a6fb15342b94b5996b23ff29bdc561248522ee1fa88ba80af0d8c02b8726a66b06540cd92b3266a04248ac5365807a0cfa9a9c69b0d1e173a9a5c56f0ae2425a99ec7a90e894c9e2a683950aed4c860cc819f01292cfe17189a893c7278c59f82e917094c664d58a6105d2291a4f2c2e314451c6638c89e4a6033e041c18f9aa44314c491052eb83624cf296cc26526412e463598b90a1ab098c86a52d58ca24b52326c64d264d123e313848ea59f0a8c96c52c38c5a4b3a8c6c559258517ce09385f297ff19645ff444b89ca112a8bdc4d5231902be057869304f211ca2a4c69b0d2615243048678976b4d2c5e0845f17692c4e8bd92ea948329049808b1316f14c0614c82b31651487e9a9840496270a8458946098c1215e28bdd31906fa3e12057c69f015e45ec1c9869b0d2619e4303867b00f2487c3c684c925ba473613c8d22a2f702bc98081c30d3e45ec4078215239a3bac144517ba2f6464610e9376a2f74c0434d86930cf209b413c8661017e) (ReplayFast.packedGroup 6 0x1394271811508021a7c20985e907ce11641a8819320ae2aca209c69f25fa043c29e92968803045408784e10e4e0fa4200835106b6104c20b8535174213e61be87ae882f0cc427285250762315413c8baf1181104e198853b277e0cf2208cce30876109463a90cf1a05045608a872707d20ebc1a88363082110069c885e9080110461f4835b0e4e0eec198810f09c20f742928659080317940d0845887bb0cc42f4852486c7043c29d85350b9e0d8c1ee8cdf0712170c1efcbc512e10f76087853b06c614d4271837d19462e8c2e184fb09261094680436399c610942198d030926342208ac363021e04542f4869f25fa4a5a1b1c53d021d045634f83dd07cd043e0878c3b080204541b183df082213ec82b84c3032a13e420984170e4e0f945ee83511a15196632a86a70e4e189446a44f986c6104408a84fb098a130c32c441187be0d8c08a8c3b021e1a4434792fd09f2233c27e81910326129c252910b08b60d6420889c8919f04541b184c3119e1b0432cc10f09d2344a27cc363119e1b04200810f09d22eac32c8bdd09f24adc5d84bab822a0d8c1ef8691119e100461d810f067a41142618011007a13f40c9845b24722eaa5e0c6930d224e2a5d9c51b06b61a52467cc3b06c61b1408a9295021e10041ef869308260f8c1a8835b067a15cc5ee43df86c6045427484e707be2fbc424d29517b116d60c4818309ce2dcc4fe897905de456c8968870882f444c19e8bc117560e441f243df86c6045461d810f09d2139c1ef85fd082e13ec82b84c5032a2fc42098726882f043c2fe8363022a13a427386c119d5104e5e089c887bf0d8c08a810f09ce1a4c27d84c3098a41da1b1c84909ce138c1b183df06a2264423e8c0a87bf2124087811507be27241b184e709c60f8c1f2869f033e410c9dc932c87bf0d8c200810f07be233c1cb841287bf043c61d811510922f042da836308020f7c5d5839107c60f9434f819f016a02e48218849065a0d8c08a8c3b09ce138c94b8417004a0cec5ea4bab887a31ca1efcbc1065a00f4076878d07be128c1aa80250caa2b821efc03d07bd233e0878c3b022a21245e083630802139c2718bb30942444c5d584271a0230bc1c893a5018e0f9c4674bc1875e1e3401e843518de124c5d9c43d084e31b25d5c427189d16d6196884906c6045461d84e709c6146c1a985b50d2a2f4c1f14413884e34020a9c153004910462098411092614941e08025007a10d463749c9887210d42138cdd0926336a424c4e909c61e6e4c4846d88fa2ff21efc4cb26610d8e27184e906c62ff427184e908f22eaa1b1c1151876043c271846d06660d8c20883df252e1a541ad852507761c9c0cd8ba315322f0c2fe8bc08d2b4a5c1f183e90776067c9cf852487bf11b408a836308220ccc61d83df09f20cf41d789c889f30dc41be8cd487bf30ec3cd84f907be0d8e08a84e709c62ecc98b83af0d2a0d8c27c854d239e2ec234ac4e709c61a521b1c4e709c62ecc61d837107160d8c1a18c2a86c7100461d884923f20d8a424c54d068630ca236c11509ce138c236884917a70ebc5ea4bb187160df46144849822a100461d810f109212a40cd87270b5a4c149da4849822a139c271846d1092100461d810f0d3619541f1854d276911b608a83e708da1a7c1eec69b07ba462422c446d976204540cf8727075e138c2364bb187ce0d6c19781151876116434c862503d61c9c46ac3bb0a490f7e1ad8c3b0af107ae0cd83df09510456271811509ca07ac2738c0109d22fcc46a83e6975f15e42e748d589ca138c6768ab287cf115c22a819f0d3e0fa208ac4e509ce0f9c08a8baf180d04561f381eb080230ec0878115065e2ec41a8835b18324ed42b985010d8a16b40c981c109f61c9c22c84df076233c218cd12d06310f9e0f58c3b021e1b0427d9057099e064c9d6811508b218a41f38351067a2e842bc84f887cf13a427288d483d7139427381eb07ce2f7c60386c109f6133c5e94bdf89ce13941f38bafa762043a1f3c1eb07ce043c08a83511762139427483e7021e07ac08a83510d8213ec46bc4cf1791045627484e5022a064c0ca845b0d3e0fa446acbf708fa261a08ad0570d221a4c360845b022a2ec227cc40111ad0f9e0f58c19021e139427c83e711aa43a45d784df09f52ebe27284f9021e07ac60c83e71182235482b819718762ebc5dec4e909ca2f225d7c33309c216b49cd83e90832113c1ad8bae974313945dd847d12d923065d088c107f62f7a1f3c4e104f2071434986970d8213f40788bb109be106c20f83e707d2147c2289023034913e60f58c19080230ec08784e509c213e413c918b22e20714349869709fa03c45de8bb1083e0f9c28d83cb0ae6235e1be8cde89f307ac08784e509f213ec46ac6c50d82305c5de44f983d613e482b8197099e306461d810f09ca13845de8bb111aa0fec68385ad11ad341e199939b07d21c9c20c835b277d13e60f584cf1832100461d810f09c21a4c34b84f90d8a2ec407883e90e4e106c1ad85731a0d306608784e5032a415c36286c1177a2ec40588c1791aa0fec46bcc170bfa306246ac8d50bfa235a683cd0707962f7621c8cde83d7138c27281eb15672edc23d899683d7138c2728c3b021e2f7427184e509d22fcc67690c31566139c6008af316660ccc95293c1033e40cc09583e90676)))) (q (q (q (ReplayFast.packedGroup 6 0x33942188c6883b705e40b489b68017151413981ef0ad61f5481c874903b6002c1174411a31e47221f0c1cd011a1b321eec03f27050eee00c8c7886b70ff453d41eb895e1fca0c6c449237d06260e08500830712cc40d4159896a1aba08ac54d06b9043e0ac810f03d60d6c0c184c30229060e13b853b09fa0644640818c822b043c0ac835b229609dc85681150bee1a14274818903061a041dd435b821e056408a868509d213940c481830d020d6c5e490ad16fa17dc26784d107ba2fe20f5c159215a045408785f70d0a13a4272818903061a040f58b7d06b60f845fc841109a20f7650383dd130d104608a8bbc87c3056408a84e909ca235a1adc4e9022a13940ac90ad16fa043c2fb868503061a0481784fb130e281c36286c117ee2fd41ad8bf883d705648568115021e17dc34284e90312060c340827707c210441e981ea8823056408a810f0bee1a14274818903061a0426181ea87c305648a5811509d20f8426189fa87c30454274815922960f4c4fd43bb83d627ea13bc6c122fd07ae5b88bd107ba25da0c6c4a50d1e13ea0acc4e309d204544c484e909c611b20abc4c915c1054e0ab8152822b07ac40f811504ee2f040c6815909c60eec1d78ba2877707ac40f818d022a09dc5e084e3021e14ec1e78ba283d70454348827725fa2f040c6815903d61a4c2718bb308220f8429283bb0e4e02c432c43e1822a07ac1f0810e882304540ac81eb09f2043a13bc15903d604540878277082213e656386750c151046273818d25bd0f8635f860a84ef063427384e3021e14ec2f28158831b056494a81150d921b0436281eb021e17dc34281830d02139c0c6827717ae2dcc5ed83e10956131c30589fd0a7614d440f82ef173e16d41cc82b314e10f8608785f70d0a060c34084e7205e25e44fe835b856a0bbc4609249168109de0c68159252a139c5ec418d821e07ac08a86c102b2182c40f929517821b242fb86850312060c3408277205e063213bc81f021e17dc342818903061a04263818d93da2d8c5d483dd12cd056608a82770d8207ac087860b022a09dc364818d06b61394273881f02b21b245e0896d056a2d9a13bc4e309ca0d6c0c68277171a0acc544427789c6139408a835b031a09dc3368bb684ef139427184e718020a44349869106a2233c4cb88a11a29063608a84e509ce138c1f08c01031a2f045db418d87c20d6c08a84e509c610440c68c150d861afc5c688c1182106361ad84f910261df4404875507c2045434784e503060634271866d171a09dc5a0466d822a139427186c718220fec10c88d288230d6c27c88110fe20f8408a810f0bee1a2c34284e50306063434084e308222d6c60844118d7e1b1c60a8411171913e608785f70d121a041c4864088231a3c404880b10261d543ff877d0cda09de8d782ef05c62bf450b8b55203e4c2c111827716650f861ad84e7022a1b1427283e118061b245c388c1021e13e429a8d0f0ac22a0a1f0c1150d8a139420883e117822ee2208c1150d920d6c0f5810f09ca2f041f08b6709f214ec20888c1821e17dc34481830d02170c46044f9822a1b040f5860b021d0f8608a86c103d613e4087435b86b60f840f58115021e13943608bc1177613e640f860a89c3071427e41eb83d613e427045b58cde45dc5a044e189ce13942708c0489f304542da86c503d6043c2f485150a361a4c34888cf06a211642b98193033e13f43938ba109f20f2c19e45b583d6043c2f481150d261a4427284e709c630044678351156507ae46a81150d1e1a4c08785e903d60ebc2da84a503321a4427384e308b22f5246ac1150d1e043c2f485b5094a064427e45b5822a043c34786930bd207ac1d788d50b6a4c5a0f5c3e303d61c9a2dad295022a043c33a86c911aa131c27385b517b5235608a810f0bd2145428d86930d1e1a44467835103d61c9c1d784730d8a15cc087833d09f225aa467d3bb07d1207e087853b0a6a13e2209c35107cd05665c382b5131d04560ac881f252a104c08a84e70941212614890c4903f104c08a84e509ce13823d7c2bd2189138623e898e894311f44bc4159822a043c27081590941179e2f385e911b1128627384e309ca30045ea83af094217a4305853b0799056608a84e709c61394600810f02b214ec2f2cbd5075e0f3a0acc10f09c2045427384e3181a139460085f70d0a06240c186810c1617a45ea83af099605645088b5105d217944c844e189ca138c27381151802043c8b584e08d2b1a5450844e189ca138c2738c010ca2138234ac0ff132113865e992d70bd2128222ec81f0efa0c6a209c1151816045427284e7109230121eec2ef0bc90d6e27284e71809045608a819506b60f7482b83e189ca138c60943dd86b6139427183dd08fa265a1eec11506c7065482b435b822a065482b8413022a068c270810f07c24e441ad845d07c60cc41ee83630d290f7608a83e108260d6c3d7845d07c60eec314810f07ba14ec29a839891830c7441fd2150c811ebe1f0811508260d6c1f3845d8d32113c0f5435b8162068c0cf84e10d4e1174197835b06a2043c27186550a6a173c32cd29f1745117622e849d07c5104e1f0811503362a640d1841287c31a7c08a819f07c2116a2f2c4bf107e21c2209c10f09c24e44209433d8a760cf220bc5350c15104e29e860a880305d40864115821e) (ReplayFast.packedGroup 6 0x28960d88063027916ce2d982109407280c21284291cb1280e730843b1f05212e2b0884a909b28945f1484b83760fc42d18520907b1ac49208316907320f441c837d06d6364a423c2ed140520f641c8d8906e2362a41cc37907160e147f248378cce20d62c3882d805a20aa3fec439084e3fba3adc4350866108c7fa44bb896a12fc25d8c148da30ba456c46599bda3f340b58e6e8a472f0483145218d7644d228ec8db02f1145e0c9909289bb1b0c33c44cfa48a01b2199c6d100e10cc60d99346865f37dc703842d1c1d0aae3fe875b259d008e15582b702fd00760c882dc802f008c1978333003a115c0c9801725fa1a4427f883708fa213200ec01d0a2d0cb65d98439084a3e92011c4770a3900861c48fe6802f005c00ec46317f1005e28b8017003a20b441e401d803a11f423a8836803b213423b8838802f0cbc97e83310666115c0cc86990952057400b8bf5065a137200bc023003a008400b8523099e148432c452397e2147441b4521865e0ccc22b819906624bf434c84a917e2137a28ec4751071145e29185170a42147441a884a907b20f42688846906b11f441a4bf988ca20e25fbd1d92679112e17e844b0ef6456a416c47d004600740108017105a134432c4bf5a5fa1a4419783332596115a5f8c47d08ee2134267884697df06b40a181708cdf1914358866e900f42644034be988ae1a44965479986d20f5c5d0879924592b260a682d693bb2b244ee4bdfa15a136a5eec03123ce14c493042db84660a24143869905b51cce018873325552f6e298859920c21fca5ecc1b305624d1a5a1c54716852f5634c8678865b0cb419883ce8d730fc435c46ff8d66029c1fa85a30ac21bfa5e9c1bf06452f468aa91950f8120662d683e28f73191489386ab0bfa1ee440c4ac985de274a4eec9d313ba2b225e4c2b70566259224ec6a7093a2a6a5e2d39308052d7e11982c694cb0fc453249e781260f224f2c2af145d271e4e388f7020624c24ecc9e713ca27641778b5e93cb0b844f24bc394fa0fcc5464bbd8bd2107a1dfc0b5077d2eee5dd8e6b087239da5ddc43b087a3eea5a3c2f1168d2ee65398909090629da5dbc6c324512ece7c184271f112ec674384351d012ebe21d84391d592eae29e826d0c252e8601883368463142c1184b9f82d2027a5c6c033066d10561978357024e116420a8524970f14b42a2821e96fb1b0426784fa96e7080c8c64b678596486410043bf877e1c9a5adc031011a027437686f70f6a1e2c0ff8503066d2d561f9898a96a313541e9400b8bae09340054b418c5a4b9a599c49311412bf68ee91c495c30d449db4ac7827647b2559c04906561b3c366840d237d2a7629c90b095374e6c20f45738a3614542b94a998bd22a26249841e8c07091c30143d9814e06b417e84e9268e490c3bd931507b12a0e05384e90eee1dec38786fd031e04f42e3c15f01910f663bc87f10ef61ea437e86bb036e171c2d180a70a520f640658585012e167481f93a894eb0b8489f49d3a38627744f589d294e3023c93a49fda07a471a4fdc51f083d27263bd87a907ea168c053917307a126ee2779184936f08340f3445388a60d924cbc0b12656450a4c8c97d12db492c4bb42db83320b6a45dc0a71175235e313828d051e08dc16348d58cae4c0a469c6532181125624a8418919f4d749b048338bfa28e2363d2ef17d119b6450914e8cb320cc01244af8ac207e2187c30f26262602187c2a9056a249a04dc1c120ae1a4401b86590d2e13ac04d830f25fa116c029919b095d026e81781750136452c26881c120ae1a4401b86590d8e1a5c85684eb0cda067c09691a304d209b4520868b9bb210e46f4466da5fa11640d280ed22b112461bf868a88a3124404f409ba29640bc26881c120ae1a4401b86590d8e42b48c5809b0a4e114400c80ab02964a1c0ea93510cda443c04a8bc104da0f0c27c88c11f0e14a47c248c18a6214b429990188137026c04384518382415c34880370cb24bf434b84eb20664be422c80cf08a1026e8a5902f09a2070482b8691006e19643638697215a02fc0ae84eb0136027c37b87e911824bf403b93512336033c103866d234609b47c38f891df63db433392169183020495d805325f1026e05f815d0062026c37b878b0062202c19b445180a6466c22881a4903f4d2453b855f14e9202e23d877d88f22602363d02d0f1a0e4c28a92dc8d5f00c485c468ba4c2027a344c03119e61012342c2b3258d1a064cf82b1172d19b616382692565196681784d109411796231847d132916d615889a2894312845ec84651301128623184a089f314642898574895f033c0d243118a32144c2b9430f833205e217dcaf3231a4b0a124c235050d08be29b854d072215e2103d19b02f1076e1178ca703b6307c15f830705f60c2418284af196e09cc62484f91982338464a8b090492471c1878311040e081439c874d045608b407080dd0bbe176c3fb44af845e329c9578c6901b212bc123826b19ca175c1178ca709f2338464a923b189112be9578c69045e329c1838197033a13e466081791892093c0b489ba83b712bc0ed91b7194d076e2578cc1255e31a41838197033a0c2c27c81db189112be257822f194e13e68f98cc0895f32dc183830906160c1454d8a9d0532289a236c02f02d20282117c3070612316c11f8af919b2)) (q (ReplayFast.packedGroup 6 0x49d4554502da05a4e7c29252df80464b7c15282ad12c54b7e96f817ea5cb00e466151958c52465296fc2b70566248a96bcfb71fc211147394f379b0e28666bb84451a5d110e71e8f3b08863cda256c4ad14314b3e5308a97056a245a965d2cb071a0e047c252378d2248da966c28d051e097c16352cb9aca0dfc6b84b5f851a2d7c14752c9888a3f4a963c2470c1d4ae663c82c4a1df07c48774a57921629fc15a8a56a56f144428d860aa55f0f2424d83d2a54b024c0a983c8978b2f1485c51e186e235e2669c3d70806334c8f0529f856e0ac44f4529d99763fba7c9cec71f1e47f47c95297856e0ac45b651fd8b1602441eb91fd24d949d60ec8b1ca4c30c242928d030bde4c3a4afc3d7245a334c20145538aa6257a92ac62d025a0a3412f8b40a49f3f8c7dc84451ce9492e5a0805d15e5492647f890505522452923c54b0c5d490667b88faa473340c14552299a060a3a90dc5910a49486695384150be547e64649090a3e734d43114ea7a30a3a9a8cdc54d273d3a0618386a71d02466a8f8c6a10342116a8eec59119ad47668ec8d6506fa35aa8ecc38507163e028e7c6990b22340a8e1c3cf07a60ed426d51b7a04643c28d7d07703c5469e68186a6a3470a6c522519b8cae14928cbc9bb0c5214928cac3570ab545de1f98b70962f2c5c8bb8b92a317404c31b900ea31303c48785185887610f421b8ff8a2ff35ac7cd837b1f15340e31586270a4911ae2358d02894f005c0a984a68b1f163c35351778546257a8b2d1650c7e18e47f05173a2e6360c8bb8d7ca2e745cc7e083751f9d45ce8b9917786e60e346bc517386f63efa8b7d2e51bbd45ae9b78de4a2cb3df431a8f78801718dc295800a9f7b0c9c1948fbca2b31afc65d8678a2a7095c0bf514da682358a89ac6990d3e1642899c2390049449e09781a48e9f1d3c945421f8a5a087a877c0470a8a43ba1fcc3f915a5446e88d88530206213a88dc0ff020221b2871d0e323cd445e04981a4a1f3054c2524b2d87ee2cb2597cb8305362cba596c3eb165943863358669202543263b586f2a18331d422b509fa3ce0f8437642418bde09024caccf71329425e2c783c8a12b19ac2cd501ba0360c72445c29903b2222a849c585065214bc2ea906f20d142061eb8074a0f3329c0128421202f054c1db809482ab0554546c151004929f627e84fb0326469a53dc12501f129a665380d294cf48f44504a659b0e031c7e9488b83f2405c8424889911622244418a67276e2992444c3f707da22249db8a7a911729a4546888b07d64edc53e44ff99ae4be2262c6c1098a13fa730c4bf1cc116de2db80b38166084283bc05900aa0692821c497177940fe1f8886499ff00b467f5035848e4332819d2c3083940c600f81108f874dfc30544eb89d61f0a2a8c4eb0aa11276275849c953713ac54d4b6989d62da2816c4eb2731408e275939aa03f13ac9c84ff589d64a72464c4eb11913fbe27590c89fcf13ac83c45ef89d617ba078c4eb01e128de2758a369fcb13ac84a464f89d6193a7c1c4eb21f13a06275908081cf13ac07346a789d61a9a0d2c4eb0349398635592f6863306b41708319223500160068005013917b628d85ed22be0a3a6c9c507075536262e1906698132f3c46383f317c52fae60483ed17d534562a3871e9a2749b41eb92550f21343e1cd854d0ae9342e28a85749a130acc4ed4d07a2ba085c88a4d0390ca218423488689a03493c1e44cff818e07aa67dc55f0ac626ca67cccf913f113be1cd8d3489d713ac2778d228b6316c48f7430f861e2de44ab82af159933e699789de99ef454c47382e311d133d623a8477123933be6778cf388ea33c623b891499df244423e8a8e99d746345794bfd88fa11dc5fe4ce981d6099c0884ce58a6a491a671c645096e20f209cc139031d1eee25b87ba975b047408f8bac99c31b248a44803817200923ddc143222e1eec4014cdf87fa06e481a4cdd87ea4b22381c7030699336e3288678819b033406580490052023c03892450141336601e82c0975b2eb45a146558056486a2a8c551270d005e00b865499af005c6784153802e054a103c017040d335600b919a9997005c99a4cc1802e45ba65dc017269532de00b92cc9957005c94b448b802e122a653c01722b1328e00b914c8b6f005c2db4a37802e28da51ec0171479326e00b909e992b005c84b4c79802e40c263ac0172065009600b80248a4b005c2924c73a16e463c2cc4c6fa2ea159a636c37f174131ae1928ba1006244ca3a7cc6b0e9d20a6298882898d71ec42014c1998320f3a425c2b310951ff621a87fc8f3314c43cc49dd861a27722d8c1ed21c1114e2aa8452892b17c424a4249824a09221dfc5b1077d043e0878c6a98d3043c66b4c2d821e30b262cc10f19f131560878cf6989f043c65d4c4b821e312a624c10f19f530ee0878cee9867043c67a4c2f821e33fa615c10f19d102ce00b80b286030c0495c467185d219c2438c1a910e130a60e691f0983f10f49b349eb85be27aa051c29b014530661e984cb0791305e03081fa982b043c64d4c13821e32aa608c42902b11f0625887c0981b043c665414f829e132c8b24c0b83be1ed462c4c0780624722602c1bf232d300e2b085c897f31afc2e746b983761ae25fac4d120412fc615985610a412ece26183c88a2f0a2414386910a2d) (ReplayFast.packedGroup 6 0xa561578294855b4164815845508ae155c2cf429385f6078c8c681e502564e7a011c023055a0a4a1a1ccab07c50c5e5d8927f212e087406780d1042a0b14163825f04d233ac18b91c114420d9218bc2c5212e0854163825f19d6074c13480d1019e49fc01b831725764d34943925b2572014c7f290dd11ae1a7c68191cf26f20d0c19f836486870ed41a14317a12e12bc27082790d220c5c1638269058a097c10a8ceb019e49fc946841a8d532cfc4ec91a70ac244da20dc037073246349668125260a106c41244afa12e0b1c162825f042a33ac6914365a312209218bc037212e0344163826900ee081c162825f2306085467581d3019e087493f829100c20d944f08d2304f2138467386a90d2212ac1e59305034a4b3409f81d7132a256c25783171dce2a124f0c153202e27821d9d347063a2e4460d4365806e034403b821519d6033c1cc83cf231a2ecc96692fd024a0ecc1b2851b20f220921a1d27f1a0214fc1a14d01a55e0f3c2898d0121622092256c4bb097212b259ecb3d16f52d3e16f82ed169d44de89b8b4505d22e6a8c1cb95151a0b5a8b3d16716de0bc44ef5097a4fe00dc883807b009e013416282c72752495412f82690d221a7c8be8221212e470491b50979f0646dc4124bb186120b12219c433176142060039080879b04b48a781a5083e125c24f83cc97530f4c1e78499212d27b65d48b6305de27b25b5cb6d0ac22daa8b3c2ed05d627e2571ca6d05de26b23ddd16723062b8a203c4070f754a5e32b815aa4932df420b499592b6276c231847d1329469e59f89d90ac2276a5a5cb4b16ee0b8c5f34b89915e0fd45b84aad996e173a448caad1121285601a817702ea13aa4f0d2b90349256e4ad846308ca258a4adcb8908fa256a257c3170ef612bc231877108ca266440d8950895f1dec38b87770e5601844f084af08fa24324f0ca15181e21c44c949c1820604044764847908e2b344e082ef15dd211e4238b7b05e22782423c2eb108d44de4ed89e89d474cbc1e74d8986a60ec42924bd7833236225aad3ad16fd28b642f83fd16a9248634f91ce81e705fc490817f145a0a8c47f40ef81de03ca5d1c29f16712b7e8ca8c9492430adc4904a5da26e2972521c69f25f128d6954851f151125160bf89451462158456f49458aca28d240fc81f252d0a4e1498944852b008c14a8a428b1f25fc5eb847117c916362c6858e93f727ec1e4498b9d462e8a4b4d36b12d2262c1f5899aa13b0f2c81d441b8926106a81fc58721c53a8e84e88c507e62f32591cea316452ba65728aeb07e22ba24f2d2df2492279415a931293cb279452f485f90ce40fc42f4921854224828a0c85d12fe0ff44be502da28240b289bc565226e2e5a52ed13714b9468e8f891969d2b0c248d34d0b9f9a38240b48e9499f70ac414c894699bb4b746914be1a1e22092266c4cd02f91a168d192f680e719ac0b780728d034db434286809787288420b4bb38c5618b468183b106c916d62da8b9a9747230c5e583f517c12c8e5918ba296772ecc1e94a218a36342a50dc90305c6245a505c2ef167526c60cb8178910f33ec5108565136121ee505887b07e6286a1adc8871786221c66e835aa6f332ac1f4529794c62e9c2b08ba4a4e300c49385277a52e4de289bc5630abe297a338c1a901fe12fc338465f8cbe2f6a87ecd0319813e0e00a90fc9b13064c0bc4cff870233fa563c5291b110de61bc8ac696c30fec5b045ed8bea17b2672c03b24ed195e32b939884c30984672445387ea44da02dc05b08a52fde24983cb0a260f1c00f8515083d2f6e0eb8f82950706c45414ab383562fda225c4b708950f661fa83d883d700b40f547b98b0e2f6a286c50d15651ae62d186b8896b12d43dc44918a5a12422b6c1f30ad90b5617482d4a75b4eb41f98bcf090625da9d6c85d0906231a8bbc8af22ee2dd2956d2ad14e54ea616283bb006e441c95c92cc9d4f0adc458443388663a9a5d8d18517612ece5d983ce9d4f10e475352afa55e0f3a97ed0dd25f924463bb872b03ed154e2a98910a3e747cc2bc53a5856a26aa9cdc3c3078a146400c81e697270acc158891c94b70acc158898c8aa7154c15882b71725244652d8a8f056a244258bd02308b1250e4a18b1681e703cc0d2539984760b629c9d231231e41a266dc9ad14da0bbc5294b3f99b62cfa98cca4714760a7452752f7a5ee25928d1d1a3122d336e98c82ef05c2294259fc9b5167e26aa5a3c23905ad2afe33e8cdb09b11b463688abe93d727ac5a3539198ea116290dc2e116912c4651e921a836b06d44ab4aa594a62a940ec8b10a71726fc56582ef15c5465e8cb86a6a70f15c429253838cce366a9bfc1ad06394dbe80f87c6a6cf0a94159817ea6c307c488f534b8e7e447a8ffd1ff20cd4d269a48d8303da3b429a4c1f303de34fa248c0310921477634c91dca3c30e2c8f0534183ae07947c1c2bf1f054cd68e083d2a65f173c83192a299d733ac5a05297a52e25541598972a65b14ac87753179d8207c46b25315838a034a985c17b02fa00d466a44a786ae0d6425353058332025463c4a5988e22962981c41d10494bf61848c79004a0694079828e939b02a44e652f794c20a7c58d52e781ce0432893cfe5224d49d60ec911ea00300641b24e7fa03e182a1b8c37107123e32010d0011cfe0dc40104aa994c6))) (q (q (ReplayFast.packedGroup 6 0x28e0518217052612bc23042af842e4632051c0a30b7a0e8c15783a30436085c40782fb08c10abe50e8a6b12e60abc21d8e6526c634b2257c0a307450abe50e8973087242ec4ec82af0f7235d2225cc9522190cb650d89048147016c36282170436172c82b84fb21d206440c980a3010a0cb429b822f007a12bc889810d068a4cc41b3856f16fa006c22b915d049226e440789951df23dc475f8f7323fa3dba196c2170436016c196880f05f61b1487480a3010a415c0c9844b0ae21182225c44b04c60a1a196c05b0d8a43a4051808503a242ec998832c889746342774449a336149466b8b168147016c3629057032a064c0d390e909f6172c10d8217043a028c29b822f07d2112440782fb09be153c0f380110f1a2df4261895b092a296c54f82b10566029c4d1899311f2112c4cc44df901e14dc14693510796473a224c5cb00b61b1482b80a3045e14dc0cb90e9042e137c2a7829303ce43ac008801b24c21e348db851f16fa49248538a03043608741378233132a3dcc8a68dd7018e112226fc0a3251a016c36285cb20ae065c051853709be1824553819121d211842b7833b0c5e429a501cd751a5a20e62188d6c8c5f086c4dc89951cae10f47be460996fa4a3226fc05b0d8a13ec051822f20ae064c2e5845b251a14dc1e591dc8147086c10b80a309be46341cd883924ed137e10d805b0146085c40782fb0d8a415c0c982872606016c10d80a313ca203c36290570326123c20b8b7d26a11256989847d08ca2a1a051c21701460a4c8c6839b08c1028e02d86c520ae065c0c984fb01461824326849509be19cc7f788c90c5e0994143460980b6028c13b86c520ae065c2e5936f16a9125602d86c520ae064c8cd80a3092a45648ce44958146016c36290570326466c0cb84fb0c1219cc1cd8a031fdd028e02d86c520ae065c0c984fb0b962a9c05188252606408c24a8287248e3fba26fd30304dd028e02d86c520ae064c8cd92c309f643a458e84df23b2172c0cb8aa70436085c05185710736005c9208fee98e7408c20c4b5598e6209258ec05b0d8a415c58e84fb0986172c0cb8b5518e7408c20f8015214d2d5602d86c520ae172c0cb8aa7119d2c7602d86c50b96415c0cb8aa709f60f3c1378b33119d2a9e80f8416953f2a7c1588ea6953f2164159886893db296c4ac49bb93b60adc4a9444992a621847b784491ee9028e4b38aa9163a2e9c5b189ed014526e646a8e8105b618ba14ac29501e5016e02d8472822b15348ce405780ae0452497d0bb22b11ef64dc8a9f05c22a9a22fc47508be2342227c2fb1a45016e02d844f251919ee2c38c72889f016c19d83910ade15c42e585cd1a4619ec86683d123e2113c28f858d076a0ee48c990c11cfe433c450826e8cf7348c19d83910ae2172c1e591dd08b64c8497c44d782fe11d423e892e889f149466b902308a9016e10d805b26a2113c02d839b0ade15c41b385cb0b9a08742de9137204a0d4426b87bd0cf62d5473f93251f31135e1cd844f00b616f41b3902506a244dc2b785710b96173410e91dd1fde32ec00b8b551cfe4c9486e444f80b60e6c1b3821d0b7a44dc81284d706a232ec7f7844f16aa3e042128f9689af135c2de83670736016c89b856f0ae2172c2e6821d204a0d443de89bb16aa182c2a8cf8108723e7a26bc5bd06ce016c89b85710b96409426b91dd2539135e2e585710ade40948ee8fef002e135a02dc3d3042e0e6c8c6856f0ae2172c2e6821b0aa2203c4f2830905f649841e7858d0762016c143823304ca33949814551842e0e6c8c6856f0ae20d9c2e585cd0b7a326c65d9137079e44347f7901f2176184429282650762016c14385511407113c5014c9b842e0e6c8c6856f0ae2172c2e683cf19360c2417d92610a3e16341d883b51766016c008801b050e108496c90a704c6233a64dc5bd0b9a172c1b38571042e0e6c2b7821d26e244dc9c4803b1936408c19640bd817a039a64dc3cf234e14941a8835923860ee405e817719354e262e685cb073616f41b391370ade15c49c485252046233a9c4c3cf0ade15c428f858d234e490622788ce99ef1c644a9848313b5254e67b924112ca0b844a953718ae20d9c2e585cd0b7a39fc89bc1db192232fc3dc8c2493b7276c89b4d018036340297bcd6b026a397a67dc47d02fd1a1697b8cfb0d094db64bf885d07ea25da9b5c2a1127929ae5358906a68f11ec23c891494d711f4535532f88aa128298bc1c526e10d7602e835ca627243423189148b5f1b142d752fd8a763202954ca6b147e0a5e14b8a30a34f1494923858c80bf0d6402f518587d202e48ae4a85950a396421e8f888b73232429245558a6e44521afcd0305190d76961835d06be155414640bb8b7202ea68ccd19120d2c9614f82b7164902ee05d821090a3214444682b51101346651f82a314d524064808d1903e607b46de50dda30a0cb473180ed1535425e14f8b289dcf018c4614973a62e3e1249dc93b054225ca2a8c6a70aa218ba680c01902b641da659c011196533ae681828898374c3c8754bb18a5a14c47d64b91805a00cc6964a85887210ec734497192e215844b949e1a066316a4eccf051a9207c475749019bca346c0f88db891af343c2bd46ffa31a0e6a257c03d2711106e03181b10dfd0d9692a8d22855f3ec421c8f86852b0a5448a82971201) (ReplayFast.packedGroup 6 0x14e401280ef04de16ec5054b35a3e2348a51bca37165b1a5c8f891cc946f086451b4311a5760c441e44a3781a208548b08317019e039c59680351656470410e853904c60f3c59a8ceb146e00640499017224e335c22a8a21219d28de9578a36966b087418883b900ee0092596c035214d2cae067919107d1201e10c83168377201c8ad41b5836a42ac5ba41b5837606d258fc21d12d22d9414d8b2b165a2c7a595c21d12d20a6c59a8b2b16411f0e29a87c2974b40cc533425384a64ac25cec4d502f922d65d288b507ea2e7207cc19b01f1127662d902d08aa21ec093849c85030a040f2521b940643d28e1c563183905ee0de817b020e04240ba50f592420a3a877d1c31aba3d8c1c38f5896131b045844d7f876a107a5f6c519167514760de851c87d70fac5f648df843a237c2418968994f40a42e1921e93ef170c87749f5808242924efc1691bf503ce99c80f293ab28843e34175994e05d2329cd7f084e361a175c6530d8219e216fcb0b21ea27544ef82eb05bd26b61398a3a910f221c4d689f70ac227d2336c66d20b9486691e8bb709b547767ce91059b3207cc807503d8cfa44149ad4ee98a764eca6cec21d0af520ce81e92aa89b320cc6ce81ed1dd10f061e084d8a3b323047fdd1d91ffa14bc7fd51d98a5214ac7ff51cfa39e3a124efd33313bd46a682391a8a39f096c7ff51c3a386357c1bf8d5aa3870e341c08f5a9d6b14c475a4b2b87da2caa8d4c6570a492dae52e8b6a81f3067c07c80b4942b285408546ffa2c21bfa5a7ccbb26a52cf65a78b3c81e719e40798b08a34f383474c81691fa146562d59194a34746ac83f424186a20d0a11ec23d048128365068a1f07e621f289ed29b11d124fe49f8958a02b316c80a91a283c3078465140c9836e44f40644a8d85ae4874546519d858a028a83bd077004912ee4a9806310dd12b625d84ac9e7f3cfc5d0519786a64de28b3c87b08ad2cbe9c08d6c962b46ac0a540bd9a0a02f40864629962a2cba200c0e908010d5e3148356a1af145490c4703864e1c0a684c69f23b912b62568d089eeb4a9c8674cf999f2233258ac2b51629389e1aa8e7e96b3233c5ac81ef1c4d21ee0cc819f1ee921e66819144847721ec43c83fd047521d68a8816f02da36a211dc87b10ea21e211cc23b0471342e04691c921ae07fa32cc6591a15454672b8f7702d6375a8a6c4d102f907060e08206a28b280c145513788b61082899c137027634ca872c51b0c4e4c3a561caef159a0b8c5614c5b8d22316a79fc03124d528ae1cc83a300a64442514cd0f267523f647e8a2b056a28a2687c6390c7e4042455cd0f0745092e1258f3e86af0d5c22a486fa28a21bc45582e110f937be6f780c71b012e265c48b76a1bb0e241c58d828297052c04a4a6594ca37d25f4c58b21c502e633f918d01711c9e655872696df2fa422a465996de1962845c0ed218140c600a92230a3648aa03ec01500f940562f884549cff02d41f4423d860e08f2254c1530951363668293312721217e80a885f06fe0e046d04d8b9cfa3a5c1c38d32898b1b042628651032e2322430c46310c133e623a847d10052dbe0b6816f1b612d260df8206897b2a5c54784bd1365106620c88249637070426890e4961f0b1495c828e93a32c3c58d82e113a12b0631a860494171b2c73f49f982ea32ca4f5c7fd167d277691482c493ab2b0456582e1137d02e61f283e301724d7a1c1cd8d13aa0e0c1c78d8a93ab36347f483851b2d274e8d489d3266e27e24e9c2f105ca2d224cdccf916de282c16482e919f126265e382f113ed217e6c8838d1ff91b4636889d313ba27aa368c9dd0da2274a401c85f13120fd44cd40b5816a200a16fc2df13a940568088fed070e366a43ac3f110e9400610c82c68c47188c1624ff983b60e141c18c3088b3316c22c4d8d87160df41c48d8c82eb05dc0ba81a496832d0449c90589fe3004c8184f99837a332c0694f75812a31d275ac08d03d53a9e171883c9d3f258c4d182ef11f13a0674a82c49adb254c23e89da9a8f31e41474adf82d2384234dc69b15bd197e32f81e6952b02cc110475ba2a22a52212c75b08492dbe90d8b6e99fb1a4467e4d4383ae40ac15f845b0d2240b23fed23d1142350a212c7fd1ff2109480a4d4385b20b5c2f892d09a4b15848454d09943e12cc50b4239847216da67ec6990d3e465a49cc8a1247a24e264dd121062d2a8e94b842094a32a8c52881d9161d21e643d887907ea282262dc6990d3e1a848cb4c39857a0c5a533ca6718b5117e1fe845e94b70acc47c49ed94b62e0c15b89ec94d729ac2cc4b5996b23fc474f842d1d0520ce0f781f31a8512a600b84a88c07180c419817e91970b5c59f42598b0e1614786424d97fe232c292424b849609641268e44849739dc1258f568cbb316c32e88a096ff00cc0168d2e9613325433c49d99a1227621dfc3bf20012a7e11b8cea90a32a7c42843f987f2224a49bd2d31f6219a47d4429985320ac414f8b088533252414c893696ab36840f78d46963b33f43338cc8962f309c61c866718692c2e8b3938a955b419c535d061066d286e35f8aac9407067c98249e39a4a07cc0f68eb493b30fcc4f149b98bde407c137429584a2096c72140f38d32156a011c295004603ca317cb7f0c1311dc23a898089df2de45ba848312ad137e585913305b1)) (q (ReplayFast.packedGroup 6 0x3dac7af8527006232ec3914b43866e0dde0508784852f220c3858d61225e3da401b83771e9a0a5c0f790cd1d7a3d7c1b080510406020477b836716b50a5e441870b1ac244bc7b48037219a44e47af852700622d0c040829700a61e0c9048f609687220c8668f5f00621c2c6b08f6b2272149c7ab83670e4741e419b42978da61c8c44190cd1ebe44bc7b4803706ee3d34040805100a63af47b0836d16860a5c6414cb181aa044a385c8831caa3bdc014870b23ce1bdc3c591ef1ed214e47b58ef70052479c37b878b23de3da43f4808d0a6207ac83385bd2155220e1bb8f4d1baa32c46b090a511060d9c77b870b0052479c37786e3027601b2441cf6711063d846ea8cb11ac200a47b5853106de1fcc3c28e951ead40ce29c937c9ecf0f747af488386ee37546588d6120663d348478ebd03da443c7b380c70716220a887ccb11ac20ddc7a6908f1d7a07b48528dd506ce3d9c77b90f1818e42dc92293a6a11f32c46b08dd5211e3daa852ccb11ac237547b58049008e3d8475e908fa31a080c7b3930d1ded40ce6588d61206601240238f61186e3af2819d08f0dde1b8c05f90a51ed240cc7af83771e9a32c46b081f31baa36749d3508f817e37546588d610052423a852ccb11ac20ddc7a6813b214942ae1b3836f0aee15347b050a586ee02fc6ea8cb11ac200a47a690891d7a011c0f6806b0dca1bc4847d1e71ded42260e9821d222940ce7b58531196235846ea83771e9a07cc1c38ff1a14a00240f54cb1a0663dac6ea9089017e3fc47b48f67019e32c406880e7006e3bdc56387e70dea04340ae809ea1133fc47b48f6b006e0ddc7a6910700f63af402981ef1ec23bdc2c392011ecd3fc66ea8f6b1eae3fc429c93271ec247047af85310062488483cce950f0940ce1bb826e9fe3086c10e803706ee3d3403d91072112203a4fbc0c713ed335e94680a28e17031c7b3437786ee35843858cd7219a0e147af4cd78e1639547b58cd7153a3da429483771ac200b43f987851eae375474ac0a11ded335e66b8f569cab43347af4cd79caa3dac6ea816919ae3d7c2988f3f011a3bda66bd0cd0e170ddc6b0824704d239547ab8dd519ae3d7c6ce870a8de700ac379470b82d200ac09a8f670de7031c8e886f30dde1c2c3719357020936761b383dc99af09a421d8e548e6f14c41c08a6a86ef3dac1bb8f690a521cdc7af8ef71baa161c01883c31ecd32ee1b3836d23023d8239bc3771ed23d5c86682691caa375477b802f02d2472437b87e9158e3d9a1bbcf570a722a746ea8e55005e05a477b91c90dee1e2c3f483770a621cda1bbd0670b7a4c9c8e0837717423d7a603c1e318720d821bbcf6106ee0dac7b48737a3823d7a050c08d0e6e1bc43f191c501420ba490b4b2b8a5215a48ba9066935726ac17882ef145d26ae4d282ed135520d68e382cb0e721dac17b44cd806600c46db43c7925e2cac1e38f871bce00c40ae84cd0f161bdc6038f06899b2cac0bb892f078e3e1c5d88fad066e0dfc7ce43c7878e2cac49781771f0a14a465d84d50cc205746ec8efb237605cc0148d64878f2cac0bb8bb10cc205741e38de5006205cc78243c7965605dc5d88cbb09aa24bc33091bb078e346c8b588351b810f1e330815d00620f1c2ce882b0fce0e1c37a8c071a910f1e0ae857f1a7a161c6a483871e7e021c85d84cd173a0f1a65dc4d3275618ba14ac29525e639a263fcff1221d2cae26a8bd313c9135626a8b2a97ab134c3174b2b82fa1354136867c89ab134c26a862e816b02d48a34383870649da103c1bd00f201dc10349b18a623cfa326c69117a9106616392db058905de29c892f0c9a05dc0be84cd13622cac51b93270aea28842a58418936306744d84b2b925e193446b4a378cea19cc464857482ef42ec32690b3153a4ce45e981070076445454a812f217642cc33e8177020e00ec534492fa2f64a322dcc6750ce6407c2dc464da2f64a348bd8a370ae215bc10d892f0a4a193489c82c7014524be49786bf22f628dc65d85710ade423c10e851f16562c441dd83c4965745ec51b8cbb221a466413580a2925f24bc8bd8a371976443410d8c7f19ae2cac0514cd7845e468a63fc39523452cb635b8640925f45ec4978a3798fe28da595c26b058d28de10e80830146483451b826b0f8d28de35f908f241a28dc8868b2b0a9a14e464a4b2b8d32106696e8418946f475c54e89e69417086c16349e7843a020c051406580ca221244fc35d229d05ce8e4918f242d030e0c380c302e521ee878842484f71454288827a909b00dc8c043c38b860dfc535436387860d8a2ddc21d01050d8e1a88bc106c60fa21e1c3510d261a7c44f412f825e0e546ce412f825e18bc10e85390aea288406780d10af601e427c812f0a964de427e83c3094221ec88543c38786124c99743c9909a120c4c84311851217ac292412fa3820f3c59585bb0622282c10e8a2100f201dc27c83c9003e41e459680d1019e279c0d2812f266a28dc66b90330a6a19cc33a93091d2940ce8e0882499af2cac2dd831114160874510807900ee13e41e4801f20f228dc8e0841710490c4610e831094172cac2dd821d144213e41e4801f083e282a5bac5870401282e10e84f908aa14e466b45bb84322cb4068933523822cac51b84c309920f3c24d8fe5076a0edc18b80d1019e087410a912f006e) (ReplayFast.packedGroup 6 0x1f9c0fa87b50f621ca40ff934b0805055610e8de51b9a37046f38dd70b860b2c5a9894f08e22d72003c0d1042a46c403c915f0aae01dc6518b95236646340a5801f010e150428d85190a22024c09780bf140621e440e842119ca099409f80071bca37846f48dc11bce37742e181cd2125001e0038e6708523e8a003cd3d000e3de47b790811ee1001e0a987e70dea11b404e8e651cba001c72d4153a16a40a47d7413f9f3e397c2188f9681e304bc10a918d0731039e0778283222e0092057c0ff02022692049c2190522034403b807923c6203c4f280af012608548af918d0aae328c0a5895a817306a4988409381e201e403b80cf01a2203c8f182b30562024c47c8cd5034a31e404a80b9091201e406880cf00ee03c415982b1012623e4148821d015e039c164813f042a0f1c985939b0cbe1344365413f819e01dc057820f186e0fa2049c0f105660ac403c8077019e034414891e3101e087434089e5015e039c09f899309ce1aec17f8a750ef61dcc3b88093004a31e465184ed0c2e1a44315899922be192c3e985a3131a19fc1d290570f82154a049c21d0d0201e403b80cf01a202bc0738a750ef61dc43b982e101e20acc158829123c6203c4f2813f13261aec04980b985122662049c76309ce0bfc407864b2106088c0498a03074a1232049c80f23c60a440d2828b0126185c05c87d30b4627b209fc62d20ba04b46518223034a207409f8cd51332055447c40f180f201dc06780d101ce279410e8681101e478c14880f1120a054c486862d20ba04b46518223034a207409f8cd5121e238c0aac64b05c229d484c82d282a7085407889150c36139c10e86810d66241403c8077019e034405780e703ae27944078291046e23f48af85110aae465c651890b0ab6447c26a873f11c61dcc53a40f180f201dc06880af13ca203c8f1829101e2297c10a915f231a155c6518a5902974bb433640f180f201dc06780d101ce0874340880f05220ad4078813f02a6335454589b30c960b8453a87730ec60b4c111905d092903c60d982b5019e03448f181a5022e087434086bb00f201dc06780d1015e039c0eb89e5101e0a4410a823711fa457c288919714fe447c3a2873f23be1dcc0a0831b13660b8c1e38a9681cf039c0788a4f148e0ad448140f193ca203c8f18155034a2e5463c40e793ca203c8f181830466052c01280e701e2054453d414b93ca2e5440740af93ca203c148807700f209240128b95029602bc0c1c18305620adc5a2418392a20acc4a440af82960a4440792c3015e0acc4ad40af829602bc2da880f05224b0c0c1895a8513405c9a84183843a1a04171814b056201e4148880f13ca092403b802501a2033c9a8818314ea423447c855309a24c2a0c1d2c313261dec3b88183202e26620a5c80f13ca01e4148824900ee00945ca80af13ea2a5c527821514be087434086ad122a06cc171831b0ee61d8c3bd87c90522203c9618a8709ce034406788fd0b4a46b430b8289044606ec84189b31516052c985814f098e0ef425584f70aa527d6148880f258627d452c890493eb087434086b300f20a4440789e5049201dc01280af25860ad448684e70c36156e48b89e5043a1a0440780d1042a2e5447e832d120616948d6877314ea4234471855326160f062689350815f27944078291015e147c28a8a9e815f279414880af00f2203c1248077004a04bc0e981490782340c1dc9350878327940e9829109aa203c144826504c619f42ad8b090a4a0ee41e0455b8522203c14492c30ab64b949814237846e4392020c009008207fc140c20303cd09f634c869117b60a0211ec69104fa08f2200c8ed13ea0b84200895693eb10044a548ed940211f4476445186c61282216c3fb1b2d100623e8b4c86df42b4162428d99fa11520c6cc0922ee0acc956414994062484146406f80de353c403806f1a9e3c8c795812f1e52170c10e8eff04321a02037c0bf02923ac4023818d06de433478b802d08023ca40f8806f0dc240e491382710586008c77f4401831a433478b836f1e1a02fc8598dc51c6e05a4795853108a22e321b7c367031a08748668f17070e0dbc79490331e4106360a48eb1031a09a477f81ed04da3cb409d86391229063671b818d1dfe09ac21e8f2c831b32ec71b41499e1a3a5478b8dc5031a3bfc4fa8dd51e52100471b8169029110060e88c9921763cb421f842d1e4e3c94200933101da332c0de814b20ed375684489f593ea3ca485380111ca927d60c68eff03e627d471b813304aa23fa4fac18d1dfe07cc74a8f17070e14b405f90af0a2208544fa81e6831b371474a8f17017e375410a8f29231a47bc79087810f161b3c37b809f02d238dc0c6803b04d20b0479241499c6e04cc0f9842f11c6111479281bd256605240be90431e593a5674a853f216238dc786927d1e5a02fc6e281691e46027c6ea8f2b0dee3ca433387e920e93a561ee83671dfe08747918e9503e615547944e959e5637147868215186e3c8402480bf274e1b9437586f10fba027c902815d02d23ca471b8cb322b9395610a915c9bab08746b0c539222932ee65d843b1e2d32ee786825502660f746e28f2306ce05a43794c83814615ea5adcc3921f5220e097839523011c8e097839501051c2e2e58e7e852f37547ab870b1ac20a5c05f8883225e3da401b90cd2272))))) (q (q (q (q (ReplayFast.packedGroup 6 0x46fc3cb86cf0dbe1f54049809a81bf13a43fc86330eb20dec2a18aed0136036e0f88721244d032e3ac86e10d9e40e48df8aed244e026a03cc00f01720514114864906f6012428280790f6a1b3c3e591bf0242187c07280cb0dd61f7421e84630bc648943a39360819719540f8911f0e8610f43e84079801e02e40a282290c920bfc1bd80490a0a162c048854309d21b843b487d500f207fc39d8795237e048430f80e5031e039c0b2806d036e10f423182f90f9a159c35687fa80f31bb437087710dfa003c05c837b009201e40c08119024201b48df80cb0f2229c43ce8147239501e63db87690dc20514114864905fe0dec02484e901ca063c03c813123da01b40f88815037206dc3a382f90bf2178c30c861f090d02e60a2864905fe0dec02485050122150c274850d01be10342ec86e10ed21f548df87970e7a1b7c3e580930136063c03c89cd06260be435586ad0acd026e3a2911e80f30bfc27480b8801f0dec02485050122150c0e6832709d21b6400786cd0e4a1cec3ed87970dc2077c3e591bf05fe192430f80790ea6024c4e6911f0e8e026c16580db0ace18cc20485e281b70c9c04881cd00921b6439d81df05960b343e5911f0e8a1d0c0078797237e187c32489cd0d9a1b843d1876d06f6162c35686bb01b610242fd87d081cf047c09c40db8ee2192417f804909d20be406d844d017302e40c781ab00d9036e0ac83ac81370c9c04881cd00921b6439d87cb0a0a447c3a087650e8a1dc40078797237e187c0ef8649139a1e8c3ed837b0a8603bc2b385c10136036c0a085dd01cd036e1938091039a012436c87db0a0a48940f9873b03be036c19381cd01220124366800f0f2e46fc22387050f4617442c5810502a63f5c87b8e7482a746fc20583ac81df0c9c04881cd00921b6439d87cb001e1e5c8df861f03be192431d89cc81cf05648e540db844a17ec12e409b88ca46fa049c64905fe0dec282854303e2489c2b58569240e089c35982aa80f30dec2a184e90e7e1f4c88f81f10ad61acc2b4407784c6494a039cff31ffe10c4742406f9ee63f3c31b8fd2800f277c7424003900e036c0038093189e01dc03c812f043a02fc00192e500de3eb46f38cbd1e963b1c7c7804b064e433410a8219151a3dec78382cb00e6039c73390bb013603bc86d8b5c81df158455081d906ca2c32073c08d005e03640b483e123d501ce0498061043a0d9c5268a271206291c1028bad03660cc43bb877b0e1e063c09e816101f6081c4d4406f80064b9406d8007012601dc03c812f00c20d9c05f806f1e8a3d2475c8f430b8614a407390671de101be07780bf02aa0864546807300de3bf47b789fd158d01be05f806f034901ce7828f790b0e0b2c8e3903f0f6a00bc3ef8e652176054a037c21d017e170c294895f022201bc77c807301ce3c0c2cd83cb0cc22d2a0d7c0e7158d06967628eaf0a8602341074155a19a091c7b98f010596161c81f802f187e397c2eb90bb1f3d03be05f8ddf1bb6379429485c31b72039c8338dc081cf15140734003812604bc1b380031bca377c6f38dd90a5a170c07790bb1b5237040198aac81df04bc04980070006036c6e68ddf1bb237946f385c31b720c942a281cf0a5a37a42eb8dc1010f161c83790668007024c06d800701a2033c03b8079025e0d9c05f800302963e047c38f411df63e1456387df0f6a471c7b64003989e087405f8003010e023c0458089011a32447808f051d5e323c0378efb1e0e14b42a283370922170c1e187830d122f142bf85830b021b4c0d783d5254a00942b381a515fe1ad408b8c7516621fda06dc00701260344067807700f204bc05f836701b64b940aa8087004a03bc622808d192105560aa8283029637946ef85c31bcd0a0e7c08f870b863e120aad27b0d1615440a58f871df63e147608ffb1f122b1c2a2863518dd052e5d884f081e349e477e40db800e024c06880cf025e02fc1b380f101b63c147628f8d1f5a3de40e683270a8e161c93d8faf02a6199c29787df20da1b3c2ea907b1f42111c20e40db81260d9c05f812f019e034400380f101b6376c6e08de71b7204462a185290b86419c073c7df0fce1f8436787b10da641ec92f840481b7024c1b380bf025e033c068800701e201e406d8c911e0e3bf477c80ef0b86257c0398eff1e06039c0888e2e81cf024c77c821d017e03ec0b48207092227fc1e58efa81b7024c1b380bf025e033c068800701e201e4046814b1f1e32fc7638327009603bc073809d213e1bb4367907b088e044473380db083a3e8a088c2630221039e018802f1f0e039c733414b811a0d9c29485c30b0e2b1c65387df0fce1f843da86cf0dea1b4c8e2809d059200bc6728e1f1cb6151492f907a81e33e747618f8b1972377c7cd8f010a52072c2a28327009602342c380f1013a427c37686cf0e3e41ec2e8840d088e46247cb40f1806200bc7c08e5f01cf098c8664007842a0d8403c807701a246cc10a91b122be155c6518b95231a052c10c8093025e001c7cd82891ee5001e03c8077019e03448d982152362001c07380f122be155c6518b95231a052c04385410432075c049812f06ce05541418fad1ef60a26691809b843a026c67386a8850704bc03082831ef2348c04d8ce713290a0e10e80bf0b86083c77c80730b1e0f2c781420f8b862b1c2c38b2b0fbe) (ReplayFast.packedGroup 6 0x174c2848c5f18c614bc255814707ba39343b883670b861fe43198566879b023c8e08d2b20e239321dec1cd0cce14bc87980e30a8a39241178e508767199c2978587242e1f7c13ec7b50e9209f21c5ce511d1e38f41658c0a84fb175c5b3404184d609a403c825f1c8a175c0e7852f1b56010401b827d1cd600c41c5808100a601447368e211cde0da419b83b30f010e2e135826900f214bc13e8e6b1b5600c41b383370f02010461c825f1c8a175c0e78e6f071639cc88c87231c4239b41d9c0e30b0e38c21c5c26b04d201e4297827d1cd636ac0188367066e09fe3c287e3158e38c213ec041006e09a4135807904be39142eb81cf0a5e47047398cc31cda0c9c2a18e6f0b86021c718404184d236ac6978041018e39ba020c269071639ac6d58e31011a161c697802904d601e412f8e450bae073c29783b31ce60ef43da92ab0406010471080e3045e39b2071c3271a2901063da853f04d2319c12f8e450a9e09fc02080e31ac2463413e915d1ce217342e58fef0036408c00b9136877b1bb485b8e6e8767367401485d7076638841de86ed23cd0ef63da92ab0406463473683270a8647921d9c04703e243c4737438b84d236ac7188d2f04d601e4046852f19fe39ba1bdc4451b1d0dd683988aa86e33f949434365a31a45741ce43618e7e1d54413429f9f1207bc76d41f9853e07640fc434d8d66300a1a4cb4f221904a60248128866302342988cff064a161c0b1815f005220ac12e87f303d61ab43c080c10f6a4aac2d285c90fea063c06b804507c10c6e01481050e121c1c37886e3246601b2189cbf70f1a004c00a8a34859b147c86b40e38656038a155c00307450a8e001899683ff1b040ff423d8d3e08f202ac055136d0a260288c0682a305445a342878ade4652142c12f010503d607a8aa2850742141d9425d8a6229aa114d1f12059089e0088e26844b14ac56040578a9a015a107cb3d1585081e2658c04840b14941da8b1083ff194433b41f5807a40da0dcc1a9035606b442c41af835e3e341ba8d70835f0dcc1c68d66834b37bc7e6418b90ea45446f181691cc5052e001808082230f2c2c840f1843a000c59181a5193603440678215269a03c4184812d25860d7444f925b0bda00e41e640f18006087410c8b6512d207fc1588c9b025e08141b88205042a000c10e821916ca25a40ff82b12576326c0d28447025e02fc03081b90eee1dcc3ab873f01e200e410e896925f2185c46f92bf1556062c59040f196ca0ac40dc87770e5607ec0fa80f11bce376c0888dc081e303c47c38efb05063dfc29481ae81e32ec40a58ba1011a03c43c04205800642f20ffc0031936086410e81a526e607fc58f90bd00064aec097821d017e2224589869f00724be20ffc00319360694961835d0006087405f82151dd622220d2c003043a06920dcc331210a2efa0d2c969176a11bc5f583f707d5060669b837f1a610556486890f122e238c203890480eb16149168075209e0fec82f413187160e246b8411f823e1aec3588be6823f2ddc3568b7a81df19940b940799d5a01e47438e9b0a6204c40778d3b0fe61e2c37b8db7216e390207ec3870a5a3fc203cc07901fa34ec08f83911d1a012474d836702aa39a409d8db71c8200a40638165899e42da0aacdb71d5a01e474d81551c81051625584f50cd605bc33e817d10fa138450f411f80f2047c2bd41398b860f5c83581390fc101e603c80ef1a7501e603c8eac8253023c01480c701ca4af203cceab1b6e01e4094816480f30a44866807920963904165814482cb3aac08f8e690c7e04ec4cf41538a6247fa08fce411d5a161c0778d3b023e3a1c01685bd0e6e3a6a08fce411d36047c0778d3b02a638ac0238db71b3a43c20a9c11f01de34ec1578e8d00920dd48788db6823f03bc69d85bd18ee054c75585cb0b9a3a6c0b28e6903da38ac29c854f1b6e031c08f8e87219a085c157826f137243ac7208e8d050a14941ba8cd30b1a3a4a08fce9b1d5a16f42988131023d059672081531d5603bc69d8db71d5a00a474d85bd0b0e055439b8e8682a73ab40778d3b0b7a07cc0f885291cd238ac1578e411d1a0dec08f81531d0d058610d831682ab03f469d90d900f20b2c73b415380f23ab473b82cb1b6e051686c8e9a8273150c3c786d30f5a0d242b3846907fd04c61c0837f1a7603f475540ef81fa3aac75680ef0253170c74d4121899a2d0a077c0fd1d563ab42948e771c8236dc0908367023e3a1c1c98e9b01de3a32090c0fd1d563ab42948129023e0482094c0370102014c74680fd1d560db409040ef958e150c3ef87e10f6a1b4c8e3856700f203ba090c3dd1d0d047e72084cd155903f68e08e871d5a14c474d803711063a341b48db7099a39dc5a18e4081df18fc73440e7818e4cb2072d04f0d9e01241eb8d930699038e0e780e281bf3e747c98f0681b704a414340cba22a13e467540b9a74a26ca04dc09b122e29141518a968137026c5d189a281370adc1508946812724dc7be8f770cca3dea03cd0cd24fa097c14b400f801e0dec02485050b1602442a184e905fe19241148145017201e404981ff0e761ce439a87950dd21dac36991bf0242187c3e787f90cc618cc2b386bb05f203f423286dd00da06ac38e40938e8a0dec28285430126186431080db223d024e17f86490196141427487cf01be)) (q (ReplayFast.packedGroup 6 0x1f8c1c583ad02d2111414b8e1b01b2170c2cd82e904620f0a1d6d1d9075a11146fa43ad86fe2e343c586f7088a42dc78a438b9e6e05a42228d2686df4b240b484451c1d0c5696b8169088a3862114c22902da05a470942299be605ac7ed40e784d6039c6fe80e704be373c0738deb04d2001c0738deb048e08a2073c26b002e476407a804104be091c017816906524d146bb8f4f1f723eec7db80c7039e03642eb85c301ce3b2c18a8fb30a863c2c1938086862b40ac02e827107aa1d3a112c75b14d9069e0d3816d02d637c20d3cadf1fb10696031896e802f005c29c854d0af2005c1c8826904d62eec0d2821b002e0e4413581a50a9a14e407a804104be091c8d4915906ce35b40ae8225087a10ec092cdfd024a36420d2c0170a9a055629c8574824b04d43794017879a049410d83ad007e14e412f8155077a069c0eb801724360b1200bc56f04d6456412f82d7043617342e5853901ea09a41e59163034a005c1da8e80834b05f467b84ad0349069e1de83cd04d6456412f83ad05ae086c2ae82910716440c280836f034e2bcc4ad84951ada244418a4155824a0f741e6821b04d205548a6838a82ab04941e6826b22b2097c1d682d7043617342e5821d0a72157407a8041052221bc970846b0a02458c1b784c3034e064c0cb83cb18e643d449081d71fde190c0aa81350ca505560aa81f70e5e1cb43b88779062a23a4608895c879b14e407a825f09f244541f5821907990fae29c85750a96049488a937709f203d48fa803f04be0fac8568321093a348a1f5ca95003e2c3a1e6d32b13b90ef61ee8124875b04941ee8125075a066429c825f077a066427c8a21267e348a1ded0ad0aea445431143ad8322086c280838b858a0dae5798d22863f384c3338e1484530ecc6e1412584d209ac12f80f50a720e6c09290ad08e504961cd920d058a2bcc8f9812517c10486298812084230844110420785120e6207ac26904d6097c1148317063e01040e9821907763e0c01b830509d601ec027804d051242b407a820702fa0e2c5b492a10c4a4be207ac3bb1f060dac01b807b009e0a241d683d1183e127c07a43ada15a013c5ef84970717115c691436b973a40f207ac15b01ea4e7c8d443299bee05a47da42f9835a4842167c16d02d2385209cc529027108a69468807062e074c01b826b04d2086c1908083051201ec7c18399009e288427c822917c10a2601b8053217a000c03d4225887a10ec7f641819b0e11146bb40a9967e019c437409d8ece21ca020c269013a010469c8db5005239d412f8e5304d601e412380a91c7e0b2c94681811d4a0f2c74c8e91018e2fa20c0c66902de48d486482f6828f023467f8e98828b362c9748d8b071a0602072c08100064d9204ec0a904d2010401b8cc31d160274754826b00f2097c72985d70a5638fc2a18e75059630a47488317043209a402080370152330c04e8ea91d3209ac03c831726ca326c7c1831f0642086c026804f20ae18d421388cd0afa3a841d78e7f22861a8a054c04104d609a40a2409d84d201040548e8b0a72027469a8e29009615e42a080e51d0a0dac13580790a6636d45d087810d9e0d3c223846081cb02741ee40a9822a0276135826900820274745822f0289027613580a9008209a403c814506ce470469c8e990b7a027494683cb1b6a3a44063808f07ae03943d58402815309a4020826b015234e48e08145975e3a12054c04104d214e488a85750a9a3a2c0308375008209a4714836704d63a6494680a9079636d47488029018e49b404792690f2d02a603c809d886a3a92020c26b04d20a24007c269001e091c13580790082097c6d383b31b49003e135826900f2010412f8247001e02a404e826b04d201e4020825f048e470433381450b361f943f58147044a38f20a3c7e50fd6199c1d982251ca105160a283b31ca2170c72641459c72170c71e400f84d609a403c804104be091c0078d2b076634a2007c26b04d201e4020825f048e051c054824704d609a403c804107664a34007826b04d201041e58e391c76031c0a24147805209ac13480790082199c297825f1c9a031c76e8e2c813b09ac134807904be175c00782cf1c8e00fc29f8345086a393a007c26b04d201e402086670a5e097c00781470a16175c2ce8da71c96391c3f3808f208200c437a8789013a0cdc1f78e4c828f051c167c26904d60a2621c8078828f09a413580790082199c007852f04be36b47238e7b1cfa41040e783290b0a41541eb906d0fce39e42a086f5191234c43918b5b1c46151474140a99c8e0ecc719400f84d609a403c80410cce14bc123800f01520ecc0a385851a5236942ce87e70dea322471c4147848e09ac13480790082003c1d98e36815309ac1348079001e175c0e7803f008214bc12f8247198647040548daf1d1e38dc7448587238e0c9c2a190be8153175c0e786670a5e0ca42c283b320da0e2c2a18e34801f09a412f80411b4e392c13580790a5e199c2c2859d0fce1bd41e6808f0fbe413c1d687b520820ca412382911c5a302c95582030b4e02a41c581471c3a0a248c68d2b1c9200a48388543001e47920a3c041059e0b24134825f1b4e09ac03c852f0cce16743ef87b525561f8436987e90ede1f9c37a8247077a051c0be867d1c9e05bc91a82f9136a00a418681d91a5630e44e841478baa) (ReplayFast.packedGroup 6 0x3192184c2bf060e0c240f789ac84d70afc1838309188e310c6208c4504e60b2c0f78a3a84c30afc1848c93191a3174648827302d207bc4d340a9815230f434b869d0cf20afc18383090616311c6218c5318ae310433382cb14a102a60d081db11821a5c34e86790152098413591e3197d098601b8261193a1d846888ccf216a1f7c22287b518e2471c57c8cac84c300c4185830504c2324c6508667067e08842de859b0fce1e2419b836706da460464b433f86120c1440386851921098601885870786098405f8b1d1db909862c382bf0a8a00c419281cb060e0c241858305044216f42cc808704ba1f7c2e8836706da1ed403e918104c102a60ed80310342230434b869d0cf2426c19f80a918422c5c2c38ff9105502a60188307060a068c64e87611a22333c33381731056057405441a380620afc0eb86a503460c1411885bd04210cfe46086970d3a19e415f8307060a343461a8cd1193e0e1c0f8808d167e0c7e0ae8f3e85cb07c407e4261848a33148e38ca8834331f40d08697032e1a84185830504c2415c11080a30e46116c691426b860a0c5a082c0d9020909a62c3825c84c304bc84d42538ce619d45ed423d8a9e306a0a3c6bb26fd0496028925d00064442039c0172199001e00b90cd04a6001c54e807302fa04947fb8fb91ffe19f48e786691395049600b90cd04a63c7454e807302fa3ee46fd81db225e363c0a38007214e009c00885391a0e400411e8ed91eba011c06c824f134a20ec43683e100c61c14082407384a6005c86681db04d6094c00b90cd153a3ee48e78fff028e001c0398f5d25de0492039c93900e5094e00b8c8504a609a44ea4253953a2eba11ec017214e005411e853904a6493413090012652234c8738fe7033608420a3c017153a36d48668007214e009c00a912f05ca01e471f808d1cea051c281831f21be475439d431f85920b2c9268e5285cb005c8978a9d219a3a142998e3f028f36d469c81471d09001e00b8a9d225e001c69c8db505ca031c74c42e5953a001c71f8a9d000e005c6da8e75219a3a148978d39214e009c18f8e29008e0e1404691e703d61bbc28186e321c601b41728cfa863f005c85380110a72341a18dc017058d097e00b8a0a84534e54033806910b9001e00b90cd153a08a42fb924f088a001a114c25f002e08a4642826b8a7209ac51b860c84d7005c64282698b9617349b7425f9fc605a470d4253847a17ac13086750ce61a9c51e91f8824b094c78e40418b0e09f40204121843a244a07ac66704a5005e1c5801680831f7c2cb401786360dbc1348041024200ac12f801704d6091c09a80f506ce0cfc06c8dfd02d2041438287b5238e3c7a07ac36f04d60eb413480f50082091c7f68dfd02d2049218dc36f002e09ac9468ffe84d30eb4135826917750606101930c824303d400b8121067e06046bb826b0636361a0c0c0f504d6010400b825f024206041bd833f1b22355418f803323ee349a18fc31f06f70cfc12384450bae03646a682cb2476347a0c0c26b01ea368c020801702420cfc1bd4121802e03d4020826b0242368c222928d1b1d048600b928d04d603d409081810081048612f801701ea010412381210cce11149468d1f02d220d46a642538596094a090c367002e03d413582691a4e4a346c881211aa90c7e0b48d2684bf005c07a804104be09ac18f928d052e11146ad431f802e4a3418f804100560f3412f826b052e3d3c1f581691b9d0f3612f83cd002e0dbc7ae853922010fae333852f1b9e05cc77943cd84be005c18f83cd251a3d721e6c31f04be09ac14b801701ea4a347ad8d5b1eb2170c9468f4f1de6161c2cb87e70dea42dc6e743bda6722fe21d6c03f002e413218fc25f04d60a5c18dc44500810b3e2e182ce84a7484c12942cf818e4e4a00bc041087a005a073c585011e42d48c7846c802f005c16780e701ea0e8a167c26b059e386c13582cf2026010413582cf1fc605a41d6825f052e03640738367048e031c18d42cf808209ac00b831f077a05a41678e19079609ac7028e0f04be0a5c83587df0f6a0c546e543bd802e09ac7f08529063e01041d6802b01ea37d40b58fdd07963f4c5328fc90b864e4a18fc26b063e37d402083ad04be0a5c06c80e706ce03d41238a65063704d418d431f87d601041d6802b04be09ac14b831f079638548fb8f38863f0ffc1de83eb00820eb4015825f04d60a5c00b83cd063e031c8fb8f3b1e5a14a49c9431f9c32372c18f852920ce0f2c3ef8e050f6a0c521ffc3bd00820eb4015825f04d60a5c12383cd0b361f9c3f486f50ede474417b82cb1b950ef602083ad0056097c1358297002e0f342e183bd1c310fae02083ad0056097c135829701b2005c1348247095619ac33e83eb02fa26d41ff85c31c3247dc22143ff8056288c2cd821d0fce21f4386806302090fae1358041075a00ac12f8297079b383c8fb8f34875b09ac07a8da31b0e097c14b80411a4e00bc0b483cc81cf03d413580e707160eb4693826b01ea368c6c3804104be0a5c01783cda3ee35521ded1f71e750eb61ee838b06de09ac7ff8fbb008200ac12f829701ce37f48fb8f1e871710f4020436f8876010218ac2cb01222dd2118c3870629039e1ee80e7048e09a4135825f008203d400b8230862b07c45c342318066476418a836f06fe2e343c087850e92))) (q (q (ReplayFast.packedGroup 6 0x34b41c082d286d30dfc73280310e46396c1b482d286ff0dfc01882d39cce395c6d48e2f0a622d0a15acda9216e38ba081c4e5020623aa0dcc3f303710a3e80586672019088e5e48917056a29820fbd1132702348a0ecc1d1068a0522096c5cd0522085c948880f21d2113a08bc6c5022e43a44764117842e246427b821d042e246442e81b7061a4d4490887730e7e1ddc3958509025a252c0a0815d061a10042ae821d10ba06dc9a892110ee61d8c3bb872b12120bf405283a7022e07dc0ec893d0a1a185c341828f04460b4a286c55d043a21740db92110eee203435b864122c612ac21e83188a1324640eb918d02ca447c4bb412d8aba4d44484812d127a07640fb412d825a2d7c31684a089ef087442e81b7061a4d4490887730e7e242436285cf246e418c2d08977102a4e3c0eb893d259a04b6096846312f113c603181a90eee1dec38786fd031e171c51244eda51a0e8a274d26720d5139e20e92c320f9040e07f81031249139607f8101137d138e53f846314f1130629e826d0c21065e026804f08dd02be0578196894f0d9c23943e987d2067c22d44a3901625aa198c51f2029079e5ed81e6816b02d4198442b816a414a180c0b50601103e05a91ac875f02d436d43a9816a1c720c7c0b5031d0e9e05a8700869702d43464267816a1f4a0fac7bb15922c2a0b5c53507d61492087d19325f102d605a810f217613b205ac43b18d2367405a4113a41e0a3205ac113189631a408780b503ea312c62a816b04ce13b429d910084cf13b429d84e909ca139c271826706760d2c5048a1714220ebc25384a286973154276853b16fa32042158c3284cf13a427284e313de27cc94a89f083eb4a341ee810f09d2138c0fa8267141205a46064267879613b429d826706a20f8c9de85e91955099e08784e709c61a520fac4e509ce130c0fa8363141e03fc4c741f589d2139450380ff130d02d60be928d09da14ec27484e509ce138c64583cb0996134419d8bf3180233b405a85f30481044e62584ed03ea31a45fd8c2d022613b4136808509da3ba4817892f19da179c5d54113805213b401e853b068a312461d83a70f461e7c37b86d704da48bc08941f5985613b4634911d069631641d491d2822700f427684e509ce07d413381131866304c06a840e869713b488e91c1185a0d2c1d4c7930f221efc3ce83a9189230ec1e58c55181a1394271816f0cd613021a5c4e909ce0d2a276cc4b185e13b421a8c5489db30bc6248427186614bc2748c0d0cce410461d8b33182609441d98c14882f4e7490684170a6a1f1c2a4849089d7236c04a44d589aa0adc9b544d5a12e2602266c21926a2203c266800305221354961938108cd135626680032511133610c8f9925bd131e862822085f31adc41f82f8893f05fc47f8471146504a67cf8f9502523e4224ecc1f1d3a01e2169c14105a50dc601b8408808f011c1b84497808e4b9a248c0470b7112360238a36851b011c146417b808e05ea0bac04702e9121e0238a14817b011c05e446f808e27e2235c04723f11126023844888d3011c639444d808e2a9a223c0471371110e02391b68843011c680440d808e1632205c047235d102602384ea880f011c54d4403808e2da21ffc04720450fae023901e87c3011c7fa43cd808e23221d6c0471fdd0e2e02385ee870b011c7f2437b808e193a0d7c1af22fd0dbe86680a284cf099c3d041e18aae07821b6d0fd101d0cfe5b58a5d14a50c960d6895686270fec1f688be8617057404283090d8e183c03c430982ba03fc4e08926860f36243934305887210ec03c42e58bd24a1213dc01704f6075213fc01704dd098600b913882cb16b4861918481533b9c539400f9cea02a4735800f1cae09841b3827f1ce647041c88d2f1b5639bc09d8e6d1c62031c014804902c909fe7378e750b8602a4735800f1cae09fc69781f30a5209841b3813b0ada1f6c3748001018e36aa13fce750a5209841b380a91cd6003c72b83931cde39b42e18e310a8618fc637906684c302a41ee8e6a801f003c86640a99cea09847398e6f015236aa130ce6f06fa39d41728d2f04c245841018e311b5614c4399426185ca34bc73a8531064a388413f87231b5639b40188e310096161c182833704ba1e043c586cf07c21bdc92b826100090c161728d2f04fe1c8c1828e6c84ff39cc7378dab1cea02a613f80a8860b0da473742e585ca39d42988dab0fe61e2c37b8e6f216e38c2172c3811cdd054e0188152857f14dc2a683910aed09ae29b878c84c30fd4737423f926a0bbc47240578b5a015c40c41db80064caa0cbc8e3020623fa023c19707ba011a0dcc629127e26320cbc0470d4a1a5c0cb8391072647ea0cbcb350d2e065c82b41a388ca303a0d0c1b925d644f20cec3cb062505e6285822c815314b463640478342076c19282bf039602a40bc819d199e34346188531005a011c11f8c51193a32b404691f7014205740b486d518e2035401d826d022506760bc80a903b608fc63e826b057e067461281a3017e0b920cec2bf0b623084613819d184505e605481a103b642ec11f927f02f10676165830882f305e464e8c51199e34346388cad006226ba0bcc197033a05e4296826b006209841828cd10b0e0f0c6644305857e0c1c182830b18c232bc652816903de05cc3308b3e86170b2c1848cbf135e) (ReplayFast.packedGroup 6 0x25fc410912319be07cc48442c3822e07fc0a68991028e260c114895712fa242426684b9104105360a3898303fe25f425c814c857b0e1407240d383fe25f408b897f07ee034c0018966829b053405881bd022e25fc114895703fe25f448484cd210a20843bb85c30e56305c069414d828e260c08b822912ae07fc4be9141057a0bb4171866b124e252c410814d05ae08cc52042bd83fe045c42e8147130625fc114895712fa12e48b44229843224240a3898303fe25f408b885d12fe084c583891883ff07fc424935103ff42b40ff88ed028e260c4c085fd097e255c177883d0452191c91e894a83ff1df44b3811712fe099c15e81ff0b4611444bb42bd828e260c85689570efa259c4c082bd00060b0c98a8ccb124e0b1c95a42bd8efa259c08b845126d9099e856935083ff051c08b897f03fe42b44ab89090efa259c15e82c310ba06dc13342c38006183c6659314857b42b44ab877d12ce0af40db885d00063e7c98a8ccb058d0af685689571212045c4bf826797e226020ffc147130617f44c041c3828e260c17182ef129623b40a6823305ad051e0a385f7022e25fc48489810ac2070c9a889570c5e134c476832505f21a1c251845117e2339c9b6414783864d444c0890912ae045c4bf867d0956051c99c897d08fe212c410896712ee40945709140828f099c33e84ab03864d4408b897f12ae1aec26981ff05d623b44bd894b0802051c18c877301f61d8c98d827e84cf070c9a882c7078e082647680850611070e484811712fe070c2b089808387260415e8219022e25fc42e86b303860a443618661124e084c48c83030b4a0b0c4bc861b069a2024409881100e61cfc13387310fe207ec10486431a4a46942e280c70b1219e4235882d1bf10b0e08b897f042624642d281c3058621741b087ed0e7e20540eb8b4086c3045c4bf86b31a4a42b48a0434d822e25fc35981c30522180432042bd8432045c4bf885d03860af449e8361069a259c2bd808300ca10b21b0c11712fe187435981c3052217dc320880906c210aa0e1d0c512fa2f4c476811712fe070c42e8b030857084c48c434d822e25fc4c0867d09561b0c33c8643176e252c17f856117aa23b43598abf069a11449b689770b4610aa1a6d397022e186c1a6897906c64db21a6c11712fe1a1c30e834d127a1fd43d78717218e249a08bc21b022d108e2fe82c0822f045c31743ef807a125a08bc11712ad0c2618482b4835b06b40db886c85330a6498c43d1915211d445343cd8ade4e1a0b5c5cb02d50ede46c8cb321f10e4e9db80f0869706dc16043438a720f342ba4313916a0c4c5e683ef11890b06358845d0cdd03e69c0878c80f709fc1634039832a4e8a005c53f00f601cc1ee839306ce470401c800b1be20b047a980511fbe3f3c7e0878d1da2344c7e3834501f10b06131913881f33f3c7ec84f51da23de413984231faa0b0407c916515e629f459b40f99fb23f7c160923f22ca3f8433e83b7076a199487e8b38801700e403d807307ba0d9c07c8f7b03aa42ec1318fe31eaa002c0288ed281f300e41ee839300e601ec1a1836701f2170c7b981d52176098c7e98f510016014476743438a8615140288ecc81f314a401c807b00e60f741b391c1217645942b387d90fc641a4833859b1e2a3c3433283451e2101ee07c83dd0726000c8e0803900f6458c91b825987764be4691407b87ba03e494683d10726000c01c805100f63e0c1dd804f009a04e469190ad09f61a4c108413988ae4a9c6bf933e81f300e429f834501f20f74856807307260d9c8e0813900a20524407413982723dca07cc07306864334137853f07ba0e4c8e080f9143604de64081131a4503e601c80730a7e0d141a183dd0726433413780f91f7a091c007800306ce4704030858506b63f447e78cc71f7e13047b98ded1f8a3d448508f0f0a5209642a18137005e143c2b58b2b0bbe176c3ea87db0fba17042df834b0f6a1bd43ae86fb255648c43bf82ba8b1724848a2458580e60f7400191c10b0a3f3c7b981ef220e3b3a2c2c53f00720f741c9834500e60d0c866826f01f2003c0018367238204e409b855682733dec7bc8f6f02723dc21a1c53f227200e429f8345001e0f741c98367238209941a18265001e10f47e94343887a3f847e18fe302723f2207cc34307ca17a42f580f8847708ec07f8556832f065c072457d8cea32022bbc98902fd13067b9863f1f9d052e01d814a858317a4260414b802e0b02028c037220e01440a54389a2664bda0cfc193033e409c24b437da6020df41c48f848adb183c97780788ad3095c12a80788ab72e841bbc03106ed0e360148529071a27da2abca2d100508a64ab898319c625ea032d3950452019448445518d6e1ac460e4549a74222522a0cd811fb207cc7bb451188c62b9a286c02f00563472284c03f06fd13de998841d04fd045e08b898089cb342497c44118cca3f321d3d0390e9231ec580437f802e429a0fcd38f1dae07e21b9c3cf11d90da66ef8f011f3a3e0404689b085a7104483342b59cbe36a41698e59056a34b473383691cca170c29492e51c5e395c72d8ac70a860dcc3ef87e10f6a1b4c8e385671c8649ec31a807886d30ad469682d32382396215ace6705a639640638029219a38bc15a8e570b0e40fc37b82cb0fd2390c85a826500f10b4e6d4803106d2)) (q (ReplayFast.packedGroup 6 0x284947844d2212208435e847711f2254443480c7149508f623f833d0436085c2e685cb07d6087429a8d07047a43ac0088699091a1f1c81d816b249213240bb93750392079a246c5cd09f60cf410b82931a4511fe2e685cb07d609943e344178b9a105c27d847288bb4c7407f8101138911662e5930888a3377c0b48f72889b2cb490a921082273204089443b90d6237424188e088672df4362844c87632df40b542418a3e0ec4120416b8a6a4adc907816b0ae905962d181648857029c2d1905122a910862ab82b7119901c65c08070882b464c1bd433d802e097c4ea41658d661722050c165251a359419e83671ae610543c285312176358c68d8d491722028220ac6af1a350cf60b2833d1905059620a816507b91056641816586ce35cc0b283911aca358c68d86af0f0a00c429880a11a9105960b28d6f217610dc15a416582ca35946b38d731ad60f2c6b48d1b011e0f5c91687a30dee358c68d846d21760ad20b2c33507a60cd40518164871b14e42a790cd08960e32076c87b084a03b42194409810a271c15a43c3815613aa1d3c22122ba4d7c5fc42b9a1ba0ae21c2c6d1001501e630180af00f10dde330856c82d717340b54369810a446c15a434187ea2c6204bc09718d50ae66be838f1f9d0a1613983a70571099e4748a5b11c506a601b837f025e0a141bb90ad072a08848618367068201842ae8267070a07ec397872d0dfa1de41e18b8916e222bc1b481a916310f0e20488c507862f32204cbd901a50f0e9c681b724222f921c2c31f14de22149c68a5486ef00dc27c812f0776220c812853909fd0dae0cd819508110c7e0a1847d12250a7e23e814282f3325426e41658a6a12345e14139a31a0592085c03704320a24041810b00e60dfc1cc410b8432084c263803701060a240858179072e0dac09c8faf26b23e7a09cc0e5009e3e0c1dd8cef09aa348c12c8139226a0b320bcc03704323e0c1dd828900a2042c14f817915e6145c66086910c4e4a4486a8be0853f3e447c48de91efa3c24910853106ed05e610c808306ce3e0c1dd828900a2042c01181d302f2135418f91d9070a07bc14f8dbf21da3b545a18eb6870b386479d8fe10ab63ff218fc023006e039498484f909fe089c60c84f7021a209214bc4ff1a4505e610c8213098e33ba085c10b050a042c0288eef19360f0a085c10b082a3ffa085c0030842386c14b8f3d011a05e44608367063e042a14bc1792032005c7d880511dde07bc1c241798842386c01b836706fe44bc7d8824704c63f8c79e8297059605e4138827322323bba0bcc08d08562e843c087b50e9205e4100442b8a061414100874b0459108603c841508763ffa20ac0511dde0e5c03983c3a032436c7d881ef02850e1686d8142859b0cec166933e85ef000c1c281da834f069c70c83c32199069e8668e171b92161c6f880730a7e00fc123826d04ca36cc6e980d90596105470881a70cd60bdc3b4876b0f6a1d243f28b670a0a167220acdc91ba60b2c6f283451c06162c7059259102e1ce41eb874d1bfe08ac81582731b790f0e1e1843d1b650f0e6f88dc91c2e09b41318e190462374a13dc01704f6004481843078c8e3a9a14ac30726f1092e14a824a83cf10840f343bf856615845f8831d0d0e20fa1d9c5150a3e146c2cf8d42871b074c88a42aba3862f1a0edc38d00060ecc155833903b60d341d088db101e0b141df8901025635b432d82dd0ffa1a3c22c91cc877f0cec19c800319de125427081c504f20f2c53486910d1e1a4c2c884148767000c276438d80060e8c46d932b02f643321a6c34d00060d8603983a2869b000c1d183a10a7e00fc1b0838d25860d34660869123990e360018385986e0e821b0cc3726560d7a1a6c519077d0c0e4518302864b007c84541299bd204a46ba43099452050a181cad505c62b12118c251076504ae75f8f791ac63dec1c68f7280bf04ac02f41cb805a08c2071c1cb01c50a562b48294859b189416642f98d7615420d4c1a90649089e00d8226810f073404340bd996602f2176c52d07850a0e1868282845308cc8c141ab8a6a1242061c1ab018505ee0bd92b2837321540dc894283ff26ec59f414399e62a3c8568a7719e62a3c5be8cf3151e050c0ff8a7709a233cc8178a8e828729dc1149103028508a66788a8e828726cc362822902862a2c175c4c309f508a64d9891504522a2c26181c714be045c13b8a96845308a45be8a96845326cc48a82c30436297a0ffc1ff152e26cc17581ff152e297c4d9915b0ef61c5c53b8915152e297c4d982ef04521382175c9151526297c446915b14ee0bac1618a8a85d7130c94a89c914fd0b0e0a181168453130c545814310e107fe5498a9714be26cc1778a8f097a45b444690870902348c1f882a314fd070e48989150abe241a0dad36912e105360348866828f15242ac8a30822f456c177912d10e1034e0ff897d028e034c898822912ae260c47682ef022e25fc8b6885d210e25b41fb896705464092069c1ff12fa051c4c184b9036a06f40a681ff0452255c4be811712fe1ae44bb80b101a620842668908836b07fc114895712fa051c4c1811712fe21748a081b522d220841768927038629020dac147130607fc25c897c829b07fc4be811712fe051c4c1814d12ee26442d182c310ba029c25c81ff045206d44ab897d022e) (ReplayFast.packedGroup 6 0x42a020d0cd04c6091c8e0810f031201046cc8d511afa366c02cc0591ab90106020810f219a098c15f8189250214dc01e81ed034e3f447678f0f1fa637b47df813b064e0124036873b0fce4aac41182031f9a43ac1a2858a80db37b40148f0f011a331c86682631ea23f4485080fb0dd21bd436c806d01ba038405f80c1018a0ea4110871304064aac3da91c90fbe208c0b841a7821e43341318041031207b41238d6102733b8c7728eb31d7601662c386670a5e09f42eb8639189901068668263048e470408785bd00b204e47ce8f011ee63e7c0208f44827304b409c81ed1b3235446cd80411ab904e67718ee51d66010475d412d9afa07b47674059a382085c86682630a6e043c01e81d721d604e42c583a5031201646be8fd3027618e448e820b13d9016608791c1219a098c10b90eb22ba016429b9239031215fc2a791a9071a09640d3812d1b31096608791c1219a098c29b81890a9e46a41c6812d1b35069e2de8263048e199c29785970fca1fac0d3812d1ab9069e2eb86390c0906267ce8f011ee604fe7cf82311e8904166cc93831af903de07a813f219a14fc01f8073003a04140d5810f04de06242fa80f70b6d0416039801d020a043c12c81a723b909666998e9703e60ad20d3c01d00e6041408782390b0e069c101802f04b2342a0d3c073003a090c0d3425982d20a7422842439bbe07cc690423985e63c02082c2171ac208e4039801d020a403a11cc073003a15740828f9d03e6366203dc525071601ea09fc23901ea090c09f810f04b206aa179cf3103e6354214ecd7d03e63f3a14dcd5d03e63d8a12cd18d021e480a09fd0cd04de04fc7e88f9d1b3207cc0f6900f1dc643ac1c6823304b104fe866826f020a04fc8758a67031104fe08290cd04de08cc09f89e10311041614d829d0a5207cc7b982b51e023e7c6ef84510056041214ece971f9e3cc480881a7005605a429781048537365c6998d7d1aa2366c6908529005e05a408241ab9dc24d3c6a081ef1b2d04fe866826f04660e34149824f083a06ac09f82598aaa04b610e821b025a12ea127cfd3001e10c420e8fca848701cc07a4239803a03d2116c03501c903d66fb8feb1f6a3c641168e7d005e0ca407a8fed21520416333817281eb03d47ac82650bd614f41168e7d065237dc0178f191fd62bf416491b5048503d61168e7d065237dc0178f191f6a3fac12791c7059603d406c88350e761ce47f6923b0cc21c343a6876b0a7a1744309810504560bcc00b829b1f0108b67f58f190b0e3ed46fb803b21763fb4854866704720dfc8538f81048e098c7ac91c70596175c13e87390ed220043a682f50c0a0a741164239a1763fb401d8feb1e32161c7da8df704723e0400b82591eb2339416491c50f6a1f7c85a42598cce094416585d7106a48ec0ae8cb084733fa47f58fb521763fb433390a91e32161c11c863704b23d641c2c5d704fa313212cd0bb1fda3fa431b8fb50472098c0bf423984ae09547f690bb1cf904de340855307ee49da088d3530441007600e803f0a7e411400191db251a4d947c183bb052e013c0fb8457273e09347ba401d807e433429f800b2382098408890450006476c946826f00a23e0c1dd8ba5218204dc00e8a9504424ce411c8b2f1a4500761de93531a464e04280801d1ad904de29f803f208a000c86683bb23b60984088826f00a22e9486090ad1a4504468dd81370a7e014401f904500064d94027838523b64a348e086071a46096499f869b0d3e04448c941378a7e0e148ed8136870b14fc94690ad27022df41c2800b1ada195c3054385a51a2df49c090ad0a7e0e148688612807313ec01c84fc86f73e240878f8486e30ad4214843d1f490a5e01a8cb301c908f61828fed087a39f20a6c14d063d042e0858d9a831304fc0c481ed0357366c69984311b2906267128edf08623b9203cc08500f1055e430886882272614231898c821f0cf4087816b215a062429a83230aea064c8cd8d22821f06242bd816b0356339c317816b0312055c0b581ab19ce348c089823d045e0cec087423d825e08f20d5c37102d6044c0c4833d0a6a4c242ba84f9047a08840d5854d21862af414b911d13160e2406942978a6a06242ba854d09f215ec19d829686e305ac0c48535238206a498484f903560f4a1adc42106b508f60c4853511ad0766232847d11a1055e339867508d5044e0ec81890a6a044c0ab85790ae611843e1854b098a4b720abc11300320764009839b076209aa089c1d9003e004c29a823d1a46044c0ab8bbd051a0ee48b341578ca2055a00cc0190026039211ec1d9002606240d4903b073615ea0ecc1890a9a42420c4c5cd0b960fac29a860b0b9a172c10e83eb082e0f340ec8189067a12bc92483cf076a0eec93d904704363e0c5a881c902b60dc20c4c417067a07642578395043a3e0c29a81890c5e12842808b6f0322320496a8bbc8313086c9a881d9082e0cf410b86ff0436173410e85cb07d60f342068617095e0e547c180610bee15740c481a1047a458c54c8b6f094108f681284ef17724b0c2268be31652222c5584189831218ba0ecc5cd0b960fac29a860b0b9a076420b85cb07d610541e641d98b960764219928c83b311fc20b833d043a17342e583eb079a1f1c0b59047043605dc0d0837b0c2e12ac11e83970a6a17dc2ae81d9101e)))) (q (q (q (ReplayFast.packedGroup 6 0x3c6c6a88f0f03963acc13d8365074e07d2013c01b00e603d4003829d0062005c2de802704360c5c0198f1b1e6a3c3c19b906120c900ce018925105a5009e00d807301ea00c400385bd0436009c2c3825d062e00ca003c0eb000e01b41ee8c8280db043c03980f5153a0c12013ce39088a3cd2003c539021e16f41b3856f00da001c0398a9d06fe03d4013825d0afe172c2e6821b00f501b6075836f042e01b4075856f06ce14e408785bd0036086c22580fd066a08bc0608389122e172c2e6826f020a111c01483cd0afe04b403886e50fc604a44078f9d1f3e165c7b9412987120cd406082db24aa04a2096c389066a03048758293046604a6196824e81fb03ac051406d81d615bc29c810f2166098c10d844b021e028c19a806d0312035496740b984ce4a7c05c40eb842e14e4130912f0436043c10e916101d6098c9b280db101e0622075c10f003a08f200dc129003501064268020803737b46e38e0d1bbe010407e87fd025a42ec6d884411c12006c6e882651271006e29e857d1bda42ec6d882550bd238342c382cb01b203ac3da874903fa077c11582031c0209c41398493151236ec00d865f04a607a2075c5e90a7a38343ef920b008203ac705852d242d04b62c38ddf008203ac705852d1c1e45bc222866704ae36c467283851ba104a602080fd0252383c222814b1b6104a617280fd80820cd4703832f085e03f2075c0eb04f900d601a819681fb42ec6d840eb887201060758e0f008210f46d840eb821e382c0758ddf0c7e37dc00e80411a420e3c6d88135007e14ec06081d5120e091c13283a11ba2036421b82851c1236ec1a2858b2055010685d8ded1c1e03f46ef80c104ae18e46fb801d1a4204ec06a8e0d0a5e04a430288050eba0aec18680f7084e381c02089ea8253175c2ea8dd11c0e098c66c40fda4e637da075c0731bed02ce3238e60815f359c1eb8d68813f083c5648846803f007c00980b281170cd407040898282063a019c85f088a0512004c21d001215ec00483dd006602fc07a829d0112022c6f692711e1d022e0198219001202fc03080f5053a0224824932b11b60cdc3c587850dee1f8c179808b013e371c2c39217216a198470790bb0a3a336c58580170485027e03080bf24e2027c07e823902ba05a40b780171c723cbc00682de8117382c9388f308113412407a8061070e4d1478d92e3201e40fc76e82cb0cc204a496c90ee806700cc00480e0806700cc0048c9b043204bc19a80bf05120a7401092771bbe49c478040338066366c29980bf1a4200c40828d511dba3662019c0bf217634cc0198d21021e14746be8d511b320a746cb816924e247dc0a98d5d0ac6099405740098006086499588db001203d406090cd02f6022485d80f704c6232c096408980064cac46d800901ea43340bd80c100e6022432c838911c50226001800901ea01cc99588db219a05ec060808b11c6022410c821d01d60afc1a6880e81d7000c00480c101ea4a341e583c30a7e00fc07584e5092903ae00183a08117002407a800300e60e22044c451056900261058008801b00ec86a80eb02e90026001829d06ce02fc12c90bb001249c46f68e0d1a4220dc707400980060a741b380bf1e1e3ccc6e38d511e6a1abc01881eb0cce1e043c587870f0a00240068089011620ac3a486f70fd61f8c414850b0b02160c04f906502ba059c86a8ef504a24a2c30286b30601082e001829d0432236c1b380bf01f600cc28e8b8d051e1e2c37b82f305362e343c287e30f161bdc01980bf0416479c2c39217216a19844d58e0f167e099416b428f853a086418d828e85e702fc70691e71e650a7619a90a90a6214b4087900e851f03041b380bf171a1e2c37b828f05373c3c5cf8dc6851f03041b38b8d0f0a1f8c3c586f70066000c05f820b23ce383412185871c1642d413ec10f1c1d09660018367017e3a646d88e391d6a34ca105c033171a1e2c37b91e71bd9069e2fe90d282e337947c28d71176207ac0468f0482d7021422e82b4827f034c07f88ec8273185c2074111a4ea2c9a085c55f0ac6050a020c33501aa01041e3928d122e11dc9c08a90816f075459f8a8d23520b6405b811081ef03d407080c101ee042a096c0731ee604b40878fd30c72050a096d0cd04da01bc0a140f7872214dc33e864d22b2444c2648a2116fa337206ac0d5025a03dc06e84111fa504b67e890bb01b9035607a80c101c242ec06a855d021701cc18440d581aa042c85d812907223efc3339004825304a47e7410ba01e0e4480140d58cc200f406a900f0a6e0e5c1a28d99200e042c0b59012821738340148fd1000e3e7409d837904ae18e437386e50ebe1bc415d82ef190d03561a380d50216041400591c10253199c808410b8cc200740b5920281ab0d1c330803d00c20e8429b8345021603547e2866702d64022085c6611bda199c0b58e0e81ab0d1c03083a1007a14dc1a2866106ce05ac54e808f005201240308327068e00f4085837902761b94378882f190e0354199410b9ee6199c09440f78cc209b430740d581aa416a070c3dd01e90376870828e818b17c41d640c181ee03d4036c0730083010400e90cd04da098c11c805900da0a6c8828231202207cc6cd406d827e3e7202cc29d1ee501068e0810f219a091c1318041043635840c4812d027207b46cc8d5100b2) (ReplayFast.packedGroup 6 0x429c6c28d77000202de68e803105da161c6a540b19afa01d40008d85016235dc9a28b7f21721e143f18ac71a9502c686682651b0e10f4007407f8002151469f85431af2141c294918d0406166468e88331a9501d60878f3700fe361429c800f1afa00fc0878d871a963474286852f016216f415f8d79068a35ec1eb807523fa02d688a8d3e816302342c38d870a5e419c3ef904f01020d146bd408187560f5c1178d7880ff36146c0800f021e361c6a58d1d1a2e143429780ee80fb043c91b4071854a0aa40a1406da3b2240450e897324e23c142e18f06808f203c1a6807b069a0a44001839f06ba49dc1ee8020808704ac6eb401b80064cac29c821d101e44549664003803a04bc00182890041000e00e8003224208544038043025e018410e9277008e0c7c4838a530d7606cc18e87770e1e01b48d88a3f023a04f407d801b00dd01b603e80470006298a023c003224249dc030821d008e01b40eb881f174e034c5b186b70366406a036c071100e01b2038c047025e000c403912124ee085410e91b100dd011e0018807003a010c890807124ee4d3400c80d1019e4a1c02383cf07a6013c24d84d108de056c15a87fd26b901f600e8003100e010c10e801b024a01b6961806c80f7002410e813680e30024001801908ce0a241c98037148501ae19f8aa51d89014e59d9171241d010e02188070012000c097821d00a603c467384e104f20854348934d00d60df403682fb052601bc26192b7177a4bfa037caa9103e3b12036c00308c101ae10c8003025e49dc407835d0041014e02985e901620a2429e937880a700dc00180d101ca014c1f393b70d26415c2334043800646f2020cd19164a24ea016c1b5038500460468531016a3cfa000cfcf000200447bc802d0016360c020821b1be2031c4284041805a002c6c18fcf1be2031c00080110082431402182b910ca219c42d855707420d4422f404380da00b2020cdf11f9e00b47ef800b1b06000411081811e2500b67ef8fb70a6201c46f8802d0b7a01045d087850fc6419c789402d9f6e3f3c0388df1006e14c40088001005a2134028807f00fa3f040108ed10f322e847e387810d9e495c1ea8313116e0f4c26190c525462a52016c20700e100466f88fcf0022005c000807321623edc293853d1e263f84046843f19fe3f642438d8280233f7c7e780111fc249fc6c18073005a3eda008c01100e63eda008c445001d00066f8806f0016360c01480bf00e63de403d8001269230dc7898fc122e6479c02484ce80033c4c03d806f0016000428e800f1b06333404681cd005202fc10c91e7120a048441888e30dda1bbc008816302be44fc371877b00d6010c0c7400180f601bc005853f1b0600a405f8f1323ce1bbc37193b306ce000203dc06f00db002c0398f790276360a016c381005a42e43c586f700d901be7db8fcf00f6360c9a2802d00de3f7a03dc003100e3de41448021043249da038cd831f6e3f3c9a2802d00df42e43c586f71be201b685b8f1280b344bc0224033806616ec022c289003a0e62019c0370b76009c10e80610aba0e5c1ca8217000e3e0c1dd870b0066034c81293ad255a224417d8b27179607e4461403387a60f3c69184cb13f64302013c5bb043600cc9a8821b003a009c019821d220643fc1dd8f8316760f3c5be83d30a26147c544860b101e27941379059260500ce01986c521d2087400e90ff021e2a12019c6c50b9e16a410e83bb004e00748748a2b056a2cec09f40278d8a418c1ca8501032a41fa00dc0510af6009c00d8ba516b1009e00d80830902138426188a11049006e137801b006e092c040817f128a014c06d8f8500422aec15092a8803709bc01b824b010205fc4a2805301b6008455d8a3105420ad42228fae8023011406b86cc800f16f400d80070022009c019801d01ea00c414e80410d5e1e143f19067003a03d412e850700a23cc47808eb303de087a020c01d043a0d9c020403380220dbc0138217000e00440198f9b1e0201648c680a303563b0c19a806d06ce0382036c5450b7a2caa02cc0330022001c7808d6b1f36009c2de81af1f161ee42a180c1165500ce0088007004e085c00d803303a6286c6be8fcf00b23c3c014852902860734046858700de099485d8c811ea2003c7e580d902660cac2f0889b1d9e46348b98fbf00920cca019c21b0036009c0088007042e16f401980c1047206ac19a80310b0e4634010825c8067001c00881431a1e074450d81d3246e087413290bb016e2f5c93140278022001c91b9353043a3e7410d8fd11e66009c882836f03a6286c0e881432316099485d8f6505b202dc5eb82cb05160a62013c00700223f447ce80272376404c8c59152804f00440038f9d201e009c8c5814303de01447714027800e085c0089353043a48dc7ce821b1436009c8948f331fa2403c13290bb1eca2f5c165828b23624c640f78ee2804f074c01b8fd1201e014477181ef028602dc93d918a8023086c18b801b0022001c799808d1fa24d4c013910d0436403c03980f5053a005c2de8d99070e3cfc0e5815d1dc61b4413d82d8804f001c008900f00e603d414e801b217649fc8d38d991e660e1c8f44011800e01cc07a829d003600c410b821d0b7a009c85d928324fe086c0088033011a419c2c387e704ba1bd40a2846d268900ce07a80171e62)) (q (ReplayFast.packedGroup 6 0x248a092c125159a440c5be8085137a0ddc56c412595a60494565800701b60fcc1fe8acf02c62b52092c125000d05ee099800682eb1a1c290414d80ce0532059c2e90165015e0b1805681430cf40504015802a0c920b8d1b1126505be6818310829f02dc033891681f703ec0a74167a18a279207ec8d50cb61492022c08501fa0dda021c07d008a01f410d935301460e84866803f06b2137c67b80428297031403e82af073a0a5c10b915f256e2a12062c033014501f60b380a300fa0cec946407d818a059c051857100fa3204117856f0296433410b82fb0b9a172c198826f0cba0814450414b84d6028a03ec217014608bc17d8163000e2dbc22a807d0436052c1b84167818a085c17d8163000e009c8e0810f0436052c54240c58ae215bc062822d006632ca062c0a3007a08bc062828d2182115468483b923ad0316051803d04d64cc412690cf0c4a03120b1c163275e148c691416384be058c8b185710b5a348c2098bc107fe0f34120862e82c7058c117907f103206540ce850107ce348a0b1c5ad0ae2028c1ca8819021e1734080816302ce0f9c1988a8882cf110c412416382c61b145e08d2282c7059c2d685cf044e08b4257822f007a058a0b3c5ad153a173a0b1d07f0e16065419285011a45057e0968b3e820b1c6408289d9167d000e001823a82b7000c67c414d800605320abc0030875054e001835a828f000c0a3415180060daa0a7c00306d1052e00181b8828b000c0d6413f80060f4209ec003098d02a600180a88277000c9b6413780060682099c003031904c60018210813b000c04e412f80062a52096c003097504a60018a0c817b000c05e412580060fe2090c0031811047e00192ac80cb000c0324115800622f2025c003009504460018850820b000c437410180063e0a07ec003223503ee00182a681e3000c42a40ef80064992075c0030441038e00181c881c3000c44e40db8006224a06cc00310a5035e001887e81a3000c44040cf8006229205fc00310ad02de001886a816b000c45640b1800622e2056c003118502ae00188c6813f000c44c40898006225a03dc00310c901be001886880db000c447406b8006238202ac003109d014e0018858808f000c4584021800621da00dc0031165003643180038006086418d4009800207cc00240038012000c10e8219001a0d9c00d857b0261006e10c800d06ce008403d40119eda3dec77c8bdd1bad0036029801b008e000c99588db042a00444f2802100120874104929307c22ba44c88101056a0154866800d21660d9404f80b080ab014c023801113ca122c1044011808e279402390cd079e01540238011000606f428e814f18fe4e14857401180a6015400180470036021415a83a30006236c2ae90a70022004c3688ba905b90156023801b00d6008486690a2808f08740368021001201bc99189910366011c00d8053042a047c18e87730e7e002410e80211aa601546918bcb155e0bec088406f80a6000c03783a300de006c04440119eda3dec77c8cb5000a00446eb408980064cac46d817b079e0f4c010821d09b61264365834280df014c001932b0036008410e833900de4c2410e86cb09f21124691406f80a6006c17b406d80a600841518d2280d7000c9494047808e000c10e880f265613e4035405d89f20172035c1d300bb35841af401b843a01744f28047101e074c00d84f91a050176029806b0042348c1e3821d081200840b582a300b901ae0298021043a4b0400188db21ce074c10a932b00420f1c4eb8009043a4a3c6778d2305060a8c17d910b0ee615d439f901d00ba1e6c3de9275139d017600483f117fa449202ac0d30012087489d82a30791014e239802180aa0f7402e8055218a0024001821d00a60d7498a88db015615ec010808907be4074035917117522fd416e899a80d7000c10e80bf103e05c202ec003073d014e02a90c50012000c10e880f00a60454965839f262a4c5c02e931f01562fb40374053a18a203c02a80090006087405f839f262a4c5c05680ab0af6078c010806f01620f7c035917117ea014c0368ae280ab000c10e837500aa339c11790c500064c5c8c681da80ab4a3486290cd038a000c01f8a69262a4c5c46d80ab00aa0924407836719ce13840a8932b02f600241e58d6d01be375c75f8f711a263dba02ac05503c2102a058c00300850226004821d24ee1a041f6808393da295a040c8e316360cb203fc5e50346268a03ac2ff0111012e0ec81568077000c04140059b0a00ec0878d87000a42cc8668a18800b005c01d810f1afa34740028d870a5e352c83387df209e02342c3804b251a02046bd83cb086a3602025c03b1a3a352c002810f1b0e14bc83387e70f1235dc6418367174100ee0008005016235646be8d850a5200ec01f853f00e6358c68e8d4b158e1f7c3f087b50d9e1b4c8e292ab05a2080c025807f269207bc8c68d7922e613a42b38d7b0c6e18f43188d87139a42ec1a287d71a2e0b4a025c03b000201cc6b1863f028500ee6c280011aee02dc6be40059afa033c03a85bd01a214e405a85bd01a236146be8d4b0b0e34740588d59021e361c2eb852f0076429c1238a9d1ac6073c13980d7057e35e48f083270a8e012c071871b0e061bb43a883f5000a4a2a06bc4391aed03466be80cf8002170c6c240b18162098c01d8d7d219a) (ReplayFast.packedGroup 6 0x55202ec00700b9049e00383de8007001c0014121800e056a08fc00702a5046e00381a88233001c18f4113800e0aaa082c007060500b6003802c81fb001c17c40fb800e04f207ac007027503c6003822481d7001c09840cb800e032a073c007025d038e003888681bf001c19f40d1800e22aa064c007103d03160038a20817b001c27c40af800e4452051c0070ae9027e003857a812b001c5ae408d800e267a043c007013d020e003893080fb001c5cb4073800e23da030c0071609016e003896080af001c509404b800e2f92021c00715d500ce00389a08063001c5cc4027800e3072009c00701d50046340800784be016c0038bf90022028c65b90cc8023001c02d80110d7e2fe465b806102c2009c046833507a61324751801323720ef2013c01100ae001c10d8b7d00e5001e10d801100ae016c9a98033000e0d9c2de803109e61b142d785cf0b5616a418d802701460cd419c85250ba2010c041808d00fa012c01480c70332064c07d840501fa45e407a87b30f5a0f2c37b87e101be34f48f390291e09020e407823713c901f602d85bd1bce37946ed8dc10a520c9c2a180868097004402b805b00621b142e785ab0b520c6c2d7802701460ce429293530066001c063811101f6123c9a0865700fa04aa021c31b00b600c42d7802701460cd491b8007231a14040c980c9011a010c24a804b018e2402021c03100ae14040ca81930322004418d805b004e028c8b183cb0d8a173c2d48095059900c602b803100b6010c18b83a2808700c401980570106348c0a580428107015c039c0e7000d00c601980570062136c91e800702c6020c67b805b000201cc0058f7a8063004402b821700620ce456b860b19024adc19a8033000e058c8688073003a42ec87281e5015e12b405e80f1020a37ba05ec08d056a062c6f18fa91e063d1c7bb802b23ed02be00880570676016c9a984a521f2066c02fc05f1a4500c602b80110676016c9a98033000e058c05780bd01064cc401883b7095a016c00385bd1f4e378c7d48fab1e0614ac33d40bd815e00cc071805700220cec02d92370066058c1628d05017a4d0c1f7820d1a8d02be02b800702c6020c02b8033000e058c039818b012604a202dc21b00b501f6019815e80b70c6c02d805700fa02bc087834880fb009c051405b80ae004402d8b7d00fa1254008805700b60cd41c88b7d00fa458c1e580c5101e085c4f280330ade15c4280819101fa07fc08880b9026e058c4f68183014e050403f895b0d62456c3238b930ee60ebc2d38138818b015c0038163011a12540258063018e376c6ee83d70225016e8e0805a8067004488180d1006605dc0574033842e0464008805701a200cc062833906760cd4881800702c6086c1e38083011a0e840b8928f1a4633bc143890106b2031c66a90cd02ae03f409582e3027d046600880d12206085c22740d180e6031610d831b0189015e02b84728163069405840ad8076051c01740578436015a054c31b005d015e08c803b0d8a00440569063021e440c8b190570152065402b907f0796034455c41198d8a00440569063273a4a542d68469080e049c29c844881530f9c11780a881a332cc41240c985224d52056c46107ba0044856916300760f3c0548b3324964672054d0592339025e06980a909062ee403180aa8023097c10d80d102c60d9c0038011251a049417e8cd700c2009c019837313ae047c0699351011a2ec409086b7242218245e580ad108a029c54180c90236046404b411f81a2335c0308163004e05ec003811f0aba049401989d7024248440c0877681a300ec66b4011a51a097c008816313cd0266068806900a5004612f8011078a006466b4011a51a028c91e8010807f038c15e4011803a009c10d8007026600ec1b380330b7a00fc476840100223be46eb8f7b013209a207ad1030d8a45e426181e681cf058c041c1110aa60fcc04140af88e601f469140a197fe4cfa046c031005e00fe77d80f51f0e161c6ec8f6d011a028401f85c31f0a44bc0878f89046242d47a087e704c61bd423682b4814314bc294837a811f316c97c403f9eda3bec2c3808d20ce1f7c3f387b50dea08048e3846d05923d0467282b480630074017cd6b000a00fc6b780311aca35cc01782b5007a346c0478d710b8642543ef87b5014235d46748d57238e3522050cd7300ee355c1188d48811f00fc6b780a1086a35d2017c08f1ae202840028d751ae614bc01f8d6f02da19ac68d802f02e63522047c005007e35bc0b68d730a52170c68d802f05a6352201fc0050062359404780a11ae2346c01f8d72811f00c46b2808f007a35d429f83dd068a00146b48d1b006235946b9852f007e199c6b89041072202ba047c2b51aea00c46b2808f1ad2067441c408f9a3635cc0738004806335cc19a8d1b1aca00c46a48587011e35d40508d7105da35aa047cd49032e023c15a4197888a3592047c0771aae08c4002403f803a4a341e58d69011e41ac3ef87e70f6a1bd423682b500ee355c18a8d48801714fc01f8dd700160d147b8400b8a52002c0028029059e3dca0c7c18f2586084c149418fa18a119a0c6c6bb1565062637c81818e5607ea092c0d308fa2de206dc9230302049456a80db145e106c0bf418182fe0604491848315a50606567817f0302248c1b1847115a106060bf8acb090a))) (q (q (ReplayFast.packedGroup 6 0x1e0038017809e4d1a003c017000e00d4253401786ce00ec0138143003600b4158802f002e001a016c3670076027c016800d085a0232013c3670076129c007802705224314002801b008e088c17780b8804f001c1b3803b002e00ba003c3670076129c007809f0052001c013803700ba001412d82511a6e01dc6af40278066001c1b3803b00b200bc16384a7001e050c021802701e201ac1fd8213156e02940c491a080870d9c01d800500520bc417380430216038c04a8b1b0191010e1b3800f0076027c6cf866700b900ce00383670076001425384f3013e00b46cf80330086199c022403386ce00b4003803b0052129c007809f00b60154019405b86ce027c253803b000e016401782c7005a016c007800d00c2084c48f8b6103021fba030c055005101763078da080b700a4007891700ab17fc022c0451b41001e02c8029094e003c003804f0216050c02d801b090a00340a781b707f617fc02a405b809e0d9c253800f038e019430784d100f10166253829102cd01560ba844c809f019c034800c800f001c08c40118022044408983f513d9011e008804724ee04441fd808b008e027c01d8382808f006c038802900aa042440780470522013c81390210026123c01f807703a642ec2c5828b22fa032c07681dd251a2ecc1d0405582fa013e1e0801b00e200a469180478522203c012d05d046a4164579835900ee07440be802516662c52018d2fb0181007600b802880374a3c00e801b00b200c405a806312a900c602c80670131007600d803116da007402383fb01be027c02a4031803600ec02c8031056e02a2018c01b01be027c00e8955085a003200ec01b024e11ec02d401b8036016c23e807c8037006c1b1895a803704949c0801b00b2013c00e8b8f008e2e0c4f4864507ea029c25b80c100622f42027c05d00360164356812508fa013c006405d88fa2562027c56107ea03042158031866a013a00dc059001e2e6c007896500ba0d8c018801b08362e1202ec96508e22e2a02cc14308fa241202ac03b1b2d014e01f8d448093092c024404d807e06aa024c27f00510116007860e8087268c007899c801b010c0068059016d0036022805500a60bbc024800d00de04dc2118049001a011402a84b1096e01ec00780b680930124021d0ad008501260268059016e011402a805322b601240374059801e010a026d23d017d01263ba87ff008a02cc02a40458086034c0228053001e2c6c8a580b7017e0034259806f0bfa0444183404581a601bc670847500f5010e03d847500dd00a626b805d19f605fc041846300b201140db84d7001e01340148afb06c62bd42d18bf1147100a602684d7001e183c014804511ca08fc2fe830b097e0d2c80684c3125900a602c8045036e135c007802906c605fc07e804319f6020c2fe804d077e127a021c4d700b200a40bf8363001e118c57d402989ae011400780850052018457a86bb267a2bbc26889c8805300a4572938109ad00a60bf86b1010a057402c8367008a06dc0538043009a168c45d933d17e21dec3bc86fd0f521fc41a0915507b605940148049019a321c2a186ed0d9e11c41a7404389ae4e04021408589ae003c0438af5010a2b92043c4d7008a003c0438061126a2bbc268817f13924b12043c08502fe11f40694085861a135c00784d10c1e03740268b1b020901660bf847914624d9c056830d058d011626b80590d92003c07080892292011202cc0db02fe135c00780e100b2051497780db010e135c00780e10d5a01341df80d680b3135c9c0808880a30064017404d82fe013423e80d8809f0e941e7404d89ae013c02e804d00b24a54028800f010a24b411f88e5125612d449a408588c6270c57d82c315ed017685680da80b301441fa846315e101461fa805108fa24a2028c00f07f60d8c56d812b252a2b7402880db19c20214081837680a30fec007812b061a013458589bf096e4bd41a5404f82fe0fd41fd804f15b501361fa817f009a4e04027cae506c61442026c3fb27022b6a025c14705e2027201bc565023d003e5be86c120ae064400784d3157a12ac13b90ad061e00dc20c8208807f006401d4037806e034a007c00f16fa134c47684ab04ee198406990ad006e11f49ba8125009602ac0698a41165204741ec84a109460d8c5e7403791da03fc092840108fa012c0558b57031900d600b90c4801f2df426981c7230e19f406988ed080203fc136800e803b48f45a2801d0282452c4f4401d808e258c91e827700fa4a545c1801d08a61e9c3899381006a2e6a00ec01d008e258c13b8b9b252a2e0c91e8b450912210c420807d074a455c4f489db014e0fd42d181b10c8e1ab425f80ff0ce24bc443882d50b2616542fc87110e2a02443d287f10c2a172201ac9e913b621c200ec68f05d5006600c801d021e081a00cc03701ca013c08080190512014401a804d02a2007402c81d304de0e6408d845900ba031405e803f07a60a5460c80eb048a03ec90c404d802e016201ac01d006e01441448019020200d414b80ef204e408400b81d3009a4a4460281bf0d22116c2018424809b004c07385b30d26023c8958d22807f039402680192186084c2d98c19255e2cec01f41138232138c1fa811081e304ac0788565022504ae4ba847d178d047e08581188007047c00182b4800f001c0a64129800e) (ReplayFast.packedGroup 5 0x91c011402584de00a2010c2650051006e13180288027074c014400f83a200a2006c20303c5002e3038028800300fc1d180050002011c0e881d3006e002c1368263020e07dc3c6802500660ecc156841f2542409c050400b866a00140008047005e00dc00e800d0016240406380c080170cd40e880370026002c0ee81c10079002e8159202800300dc00d80010172203c15882b3005a0022000c3a3000a00bc00980370406006c00080bb12024c1c01082b5003a05a400688f900e64dec4774001800a00bc0e88013006e1f140ee8229001e09b4131905d000200ec0964001800a00047bd800b1efa10d42a0400f800a004c01b87c503ba07441148335005e080c015812d001e00f2015c001000a00bc15a802b1bae3be47bd800b0b0e062c685402d85c23a7c9ba8950803b00e415a4005808a326c003831b008a001419090e908e50016002800f008a11ca002c0450256049c00e8037009600040168004809700dc093824713a615dc02585ff0ac2432c6d04045807e0d8201ec03d018100ee0078d22806f0a7c01b4035842600d201bccef0076046400789170d5a003400d81b701a6013c99e804511c6015401b890e80ab046400684c3252a272448540458036003408c800f122e1ab4027933d0eea1ffc8a580450285013e00d800f122e0bbc0404045834e243a021c07311ea23ec583800c807b0e846918351024100ee8568cee807304d40284035807233d401a8ab4807300d467a847d123500d68568012804342ec131803300a6278c004858725561ed43ef90b5003f2d540f981ed1dd9005619d83cb02910046008803d0a6e028c2a580bd018a1164057810f0a12027c1c891c10aba005401090ad0026007c1b640218a6e028c2a58459013e0e4419a8cef1a4603041f48120802b00f4010803b1a46442c1ab80151b1a4a840cf4021807a0cd400790ad01f2004c00d801f218600e487e808f021a4d0c03f80e905ae008404940118a6e02bc087850900922e941b8809f0a6e028c28480af021e01241c88ba506ae4a3419a8d23092a42b401a8011018100ee04b802e8073030408c80d501ee2a04921806c8043006c09b86b1063a1dec3b884ab004203d44a984c30072239c478881b11e500e600686b1063a1dec38b87770eae00dc061894d1282263c0dd807504ea048a010c01b095600e4232802100ae0fd450240398d620c7417e80ff022e0c642328187030a033c2788a48806f456c3bd87710e2e0bbc25f864505822fbc2188158806b00e41e583e507c606548cf4033805e4c1c01981f11f5e3eb47a482311e0900ce7638eb91d5e08c4764402d8ac20452013c26d0051)) (q (ReplayFast.packedGroup 4 0x4c347cd40058002001c0019277031e0102001c001013e0012000c019000204a42a680110735000601f8029000200240228003006e00d400d802717a6012c28b801f006500260018297000649bc0018027000201148628003006e0024009801b0a2e00cc00f86c30cf21a6c6914009808a000c023800f19663414140802b0019000e01f80450002000c5e98015258e0054000803500122dcc00540158002000c0078b4923560114862804f00bd000e00c8003008a000401a8015005a002429e803d0a36147c0b78023056a00ec23a9298801300dc02290350092002401c88ce802b000401a8b730006002e81a839c801315a400440038032004c06880450002013c01b80150042145c0078013006a4314946801d0646002c0ca82950006013200ec037251a240497e92b7003a0024029809b0cd6136484e83a109b600c425483550005007602882b5003a4c1c0b48042802b00dc0278045004a2e945ac8045009e00945d28013251a015400a849c80ab01140008037009e4a340128ba5001e004c8628371003e1274361817901e60d141a980030061013e000803500972dcc1d0401f806e014c004809b0cce007a023c0350003000401f8029a06a0e8a000c001005100f612386108077091c0b54039848e139a016c20301f500ae0f080288047) (ReplayFast.packedGroup 1 0x60014000803f005e005c0938037013e04542b08fad1bca3c14003802d08ea02c2003c03f005e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28016 : (runProg 6 (evenMask 217) (s28016,get4 s28016 0) p28016).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6449 := (m.poolC false [27, 29] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6485 := (m.poolC false [27, 53] [30] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h42 h44 h76 h82 h84 h86 h88 h94 h104 h106 h124
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u88 (R u86 (R u82 Z1103 82) 86) 88)
  have u70 := (R u88 (R u86 (R u82 Z1114 82) 86) 88)
  have u118 := (R u88 (R u86 (R u82 Z1115 82) 86) 88)
  have u24 := (R u88 Z1182 88)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s28016 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3842,(R Z7779 u104 104),(R u1 Z3 1)⟩,⟨(R Z1048 u22 22),(R (R Z5163 u38 38) u124 124),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2052 u38 38),Z5853,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u42 Z2981 42),(R (R Z7009 u70 70) u104 104),(R u42 Z2981 42),(R u42 Z2981 42)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4773 u84 84),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1376,(R Z5291 u84 84),Z1376,Z1376⟩,⟨(R u44 Z2260 44),(R Z6250 u94 94),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R u63 Z3235 63),Z7133,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u42 Z475 42),(R (R Z4924 u76 76) u84 84),(R u42 Z475 42),(R u42 Z475 42)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5582 u124 124),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2505 u104 104) u108 108),Z6663,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3403,(R (R Z7427 u85 85) u104 104),Z3403,Z3403⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R Z5027 u38 38) u76 76) u124 124),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1831,Z5729,Z1831,Z1831⟩,⟨(R u49 Z2701 49),(R Z6835 u94 94),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3632,(R Z7645 u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3880,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5190 u124 124),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2135,(R Z5970 u85 85),Z2135,Z2135⟩,⟨(R u63 Z3031 63),(R Z7057 u94 94),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4836 u124 124),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1403,(R Z5452 u124 124),Z1403,Z1403⟩,⟨Z2342,(R Z6346 u85 85),Z2342,Z2342⟩,⟨(R u127 Z3259 127),(R Z7161 u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4966 u76 76),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u88 Z1650 88),Z5613,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2535 113),(R (R Z6724 u70 70) u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3498,(R Z7453 u85 85),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z752 79),(R Z5055 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5756 u38 38),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2806,Z6882,Z2806,Z2806⟩,⟨Z3668,Z7675,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z88,(R Z4545 u124 124),Z88,Z88⟩,⟨(R Z1285 u81 81),(R (R Z5238 u38 38) u84 84),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R u42 Z2154 42),(R (R Z6042 u70 70) u85 85),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨Z3093,(R Z7081 u85 85),Z3093,Z3093⟩⟩,⟨⟨Z354,(R Z4871 u38 38),Z354,Z354⟩,⟨(R (R Z1442 u84 84) u124 124),Z5522,(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨(R Z2372 u38 38),(R Z6494 u94 94),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3293 127),Z7333,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4986 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1761,Z5659,Z1761,Z1761⟩,⟨Z2594,(R Z6772 u104 104),Z2594,Z2594⟩,⟨Z3538,Z7568,Z3538,Z3538⟩⟩,⟨⟨(R u79 Z788 79),(R Z5106 u38 38),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1917,(R Z5784 u124 124),Z1917,Z1917⟩,⟨Z2870,(R (R Z6934 u70 70) u85 85),Z2870,Z2870⟩,⟨Z3756,(R Z7702 u94 94),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z141,(R Z4745 u76 76),Z141,Z141⟩,⟨Z1318,(R Z5267 u84 84),Z1318,Z1318⟩,⟨(R u44 (R u42 Z2244 42) 44),Z6118,(R u44 (R u42 Z2244 42) 44),(R u44 (R u42 Z2244 42) 44)⟩,⟨Z3177,Z7112,Z3177,Z3177⟩⟩,⟨⟨(R u1 Z423 1),(R Z4903 u124 124),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1503,(R Z5549 u124 124),Z1503,Z1503⟩,⟨Z2401,(R Z6562 u118 118),Z2401,Z2401⟩,⟨Z3351,(R Z7380 u104 104),Z3351,Z3351⟩⟩,⟨⟨Z679,(R Z5009 u76 76),Z679,Z679⟩,⟨Z1814,(R Z5707 u124 124),Z1814,Z1814⟩,⟨Z2665,Z6817,Z2665,Z2665⟩,⟨Z3587,Z7604,Z3587,Z3587⟩⟩,⟨⟨Z963,(R Z5139 u38 38),Z963,Z963⟩,⟨Z2022,(R Z5811 u38 38),Z2022,Z2022⟩,⟨(R u49 Z2932 49),(R Z6976 u70 70),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3811,(R Z7731 u94 94),Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3858,(R Z7802 u104 104),(R u1 Z8 1)⟩,⟨(R Z1153 u24 24),Z5168,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u42 Z2086 42),Z5857,(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨Z3009,(R (R Z7018 u70 70) u104 104),Z3009,Z3009⟩⟩,⟨⟨(R u1 Z195 1),(R Z4780 u84 84),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1389,(R Z5303 u84 84),Z1389,Z1389⟩,⟨Z2295,Z6290,Z2295,Z2295⟩,⟨(R u63 Z3242 63),Z7137,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z502,(R (R (R Z4928 u38 38) u76 76) u84 84),Z502,Z502⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5587,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2515 49),(R Z6695 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3415,(R Z7433 u85 85),Z3415,Z3415⟩⟩,⟨⟨(R u15 Z734 15),(R Z5032 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u44 Z1835 44),(R Z5741 u124 124),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u49 Z2718 49),Z6839,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3639,Z7651,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3885,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1254,(R Z5211 u84 84),Z1254,Z1254⟩,⟨(R u44 (R u42 Z2140 42) 44),Z5991,(R u44 (R u42 Z2140 42) 44),(R u44 (R u42 Z2140 42) 44)⟩,⟨(R u127 Z3061 127),(R Z7066 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4847 u124 124),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1407,(R Z5464 u38 38),Z1407,Z1407⟩,⟨Z2347,Z6414,Z2347,Z2347⟩,⟨Z3264,(R Z7170 u118 118),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z555 79),(R Z4971 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5623 u38 38) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2542 49),(R Z6733 u85 85),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3508,(R Z7465 u85 85),Z3508,Z3508⟩⟩,⟨⟨(R u15 Z759 15),(R Z5061 u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1893 u38 38),(R Z5760 u38 38),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2834 127),(R Z6889 u70 70),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3686,(R Z7683 u118 118),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4680,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1289,(R Z5252 u84 84),Z1289,Z1289⟩,⟨(R u44 Z2191 44),(R Z6062 u70 70),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3137 63),Z7098,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z374 u24 24),Z4879,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1447,Z5531,Z1447,Z1447⟩,⟨Z2382,(R (R Z6506 u94 94) u104 104),Z2382,Z2382⟩,⟨(R u127 Z3300 127),Z7342,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4991 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1786,Z5671,Z1786,Z1786⟩,⟨(R u113 Z2621 113),(R Z6781 u85 85),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3553,Z7575,Z3553,Z3553⟩⟩,⟨⟨(R Z810 u76 76),(R Z5113 u124 124),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1923,(R Z5791 u38 38),Z1923,Z1923⟩,⟨(R Z2884 u24 24),(R (R Z6943 u70 70) u85 85),(R Z2884 u24 24),(R Z2884 u24 24)⟩,⟨Z3762,(R Z7711 u94 94),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z161,(R (R Z4749 u76 76) u124 124),Z161,Z161⟩,⟨(R u82 Z1328 82),(R Z5274 u84 84),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R u44 Z2248 44),Z6130,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3196,Z7117,Z3196,Z3196⟩⟩,⟨⟨(R u65 Z437 65),(R Z4910 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1510,(R Z5555 u38 38),Z1510,Z1510⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6575 u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3357,Z7392,Z3357,Z3357⟩⟩,⟨⟨Z688,(R Z5013 u76 76),Z688,Z688⟩,⟨Z1819,Z5713,Z1819,Z1819⟩,⟨Z2670,Z6821,Z2670,Z2670⟩,⟨Z3598,Z7631,Z3598,Z3598⟩⟩,⟨⟨(R (R Z967 u81 81) u84 84),(R Z5146 u124 124),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R Z2028 u104 104),(R (R Z5816 u38 38) u124 124),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2946 113),(R Z6981 u70 70),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3817,(R Z7751 u104 104),Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3862,(R Z7831 u104 104),(R u65 Z19 65)⟩,⟨(R Z1181 u85 85),Z5179,(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2121,Z5863,Z2121,Z2121⟩,⟨(R (R Z3015 u106 106) u124 124),(R Z7031 u70 70),(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4804 u38 38),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1394,(R Z5309 u84 84),Z1394,Z1394⟩,⟨Z2319,(R Z6302 u85 85),Z2319,Z2319⟩,⟨(R u127 Z3249 127),(R Z7150 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4933 u76 76) u84 84),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1619,Z5598,Z1619,Z1619⟩,⟨(R u113 Z2525 113),Z6706,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3451,(R (R Z7440 u85 85) u94 94),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z742 79),(R Z5043 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1847,Z5747,Z1847,Z1847⟩,⟨(R (R Z2750 u85 85) u118 118),Z6847,(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3645,Z7659,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4055 u76 76) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1260,(R Z5225 u84 84),Z1260,Z1260⟩,⟨(R u42 Z2146 42),Z6018,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨Z3080,(R (R Z7071 u85 85) u94 94),Z3080,Z3080⟩⟩,⟨⟨(R u79 Z335 79),(R Z4857 u124 124),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1411,(R (R Z5479 u38 38) u124 124),Z1411,Z1411⟩,⟨Z2352,Z6446,Z2352,Z2352⟩,⟨(R u63 Z3268 63),(R Z7299 u85 85),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z576,(R Z4976 u76 76),Z576,Z576⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5640,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2547 49),Z6738,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3515,(R (R Z7471 u85 85) u104 104),Z3515,Z3515⟩⟩,⟨⟨(R u15 Z763 15),(R Z5070 u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1900,Z5767,Z1900,Z1900⟩,⟨(R u127 Z2846 127),(R (R Z6894 u70 70) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3694,(R Z7687 u118 118),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4734 u76 76) u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1295,(R Z5257 u84 84),Z1295,Z1295⟩,⟨Z2230,(R Z6090 u70 70),Z2230,Z2230⟩,⟨(R u127 Z3153 127),Z7104,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4892 u124 124),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1465,Z5536,Z1465,Z1465⟩,⟨Z2389,(R (R Z6526 u94 94) u118 118),Z2389,Z2389⟩,⟨Z3319,(R Z7350 u94 94),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5000 u76 76) u124 124),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1796,Z5694,Z1796,Z1796⟩,⟨(R u113 Z2632 113),(R (R Z6786 u85 85) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3561,(R (R Z7581 u94 94) u104 104),Z3561,Z3561⟩⟩,⟨⟨(R u86 (R u82 Z907 82) 86),Z5126,(R u86 (R u82 Z907 82) 86),(R u86 (R u82 Z907 82) 86)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),(R Z5795 u38 38),(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨Z2912,(R (R Z6964 u70 70) u104 104),Z2912,Z2912⟩,⟨Z3773,(R (R (R Z7716 u94 94) u104 104) u118 118),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z165,Z4757,Z165,Z165⟩,⟨Z1341,(R (R Z5279 u38 38) u84 84),Z1341,Z1341⟩,⟨(R u44 Z2252 44),Z6158,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3201,(R Z7122 u94 94),Z3201,Z3201⟩⟩,⟨⟨(R u65 Z447 65),(R Z4915 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1519,Z5560,Z1519,Z1519⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6623 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3375,(R Z7411 u85 85),Z3375,Z3375⟩⟩,⟨⟨Z694,(R Z5018 u76 76),Z694,Z694⟩,⟨(R u44 Z1823 44),(R Z5717 u38 38),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2685,Z6826,Z2685,Z2685⟩,⟨Z3613,(R Z7635 u94 94),Z3613,Z3613⟩⟩,⟨⟨Z980,Z5152,Z980,Z980⟩,⟨Z2038,Z5827,Z2038,Z2038⟩,⟨(R u113 Z2955 113),(R (R Z6989 u70 70) u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3829,Z7756,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3873,(R Z7852 u118 118),(R u65 Z24 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z5186,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R Z2130 u106 106),Z5867,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3019 63),(R Z7035 u70 70),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z258,Z4823,Z258,Z258⟩,⟨Z1399,(R Z5429 u124 124),Z1399,Z1399⟩,⟨Z2329,(R Z6318 u85 85),Z2329,Z2329⟩,⟨(R u127 Z3253 127),(R (R Z7156 u104 104) u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4957 u38 38) u76 76),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1629,(R Z5606 u124 124),Z1629,Z1629⟩,⟨(R u113 Z2530 113),(R Z6715 u70 70),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3458,(R (R Z7446 u85 85) u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5049 u76 76) u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1865 u104 104) u108 108),Z5751,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z6867 u104 104) u118 118),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3661,(R Z7669 u104 104),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4116 u76 76) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1267,(R Z5234 u84 84),Z1267,Z1267⟩,⟨(R u44 (R u42 Z2150 42) 44),Z6026,(R u44 (R u42 Z2150 42) 44),(R u44 (R u42 Z2150 42) 44)⟩,⟨(R u44 Z3087 44),(R (R Z7075 u85 85) u104 104),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u79 Z344 79),Z4864,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1418,Z5509,Z1418,Z1418⟩,⟨(R u42 Z2360 42),(R Z6466 u104 104),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u63 Z3272 63),Z7320,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u44 Z583 44),(R Z4980 u76 76),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1750,(R Z5652 u124 124),Z1750,Z1750⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z6746 u118 118),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3522,(R Z7485 u85 85),Z3522,Z3522⟩⟩,⟨⟨(R u15 Z767 15),Z5098,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1907,Z5780,Z1907,Z1907⟩,⟨(R u127 Z2852 127),(R Z6920 u70 70),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3733,(R (R Z7695 u94 94) u118 118),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4740 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1304,(R Z5262 u84 84),Z1304,Z1304⟩,⟨(R Z2238 u108 108),(R Z6099 u70 70),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3164 127),Z7108,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4898,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1495 u85 85) u94 94),Z5541,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R Z2396 u106 106),Z6546,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3325,(R Z7360 u118 118),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z660 79),(R Z5004 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1800,(R Z5703 u124 124),Z1800,Z1800⟩,⟨(R u113 Z2636 113),(R Z6807 u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3578,(R Z7590 u104 104),Z3578,Z3578⟩⟩,⟨⟨Z922,Z5135,Z922,Z922⟩,⟨Z2001,(R (R Z5805 u38 38) u124 124),Z2001,Z2001⟩,⟨(R u49 Z2926 49),(R Z6972 u70 70),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3795,(R Z7727 u94 94),Z3795,Z3795⟩⟩⟩,⟨⟨⟨Z180,Z4764,Z180,Z180⟩,⟨Z1366,(R Z5286 u84 84),Z1366,Z1366⟩,⟨(R u44 (R u42 Z2256 42) 44),Z6167,(R u44 (R u42 Z2256 42) 44),(R u44 (R u42 Z2256 42) 44)⟩,⟨(R (R Z3225 u94 94) u118 118),Z7128,(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨Z455,(R (R Z4919 u76 76) u124 124),Z455,Z455⟩,⟨(R Z1526 u22 22),(R Z5575 u124 124),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2496,(R Z6643 u104 104),Z2496,Z2496⟩,⟨Z3394,(R (R Z7423 u85 85) u94 94),Z3394,Z3394⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R (R Z5023 u38 38) u76 76),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R u44 Z1827 44),(R (R Z5723 u38 38) u124 124),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R (R Z2697 u84 84) u124 124),(R Z6830 u94 94),(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩,⟨Z3617,(R Z7640 u94 94),Z3617,Z3617⟩⟩,⟨⟨(R Z995 u24 24),Z5156,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2048,Z5831,Z2048,Z2048⟩,⟨(R u42 Z2971 42),(R Z6998 u70 70),(R u42 Z2971 42),(R u42 Z2971 42)⟩,⟨Z3835,Z7765,Z3835,Z3835⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3847,(R (R Z7780 u104 104) u118 118),(R u1 Z4 1)⟩,⟨Z1129,(R Z5164 u38 38),Z1129,Z1129⟩,⟨(R Z2053 u38 38),Z5854,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u42 Z2984 42),(R Z7013 u70 70),(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4774 u84 84),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1381,(R Z5298 u84 84),Z1381,Z1381⟩,⟨(R u44 Z2261 44),Z6254,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u63 Z3237 63),Z7134,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u42 Z478 42),(R (R Z4925 u76 76) u84 84),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5584 u124 124),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2510 49),(R Z6667 u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3408,(R Z7430 u85 85),Z3408,Z3408⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5028 u38 38) u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u44 Z1832 44),(R Z5730 u124 124),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u49 Z2705 49),(R Z6836 u94 94),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3633,Z7646,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3881,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1235,Z5191,Z1235,Z1235⟩,⟨(R u44 (R u42 Z2137 42) 44),Z5978,(R u44 (R u42 Z2137 42) 44),(R u44 (R u42 Z2137 42) 44)⟩,⟨(R u63 Z3037 63),Z7058,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4838,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1404,Z5453,Z1404,Z1404⟩,⟨Z2343,(R Z6347 u85 85),Z2343,Z2343⟩,⟨(R u127 Z3260 127),Z7162,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4968 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1655 u94 94),Z5614,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2537 113),(R Z6727 u70 70),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3500,(R (R Z7461 u85 85) u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5056 u76 76) u124 124),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z5757 u38 38),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u63 Z2814 63),(R Z6883 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3670,(R Z7676 u118 118),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4547 u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1286 u81 81),(R (R Z5245 u84 84) u124 124),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R u42 Z2155 42),(R Z6050 u70 70),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨Z3124,Z7095,Z3124,Z3124⟩⟩,⟨⟨Z357,(R Z4872 u38 38),Z357,Z357⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R Z5523 u38 38),(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨Z2376,(R Z6495 u94 94),Z2376,Z2376⟩,⟨(R u127 Z3294 127),(R Z7336 u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4987 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1762 u106 106),Z5660,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2597 49),Z6775,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3539,Z7569,Z3539,Z3539⟩⟩,⟨⟨(R u79 Z792 79),Z5109,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1918,Z5785,Z1918,Z1918⟩,⟨Z2871,(R (R Z6936 u70 70) u85 85),Z2871,Z2871⟩,⟨Z3758,(R Z7704 u94 94),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z158,(R Z4746 u76 76),Z158,Z158⟩,⟨(R u82 Z1322 82),(R (R Z5268 u38 38) u84 84),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u44 (R u42 Z2245 42) 44),Z6119,(R u44 (R u42 Z2245 42) 44),(R u44 (R u42 Z2245 42) 44)⟩,⟨Z3190,Z7114,Z3190,Z3190⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4904 u76 76) u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1504,Z5550,Z1504,Z1504⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6563 u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3352,(R (R Z7381 u104 104) u118 118),Z3352,Z3352⟩⟩,⟨⟨Z682,(R (R Z5010 u76 76) u124 124),Z682,Z682⟩,⟨Z1815,(R Z5708 u38 38),Z1815,Z1815⟩,⟨Z2666,(R Z6818 u94 94),Z2666,Z2666⟩,⟨Z3589,(R Z7615 u104 104),Z3589,Z3589⟩⟩,⟨⟨(R (R Z964 u81 81) u84 84),Z5140,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R Z2024 u104 104),(R (R Z5812 u38 38) u124 124),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2935,(R Z6978 u70 70),Z2935,Z2935⟩,⟨Z3813,(R (R Z7732 u94 94) u118 118),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3859,(R (R Z7828 u104 104) u118 118),(R u1 Z9 1)⟩,⟨(R Z1154 u24 24),Z5169,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2095,(R Z5858 u124 124),Z2095,Z2095⟩,⟨(R (R Z3012 u106 106) u124 124),(R (R Z7019 u70 70) u104 104),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R u1 Z199 1),(R Z4781 u84 84),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1390,(R (R Z5305 u84 84) u124 124),Z1390,Z1390⟩,⟨Z2316,Z6291,Z2316,Z2316⟩,⟨(R u63 Z3244 63),(R Z7143 u118 118),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4929 u76 76) u84 84),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5594,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2518 49),Z6699,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3417,(R (R Z7434 u85 85) u94 94),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z735 15),(R Z5033 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u44 Z1836 44),Z5742,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u49 Z2719 49),(R Z6841 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3641,(R Z7653 u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3886,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1256,(R (R Z5220 u84 84) u124 124),Z1256,Z1256⟩,⟨(R u42 Z2143 42),Z5995,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u127 Z3062 127),Z7067,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4848,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1408,Z5469,Z1408,Z1408⟩,⟨Z2348,(R Z6423 u104 104),Z2348,Z2348⟩,⟨(R u63 Z3265 63),Z7171,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4973 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5628,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2543 49),Z6735,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3510,(R (R Z7466 u85 85) u118 118),Z3510,Z3510⟩⟩,⟨⟨(R u15 Z760 15),(R Z5062 u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1894 u38 38),Z5764,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2837 127),(R (R Z6890 u70 70) u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3689,Z7684,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4688 u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1291,(R Z5254 u84 84),Z1291,Z1291⟩,⟨(R u44 Z2193 44),(R (R Z6075 u70 70) u104 104),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u63 Z3140 63),Z7099,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z377 u24 24),Z4880,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1452,Z5532,Z1452,Z1452⟩,⟨Z2383,(R (R Z6507 u94 94) u104 104),Z2383,Z2383⟩,⟨(R Z3316 u124 124),(R Z7343 u94 94),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4993 u38 38) u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1787,(R Z5677 u38 38),Z1787,Z1787⟩,⟨(R u113 Z2622 113),(R (R Z6782 u85 85) u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3557,(R Z7576 u118 118),Z3557,Z3557⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5114,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1955,(R Z5792 u38 38),Z1955,Z1955⟩,⟨(R u88 Z2892 88),(R (R Z6945 u70 70) u85 85),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3763,(R (R Z7712 u94 94) u104 104),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z162,(R Z4750 u76 76),Z162,Z162⟩,⟨(R u82 Z1329 82),(R (R Z5275 u84 84) u124 124),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u44 Z2249 44),(R Z6143 u104 104),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3197,(R Z7118 u94 94),Z3197,Z3197⟩⟩,⟨⟨(R u65 Z440 65),(R Z4911 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1512,(R Z5556 u38 38),Z1512,Z1512⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6595 u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3359,(R Z7395 u118 118),Z3359,Z3359⟩⟩,⟨⟨Z689,(R Z5015 u76 76),Z689,Z689⟩,⟨(R u44 Z1820 44),Z5714,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2671,(R Z6822 u104 104),Z2671,Z2671⟩,⟨Z3602,(R Z7632 u118 118),Z3602,Z3602⟩⟩,⟨⟨(R Z969 u81 81),Z5147,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2035,Z5824,Z2035,Z2035⟩,⟨(R u113 Z2947 113),(R (R Z6982 u70 70) u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3823,(R (R Z7752 u104 104) u118 118),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3864,(R (R Z7832 u104 104) u118 118),(R u65 Z20 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z5180,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2122,(R Z5864 u124 124),Z2122,Z2122⟩,⟨(R Z3016 u106 106),(R (R Z7032 u70 70) u118 118),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u65 Z238 65),Z4815,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1396,(R (R Z5310 u84 84) u124 124),Z1396,Z1396⟩,⟨Z2326,(R (R Z6306 u85 85) u94 94),Z2326,Z2326⟩,⟨(R u127 Z3250 127),Z7151,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4934 u76 76) u84 84),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1622,(R Z5599 u38 38),Z1622,Z1622⟩,⟨(R u113 Z2526 113),Z6707,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3452,(R (R Z7441 u85 85) u94 94),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5045 u76 76) u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1848,(R Z5748 u124 124),Z1848,Z1848⟩,⟨Z2755,(R Z6849 u104 104),Z2755,Z2755⟩,⟨Z3647,(R Z7665 u118 118),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4088 u38 38) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1262,(R Z5229 u84 84),Z1262,Z1262⟩,⟨(R u44 (R u42 Z2147 42) 44),Z6019,(R u44 (R u42 Z2147 42) 44),(R u44 (R u42 Z2147 42) 44)⟩,⟨Z3082,(R Z7072 u85 85),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z340 79),Z4858,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1412,Z5499,Z1412,Z1412⟩,⟨(R u42 Z2354 42),Z6447,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u63 Z3269 63),(R (R Z7300 u85 85) u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z579,(R (R Z4977 u76 76) u124 124),Z579,Z579⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5643,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2549 49),(R Z6741 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3517,(R (R (R Z7472 u85 85) u104 104) u118 118),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z5071 u84 84) u124 124),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1901,Z5775,Z1901,Z1901⟩,⟨(R u127 Z2847 127),(R Z6898 u70 70),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3696,(R Z7688 u94 94),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4737 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1298,(R Z5258 u84 84),Z1298,Z1298⟩,⟨Z2235,(R (R Z6094 u70 70) u118 118),Z2235,Z2235⟩,⟨(R u127 Z3154 127),(R Z7105 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z4894,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1470,Z5538,Z1470,Z1470⟩,⟨Z2390,(R Z6531 u94 94),Z2390,Z2390⟩,⟨Z3320,(R (R Z7351 u94 94) u118 118),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z657 79),(R Z5001 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1797,Z5695,Z1797,Z1797⟩,⟨(R u113 Z2633 113),(R Z6790 u85 85),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3563,(R Z7585 u94 94),Z3563,Z3563⟩⟩,⟨⟨(R u86 (R u82 Z908 82) 86),Z5127,(R u86 (R u82 Z908 82) 86),(R u86 (R u82 Z908 82) 86)⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),(R Z5802 u38 38),(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,⟨(R u49 Z2914 49),(R Z6968 u70 70),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3774,(R (R Z7717 u94 94) u104 104),Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z166,Z4758,Z166,Z166⟩,⟨Z1343,(R (R Z5281 u38 38) u84 84),Z1343,Z1343⟩,⟨(R u44 (R u42 Z2253 42) 44),Z6159,(R u44 (R u42 Z2253 42) 44),(R u44 (R u42 Z2253 42) 44)⟩,⟨Z3209,(R Z7125 u94 94),Z3209,Z3209⟩⟩,⟨⟨(R u65 Z449 65),(R Z4916 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1521 u22 22),(R Z5564 u124 124),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2454,Z6627,Z2454,Z2454⟩,⟨Z3376,(R Z7413 u85 85),Z3376,Z3376⟩⟩,⟨⟨Z695,(R (R Z5019 u76 76) u124 124),Z695,Z695⟩,⟨Z1824,(R Z5719 u38 38),Z1824,Z1824⟩,⟨(R Z2694 u124 124),(R Z6827 u118 118),(R Z2694 u124 124),(R Z2694 u124 124)⟩,⟨Z3614,(R (R Z7636 u94 94) u104 104),Z3614,Z3614⟩⟩,⟨⟨Z990,Z5153,Z990,Z990⟩,⟨Z2039,Z5828,Z2039,Z2039⟩,⟨(R u113 Z2956 113),(R (R (R Z6990 u70 70) u94 94) u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3830,(R Z7757 u118 118),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3874,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z5187,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R Z2131 u106 106),(R Z5869 u124 124),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3024 63),(R (R Z7036 u70 70) u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4824 u124 124),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1400,Z5431,Z1400,Z1400⟩,⟨Z2330,(R (R Z6323 u85 85) u104 104),Z2330,Z2330⟩,⟨(R u127 Z3254 127),(R Z7157 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4962 u76 76),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1630 u24 24),Z5607,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2531 113),(R Z6719 u70 70),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3460,(R Z7450 u85 85),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z748 79),(R Z5051 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5752 u124 124),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6868 u104 104),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3663,(R Z7670 u104 104),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4135,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1268,(R Z5235 u84 84),Z1268,Z1268⟩,⟨(R u44 (R u42 Z2151 42) 44),Z6027,(R u44 (R u42 Z2151 42) 44),(R u44 (R u42 Z2151 42) 44)⟩,⟨(R u44 Z3088 44),(R Z7078 u85 85),(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R u79 Z346 79),Z4865,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1420,Z5511,Z1420,Z1420⟩,⟨(R u42 Z2361 42),(R Z6467 u104 104),(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u63 Z3273 63),(R Z7325 u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4981 u76 76),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1751,Z5653,Z1751,Z1751⟩,⟨(R u113 Z2575 113),Z6747,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3524,(R Z7487 u85 85),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z768 15),Z5103,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1911,(R Z5781 u124 124),Z1911,Z1911⟩,⟨Z2855,(R (R Z6925 u70 70) u104 104),Z2855,Z2855⟩,⟨Z3735,(R Z7696 u94 94),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4741 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1307,(R Z5264 u84 84),Z1307,Z1307⟩,⟨(R Z2240 u108 108),Z6106,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3165 127),Z7109,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4899 u124 124),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1496 u94 94),(R Z5542 u38 38),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2397 u106 106),Z6547,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3326,Z7361,Z3326,Z3326⟩⟩,⟨⟨Z669,(R Z5006 u76 76),Z669,Z669⟩,⟨Z1808,Z5704,Z1808,Z1808⟩,⟨Z2645,Z6808,Z2645,Z2645⟩,⟨Z3579,Z7594,Z3579,Z3579⟩⟩,⟨⟨Z941,(R Z5136 u124 124),Z941,Z941⟩,⟨Z2002,(R Z5806 u38 38),Z2002,Z2002⟩,⟨(R u49 Z2927 49),(R Z6973 u70 70),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3799,(R (R Z7728 u94 94) u118 118),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4765,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1369,(R Z5288 u84 84),Z1369,Z1369⟩,⟨(R u44 (R u42 Z2257 42) 44),(R Z6234 u85 85),(R u44 (R u42 Z2257 42) 44),(R u44 (R u42 Z2257 42) 44)⟩,⟨(R (R Z3227 u94 94) u118 118),Z7129,(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨Z459,(R Z4920 u76 76),Z459,Z459⟩,⟨Z1553,Z5576,Z1553,Z1553⟩,⟨(R (R Z2501 u104 104) u108 108),(R (R Z6647 u104 104) u118 118),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3395,(R Z7424 u85 85),Z3395,Z3395⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R (R Z5024 u38 38) u76 76),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨Z1828,(R Z5724 u38 38),Z1828,Z1828⟩,⟨(R (R Z2698 u84 84) u124 124),(R Z6831 u94 94),(R (R Z2698 u84 84) u124 124),(R (R Z2698 u84 84) u124 124)⟩,⟨Z3618,(R (R Z7641 u94 94) u118 118),Z3618,Z3618⟩⟩,⟨⟨(R (R Z996 u18 18) u24 24),(R Z5157 u38 38),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨Z2049,Z5832,Z2049,Z2049⟩,⟨(R u42 Z2975 42),(R (R Z6999 u70 70) u118 118),(R u42 Z2975 42),(R u42 Z2975 42)⟩,⟨Z3837,(R Z7766 u118 118),Z3837,Z3837⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3849,(R Z7781 u104 104),(R u1 Z5 1)⟩,⟨Z1141,Z5166,Z1141,Z1141⟩,⟨(R Z2056 u38 38),(R Z5855 u124 124),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨Z2987,(R Z7015 u70 70),Z2987,Z2987⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4775 u38 38) u84 84),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1382,(R Z5300 u84 84),Z1382,Z1382⟩,⟨(R u44 Z2262 44),Z6282,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨(R u63 Z3239 63),(R Z7135 u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z480,(R (R Z4926 u76 76) u84 84),Z480,Z480⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5585,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2511 49),Z6671,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3412,(R Z7431 u85 85),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z731 15),(R Z5030 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u44 Z1833 44),Z5731,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u49 Z2706 49),(R (R Z6837 u94 94) u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3635,Z7649,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3882,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1242,(R Z5192 u124 124),Z1242,Z1242⟩,⟨(R u44 (R u42 Z2138 42) 44),Z5982,(R u44 (R u42 Z2138 42) 44),(R u44 (R u42 Z2138 42) 44)⟩,⟨(R u127 Z3056 127),(R Z7061 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4843,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1405,Z5454,Z1405,Z1405⟩,⟨Z2344,Z6402,Z2344,Z2344⟩,⟨(R u127 Z3261 127),(R Z7168 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4969 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5615 u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6728 u70 70),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3505,(R Z7462 u85 85),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z757 79),(R Z5059 u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1871,(R Z5758 u38 38),Z1871,Z1871⟩,⟨(R u63 Z2815 63),(R (R Z6886 u70 70) u85 85),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3680,Z7677,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4605 u38 38),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1287 u81 81),(R Z5246 u84 84),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u42 Z2156 42),(R Z6054 u70 70),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u63 Z3127 63),(R Z7096 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z364,(R Z4873 u38 38),Z364,Z364⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),Z5529,(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨Z2377,(R Z6498 u94 94),Z2377,Z2377⟩,⟨(R u127 Z3298 127),Z7340,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4989 u76 76) u124 124),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1763 u106 106),(R Z5661 u124 124),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2598 49),(R Z6777 u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3542,(R Z7571 u104 104),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z793 79),Z5111,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1919,(R Z5786 u124 124),Z1919,Z1919⟩,⟨(R Z2881 u24 24),(R (R Z6938 u70 70) u85 85),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3759,(R (R Z7705 u94 94) u104 104),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z159,(R Z4747 u76 76),Z159,Z159⟩,⟨(R u82 Z1323 82),(R Z5269 u84 84),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u44 (R u42 Z2246 42) 44),Z6122,(R u44 (R u42 Z2246 42) 44),(R u44 (R u42 Z2246 42) 44)⟩,⟨Z3194,Z7115,Z3194,Z3194⟩⟩,⟨⟨Z429,(R Z4907 u76 76),Z429,Z429⟩,⟨Z1506,(R Z5551 u38 38),Z1506,Z1506⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6566,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3353,(R Z7382 u104 104),Z3353,Z3353⟩⟩,⟨⟨Z683,(R Z5011 u76 76),Z683,Z683⟩,⟨Z1817,Z5709,Z1817,Z1817⟩,⟨Z2667,Z6819,Z2667,Z2667⟩,⟨Z3591,(R (R Z7616 u104 104) u118 118),Z3591,Z3591⟩⟩,⟨⟨(R (R Z965 u81 81) u84 84),Z5144,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R Z2025 u104 104),(R (R Z5814 u38 38) u124 124),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2940 113),(R Z6979 u70 70),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3814,(R Z7734 u104 104),Z3814,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3860,(R Z7829 u104 104),(R u1 Z12 1)⟩,⟨(R u88 Z1161 88),Z5171,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2099,Z5859,Z2099,Z2099⟩,⟨(R Z3013 u124 124),(R (R (R Z7020 u70 70) u104 104) u118 118),(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4782 u84 84) u124 124),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1392,(R Z5307 u84 84),Z1392,Z1392⟩,⟨Z2317,(R Z6298 u85 85),Z2317,Z2317⟩,⟨(R u63 Z3247 63),Z7144,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4931 u76 76) u84 84),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1606,(R Z5596 u124 124),Z1606,Z1606⟩,⟨(R u49 Z2522 49),(R Z6702 u118 118),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3418,(R (R Z7436 u85 85) u94 94),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z5034 u76 76) u124 124),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1837,Z5743,Z1837,Z1837⟩,⟨(R u113 Z2738 113),Z6845,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3642,Z7657,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4052 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1257,(R Z5222 u84 84),Z1257,Z1257⟩,⟨(R u42 Z2144 42),(R Z6003 u104 104),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u127 Z3063 127),(R Z7069 u85 85),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4849,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1409,(R Z5473 u38 38),Z1409,Z1409⟩,⟨(R u42 Z2349 42),Z6438,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u63 Z3266 63),(R Z7172 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4974 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5629,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2544 49),Z6736,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3512,(R Z7467 u85 85),Z3512,Z3512⟩⟩,⟨⟨(R u15 Z761 15),(R Z5063 u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1896 u38 38),Z5765,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2840 127),(R Z6891 u70 70),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3690,(R Z7685 u118 118),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4716 u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1292,(R Z5255 u84 84),Z1292,Z1292⟩,⟨Z2204,(R Z6078 u70 70),Z2204,Z2204⟩,⟨(R u127 Z3151 127),(R Z7100 u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4881 u124 124),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1455,(R Z5533 u38 38),Z1455,Z1455⟩,⟨Z2384,(R Z6521 u94 94),Z2384,Z2384⟩,⟨Z3317,(R Z7344 u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z647 79),(R Z4997 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1788,(R (R Z5678 u38 38) u124 124),Z1788,Z1788⟩,⟨(R u113 Z2623 113),(R Z6783 u85 85),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3559,Z7577,Z3559,Z3559⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5115,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z5793 u38 38),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u88 Z2903 88),(R Z6959 u70 70),(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3765,(R (R Z7714 u94 94) u104 104),Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z163,Z4754,Z163,Z163⟩,⟨(R u82 Z1334 82),(R Z5276 u84 84),(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨(R u44 Z2250 44),Z6147,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3199,(R Z7119 u94 94),Z3199,Z3199⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4912 u38 38) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1513,(R (R Z5557 u38 38) u124 124),Z1513,Z1513⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6599,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3372,Z7396,Z3372,Z3372⟩⟩,⟨⟨Z690,(R Z5016 u76 76),Z690,Z690⟩,⟨Z1821,(R Z5715 u124 124),Z1821,Z1821⟩,⟨Z2673,Z6823,Z2673,Z2673⟩,⟨Z3603,(R Z7633 u94 94),Z3603,Z3603⟩⟩,⟨⟨Z978,(R Z5148 u38 38),Z978,Z978⟩,⟨Z2036,Z5825,Z2036,Z2036⟩,⟨(R u113 Z2952 113),(R (R (R Z6985 u70 70) u94 94) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3826,(R Z7753 u104 104),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,Z7839,(R u65 Z21 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z5181 u124 124),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2125,Z5865,Z2125,Z2125⟩,⟨(R (R Z3017 u106 106) u124 124),(R Z7033 u70 70),(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z4816,(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨Z1397,(R Z5311 u84 84),Z1397,Z1397⟩,⟨Z2327,(R Z6310 u85 85),Z2327,Z2327⟩,⟨(R u127 Z3251 127),(R Z7154 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R (R Z4935 u76 76) u84 84) u124 124),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R Z1627 u24 24),Z5600,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2527 113),(R Z6711 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3455,(R (R Z7443 u85 85) u94 94),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z744 79),(R Z5046 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1854,Z5749,Z1854,Z1854⟩,⟨Z2764,(R Z6863 u104 104),Z2764,Z2764⟩,⟨Z3649,Z7666,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4100 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1264,(R Z5232 u84 84),Z1264,Z1264⟩,⟨(R u44 (R u42 Z2148 42) 44),(R Z6022 u118 118),(R u44 (R u42 Z2148 42) 44),(R u44 (R u42 Z2148 42) 44)⟩,⟨(R u44 Z3085 44),(R Z7073 u85 85),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4859 u38 38),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1413,(R Z5504 u124 124),Z1413,Z1413⟩,⟨(R u42 Z2355 42),(R Z6449 u94 94),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u63 Z3270 63),(R Z7304 u85 85),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u44 Z580 44),(R Z4978 u76 76),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1712,Z5647,Z1712,Z1712⟩,⟨(R u113 Z2569 113),Z6744,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3519,(R (R Z7473 u85 85) u104 104),Z3519,Z3519⟩⟩,⟨⟨(R u15 Z765 15),(R Z5072 u84 84),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1905,(R Z5777 u124 124),Z1905,Z1905⟩,⟨(R u127 Z2849 127),(R (R Z6899 u70 70) u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3703,(R (R Z7690 u94 94) u104 104),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4738 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1300,(R (R Z5259 u38 38) u84 84),Z1300,Z1300⟩,⟨(R Z2236 u108 108),(R (R Z6095 u70 70) u118 118),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3162 127),Z7106,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z406,(R Z4896 u124 124),Z406,Z406⟩,⟨Z1471,Z5539,Z1471,Z1471⟩,⟨Z2394,Z6535,Z2394,Z2394⟩,⟨Z3321,(R Z7352 u94 94),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z658 79),(R Z5002 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1798,Z5698,Z1798,Z1798⟩,⟨(R u113 Z2634 113),(R Z6792 u85 85),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3572,(R (R Z7586 u94 94) u118 118),Z3572,Z3572⟩⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u84 84),Z5128,(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨Z1977,(R Z5803 u38 38),Z1977,Z1977⟩,⟨(R u49 Z2920 49),(R Z6970 u70 70),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3793,(R Z7720 u94 94),Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z167,Z4760,Z167,Z167⟩,⟨Z1355,(R (R Z5282 u38 38) u84 84),Z1355,Z1355⟩,⟨(R u44 (R u42 Z2254 42) 44),(R Z6163 u118 118),(R u44 (R u42 Z2254 42) 44),(R u44 (R u42 Z2254 42) 44)⟩,⟨Z3215,(R (R Z7126 u94 94) u118 118),Z3215,Z3215⟩⟩,⟨⟨(R u65 Z450 65),(R Z4917 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1522 u22 22),Z5565,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u44 Z2465 44),(R Z6631 u104 104),(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3378,(R (R Z7416 u85 85) u104 104),Z3378,Z3378⟩⟩,⟨⟨Z704,(R Z5020 u76 76),Z704,Z704⟩,⟨Z1825,(R Z5721 u38 38),Z1825,Z1825⟩,⟨(R (R Z2695 u84 84) u124 124),Z6828,(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3615,(R Z7637 u94 94),Z3615,Z3615⟩⟩,⟨⟨(R (R Z991 u18 18) u24 24),Z5154,(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨Z2040,Z5829,Z2040,Z2040⟩,⟨(R u113 Z2958 113),(R (R Z6991 u70 70) u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3831,Z7758,Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3875,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z5188 u124 124),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R Z2133 u106 106),(R Z5872 u124 124),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3025 63),Z7055,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4825,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1401,Z5443,Z1401,Z1401⟩,⟨Z2338,(R Z6338 u85 85),Z2338,Z2338⟩,⟨(R u127 Z3256 127),Z7159,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4964 u76 76) u124 124),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1631 u24 24),(R Z5608 u38 38),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2532 113),(R (R Z6720 u70 70) u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3462,(R (R Z7451 u85 85) u118 118),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5052 u76 76) u124 124),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1867 u104 104),(R Z5753 u38 38),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6878,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3665,(R (R Z7671 u104 104) u118 118),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4184 u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1282 u81 81),(R Z5236 u84 84),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R u44 (R u42 Z2152 42) 44),(R Z6030 u70 70),(R u44 (R u42 Z2152 42) 44),(R u44 (R u42 Z2152 42) 44)⟩,⟨Z3089,(R Z7079 u85 85),Z3089,Z3089⟩⟩,⟨⟨Z349,(R Z4866 u124 124),Z349,Z349⟩,⟨Z1421,(R Z5519 u124 124),Z1421,Z1421⟩,⟨Z2364,(R Z6485 u118 118),Z2364,Z2364⟩,⟨(R u63 Z3274 63),Z7331,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z586,(R (R Z4982 u38 38) u76 76),Z586,Z586⟩,⟨(R Z1759 u106 106),(R Z5654 u38 38),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z6764 u85 85),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3525,(R (R Z7488 u85 85) u118 118),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z786 79),Z5104,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1912,Z5782,Z1912,Z1912⟩,⟨Z2859,(R Z6929 u70 70),Z2859,Z2859⟩,⟨Z3739,(R Z7697 u94 94),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4742 u38 38) u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1310 u18 18),(R Z5265 u84 84),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2241,(R Z6110 u85 85),Z2241,Z2241⟩,⟨(R u127 Z3166 127),Z7110,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z420 1),Z4900,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R Z1497 u85 85) u94 94),Z5546,(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨Z2398,Z6555,Z2398,Z2398⟩,⟨Z3327,(R Z7363 u104 104),Z3327,Z3327⟩⟩,⟨⟨Z671,(R Z5007 u76 76),Z671,Z671⟩,⟨Z1812,(R Z5705 u124 124),Z1812,Z1812⟩,⟨Z2647,(R Z6811 u104 104),Z2647,Z2647⟩,⟨Z3581,(R Z7595 u118 118),Z3581,Z3581⟩⟩,⟨⟨Z960,Z5137,Z960,Z960⟩,⟨Z2015,(R Z5807 u38 38),Z2015,Z2015⟩,⟨(R u49 Z2929 49),(R Z6974 u70 70),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3800,(R Z7729 u94 94),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4767,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1371,(R Z5289 u84 84),Z1371,Z1371⟩,⟨(R u44 (R u42 Z2258 42) 44),Z6242,(R u44 (R u42 Z2258 42) 44),(R u44 (R u42 Z2258 42) 44)⟩,⟨(R (R Z3228 u94 94) u118 118),(R Z7130 u104 104),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R u42 Z466 42),(R (R Z4922 u76 76) u84 84),(R u42 Z466 42),(R u42 Z466 42)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5577,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6650 u104 104),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3397,(R Z7425 u85 85),Z3397,Z3397⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R (R Z5025 u38 38) u76 76),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨(R u44 Z1829 44),Z5727,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R (R Z2699 u84 84) u124 124),(R (R Z6832 u94 94) u104 104),(R (R Z2699 u84 84) u124 124),(R (R Z2699 u84 84) u124 124)⟩,⟨Z3619,(R Z7642 u94 94),Z3619,Z3619⟩⟩,⟨⟨(R Z1045 u22 22),(R Z5159 u38 38),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2050,(R Z5833 u124 124),Z2050,Z2050⟩,⟨(R u42 Z2977 42),(R Z7000 u70 70),(R u42 Z2977 42),(R u42 Z2977 42)⟩,⟨Z3840,Z7767,Z3840,Z3840⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3854,(R (R Z7801 u104 104) u118 118),(R u1 Z7 1)⟩,⟨Z1142,Z5167,Z1142,Z1142⟩,⟨(R u42 Z2084 42),Z5856,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z2998,(R (R Z7016 u70 70) u104 104),Z2998,Z2998⟩⟩,⟨⟨Z194,(R Z4776 u84 84),Z194,Z194⟩,⟨Z1388,(R (R Z5301 u84 84) u124 124),Z1388,Z1388⟩,⟨(R u44 Z2267 44),(R Z6286 u118 118),(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨(R u63 Z3241 63),Z7136,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z491,(R (R Z4927 u76 76) u84 84),Z491,Z491⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5586 u124 124),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2514 49),Z6691,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3413,(R (R Z7432 u85 85) u118 118),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z732 15),(R Z5031 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1834,Z5738,Z1834,Z1834⟩,⟨(R u49 Z2707 49),(R Z6838 u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3637,(R Z7650 u118 118),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z35,Z3884,Z35,Z35⟩,⟨Z1248,(R Z5210 u84 84),Z1248,Z1248⟩,⟨(R u44 (R u42 Z2139 42) 44),(R Z5986 u94 94),(R u44 (R u42 Z2139 42) 44),(R u44 (R u42 Z2139 42) 44)⟩,⟨(R u127 Z3057 127),Z7062,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4845,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1406,Z5460,Z1406,Z1406⟩,⟨Z2345,Z6410,Z2345,Z2345⟩,⟨(R u127 Z3263 127),Z7169,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4970 u38 38) u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5621 u38 38),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2541,(R Z6730 u70 70),Z2541,Z2541⟩,⟨Z3506,(R Z7464 u85 85),Z3506,Z3506⟩⟩,⟨⟨Z758,(R Z5060 u84 84),Z758,Z758⟩,⟨(R Z1892 u38 38),(R (R Z5759 u38 38) u124 124),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2826 63),(R Z6888 u70 70),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3682,Z7682,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4616 u38 38) u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1288,(R Z5247 u84 84),Z1288,Z1288⟩,⟨Z2189,(R (R Z6058 u70 70) u94 94),Z2189,Z2189⟩,⟨(R u63 Z3128 63),Z7097,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z366,(R (R Z4874 u38 38) u124 124),Z366,Z366⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),(R Z5530 u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨Z2378,(R (R Z6505 u94 94) u104 104),Z2378,Z2378⟩,⟨(R u127 Z3299 127),(R Z7341 u118 118),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4990 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1765,Z5662,Z1765,Z1765⟩,⟨(R u49 Z2610 49),Z6778,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3543,Z7574,Z3543,Z3543⟩⟩,⟨⟨(R u79 Z794 79),Z5112,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1922,(R Z5788 u124 124),Z1922,Z1922⟩,⟨(R Z2883 u24 24),(R (R (R Z6939 u70 70) u85 85) u104 104),(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3761,(R Z7709 u94 94),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z160,(R Z4748 u76 76),Z160,Z160⟩,⟨Z1324,(R Z5273 u84 84),Z1324,Z1324⟩,⟨(R u44 Z2247 44),(R Z6126 u94 94),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3195,(R Z7116 u118 118),Z3195,Z3195⟩⟩,⟨⟨(R u65 Z434 65),(R Z4909 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1507,(R Z5553 u38 38),Z1507,Z1507⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6567,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3355,Z7387,Z3355,Z3355⟩⟩,⟨⟨Z685,(R (R Z5012 u38 38) u76 76),Z685,Z685⟩,⟨Z1818,Z5712,Z1818,Z1818⟩,⟨Z2668,Z6820,Z2668,Z2668⟩,⟨Z3595,(R Z7617 u104 104),Z3595,Z3595⟩⟩,⟨⟨(R (R Z966 u81 81) u84 84),Z5145,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R Z2027 u104 104),(R Z5815 u38 38),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2943 113),(R (R Z6980 u70 70) u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3816,Z7738,Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3861,(R (R Z7830 u104 104) u118 118),(R u1 Z18 1)⟩,⟨(R u88 Z1162 88),Z5178,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2109,(R Z5862 u124 124),Z2109,Z2109⟩,⟨(R (R Z3014 u106 106) u124 124),(R (R Z7021 u70 70) u104 104),(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4783 u84 84),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1393,(R (R Z5308 u84 84) u124 124),Z1393,Z1393⟩,⟨Z2318,(R Z6301 u85 85),Z2318,Z2318⟩,⟨(R u127 Z3248 127),Z7149,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z4932 u76 76) u84 84),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1618,Z5597,Z1618,Z1618⟩,⟨(R u49 Z2524 49),(R Z6703 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3434,(R (R (R Z7437 u85 85) u94 94) u104 104),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z741 15),(R Z5042 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u44 Z1838 44),(R Z5745 u124 124),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2743 113),(R Z6846 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3644,(R Z7658 u118 118),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4053 u76 76) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1259,(R Z5224 u84 84),Z1259,Z1259⟩,⟨(R u42 Z2145 42),Z6007,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R Z3068 u124 124),(R Z7070 u85 85),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4850 u38 38),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1410,(R Z5477 u38 38),Z1410,Z1410⟩,⟨Z2351,(R Z6442 u118 118),Z2351,Z2351⟩,⟨(R u63 Z3267 63),(R Z7295 u85 85),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4975 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5630 u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2546 49),(R Z6737 u94 94),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3514,(R (R Z7470 u85 85) u104 104),Z3514,Z3514⟩⟩,⟨⟨(R u15 Z762 15),(R Z5069 u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1899,(R Z5766 u124 124),Z1899,Z1899⟩,⟨(R u127 Z2841 127),(R Z6893 u70 70),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3691,Z7686,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4733 u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1294,(R (R Z5256 u84 84) u124 124),Z1294,Z1294⟩,⟨Z2229,(R Z6079 u70 70),Z2229,Z2229⟩,⟨(R u127 Z3152 127),Z7103,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u88 Z385 88),Z4890,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1456,Z5534,Z1456,Z1456⟩,⟨Z2388,(R Z6522 u94 94),Z2388,Z2388⟩,⟨Z3318,(R (R Z7346 u94 94) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z648 79),(R Z4999 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1789,(R Z5679 u38 38),Z1789,Z1789⟩,⟨(R u113 Z2624 113),(R Z6785 u85 85),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3560,(R Z7578 u94 94),Z3560,Z3560⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5123,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R Z5794 u38 38) u124 124),(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6961 u70 70),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,⟨Z3767,(R (R Z7715 u94 94) u104 104),Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z164,Z4756,Z164,Z164⟩,⟨(R Z1337 u94 94),(R (R Z5277 u38 38) u84 84),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u44 Z2251 44),Z6155,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3200,(R (R Z7121 u94 94) u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u65 Z446 65),(R Z4913 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1516,(R Z5558 u38 38),Z1516,Z1516⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6603 u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3373,(R Z7397 u118 118),Z3373,Z3373⟩⟩,⟨⟨Z691,(R Z5017 u76 76),Z691,Z691⟩,⟨Z1822,Z5716,Z1822,Z1822⟩,⟨Z2679,Z6825,Z2679,Z2679⟩,⟨Z3604,(R Z7634 u94 94),Z3604,Z3604⟩⟩,⟨⟨Z979,Z5149,Z979,Z979⟩,⟨Z2037,(R Z5826 u124 124),Z2037,Z2037⟩,⟨(R u113 Z2953 113),(R (R Z6988 u70 70) u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3828,Z7755,Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,Z7841,(R u65 Z23 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z5183,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2128,(R Z5866 u124 124),Z2128,Z2128⟩,⟨Z3018,(R (R Z7034 u70 70) u118 118),Z3018,Z3018⟩⟩,⟨⟨Z249,(R Z4817 u38 38),Z249,Z249⟩,⟨Z1398,(R (R Z5312 u84 84) u124 124),Z1398,Z1398⟩,⟨Z2328,(R Z6314 u85 85),Z2328,Z2328⟩,⟨(R u127 Z3252 127),(R Z7155 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z512,(R (R Z4936 u76 76) u84 84),Z512,Z512⟩,⟨(R Z1628 u24 24),Z5604,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2528 113),(R Z6713 u70 70),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3456,(R Z7445 u85 85),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z745 79),(R Z5047 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1860,(R Z5750 u124 124),Z1860,Z1860⟩,⟨(R Z2775 u22 22),(R Z6866 u104 104),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3651,(R Z7667 u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z4108 u76 76),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1265,(R (R Z5233 u84 84) u124 124),Z1265,Z1265⟩,⟨(R u44 (R u42 Z2149 42) 44),(R Z6023 u118 118),(R u44 (R u42 Z2149 42) 44),(R u44 (R u42 Z2149 42) 44)⟩,⟨Z3086,(R Z7074 u85 85),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z343 79),Z4860,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1414,(R Z5508 u124 124),Z1414,Z1414⟩,⟨Z2358,Z6454,Z2358,Z2358⟩,⟨(R u63 Z3271 63),(R Z7306 u85 85),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4979 u76 76),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R Z1735 u38 38),(R Z5648 u124 124),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2570 113),Z6745,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3521,(R Z7483 u85 85),Z3521,Z3521⟩⟩,⟨⟨(R u15 Z766 15),Z5090,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1906,Z5779,Z1906,Z1906⟩,⟨(R u127 Z2850 127),(R Z6900 u70 70),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3725,(R Z7694 u94 94),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4739 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1301,(R Z5260 u84 84),Z1301,Z1301⟩,⟨(R Z2237 u108 108),(R Z6098 u70 70),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3163 127),(R Z7107 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4897,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z5540 u124 124),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R Z2395 u106 106),(R Z6543 u104 104),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3324,Z7356,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5003 u38 38) u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1799,(R Z5700 u124 124),Z1799,Z1799⟩,⟨(R u113 Z2635 113),Z6806,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3575,(R Z7587 u94 94),Z3575,Z3575⟩⟩,⟨⟨Z917,Z5134,Z917,Z917⟩,⟨Z1978,(R Z5804 u38 38),Z1978,Z1978⟩,⟨(R u49 Z2921 49),(R (R Z6971 u70 70) u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3794,(R (R Z7721 u94 94) u118 118),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z174,Z4762,Z174,Z174⟩,⟨Z1364,(R (R (R Z5283 u38 38) u84 84) u124 124),Z1364,Z1364⟩,⟨(R u44 (R u42 Z2255 42) 44),Z6166,(R u44 (R u42 Z2255 42) 44),(R u44 (R u42 Z2255 42) 44)⟩,⟨(R Z3224 u118 118),(R Z7127 u94 94),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4918 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1525 u22 22),Z5572,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2478,(R Z6639 u104 104),Z2478,Z2478⟩,⟨Z3380,(R Z7422 u85 85),Z3380,Z3380⟩⟩,⟨⟨Z710,(R (R Z5021 u38 38) u76 76),Z710,Z710⟩,⟨(R u44 Z1826 44),(R Z5722 u38 38),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R Z2696 u84 84),(R Z6829 u94 94),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3616,(R Z7639 u94 94),Z3616,Z3616⟩⟩,⟨⟨(R (R Z992 u18 18) u24 24),(R Z5155 u124 124),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨Z2047,(R Z5830 u124 124),Z2047,Z2047⟩,⟨Z2965,(R (R Z6994 u70 70) u104 104),Z2965,Z2965⟩,⟨Z3832,(R Z7764 u118 118),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3879,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1228 88),Z5189,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2134 u106 106),Z5915,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3030 63),Z7056,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4827,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1402,Z5450,Z1402,Z1402⟩,⟨Z2339,(R (R Z6342 u85 85) u118 118),Z2339,Z2339⟩,⟨(R u127 Z3257 127),Z7160,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4965 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u88 Z1649 88),Z5609,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2534 113),(R Z6721 u70 70),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3465,(R Z7452 u85 85),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5054 u76 76) u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1868 u108 108),(R Z5755 u38 38),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6881 u118 118),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3666,(R Z7672 u104 104),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4416 u124 124),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z1283 u81 81),(R Z5237 u84 84),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R u42 Z2153 42),(R Z6038 u70 70),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u44 Z3091 44),(R (R Z7080 u85 85) u118 118),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z353,(R Z4868 u38 38),Z353,Z353⟩,⟨(R (R Z1441 u76 76) u84 84),Z5521,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u42 Z2367 42),(R Z6486 u118 118),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u127 Z3292 127),(R Z7332 u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z618,(R Z4983 u76 76),Z618,Z618⟩,⟨(R Z1760 u106 106),Z5655,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z6768 u94 94),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3536,(R Z7567 u94 94),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z787 79),Z5105,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1913,Z5783,Z1913,Z1913⟩,⟨Z2860,(R Z6931 u70 70),Z2860,Z2860⟩,⟨Z3746,(R (R Z7698 u94 94) u104 104),Z3746,Z3746⟩⟩⟩,⟨⟨⟨Z139,(R Z4743 u76 76),Z139,Z139⟩,⟨(R u82 Z1316 82),(R (R Z5266 u84 84) u124 124),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u44 (R u42 Z2243 42) 44),Z6117,(R u44 (R u42 Z2243 42) 44),(R u44 (R u42 Z2243 42) 44)⟩,⟨Z3175,(R Z7111 u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u1 Z421 1),(R Z4901 u124 124),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1501,Z5548,Z1501,Z1501⟩,⟨(R Z2399 u106 106),Z6559,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3328,(R Z7377 u104 104),Z3328,Z3328⟩⟩,⟨⟨Z676,(R Z5008 u76 76),Z676,Z676⟩,⟨Z1813,Z5706,Z1813,Z1813⟩,⟨Z2664,Z6815,Z2664,Z2664⟩,⟨Z3585,Z7596,Z3585,Z3585⟩⟩,⟨⟨Z962,Z5138,Z962,Z962⟩,⟨Z2016,(R Z5808 u38 38),Z2016,Z2016⟩,⟨(R u49 Z2930 49),(R (R Z6975 u70 70) u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3810,(R (R Z7730 u94 94) u118 118),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4770 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1375,(R (R Z5290 u84 84) u124 124),Z1375,Z1375⟩,⟨(R u44 Z2259 44),Z6246,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R (R Z3229 u94 94) u118 118),Z7131,(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R u42 Z472 42),(R (R Z4923 u76 76) u84 84),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5579 u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2504 u104 104),(R Z6651 u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3399,(R Z7426 u85 85),Z3399,Z3399⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R (R Z5026 u38 38) u76 76),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨Z1830,Z5728,Z1830,Z1830⟩,⟨Z2700,(R Z6833 u94 94),Z2700,Z2700⟩,⟨Z3620,Z7643,Z3620,Z3620⟩⟩,⟨⟨(R Z1046 u22 22),(R Z5162 u38 38),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2051 u38 38),(R Z5835 u124 124),(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨Z2978,(R Z7006 u70 70),Z2978,Z2978⟩,⟨Z3841,(R Z7768 u118 118),Z3841,Z3841⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28016 ok28016)
