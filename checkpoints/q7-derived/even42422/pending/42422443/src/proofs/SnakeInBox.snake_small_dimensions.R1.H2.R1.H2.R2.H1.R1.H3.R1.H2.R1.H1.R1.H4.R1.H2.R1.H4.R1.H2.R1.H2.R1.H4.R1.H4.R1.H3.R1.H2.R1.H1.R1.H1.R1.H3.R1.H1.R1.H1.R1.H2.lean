import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s36938 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3227907) (lf 936830091722522644) (lf 155653)) (node (lf 15101075617) (lf 981884785264377910) (lf 134155988795496) (lf 15101075617)) (node (lf 1153027620231151776) (lf 8265006130714777223212) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 106994141370981130044981282) (lf 12819152934) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 15944059559941) (lf 3424567) (lf 91265370996772) (lf 15944059559941)) (node (lf 96218878664843) (lf 6862945479326081286160) (lf 8707854098070271393852) (lf 96218878664843)) (node (lf 1053962173196812426) (lf 12482723892) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7181262891) (lf 1062960569982378058) (lf 7181262891) (lf 7181262891))) (node (node (lf 29139004465171) (lf 3162467) (lf 1044943972181000228) (lf 29139004465171)) (node (lf 29140480991253) (lf 783712105391308828) (lf 29140480991253) (lf 29140480991253)) (node (lf 48933972369429) (lf 12885884992) (lf 48933972369429) (lf 48933972369429)) (node (lf 1085498367919587536) (lf 1098969576328445960) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 85837127663781805736230924) (lf 963859940119330832) (lf 107764085456946) (lf 85837127663781805736230924)) (node (lf 103916399648939) (lf 963862685005807656) (lf 103916399648939) (lf 103916399648939)) (node (lf 121510733439179) (lf 1080983765658763354) (lf 121510733439179) (lf 121510733439179)) (node (lf 113643749955258445145505848) (lf 115454627168264) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 872488965) (lf 3440913) (lf 129752305074196) (lf 872488965)) (node (lf 30239724216359) (lf 12885450816) (lf 9002893911361545863218) (lf 30239724216359)) (node (lf 1026937276495052932) (lf 927836089560449068) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7852597349) (lf 13960208464) (lf 7852597349) (lf 7852597349))) (node (node (lf 774704907479523460) (lf 3547567) (lf 13288128548) (lf 774704907479523460)) (node (lf 33538124898317) (lf 864770297587728400) (lf 1044942872669519940) (lf 33538124898317)) (node (lf 8781650092566125297806) (lf 1015860) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68726792429613) (lf 134153237332056) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1237015) (lf 3506545) (lf 6936741474914936373286) (lf 1237015)) (node (lf 31339772796967) (lf 8264979100320919928860) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327135043605) (lf 105561438748736) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880243) (lf 14764703752) (lf 16577880243) (lf 16577880243))) (node (node (lf 121508719730829) (lf 89620667629596) (lf 134152767569976) (lf 121508719730829)) (node (lf 35738222026805) (lf 864783495753891880) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332555817045) (lf 108864469516296) (lf 53332555817045) (lf 53332555817045)) (node (lf 68727329235005) (lf 765688905285795852) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 2617319431) (lf 3490079) (lf 882786896731209748) (lf 2617319431)) (node (lf 127005875298439) (lf 16107462768) (lf 8560136028093227171896) (lf 127005875298439)) (node (lf 7047012421) (lf 11677368366) (lf 7047012421) (lf 7047012421)) (node (lf 7047274535) (lf 860290895269298232) (lf 7047274535) (lf 7047274535))) (node (node (lf 1187857) (lf 3359055) (lf 990889780730806308) (lf 1187857)) (node (lf 1433647) (lf 113259361976336) (lf 8707908146763358076998) (lf 1433647)) (node (lf 132505178595473) (lf 8265006136212335362102) (lf 132505178595473) (lf 132505178595473)) (node (lf 7584211047) (lf 9932275720) (lf 7584211047) (lf 7584211047))) (node (node (lf 10738647188) (lf 3219847) (lf 6936804525309719674918) (lf 10738647188)) (node (lf 135801968418983) (lf 10469998620) (lf 135801968418983) (lf 135801968418983)) (node (lf 1761367) (lf 131955757547606) (lf 1761367) (lf 1761367)) (node (lf 112434676557187077582389332) (lf 891813885987192840) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 778255) (lf 92369916493864) (lf 120959433146436) (lf 778255)) (node (lf 33538661785629) (lf 8265123222106065813544) (lf 33538661785629) (lf 33538661785629)) (node (lf 123709890928797) (lf 765688908842614796) (lf 123709890928797) (lf 123709890928797)) (node (lf 115457138689183988937637950) (lf 97865930522636) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 5033271307) (lf 3260715) (lf 9002947938064399990804) (lf 5033271307)) (node (lf 10920940896786378440740) (lf 1080983768276009050) (lf 882808886963765308) (lf 10920940896786378440740)) (node (lf 7047094281) (lf 11677925422) (lf 7047094281) (lf 7047094281)) (node (lf 8121098345) (lf 1044942872669577284) (lf 8121098345) (lf 8121098345))) (node (node (lf 1543675923) (lf 3359067) (lf 936852081955274788) (lf 1543675923)) (node (lf 92487031301390908245950482) (lf 92369446043676) (lf 1098993765584666706) (lf 92487031301390908245950482)) (node (lf 120410953392339) (lf 864793391358541882) (lf 120410953392339) (lf 120410953392339)) (node (lf 62129856946281) (lf 101158828146696) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14698111123) (lf 94568939282476) (lf 107763548586026) (lf 14698111123)) (node (lf 66524816023593) (lf 94569274638376) (lf 66524816023593) (lf 66524816023593)) (node (lf 5973401685) (lf 981897976786665550) (lf 5973401685) (lf 5973401685)) (node (lf 16577880279) (lf 1044942872669356040) (lf 16577880279) (lf 16577880279))) (node (node (lf 1318945) (lf 102265520603188) (lf 13959364688) (lf 1318945)) (node (lf 516151) (lf 963864884029063212) (lf 516151) (lf 516151)) (node (lf 53332555800657) (lf 81370236518420) (lf 53332555800657) (lf 53332555800657)) (node (lf 8658067553) (lf 8707709956493916209164) (lf 8658067553) (lf 8658067553))))) (node (node (node (node (lf 1106053) (lf 3326211) (lf 91269397528596) (lf 1106053)) (node (lf 352291) (lf 100066497888310) (lf 7674674294856513683506) (lf 352291)) (node (lf 614467) (lf 113261241024556) (lf 614467) (lf 614467)) (node (lf 1876163) (lf 990885382885965866) (lf 1876163) (lf 1876163))) (node (node (lf 86321394720907) (lf 3359035) (lf 11408850980) (lf 86321394720907)) (node (lf 129204227498123) (lf 8264898028930557345808) (lf 7674737355146901635140) (lf 129204227498123)) (node (lf 100949364644900102929432590) (lf 102262903357492) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906726059) (lf 990906273606893648) (lf 15906726059) (lf 15906726059))) (node (node (lf 10182981046450943836164) (lf 3342691) (lf 1098989367538040868) (lf 10182981046450943836164)) (node (lf 33538930286613) (lf 10469408796) (lf 33538930286613) (lf 33538930286613)) (node (lf 64327135158341) (lf 8265096213702441074752) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986913395) (lf 93464394285064) (lf 7986913395) (lf 7986913395))) (node (node (lf 103914386186381) (lf 89619862323216) (lf 11946098738) (lf 103914386186381)) (node (lf 138001394393259) (lf 7084369471799921393704) (lf 138001394393259) (lf 138001394393259)) (node (lf 121510733373595) (lf 105013292728328) (lf 121510733373595) (lf 121510733373595)) (node (lf 8389615675) (lf 129749620555784) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1409392645) (lf 3178773) (lf 7305712375291212873748) (lf 1409392645)) (node (lf 56628540137479) (lf 981890282822516800) (lf 9002947954557074407474) (lf 56628540137479)) (node (lf 5839052807) (lf 954857687324721196) (lf 5839052807) (lf 5839052807)) (node (lf 7315693637) (lf 1564760) (lf 7315693637) (lf 7315693637))) (node (node (lf 3154239495) (lf 3260741) (lf 720932) (lf 3154239495)) (node (lf 59927477723173) (lf 963849490866274320) (lf 9003056050843736145988) (lf 59927477723173)) (node (lf 6510223439) (lf 1008919572671742004) (lf 6510223439) (lf 6510223439)) (node (lf 13429788191944845590572) (lf 666609712007053320) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1237139) (lf 3277173) (lf 103365233573926) (lf 1237139)) (node (lf 30239992635415) (lf 7822284264148849655836) (lf 30239992635415) (lf 30239992635415)) (node (lf 134704470319301) (lf 123159127523406) (lf 134704470319301) (lf 134704470319301)) (node (lf 9224480056519836713138) (lf 828760191729549320) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 8117414157133615939724) (lf 819747502097350696) (lf 114361826410556) (lf 8117414157133615939724)) (node (lf 33539064504365) (lf 119858042454056) (lf 33539064504365) (lf 33539064504365)) (node (lf 51133398294557) (lf 114355585286152) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792889672658288700) (lf 846753699786424332) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 79187223900077411688054791) (lf 3260709) (lf 7453376399873705295892) (lf 79187223900077411688054791)) (node (lf 8486322021408760414342) (lf 1335420) (lf 882806687940509752) (lf 8486322021408760414342)) (node (lf 5436399625) (lf 95665833541678) (lf 5436399625) (lf 5436399625)) (node (lf 16040927463) (lf 936852082962071612) (lf 16040927463) (lf 16040927463))) (node (node (lf 10035389073414974177288) (lf 3490127) (lf 846777889042399268) (lf 10035389073414974177288)) (node (lf 131403384971431) (lf 123154966773776) (lf 1098989367538155594) (lf 131403384971431)) (node (lf 131955422773392) (lf 117659958689846) (lf 131955422773392) (lf 131955422773392)) (node (lf 7449731119) (lf 882786895388639240) (lf 7449731119) (lf 7449731119))) (node (node (lf 12349341844) (lf 3441021) (lf 9002857875967457067046) (lf 12349341844)) (node (lf 9076653869361651826838) (lf 954848890963263516) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106488855) (lf 131956025983066) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443654372) (lf 882808885621522440) (lf 16443654372) (lf 16443654372))) (node (node (lf 1319055) (lf 864785697394393132) (lf 114362497499206) (lf 1319055)) (node (lf 106115557187757) (lf 1008898683830009896) (lf 106115557187757) (lf 106115557187757)) (node (lf 121510666338460) (lf 909804096918732812) (lf 121510666338460) (lf 121510666338460)) (node (lf 2105535) (lf 108861046964236) (lf 2105535) (lf 2105535)))) (node (node (node (lf 10403029131) (lf 3408175) (lf 1062930883168370708) (lf 10403029131)) (node (lf 15570641062) (lf 123156242071648) (lf 891816086218522684) (lf 15570641062)) (node (lf 1663051) (lf 1008901982364893230) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205487820840) (lf 945864779774967878) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 5570453523) (lf 3244381) (lf 1098981670956531748) (lf 5570453523)) (node (lf 133603213598867) (lf 756690507627036700) (lf 1098999263142838360) (lf 133603213598867)) (node (lf 120410819158163) (lf 12483231802) (lf 120410819158163) (lf 120410819158163)) (node (lf 13577380161132323242064) (lf 111055640756232) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 8043618171440365453450) (lf 113260637044803) (lf 11409227818) (lf 8043618171440365453450)) (node (lf 12416639145) (lf 8264916056523206393896) (lf 12416639145) (lf 12416639145)) (node (lf 8120901719) (lf 963886876543598676) (lf 8120901719) (lf 8120901719)) (node (lf 16577650871) (lf 936857579513495560) (lf 16577650871) (lf 16577650871))) (node (node (lf 4362346513) (lf 113260637044788) (lf 134154378182736) (lf 4362346513)) (node (lf 1564855) (lf 7084369473998944649260) (lf 1564855) (lf 1564855)) (node (lf 106390194929471083827036192) (lf 93464864047140) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 8658034753) (lf 1044912086343942156) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 1138823) (lf 3211529) (lf 101165002326036) (lf 1138823)) (node (lf 1466531) (lf 963872585778118714) (lf 7674692309255023198258) (lf 1466531)) (node (lf 1663171) (lf 123156845821996) (lf 1663171) (lf 1663171)) (node (lf 1892515) (lf 12348809272) (lf 1892515) (lf 1892515))) (node (node (lf 95117487743109) (lf 3522875) (lf 891806189405683748) (lf 95117487743109)) (node (lf 8633913991695816810658) (lf 774698304234946576) (lf 9002902928456405270596) (lf 8633913991695816810658)) (node (lf 131405666967751) (lf 105561438289972) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846250155) (lf 115455096979538) (lf 16846250155) (lf 16846250155))) (node (node (lf 10182981059645553156100) (lf 3260781) (lf 1098992666072973348) (lf 10182981059645553156100)) (node (lf 64325255864341) (lf 1008892084880834588) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327672078421) (lf 8265105220901695832128) (lf 64327672078421) (lf 64327672078421)) (node (lf 7986896947) (lf 12348489736) (lf 7986896947) (lf 7986896947))) (node (node (lf 103914654638229) (lf 89620667072540) (lf 103366441533496) (lf 103914654638229)) (node (lf 138001260109979) (lf 819747499211669544) (lf 138001260109979) (lf 138001260109979)) (node (lf 138003407855771) (lf 105014769303560) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846250203) (lf 1099005860212703240) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 4630683653) (lf 3326229) (lf 8560090972305744085012) (lf 4630683653)) (node (lf 100617059377319) (lf 105564056027200) (lf 9003001997752602951730) (lf 100617059377319)) (node (lf 118211393151111) (lf 8265123224305089069100) (lf 118211393151111) (lf 118211393151111)) (node (lf 6778560549) (lf 14967079004) (lf 6778560549) (lf 6778560549))) (node (node (lf 11745239183) (lf 3424585) (lf 16375513124) (lf 11745239183)) (node (lf 130304812884139) (lf 7822239221555506102288) (lf 8560226107782356140102) (lf 130304812884139)) (node (lf 53331750412305) (lf 116556554731572) (lf 53331750412305) (lf 53331750412305)) (node (lf 131957302051044) (lf 909804095508938760) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 12282159251) (lf 3375481) (lf 11140792358) (lf 12282159251)) (node (lf 93696104730989123407855638) (lf 864776898684125212) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510330671253) (lf 117661971955796) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727329415221) (lf 936846584397053960) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 270359) (lf 11275624488) (lf 127555966140476) (lf 270359)) (node (lf 68723570860077) (lf 11275305000) (lf 68723570860077) (lf 68723570860077)) (node (lf 68725987057693) (lf 120959097602056) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056879) (lf 1062926485121433612) (lf 1056879) (lf 1056879)))) (node (node (node (lf 13355901063) (lf 3211559) (lf 9002902902068126203924) (lf 13355901063)) (node (lf 22542605918217) (lf 1080977171206242382) (lf 9002956965054864048184) (lf 22542605918217)) (node (lf 5973352517) (lf 8264979110216524578862) (lf 5973352517) (lf 5973352517)) (node (lf 16040911047) (lf 1044938474623066172) (lf 16040911047) (lf 16040911047))) (node (node (lf 114908697059469) (lf 3227987) (lf 101160975794212) (lf 114908697059469)) (node (lf 1071961176664260774) (lf 8043735258429244735504) (lf 990906273405534288) (lf 1071961176664260774)) (node (lf 1728595) (lf 8043744286519220420662) (lf 1728595) (lf 1728595)) (node (lf 16175194287) (lf 990873288056143880) (lf 16175194287) (lf 16175194287))) (node (node (lf 6107144219) (lf 3359103) (lf 8707773021182350671910) (lf 6107144219)) (node (lf 31339772813353) (lf 1008892086491807772) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804116164759) (lf 15033368672) (lf 135804116164759) (lf 135804116164759)) (node (lf 16443539668) (lf 103359999082504) (lf 16443539668) (lf 16443539668))) (node (node (lf 1269903) (lf 927836092177694764) (lf 127556637229126) (lf 1269903)) (node (lf 864795044787617948) (lf 95669054717996) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 778331) (lf 765693306889125908) (lf 778331) (lf 778331)) (node (lf 2023663) (lf 127552744914956) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13624270987) (lf 3162419) (lf 9003074038853966594068) (lf 13624270987)) (node (lf 32438747504683) (lf 702640710196887568) (lf 8560226102284798001212) (lf 32438747504683)) (node (lf 12175328513094792527882) (lf 864791188308672564) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1080992019110461608) (lf 1044943978019749958) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 14161191059) (lf 3318163) (lf 945863679390810148) (lf 14161191059)) (node (lf 1089973376418857106) (lf 94568469331996) (lf 9003056064037875679324) (lf 1089973376418857106)) (node (lf 8043744303020015894674) (lf 1008908579434659898) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507192107217) (lf 120952453365768) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 33537050976269) (lf 774708755769425936) (lf 134151828045866) (lf 33537050976269)) (node (lf 33539064487979) (lf 783718697629237288) (lf 33539064487979) (lf 33539064487979)) (node (lf 8120967257) (lf 8265123247394833252438) (lf 8120967257) (lf 8120967257)) (node (lf 66528306077785) (lf 1044943972181000200) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10805813393) (lf 119857706909748) (lf 14764703832) (lf 10805813393)) (node (lf 11806492703664705601592) (lf 819749698234925100) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1013431976714698912) (lf 103360468844580) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 17248952545) (lf 9003074034455920082956) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 1335435) (lf 3293453) (lf 111060607123476) (lf 1335435)) (node (lf 88255274378863047984037892) (lf 102265521111098) (lf 9002857882564526833714) (lf 88255274378863047984037892)) (node (lf 125908377182341) (lf 7896134299634698403884) (lf 125908377182341) (lf 125908377182341)) (node (lf 1990819) (lf 13154115652) (lf 1990819) (lf 1990819))) (node (node (lf 702640716170477700) (lf 3440961) (lf 11945787428) (lf 702640716170477700)) (node (lf 1417261) (lf 8264916043329066860560) (lf 945863679793578052) (lf 1417261)) (node (lf 131405532717199) (lf 14630469684) (lf 131405532717199) (lf 131405532717199)) (node (lf 68727060930667) (lf 120952655151192) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 14295474325) (lf 3408241) (lf 134148203937828) (lf 14295474325)) (node (lf 64324987297813) (lf 100066027552796) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327403610133) (lf 981890280205271104) (lf 64327403610133) (lf 64327403610133)) (node (lf 16846332147) (lf 13556596744) (lf 16846332147) (lf 16846332147))) (node (node (lf 121508719763613) (lf 10940022812) (lf 114361557975096) (lf 121508719763613)) (node (lf 9224227824150620029082) (lf 105564391079976) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029675162) (lf 105015708942344) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727732084845) (lf 666609716570521612) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 13221666949) (lf 3490077) (lf 846758099712180244) (lf 13221666949)) (node (lf 127005875314855) (lf 14362632278) (lf 7305757431078695960632) (lf 127005875314855)) (node (lf 1035945575395639430) (lf 1080958476622889004) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443613413) (lf 16376127604) (lf 16443613413) (lf 16443613413))) (node (node (lf 11745222791) (lf 3244363) (lf 891810587452260388) (lf 11745222791)) (node (lf 129754989961386) (lf 105562780467216) (lf 1044943972181147718) (lf 129754989961386)) (node (lf 7583965201) (lf 1008926169741606964) (lf 7583965201) (lf 7583965201)) (node (lf 130307833233580) (lf 1098955282677071880) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 14429905047) (lf 3473785) (lf 134151559610406) (lf 14429905047)) (node (lf 135802102669491) (lf 119857237147676) (lf 135802102669491) (lf 135802102669491)) (node (lf 990909030104334484) (lf 14228062292) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 66528306044981) (lf 1062947375842476040) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 221199) (lf 981877088682983464) (lf 111063828348996) (lf 221199)) (node (lf 68723839311925) (lf 954855488033030184) (lf 68723839311925) (lf 68723839311925)) (node (lf 105181121531399715726983196) (lf 129755190755336) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 1007711) (lf 93467883945996) (lf 1007711) (lf 1007711)))) (node (node (node (lf 2751602697) (lf 3506473) (lf 7748569341049868779540) (lf 2751602697)) (node (lf 31338833158153) (lf 1008923977362178134) (lf 8707908139066776682552) (lf 31338833158153)) (node (lf 5973254153) (lf 864786794288775214) (lf 5973254153) (lf 5973254153)) (node (lf 15503777959) (lf 936856481008582724) (lf 15503777959) (lf 15503777959))) (node (node (lf 114358941237388) (lf 3359063) (lf 1098979471933243428) (lf 114358941237388)) (node (lf 1466419) (lf 981863891926204432) (lf 8707854109065387671632) (lf 1466419)) (node (lf 102157552558725185994768402) (lf 100063880609846) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16040911023) (lf 91262015537160) (lf 16040911023) (lf 16040911023))) (node (node (lf 10537361547) (lf 3506559) (lf 8707854085975643488294) (lf 10537361547)) (node (lf 66524279136297) (lf 774711498374479912) (lf 66524279136297) (lf 66524279136297)) (node (lf 1108007568553951382) (lf 1015928) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121147447) (lf 1098981670956531720) (lf 8121147447) (lf 8121147447))) (node (node (lf 1564823) (lf 94568939716652) (lf 120959835799626) (lf 1564823)) (node (lf 103916332482716) (lf 864785690750517292) (lf 103916332482716) (lf 103916332482716)) (node (lf 1827035) (lf 909808494965243924) (lf 1827035) (lf 1827035)) (node (lf 9445859000902036996286) (lf 828739303156154380) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 7453250302387237781643) (lf 3326259) (lf 828753594659684388) (lf 7453250302387237781643)) (node (lf 90068884478223274941366282) (lf 8264843985735028801552) (lf 1044938474623008828) (lf 90068884478223274941366282)) (node (lf 129206509461643) (lf 963870381587218484) (lf 129206509461643) (lf 129206509461643)) (node (lf 1925227) (lf 945866978798223434) (lf 1925227) (lf 1925227))) (node (node (lf 14161240211) (lf 3473761) (lf 1062957271447273508) (lf 14161240211)) (node (lf 64325255864371) (lf 783712100559470620) (lf 64325255864371) (lf 64325255864371)) (node (lf 1744981) (lf 117660629778496) (lf 1744981) (lf 1744981)) (node (lf 141303419347153) (lf 11140382728) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 85835946946058649289785356) (lf 864780748316999696) (lf 936842186887659562) (lf 85835946946058649289785356)) (node (lf 67623924949035) (lf 864783491727261736) (lf 67623924949035) (lf 67623924949035)) (node (lf 67626206978123) (lf 1008923972597448790) (lf 67626206978123) (lf 67626206978123)) (node (lf 113643749955258445950943320) (lf 114355115524104) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1581217) (lf 864791194952532022) (lf 127558113624156) (lf 1581217)) (node (lf 106115557171361) (lf 7822257251347178405932) (lf 106115557171361) (lf 106115557171361)) (node (lf 876645) (lf 115455096930340) (lf 876645) (lf 876645)) (node (lf 3162371) (lf 846758097832935444) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 90119) (lf 3285391) (lf 81369766330388) (lf 90119)) (node (lf 1335331) (lf 1008906383028650038) (lf 134156257230956) (lf 1335331)) (node (lf 1153027620231119008) (lf 8855301941074556616748) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1892581) (lf 12819185706) (lf 1892581) (lf 1892581))) (node (node (lf 24740957921293) (lf 3506487) (lf 1044926379994693668) (lf 24740957921293)) (node (lf 129204361732267) (lf 92368640737296) (lf 9003002003250161090620) (lf 129204361732267)) (node (lf 1695823) (lf 954865381221548084) (lf 1695823) (lf 1695823)) (node (lf 16040960235) (lf 945870277333106768) (lf 16040960235) (lf 16040960235))) (node (node (lf 29139004465157) (lf 3228003) (lf 1062958370958917668) (lf 29139004465157)) (node (lf 64324987412517) (lf 819740897712701468) (lf 64324987412517) (lf 64324987412517)) (node (lf 51132995625029) (lf 12885917760) (lf 51132995625029) (lf 51132995625029)) (node (lf 1153054011731837136) (lf 11408850952) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 86322065875085) (lf 981874338628845584) (lf 108863597101106) (lf 86322065875085)) (node (lf 103916399648923) (lf 1008898681950601256) (lf 103916399648923) (lf 103916399648923)) (node (lf 138003542139091) (lf 123153624793184) (lf 138003542139091) (lf 138003542139091)) (node (lf 113643749955257345633878072) (lf 1044950569250865160) (lf 113643749955257345633878072) (lf 113643749955257345633878072)))) (node (node (node (lf 1409359877) (lf 3457297) (lf 134150351650836) (lf 1409359877)) (node (lf 56628003282983) (lf 13087801408) (lf 8560181060790966075442) (lf 56628003282983)) (node (lf 1630279) (lf 7896161321232462676012) (lf 1630279) (lf 1630279)) (node (lf 7047258181) (lf 13959422032) (lf 7047258181) (lf 7047258181))) (node (node (lf 1171471) (lf 3178821) (lf 13556596772) (lf 1171471)) (node (lf 59927477723179) (lf 9664102416) (lf 1062957271447437380) (lf 59927477723179)) (node (lf 8781650092566125265038) (lf 954876376337989684) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13429788193594314408036) (lf 1044956066809110620) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 3691175955) (lf 3539313) (lf 8707628905994274553894) (lf 3691175955)) (node (lf 31339772698647) (lf 837755300651417628) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510330785989) (lf 116562057658446) (lf 121510330785989) (lf 121510330785989)) (node (lf 16846315731) (lf 15570108424) (lf 16846315731) (lf 16846315731))) (node (node (lf 6936696433977169445004) (lf 89620667662364) (lf 107764756545596) (lf 6936696433977169445004)) (node (lf 35738222026797) (lf 113260972589096) (lf 35738222026797) (lf 35738222026797)) (node (lf 68725987057755) (lf 108858027065352) (lf 68725987057755) (lf 68725987057755)) (node (lf 68726792364093) (lf 9395535884) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 4764803079) (lf 3178789) (lf 8117450179329202356244) (lf 4764803079)) (node (lf 6715398561535624495238) (lf 1335416) (lf 9002857885863061717048) (lf 6715398561535624495238)) (node (lf 4765294601) (lf 927837185984856110) (lf 4765294601) (lf 4765294601)) (node (lf 7986798663) (lf 1044936275599810616) (lf 7986798663) (lf 7986798663))) (node (node (lf 9346855575561) (lf 3408207) (lf 1044932977064558628) (lf 9346855575561)) (node (lf 11142328850567594852366) (lf 116557896908816) (lf 9003056051943247773766) (lf 11142328850567594852366)) (node (lf 132506252353681) (lf 864791192066850870) (lf 132506252353681) (lf 132506252353681)) (node (lf 7584211023) (lf 801722100888010760) (lf 7584211023) (lf 7584211023))) (node (node (lf 101165808402580) (lf 3375485) (lf 8560118003799113007142) (lf 101165808402580)) (node (lf 135801968320663) (lf 8265069172313467502620) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106587207) (lf 14362280022) (lf 48934106587207) (lf 48934106587207)) (node (lf 112434528969722038816768052) (lf 101160975794184) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 86441664369572614215221262) (lf 94568939159596) (lf 127556503011396) (lf 86441664369572614215221262)) (node (lf 68723570810925) (lf 981877086065737768) (lf 68723570810925) (lf 68723570810925)) (node (lf 123160135155924) (lf 12818939916) (lf 123160135155924) (lf 123160135155924)) (node (lf 2105595) (lf 101164465455116) (lf 2105595) (lf 2105595)))) (node (node (node (lf 2885902347) (lf 3309867) (lf 945837291514511380) (lf 2885902347)) (node (lf 10920940896786378440712) (lf 119857707188314) (lf 8560172059089269456956) (lf 10920940896786378440712)) (node (lf 7047159817) (lf 11677958190) (lf 7047159817) (lf 7047159817)) (node (lf 66528037642281) (lf 1062957271447494724) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 3422724115) (lf 3391835) (lf 103359999082532) (lf 3422724115)) (node (lf 92487031319405306755432466) (lf 8043537106642709839900) (lf 9003002015344788996178) (lf 92487031319405306755432466)) (node (lf 133605092925651) (lf 113262180548666) (lf 133605092925651) (lf 133605092925651)) (node (lf 62129722695761) (lf 103358119837704) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12550627467) (lf 10939293748) (lf 108863060230186) (lf 12550627467)) (node (lf 11511308765289750364200) (lf 7600833269868454576168) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 66526426882133) (lf 1008919574282502222) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577880247) (lf 1062957271447273480) (lf 16577880247) (lf 16577880247))) (node (node (lf 2214830097) (lf 105564055535668) (lf 120960238452816) (lf 2214830097)) (node (lf 516143) (lf 1008900880973856812) (lf 516143) (lf 516143)) (node (lf 106390194929471084095537232) (lf 990873288258060308) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 8658067521) (lf 9002857861673805905932) (lf 8658067521) (lf 8658067521))))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 8707610881700160389140) (lf 1138821)) (node (lf 417827) (lf 864793393975787578) (lf 828760193877082162) (lf 417827)) (node (lf 680003) (lf 116559775957036) (lf 680003) (lf 680003)) (node (lf 1876131) (lf 12819251250) (lf 1876131) (lf 1876131))) (node (node (lf 95117487743115) (lf 3391803) (lf 828755793682972708) (lf 95117487743115)) (node (lf 102816082649227) (lf 8855193839290336739344) (lf 891820484265033796) (lf 102816082649227)) (node (lf 114912858300615) (lf 12885426228) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040943819) (lf 1044949469739343952) (lf 16040943819) (lf 16040943819))) (node (node (lf 10182981059645553156114) (lf 3211625) (lf 114355115524132) (lf 10182981059645553156114)) (node (lf 64325524332597) (lf 927827290380206108) (lf 64325524332597) (lf 64325524332597)) (node (lf 46734814781461) (lf 954868682172563520) (lf 46734814781461) (lf 46734814781461)) (node (lf 7852679251) (lf 1062942977795899400) (lf 7852679251) (lf 7852679251))) (node (node (lf 121506572230797) (lf 89619862355984) (lf 120958225186866) (lf 121506572230797)) (node (lf 138001394393243) (lf 100066832859176) (lf 138001394393243) (lf 138001394393243)) (node (lf 138003542139035) (lf 81370235961352) (lf 138003542139035) (lf 138003542139035)) (node (lf 8255135803) (lf 134148203937800) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 2483134469) (lf 3227925) (lf 7453286327881157722132) (lf 2483134469)) (node (lf 88858040197222780681601030) (lf 1008911880586788928) (lf 990889780731117618) (lf 88858040197222780681601030)) (node (lf 56630687883271) (lf 8265105209906579554348) (lf 56630687883271) (lf 56630687883271)) (node (lf 7315693605) (lf 778328) (lf 7315693605) (lf 7315693605))) (node (node (lf 5301985295) (lf 3293509) (lf 14764703780) (lf 5301985295)) (node (lf 59926403915789) (lf 1008885487811067920) (lf 9003074065242245660740) (lf 59926403915789)) (node (lf 7583965263) (lf 113258019799092) (lf 7583965263) (lf 7583965263)) (node (lf 13429788193594314358828) (lf 76968229961736) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 1237127) (lf 3309941) (lf 107763280150566) (lf 1237127)) (node (lf 65424633258023) (lf 8043645193033766928412) (lf 65424633258023) (lf 65424633258023)) (node (lf 117112149942421) (lf 131955220676686) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007157) (lf 846774590507466760) (lf 2007157) (lf 2007157))) (node (node (lf 8117414155484147122316) (lf 837761900606865448) (lf 115461338054716) (lf 8117414155484147122316)) (node (lf 33539064504349) (lf 123156577386536) (lf 33539064504349) (lf 33539064504349)) (node (lf 68725718605853) (lf 115461539381256) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672121417788) (lf 891789696731217932) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 11208351879) (lf 3309861) (lf 891794095985967124) (lf 11208351879)) (node (lf 8486322024707295297670) (lf 1015875) (lf 8560172056890246201400) (lf 8486322024707295297670)) (node (lf 7047159879) (lf 8264961095818015064110) (lf 7047159879) (lf 7047159879)) (node (lf 16577798375) (lf 103360469073980) (lf 16577798375) (lf 16577798375))) (node (node (lf 10035389081661512728588) (lf 3539279) (lf 882806686598234148) (lf 10035389081661512728588)) (node (lf 131403384971407) (lf 131951059927056) (lf 945870276863344720) (lf 131403384971407)) (node (lf 1080987069898670224) (lf 123157516910646) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16175194347) (lf 891794094777597960) (lf 16175194347) (lf 16175194347))) (node (node (lf 1269787) (lf 3473789) (lf 882796792335859750) (lf 1269787)) (node (lf 9076653868811560468630) (lf 954848891231698972) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038939215052822) (lf 14630715482) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16443654356) (lf 891816085010481160) (lf 16443654356) (lf 16443654356))) (node (node (lf 1564833) (lf 11543085091) (lf 115462009143366) (lf 1564833)) (node (lf 106115557187741) (lf 1080956277599633448) (lf 106115557187741) (lf 106115557187741)) (node (lf 123160135106716) (lf 945832893937762316) (lf 123160135106716) (lf 123160135106716)) (node (lf 2056439) (lf 114358605185036) (lf 2056439) (lf 2056439)))) (node (node (node (lf 11476770955) (lf 3457327) (lf 1098959680724205588) (lf 11476770955)) (node (lf 127555698237606) (lf 131952335093872) (lf 8560181066288524214332) (lf 127555698237606)) (node (lf 50033081278475) (lf 1080959576134516782) (lf 50033081278475) (lf 50033081278475)) (node (lf 132506789404841) (lf 108864469663814) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10134659219) (lf 3277149) (lf 891820483057057828) (lf 10134659219)) (node (lf 837769598262853778) (lf 774704901304713244) (lf 1062977062656868440) (lf 837769598262853778)) (node (lf 133605361377491) (lf 12483264570) (lf 133605361377491) (lf 133605361377491)) (node (lf 13577380161132323209296) (lf 114354578292744) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1286173) (lf 123156241842243) (lf 120957688315946) (lf 1286173)) (node (lf 12953526441) (lf 8855211866882985787432) (lf 12953526441) (lf 12953526441)) (node (lf 6510288981) (lf 8855419056655101018196) (lf 6510288981) (lf 6510288981)) (node (lf 1112522164304265398) (lf 945864778902454280) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 6509830161) (lf 113254932701236) (lf 14093582418) (lf 6509830161)) (node (lf 1564847) (lf 100067101294636) (lf 1564847) (lf 1564847)) (node (lf 141302345474257) (lf 1564708) (lf 141302345474257) (lf 141302345474257)) (node (lf 8657969249) (lf 1062926485121859596) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 1204359) (lf 3293449) (lf 103364025614356) (lf 1204359)) (node (lf 29140078370853) (lf 981886984287633466) (lf 846774592386596914) (lf 29140078370853)) (node (lf 1728707) (lf 131952938975276) (lf 1728707) (lf 1728707)) (node (lf 1990891) (lf 12819333180) (lf 1990891) (lf 1990891))) (node (node (lf 95118293082253) (lf 3350935) (lf 909820588183601188) (lf 95118293082253)) (node (lf 8633859947400709554314) (lf 7084324422609508073488) (lf 936856480538820676) (lf 8633859947400709554314)) (node (lf 114912858267791) (lf 13825065012) (lf 114912858267791) (lf 114912858267791)) (node (lf 15772246187) (lf 990907373118521426) (lf 15772246187) (lf 15772246187))) (node (node (lf 10537312403) (lf 3342701) (lf 120952453791780) (lf 10537312403)) (node (lf 33538661720085) (lf 1080949679992504348) (lf 33538661720085) (lf 33538661720085)) (node (lf 51133264076821) (lf 963875881427320896) (lf 51133264076821) (lf 51133264076821)) (node (lf 7718199347) (lf 12616957960) (lf 7718199347) (lf 7718199347))) (node (node (lf 121506840682645) (lf 819744752848519196) (lf 107764488110136) (lf 121506840682645)) (node (lf 138001260044443) (lf 7084387486198430908456) (lf 138001260044443) (lf 138001260044443)) (node (lf 138003407790235) (lf 1564680) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846250171) (lf 1099008059235991560) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 4630814725) (lf 3375389) (lf 9002812830075578630164) (lf 4630814725)) (node (lf 96218610196615) (lf 13825761358) (lf 9003056040948131495986) (lf 96218610196615)) (node (lf 1035945575865442498) (lf 981879285088993324) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15906709733) (lf 15570821224) (lf 15906709733) (lf 15906709733))) (node (node (lf 13892722831) (lf 3457353) (lf 828760191729549348) (lf 13892722831)) (node (lf 130303739125901) (lf 819734305072136208) (lf 945864779305205830) (lf 130303739125901)) (node (lf 62127843434513) (lf 981902372551442484) (lf 62127843434513) (lf 62127843434513)) (node (lf 1080994218402152620) (lf 990868890009567240) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 14429642899) (lf 3408249) (lf 120957419880486) (lf 14429642899)) (node (lf 93696104730989123407757334) (lf 113260167282716) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134705007206549) (lf 119860995244116) (lf 134705007206549) (lf 134705007206549)) (node (lf 68727597867109) (lf 97862440861704) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 270351) (lf 11274838056) (lf 129754989428796) (lf 270351)) (node (lf 68723570860061) (lf 8265069178910537269288) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725718556701) (lf 120952655151112) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056863) (lf 1098955282677268492) (lf 1056863) (lf 1056863)))) (node (node (node (lf 13356032135) (lf 3326247) (lf 909808494495481876) (lf 13356032135)) (node (lf 57727112241189) (lf 113260637421646) (lf 1062950674377670712) (lf 57727112241189)) (node (lf 7047094341) (lf 105564793733166) (lf 7047094341) (lf 7047094341)) (node (lf 16040911015) (lf 1098983325056270396) (lf 16040911015) (lf 16040911015))) (node (node (lf 114909770817677) (lf 3277139) (lf 990893079265738788) (lf 114909770817677)) (node (lf 1071961176664260750) (lf 954842293893496848) (lf 1044949469739286608) (lf 1071961176664260750)) (node (lf 50033618231379) (lf 963870383869182006) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040943823) (lf 1044916484389896200) (lf 16040943823) (lf 16040943823))) (node (node (lf 3959644179) (lf 3383707) (lf 936839987864404006) (lf 3959644179)) (node (lf 66524279136309) (lf 1008892086760243228) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804116066455) (lf 15033401440) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023543) (lf 990895278289027080) (lf 2023543) (lf 2023543))) (node (node (lf 1564827) (lf 963864889196724268) (lf 129755660517446) (lf 1564827)) (node (lf 105565801365676) (lf 8264925065921484406828) (lf 105565801365676) (lf 105565801365676)) (node (lf 778327) (lf 9932890132) (lf 778327) (lf 778327)) (node (lf 2023615) (lf 129751768203276) (lf 2023615) (lf 2023615)))) (node (node (node (lf 11476885643) (lf 3227955) (lf 765703198936973348) (lf 11476885643)) (node (lf 32438747488267) (lf 6862891436130552741904) (lf 945859281747066940) (lf 32438747488267)) (node (lf 12175328519691862294538) (lf 12214255668) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 128108541542568) (lf 1044943972181205062) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 12013723795) (lf 3375457) (lf 107758045659172) (lf 12013723795)) (node (lf 8929061901273685835922) (lf 8043555121041219354652) (lf 9003074085033454960744) (lf 8929061901273685835922)) (node (lf 8929188018558074372242) (lf 102262903865402) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507192074449) (lf 127550328438792) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 51129237020685) (lf 89619861766160) (lf 9002839863767970807850) (lf 51129237020685)) (node (lf 33539064422427) (lf 95668786282536) (lf 33539064422427) (lf 33539064422427)) (node (lf 12691900407449987498068) (lf 981902374564741206) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 66528306077753) (lf 1062958370958917640) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12953329821) (lf 123156241842228) (lf 15570108504) (lf 12953329821)) (node (lf 96718788228421268288241696) (lf 819749698503360556) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1153045214564941984) (lf 107758515421220) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17248952513) (lf 9932406804) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 1335443) (lf 3326221) (lf 9932832788) (lf 1335443)) (node (lf 88255274414891845003001860) (lf 102265521143866) (lf 7305793456577180106802) (lf 88255274414891845003001860)) (node (lf 125358554259650) (lf 8043708252224643252268) (lf 125358554259650) (lf 125358554259650)) (node (lf 8929278100447367282850) (lf 13289119814) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 774698310208405636) (lf 3473729) (lf 12348489764) (lf 774698310208405636)) (node (lf 33538124898341) (lf 95667175669776) (lf 8117513256112264724548) (lf 33538124898341)) (node (lf 131405532684431) (lf 15033172020) (lf 131405532684431) (lf 131405532684431)) (node (lf 68726792478765) (lf 127556167467096) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 14295408773) (lf 3441009) (lf 1098999263142838308) (lf 14295408773)) (node (lf 93091568025198314593337380) (lf 819740902410338332) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327672045637) (lf 8855446067257749012544) (lf 64327672045637) (lf 64327672045637)) (node (lf 16443662547) (lf 13959299080) (lf 16443662547) (lf 16443662547))) (node (node (lf 103914386137229) (lf 927831143905607708) (lf 12348751928) (lf 103914386137229)) (node (lf 9224227824150619963546) (lf 7822284270745919422504) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956933029609626) (lf 105015977410568) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727732019293) (lf 8559955859918876213260) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 107762072780933) (lf 3522845) (lf 9002857866071852417044) (lf 107762072780933)) (node (lf 127004935774343) (lf 14362894422) (lf 7674692312553558081592) (lf 127004935774343)) (node (lf 8486466157489704943750) (lf 94566322470956) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906676933) (lf 16375513183) (lf 15906676933) (lf 15906676933))) (node (node (lf 13892706439) (lf 3260747) (lf 909824986230177828) (lf 13892706439)) (node (lf 129753983303820) (lf 8265006115321614434320) (lf 1062958370959065158) (lf 129753983303820)) (node (lf 62128917192721) (lf 123153624596532) (lf 62128917192721) (lf 62128917192721)) (node (lf 131957302001836) (lf 81366276538376) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 12416376981) (lf 3506553) (lf 6936777503711955402790) (lf 12416376981)) (node (lf 101717107859607) (lf 123155772080156) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098999269653364884) (lf 14228095060) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 66528305913909) (lf 1098976173398310920) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 778267) (lf 1008898686447255592) (lf 114362363281476) (lf 778267)) (node (lf 35738221912093) (lf 954855488301465640) (lf 35738221912093) (lf 35738221912093)) (node (lf 123709890978005) (lf 129749620613128) (lf 123709890978005) (lf 123709890978005)) (node (lf 974959) (lf 6936741460621285212172) (lf 974959) (lf 974959)))) (node (node (node (lf 9740061023700435124228) (lf 3522857) (lf 936830092259754004) (lf 9740061023700435124228)) (node (lf 57728185999397) (lf 1080981569252753494) (lf 9003074058645175894072) (lf 57728185999397)) (node (lf 7046995977) (lf 116559910174766) (lf 7046995977) (lf 7046995977)) (node (lf 1908841) (lf 945863680263340100) (lf 1908841) (lf 1908841))) (node (node (lf 936836693155233932) (lf 3424599) (lf 882808885621522468) (lf 936836693155233932)) (node (lf 32439284441139) (lf 6346436651858344083484) (lf 9003002014245277368400) (lf 32439284441139)) (node (lf 102158438002440724053245970) (lf 105565599039546) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16040714415) (lf 93461307228168) (lf 16040714415) (lf 16040714415))) (node (node (lf 12550643867) (lf 3539327) (lf 9003074048749571244070) (lf 12550643867)) (node (lf 35737953542185) (lf 6715389554328785485864) (lf 35737953542185) (lf 35737953542185)) (node (lf 1108007568553853078) (lf 8043735292514105196622) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 7986798679) (lf 891820483057057800) (lf 7986798679) (lf 7986798679))) (node (node (lf 1826967) (lf 107213927415852) (lf 127556905664586) (lf 1826967)) (node (lf 105565801250972) (lf 11543150636) (lf 105565801250972) (lf 105565801250972)) (node (lf 1827031) (lf 936830092729516052) (lf 1827031) (lf 1827031)) (node (lf 2105473) (lf 9002839847275296391180) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1155085) (lf 3375413) (lf 846767993437601828) (lf 1155085)) (node (lf 90068884532266470469812234) (lf 702640715028725776) (lf 1062952873400926268) (lf 90068884532266470469812234)) (node (lf 1053962173398212802) (lf 1008906378532012084) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7449976939) (lf 111057050468426) (lf 7449976939) (lf 7449976939))) (node (node (lf 14161436819) (lf 3490145) (lf 1098986069003108388) (lf 14161436819)) (node (lf 33538661834789) (lf 95667980976156) (lf 33538661834789) (lf 33538661834789)) (node (lf 51133264076883) (lf 119859653066816) (lf 51133264076883) (lf 51133264076883)) (node (lf 141303419314385) (lf 846767993437601800) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 85837127663781805736280084) (lf 10939924496) (lf 9003074050948594499626) (lf 85837127663781805736280084)) (node (lf 94905178124558541550665770) (lf 11274715176) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 51133398212635) (lf 117656066654294) (lf 51133398212635) (lf 51133398212635)) (node (lf 113643749955258445950943288) (lf 990906273405468680) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1843361) (lf 12215148598) (lf 129757136912476) (lf 1843361)) (node (lf 141300197728441) (lf 837764097012875308) (lf 141300197728441) (lf 141300197728441)) (node (lf 942181) (lf 6376063012) (lf 942181) (lf 942181)) (node (lf 3187075) (lf 882786895388770324) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 155659) (lf 3293443) (lf 1044916484390027284) (lf 155659)) (node (lf 303139) (lf 1080963977066709046) (lf 6936804531906789441586) (lf 303139)) (node (lf 565315) (lf 864785694508711980) (lf 565315) (lf 565315)) (node (lf 1925349) (lf 11409285162) (lf 1925349) (lf 1925349))) (node (node (lf 9887652990688889487364) (lf 3522871) (lf 1062940778772611108) (lf 9887652990688889487364)) (node (lf 102815948431499) (lf 7600815242275805528080) (lf 9003056046445689634876) (lf 102815948431499)) (node (lf 44535523139655) (lf 963872580610506804) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846266603) (lf 114362027802704) (lf 16846266603) (lf 16846266603))) (node (node (lf 46732801187861) (lf 3260771) (lf 1098987168514752548) (lf 46732801187861)) (node (lf 64324987412501) (lf 837755296490618908) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327672045651) (lf 927847084676726848) (lf 64327672045651) (lf 64327672045651)) (node (lf 1153054011731804368) (lf 801734195516096520) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 103914386186389) (lf 1008895936393117712) (lf 114361155321906) (lf 103914386186389)) (node (lf 138001394393267) (lf 1080956277062271016) (lf 138001394393267) (lf 138001394393267)) (node (lf 121510733439131) (lf 76972189384712) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056315) (lf 120952453791752) (lf 2056315) (lf 2056315)))) (node (node (node (lf 2483101701) (lf 3490065) (lf 6936777493816350752788) (lf 2483101701)) (node (lf 56627600613383) (lf 927847087293972544) (lf 9002902918560800620594) (lf 56627600613383)) (node (lf 5839118407) (lf 8265096202707324796972) (lf 5839118407) (lf 5839118407)) (node (lf 7047258149) (lf 14094426194) (lf 7047258149) (lf 7047258149))) (node (node (lf 3154255887) (lf 3195205) (lf 13959299108) (lf 3154255887)) (node (lf 59926403964941) (lf 927820693310439440) (lf 1098986069003272260) (lf 59926403964941)) (node (lf 8781650092016033906830) (lf 963883575726948404) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13429734148749317144620) (lf 1062970465587028060) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 5838659591) (lf 3424627) (lf 97867675353126) (lf 5838659591)) (node (lf 65424767508519) (lf 837755300919853084) (lf 65424767508519) (lf 65424767508519)) (node (lf 134705007206611) (lf 117661569302606) (lf 134705007206611) (lf 134705007206611)) (node (lf 16846315699) (lf 15838576648) (lf 16846315699) (lf 16846315699))) (node (node (lf 8117288054694580748428) (lf 774711505823563816) (lf 108864268189756) (lf 8117288054694580748428)) (node (lf 35738222026781) (lf 116559507521576) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332555816989) (lf 111057050353672) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672658419804) (lf 801717702841630732) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 2617434119) (lf 3195173) (lf 8560172037099036901396) (lf 2617434119)) (node (lf 8486322024707362447522) (lf 1597560) (lf 7305793459875714990136) (lf 8486322024707362447522)) (node (lf 5973352519) (lf 963865983540690990) (lf 5973352519) (lf 5973352519)) (node (lf 7986798631) (lf 882808887433527356) (lf 7986798631) (lf 7986798631))) (node (node (lf 18143082815497) (lf 3440975) (lf 1062947375842476068) (lf 18143082815497)) (node (lf 11142328850567594819598) (lf 117657408552976) (lf 936859779073704010) (lf 11142328850567594819598)) (node (lf 131956429430990) (lf 864791192335286326) (lf 131956429430990) (lf 131956429430990)) (node (lf 7584210991) (lf 828743699054886920) (lf 7584210991) (lf 7584210991))) (node (node (lf 12349259924) (lf 3391869) (lf 9002839861568947552294) (lf 12349259924)) (node (lf 7010591510958326464662) (lf 927827293198991388) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106587159) (lf 14362312790) (lf 48934106587159) (lf 48934106587159)) (node (lf 112434676543674628493180980) (lf 1044936275599491080) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1319067) (lf 819749701120606252) (lf 129755526299716) (lf 1319067)) (node (lf 68723570810909) (lf 8855446054063609479208) (lf 68723570810909) (lf 68723570810909)) (node (lf 1008927827197329564) (lf 9396019212) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2105591) (lf 103363488743436) (lf 2105591) (lf 2105591)))) (node (node (node (lf 5033517067) (lf 3326251) (lf 8117513229723985657876) (lf 5033517067)) (node (lf 128105521160359) (lf 1080987066810892384) (lf 9002893916859104002108) (lf 128105521160359)) (node (lf 12101532530699875680264) (lf 8855401021365870575662) (lf 12101532530699875680264) (lf 12101532530699875680264)) (node (lf 7584161833) (lf 1098986074036666436) (lf 7584161833) (lf 7584161833))) (node (node (lf 5570207763) (lf 3490139) (lf 990895278289027108) (lf 5570207763)) (node (lf 102816619585683) (lf 8264898035527627112476) (lf 1044956066809086040) (lf 102816619585683)) (node (lf 118211795902611) (lf 116560715481146) (lf 118211795902611) (lf 118211795902611)) (node (lf 13577380161132323242088) (lf 107756703219720) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 14698111115) (lf 102265520676922) (lf 111062083518506) (lf 14698111115)) (node (lf 106115288719529) (lf 7822194198753371848744) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510288983) (lf 113258020143182) (lf 6510288983) (lf 6510288983)) (node (lf 16577781975) (lf 1098986069003108360) (lf 16577781975) (lf 16577781975))) (node (node (lf 4362346525) (lf 1335348) (lf 127557308317776) (lf 4362346525)) (node (lf 1581247) (lf 1080958476085526572) (lf 1581247) (lf 1581247)) (node (lf 106390194929471084095537184) (lf 1044916484390510612) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8658034801) (lf 8560181039900245147660) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 1204357) (lf 3408135) (lf 93468420816916) (lf 1204357)) (node (lf 1368227) (lf 12483584058) (lf 8117396152626348228658) (lf 1368227)) (node (lf 1614019) (lf 117659287601196) (lf 1614019) (lf 1614019)) (node (lf 1925351) (lf 11946156082) (lf 1925351) (lf 1925351))) (node (node (lf 95118293049483) (lf 3440955) (lf 846770192460890148) (lf 95118293049483)) (node (lf 129205167022219) (lf 756683910288834576) (lf 8560181070686570725444) (lf 129205167022219)) (node (lf 131405666967755) (lf 954868679756480564) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040943787) (lf 1062963868517261392) (lf 16040943787) (lf 16040943787))) (node (node (lf 10182981059645083369476) (lf 3178861) (lf 990906273405468708) (lf 10182981059645083369476)) (node (lf 31339638464533) (lf 954848888547082268) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327135158293) (lf 954868682440998976) (lf 64327135158293) (lf 64327135158293)) (node (lf 7852679219) (lf 1098971775351734280) (lf 7852679219) (lf 7852679219))) (node (node (lf 121508719730843) (lf 756694358065217564) (lf 127555295051826) (lf 121508719730843)) (node (lf 102816351084699) (lf 7822239234749645635624) (lf 102816351084699) (lf 102816351084699)) (node (lf 138003407855819) (lf 12818087944) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846315739) (lf 1098999263142838280) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 4630618117) (lf 3277077) (lf 7674647256766074994708) (lf 4630618117)) (node (lf 88859811084653856798556166) (lf 1008911876090257472) (lf 1044932977064869938) (lf 88859811084653856798556166)) (node (lf 98531217821735768159698950) (lf 963864886311043116) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7852564549) (lf 14765514844) (lf 7852564549) (lf 7852564549))) (node (node (lf 9731956875) (lf 3342661) (lf 15570108452) (lf 9731956875)) (node (lf 59927477723149) (lf 79173159125008) (lf 936857580050448454) (lf 59927477723149)) (node (lf 5436465169) (lf 963886874261880884) (lf 5436465169) (lf 5436465169)) (node (lf 132507057873069) (lf 9395339272) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1499287) (lf 3342709) (lf 114360350015526) (lf 1499287)) (node (lf 65424633159703) (lf 8265006121918684200988) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704470319253) (lf 13825409102) (lf 134704470319253) (lf 134704470319253)) (node (lf 68727597867123) (lf 882803388063301640) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 8117414157133615890572) (lf 864783498371137576) (lf 12617187388) (lf 8117414157133615890572)) (node (lf 68723570860085) (lf 131952670539816) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725987057749) (lf 115455096930312) (lf 68725987057749) (lf 68725987057749)) (node (lf 1056891) (lf 936825693676011532) (lf 1056891) (lf 1056891)))) (node (node (node (lf 13355835527) (lf 3326245) (lf 8560181044298291658772) (lf 13355835527)) (node (lf 1384489) (lf 981897979403911246) (lf 9002893914660080746552) (lf 1384489)) (node (lf 5973270537) (lf 8855256906177794457646) (lf 5973270537) (lf 5973270537)) (node (lf 15638257863) (lf 990896933999181884) (lf 15638257863) (lf 15638257863))) (node (node (lf 10035389081661512728584) (lf 3162451) (lf 891813885987192868) (lf 10035389081661512728584)) (node (lf 131403384938639) (lf 9664659472) (lf 8117513262709334491216) (lf 131403384938639)) (node (lf 1080987069898670224) (lf 12214796342) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16175194343) (lf 909808493555515400) (lf 16175194343) (lf 16175194343))) (node (node (lf 1946378259) (lf 3506557) (lf 8707745999584586399782) (lf 1946378259)) (node (lf 1515577) (lf 8043744272225569259548) (lf 1515577) (lf 1515577)) (node (lf 135804116164807) (lf 14630748250) (lf 135804116164807) (lf 135804116164807)) (node (lf 134706416615636) (lf 909830483788398600) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1826977) (lf 11544059948) (lf 13288276038) (lf 1826977)) (node (lf 103916399599773) (lf 92367299215400) (lf 103916399599773) (lf 103916399599773)) (node (lf 1826911) (lf 76972190007308) (lf 1826911) (lf 1826911)) (node (lf 2056431) (lf 9395961868) (lf 2056431) (lf 2056431)))) (node (node (node (lf 13624254603) (lf 3506479) (lf 8707908119275567382548) (lf 13624254603)) (node (lf 15570763945) (lf 10939760760) (lf 936852082492309564) (lf 15570763945)) (node (lf 12175328519692063694914) (lf 95665834098734) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 132506789388457) (lf 108858027212870) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10403094675) (lf 3293533) (lf 909834881834975268) (lf 10403094675)) (node (lf 1089973376620322978) (lf 6862963500321660567580) (lf 1099005860212703320) (lf 1089973376620322978)) (node (lf 120410953375891) (lf 8043744288718243676218) (lf 120410953375891) (lf 120410953375891)) (node (lf 13577380161132188991568) (lf 115454224138248) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 51129237069845) (lf 734172510832263184) (lf 127554758180906) (lf 51129237069845)) (node (lf 105565532897448) (lf 774711502937882664) (lf 105565532897448) (lf 105565532897448)) (node (lf 66526963769429) (lf 1008922872817385556) (lf 66526963769429) (lf 66526963769429)) (node (lf 66528440295513) (lf 108857557303304) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 6510092321) (lf 117653515960355) (lf 127557442535506) (lf 6510092321)) (node (lf 1581121) (lf 7822239236948668891180) (lf 1581121) (lf 1581121)) (node (lf 123709890896033) (lf 778276) (lf 123709890896033) (lf 123709890896033)) (node (lf 8657969217) (lf 1098955282677694476) (lf 8657969217) (lf 8657969217))))) (node (node (node (node (lf 1335431) (lf 3178765) (lf 107762072190996) (lf 1335431)) (node (lf 88253503491431971867082756) (lf 1008908582051905594) (lf 8117414167024857743410) (lf 88253503491431971867082756)) (node (lf 1613893) (lf 11543707692) (lf 1613893) (lf 1613893)) (node (lf 1925283) (lf 12617244732) (lf 1925283) (lf 1925283))) (node (node (lf 95118293049477) (lf 3375425) (lf 936842186350477348) (lf 95118293049477)) (node (lf 8633913990596238000266) (lf 94567664025616) (lf 8560226106682844512324) (lf 8633913990596238000266)) (node (lf 131405532717255) (lf 14227767348) (lf 131405532717255) (lf 131405532717255)) (node (lf 9224444023324234301610) (lf 1044950569250971730) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 14295408787) (lf 3285391) (lf 127550328864804) (lf 14295408787)) (node (lf 64325524299813) (lf 85770228891676) (lf 64325524299813) (lf 64325524299813)) (node (lf 64327403610181) (lf 963875881695756352) (lf 64327403610181) (lf 64327403610181)) (node (lf 111830139851395719213236274) (lf 13153894408) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 103914654638221) (lf 837759151358033948) (lf 108863999754296) (lf 103914654638221)) (node (lf 7010609527555859234970) (lf 102265856147496) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9224371956933029675210) (lf 778248) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846119099) (lf 666609713080860684) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 10000375941) (lf 3391773) (lf 6936804515414115024916) (lf 10000375941)) (node (lf 127005338443943) (lf 14227767331) (lf 9003074055346641010738) (lf 127005338443943)) (node (lf 963883583311200390) (lf 1008900882584829996) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16443580645) (lf 15570108511) (lf 16443580645) (lf 16443580645))) (node (node (lf 11745222795) (lf 3490121) (lf 846774590507466788) (lf 11745222795)) (node (lf 130304812884109) (lf 7084387473004291375120) (lf 8560235114981610897478) (lf 130304812884109)) (node (lf 7584096337) (lf 1008923970718318644) (lf 7584096337) (lf 7584096337)) (node (lf 1080994218402152620) (lf 1044912086343319560) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 12282159239) (lf 3424633) (lf 127554489745446) (lf 12282159239)) (node (lf 101717107957927) (lf 116558702215196) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704470204565) (lf 123159530176596) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727597867093) (lf 990889780730806280) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 778273) (lf 927833893154439208) (lf 134153036005436) (lf 778273)) (node (lf 35738221977645) (lf 7896161319033439420456) (lf 35738221977645) (lf 35738221977645)) (node (lf 12839492374438441861204) (lf 127556167467016) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1007735) (lf 6272640659568023879692) (lf 1007735) (lf 1007735)))) (node (node (node (lf 891803995751956615) (lf 3424553) (lf 8707773011286746021908) (lf 891803995751956615)) (node (lf 31338833174537) (lf 1008922875703066708) (lf 1098979471933505592) (lf 31338833174537)) (node (lf 5436383241) (lf 7896071250339426730030) (lf 5436383241) (lf 5436383241)) (node (lf 16577781959) (lf 891820484734795844) (lf 16577781959) (lf 16577781959))) (node (node (lf 87970662170764) (lf 3293523) (lf 1044936275599491108) (lf 87970662170764)) (node (lf 1071961176664227982) (lf 954842294161932304) (lf 1062963868517204048) (lf 1071961176664227982)) (node (lf 63228026183699) (lf 1008906380142968886) (lf 63228026183699) (lf 63228026183699)) (node (lf 16040943791) (lf 1062930883167813640) (lf 16040943791) (lf 16040943791))) (node (node (lf 6107389979) (lf 3408255) (lf 8560226090190170095654) (lf 6107389979)) (node (lf 35737953558569) (lf 85770229448732) (lf 35737953558569) (lf 35737953558569)) (node (lf 1108007568553951430) (lf 16107110512) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121147495) (lf 1044938474622779400) (lf 8121147495) (lf 8121147495))) (node (node (lf 1826971) (lf 981879287706239020) (lf 134153707094086) (lf 1826971)) (node (lf 105565801365660) (lf 819749693805723692) (lf 105565801365660) (lf 105565801365660)) (node (lf 778319) (lf 801722103908155412) (lf 778319) (lf 778319)) (node (lf 1958111) (lf 134149814779916) (lf 1958111) (lf 1958111)))) (node (node (node (lf 13624369291) (lf 3277107) (lf 11140382756) (lf 13624369291)) (node (lf 58827831894059) (lf 7084252365015470014480) (lf 9002956967253887303740) (lf 58827831894059)) (node (lf 99740291233317385788735498) (lf 927841584031383604) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131957033582760) (lf 1062958370959122502) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 14161207443) (lf 3408225) (lf 990899676335603748) (lf 14161207443)) (node (lf 33538930286643) (lf 8264916049926136627228) (lf 33538930286643) (lf 33538930286643)) (node (lf 8929206032956583854226) (lf 113262583201856) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 141303419347177) (lf 129749620129800) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 51131384569877) (lf 819744752043212816) (lf 8707709972986590625834) (lf 51131384569877)) (node (lf 67624059232299) (lf 819747494782468136) (lf 67624059232299) (lf 67624059232299)) (node (lf 1794139) (lf 981902374833176662) (lf 1794139) (lf 1794139)) (node (lf 66528305946681) (lf 1098987168514752520) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 15100813469) (lf 10939760692) (lf 15838576728) (lf 15100813469)) (node (lf 11806492703664705601568) (lf 7084387488397454164012) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 9445746397716005126304) (lf 111057050353700) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 17248821441) (lf 801722100888141844) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 7158066364012550996100) (lf 3375377) (lf 120956211920916) (lf 7158066364012550996100)) (node (lf 88255274414894044026257412) (lf 12885426211) (lf 7674728338052042227762) (lf 88255274414894044026257412)) (node (lf 116561454579844) (lf 8265069181109560524844) (lf 116561454579844) (lf 116561454579844)) (node (lf 1876069) (lf 13288333382) (lf 1876069) (lf 1876069))) (node (node (lf 774704907479523466) (lf 3506497) (lf 12616957988) (lf 774704907479523466)) (node (lf 24741897609229) (lf 819734300642934800) (lf 9002956971651933814852) (lf 24741897609229)) (node (lf 8781650092566125297862) (lf 16107044916) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68727060930661) (lf 127550328922200) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 117108525670533) (lf 3457393) (lf 1099005860212703268) (lf 117108525670533)) (node (lf 93091568025198314593337364) (lf 7084387479601361141788) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 51132995510293) (lf 1008911877701107776) (lf 51132995510293) (lf 51132995510293)) (node (lf 16443662515) (lf 14093533192) (lf 16443662515) (lf 16443662515))) (node (node (lf 121506572181645) (lf 981874339434151964) (lf 127555697705016) (lf 121506572181645)) (node (lf 9224227823600260169882) (lf 8265006128515753967656) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956382669815962) (lf 107764957872136) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329366109) (lf 9002677717688710758412) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1105927) (lf 3359007) (lf 7305793440084505690132) (lf 1105927)) (node (lf 100617059360903) (lf 14631067738) (lf 846777890921480248) (lf 100617059360903)) (node (lf 5436399685) (lf 837765192095268910) (lf 5436399685) (lf 5436399685)) (node (lf 16443547845) (lf 882810542271004722) (lf 16443547845) (lf 16443547845))) (node (node (lf 13892968591) (lf 3293515) (lf 936846584397053988) (lf 13892968591)) (node (lf 1062952877763674252) (lf 864770301345923088) (lf 1098987168514900038) (lf 1062952877763674252)) (node (lf 132506252353743) (lf 105565330604086) (lf 132506252353743) (lf 132506252353743)) (node (lf 1957999) (lf 747678904554258440) (lf 1957999) (lf 1957999))) (node (node (lf 12416458901) (lf 3539321) (lf 8707664934791293583398) (lf 12416458901)) (node (lf 135802102669479) (lf 131951865233436) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098995421161226388) (lf 119861129461846) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 68727329300533) (lf 846777889042399240) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 188431) (lf 1080956280485314600) (lf 115461874925636) (lf 188431)) (node (lf 68723839311917) (lf 8265105207707556298792) (lf 68723839311917) (lf 68723839311917)) (node (lf 123709890977949) (lf 134153237331976) (lf 123709890977949) (lf 123709890977949)) (node (lf 909407) (lf 7674611223571009454092) (lf 909407) (lf 909407)))) (node (node (node (lf 1138699) (lf 3162411) (lf 8117504222524730900500) (lf 1138699)) (node (lf 57727112224777) (lf 117658683899990) (lf 7674728343549600366652) (lf 57727112224777)) (node (lf 7047159889) (lf 123156980039726) (lf 7047159889) (lf 7047159889)) (node (lf 7584161895) (lf 107758515585092) (lf 7584161895) (lf 7584161895))) (node (node (lf 114359947894926) (lf 3490135) (lf 891816085010481188) (lf 114359947894926)) (node (lf 32439150206995) (lf 756690502795198492) (lf 990907372917162066) (lf 32439150206995)) (node (lf 102158438020455122562727954) (lf 8265006138411358617658) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8855513644349823500462) (lf 294920) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14698127515) (lf 89619861889040) (lf 101166478721066) (lf 14698127515)) (node (lf 66524816023605) (lf 6862963506918730334248) (lf 66524816023605) (lf 66524816023605)) (node (lf 9076798001593970114710) (lf 954876379022393422) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986798647) (lf 936856480001851400) (lf 7986798647) (lf 7986798647))) (node (node (lf 1564815) (lf 94568939749420) (lf 129755928952906) (lf 1564815)) (node (lf 532543) (lf 927836086473228332) (lf 532543) (lf 532543)) (node (lf 1827023) (lf 945837291984273428) (lf 1827023) (lf 1827023)) (node (lf 8658067577) (lf 846753701665669132) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 15944059559947) (lf 3359031) (lf 891803990382395428) (lf 15944059559947)) (node (lf 90068884532267569981440010) (lf 6346436645261274316816) (lf 1098981670956761148) (lf 90068884532267569981440010)) (node (lf 981897982089117834) (lf 100063880069172) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7315742795) (lf 990902975072010314) (lf 7315742795) (lf 7315742795))) (node (node (lf 7748434236364146507923) (lf 3514795) (lf 909835981346619428) (lf 7748434236364146507923)) (node (lf 33538661834773) (lf 7600842270470639566876) (lf 33538661834773) (lf 33538661834773)) (node (lf 48933972369477) (lf 123158187999296) (lf 48933972369477) (lf 48933972369477)) (node (lf 9445818464107210014928) (lf 936839987327189000) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 85837127663781805736280076) (lf 927831143100301328) (lf 101167015591986) (lf 85837127663781805736280076)) (node (lf 94905178124558541550665754) (lf 927833887449972776) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104576584825608357357961242) (lf 1008926171352268890) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 113643749955258445950812216) (lf 1044949469739221000) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12953329809) (lf 927841589735833654) (lf 134155183489116) (lf 12953329809)) (node (lf 869299194305118368) (lf 105564659515436) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 942183) (lf 120952655151140) (lf 942183) (lf 942183)) (node (lf 3195139) (lf 891794094777729044) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 1098959680723779604) (lf 77978150488493595035746308)) (node (lf 319523) (lf 100066497855542) (lf 7231952437086679138354) (lf 319523)) (node (lf 581699) (lf 864785694777147436) (lf 581699) (lf 581699)) (node (lf 1990885) (lf 936842187357421610) (lf 1990885) (lf 1990885))) (node (node (lf 9887652997285959254020) (lf 3178809) (lf 1098969576328445988) (lf 9887652997285959254020)) (node (lf 129205167038635) (lf 7895963147455695224848) (lf 9003074060844199149628) (lf 129205167038635)) (node (lf 100949364644900102929465358) (lf 1008908577555300404) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906726091) (lf 114355585351760) (lf 15906726091) (lf 15906726091))) (node (node (lf 10182836931262867980292) (lf 3309923) (lf 111056580591652) (lf 10182836931262867980292)) (node (lf 33538930286629) (lf 864776894657495068) (lf 33538930286629) (lf 33538930286629)) (node (lf 51132995624981) (lf 7896161332227578953792) (lf 51132995624981) (lf 51132995624981)) (node (lf 1153054011597586640) (lf 891806189405683720) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 121506572230805) (lf 1080953530431176720) (lf 115460666966066) (lf 121506572230805)) (node (lf 103916399583387) (lf 92367298658344) (lf 103916399583387) (lf 103916399583387)) (node (lf 138003542139083) (lf 81368088477704) (lf 138003542139083) (lf 138003542139083)) (node (lf 8389615707) (lf 127550328864776) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 4630585349) (lf 3522833) (lf 7231925398996240449556) (lf 4630585349)) (node (lf 56628003266567) (lf 963875884313002048) (lf 936846584934170674) (lf 56628003266567)) (node (lf 6912925767) (lf 954857687056285740) (lf 6912925767) (lf 6912925767)) (node (lf 7852630117) (lf 14093639762) (lf 7852630117) (lf 7852630117))) (node (node (lf 5301739535) (lf 3227973) (lf 14093533220) (lf 5301739535)) (node (lf 33538124849165) (lf 954842291477315600) (lf 9003002007648207601732) (lf 33538124849165)) (node (lf 1712209) (lf 981897974504865844) (lf 1712209) (lf 1712209)) (node (lf 13429788193594314407980) (lf 1062977062656868447) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 5838921751) (lf 3178869) (lf 101166210285606) (lf 5838921751)) (node (lf 65424767508503) (lf 105563585773596) (lf 65424767508503) (lf 65424767508503)) (node (lf 121510330785941) (lf 119860592590926) (lf 121510330785941) (lf 121510330785941)) (node (lf 16309182643) (lf 16375513096) (lf 16309182643) (lf 16309182643))) (node (node (lf 8117414157133615939732) (lf 92369915904040) (lf 111063291478076) (lf 8117414157133615939732)) (node (lf 68723839311931) (lf 117659019165736) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725718605909) (lf 114362027737096) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792889672658419772) (lf 828739301008506892) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 4765048839) (lf 3227941) (lf 9002893894868871446548) (lf 4765048839)) (node (lf 8486285992611741450374) (lf 1015843) (lf 7748515317645549535288) (lf 8486285992611741450374)) (node (lf 7047094343) (lf 1008901980485484590) (lf 7047094343) (lf 7047094343)) (node (lf 6912794663) (lf 909830485197799484) (lf 6912794663) (lf 6912794663))) (node (node (lf 44531361882121) (lf 3457359) (lf 1098976173398310948) (lf 44531361882121)) (node (lf 96218744414351) (lf 119856431841296) (lf 990902974870650954) (lf 96218744414351)) (node (lf 123159329751184) (lf 116560447045686) (lf 123159329751184) (lf 123159329751184)) (node (lf 7449927727) (lf 846758097832804360) (lf 7449927727) (lf 7449927727))) (node (node (lf 12349341846) (lf 3416479) (lf 7231970444888118886438) (lf 12349341846)) (node (lf 9076653869361651925142) (lf 8265096193911231774748) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426915254343) (lf 123159932829786) (lf 65426915254343) (lf 65426915254343)) (node (lf 134706416615636) (lf 1098979471933243400) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1319063) (lf 837764099630121004) (lf 134153572876356) (lf 1319063)) (node (lf 68723570745373) (lf 1008898683561574440) (lf 68723570745373) (lf 68723570745373)) (node (lf 123160135155868) (lf 882782499154460684) (lf 123160135155868) (lf 123160135155868)) (node (lf 2105583) (lf 107761535320076) (lf 2105583) (lf 2105583)))) (node (node (node (lf 9597722763) (lf 3359023) (lf 1044916484390453268) (lf 9597722763)) (node (lf 12349415590) (lf 123156242038880) (lf 7674737350748855124028) (lf 12349415590)) (node (lf 12101532535098593296392) (lf 1008901982096457774) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 8121032745) (lf 936857586962661446) (lf 8121032745) (lf 8121032745))) (node (node (lf 5570256915) (lf 3178845) (lf 1062952873400696868) (lf 5570256915)) (node (lf 133603213631667) (lf 756690507358601244) (lf 1062970465587003480) (lf 133603213631667)) (node (lf 133605361361107) (lf 123157785346106) (lf 133605361361107) (lf 133605361361107)) (node (lf 13577312605488510992464) (lf 108856349065224) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14698373275) (lf 105564055560256) (lf 114360618450986) (lf 14698373275)) (node (lf 12953526455) (lf 7895981175048344272936) (lf 12953526455) (lf 12953526455)) (node (lf 66526963769431) (lf 8265105231896812109908) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577781943) (lf 909835981346619400) (lf 16577781943) (lf 16577781943))) (node (node (lf 6509830173) (lf 113254932578339) (lf 129756331606096) (lf 6509830173)) (node (lf 1564859) (lf 94566321913900) (lf 1564859) (lf 1564859)) (node (lf 106390194929471084095471648) (lf 1062930883168428052) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8658034785) (lf 990868890010189836) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 1335429) (lf 3457287) (lf 97866467393556) (lf 1335429)) (node (lf 1400995) (lf 927843788759089210) (lf 9002839868166017318962) (lf 1400995)) (node (lf 1630403) (lf 119858310889516) (lf 1630403) (lf 1630403)) (node (lf 1990887) (lf 12819300408) (lf 1990887) (lf 1990887))) (node (node (lf 86321394720901) (lf 3506491) (lf 882798990016725028) (lf 86321394720901)) (node (lf 6862972516324592599178) (lf 756683910557270032) (lf 8707755023276515573828) (lf 6862972516324592599178)) (node (lf 114912858300559) (lf 1008911876090232884) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846250187) (lf 115461539430482) (lf 16846250187) (lf 16846250187))) (node (node (lf 83418980840616371454885892) (lf 3244397) (lf 1044949469739221028) (lf 83418980840616371454885892)) (node (lf 64325255864357) (lf 963856087936040988) (lf 64325255864357) (lf 64325255864357)) (node (lf 51133264076869) (lf 8043744292016778559552) (lf 51133264076869) (lf 51133264076869)) (node (lf 7986896979) (lf 11945787400) (lf 7986896979) (lf 7986896979))) (node (node (lf 88521223348365) (lf 774708756574732316) (lf 134152364916786) (lf 88521223348365)) (node (lf 138001260109995) (lf 8264961092519480180776) (lf 138001260109995) (lf 138001260109995)) (node (lf 120410684874907) (lf 6375637000) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846315707) (lf 1062977062656868360) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 2483200005) (lf 3293461) (lf 801722103438393364) (lf 2483200005)) (node (lf 88859811120682653817520134) (lf 105564055994432) (lf 1098976173398622258) (lf 88859811120682653817520134)) (node (lf 127008023109831) (lf 963864886579478572) (lf 127008023109831) (lf 127008023109831)) (node (lf 7852564517) (lf 14764728412) (lf 7852564517) (lf 7852564517))) (node (node (lf 9731956871) (lf 3162439) (lf 15838576676) (lf 9731956871)) (node (lf 103915460059277) (lf 7084369458605781860368) (lf 8117504250012521594950) (lf 103915460059277)) (node (lf 62128917192783) (lf 1008922871206674484) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057823917) (lf 891789696731021320) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1761431) (lf 3252619) (lf 115459861659686) (lf 1761431)) (node (lf 93696104730989123407855654) (lf 864776898415689756) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134705007206597) (lf 13825441870) (lf 134705007206597) (lf 134705007206597)) (node (lf 66528306159669) (lf 891810587452260360) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 270363) (lf 11274616867) (lf 120958896275516) (lf 270363)) (node (lf 33539064438813) (lf 11275272232) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332555767837) (lf 6376062984) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056887) (lf 76971719819276) (lf 1056887) (lf 1056887)))) (node (node (node (lf 11208417415) (lf 3162407) (lf 8707754996888236507156) (lf 11208417415)) (node (lf 31338833174565) (lf 1008919577168183374) (lf 891813887195267128) (lf 31338833174565)) (node (lf 7047012361) (lf 102266258800686) (lf 7047012361) (lf 7047012361)) (node (lf 15638257831) (lf 990895278490615868) (lf 15638257831) (lf 15638257831))) (node (node (lf 10035389081661512712200) (lf 3195219) (lf 936849882931986468) (lf 10035389081661512712200)) (node (lf 855780147877691534) (lf 9664692240) (lf 9002956978249003581520) (lf 855780147877691534)) (node (lf 131956429430928) (lf 954863184614424630) (lf 131956429430928) (lf 131956429430928)) (node (lf 16175194319) (lf 81369766199304) (lf 16175194319) (lf 16175194319))) (node (node (lf 3959660571) (lf 3539325) (lf 891803991590617126) (lf 3959660571)) (node (lf 35737953558581) (lf 8265105201110486532124) (lf 35737953558581) (lf 35737953558581)) (node (lf 118211661586583) (lf 131956428636256) (lf 118211661586583) (lf 118211661586583)) (node (lf 134706416615636) (lf 936852081955274760) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1269911) (lf 11543273516) (lf 120959567364166) (lf 1269911)) (node (lf 106115557073053) (lf 783720896652492844) (lf 106115557073053) (lf 106115557073053)) (node (lf 794719) (lf 81370236092436) (lf 794719) (lf 794719)) (node (lf 2056383) (lf 120955675049996) (lf 2056383) (lf 2056383)))) (node (node (node (lf 11476787339) (lf 3522863) (lf 9003056024455457079316) (lf 11476787339)) (node (lf 1400875) (lf 6198808649475800924176) (lf 8117504244514963456060) (lf 1400875)) (node (lf 12175256455500754599946) (lf 837769590141796404) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 131957033582820) (lf 990900776048754758) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 12013707411) (lf 3342685) (lf 936856480001851428) (lf 12013707411)) (node (lf 1089971177395601554) (lf 7084324429206577840156) (lf 1099008059235991640) (lf 1089971177395601554)) (node (lf 8929206034056162730178) (lf 981886981401952314) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 132507192107241) (lf 5905874952) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 51129505521685) (lf 756694357259911184) (lf 129753781469226) (lf 51129505521685)) (node (lf 1531963) (lf 774711503206318120) (lf 1531963) (lf 1531963)) (node (lf 8120901717) (lf 116556555026516) (lf 8120901717) (lf 8120901717)) (node (lf 66528440295481) (lf 990900775847247880) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1319069) (lf 117653516083252) (lf 134154512400466) (lf 1319069)) (node (lf 11806208975238779568160) (lf 8264961094718503436332) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1153045214564942032) (lf 105015708942372) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 8657838145) (lf 9003056020057410568204) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 1204363) (lf 3244301) (lf 108861583835156) (lf 1204363)) (node (lf 88255274414894044227608610) (lf 1080966176089964602) (lf 8707709977384637136946) (lf 88255274414894044227608610)) (node (lf 11953940565910645915652) (lf 11543740460) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1990851) (lf 13154902084) (lf 1990851) (lf 1990851))) (node (node (lf 6346382602072256233604) (lf 3408193) (lf 1098971775351734308) (lf 6346382602072256233604)) (node (lf 8633913991695749628042) (lf 7600833256674315042832) (lf 9002947964452679057476) (lf 8633913991695749628042)) (node (lf 113813078204559) (lf 14362001460) (lf 113813078204559) (lf 113813078204559)) (node (lf 1941613) (lf 1062964968028889170) (lf 1941613) (lf 1941613))) (node (node (lf 10537312389) (lf 3375473) (lf 129749620555812) (lf 10537312389)) (node (lf 64325524299797) (lf 7084369465202851627036) (lf 64325524299797) (lf 64325524299797)) (node (lf 48933972254741) (lf 8265123235300205346880) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577896691) (lf 13288128520) (lf 16577896691) (lf 16577896691))) (node (node (lf 121506840682637) (lf 864780749122306076) (lf 111063023042616) (lf 121506840682637)) (node (lf 9224227824150620029098) (lf 8264979106917989695528) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8191345281055680184474) (lf 105015306240008) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1130536563082215610) (lf 81373255860236) (lf 1130536563082215610) (lf 1130536563082215610)))) (node (node (node (lf 13221601413) (lf 3473693) (lf 9002839851673342902292) (lf 13221601413)) (node (lf 100616656707719) (lf 14362001443) (lf 7231970454783723536440) (lf 100616656707719)) (node (lf 1035941177349128326) (lf 1008900882853265452) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15638241477) (lf 15839256684) (lf 15638241477) (lf 15638241477))) (node (node (lf 13892706443) (lf 3162443) (lf 882803388063301668) (lf 13892706443)) (node (lf 103365704237196) (lf 7822257235954015617040) (lf 990900775847395398) (lf 103365704237196)) (node (lf 6510223377) (lf 117656066375732) (lf 6510223377) (lf 6510223377)) (node (lf 131957302050988) (lf 1062926485121237000) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 14429642887) (lf 3449251) (lf 129753513033766) (lf 14429642887)) (node (lf 101717107957911) (lf 117658213859356) (lf 101717107957911) (lf 101717107957911)) (node (lf 1098999269653364932) (lf 131955623329876) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 68727597867061) (lf 1044932977064558600) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 221207) (lf 963862690173468712) (lf 108864805060676) (lf 221207)) (node (lf 35738221977629) (lf 8265096200508301541416) (lf 35738221977629) (lf 35738221977629)) (node (lf 12839366271999406669852) (lf 127550328922120) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1007727) (lf 9002758782482003574796) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1140924423) (lf 3457321) (lf 9002920916466635718676) (lf 1140924423)) (node (lf 57727112241161) (lf 1008923975214694486) (lf 9003002001051137835064) (lf 57727112241161)) (node (lf 7047159877) (lf 8855301942174068244526) (lf 7047159877) (lf 7047159877)) (node (lf 16577781927) (lf 909834883244310596) (lf 16577781927) (lf 16577781927))) (node (node (lf 936836693155233932) (lf 3342675) (lf 1062950674377408548) (lf 936836693155233932)) (node (lf 8781505959233624260750) (lf 981863891657768976) (lf 1098992666073038928) (lf 8781505959233624260750)) (node (lf 102158438020456222141603906) (lf 1008906380411404342) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16040911055) (lf 1098959680723648520) (lf 16040911055) (lf 16040911055))) (node (node (lf 10537361555) (lf 3473791) (lf 990883183661350950) (lf 10537361555)) (node (lf 66524816023607) (lf 6420241649148895789096) (lf 66524816023607) (lf 66524816023607)) (node (lf 999917328870719638) (lf 16107143280) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8121147479) (lf 1062952873400696840) (lf 8121147479) (lf 8121147479))) (node (node (lf 1237135) (lf 1008900885470511148) (lf 13556711498) (lf 1237135)) (node (lf 864795044787617948) (lf 837764092583641132) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1843423) (lf 882786897200971796) (lf 1843423) (lf 1843423)) (node (lf 1958079) (lf 9002812825677532119052) (lf 1958079) (lf 1958079)))) (node (node (node (lf 13624500363) (lf 3309875) (lf 801731996492808228) (lf 13624500363)) (node (lf 90068884532267570048622626) (lf 85771570872336) (lf 990895278289256508) (lf 90068884532267570048622626)) (node (lf 129207314800843) (lf 954863182198259764) (lf 129207314800843) (lf 129207314800843)) (node (lf 131957033566376) (lf 936859779543466058) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 12013756563) (lf 3440993) (lf 1044942872669356068) (lf 12013756563)) (node (lf 31339638579237) (lf 774704906136551452) (lf 31339638579237) (lf 31339638579237)) (node (lf 8929206034056095482002) (lf 116561118134336) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 132507057856721) (lf 134148203511816) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 51131384569869) (lf 837759150552727568) (lf 7453367404769078444074) (lf 51131384569869)) (node (lf 32439015923739) (lf 837761893560385576) (lf 32439015923739) (lf 32439015923739)) (node (lf 51133398278219) (lf 1008923972329013334) (lf 51133398278219) (lf 51133398278219)) (node (lf 66527500640313) (lf 111056580591624) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1319057) (lf 837769597188259894) (lf 16375513176) (lf 1319057)) (node (lf 11806492703664705568800) (lf 102266124582956) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1153045214564843680) (lf 114355585286180) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 141303352131776) (lf 828743699055018004) (lf 141303352131776) (lf 141303352131776))))) (node (node (node (node (lf 1089541) (lf 3408145) (lf 127553281785876) (lf 1089541)) (node (lf 1368103) (lf 12886237248) (lf 8117450195821876772914) (lf 1368103)) (node (lf 125357547602052) (lf 927836089292013612) (lf 125357547602052) (lf 125357547602052)) (node (lf 7315726437) (lf 13556768842) (lf 7315726437) (lf 7315726437))) (node (node (lf 774704907278172292) (lf 3522881) (lf 13153894436) (lf 774704907278172292)) (node (lf 59926403964965) (lf 837748699420852240) (lf 990899676335767620) (lf 59926403964965)) (node (lf 8191291231262545068174) (lf 983092) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727060930605) (lf 129749620613208) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 954848892909928580) (lf 3482023) (lf 1099008059235991588) (lf 954848892909928580)) (node (lf 1499191) (lf 102265050841116) (lf 1499191) (lf 1499191)) (node (lf 64327672045589) (lf 1008911877969543232) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880275) (lf 720904) (lf 16577880275) (lf 16577880275))) (node (node (lf 121508719730837) (lf 1008895937198424092) (lf 129754720993336) (lf 121508719730837)) (node (lf 1548349) (lf 864783495485456424) (lf 1548349) (lf 1548349)) (node (lf 1810525) (lf 107758515421192) (lf 1810525) (lf 1810525)) (node (lf 68727329366077) (lf 747674506507878412) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1543577607) (lf 3473695) (lf 7748515297854340235284) (lf 1543577607)) (node (lf 127005875364007) (lf 15033720928) (lf 8117414170323392626744) (lf 127005875364007)) (node (lf 5973270597) (lf 864786790262145070) (lf 5973270597) (lf 5973270597)) (node (lf 7047274567) (lf 936846585403932722) (lf 7047274567) (lf 7047274567))) (node (node (lf 7600842263877932630150) (lf 3342667) (lf 97862440861732) (lf 7600842263877932630150)) (node (lf 129754989961356) (lf 864770301614358544) (lf 9003002008747719229510) (lf 129754989961356)) (node (lf 123709085573265) (lf 7822284278442500816950) (lf 123709085573265) (lf 123709085573265)) (node (lf 7584211051) (lf 765693303332175880) (lf 7584211051) (lf 7584211051))) (node (node (lf 101165808402580) (lf 3187075) (lf 9002812839971183280166) (lf 101165808402580)) (node (lf 100617327796375) (lf 10469965852) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098999269653250196) (lf 123159664394326) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 68727329169461) (lf 882806686598234120) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 778263) (lf 92369916461096) (lf 13154058308) (lf 778263)) (node (lf 68723839311901) (lf 963862687287787560) (lf 68723839311901) (lf 68723839311901)) (node (lf 121510733455517) (lf 76972189581324) (lf 121510733455517) (lf 121510733455517)) (node (lf 909375) (lf 9002776796880513089548) (lf 909375) (lf 909375)))) (node (node (node (lf 2885787659) (lf 3244331) (lf 8707800032884510294036) (lf 2885787659)) (node (lf 57728185999369) (lf 1008926174237950042) (lf 7748515319844572790844) (lf 57728185999369)) (node (lf 5973352457) (lf 131953073193006) (lf 5973352457) (lf 5973352457)) (node (lf 66527500754985) (lf 990899676537126980) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 114359947894924) (lf 3211609) (lf 909830483788398628) (lf 114359947894924)) (node (lf 92484965266054652776169490) (lf 7084306414808068325404) (lf 1044950569250914386) (lf 92484965266054652776169490)) (node (lf 102158438020456222074355730) (lf 864793391090106426) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1974385) (lf 97859890610184) (lf 1974385) (lf 1974385))) (node (node (lf 12550627475) (lf 92369916026920) (lf 103365502009386) (lf 12550627475)) (node (lf 66524279119913) (lf 7084324435803647606824) (lf 66524279119913) (lf 66524279119913)) (node (lf 53332287348821) (lf 981897976518230094) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986667575) (lf 107758045659144) (lf 7986667575) (lf 7986667575))) (node (node (lf 8191210140627507527822) (lf 11678277678) (lf 134153975529546) (lf 8191210140627507527822)) (node (lf 516155) (lf 954857684640104492) (lf 516155) (lf 516155)) (node (lf 1843297) (lf 105013293285396) (lf 1843297) (lf 1843297)) (node (lf 8658067569) (lf 8117414146134136815628) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 24740152582155) (lf 3408183) (lf 936839987327189028) (lf 24740152582155)) (node (lf 102816082665643) (lf 756683905725431824) (lf 8560280145480326545468) (lf 102816082665643)) (node (lf 1053955576127045770) (lf 864793387331960884) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7315742763) (lf 1044946171204460618) (lf 7315742763) (lf 7315742763))) (node (node (lf 1220629) (lf 3539297) (lf 108857557303332) (lf 1220629)) (node (lf 64325524299827) (lf 783712105122873372) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327403610195) (lf 131954281152576) (lf 64327403610195) (lf 64327403610195)) (node (lf 1153054011731837160) (lf 91265370996744) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 85837127663780156267462668) (lf 954852740864573456) (lf 103366038880306) (lf 85837127663780156267462668)) (node (lf 94905178124558541550600218) (lf 954855485616848936) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 104576584825608357357895706) (lf 1080983765390327898) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 113643491687329514818043960) (lf 1098992666072973320) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 15100813457) (lf 963870386754863158) (lf 129757942218856) (lf 15100813457)) (node (lf 9445602264933595545760) (lf 7822284272944942678060) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 942187) (lf 127550328922148) (lf 942187) (lf 942187)) (node (lf 3219847) (lf 909808493555646484) (lf 3219847) (lf 3219847)))))))
set_option maxRecDepth 524288 in
private def p36938 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1044349861a87330f9c1cc542b839e04faa14c1fb0be521964498864a84f07bc0e781a6a84b03c427a54238cae194c3ec42e184160b82a10c2ad1f4513ce20980f109e5507e20984f2902723c4409541d825a0d22997c20d0c9e0912433d32f10cd1c4605282c48c8b1914388832b28371804117880b12110e6e1f3839aa833056c0d454178d2601dc14a54158fba1cdc3d442d587d60b52a09cfb91f8a0a8c7e9541185a2503e36c86d50c355036104805f04f5502ea0592a1089e4a2aa05c45b08864ae2201c7f508054c9e152805f264d4f6e33f820900be4f6c13d885d102950266a48d570b46353aa03c7df0f5150160978558a64f1024340932727f9500e01693faa80307140e78140a7ff0f9c38c871d072d4ff6104806504f54fee3148416915723c445553f9838a073c0a353f781ca00bc18c850d269e4d6a9fac8f1105d4fce31c87489063224c41853f18c1a183c3cb53ef8c0a181c3cb53158cb24c529f6c56d0bc912862eb84bf016612829f5c3e50fea08041ff53e98fea080420053e78d8a0f8c05282c2a7cb25144a38918a7c71b1434f86e8a7c31f8c1f953df8b9e1fac25d85e6a7bb07f4200530181260234980804b00394e1e3138025270d4f6e02f937ca7b3189c3cf86a8a7af18ac33f820900be4ddc13c93d590ba210a955c0df105144ae0ff93bc8bef1fd42fb50f98a320432438c06504f1037e49f887081b3037c0e480d88bef175c10085f6914b2294317862b2555229687c862721f5052684f8251225505160a281c702910cc61f0833090232044452539f87ba4e7a9e9c40f009a02f421d53d1866a4c529e7c06d08f94f362ed86bb003a055c0ef53cb92a6219a804cff304a240229e4c8f5278f251c41a53c583f24f0e0978146a7831bac99788c0a77f07f49dec0b101b90286852912d04a23c6a04ec09d00160282123c20d048d4eee036847ea62b083498a53b98d1e11fc23d80190f1a186a9dbc3e508054ed631a8670a76706e406553b182a215fa9d7c6c50dd54eb6362822105894cde2ee80bd266d4eae0368480a7531e342738598a74f1a3c30d53a58b9e07b49cf85e72747227447dc8fd11f54e860fe80dca73f07b41fb539d806a03ac00e539b825a07e41b38146a7331e2c0aa837ca72f0f9c3c986cb0fb14e562eb85c10be54e4e2ec83e70f2a1f6220fc039083d4e4639380fb05dd06b605881fd01a906ae0d581c503594dee300937b0d514e3e312821aa71b07dc0a3538b908a20464a08810a7131b443815387840a0c54154821ca70b05ac2e45383921e211a9c0c25d04314dfe3ce86a8a6fb00840638084a6f7243449f8900a6f31e7428f8744a6ef081401582ab04394dd633e86a4a6e7081418a829b04394dc60fc8142905b07bc0a148039152200c4168108a6df025c0c1818f03bd4db61c381dea6d7229c487c92f121d4da618a93678f3e1d129b2c76902720d1a45bc8b7127e228a9b1c8b7127e210a9b0c6f50dde1f629afc7250f2a0bc29aec50d01ca043a9adc62f063208729acc769027215629abc40b0e16039426e5355821e4d4e4249351922a20b29a7c849100620b4086534d810e22dc49f8814a69700dc20f53498d9e1c0a9a3c1c9038e0b543e88348a68b1b4416a53438f0221f44a98930a68301ac04b533b8bae17da355c41126751a9e32782650676013c12445f98d5617e4353533f827a1c1e09d81de8e031c043e38706a67b19f4354533b8d2601dc23f40eb81da03ac0ef533990e224fc49353378db6128299ac3eb05a54cce2ee86db09494c060c1818f011a077c075820d013200740c1818f26014c36108930c90a71774250480b9016214a998c7c10dd62544997c953122d22be49f88b68ff71fec45748bd881a22f2849c67f0cfa424a42ec93f10b945de09781de921719fc33e917691a7200c46947ff8ffe242a996c637264121d64018874a65722e449788d0a6532434354532788e2201c43153258d524c8e45b893f121921464a08850a643103420f48bd8c7a14d421042cf87d60b3a403c8071179213e49f884e910f213c49f8886a63f21cc42fc92f10bd4c7647c8823923e208a35dc133026e007235bc6bb0c0a1ada098c1350262007298dc12b02520072200c3e508014c6605280cca62f1c0c3198704a62b014c1244cc3879607cc20043f587ba0fd23a8c0ef05dd1d2e3a886070e952e46661835d069e0d6c5c84cc3a62a330c1a88b9ea62b0d4c1af8b88a6273ee4155916ea6233e8c85782a521114c3e1558fd4a61b03bc38e82eea617071c0e781a8a60f07bc0968146a42305640ae8480a40b07240e881a8a1c3110422d84571ed908661028218a19f083430782e7049542ce859930724090bd686790e105ea0c1c85e50e1a4220bdc8705307a60e43a417b9218a16742cc18582f5060e431a982d30506160c1c85853098f921f0c0ad8398a60f0be418790b4a41f4274181917ea40b4814859d20f05fe0c54859520fa1b20bec9075305a1360c548d05205a19248141819242a413482491dc4b5095634a2904cd4f096e2b2a867d209219e0bec91d530380964c0602781dea5ff0da40968144a5fb00dc21052fb806a047a832c4fd0a1e41927cad2fb25fa00840128f94a5fb4bec75d802b1d514bee0118029005e3aaa97cc2ad05463ee297bc2a30552422297ac1ed07e5) (ReplayFast.packedGroup 6 0xdfaa4ac5e7292723ec49054918da24cd2a47c6db266947be36482c4a08341048f7548d90b6248aa45c63708354f6e06693db0dd552264118836a90f234c45454858f0e15f2a41d3e50f55520608c8140a8ff1eaca3ec92511e951ee9ef9455a63a0332a10c2572159100e1f28402a83b219441f5411920623ca9fdc1f3276d4fde402883ca7db18cc33853e3838624129f0c0cb0dd24f6e4138922a7af1b3c37e53b9814e03329d8c6d105a14e9644888fea71f03ec39382f0a6ff0024009811ea6f31ea431387aaa60300d4980536f806a4dba169c20d05a54dce1f4941c8c8b081c322536987d650429adc20d28a943e601190f8a68f1f9c9f652f58fbe4f8a4adc62726f12566317936892af189c9bf495587ba4e924a9c2a527b5254615494208e230f8c388494787ba4f824a2c20527ed250620293fa927f0aac9eb48718d0221c249bc5d1276124be0e59346925300bc9ad491f8c5e4dca47ec205271d23c620893b885bf082c16f4215840a08521fbc3dd07ed0b0e1f182c284ef082413b427b841209ea13ec20904f909e6104827888eb102423a48e583d24c622f3c5cf0bcd0cce1f08332845f081c117422d840e08b2115c20704550b161f182c488e31024238432f87c20cba1bdc3df06f5086e102821a842f081410b421d840a0872171c20b05c522861ee92f487e70f741f943f187ba0fc21f7c3dd07dd105e202841689b7102c26d442d880e10b226bc40b09ad137e20584de89b3102c26c457f8ba215fa243c5d5090d227e450889e91232284448488591422212437c8a110dd216e450885a904f228441341c391fa070a41cc8fd1071232647e88c8916b23f4472482591fa2092449c8fd1169001e4498006909b224c426481b9126206a43cc89310f12016478880491db23c4476481991e2206246ac8f111a9202648f8808923b247c48e48c7923e231a459c91f116521ae48f886a90af247c42b4715926e1c5246dc93711b522c649b88b0924b251c4a248e3928e238a445c9471115240e4a98902901b254c40648e192a6238246cc95311b123064a988c09113254c444487d92a621f248ac915125123ae48a88ea91d324bc47448b9925e22e240bc92f102d237e4a088de908324fc42047f9927e1fe2466c93f11991f064ab87c09213256c3e0490792aa1f02482c9590f81240e4a887c08e2b249438a4601920a1802480c9030c0121064808600907f2424300483d920e18020e1c8410385203e41f81c2901b20f40e14049901a0122404c80f0091001e4048006900b201400348019002001a3fec7fd000d1fe63fc8006906b079c2e785e711ea251c41a814f02f625143c487a911e6254c444830506f951e601c853108410df61ef837c86ff0f7c1bf457d8ba215f22a5c5d30a9512262ea848888df10242374473881211ca236c40908d9137620584dc8bcb173c2f245e38b9e178a832c51720c9514e2069452a89707b4a2544038402100aa14c5d728514bf620692fca80b176ca02542d841e50b2a12c41328494f4632c93d0a7bf07ac9ef539f8fde4e7a9fec68127f94f3e20893cea75710449d553778c564dda9cac1f527294d7e108935ea7330f7c9cc53bb88224eea20fc40d083d4d2e206934aa75317649d4534587d64d12168c3eb05a10b5e1f582d6894b1774252428f841e0a3a149c20f05250a4610782908b2b17642ca441d881a1072210c40d0841106e206841a88fb104423e447b882211ea3a8c2110ea1127e2ee849e893b177424e44a38bba128a1a4c3e906910d2e1f4834a89df104c277439d87ce0e721cbc3e7072d0e561f38394849308341244245841a0912125c20d04950a56107829485d7084417542ef84220bba27bc41309ed13c620984f0848708341214439881e10e22aec5db0ab9156e2ed855a8ab3176c2ac434587d20d121a3c3e9068d330e1f38cc285e7084417942ed84220bb2178c21105e10a5e10782968877103c21d4437881e10da219c40f086510d6207843488ff104423f44818822120227ac41309e915562ed85548aaf176c2ab43ff87ca0ffa1fec3e507f917ce2eb85f28b3b17642ce45998bb216622cbc5d90b2d166e2ec859aa423104490845f18bae17c22f7c5d70bdd17d62eb85f4a89f103ca275417841e505a9acc5db26b14e461089390a6cb0fa49b25477806e4cb2353c20d0d4d22f601c88bca8eb18d43a454738da21c12a38c0dd0096091a169c2430492194c169546f81e2047a417c8f1105e0432a36c6350ce251ae307874890ab24dc42a5469825e050246ec8fd11b9220649b8880a8cf012c0ef5339a6720b82a32c6d10dfd518e096836d028951860f78140a8bf07dc06e545d82b6068aa2dc1f3080151660fc8400a8af4fd449554558096513412354538c761082a28c1fb028d513e02986590875513605c80b50039512e2e787ef0bc9418e80e91af02e23f3a820d04109fe146428a903ea083418c28685092081418e8318521253151261f580b12689511e0a7817aa88b18cc339544383ce23fc0bd883b914220eaa17c1ed285d51060fb813e8bd3173c2f4543f8ada158c5de543d8c9e19caa1dc6cd0d96186aa1cc3e9025a0d12a1bc8f7126b24dc49a54358c9e19c2a19c159011a068a8f7d1c72046142c8f7543183f6050a6bec5a90b5e35f2a17c5cf0fde17949d183f4a85b)) (q (ReplayFast.packedGroup 6 0x55660559558ac5b0f14670562b8f8a1f4437f55b38b461e1c3f081e72a760f14ad9562983f20ff2b13d38b043558960b387950b3156d63f095b4ac4702b4057801ca97352e41fb5621829e1e241be561f8ece0d2ab0ec7e10b46179a200c3cf080155d60f584b12ae9586e0f584b70bd158663af81270665585e2d8817cac2b220444656138b622eeab08c2592159583e788919d04ba426ab06c6bb0ab54e76035820f2739582e035809eac0b580cb0296070eee58267e882ab2159581e7e182ab213558168ff8777233d4966b0292590eea4bcab02c7710eee496a579caf31866169457b4af38b4616c45794d7b8ae215946b985a31af5580e85491f505563f32b00c1390ab957fe3c3947eabfb42c49879202abf71d5c3be40f581f203d40ef55f989c21552afbc0090022027aafac3e702b6077aaf9c15b073557c63e1878f0f264c5c30d433fa19e0cfaaf7c6db017a128aaf6c29d1bd557ae84e8fc5053a457aad6c1272b5957a6adc90b2abcf01acaf2c689052552d60f694b4a9b71e2ca6d4ab3869e2acaaf1c1e927ce1fb49e5889507ed55860418fa28cef240cab046758cea180c33b53b383c6209441c93b2abc3029c0f184b12bbf54ecaeed31d019555ce3f581eb2ae5576e05c823d05a9576608a811b0039203e40780caabaf13842ac55c3ab86058417555d5808208baad7c6db2b5d574e16795d183ae0d2aae1d3912b860bb2ae7c7f50be557363488294ab9704640d355c98f0e1eaaacfd59f02f5571e1818f26ab8b35442d88b3eab871c942cc54078b5a501aae0c8c711f156fe1a2876305e156f616d9398ab770b6c1be55b981de0baaadbc1390ab551f62d68789280f501ca3e93deab6b1794ad9d47d0f5151fe3f0947eab63513416a55af817a0b52ad6c75f0661558e0a3814502364c6aa8ec6c3103a209446089212ac54f863ef81e30d3e020c9f048c5aa3a2312ad5c59b2b53074442955a78f121e1c67755a586ca4edcad1c7c50f8e5652ad0c94f02f9567e41c888ea68300d49a0559d806a025a41ac5b11069566e1409334ab330dfc2bf88b5111d565e0e8859aab2708c416882cf0fa2564aacac23105aa564e0eb8348aa6b0f24a9a559184fe523e05e948e829b04040a6558f843e196c135553183ea54c2ac6c03728a5555e1f39556ab1751f42f2558983a20372ac3c65508715616268853cab0707dc9de5581a636051aabfc6050c261d3277ecf7d1dd6094c77e557d91c623d2abdc3f52af305f4abbc839113955d605380caaae71b0c05393e0aae31fc499d556f83de068aa9ad53904fe10040e281c92a6955b60f880d4aad71fcc9ee5569812653d2ab3c26f2a67053ca99415782ae056400e5565825e156aa99c3b32a65558e244844b0dd50cfe19f82ee901f208c40748c391c6230aab0c9170dd1557e332805927b555760f781192802068aaa6c6c5014a23cc47c93cb104624749f3954d0195244e40d8912aab71d843ec55598d92121aaabc78f0732555639087d8aaa707ccaa8c7f308010b0e36482c2aa9f07cca0c554d854a1ba2aa5c89d11f617a2aa4c691052d551e3c9839aaa8b07bc0a35543814a1b149f054d1877e5342aa0c7f328b154fe0f1953b0ebb0ecc3ae553d814a032aa9dc5b10fc2179aa9cc27f0f861f1c1cd81d129c154de47c891d104623cc9e580a50d8a4ebc3888257019954d6a7087cd073554ce3c4837eaa631fc42fa552f8d120a428bbc5db22ed54b63f19528aa571fcc382552987ea549e3d59525924a225a459c8b311f1548e08b811300395486138837eaa3f2324482551d91b6152aa8dc7f529b9546608c8144a95b07b4a565517816253d2a4fd49f0dd154562709404aa2700dc20e5511843e09a236ac2cf05aa1b5414a550f840217ca456c84d1159543698e85e8aa17029413880cb27ce54269e5881caa0f024406c550581561222a58c5b12961540e3f994dcaa031e542ce54dd83f253720a6c14d02f552c60f384bb01064f7ca5888f90372208c06554e5a9ca1c02a7fc6af0c3553f6048808b003953ee2ce859b09c2172aa7cc1c903ae04faa7bc42526f31d7c093854a8ebb1e240a783df0b621f840f385cf11e623d444493c7124a0dfc1be817b02fa1eac3d4937900be19fc38680e30d4a243442e80df108209e4170875d0d8e240aa7ac1f701a953ce25d94aca9e304b41a354a58d865292a77c0a70912113c37554ed8c0e0bbaa75c0a529cd53a601a8098a9cf0fd4a5c80caa9cb0ad406c42e98f1e0ba2a71c0af01b90ba60af82e90739538613f9334a9bf248c37454dd86d64eda4a7c83b129d3ef61558fbca9b705542bf54d98392535e0eb8140a8ff51fc2f353b3a76605f2a6ac64f048d534e31d841aa9a31f8c1fa54cf8c9a1272a66c15d0b35532e3618486a993016406654c78cb210e2a62c1510b561e1c2bf54c3a7061aa2a58c1e7296153060f781190349525e3c492f50d8a09c448b93cb1112525c16154bf92421baa376c1670f2a166a373c6ed0f621b9aa5ec1e529771fb41fa54b9904a2272a5bc0b1266952d63f783f4a96705cc80f54b1a7be4f240be54af81625242a56c7ef29520fd2a55c12d06d952a69d185e6a94f04b40a154a5814e121aa51c91d0dd5248e44f8922a94307fc99d549fa92617a2a4ec1f50be5526e05880d4a933109423354978372) (q (ReplayFast.packedGroup 6 0x190412b80410cfe506a780cf01060a0c647d24f019e0209747d14f018e160394086882926a2233442484db11fa3ae62a08439089e3eaa428c5c91fcd1ff6303861d003e00343fe8fb31d72097442893531fad21460728fb304ba5a7c7ed8ff12cb6097418982ef05e23f8c18f833507023edc7df864100820a7c11796f304311ff607286070c3a007c006840b1e02447c7c9820504ba5a7c92d8f0d246a3d6418982ef05e24a1c18f83350702456c8bd86410082017c11788510ff93d66b2d911e9e1b097400f93529e03181c30e801f001a3fbc77b8c9505560c041898f3b1eb241b41788f0106de0e041298fe51e1941b618682ef066a3d1a7f7c0e50c3a007c0068009081611847f782050556097410c88431096206402b906d08c64b5a02bc0610ff2015c042506d88c6113c96496fb25793fbe303860308c24444072840b146a113c88284370872122c24185412212018433e8471117e22ec418800711a6010426d9087021a1c4c863848305de0bc419a836f21b20c248748381212e254c9939111091644227c7c33505dd3ad63038603003e00340048f8f1d6a4bb4072801f0e164bac88a8fe9040a0aac18c8fef1252137442588490aea4fd448a935d12b605ac2e492e49fdf0c647cdce3d11ad3e3e836906f200a3b4c7cd8f8f0a8210e4826854320cd3e3e8338f8f087211348264fe58cfe08649ea940c9f1f1c2c26893591fca4ddc42188cd09b603a47c74fe586063e3e17790309d6b134475a84390a824d647f78fe51f1e4bca7f7cf8f1fdd3f960728f8f223a3f94960d34f26ed3f9618082ef24653e3e072870b09b6235c418810d060a0c6417790c29d6b3ad47f2910125824b0c15589449d6b03942a1844d1f1e3e447798eb50e16081415584db2d4e24a2b7fc12f0aad5bf628084ff20dd58063b49600adf71814301848b086e5be6008847ea64b00cc10e487580c219f4992847090c300bc1b880e304f6218442e887510860b8c2fd821cadef00d408f96f5802e027ab79c85110895bc60cf83d4addf1604a125683856a0f9c1f29682addb005c04d557b83ca55eab75c2af2ce55ba6071934eadcf03a438984dcadcb1a1c35c56df913e24f2b58c7e907ed2fee1df8bfaacfb1a5c15c4e3d906204326c4c82f1255213e6c48dea845b213c1164d8985b23624318862f1c794dae33f86a49d43004404d4e8f801a005c04c4ddf882e4dac3524dbd87ce0f941e9809307a9362670b96dd2dc200ccb3e8d891b7a377c6d584591d1d36f6b588dbd08b23a826efc3192dbe086a6c4cd8908b2377ab67c6332d9d5b8e00b82eaadc336441288d92adbf1434072934ea6cf14343859366adbb0f9c1f495b8adb70f9c1f58e9aadb3184c17656d7855608624abc67f12ad5ade2bb84729d0b4e0c3524e6b810e244c99e4e6790c62064b354e019c0239ac22f8e669c0311242268e849b233804b5b8d90adab00cc0138d8cada7066c04f56d1857e0adc3448296ad9f1bdc33756cd8d0250749fe569d8c1a1ae26cec3e707d20fac148969d051d36466c88d9d1c015b2e30686b0ad9318e43a396c78c261ac2b62d64d10ce1c42b61c68727755b060b585caad7f184c3a456b587d25a8e1f2836cacaf22ac4a04e658026092a71ec3e707d23994b378e3c9b3b36747194e9b80d60a5a70dc1a10571367670d8d9d2d4611046d04e1b889e5a8c70d4e718d2601dc14b4d919c025a8cb5a861d0c6e18f431d83eb07d2180c122824d04960f9c3028011052e181c00982f31b2239c474d844f1cd536d6b2b895a9b2336f46dc8da11b6a36346c88d970cfe101c31f8205053e1c3418188411086085a738d6a31ce15af633f88409ce35af422684631ce15af66d0844b1b695ade0ec81cb07d20facb5b932ead771a0423856b98c1a11fab5bc265028d5ad60ec81cb2d67107c0a05457a8ae43e2b58c3e707d259bab57c0e50e16136ab54c621060a5aa2b56d38b04315aae2ea80ab03854d4e071830126a55aa63869680ad4f235442556a5900a212ab51c3e907d65a8632c805304955a7e017830d26a55a76306969b8022092ab4cc68727555a5e315821d27064cf2b4ac637083d5a4e0088098ad2355dc0bd568f8572027ab46c06110962064043568b89161aaab44c58127555a1e032868108e55a160308086ad0706841eb56818ee214643a1567f8c7a14bc97e567d87ce0fa407d872705e559ee34386b0acf318dc97e4817902e0212b3bc86f121159d626080dcace70f9c1f59660aa5f0f9c1f5952eace3066c1e8566f8e3a0bb2644c3a5191159b64898086acd7017c0434817902e211ab34c71b0e9b18d43a65667833a4beab32c71b0e9d598e5838b05074e2c52b30c06b051d4d4e086935311f9597e3268438acbb1c4c07484daacb74d3c10d5659843a1d0cb2bc915109159560ec81cb028d594e38d9424aca34c74b0d564f83b2072c0a0564d8d8a1ba2ab8c4bd2ae1592e1dc8946ac930f7c3c48902ac8f0e9c093875f05b60d3c198894710fa2252b22c7ed29cf07a4a735643915a0862b20c20f041a0b42aaac7252aa958fe3ac82db06a60cba3d5c7890f55566e00e944d2b3558f60178214ac7718f49a54235a66a0b5414182350c3558e60fd812f0be61f142ad56378eae15a43bc56358d8a12e4375563383fe130cab856318d121ac2b17c1cf0b39) (ReplayFast.packedGroup 6 0xa7478546018012003400f803900ae13e47d086930d0e183433c870b08163aec77a8edb1dbe039431382a50412017c480827905823bbc7d384db11ae234c43c80070c020b84113831f04963b627d3c5410a863e9a480c60d0cf2102c431885f11aa201448084db0a8210ac7d34fa19f423efe7df8303060a3aea7dfcec306323b7a7d0c6930d0e184c306870b08160bc4177836f1f423aec77a8edb01ca0c44104805f1f563b84431833511aa201476c84db008e15047d3c4391dcd3e8634986870c1a19e410283190c5e0c3c76a8ebf1d8a0aac7d5833510ba217c75e884312020864320824d0ce63b4a7ced40d06de0bc27ccc6f70d621834b674f0d8c9a10da32ec2a70cb93b3e08784dd119a20a2242c483090a10dc7734eb988723b2a75bc8d510ed3ad618a82a704393ac61c082949d5700e47604ea9862e05c49ae45778aee34ca6c4c29d128928d634482b10d7123f630782488cbb0c4c0b89355043918fe343847e89bf015c20d44d58f3a34ea214c60d048d1066349848080af00dc01c863d0c76106431b80570012002c00f84290a1a14048fb408580c20212214c4292dfa419a214c4291dae13fc76744298c0a187421484d50cba137c82b847f089e4144245846120c1137e302861d0c0618fc26f84ff20a521462e185cb0ffb05742ce44df890211fc12e82ab0432210c2278575119a13fc38587fd09be150421c904a8ffb113c27f8005209609741558219109620649be848b20b5197682a847f089e413c245846120bd135626a907109fe41a226ac4d5200e18fe27f900289ab19f4030825d05560864421884b108e22bc40c890f1f6211cc9be8085010e1a9435484830aea169c060816b0dbe13242e4905c88533e7427f8f9880af007c006800b00123ad4214863f1f2e015c231906884170e0417840578c0e181430e86030416015c231900280af11843fe906100ae415c23f848b089e414202bc25d05560864423890f1096206442188af040a102c030867d00ae197426a84728ffb09741558219108e243c421820508161c2c3fe865d089e214232ec67d10821974352485189a2412421c935905dd1ff6385825d0556086442188cd090215d426b85410872197e22790168417181430e86030416210c32f825d2dad197e230900720023fd438580e90cbe3ffc23f848b089e3ff232fc0610cfa113c7fe84370872120c2a084712656136a105c6050c06102c466865f200e3fd4385820b01d25b9c26d85750a82120421c8fff1ffa018402187f88cbf2334302861d0816081412e82ab0432212c40c865f206603a4b7380570aea120482b465f8c3a22bc23086050cbe0c0c81687fd089e40a23fec603086e5bec2418fb12055197e38582ab04ba086442489151096206410287430ee240bc466840b01d25b9c02b85750902414a31fc6070c0a18742058ed51d763b5c75482ab0e1618fc9bb88431096212442e88cd103224543a289590f3a3b1c768865f1d865b9c2ba84810b923b340b596848cbf0bc41b783811f563afa31fc2050c0e18741818315061e3b0c7638ec505de0bc419a836f07023af475f86410cfe50747d544298c0e181430e8603003e0034005800901ca1ff438588510cbe3bd47558fb31dc610a446b88cd10ca249c31f83051dbe0bc41b783811f563b6a31fc70b2d023bba214c40b09b613742a08575087212047738ee90c7e018433e8a3508524fda32fc70b01ca102c10283191b123adc32f84db09ba15042ba843909023abc758863f0cfa15dc3008eb326a24e149ae465f8632081446b88d3119a213449388fd12521d143a1865f0d3618026c4c3190e16362446b88cd109a249c47e86670e8536266c4870b01ca136c2a084391ee6150c7c44d8986321c2c07293771086212c42488cd27ea245426e935d2d02256c2ba816b0b923e12428c70b01ca181c302861d0c06102c4288d891d72081418c825d0436210c42588cd27ea206426e90f926ba15d40b581730902172497392c70556015a75cc70b01ca18743018eb91f4e0c147d093f511aa43e47864fa78c063e9c46888b908c242f4301844f217210dcb7d848321763ec6030867d08e13e9e26d85410872113c85c4fa192563e9a75cc70b01ca43141828eb912563e8275cc0e527ea43e488b4d898c3a180c75c8d89049a097c12b8fb121ae3e948424fb18e16039430386050c3a180c7d994ed1f620bc27dbc8d510c53ec612b825f089e3ec27d9c31726ce05c449593f526b93ec62058fb110c6235426d84dd0a8215d421c84811f6d3ec67d883352c1d3626301861d1d721c2c07286070c0a102c6c4831706220bbc1788fb311ae136c26e85410aea10e4240844f1f6f0dbc86690dd220643f419a838120fa424451a8641054a5b327d9c36f063e21944058f591f620cd486b90c91f560e048454fb186de42147d5907b070241ca7d5c67f054a50326c4c0e51b12180c30e8eb91f4f1c2c0728fa1ad023e6c38580e51e1b136c2a084391e03113c87f4eb981ca0c6412e965a90a31c2c072840b1e023c3475c825d0436210c4258849119a4fd448a84dd21f24d743a2857502d616ac4284eb99f423ae27d2c33504913ae638580e511ae3ae426d4fa188161c2c78680e5106243e47d74f598c825752786c319062e0c4417782f11f623ea47d3831f066a0e047cf8fa1040e)))) (q (q (ReplayFast.packedGroup 6 0x4a2a944cf6d087a3d7a919c1cf038e0692914c651086d48963eb87d10bb604dc2ad906f809a077a828d051159212b46945051896e12a45604f7d9efa12dc25a8aca9efb2b2425c8d4e9ee308dc1a44f6984be58427b0d1e11e3e031c7e64f5d83e202bc0ef4f5b9eb63d747be844f1ee13d767ad8f691eba111c7b04f5b9eb63df48288f709eb73da47ad50519efa11849444f719ee24a527bec4551ef940b68168301063248a2816d061060640b2814d02906060c048285029a0520c649125031a0de48cc18c9030a0df0c0c180906ea4374a44181921a9efb116c22192b09ee31184224928c9ed33dc47be84411ed13dc6229843d1ee14a1e1289235ad5a016a8bdd423260609228adc1d503a64426aaa82f08bbb177405981dea0e3159c838510391d2234287ec3a1074a2c4218ec2db063943e636180a7113a226c41288c9123a53bc06650dd8da6186a86bc7cd10a5433605284bb2bba4f7a4aac7ef12a9431605384b30d86122285dc2012b9d425e03a8589090138f60198e3ca12301ac14a508b8d861d5283ec15103ce05f2838c7e72bf541b647f889f273d0b8638682e08a87150cb2e4bb5976a159c5db50698e3613da82fc71d1f1d416e38e8748a0af16ac5a7505581c61c3499c96a8a0a7081449493d510e1413e077811ea09718f497e504983365672815c25d04351a8e48786a29fff184c30386b89fe301ac1494fef83364bea2bbc5030aed3f9619a82ec9fc718ec9a54fd78412187cb5e4fb383360f6a7d3c2ef073920ee41d89088e831e743a04fa1802e047a7cec0e905c53d9e4578fb09e5718949c04f0b8c4a0862784c68905293c1e2d88d4c9e0b12c405381eb1db354340664ed58af615e49f14ecd8072514a763c71d1d8b03bc1784ec38c624c9275fd4370f013af61b481469d774d342394eb98bae17642e14eb18c065a72755cc9b1612169464c4e3d882e22b49924957854a255a6efc61309ed36261b783d490071c74178450b80520394205850b1006500a6c3c5d70bb2171a51bc011012d24fe3028420920f0e041e849018066590c20b48df81560b0a467c173166d21e63a185e690cb4d2c06a41cd83b607340a0483f8fda1b0c0f484b30eb718841fb47558fd612ec9ef8743a9261baa363c7ed07e11886a51889a8c0354943d4457381e213c226dc31904351216343847a88571e540b3839a884f1f8c3c3952884fb19f43148dde844f014ca6342258b9e16b439a9347041750dc3be40e786d20d2202bc0e30e1a0c1408692ab05c5001e0038edc80931884b4040079e4e137c0248eab000e0c6427c801f2581001e7938eab128a039c00f80491e4e18bc26f84f91d56197418c800700ae002c14c820b0c5e212c35c88791d623d5a105c4f9105d039e00f80491e4e137c755800700ae002c4a2829905560a7431784f90cba0c64385882f109621dc07386b905c621e41b7829481cf3cac79c8a351e0902a63278fa4809300e402440078072001c024c0e51d81001e26f8f2701ce184c33c870b09f200e400f800d0012102c0038ebb1d9a081431780610152210c0248fbf062a0c3c17882ef1d8e3b141b78381066a3afc75e829d281a0864b668863044a2012054c60d0cf2102c46688410ff2136c2a0842b1d7101269bb821d1daa0a743448ebe800f137c793860d0e1613e400f8007060a01247cd820a80933c9c26f8007060a13e400f92c11e4e251414e8f250d123c0a003c227000e18bc02480a90cf21c2c27c840b11ae20fc26d8427001218342a084391ee61a246c48f06844f007c00384f9063238f2003c0490152039c30686790e1613e402b801f001a00242058ef51dd23b7c34480611db6082c46b88cf11a223544188865000e237c45c86011de23bbc7d38485107a089c77083110219089e309867905e20bbc1b7833504fa089c76c44859dde13e43108ef3090a15d408681090e7205ac2b985df0b8d1216306867908ea12147cc8eea8c030184b5b420b89f2002426d8fa71ddd02a610282091dea1a2476d40498c26183400f800d001213443138fb3009202a41028edb1dbe3b8c1c082f31dde4d647d38a368153189c33c870b0816082c05488408417012400f86271f66184c0068843024a3b6c76f820b1dc5049615589288153007c073860d0e1613e4004840b119a136c2a0843901521fe42158ee706324b02054c061084e3d9a024c01f0c4e3ecc33c870b09f2102c10482a50152012442040a9854a017c104801f0c4e184c33c870b09f200340048843125202a476f404980be082442e940d009209e2073c6130cf21c2c27c8039003e003400486870d2618040738ebb1dea3b6c0728627054a082402f80a992023e72024c40b119a1fe426e84db024a02a4113842b2732222c02440e78c020b64004800d003e00e402b84f91f421a4c34386790e16102c102862f0eb621e407280e7108621246c58d871daa3afc42e8841122a0aac4ac893f281a1d143a186c70f121f743aa89071013222c1be4601807218043ad80e901ca3b0a3adc4f90c5e0024006801f0072015c7d0870b0d0e1a4c43c8849122a1d0c3a287dd040a19e420588431082233430684dd09b617442a0878708723c2c3ad8f070a863c223adc75b040a017c49f87f907c61b1c09280a9044e10ac40487c09e173c2c7b9805f08561fe243cd377043a) (q (ReplayFast.packedGroup 6 0x844ae95797ac662da2bcac8c911395e4e00a8436918b02ac25488c4af23535ca7a578f825a0da49c6576b83f61b3436787c70fa255942f99743ae865daabc6c1e5076e0fcabc5c20d04cd5e260f584b10bd11df60f283bf128e5b7c3be46dd8c1e184c36e494f82f6253ca0a4aed95da2bac1d28bd695db0edc1d08aecaf0f075c06e57818f9a1f44173978106955e162718558aea716ccba9575d8fba5d72bc1c12b27195d760f3975caf03073c1ce577f8d1a3fc2baec3c50b621cdcbae85e4aefb192433750dd8dae43723bec7dd0e6a1df2577c3c515dd139e27392aaaef75ddc30d57798ab2155409b8436aeef104c2078554ab4b084420987270c3524be1b295a5046224ba4edc9d913b6186aaf8c3572be15dd61ae8b58aee70c5c88c50bf860a42fabb8d771186a159461657718ae215a4615576faede15a42b08c26aedf308c2b78c2ca1ef440422190f6aedb19843338b6a8f5f083c10695d48f07138ca02477f8f061ebc3bf576b8fa210cc21b940528d2004c9128527030e047aac2c0ff2b095da62b488c4aecf1cd43d45765817e077abb1c1e714e95d86097929497771cec39b8bbaaebf16b460b575d91ee23d449a89250efa1ed4a0a57478ab65d1c2aa575b80de0a4abaccd590e763282babc59d039e1572baac0ab118b049c46257538f52253c0bd57518e7e327aba7c7370e6a2dfaba6c78906f5562eac587aaad6f24d449287372e992316212875f1189510e7f8829300de035288ec3bf15e944463f385e8a187067c77b50bd82720d2a818d0011ffa113c239502dad6e1b52802d4430bcd400681890052186447277bd02d2222400418290bc88e711cc77b574d8f4e1ed43be50c3860a0c648614f379de60c0c79b574b838a1662462c8c509115d262d883bf28955d1e09984f4ae8b073c1a55743801210daba0c59b0b2a0584a0f54a98fde52a445057158fd617a2814c7eb0bc5401681890049ffb40a47fe41bd837a1222a05d40b2e2943ae22d844f21d55b5eb6b81deac4f589c02d573f89525a02b9ec033082d5cee07b81deae734ab42219292ad3f059c0af84f4a6874d0c10c561982720d22ad0c033043508b61168842a6c71f1ca6e5343ad3e210a95dd3432c3148b60f7809ca0cf419c180922ca51f03dcb874fbf83ca3dce1df894691c7238c44b4f6382a25684ae44f3b9e763e247b9843f1ec53cee79d928f089a4a8a79dc44308b24aea76bc367049111ce7df8ed706023cea0c0d36308e505fe0bf81af030152c601782189077173c41d94b0ae6f129c99d573586325cd29e4c5b126fa4f240c057358a4238f241ac7e11069513e2939666a7a7513c9e982cea20b10dc05c82ce955f5c8402986db24512a865578353154142e602782489ffb44147fe830521715cce2dd90baae6301b404d572fa71e0d2ab96c15902c60f62b95cd370d3e34eab94c7592e4f1f9cb0b57258d3e340ab91c16707395c860298246ae07013cb81571f8d3e2ec2b8ed643293a0272b5bc0b52d6d3bde7df8ef6ae370fccb8cd6df0f01082e39b820b0bd15c5e3ac8224ae2b3e1c8708f5eadaf0744b6b82ceae273dd47c884411ec95c460b3815d07b15c3e1c182f0ae1b1f7439b877cae171a9c0ef4a37801228dab62d6c517e20d3c6025077860a41dab84c19b01395c1e1b58674ae0b0024b7e570386760922b80c035028143fe87f97011dca10fc7735701889a1164875568183da5a02b7ec0690312027ab73c1fb267543fe77790f3088643fa459c8b30bd10cce498893d10fa227c19981b107e55b5e1c380730da95b361c38294ad8b0d4c1ae8be8ad7b07b4b0b56b780d60b3ab56c4250a955aae0f685712d015aa6096938cad3f2174438569d83ae0352a25d44b27462282b40c7ef2a962282b2dc1fd276d4bbe3b992eeaca72f7c6148737184d590e0d0809cac4303d427b56178ae2584675f85e8abff08c407355f18eb21e02af3d4370bd1577649a891aabab02c416755cf982e2fdc1d38bfcab831cfc39d8c3aab6f07140e880d4ab3703cc177557397420f1c56f410f821e001600280869e9b09f47a6553b81c60b82a94c6070c060cd47d2801305e54c061069300a50f009494350f9897243e2430c2fd10c1547620496ccaa1b5904acd4235a81e08d2a79c7cd2be153be255951c8e83189c3a05367862e4d9a32ec02b0cb908963ee8224a9db168caff5353805e4d4aa75c6c52d890cfe027833ea9a358248ff54c7896655caa58c1e72c2d525e1d89496a94707a4a754835875a20d28adc0f722b543360f590cc9c7b18c471e507d8b4a41f2815c6252055524e01596d6a0ab0c1482a4125840a0492754c0291d5152060168416a67b18a499e541d87c65aaaa0dc3c72961500e0f594f2a75b0f8c9d6405f854a017a9ccc7f3276d3dc609a8f709e5700947954f5984ae3d62073c12d01cd4e161d99620a7030794a68537d83ce54ea9aec1fb278521c610488709253081449448a18fde22829aac2b32bcd4d3e2969652a69b0844107934787a64ce61ed932b82b60e7202fc05f0cfe09e2993c58109014c9636a828ea5fb03ac08f52ed8ed256da964c6490c961f62200c1f3080108962b68224a58f1d6419852c180d6019c99a52b18bce570424452ab82ba166294ac1ef29014a363e887cd0e5250ea945c05108694a2694484550892) (ReplayFast.packedGroup 6 0x912a4ac7eb292a1ba2c07d80f30213ef675684591f8d3eb67d6829f1f793eb67d682a52129611e5d78b9906ae2e2aa21c1f701aa02c4a215845a6220a7c9895843b08647fa846c2a5055a4232c21cf2504ba42bac20d69d27195e460fb9790b07f603ca5d583d973a2e3c1ab8bc6b07746748c9845b1e2160e622d84432585603e491980ead770194b5d4fb5854e0a6c7da53f7808e4fdac1bd31b28814bce4a28f82a287009c13e4be986c20d645f44ef984b23be286ac1f70281420e3179202a0f31894979425fa0f2097c12a8259210541e68a1907904ae43528a1c25d04a2450ac1ac653048d60ce3868744b06345a414f91f4b05f47dc290901ab05b471c8df85192029508689a8f23305a3b7289ad135284241d289ac25d04a244d212dcf2304b63b72b7ac00d2de960b612e82531df160ae79298299dba0a7c78158239e3e44c412890a8a39b47348df84431e3d5ce6c119738b04f6084c11d823304b117c2288f14b0473c6c22c91bab04360848f057bfa3ce0a7c8b35287a39a3c7c22791f2a4c73c7c8f982572261114e2298f1b23ca116c8dd4453a4c6114c2308f14a4c73c8c22a91c28bbb43f4ac480dd0bba5f0a8aac041250d41fe78f90a904ba47ca43cc7eb10f12ef6bdf85690ae22ef277ed07f1df9443e33386651aa941fe887825704ba41fa887d10f04a2455292ed25d1eaa3d242298f4ea4bb498c230845b24b9498e931845524e15f0616497c0b0433c7c22a91beb03f0aaca614ab38e4e2acac0ec62911494bde85282ab1f95457e97b915ea1c3502c870981b9e4611648e1516da2da42b2870c46321c23c528b6d16d053e47fac0cd161053e427a8b1d0a1053e458a97bd2f722de0a6c85754bd85424be48b7515fa2be46cc14f909c8c431fb431094bca2eb16946994fe19fc245d414e90e6b02f03d42785815ae2a19843a158138cc21baac08c7ed07ed603e3f686e8b01b466c8f9877323ed527e3f5949eb01707b43f785e9274652d2c04c91d0dc95fbe49194baaef703ec29e53a5a6fa4e94a9955e7abae171a679ccf3074e0efc5914cf396aa0e94679507183f61f1c3e897ee957f1e0cbbd420b8fce082a53dc7e70ace579c838487f94f621fc55f461785de185c98d48b3839e075c03c931a91231a2c246847a9013202496347d58fae1f543468297116601bc0ef488587be1d641a982db121222144489807a58e06de0db837cab6b1cd42b685ad2b6960162de949c956b0eb466d4aa589522a923bfd6df0efd29d6b6f970c94e7083c15b422f808e08ba43fca7314ea0ecc55a4809901221fac01c1c70be560061d583ad16615ffe2de94ccae771fa4b9d494f878a253abf0d7e32fc15e7ebcf8d0294e70e9c1df8a72affb5b7cafd57fb83425272bfcc6830d615846648835319892cae2d18b2aa8cf07b42f452b98fae1f5495c9467049551463f387570ace584255ec12d28a12ace07d84f495430f5415c4a9d953a2a8455e4a9d95660d741ab8a9c95672acc64f57f7825a4ae2bfac4ad19e95fce09381c2ae371d641ab971aa5631f84958561783d6585ab5ec7e92d79585e3f384b72c2d29ee53d83b9077e29c253dca7b076e2ab2bf8c43100a94af622192bcafdf5594248933aafdb03c429b57eb801e006404c569380125a4a7cec70d1f395d5e3e687d12ead5f7e33686af0e015cee3ee8d1eae1f1f5c3ea87d10696077cb9d970eab1716c4ac5573b8fae1f54079973a916701ccbef44679166119abf4c7e907e533765968cdd0766347abf3d7e716820e9c58f57e7ae920e9467555c5ab8a3562bf2c71d05dd5c6e3f4971aa5a702bc02a52b9809e5ee27c3c0430082453a7b6d2d31f0e11842238f6c9f0f3e1c22492b8a5a73de4956844f25a5419e8339114afc75f8c22b84631e915f8e93184591ea95f8693c926108b63d42befc68d052d5ce694497391ef15f7631b977caf0f1944219569d838e5a7209ac0af026a015268ccb310b4a3462b06d7772c192c961d083b707722c9287ec1c72f0d2c8687e8cf116420f1464357af8e3a5ebabedc20f05755eee9629293259615dc9684d079a0e15a4bdd4a598ad2296452b856f2bb2359a52cc56914b15f3e07797ceafb33474bebc5651a254f260f393c8afab1f8c6c15717ae2e2c0a677c151029e33babe7d7cf2c455f4e3ab8c78afa307941db978d2aee05e2463c3b707722d5241bc8c7106d55e60f283b72af25e32be7c61705dd5f3657c83bf18912c061db83b916015ee63eb87cd0faa1f1cbdc57cb873a0f52978c68b08fd4afe95392f108824afabe4c0b309895b5e034806703bd0b2e3eb87d505920b2cb6b536d8fae1f54bd0975b26d95f1e004800b017d2a1654484a915095f1607b838305d55f0e0268436837b1d5c21281bd0a955f063468292af7f2f1c2b28bbeaf7b01cc0ef57438f8e1f44ab297430be55eee2b08d0a9a0f344c2b78d06ae871944ba157b9a846092abb4c4ad014e5da2bdbc73b19215ed60c1809eaf670bc41a5575d8ae25d72ac4c1c52b115ec629c853f0e361d22bd7d5a50a795eb60e8839caf571cdc39a8b0caf53083c1088a292e46282abd3c011086d253e3c385ab02a2253abd2c5a319315e8e0f59716af431a3414846d5802202e436a579f8b5633eabcec69f19415e6e1ed839889cf16fc2735799869a099aae9c20f041a))) (q (ReplayFast.packedGroup 6 0x80420186d127d217dc37b90bb2c6633bcb219533262202d4ab896030fe63f94c5d930f2c82561414a836f070e0e24b8592c9017219cc3048637311213e4aec8f95230610fc80a80572301460e8c18057202d3fee7fd8305216d6226b0195a72c0643fc1098c9f0ade633aad3d889177615bc5bf559f8da24d14c5f82d0816b02d4039970aab0b18343028672aa6733bc98794d7982a2f6c39b8c169fcb3f941c0838505a24cd4964826501723e927f2d55522123f94176801705a20ce414a86910fb133be3f994dd19dd4d0eaaa82ec9daf10fc78b4cef880608043f984012a6a42ec2eb83e519de18dc20d93210b76002c00681692e1642ec31b94790402535a677c7f308021b4420182012ae262ec85d98cd0bae0f9467786a70c9e4d0c2e495331dae077aa99c64f0d4e16142c585570fb20cf4a1e86070ed54d0e20186a7080254d485d82010bae0f942dd934305020b1c0ef816901da03d429e53438c9e0f9499a934301724fbc124833d0fb133be36887f308024fa4a9a90bb0b3e58ccc66930f073e0b4413797590b7633bcac298d51546326464095332b3e1e1c0a898dc99df561439b95a731aa2b346748d4b2a6633bcacf98dd911e03fc45a853d09a215f2ac2cb411a9a2b3c67581e3029e1e2c1bf888f107222d40bd95850af95d66c6797512eb1636e02c8f32acb318bcb2c4f339e663cbc21f8f2cab3f078c0a7959f2a655c2eb859344b1b3004405a824926895d4639a9750b1af0abc04e58d596121cdc59f58d38e461c7c3ec58d18ec21f64391855cb19f34ec64a87371a71633636885d70fe60f94c61947507ca1fcc2eb86d131864fcca3258cb8c764c82c64c63f0d56631e05a9334b183148ca6958bf816a0a5276bc0b91dad62ee786864d2f86014c9a2550f8c9e09229a1d8bd05a14c3e3f986df26864e24a3284bd098662fc30286370c6a471c85892030066543cc5d85c10b7613e423d91df04fa0a6404e930eb17f1fcca6e87f3268651949f484030da2175c1f298bd0ce642ec168860d0c1e4b24c5d85bb07121e5a9a1c6d10582175c3f983e5317e1c1425e98c1266a02d431f98c726861d24c61c7190e2e1f629a1d8c72402477c8b898c3216218947f1841f1e4e3f547ca825d053a4d0ac60d8bf3182631e31c863b318b4804c61d1c708b63c9ac60ca3527d162fe37b85f6b17b0994a1e58bb8fe65194a4598b98e9662de8fb98b5a38e1164793550f8fe6543abfec1e90fd25ff41fb58b383c60f1c041817cb1634eac3c98693073562be0f483bd07e953260f484ad299147be05591eeb15b18cc33758abaad60abca5758a98d8612cc37454b983d252e2c53c1ff0fea4edaa5cd4b90199628e25e86cf0fe21c129d6c7eb3145219e33187e5014a4ebc43393ac91ef1f9425d98a311ee23e449a891d0ef262963dd86eab14707ac25d85e8b1430064240589f8a9e014421c589d8fe61b3c26080b3262e1c0cb728852b1371b14052955eb13318dc2105897b0363c7c8f9845b237d62568fb91fd0a1e471ac0dd81b08c6115c78a589388665e1cc48c6550fb161e6c3c867497772eecc44588fa3ee0bfc8c452bda80206927c5d2a5257a3e2a0dec5690379623611382d50db65e1ac45c11702260faca2681df02b2548ac44cc9f17721cfc5e64b858cc22e12c43c20d05ad62160f4983ea0d314fc8348538b1070da4983588183d20fd2aeec6610d8a5774b1b551f8f12547ca82587f83d21fb487c83f4b0fb1b14162886730271f94c0944d38b4e134c97156778baa0f8c3649677058906f636187e50cc21bac48d892111b606f2c3dd4b9019506f646481bcb0f3099c327866eb0ef183c337582f8f12547ac16c6610f014be697c982f30595e4e3089792b0eb184c3a858738eae15a4b5658718c1e5f0ac28d85130df47048fe8521203961b6301860d0d655776aee86ea8c2f0844094812d0c2d61ae21c804d10a561a68e0845b1e415c66b8c83f6b0cf078c1e380831ec5619601c841c90131a3c23d4331836206bc40441b7913222544408889036e0cc2c31c7cd0f861bfac0ac7e5096a6052b97c13925da4d64b90972eaa971fa40f6939f0ae2552ab52c7cd0f861c0aa6fc12d0695044646f9559119221b2085c7ed29be0fc2000c1110002042a10ad6a5042905de0b98177202552cea598fd0b0c318ec3585313881e4c4a66ecadf17420ecc5c94b2196423372572cbc90b562b92c2fc6650dcd6176aee8778a6cf189c9b3433f81e60cfac0ec69730395cee3f3973aaf0b1d84bc255058d925412815c0252055524e315949289cf1e3427347838ec21e0ab0cc7692c315c8632c97209dab174476a585b81ca20ba7ccc6331f31557e25c955eb0b346748c984412329615ec23985930ae3402c2cc35506c23332c2bc35919792abe3298aaea453124491453138ca2186a2f2c7e70bc93f86c0687750eee48027d4cfa91fc14c46988984526260a747e952f9b05a145428b9022a477302460884af18254236131885511313ea697c8fa89f771a2c23d4fa9a11a3ea414f8fbaa11b0aac8464d4f9a9e48ec2548d2ab0ab18cc35a4d4fa476353ac29c1cf0b31229e47488a6a0e701d42c781689f3f3e7c1509072b0a36144811851b2029614628f851d238d613e37980d8b09b1bc406c584b9a2215a468e4b47968e15bc5a858498ca6) (q (ReplayFast.packedGroup 6 0x4844ba3d9110c354846007860b24215cde38d8599039e074cc7b98c2add358f401796e8a9431284c7e477d86ae1df2730c5d3166d36060b387950731126e2e785d30942126c69f44a1894e5b9a24dc49b321212840e49736893712840e484a7267612840ee85cd03fe126cc6185cf094e15742c6849d082228fcc7398a08dfb5b7c3bd458d8f9615346c0455d816607740eb85cd094e1f642ae840f085e07fc2e784a7147e1e3431c86350dfa3df22aec55d0b1a127224dc4a103ae1f4424d855a95af18f4210800f0c351b5e36b842f094512860ff84a115ae1f44730871b280939863e897770da613e40ff97471cc218f4210800f262539860ff9917321e437256bc4a103fe17342538853094634b421781ff09f2642c73086970ba2129cc8494a126922b5ac8bc5d10b9e129cb738a5eb21718f420d4e61882207fc73086390d0e34f2730c4f91cc63a7c28b84fd1bce509474b44a19cc2639c2504d2db1861c6cc8b44a1894e128c217885308ee10440ff85cd0b9e642c696861b0942645e38b81d90ab134b62e78d2d322b28fcc89c1fb2ae1642e208871b0b02186c2f78a3e9cc3639c0ff84a732161c6c3e897770da61b5c730861ab22318f4c87c63515b1642e3e88d7f0ab2125486b4e618d9e173c696c4a7147e2904a5084b912f512863c687d910a61d8423b861a83ff398425396e7094e128473081ff0f8a643cc8585d51a46642c71d85d51a59643e2dd95d7321b071c2f8590b83fe398425098e73216107c20d85bb09c214eac85c4a731ce12840ff87c52eee63cc73087f10cde2b62c79c60f0c2210bcc5041ff8ba6350c71d81ff0e6a174c6a241ff9cc212842e984a731e616ec2f785f10fe207fc56284b91a8163ce2e98d30b1df3a7428c8de4b1cb058400e58e3b1da63ba9d3d3a70a2a144427f8e5f0b02396a9d3ce5d0a12146c74885811d31398673093a7088a117c6d153a79cda11246d74e619cc2638c32698e49cc33984c7393a7086d628686e849d094611dc0eb8cef0c3510f6c508e5d087a39b2c50c44508a23952b17d8f31cb93986c7e8e6109421384a93d8e70836633a730ce6131f94e9e0049211a642633a86bc1cf03ae435c2ce4e618942129c6bf8e610fa21f3424a962f0ab1398609784a71afe10bc20784a131ce15643e587611b02214c23b861b001e4c8456c84a71afe639c2ac84a108ee103c2e78a3f1ac136060e884970b3912862e784a1320d35fe2ab855503ae1f442514d5b8ba2173c2e98d710fa25012250cad10942356ca024d6baa4e0fca6adc4a70f8a5b9a69ed8a10c352b462e985d11a79128625099091ab617442538ad10f8e1fc456b81ff0be2148cc7385d50ba2129c56c866f0c9a128c6934ad9b1c62b62568d9091ab6129c20998e70ba217342e994a126762b5c0e58d5f0d9e634c42984a31a7a28f42a6842f274e1f62250c5d1094e38ecc848d5b09422b44b734d5f8baa17446934ad7958e12e46a444a18b9a52840ff87c70f9217c407a8ad70b9213c427a84a10946184c2a7921103bd2b6674e84511cc12b463f88ad11ad612e456c4d5b894e072499d87f132152b666bf87351b012b5e2ea85d11abe356a568cad115ae1cd456c590bb21617542e884b91a4e02cc563590b8ba23522c84c5cf320f17446a3590583ae1572acbc49d093e1f34acb55a98b2a165c3e695a8aa03059ca804d5f8baa17446af5903aeae12726b5cad1097235aa3c6c78d0f22186ac80c6cf10a563fe01c8420b1fb174cc7dc5cf1a7d63e603a8480b1ef1f4424a855c9ac3192c3b0861a9abf357c39a8d60b1eb00dc0368098b1e7144472f45b7b11205cc45d88eb0b6d63c66d785191b1534b669787351a5963be6f185191d3163b6288851f1bc163ae46b8dfb31d3213481556a7ad4e135a23ac5d50ba201943408474b1cf633c31b98e331cb3a7422f8db6ac8711b4b219102b1c711742308dae9c8b4e1c72258e190ea1cfc9bb502b863240aac44c5d50ba26222c6fc5150a363a62c6ed1031c5d63362939424addf149cb7751038ba2173cc6644d78ba2174c38584d68b6b17442e9870b0a0a16d488184d68b6b17442e7879d0a0a16d2c6ac4ff1cb9633ec678e5d08be367ac67c45508a236baa43c5d10ba614243859487128163363ce85b4a90f521c26b58bf80ce01b4429446d8baa174433e846cb113018423756ed82e616da26cc5d10ba6039426c56c788de590e45788e6ab9b1fc42f753d78fe24f5a031c85d00c609ec0a987f8ab4f161427a84f10ec25592a99c5b1077e500aa7fc7eb0bcd52a60f694a8a7ab18e4b6393f2a61f1ab4a7f512b898644aa981c6890d71106603b8418a3071304058934522f7014c8c150f783f617c2875c00d2dd9409e007801901353fee981824a80af1fcca6e80569dcb3fec18c8303204d182677290eb21ed015e36887f300ae519438284bd08064fa410085d707ca1824a9a82b105a24cd40e880b923060d9c8bd824927e25ccca6990e0a307196421b4fe5a7aa0872304c40306ce1822772cef31dca110477346098fe6015ca3286d10e0a3ac425e840327d24c3cb2082010bae0f94c6c8fe5268a0b440eb80b92f8628d4304863b23065084aec95a72815460e10081409fcb0924b8180b903be4cd41c38f0899df1d942ad40578fe6537402b40b58712573202bc3e50bae) (ReplayFast.packedGroup 6 0x2cc26080daa8ff16c40f3947e9dcb1a441c482969a2f3b9468b46838d061a143ec591d8b5a2ec2bb2d6d72ec95b2e30196caa05f41ac8018303205d646e187830724f964663e293b6b22f503c30d86892669640ead792f132055afe30296beb22302d41fd87d8b21f05743cb590d91825412c83c0fb26b1640e35582d0b1f70f5415f5887816e621a977d1150ee64462975d2ef25d563de25d8834b1e707bcc458142b1cf56bc3554bbf8ada157c5df5247a48e13fc92658e58b0214f2c67c0b3015a11fac52c2bf00d60ae2c50c7c50fa21c12c2dc50130b5621e23c8852b0db02c416a44df89be1072c16c0b30d9e1304429580783ce16942f353e58d120acc8485111aae212f40e488530d0e4d223d2c1eb22211b963d293e50dc952f609690b8a8270e7ca5e941292a3254485782a71fa542f63b490bca1f7463c18090229a2f345c87d4e679cce3eaabf4d2031faa0a948b856158f260e72adec3ad05b656f4b0a95acafc70da4b50442989025ddc21457bd891645eabbbc419291e11f2baac071091e11f2ba7c60f0c0e19ba2c3c58710115d1e124932f00964cd2b9bc53130c95ae6b7d848b2642002400596b9086d5b4e2458436ad6f18f43a752198b0213d2812c303062a0c648125033a0660c041899218a06740ec17d9032ace31d5c2b4982cacc70dacb1455a9829e0ecc0be4f638b563d8aacbc6cf0862128aabed7e3281555ee297874a963b598c592980116390b86170964eaab718cc37b86b09083146ca4042e187ce0f9415a9670845316049a7420781be081c38680e310821fe411482e09d9f183c30386728bb7176caad4eb58c0e1ac22aec1f30ab913a629f93270a7905860b084e90b2d197629785fb8c7a1082179c38305e506ce3178eb4819f039432e83130bf63b3a064c0c90366033aa93c7e51132226c49a891d314a1e02a50c5130a22408aa18c7e302a216acabd457f8bce55f42bf53f7860a42c29f6d86d27d94e8e3f9965aa73f180c307874e82470eb40915371851e01bcbde531386c24e7a893c24f04a23c4277ccef9224d1d0e36287eb275a12ec3a152218fd64eb425d954ca423160c27750d7ae9e2e1a511ca23143e0072823c66304c535fe34384809aeb185430586b89ae71844305866e9abf357c60b83a717ed357e1de83a319d5356e1079311139934b65e297da9a37067c15f4d179dca488418090469a2303c42ac4d0f8c6633b43584d09aa4a0fc2676c60d0c0a19c2668c6110c1619c25e2c6150c161ac25cec60308712b6630686050cdd29561079886945b4bb4b909618928f0fac3f886d10fb1223631b864d0ce522163158e85292521ee012805a872304b41f48390905704b41f4876907231f641a5839122b51c5636497548cf719fc354417782ee3e5c0ba8fc489bb2cd469d85b11a690dee489966a86631bdc35b432f840e4fda18ec0352da50c6e3f1835d128e2264b5b889684a70394286870b09b908b631d967a837f131c02b84c8836f00dc04c4153845a0862091c35305b61d643c487dd0e6e295443d893112860c7418d970d0ef61ea43d3802f0a26187c091888d270a0df41bd81bb02a619fc14f88850dc20424415890f0d49048e39b87890fba0b6c1a98a5512861e9c34b87a90b3e1d64498877b0c3e196c43d831d2e1a144c18d80ff036e0cc44a3831f11020cbc96395ad04a6190409081bf0246221435e86e10cf615c456c8b4d0e2a0dac9b84715840a00bc6848d1b145a34445ce87c5280a575c2688d170e2a16ac420882902112e7634b86fe969b07ec0a04ad995b242ec1b6943095b32f145ce8ad78fe61bfa198c35305b60cc252ac87d1112601a36cc7a70f6e1b9236bd3ad274660422f7c0a5101d17361f586d90fb1126ea1d87048823193421941ff893607fc25398cf082217bc31e85f1038a173438d85290e8d17be24d841103fe16ec3a544118822357a2e6c5990f8617ba2c6c16531c915761e79550894304bca30449b882210f62ea85cf1a511046c7384110f8a128421e849b03fe54543a344a18ba663ec21e849b03fe15742dd84a08abb129c87b44a1b1ce1d1a21ed90915a210443f8849b0f8a07fc25398e70e8e128421e8ad9085e19ba250c5290a5e64342ac449b882215743fa84a103fe1c743e2872b0f7217440da87b30ba6129c24d8d751a1e35cc87b859f0b9a16341a6835729e233422e6c5d10ba60e7c1df83a7169a4c24676458d8f525494bf4455d8b9e641c250c55d08221f0c0ff871b094216640e787c50ba6173c2ac8d3e8abb104425387c303fe1c6c2508599038a17c2250d5270b761e0cc7e449b882207fc38d84998f8a5012208c1ff094e1284a5084110e361c5c24c849b21ae156224dc1ff0e3617346ad8d2c893307fc208871b294217342538d2d092a35fa208d8e7094e52842ae84110932128424d81ff0b9a173c2c68a550a5e633a208c4130822103cc81458da1ba63ccc50878d0c3611dc42981dd0b1a1f622aec4a1321112662e784990942641a24cd4a10942126c0ff85cf094e1264ad4959708261c6c270854d085e295436b855d10a51b5e0ff86d326262b5cc874499a942128424d85cf0dae074424c855d0f965cdc2cc46d788ee528425081ff0b9e129c36b92110e3228fc208974703fd5cde2708d34a42317340ff94a12e6e129c36b84770822))))) (q (q (q (ReplayFast.packedGroup 6 0xea44e189e1076227d21d4c3a9075a0f0c4e343a993ba0ea450d437784220834a1c4371841a5082195c54713010a8e15189df1c362f14cc784ca8547277c19582a30f5e12bc1bb84b1331e261a151c32b331a277c1518211041a083c3d79641059e25bc3e887c70f9a07440eb95d3073a53744bc81ed12ea0dc44c5897332ba0d3ca5485a30b5a25fcaeb898286e325e44bb83a713150a8ecc689df042208341079641059e1f443e681d12ba60e7415189ab13520dc44d343298d664c42151c9df054659043e895d30f8e0ca4a6e89f886f3156c4ff432993be5904106820f05460ca410887cd059e07441ce8a0b13c60dc616d918486534d8cb2042a38656173ccc689df1c36083410782a306f20dc4c3f9641059e1f4435e80a32ba60ca44fe437185460844107918506e2459a1bcc377331e26f41bc83a714d50de605381eb041a083cb2082cf0fa21af43e681d103ae574c50297990fde0f7445094a9113a167c4648489090e108c234855b0b36296c530875f024e3b52151c9df06560a8c108820d041e59049d882cf0f9a5eb450b43779c36083410793b114a10a8e70d82a3295a61fc5079961149a168c52942a39c36083c1cf8a55141e0a8c4e38a73057201ec34b94c68547083c1bb94c705460aa484a4377841e0a84153909486572f144ef8e1b149e66344dd998f14ca1b0c2ea8211041a083c3d79641059e261425787d10f8e1f3405181d12ba60e745018a1506525374515432987c20844106820f0fda07a48c29167225a0ddc1bc832906564f8acc7c20d041e4ec2cc6c9df041a083c9d8998cb15f1f8cc57598d93be386c3d7998d331e12bc4c384b114a1663e10680a0b31b277c3d78bc5041a299405084af978a277c70d998d095e2612cc6cbc513be386c25d84b3149d662ea0194ad095f12bc4be59898b6252b2995c211041e4caacc3c3a7138d43e60f487ed21f166163308620b3070d84331875a94ab08441078395072e07443e68a54b30318643058748b2fb278c4fa83a713c1386e05e86db14a92f164ef820d041e1ebcb2093b10f8e65f4a4e8bc51c3665febed8d5ab2fb277c3d7820d041e4ec4bf58bc51a5a356a70dc20f1c36409a35ac6150c161ad41079027262165ee25b954ab2f3083caf54f63841e0ae415b869700f63d8acbbc6972fb5485694190e506064852ca6c5ab329941ae108820f079a41aacbac20f2ad62f1415c596182ce6582cb9c60b0c321d3aa5cc7e92971035e20681f7022e548cb11808901ad65c620680d928be02bca7e56ad83ea17040d248d9884a230446c84890f765ab2cb7c2e507392a1e5468a870ace2a22cb6c399072a1a447f85675816659d2cb5c19d287f01b4a744bb5a87e2ed2cb4c6310c4642b2cb3d01b29424072cb2d865028118063f1860107e15c06a749468a55f0ee45a0529da84226c294dd70101313dee90791b49edf3dbc226845f255d3dbe7bd84451edd418e28a84ff253513ee288850f09f64a720bbc17720c5658e1d98c909577079c0f281e315756586108820f0f2a0e72cafc1e503c625e2caec97512f225cc4c589772c8e2602cadd7eb14e52d2e2e58596961b2c341dc83b716952c3665883bf1619033e0b880ce8eb71fb43ad57fd8c661ac287cd0f93021550e25d9542918b1b24462506d8fde41b205ac2af0169515605384b128aa5e22893c08304e23ee277cd1271df11cee39d835d2ff965663c393309f6b0d342014f9f9f6a3e7aa33c66706b2585a836d06d28cd57763f295dcb2af0f2c8355919a2ba426c14f919ea44307ac910574987720d744505447b2324dca928c3612e91491e1d9944688270ecc0a780ff02f51036209840ca08741948218501253540fe27d903e8e27491c28a84fd24a103a638980e8a85707bca1581a2b2ab131426780b30949654e15f82bb07920a5a522c7ed0dd5104e209856914894996a8085c6947749d427e92648827104c51d5951ad3a051ab48d6913101653e1288f0eb29b07940a8817ab29760c485455a183aa1f6298fc2ab21c53f661558fd885c718c4ad040e981d20dc4171931f27f965263168627254541ae0ad8394920318c44804c89862a0c4c8354b2599122c92905d20b06064952742d35f0b29191e36f84830999103e012862b1d0a08620a9c64702a51036206840f2399651e3188218845f191c11758458d2e6112a2dc19f0a7940ce1e5945aa04b409481959458fca029c25986c30cc64f6aa44c33d049141f60fc8367025a64641a34ebfa91241f22f1cebf0bc5650e3e18594b02b20940664937a31647f418190aa8ebb4df441a875c9187532c4618936820b041439f9752a5bb15c4c0a47ab87661eaa94fd2dd253e14249744413881e104cb7f59418d9e1272c9fd5752a12237a999c0bd2665516e984945ab27b544cc3281a4b2774c54ad7577596be5dd45b6593983de57d2644c3bf16392c9658e8b25191164de0fc87f306ce4edac9ac5b3167564ce3f983d4976f431c5e3856f176d431e2b8856b17713fd67fa831520653fd6863900705fe3fd2863c2fd062e431aaf3d5e70b9564c615883da995f15c4657592fb1a613d2c96d71107164fc2c95c7f1293964a625b99278ae20d74b40545d879a5172c92c4c10e01648e1b39438b2431f149b944678fd619842b88466a00b079c2d29004b23f15c4333846681b7) (ReplayFast.packedGroup 6 0x4f3c0b383d4a29f00d40e9818303aa07140e892fd279a0a640768069039e083c157914d0d56452c02a9063086615346b0828702d216542998b2524fa3d44871994922a9452e3c6839302d1441e7778027222e09f48835081806a4f3414c8eff849a3bfc8a59081004e3b54221884b229e204c21b803d00b54f4e0e7938ca79b01a4bda4215840a08529cec5bb0be6071caeb40d78226035a9b6c55f30154da6328989094eb0d7453a964a881b1034c795363881a645a9adc40d2b611e36206878c9ac310346b0458d881a163224dc40d0935055e2068156a69b1034c45530f881a4c3a98dc40d2b014c0620698369167103445950dd881a4372946c40d25194ae6206950ca4231034b114235881a08d28acc40d2a45454620695d8a29b10349ce5149881a503a89fc40d29e544f620694fca2771034ab1512d881a4d6a891c40d287544862069368a12b10349805087881a4f32098c40d02614216206931a8d77103435d401d881a007230dc40d0c3541ee3309636a0ef1aacbbb8fbb318d17e63ce85f8a0e34fdc84c4a5d8422083418c907694af295c2b8856514b9295e533856914ad41ae3e68704a0c7074cad04a7383ce29ca535c60714d5402e0f483f69feb14448314a458d8a29127f2c75928cd2c961f68b249fc30e7c7fa4fb98fca59c236bc1ed0dad296e05394c885970b2c52d4a6183f62982462c56511893e7e9a683a89ec7057ccb74ed58066651a391c72324213a36b708dea9d1702ecacb42f381ee0bca0d9c02b0365210631688409d131fcc9c44e8783d260424a3c5d7128d02d603580b48da71b4cc434ddb83fe376a711c1ff1c4539660ff8e589b5307fc6d44e8383fe3a2a73bc1ff1d1138fe0ff8e3e9c0f07fc7034df783fe37da724c1ff1d19386e0ff8e769a7b07fc7414d0983fe3a1a5e2c40d05820a8ca264a738fc2562a535c60f2f5d29961a68fe094c341c4ba14a5b8d1a4db252ac2112f9d2946104951c949b0e84c0046538ca64ae250fc7e92be12826a4793d294033be483a909b04aa3b724fed7bf214926e6059885293433ee414d8fa286ef0da41bb43a987520a641078d7522bd20ee4d085b1107526864ce85a3133d20ee2d58a5e87ff1f8441d43ad8f0a1e1c3c497a886ff22549e5889d07c602940f48711065a070a13ac37d04ea0dfa1d4c3a90422083c1d683ff13ba26844dc83bf072a056c4c749a187fe186430589c30e9226848da475f8fe25b9a1ffc3ad07fe08341338a4907521d7c83589fd077265f24fec75f0fc60d3410782b90d2e27944d089fd0f1234243d349fda0d628324d0c211241d1d7e1a68a010ebe279410782b90422483c7df8897124a1f8c34b89fd0f4d1d7e50089910c32182c3a4875f134128061dc83bf132127fe3f8939493fb084410787850f120e5c50643ad875a0ea44f18a310c32182c51787490ebd277e09189e290c307fc72443ad8752272453983a914620eb44bc8093132e0f144f143ad875228c443083ad141521860608a7320d65faa1ffc3a907fe21845188a0b13be0eb61d689e293bf0ea44ef89ac90c326c41ff886113bf0834450d129114242724dcd9871391264e0ae85bf2981218652483a7141912be0ae81ef2b950ffe1ff89c1149a2824108820f072a056c4d182a304420ea4518820d22520edc4fa43ff8422083c1ca815b07520ffc257899707722642257c2a307520844107839502b60ffc2578a4d13260884cb083bf078a272451485ab13be0adccb0820d10c244cc30586150d62171cb1997ea90c365841b782110c1608341079085227a448c8ac89b922a21a0403293fd10c22174805884328f23b0c8a649df87520efc4e4820f2cf926e620686190c1618543088d3c932727e41df8992895f26b41df898c87ff0ea415184af07fe08844dc89a4895f0844107839502b60e5c3c28a4d32c227e44e28a01132607942d589de87ff083483d82112276083c890839502b60e5c3c28a4d32c20dbc1d483ff137212bc1a8836d228126e6108820f072a056ccb089ad137226343f181e51ec5277ea1889df2a5912be108820f072a056c4c8820f04220e5c3c283a9095e27f450f81e52a5927f6cb086018b5628f2257c20d07520dbccb08211041e0e5c3c2839502b6448489d907b2cfa0ffe4e489a513aa263c1aa85ab03ca50c4300842700560c0c3178fe51f550ea6108820f095e65d4b3189ff134a0ea41cb87c307fd0ea6257997513fe0a8c4fe9663134a0884108820d138e0ea44e182db227527f63058615095e55accba86b3130e27f24ffc60b0c2a12bcab599750d6627fa526c211041a083c1cb83950f965d1250bc9c313b2048c4e349ff841e457a4fec20f22be2712257d663095d1d7e39b91b4895f12bc4d8875f0c8b083432249df8d2e01ec15e44af8c161854106820f095e1acc8af89a50c8b3344a1044af8fe612bc1ff89a4895f1914257498784220834c91464587520a8c1088019041a083c0079957072e0e5404b87cb039e3e7c1a586451382088450446458546261c1e3822113250ffe15186190422182c10689dd03f20ffc4ec874913860d9c39b89c5044244fc8a482fb210d09d613a8644930f084410789a5078e0ec44d59957131922861288f128ebf1fcc200995a895f0a6400c800f2aa6025ccbc448780f665da151c9df041a083caea82a28753)) (q (ReplayFast.packedGroup 6 0x56cc1889004810f01940bc808712da04444c24087810e01945208019001e09c416e83ed106e06bc41188f913324df452441af83d60a8c0528299019a09cc11781af106a2922139c20d04e50b761b7806507aa0ea2139d1350dee0282138c179147d08be4cb9503131906be10189f512c654fa088c973106a262a043c08700ca05e41d4839f054625b44be898512e2079c0a782710222237c234886d10d223ec464941d11165414a9087ad0f0a1e2c2f385e91306167c2d785490b2a25fc2708980810f01940bc82a3010e293c4eb899f04e2078c04188df2a1254f2043c01900ca003c04b80870546083c4cd912713a1021e4e682a304e264fc041899880cb29241d4806507960f3c0bc801905460b0400a80bf073e021c0d78a4f13ae28544f9827111be21a4445974d05b6261c50141af87520f2c1e781f307ca0844106822f141e09cc50890bd13ee0b740d7875914310b763c38a1302ba45da139c3a907960f3c1178a0f0c32006c00c86150a8209cc0d787850f0e284c23f94cd0ffa16fca0f42738eae28620d7c2a30d921f840f585cf07c6240c48288f3103a06ba117ca330f121f842e782a307c6084410686c9045e21b448288df04e20b744e990bd04e50b7630c860b0c2a18443ab89da845f0a8c3f081eb11f620940d7c8c92f1220049dc408787520e7c15183e3042208344be898512e225dc4b985d50d921f843c4827111be21b4434886b11f6232444587c12a0a5d34a9082db035e25d42f490bd06550196520817907520e7c151806512fa26144bc85d50d921fbcc0594b5295a227444a859f11925564a828469131616b42d1897f13060574cb0859712ee1384195964880cb01945188a6914a60a8c1d4839f296a227441288e511922004c05406585460dfc51f85cf0fc2019451283ad13f21b2416e40658fc205ac1d4839f054652d4a5694a3113a22542d1882511924f2c4728a33004201ec151820d041e5564a8288df23de0194b4388bf1016206c1178087226a028437b931086ff0ea41cf82a307c61a045158a4f0fc6175436494a33102227444a889711924f2c492955911be264450a83cd265665844eb878514be0a9448195c90af60dfa4c8d6490eb2299a340c2a307520e7c340980b296a227441288c911ca28cc400c44d2a091a060f583a9073e0a8c512868114160f34cb089c914525874a7688f311f24f2c41188df054a55d2340c9df145d0b7615183e30422083485e8a27145e159c3ab94110f4909ce4ee8a17138905e63408a40808b053c0f185d5054602941d4839f07c6080c065880f103a207c9e5888911824f1c46f91ef270a5564ad4817904e6011416e85ab0206200445c9686906f0264bed46818d0220dc4f2470985461b242ea899103c627d41d4839f07c60f6c1ea89e305320dbccb087e3270227c444e8895112e1e1c2d58427116a23249e58903124a1ea431394c52a0a237c321870914a120de30586190e9220da51cc269134920de10880150c16184400788371dee5fac99084371a2e3ff451c86152ab665fa51cc441200120de3f883a9073e0a8c00d80150c22003c07f811f03f610dc2f9859f0b76149c4bd80a52dfe28e45198999147a1094364815103c6122441b817a8d03356c520897b075266041e78615041a1a044f1940f2fb6409c861955b04d1430e1d48211218654c2813c615041a26b48139420a81f1fc4bfd83a88d031a045245027aab60282340c2a307520e7c3f194a33102227444a882511924f2c44488e5004228cc1d483cd053205ac1cf82a304065564a8288df23de10240328681008e28344f2966b0f12205403187f905ba0df26add0271aea356a9fbd49712ed4f4e151953d2a16209450d892125e94f3e8428140a0df014483752a38b56619a8a7c7df0e6e0d743d395250d8d452e04194e6a28f01dc3498292a20f0bc485950f3867a1daa85ad0e9060a42d2873c0bb0039437e0f595b4a10307bc0e781a31f7f02240479084895f16fc2574f89812a023435d4f5f82a252144718fbe9eaf5c8499b917a8aff05440f3857e9e9b12ec0f5947a9dff1a1c31d864d264200240058439090235843c6936104592a86296966891e31844305867290571844327864d00aa00720eac1d5105509f60c181d503a607440e2803501821b7c33595892cea130c37b9477279a0a649e9826511e24bf4a8184f919fa34042b88eff154209f277dd90d106523c69e98265006a01a4076958928ee1bcc37d86f709860714b3a866b0cda073c06086df11e23d5c01a81c503a2074c0ea8183069a129c07681cf029601ec97e8efb1e9a0e7c3c1861b2f26155c2708f5f13ea29b4c938a689ebf1f8c41d94a913e655e44cf4f578866295c969801c9e9b01a40e981d1039e0ea4b47801d0c36452c02a85db08653bee01a81d3030607540e281d125fa13e41f693cd053203b403481cf0c2a007402a84331ebe3e24157914b050e418c0b4854d0b2a14cc5928efb1e9a436c86f90e722863b8a7a6cf4d1e9222948aa4f4d806611647a68f569df73bec22c91469f130ae434a838b07a93d7e1f68aa1a79e1aac0b38aa091e30fb401a81c503a2074c0ea818304ca4f3414c947721024bf427c914f057209f447893f7277509f6879827d25463d7c7bbc62b22a909f6318803322aa3ddc13e8f88a1e7441c87953f78d2a) (q (ReplayFast.packedGroup 6 0x1b1404395e3301e591415289a4808f0844106804684e70d6c1a789a884e3084412bd1a121360c0c8be4203897a28fa0bcc60b041a18443378268819707ac065414d8b563d7a080cedd00cb571c7874047a24a41d41819138808b078c4a7401992f600642568a3280330a8c023801900ca01140f580a50fd61b1446588c1104e23cc48b80cd275a118c3754045808e01140328a53003207ac15187eb0b9e1b14a5290c50202095c0a69495293e15e42bd8202829b0a8c052814d1e9a113c845414d854609c40f585a50af215ec0bc9575029a208c47c971482f310240f582a3014a1fac2e786c507520e7c1f181790e865c54a2a861f11e654dc0108043279622244818e6704ea0b120bcc4230fd6173c15186c507c60844106844b0dd64cc449089170ea6151ca0e93cb024205e4162427188d607ac05287eb0d8a4f9cc9f886d279623ec4128917300e0334b2686eb0042187c7354257803201940f580470fd6177c2e786df0546083c910954d0bce15e42bd814d00f6080c2658fac8407108c15186c507c6084410694eb0dd219dc49087530a8e50740908179865a0d2c1bc414d854602943f594ef2ae904060328047008a294c86294a500320a8c3f586c5020221b449093e72c9a1bac30f811108964882088c67b26465a1a080c2a314a607ac0528825019a23ec0a693ac80cb01144c5406389c2155a022c04700321fac2e782a30d8a0ea41cf83e3008a25f4031998b301652d40f6983f0b5a168c3cd889d112a25fc4c1890311921d4ca8284230a8e57e44c04063854625e4032896d26fa23e448e92f512e204444b9883512ed011600c81eb008e1fac151804500c6550c05286c50dd2248441280cd119201eca4a85b1293e1b7c3058615041e05e4359931105462004080417983d61fac1518063014a1b143748921104a033446494950b62527c14c8101029b1134862406380c61a7c34b82a30b62433403d86c50eaa196c0f587eb26fa54dc10697db1471018e34f82a30d8a02943f58101029a52fc15180a50d8a07ac0a6886d058a4f9c34c869d0d3e1fac2e7820d0cb605e44658827019a032c12b804100c609a44af4179a18a113c86281eb0fd6112ca2a4063911e0ea41cf82a307c6080c01082571cce59ac3c48815120a018c13a414d8d321a7c0f588fb104a2324b0e80cd01960084a5280611d7504061d4899b144a0f3c4e8409783d6029444e88fb104a4eb423180cc808b0a8c023801907520e7cc0594b5113a226c412891d11ca118c5224019808e006404b804512f6006c00a800f010e288a04bc047139a1b7c35a4045808e01141d48097079e0f2c4e682a31492525c50640978dbe025cbf58d2c812f1b7c30580190c2a083c00780970652263a032c3a905460f3c1e593f712e1011615180470d8a0194022897d12ee262c3ef810112e6261c4ba8123131104060a782a3015617541d4839f04220834caf897907ea227444a941d2796592409082c50ea60cb41a58974808b019402381e3008a020c9e94045808a2732043c2a3014a1b141d4839f010d01160238065020228cc0f1804514d2546c4e086df041a33445369135328901162ea81e305461b141f18211041a1f7c0a68179029e1e24a8d896b13e6011403d97db0d2e53acc54867712421d4ca0e8121065a0d2c50141afa046403c1818ff282f3546c50a414d8dbe040e32289b08203006c00a8019001e288c1d48047073e0a8c05286c5010f6214243964480cb2924032897300ca05ac15180470d8a02949f089cd07520f2438489e880cb011ccb082a30d8a019404380a527c22732043c7df07520e7c151898312e21e1c2d5869f29064bd2032c0470fbe65841b782a30d8a0ea41cf83e305320f24caf806512fa260c4bc85d5015605443c385ab084e0fd4461869d113a225445a88c92796240ca42950511be190c0434065b2c218041b7801b002a006400780651445021e3878a5080cb0a8c05287df0d8a0ea41cf8203310a5914c40869900fa020444e88951072209446493cb029a23949f382c5008250344318805080e43144b4404782f201940438103035e28fc14c82a3014a0ea41cf81eb04e609c408083c913c2283c50d86c90b624df495888f311ea4f2c46093c72ab20534af091ef00fa02044b282a30406011c402886327fa237a080c1eb0b9e0a8c05283a9073e0f8c4b38a2514161b24cb08a2914621c240a885a526fa1f841d6810129d909c61d4839f295a16c42d2827084e70ea41cf899532c20f244d18997107652b20d7c103010e01940bc82a3035e275c50a899f010665840f1953d14be29a440f8151107608be9e398b2835f0064032800f012e040c04383a9073e083c0f581af131e2654cb0899d13466114a7641af83d60a8c0d7822f010654f441188f926fa09c650d996114c508be4e3996113a906be0f585cf054602941d4839f07c605442d281af13a2258436489dd13864df43f094ed0f0e040695895b311e615fc802867d12061cf408041af83d60ea41cf82a301063afca9e4103810e01940bc83a9073e0a8c1f1896d12fa25744c2897703ce175405586c932c2260c0a885a5022225c44c5897326fa1f84a768787256256cc479857f200a1a8434d890302031cc452e846b02060404321832e822365844c185a502a20ea41cf83c912f2262c4b987ef2952) (ReplayFast.packedGroup 6 0x361e0f791769ad3490c18c90349acf03bc5054d5b8c761ae2696d08512bd330601b809a98673c346198644954b0ea45524cb984962054619c15b2bed2ece37b80d897235c0c1238ae38e8a57da188c31121d12a9689f839a950b1c241254a6d90d2026a534c745013d299e0ab81de94c71e743d191b4945328a48384a5f861a0c448584a5da10a20b2146c2e5051a0072529c35319812946b628bd517b2293e1ab8c9e94934bdc8f3410f82e6043c4254a438b1a166251ed5652ee128e63c6859494671f143e88702821f00a49fa8819021d28c60b481de945f0aec1c382be94571f3c2cd4a29863243ea513d16323a5136e317802f09b52896b03919e94470e04adc45f9a70617e250dc6bb0aad28660158084942f0aac33e8884942b278c64f41818cfa06024d1c7591345284e88592d70606489a14ecfcb214a0a748b34a11954a2aaa507c31924f928365f184a917b9282e3ec82ee940f4dcc32586728b2316448314a05933619cc325839094070e4c14a40e993c64b2c913917924da03a496249fba11a0fda4fcc78d0b3527de339958510020f9c14b46718f1a19c24fad0a920360c048c449f1855227a61538fea93cb2f9c5758bd917c649445ac49e38ae215a465a49e187ca1fcc40049df86260c5481149dd8d360f9c1ea49dba05e0c64180922e82bf058c0af801c93ab2a1425684b71765274e2a9958693a314a4c8549cd900a57da4e4c9c70e0251dc06c49c79fc603624e2c5dd2e71270e2609348937f5d442b685ad25d126e65c18b7f2f462dd24d8c6c53025268e11083592575267e25b906c933b07c4058867701a9266e1f4812d03bd266600b816526be16721cbd339072d265e3f381eb00b2647a4cac1f70162077a4c8d025216a3fe24c7cd612c19262e1c0938e931316ecaeb87c50be51a062d98680930f013c02581de930b03ec3938f8e9307149c2b94981860a54ea4bfc80b0306077a4bec6d107ca07f49d180b1289225f40ef888b2e063ac456b497da95e55ac3f9838700e63c2414a958528c925ee1f2833d067625744bcc07303bd25de0f9815b0796068a4bad0b124020974793497388fe11f4347859892e3034c39e496f9fa23f1c22d8eac92db059c1cd83990d565694a80496b8fa219544dc84368e331d1c4b587170e321bcc37d869a92d761dc3a341cd839a41ba4b4c1cd26d1259e0e68efe92cb07349a14963839a5d92341c1cd0d0525860e6992e92bf0734c9c495d839a6442206c1cd081924ce0e693708b9b07342e64391839a0e42472c1cd302d232e0e698d09187073488448ad839a4d32445c1cd2e1521a60e696d690770734c694837839a630a413c1cd312520560e68ffa9017073497e4805839a3d72400c1cd25911f660e695548e8b0734afa473d839a453207ac1cd01e91cc60e695568e1f07349b74709839a508a383c1cd21291ba60e693608d6b07349cb46a1839a4cfa34ec1cd0e0d03ae0e680ea8d3707343ec41df839a077a12dcf6904b517d62fa8bb88d031f74bb34677839a023c0449085012607bc1f580b103be64e40ab8233205919c60e698d32c4119160e6906f086d18061df94a883b715946b441cd83b6073475c8e3083b7076c94a86008c87181c338461f8e163f5a300c1cd1b0e38c22ecc6390bb102a613280a88beb2efc5e345e7853e19ea2d1c5a315c5176634482b10d65175e01596588b4f18bc18198328aff0c5415482171092211c48a890f0e8a17fc9ec42e385c618c4456973c8af715a46b3454983da159c3ab8a748a8f16b42d08c3288d72b3c2d18ac6839b073423581190bae1764243c4871a8e354c2d38d34890f121c2d685a11a99121e69d85a31a6511ae2eb85d9080f0eb46a98d470b562cea1d6c3ad1682168c59c43ad8b4a3c1a13ac27519410dfe1bf85af22e90dfe59c85a1166909c61388cba86f300247504377883a106c0048603086d0b0e05382c2865f1cfc2d987a8865b5f7c891849b0e0619ac987432bae424bb2194c0b701764542190c63520b509d6bd28c9a84e32c442d58cb8812f226c48e87df0d8a12ec04b86ea84071f8ca51401980322792023c0832bbd0066106801911e24a7200cca4312f60ddc13a804704e20064cc08203322a0a8c0f587e7096e15c42f488f910464c62101d503041a09a432d87592c2e080c51587f106520caa101c65b0eb2585c1d4839f03d25c6c22f820306410caec898a6886530ea41cf87370fba1dec499893d124a227c8058a2b075a12f40fd85f50b3e505213ac047003225d4a818a0713f20ea41cf99133252280a138c047042208341a69503287209d4138835d13f109d618f835304e109ce3f987c31f3d09c6503834f145d021e3179154808f011c0bc864512dd011e108820d008e021c503943906d219144df4087810e0ea41cf82a3042208341389439069a0da46688371135a26f40f483ef0d8a226c48e84b9302509c6043998102f209d2043c047130e27ea023c08733020a8c023822104e609c41b589b084e7011c1088272864308448c291e906064292043d981063e0a8c0238221010d0b767d18fc106063f5213ac36d172209c2043d981008e05e404384b9137909ce190918f061e4262043c2a3014a0ea41cf8275044227e450281e904e61b1404395e3301e591415289c484eb0a8c05283a9073e26b44de81e904e6)))) (q (q (ReplayFast.packedGroup 6 0xf0cc129820933b19b44a8934b133a0a64139915f12a219acb39900a933b0a644b58265289209cc8af9147305a2544b3096730cd6034ca3b8c33133925ae4a88273075209b4133866d0cd6270c37b8fe30dea1bbc75d90fd22ce08dc78383eb068e1a1c4b59738a2cf5a84b9c4a85a3522a1478949c384da19ac336826712a2270c9a5821f1b22402e0fb89c4950b11548d149cda3ea0aa485449c392a209b4a3b8267098245ec139899d933a268679d82a921fd26768d28f130886468a4a8c2992d3a56dc8be827305420e5c34494f5132a5d6a14dce03053637aa1e1d0a50536459a1e0c3b507820f0c59842a1abd6268415382a121111a1614c952f201519de8c88fc3054e426a1cbc951213a3f1415591b286cb1a1435c4343999634fc62e87151a5109cea8181f70cee0d0ca57829904e609b41348369072e562487e87011fda0d921cbc21f1b2252bc068833f0df2490c174433fb0c60ba43e3917907a61d1419f839685d3087c6c88a852e0a43ea139c1f72a0619dc14c866b04e65b3c97a42739386517c33b8ffb03ee43f443496a52b1219ac33696752a060d0c14c899d0f8e4cac1b483db04e60f4c0d0808f05d24ce41cb49c3aa0607dc33b83430532130c0688dbd07b60f4c0448189011e361c3a2908514ae652a1b2c21f1b222734758824b06ca0cd49a3499d853243f4ac48ffb139a2724b5289c31d965ce233bc343295e0a6433b94f501b202bc37b826904da0da44ce436583fa0d9440a52f799de092a805ce032bda370a4ceceb1049519de9888343841e0d0c4ce93552a0619dcc98499d86860a644ce4cb980623fca4cec1f729ea5a74058900a87d70d1ca2587c50fa24c5a1a1c20f05320d0ca2486d107d609944ce917887d70d0ca248cb9046602c41f581f70e7a051265cd5170687540c14c820f03ee4cfcb39977f1fe2598430686050c260e1c1a18369102a09a497b81f701a21bec8bb92fc868759841c08ff10c1a59cc0fb83432c5609aca788cb8a67f083ca7a80ad015e5a7414c90d522b20f6a657ccaf193d44d62b78c94a10718ac8414eb79e1e3c9c75b8f1c868759841c083872ce619ac336826706861f1437d83db21fa07c41a3933e86873674107977f2cc20e1c3818ad501a6437c1a19134a09321a4824521b88b2113490d54558cd61bbc37b86330032186c828868710a55136bbc81d710a5512e3b38346a87707e49cc54318ece53c2a11c11907b55046325864f0b9a02d49d8540f83ae1a9c16a540d80e65b329fbc3eb12ba002c00880172a1e4d6a68bd5d1268911ce23989db08b251dc68b53e583f20f949cd93f9267d4f8620f8144a7b3153434d46958d2a186a9e9d33f04cd4f3603982949f4f0f6435c96f50c261a147d342e98c360ba49085397a2ee2ef4ca55371a1fa05029b7c3e500d65dfc4ae5369a87a587a9b1c03502894d86908945ea69b24cc988511f8fca1e023c9c62d0c62607488f478f873a1e3c3c94d7d8c6a20dc3a44b499afa2d229a1c06d09493ff67fe8d17088611ca99fc64f10294ce61c0939112e61a52995cfb329f14c6641b883b0a794bf63b58ad507a54bde0fb92f5a1fa3ecc0a052eb806a4f32965cff113f919c6338869aa593641c9b24f638c9a33ba56ac3e70d361ad456a4d1d9a3a3d8c8124f9d8d2a358275bcf9d1d6e597295dc7cb257540168028932a0175794805952f015a077a595c5b11655489e3489226a58b0f9c1e852bb8d2a1d9a958c7952e454a1634187968d6718e4b5f86b2a4b321a404f5251906e4fca921ceb10d0a1ae4134881507165c449f7522fa6ca089a913c3890521488641d941ea30b1cdc5bd517d8396077406a517995ae0f6a835d16304953fb63e1906a9fd33fa43b98feca2eb0cfc1ce516386ca09b25dac1cd087102fe00b80be8beb2ed42fa514d825e51a4434915125f544fe4c38242a26b02d41c390faa24f437c884c86902d143ee38488149ccb399417750e9a10a437a3bec7590ef9437e06980d103bd430e3b3869aa17f012c12450b5a2a2050277fc08f1dfd425614c83daa05f45640a04d1d8d0a2b563c7861a8ecb176c3b2861a95a716c45844a5394a6347255bc75904170d4c10549dba05e276c85f91189563184c14a422583d6437c3da8224954f2b545538ad31562048c55b508d875a512a845c1d70392051a838d4b70f8e596a3c9c7930c3541160fc880aa07b49649754d6f81ea507a5a4cd6d1ade16c45a44ecb92d210da764cec9208a3b4c221904c9d933b2422d84411d953b26764844f20791d9e3b387630c3541be2c6859a8d1f1a3c34d5035ad5a0f6a816c36b04d9409e3b5869aa04b1a6c1ce87d90ed5402e1c38f0980e63c22802c38703bd274e02889d2a0033cf491b845924793fee0e581dd01b93fae03780be9f5b3eb47f592850eea49e27f5c7730eee49f27ebc7c90fae1bfa7e5c6bb2515111e7e58f55088e3d3a7e5cfcb24d611249384fcb9f96111e22384611e953f2e22792669f5b490c920877124793e7e34186b89ed301accb6828e9ebf1f0c1cc4f5d8cae5222783c21f1b221f641a086830c353bfe12481570262077a75fc1970316077a75dc3a901624d8c36894af2b121cc49f24e6b81a639aa75cc265286938c60358e312b393a86ab983bb077a2ba2735c03512e24f344c34e3180d61c3c0c7804f0e79) (q (ReplayFast.packedGroup 6 0x96ca10821f1b2208340fb824d03e225f4c9b812d067a4a14a57912b016208f44ca94f528be45e480583c312e2496451e803713ca182476483132af94a16a10897d067a09340f89721250a130c51e9286a50b5084126972101b21c047f18f5a92fb0934942897d06d94a16a10824d262a087c6c881f7048a44fc30195b72696438293dc6d1309149e69699150a4db1f2c3b2526986be2fec6025267870a0bb2929c07508f9490e4c38246a3530224047801ca34b3054608954b17f946568df8e3d2151097e12f8c24a3070e14461517981aa077c04781569a2b057468a51678eb245363ee80ab04421e24b3b511d84422f526f7cdef0e013e76301860531b242e43a282949e972fbc1108bd29bdf271c2294bf587662fd26ccc8370e992a96552856b0ade30d25fdc35b06c2327a1d2c3a517f52bae1df8aea9b1b447461b4d1583a6418c0ad928495ef0ee41db8af6985b3d4493c846124d9307e6028c1f2e7e30d21f8c7e907e1308e3e58f9c97d32fa46118c350ac630aa611cd150abe30b25f4cc27184630924f2c9e5193d11267aa844b1e9511165f4844508be11249344be99e9e49b4226926684ab4f0cbb8424f9b22366412a824f1b190d565f48c0506aa2fc26cccd911b3209446f751178ace28b45b35095843e091475dcd910e1134562b68c238ace308a552cc270ae23092195d28b06551ad630686130ed61ad22eec96917690caeb90961f086509ce19590bc84bf5d7c60541f19a2a097c84a86f71fc65ce412f8d1504e6425475d9355222e1bdc7fd95892ad619342ee8aa503e2270a75dc6f50c661bdca24864f1d75445e1398f131a2a097c7f191a3212a1bdc22a91a8a12b345412f8fb39fc6625a68ac25f053209cc1508689288528ae0e98a2a9a0b0f0458383bd16290ebe1d78b0687470e8c1dd8b0498b302acb3b48c59a0a331468a88c518b13c5e2318f169aeb0bbc9a3449b99ee602c69a427384e6097c14c8d751ffe3ecc3f99095093643a631d8452a12b097c14c8fb3313a1fccb2d836707ca3ac46ba827321d21a0c6ad90951cd6445a874cfff1d6235d40fb876b0b52425473595f72dea453284ad4f52f8643822d4c12f0b513ece0fb9675212a5624874829922ce3eccb27516784be43a47f1909505323ac40fb82730c8a3d6a874c0d9212b43a412f90951fc6130414c8eb104e6062488bd5f7086e4382874c25f212a3f8c26082991d6207dc1398fb32c9e1914870509584be130414c8eb103ee09cc8be95b72d3a191487085a98c765aca1bfc37f1a8e34d42d48b3aa1232b842d7961284b7096cb074fa9a7862ef27d3c8370e8d232e4658cef0c3534762e3945b0b8509ce12f86f50c660a641398d1d07ca596c1b38fa703360d9435c84a11f521ba27d3c25f0dee09cc68e93bf26aa562437a965b06ce0a643198fa69fbb427c8e3830323013476139825f0dde1bd431986f70532562487e8ffb28be26549aa9095011e066c6ba8eb10942484468e83d29fb30f9c0ef414982923c52139cbb304bf097c13987009f5f00d44054a69804a589a21dc051025e10ea4f8cfaf13e23f72513d363263511167a584451ea127f64ca947084e709cc12f8a6913fa60ac2248455144e22344db4a6984e6561414c8a6904be3fc4a24943d0c6e609a7e5c691052127a693d89e9222d3ea63098a849e77468c22c8f1296eb03440a2978312e12dc65c08b7516e22e0c4628b7c9dff00441214e379756602c5cc4ce19b8638dc1558dea95c742f44dad17b25d926869298fd921a10a3e913828f07ce25a414783870c890cfe22d8f2485d3504c7d4425f898613041398a6915c6618c7eb89a1295e097c3f9965b06ce457c06880d305320ba4a1089b5272e57dcb7e8ecb006e338212fc9a1305652bc8af8ae314d2034406982730532097c4cd812d2dfa062400483d122f260d4bc0970e84bf457c14c836d067e646412f984693432b8c7eb962b14d20344069827305320f0c7e58f3b133604b4805896b1dfe056c92c803713413bfe035820f04e60a64b309325047e08f477f89c393862c72805c38707a53f2e139829912fa1fccab5936f2cb53cee1b68f3b04b6611a79dcf11232a113c8ce4ae384e613045348ae31866457c47882991cd657dc7868a6915c651dc6704e6b8112023c0c490e89c07615cc8c4ae384e6561437986fb01a2034c14c96731fe24244a248e6b15c608f44cd94a71eba0e4c8314ae38c9e543c85c8ae2936f60648e249b581a2034c2538089011e062486f9177227e4214a1082a3136a295c4d48715136d0f0e035820f01a2034c260918307860a4c004860d086d357e84e91b104ba3c4a670ca271e76606422198289867380c71b829f1bd52a16325876a94d309cc14c917d2b6e5a741cb931114d21834346958515ae45e4b15956d100a0f4c058824707020d2ca10836d308e2892534d3110532510a1d8c2991abe336c1d88d0293870eec1e383af19c1254670b8d9308b638ca1e1c06b2cc23f2c534428f85220a3c30697a684e70f0c13989511fc6114c1e1895104e63f8c13484c122f643824ced013063246d2139c26912a209cc1d482990e0264948af80d101a645ec03597c10dfe43849a580370c0a027c7f8909104661d1498480f3003925ae8d88f13089e46921e1c99d0dee25444b5826528924d541398fe3150a) (ReplayFast.packedGroup 6 0x24c1cf834d03ee0dacb3a83d51b7a21f4132947711ba25ec097946903aa09f486f497b88224a2441948dd813e51dc0fb96750122022c38a80d1111651a413e9176911707dc2ef841114ae076c8429279279d1c560fb96750e2921f60fb9675013e0244045809300f61c04b158269094e08348bd9085279e559486f80ff1066059c1d694a9118a15c49e48b2e83ab43f451981d50ab51a5689186948bc7027c04385e301b21bdc15d97db0df61304253984f2d3a45f413294490cda0e7c1a681f706d653d407a8141015a02bc1ea91511dca0a1c0fe81db10675a0411e477fa8fe2c9a2f1c0d909825a74043809f0bc65f6cb1581f729ea050405680af22a26194329956522f609a2329c43503b6502a2f1c0d90982129cb4e95b722fa0e7c043834d013e1ab4357984d146a1be4a578269041a5a8446581f706d653d407a814121f6261c05683d522a21f2c9c981db211a08f20bec59f075a058405840878952021c478865b03ee0d3404f839f2cea194c03d809301160244a3b82af210a52bc997877f094e1bcc37d80d106da36f46be83c921be052c0a080ff208a03ac8a8816925a6108c20895d709c21d4c29b859f02fa1f9c2b885e282fb173c0be8aff16aa2d1459183e30d921f84a8f417d83ce05f49e488331aca6434636477f810e194c3b2c1f72cea51dc38ac1d52e71194e0fb80872b0a027c06c94f529361bdc056856b85760a5c1e4836c87e701cc14b43339e4244cc12890aa810f0ccc0fb9675013e021c1f9809301160244842856b22a204541b680af07ca1fcc9ee83c93156077c15a816930c658ac56b95d7104e612402a456b813e0fcc0458091210a4352261d7e704790fce04381f729ea5a7405680af216902c62ef80b0810f03d40fb809f07e61c047eb808701160244068880b279d021e1f98fd701ea07dc0f880c12b6e526c89f85df0b961d2c04343f381ea027c1f982b5095355ac1b643f3813e1abc2ef85cb03ee07c406080d922fa6134a7a949b0df202bc1218fa7010f508484890c71f0a455c889808725d1076e2b5857103b50cce106929c84ab539404f423d997a314c67c871519e906c65928cdc81eb07dc04f80932ad25a7405680af205d035e07a8960816313742d685af1681027e445978f03e202c49d18a5101ae130c04f81f1036208f4bc78bee847b07dcb3a80d7098607c40d88c1d01624e8c6008c35047a095432d8a1f12762374a7b93c3185506c606b84a701624e8c0f881b081af02c404f978b28be036405680af29f2454406b96f6813f027c0f8979703e2027c5b78b6d01624e8c5af823d0cb61dfc5ac423d816209b405893a3013e07c45af8b6d1bde129c261954b16d10756a718f0c81fb26d4b0c40b183e20d3407e821f0162129c26084c322f6222c132836b06d206c45f18c3518022fbc61b973b0eb20ee439b83330ef65c3423181d507b611220fec7650d3502c607e821f1b2207dc0fe826506d2517cac4870101623ac440a41fd81fa07f432786a7078507f604f81f116de560c0f8809f01fa07f4380869716be07dc38483f30fe22db45ac823d16d107f607e81fd0e1212a41329163277a5624329952a8e13087c6c89589130d12a60fe956b0fe603f410683f31eba52bc36880b128e625ec9fb43f3843e3644a3894d51fda1c220ead771025e4a5455240fd813e07c407e950316de07c4a81809f2ad62d645b6836716b6048c5ae83cb15b60d34bae979681fb0d340f880fd094e130c8d241b197fa305c60a96ab07722f6a07ec1f728920d340f88a03140a0da4b3a945f01b2562487e80ad015e58cc32d81f703aa5cec25489d717a62fbc61b8be3180230741f187590e6e0ee42ea86c90ef624ec498893d11ba21f4481889f0f0e0fccbc68c3103622bd4c3992c701ae46a461582d909da03f2254cbfd03da27643bf8bf318421d6425496bc93b32f54506972883ab27640ea90b515492816501865b069a027c0f88b5916de2d7c5b697970eff1cdc2b8877f2e91280e134888a847b07b42b8823c93fb2f9c5758bd893cb03fc514488b813e07c45b0435595ee2bbc603431b876629ca11ec3b9063507566028c9f18760ee460f409f849a07dc11e81d5049e0d54327809f294e182497595b68c1352f40fb8987132a091a1aac1d5274607c430496a906a9182677c909a83ab08f40fb824d03aa087c32786a71b22027c19e8ecf2b0a0f0c37d86f30d361824a5780b11116510c0358a028c13087c6c8864f03ee5354057898729ea2e44c8795f68787087c6c881f72b1227f204fc23d03ee0934a87932f0012004405794af29ea027c7ce943c83ab0d3411e81f72cea09340f883c307d264dc0968609094e130c37d86f313ca0344a3b90df140a0e4497581d50c6a1f2c19c88272ee23ff45ec906d17c527960f883c30c12130c11e824d11e204b40fb900a8c130f0c0fb823d28be02bc1f4812d01b221a412688f103e258cc6c643c3847a07dc12681f11d1a23c41e184c30c1255ac89580d11cd62794afb81cf00d23632895c1f103ee0f0c261823d049a23c4b4e900b81aa02b40578d8d8282608c8a88aa493cb3a348bb9771304518260f883c3094e130c1a691a4878707dc11e86092d4a3a344e483c313c227124becd8d180118261e1956b03ee08f437b80d91d1a43f4434831d02810f0e126836c847b))) (q (ReplayFast.packedGroup 6 0x23724e2c09f010e1abc4da80d90df20844356876707d21bc434d88c50fb20cd4a2488dd91ba0e3c15b49b5813e021c0fb812d0d5e0844356876707d2036437c86f10fb21a6c1c28ec5028126a664783c5165926665a98d1f076e32ea49dcd0d078a2ca246ed38f0f2e2664b6848c58c7e121400b935e9107167429189f883635e3c043c0870362610243ec35d06a632f20d8c09f010e06c4bc581f70122022c98d4845889a49123ffc83b0ab106c604381f7013e2314048808b036223c498d475381ee077a2bdc69b01a2034c04f80910116024c56a878d0af519a671488831c2d15ee842930101d6449a1d6cd010e6e340a042c08512264dd21a1c57b1ad909561d694a8836323140d8870104aa027c045808701a60ea451341b184aa0ea40d888c5013e022c04382b30686034c51343439fda0d0a12ac8c5010e4e8c12a80d304b6615c7d4919a88c321f4b4089ac83e3269c4d4834f135906c604393a3013e07c436f88c501260f54c2b825b08e61d4c0d890c924823cf43128f2b089e211491c87ff262a4504320866908c25aaa465cb7b07722ec2464c0ad052d2316b4e808727191d4e5cf8b8917262e840918b788bc72dec5d88b8b172a048c5d744a9825e55943e988ca88e72e3c5e48b83178e048c5cb4343ab120e6a13ecc8f19762c4413881e50fc635aa043c4a92c66021c04f87530cd60d0c049808b012251dc0fb836b08e60ea49e7908504fa178c86f83e71c52385c590888388b2366a2f1cffb138905feabb817e88e712a40fb8753068651dc3359633010e36f44e286f30df603446be85e3042227cc239827d0d390d0e254875304ca51243369633010e027c06c917d2d3a613c25384c10dee1bec15f97db057603d40fb836b29ea05041ea80ad015e0e2414381fd1aa229641a14753895258cc043809f0ea60ea4ab581f701ea59d4441808b01224f3c84288c90e023f5c86f814b069a01ec07f962b04d245ecab288c4919307dc254809f110602443a983a901164f3c07f908500f603d4ab59633010e0d3435686af056609a4a57821f2d4236447f1973928161be437890df1196052c44548838ea6021c04f94f5015a02bc15f8715ad3a07dc1d4814122a26594b1980f50b961d2cadb917d01b259d4ab5809f0d5a1abcc26863f0df25f8459087310dda50944da84350e291d4e2549633010e0d3404f81f706d659d412a87532c563f5c441807b0126022c04880d104d208348bd93cf2aca03fc34e814b118b4a1c445ca151116612cbe8973b2fa9222e5a88569169d220e3a9962b095207dcb3a836b2c66021c04f94f52d3a5f6c05680af028203d48a8986507aa09a4441917b2815220ebed91510b961d2cc3282bb04d21aac8bd86ed2aca15aa3a9c4a904aa07dcb3a836b2c66021c04f86af056a28d4c2686f929ea526c8be95b72d3a09a492880ad015e20540a0820d22f645443078cef22b261943a885cb07aa4ac438ad40b0ad72d1c52c8b491b0635b4ba892be895312a4b198087147e222c1cf81f72cea196cb198087069a027c07a856b00f6022c04882af279e4214a5780ff265e36f4a3b8715094e034437986fb21be03ac405836d227a0f249698d7d02d2108c20895d709c21d4c29b859f1392231446e88c9110624ec4dd8bc8939331a46258c67188e048c6284883918a23744648883127626ec66b8cf1044258fa4ddc7dd0e6e1dea464c839119205fca828b4291bb2d446b18efb02fd23161f18ca91976327c64385d50d9254143ee982e8ad7222c46281f7013e53d4a4d80ad0ad5231604f82b5176515aeac2856a911758cc04388c50da2612444548c591ba231404f80913196625a462c08703ee58cca4d88c491bb2b5c1b648c583ee45f4adb913f111750845d5487d841a50844dd45e383ee027c048808b210a4f3c13e81de8987162c2e341d5b2c631fa0beca4d2c59021e2f1808703aa027c049808b012205f44e480d1094e0ea484281f7028259d4ab5834d057221f471481df12e209f4b15826922f608ccab2823b02ce130a43ec09f0bc6021c0be81f72cea075415c86ab0126022c04889c9075242140a085df069a07c4060887d04ca51dc13e888b11ba1f4c3e78d911c2e37acaf394fb0c620eb48aa8db090fb027c15c80d10122022c1d4908503ee0504b3a80932ad6177cb158fd704d225c48bd82332aca2854502887d118e0edc1e288c4918f15c44638b2e940b3a6c302934b1409272638089c90e29280e309869112f72a1434d423b8bbe25ea0bec09f0bc60244045809303aa0ea404386ad056652bc7f181f7210a0504b3a93bb047605f437b82692d42502a0bec5df26c204540be874b0b965d64974423b813e024404583a9210a07dc0a082b3295e3f8c35786ad012655ac2ef8a030dee034437886f904d2087cb508d91119625fc928915104764c3c41d85370b8e10ac502c5712fc215945928d12940742140fb814128be3fec9b08a5501e204543a581db251a50143e289b493b320ec51c49d78d7615622f1c1d5013e0afc0ea83a90bbe027c35686af01b245f4adb969d309a130437b86f90bc607dca7a8995028202b405798cf083e45442e589d70e621bb4a1289b50ca5275e05696d1013d26d6936940492f7171c1d68833a5ca4adc2278f848bc70ea407a44c3898620ca0eac0870bc6027c15a82af295e) (q (ReplayFast.packedGroup 6 0x297c7f9830f20452bde18b90b094cb29948564aefac620ada576c27f07a926764ce909c95d70f1c1dd8c9094e703bcbbd4a6b82620bc2532d01f0632480252ccc9d154612ec64d41af93ca06ba52bc5bb02d1287e50f914694ab0fa48614a09b2062822526cd81083128e6c9d95ee9453507c8204a1fabde1aaa506c15b07e522b64568b3c941310646c08e70940b451c98846438c1e190a281c50325c127ce69a8ac3097634da4e6d895139a46fc28d91f0939b145428891c093635284cb3851923f926a6532980d233a1dc48d04999abb64ae24cbcb3d0cc62cfa4cac077003925c669c8ba50cc634da4aecd591a020efc59f48c78c263ad2456cd5719fe05346a4488bae42196450442a7a1523f3415391ac910b407c85683012319068e0e381a28f5f3674718428d841e0a3239dc3bb2295158e2b1873a865f0f14197478583de22b21e0d79d17b50e8e1d18aec86ab0f041aa43a3876a0e8a3bfc6871ab51d9625c89b08e6b12dc4cb45e78c56179a38ac3a921011c263f2907a8dcb59049ad44618d9611820dec4ab03791a563098a6a846b18fc11a46718c7e4482329c72524cd18fe3d780188c13160429186050902005c30384f48b7f087c75d456b83c65a42261c7df0dc904161e2810489830f944ae4467896a119a152c2a51ccd033e01780ce88c31fc488843c3855622121c9c0f92b4d0e460f792bc87173404681873519ed0d161898315206d0cae4e691ac84fb427c8e282ab1f8d09567f9902105563e5a120cd351a4612c4561423b810e006434a41b18a7a14fc2df84f6826b471c84f8319202903d61719292810f58cc04340ed975e46145d840db933226a41dc83bf1621027e18a82ff2181021e0d88087025a03b407a809f01b61ab435782b507521d9c1a58fb30dee0f0a076c0ed010e64dc0fb812d013e03d4049807b01b60fa409a8701324a58ac0a0938d094e437c571834b01fe0d340a58a1522f6222c11d896b118e0edc1e285711a4108ee1cf83d502ce09542b897d6826b07dc043812d013e03d404880db03620fa409a82b90482130406890df16ea1bcc37d8ae3028208ec34d841112e20cf402a42418eca03d2076c38b075203d404383e9025a0d1486f80d1098207dc04f80910126036c0a08ae301da44f44bf827d0d5a1abc37c86f11fc61d9c92890630722130c12086710a6d09f6043812d068a036c13e962b06961304195427d813e0e2c1d480f5010e0fa4096834521be07dc0a080ed227a036c2608ae327f2034404881b10de6104411d827d00a908ee15c8ecf2b0a0ea41c987970476576c2c6438b813e03d415a8087025a0d1426080db026a58ac1a5832ba2f64a1a09ac09f01ea0abca57808707d204b41a290df098264dc0fb809301b606c4478814127f209cc076832b07aa44f41c5813504fb0cf413e4345810e04b404f80f501b606c41a283a932e2004c23086ad0d5e0acc3b394af06965c84a6a89c71eb51186043812d01b606c43808a3306960f0e32783c2868b07dc043812d01ea036c0d8809f056a0abc3808a33295e0d2c38494d484fb1bcc37d9062847756141f982b881eb036c04383e9013e265406c969d098207dcc9b94f5015e02b432986af309a1be4928823b02822b8c20f843514ae03d48a885cb03b61c542b582b125620f5211dd4f5015a02bcadb823b04fa0ea48ac956e84fb08ec043809f0ca61ab4b4e80db0d5e0d1406c9937094e26540d8839f04fa0d2c10680f484fb0d3419e87672842118211dc65301b21be4c26809f010e0fa4356969d01b61abc1a29251098253d4056863f015e56dcc9b81f7094e26540d88a050f961e141a5820d0c1245ec307827d0282559438a9151047613cc5a5427d869a1a5c1cf82b107aa4ac413e89f3206109f613e96810efe3242502c3e90d361d9c10797cb0751194ea7a80ad015e56dc04383e92d3a07dc06c84c1132a036c0d8809f2fb658acc31834b0c1245ec301860d0c1e633c3a48a050282559407a841f22a2194c2e597410ad528160fb969d028227ce20f940a868b512c1068344938b16742cd89b58a46172a4cac0db0362021c1f4809f01b256dcb4e84c10dee23c4ac28ecf1192180c31a82bb057e182435581f729ea265485e80af015a0a5c1e6814122a213cc2e5950106fe5d641998bbd25d123269b48672918b231446488dd86ba2fec5d748c997320d7c68048c596f62fec645423f857604c414b40db918a021c09680db07d2027c4da80db11ba58ac46284c1010e04b410881b107d2027c11f90df01ee44f4178860f27f20cd4a2481352e5e10ca11fc0db11ba58ac0fb8087025a06c41f4809f1192183430995b70c1208fcbd948dd918a036c0d88087013e1bcc37d9585025a0fa446e89b58262437c1c1838d0571237609683e91192456c86f48c983ee0aeca7a949b1191231604381f7025a0844462809e8af711ec23e860d048f0044123413185760e0415f40db810e027c06d808b0422024409886af0d5a1d9c1f488dd26e65104077913d32e2090437c86f10af5237604f808701b6022c108809102621abc3568767066a23741c8c3e90df21bc41c890de91bb021c0fb809f01b6022c108809102622316cb8823f81de050206dc23f03ee036a11fc087013e1abc10886ad0ece0fa44da80d90df21bc43ec869b261e23144e29373047e) (ReplayFast.packedGroup 6 0x93c0a280ff27f205fc9838d8730ae17d43a58c05193e2e1c4dc8a7e82ff3a840bf8fad0c7259943a38717280a17d48d6470f828a046415682a7049e0f6c750870f1f5a2fc464f470f855a051408c83db054e14d4bf0417f9d422f1c5738a8d173e2f3404185b102fe52d2156d43b0d6e082eb2a908b049e05149fc8d6b04164c1c6c38119055a2e341cf819b132a1c3c5b48b6b16be2d9c5b28a7d09764db24cac20b211605145c6819b29e91c3e387960316fe2efcc1e42ad841607bc0a3814521160ab473594f4855b082c0a28119211659549fc8d87260e0a9c1278019055a066c0cf83cb0e9617d423989a1132a2db24d0c9a11dde2ee42d68bcc855b082c0a28119211659549fc8d87049e1d2c2fa82ad16b2308460242ada2be3bec1564b8d849e0ea43bb8b6096ff2e345cd834f16fd1dde8af8efb072d082e10583db18391c3e512870f3231082e0a28c1d073e35ac153908b049e03fc9fc81f927364f140a3812b041653d46ef945f00f6129c3bb8b6915b64f245b74777b29645b4c8c8777175d082e0fc93b70f862f2c5b48b6d16d62b6c5ad8b67041629f25e5c019179626a4986874b07b245441ce806b2c09082e2b384bb16de1d640f3820b16b12f2e5e38ae717962a34a0d8bcc934326846b6903c983b35ac12796291e7a457c60e824f1c053cf6b1483a91ad6093c6ef8efb072e3072780c03926353bee84581450e1e01ac0fb8a2693a7274c2524d6b9ad650ecb2a908b049e05149fc8eb49ad750ec1ed8d6b049e0e5c5b04ef983f24c6a777d2e722260aac7f34d6b828a422cb2a824f27f250ec6b58eb5a60e361c7774e6b83360ea47df4e31939a2e92634c64d094930765b48b5f16d629f456d953316dd2d0e04384c6854f38c49f68e31054e2d0c845824f010e524437b8c69260e28b475a8c1d07b60a82634c087168638c437b8145049e39ac7778d6b18d13bbe08c8ebb8bea615c8cd4e6b9c6204bc7b194449c074e34096812f1c0538c633a82a72116093c36f94911c623aec9888b6916da445c8b491f5215239ac7e64ebb9c623ad69838d6a9c632d0c15386df049e380c718931116da2d7c5ad8357233e426c7e1915d1cd719fc1e14e039c062da45b68b5f1ccf2d6c5b383570ace466a718c087245a4f0a6efc20f21160514a7a938d006a01ac84242a78cea0514845824f010e1c3c6ef8633288a54bc37b86f5287a192c3268801268a55949138bbd054e30726efc1452116021c3878b43049e2d844628a2498d3615c8cd8f111f8646640638a868e1f083c01a806b2ce642143874c1d96d22db45b38a7d0ace3d825a1c1f9276e1fcc33a4a3796da2d6c1a98b58932b2dbc4df8b6491e32e0464f856717050fae3268bb4849f096c12781450cea31a4500864f287a52f4a228637028e07240f781f9146e0fac37986fb11e22654bb893650ed24d64516869b271e0e3ca484995940228945a18c1d26ca377c11390fe91e319d41f586f3028a280432794bd028e07240f78a3703f251146348ecf2b0a4fe498a950f1a1a0044009829517fe28f43e582ef2f350fae0a286751402193ca5e8147039207bc51b81f9288a31a44789585146638c41f580ef16865dc45528a3d145a046c7ab8053132a524251bc087146e1ebca4894d49c632804a1e8637262a5ce26f7cbfb24d22f625a1c39716860f426efc25905563c9260ecead04b23e8a5ffd85714492fc69828bff183a46d21a8c35f06a22fc2634cc69233536f67b08a949b63128c6cec0bb29a9366e8528f1b04b246626c6c0630b8d360e31b943486935864219928b0caa0d226b6d2ef05563fa216fc0e305bd35ae043809c9ad33c047774d65aa8e186a6b1c53d0a7e1534af34d0d8c9e5d1a678c00d264133ae13e84591e4a3b741558eac99bf5c9467f4cdd871a05a266bc69f0fbe4a8a636c89b123a3092634cf1f04b242a2633c98729a931460c28986989714bc20d4c3ba6b24c542aa85570cae42e261ac459087e3d02612c69f0dcd0be617c90989843646c871830b2231307e6b490c8983b0c3c84e4c05a1a248f418a9254980303cc1784bffa60a46425f9d71f17592cbe86e849c956b2ad468143a187420ee46754b0d965e337c1d98d2092772c3449d8c8c965341948218513207d27c6b128b2893d34a8471e911492d325a421c42ad93d20ab44f84bef957212cc67a4b97972e43d2156c2ad263d2f265ff895518492ece94b830324392e5e9538303243d2bf636286c315f92e4e67b8d3b077232525c5cb8b19162c241df8ca097230cdc1c181de971f145427f925e93233f844c84b8b9716340c1e28b2697170edc9574b2f99e62cba4b4d3f112d1068e3fb86828333073c0d1418d833206340ef458d8b1a1672371c6e320412e260ca818903bd2e163e892ba95ef180ca35475395ee3fca079c0f30ea52dd604386b695db0aec57682be88f7184c23d4591a64e184c90c40d78b22035a5aac6ed271d13a629e853f09d216046ef4b51835e269a5a7d7e50e3a03de07b80f31fb20bb25a5c3192151297e52f909b20220c648d04b49993e199c5c24b47a21e2eb43308bae968b1a2c2404b2386262c8a518c3e507f20f245184b43a6220e041cb4b29a5560f52591c30122fd1d3e38e874e8d1f639429f468b8d161a3a57fcbad096a2eaa502c299140913c62c084f094bf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x523c8bd867130e20b3a79fc23104d13cf658e8e1298a3087c1218d9118a24dfa77dd0ab23f209747904eefa80a1f4c68f4eb5a42253d2592d3ff27e52c761f283e702f9075661d90f282fb075458e8b2502f93a86b9082433092012c25241d5964a075458e49058d8a2412733c0b721cd383e02584a29c07128c05b8d7e9bdf537c1b64d778ade15846bb4b7fa12e2dfa6efcc8d0ab109ae391826b0bba16144724d8d8282064e0c9818703bd35b6be381de9ad763342c193d91895359696892d70a364a4a6b1d5b90ea21c94af94d1380263e92625c83b09e5140e57085b3176113ee68984fb0a06146c625450389f6140c95245a19932168464d492392466042690d35906d9347e097855903fb1f140fe4d13a53e3fd495384fd25c5342e33186e699e7198c9d74cd582ba165a0fec7cb0fa207f2669c75105de04a40a04ccf813e485207cc0f920e517be1f185ee9247248c3734cbf8f8617ca04fc09f22360bec9184c8fb11e49f4909830321c532363e587d10fa607f263bc68731f103de07b82ee8687076c1a14c4b8a0a4a62416c119105930e66f79774881b04b4206418d831a172a536c18f14d930d6301860d0c1e3b14a184a5d94ba50aa610d71330724a4422792a8983b1e342ce4c059776435c64f434986921cc41ae834f199d2ffe5d5991d17492e36b088d2086931cc465f83531a1509ae0e881dd0bb905fe6028349287605fc135808700322ffc5c64c0582fe60ea5ffc6ad0d5e2ffa5c6c17f171925f654184b717550eee1dd897c878f2b240418b3a87770eec68f83c716590eee1de83bb16a5011e0f58046816302c4c9a8d5297ff1d9cc2b4bcd83f61fc42f949f793ee327c647835718f528de6a885691a7d1cc664f8c8d06ae31da143c731050e28da5e5d6932cbd05fe0bf86f706912f1e669834f1a25294e0e681df0c8a02dc00e49f794a60d3c1ae8cd48ec707bc0468a2682ff50ec133817f0ec6615c4fb4763810e00649b987630c964c3c51947678ece4dca5dfd8571c1d05fe133817e94bb02540468a5c92f3340443e8c8a80df01bc4bc4a378e623592351cbdb182a0d745fe43598d46211a1a8ca3706a2327c1ac8bd497735d6c8024b9f90d256725cdc0ef11852e5621984350c1a5be25c6c26b05592e0e2088439002202ec6bf885296d73d0c5b592488e77029439d4b7f891e077a597c853165e02ec21c4563871e158a559cae101062a0a547d1b523661e748d74a89826e2aca540c067268527de8c989f71e2129be5448a6f151e0c6c5404a0980ee28225bac19d29d10d26133834896d7110c9274ab381765fc24fbc4552331232e4658b988b4701c40ef44b1982230242588a9487630ec4ae744a98b62168a1add7b11ac6363202ac1d100a90d262548b6b043e3644b15986327f20d24845814527f20d6c254962b0e02618c5b582ad13ee52441408ab3044e502a4fbd72128150d6e25498632c562dac10f8d9127f20d24a1d908b028a4fe44fb84a92c56618c3808b6b055a0d6ca48828115662dd21a4c7f103f6251c1a449f7895227da559c21f1b22021c00c8c3b2aca361c02993152f7a4544a7894fb15652dd612d8bbc96d712a4b15943b26e6615c254983a8a9f14f42a78d6293ef27dc92584631e7d27de22b84591e8917364348098895312a41568b6b0c6e1fc404380192b0a3b3c339943d2246192c20d934b2642173400582bb057e3b944fb4b6b96d612a420193f9211607ec4cd985696d72dd48cd860309522dac25e935d086621125bac6730c9a21148cd45cd8fe24ec42e682d504fe07242f985bb0f2d2dae3af84a88fff3d8c30d8d610ffd12a6a1d88c509521ddc5b2c637287929fe3688998940f49f4930850924e512a6a1d8a7f0c6e12a45039856895312a48cd4a7f89520514a1d82ad233629fcc2b9373287258643b1864b01de29ac8e680872d2610e2254ca01010e00645b287770c6e22345b586f30df656142548bbc96d728ccab28bbc96cb422c9a2943b06b52c3690390cb06064932143c2870c352b9e5c18b8715ba4e945bb483596f62e545708bb1106a2eaa422cc35108a3cfa516c6d10dc9281ea1e8a0686b7615c5168a15177a0d7c1ad97d895b718dcc7f45f98c5617e410c4a8db0d6104253fd30730ad29f66798b0c937318ec20f4995917a26a2156c17f132a096c1568b6d135222f40a249a1ae6e17ca4cac17f312d1d1e3328c3882ff05fc15693f9211607ec0a3899b0256543c3a347779e22464c22c919a8e8f28045b047178c76312a387cead000e3c7233bc63d189642ea156c17f055a19dc0a281fb0e1e17cc3f886b68e1f05fc201819f07b519de0bf840327f2422c0fd899b17fe05fc0fd81470256422c15681452caa1cf4ca5982b0cee118c8b6467782fe19d43f880872e39158e3488796869316fc92142ad82fe4fac9fc908b03f6266c15698570ced0ab61568fb307521dda156c3a902fe1ddc9f682a78dee1d7a127d17b0691082e07982ee82ff0ab4127817f16d22d7c5b6820b271a04b40978e66841705fc1278a7d0ac60a9c1054563849e05fc5b682ad16be5954845814527f2361c08c8b6716ca158c5ac420b82fe093c5b682ad16be2da456d8b59076e0d742b8923c82ff082c5ba82ad2caa422c127814527f23ad40bf82a7855a0f6a0bfc70f055a082c15396552116) (ReplayFast.packedGroup 6 0x44f441990bb097e348421990369067021c06084c51ed624dc7c8888b142a20ca7c8d42111e225aa7c2c1f72f1e09a410f8d9124b20abc7ec90369eeb3ad4107820d2fb64c4419983db06d626921c1c3e704220e0c90886a099bb5b7479b869d00e633727b5cc3b15113d2eb129417052a1e442ca4f37ac4a3b1430393209e5f3cdc7c84ef3a2024b0c18192228b3b112c231859d1da73cbc1818f749d5f48ac9748303222525ae8ab8f8522aa444a0d6c3e52b6e06b489f43a382625b6411f439b8cc2549a06ad7c901a9082e1cd81f7028204a410583a9025644f4b4e439baf2251dcbc881f704160ea401b93cf00d60504095812929b250044cd94690b1a3abc1b5839b13220e541d180372642180c21c896a9d5f021c35b820b0b1a07dca0094d9133605040949791075200dc9e7806b07362644095964f22be40e45ac439b8736334a6bcd76d16d935a6c2d884a8b3b35a4231844b1dcd082e105836b03ee0504095812929b253d42ce860b227a0f6a105c58d041525164328945089a3e4476992f31de5219622584631ed6001c757420b83ee593ca6c94010282266c0948d790256021c06a886528ee00dc30186070c1652f410593cf227a508403581af1af72d248b68b589af33f8cb4e4945a5864ad4826894522012e9e5d78569174d09c62b882709ae306bc50a4af3839e0f6c1ea839d041e0a1484245a195e61682224c44908c611349354d19ab8a35ec2b48d7920ae35c22ced34b29e9163629a863d26965e4202ac59d00aa163256acad517352ad69c983391b010e861d08ab496d33d2c5b44b2b9656346223ec58f08f94186cb4909f0c4a470a272c01709ca275a82cc2fb201d341611895ae893f3b0424f8f268a0f323c3a8850694e729cc5054aeb95d63412821c77120852c8e8098b2321393fee8f787111581282e7fd8a0aa04b26447f5986f1929309e8fb9189060642a25fcd8c90d0e5a6c23f4a6d813a00d4536497392e6165a5f6d491217e0b4254bcbed184e30a45ef812317f102ae05280ab152d3e360e387fe96bb2d745b78b5b02462db279ad025193d3bc67788f8d06063cd2822c40720053fe67fc8766950f26a45d74a6f950e29ba81ec599080d272664f89c90ace311281dc5b1159d40e6169942088d711ac56450259556159c5545007991652a464d5003a0c2478a7fccc7f28613fde089830c9fd7326c64a85ad19413d561638fea8a1b49f4939850d207115fe3cf857e957f323455f4f41abd20c2257ac7c315e93c1e1e5954e99c314cc3a546858d0a3382520c019010e29024dec019010e26f2611c3e72049081e182820694071f4461148838f1a220a346c68d14053596043945498ff0844783496d8f2a25b24bfc03512fd1c6631a87188aff189c2bf4c1f8772453a57ac7cd23051c1e1f290448b470d3481e45a1986e30c42d58af481eb359407a45539e82181c279415782ae06a21d7c55303bd0e8e1d18c7f075e2f621d3cc770b4635fa1a2c5a119290bfe17f90988623452499a430d843e3644383430b9942322c1d38c8086130d14186830906223fe2184c30b0612401a1a2cc1f068a436418b8ff69d430a0498d4c8d8f8a3232281c50309b9377e12d9435140135ae0f597629913275c35d8dde861b0c34183830f20752fbe3e298029457149c6b540f381e60baa283c50719125dcc8014a0f813201a403386a093b3107c20d85c103551c9e3938c2c82171edc08549b197de33fa463d79f164d1c9e22e845f1ea9147e3078a2b13b1141e81c8a0f21c5127e18c8edc81f71c9c07d849e8a0b141c28f850520b11ac693283d4846b26c4cb391f70a3e47c20d1c23506da04b41f488c7056242347f4863b280205040f781fb0d620f540d183392c29231e7f48fe3118d2bbe98a93331d4108d611a8fe90c761ac456c8268918f18ec57742359fd218ec990800906d24234b6588c70496536411a449d84ca0da499b8f45093902ee99b97210175127e73390dd10a5127624e849f00965ee2280c5010a3249d232fcec10cbe407a85ac70b0e1a461a0d1c1a30d6142460fd9468a0bb141c966850d20b9418679080c71f9d141e83092cf0a0e4b6a81bd03723f13d062b9815d1e8142364dc8fe8a1030ca4251507b84664ae2839d17b266e3d5a832d20123aa113c7935043a15a40fe181918ca06f3c8422791cea0634ae41254a1b81e2286a817c38307a9404619c83850d35402e50482b697672ecc8775005a15624048e04ffb87ce0baa7fac281059d03d607a910a9bbf1f146ef4b4b9696406a7f4ced7312e1934c564fe787f61fda7ecc6712d413b5e8e68fd908b23b5a7f0c7592fa53f6678a844d236d364e70b84591b253f1e29b8fc709ed19c6a4786709faf623405c80bd08693d96c3491f88ce319c48bd860322093cb67b283031e593586858913904a23c9a54fcd612ac91c9656c97fc86372aac5568a7106362a7a1cdc2eb0e4a0e6a7e3d7ed0a7d3f0ec738e70859f2f141674fbf8ce25c8224cc49928512e3e5c78a3a9f6707ec85a4fadaeb247da05fd37f101602fc08f4d6b907635aa7d4c1a928320fca7d3d5af30da13227d2d48f08324cca7ced09f2386097478a4f63811a02547ad42fd85fa2c8c84c4f5b83de45649e74f57844e4d64b504f45afc609a205dc49f093a02ecc1a4f4189e615cc30789f88ce3)) (q (ReplayFast.packedGroup 6 0x15de0d880c10e8d03560fb80d48a0f1064577408b894a01d40459062871b00f43a54383a7a609b210bd1ab235e468c2bb91a684175d44ae08be683e33fc47b4861301ed06c63c988a482073e6c9ab40918d3e2ba2045c593090101ce01d88b280b701cc1c68ab1180100f601e8119041607dc043946900b6023c0449295279e04a430886190362022c9da9896811707dc01e811900b6023c04493cf252a04a410594690e2a06848349961028a024c1b583d280b70e0c01ec08700b65e3c043803d00b719d42ee403d83e2016c1d481f70206024404593cf022a289c1b5824d22a200f490880870416421414c84f90182625c56c974f10561d4430d94750c3a2e2c283821708b2240477142179e92436c2c682168e8f44c478f91552151141e8718f510a0e085a239d01f08b63b020f8c1f703e25e0c9e184728e7b09b4156435586aa2692110c22118f519a6229965f2e71182e5ae8b5883e3040c10581f703e204bca34811b24b213466c98e2883e307c408181f709a204ec08d96a324b113460fb8141025611ce10583719dae597cc4b41f18206016c10581f703e204ec08d9259163a19a2151cf3b235907c610581f728d205040958aeb1dad05a691490e080b705a407f805b073e040c03d81f706e2022c8458a2728be0834bc584a7140226340f898a7079211cc9e489c083e30a8cbc5820d140226f436289ad03e23c4431084632335085e10b938b10f511266508ad319350dc60b4805b020607dc1ed83e52f06422c0a393f9055a1cf4a6e907104ce1f0c8ba83d882d3016c0a240b59efe3bac1818f3080b7021c1058fe90206082c04380b501220dc409d811500b60f941b581690d424844668844882d30dc405a805b07920fec1b5811502060abc04580872b1205a42539733106a19d4262948f284242542c98aee80b7016c1b6444992a2437c229414d9e6643fc7968ed3060610fc7c5405b86e204ec05a834d049a1774132805b022a040c0488299041613e40fb8087018235cc908869d1b22385cb6a8deb1daa18c44259155115625046dc405b8bba040c0458091022a07444159589010e35cc33791510c3a181c31a92d32df60f54081808b010e17746b99151007a562425397c502960abc32d824d01fe0a6410584f901820dbc0b3860b097e27f42a0814d0a4e016c0608449042e212c409887b1d6d016e3a3805b1dda3b7c76d84d11dd11d1e87890ed211e42dc268d3fd1f6e5972224c58d1daa00cc4258813115621ec4a08448829b5754081807b041607dc2f985370fb613443a38b091942322c0a68c988e8f021c060896b115a231c1ee97d1167e2c645a08b3315fa2ce43ac85d532b1182e2628a8910651776105989686e302d42ee837129b24e821b8c3c906d607dc081964f0122022c04380d101e64f3c305861919a20dc43a48b508bbb0db40fb8103016a05e6048808b010e05e49e740b58416021c05a80ad015e02cc2ee915107b60dac668979321c1177605a81d721a902d608181f70bba01a405a869d07ca4b122eec103063a02d202dc027082e204402d458d9e5a009491a40b583ee5004105810328d22d24b27858d07b60fec3a380b5041607dc04386750bba43823a3c1f701ba0504095964f05a607dc0a094690416021c33a94211af61d1c5de84bf251626aa3a3c67532961d1c8334b4986d60f6a575d65f1fae3d124fec227082209a24d2caeb13f9040e08198408e8f35e4bb6874682072694bc881150236040a2c4c58924a5040e1b5808702063ad24d2d791022a046c10589a493572e9ca05496b92d62e5c22c8ef0934b021c75a820f07520f6c7f482ba9067171c7e3469584d2083475a458d828204b434a8cd281ab021c06a80d8841720cc2c681f70416051c0958129227a182c9a5483384160ab42c6820b28ee09b22c6c1f732a2082e105811903ee20cc04780890b1a08449e7458d841620cc044808f023216340fb946902824f3c0948715041e18640d0853b09ee4ac487e82a3041a024c253947704d250844de89ab134a525c4e0483384160e0e08c9790841707dc105811b022a0e0c06e92110c164c822ced62507a9112679c8ef506063e4a1c1c20b0a5614c408a811b027607dcc65838307523ad490884492dba337415c92588893082c08d811507060ea475a934b0c0a180ca3b92110b1a14c4c65852b027607dc04384492d6a1a74434968f22a216745a4805310660ccc5bd459da69618143019477191e333c2ce8833810e014c41993e91e5d20ce26284072b5e58941f94449823604541d48eb5027607dc1b58269043e3644434915100a64a1c5c584488707082c08d852b0a62045409d858d03ee021c1c188331e6e4d2ca3b860b19665ad443491511de62deca10805316932d248f98f6b9e4611348e84ef38416046c08a85310a560e0c79b81f702761634a3b88332696180c3058cb32d6a21a48a88ee7010e014ca108ef321763cbe25f8d2108653bce2628f6b177a309a659c13b03ee0dac134821f1b2221a48a880532dfe0f54b128ee7193e4a1c2b48cb7161e16ac6594ee78b3a309a769ced31dcd16762ce8f2f089a3bca79bc20b022a046c75a860b083d0e0e09d81f704225b741c18f371d6a4844884869c9067082c08d98cb0a5614c408a813b0b1a07dc7ba934b28ee180c30e860b1f0a5ad492c8299055e) (q (ReplayFast.packedGroup 6 0x4264ca7912493fb12f49a449c18dee61522f8c5f10be61fc426449bd898a27fc26449ada8d210424d5d34b072113165a184c487370e6c74344618fe255c498b84611f1a1c12131d48d04c5236605393b911b220724d3c2eb05da005c55849a5979e44745ac427b8cfe09ea4c6d7ef148925ee15d98a5050a0f524b6d1931202426a408d2cb14911ad68e389012161047608e81a5006e14e234ed31d01911a360438a828ac305140fd8f0087cf1934b694343b12e46fc8548e2906863b544809827108e13e476b890f0c9a1c648fb89cd0a1247ac1f38e2909f21c648fb850923d603c4b6791f52e9e48648eb975126790f9e37d86f314550d0e8df90a91c520934c11834323ee0f9c2b08e3d0a12609c76b91eb155e28ac345c6fb0ce915868fb90a91c520c5461391ad01520cd4be2804b0d410f9e8fb91bf215238a44e68e3d062a309c8d680a9066a261407797c50012261c29b8191023d0d0e31a98bc850f005404c41f18b7613849ce85f30f965d2a0a1c69b06722592039c1db0fe2540c0fd85f3028601cc1f396f12c9d01ce03981db0fe207ec2f981430ebe540c379991310761f640f883d50b92540435592b083e3076ca4587f103f617cc3a599130822067c82081f1035e1cc2039c1db0fe207ec2f98143050e0da4a459503010e0064336866b0c361dac35a96f10282593c346868b07aa0684039428783b61fc40fd8087003219b433582870c36051c0e781d703b204b41c1868d29210a1e0ed875f0fe21bcc143965510750a1e0ed875f29161fc437995030cda021cb2a8613003220dc3ec9431050e34e43898309993e15845e342878ade15a469841f19ffa327a0a1c1db0ebe1bdc0fd87f1010e0064336866b03e2186c143869d068601ac408964f028604b434642878cda021c00c866b03e2186c0ed875f0dee1fc41b4869d068601ac34688112c9d07c60ed875f0de61bdc0fd87f10cda19ac043861306120da434e83432db601ac408814128025364a07828703e10d0e15c915f2edd0c26043801903b61fc4335875f0dee19b43a58613291607ec2f986f332261044a8183430d3a0674184964f193e20ec82087318ad232b234ec2bf072e5dba1a1c5c912da1e340be8a551e82327c1a1869d0e6248dc21f92388e63327c3ba8a3b0e610d0e72987751c81076e1a181db1aed25ae01582188f5f0b1c3d748c7841e421414a8293178a257a459d6a11c1e092a456d18d1e1e097484c473594fa1cd459048a59f4a3bfc240482ba80207ec0e6882a906b10bc55f482b897a07eca348434867b0cf41224811a9d22dd4a4e4805930e3d723dacbf316c10cfe19f91c48f435d64afe4793879e0afa3bed30b283224ca143c3a90d1a0a1c74d47479b02171a391d2f923291c5627685c88d3b20ec391897a8d2b1eecb934631967a12d459d461d973a4c8230cc63b1fd1185691382cb0d351416282905c81ef0cd407b405b866e016c0ef45939ab21a7c6aa45639ed6112c78b45478f42298c9014473a3f61e7c8fe438da4fe49dc2318f5283ef1f642b1869a81a311cc80a40b397ea301a056c68f0831023e5fe94a9182102262a686550e3e1daa01ec3e907ca5ad45df4015871a03540448093011e005401e83e707ca0ec4bac8e52811f03540478015033645f2047c01503b24352044d17d002b02cc06a803d03ee00540898e6b1fde25fc1d480ac802b03540598089011e00540fb80871ae64f3a057c1850d3902b606a80ad015e4564a6c40b3802a035401e80872ada02b4057979115b6456430a80b330aa65fa059cfe92fb5005606a80b301260224047803d002a044c73592eb1fde20141d48f5a802b164c05980d101aa00f40fb8547007a02cca8980d50112023c0fb93cf28d200541b845479cd625fa059c0b301aa5e4408981172ada00f4cb9921081670354bc88113022e151c06a956d1d6a02cc30897c28a8f151c06a97910226045c75a820d0422508477389a68a8f0354bc88113022e1a5206ec25f0a8e304206cc38101e5035606c86190c6e035401e81f701ba63fca6c461981b203540fb80dd015e02cc78697388bbb1ed43bd45438ade1df206cc54301b200f4b7b80d50b2707dc9b840d981aa03622bbc62b303e524a2a1c0d5007a541c20e845281ab0354b278543007a5bdc8be4543807a03542bb964f15b6150c0fb81d92d6a051a2a1ce1703ee07640a3964f2dba0a647148d9103ba1f4c01e80c1049a53d497d937f01e237aca028ed50c62210c8aa88cd1b2e36ac27e854315d636822bbc0d522fa00f4a89895089a754446c840d581aa07dc8458145007a3ebcc2040d5807a0354a8981f709a50e4e1cb8f09054105e6b1c83932dfd035604380d50cea625a06ac03d01aa544c0fb803d01aa03447d781790aee07dc01e80d501a23ebc5a4817983ee05e22c6d74f0e99035601e81f701aa134eb4e996480e704ec03940d581aa134c2bbc36b0ae70d5415144d381aa021c7f482be81ab0dac1ed978f010e53d47f494d901aa04c4adc40d5a9ea536405780ad2b6e021c7f481f72936035425f803d05761aac77285770b361d2cbac858d2c72164c64b8573194232542698c988b2705347c5458d9e1a3d122bbc1f7293653d405680871fd20aec77284bf015e56dc14c978f007a17ac3a590fb1d9615dc0a69135193d053687f921b0299) (ReplayFast.packedGroup 6 0x205eb5092f68a8f00740e686bb244a2aba239ca8f0a8e11ca269cb8529e10fa60e98035141d076600a809c83a738a40e984d31bd60764b4196eb1c2e0fa46198e391d1a1454480476781e2513a269c1d9033a3cf20ecc1d3109e385c1f48e8d1bd638e47058e2d0a360c0c17141d38f92072c4d08035083a38a40ec87cf0fae1f240e987d307ca14ac29885590b32046458e89dd1a3239321f4c4d32caa0fa49868d91043e1f4c1f28dee89a722f44a888bd1c2e134c7148459087e07643e9852d0ab2368400a92951795134e3e98e2909a62a842c6940500e51bd6376954929991ba68558fcf055647ea0aac1552b31176e64f8c7d06ae32422e1c2390ecd16fe00a80191ec5154669d8d3319ca331cade8d308a3f147c28e851723e1147e80d850f203913be0f79401034d121601b973088c314bcb5b44279aa6109c6a343f3a8c204ac0f7801500323d8ca2e43afa6ea0184b364395802a006498d434182b6358c1ca433d9fae57ba196c3af0d350c6e7a383031e510a9e01582ab102e524a14ec4ef284a51a20fec7cb0f8a16fc19e41dd8f8a0ce450540e9896e03a20e2c7e906c25c62074c7e70ae2016476c4055a9a6606c01ec6f70ebe0a7437786f5007a1bdc0ee8087003207f419688370fb21ab40e2866b0c661a5c02a83412562301c7f1841f2642534c42980090016139c23f84a3148a276c7b0831a80ab07740748265053a1bbc37a803d0dee021c00c81fd065a20ec0e2834d0cd618cc546994120a20a9c1f9878d183a21440e78055023650021f9c59f20a220dc3ec85c708020fcc7f1841f056e3bdc1cf900687e7171c2e1883710764c6468e819d056d0a9e37786f5007a1bdc0ee8087003207f419688371076071431986e90a3d0a7637786f5007a1bdc0ee8087003207f419688370fb220ec35681c501d20994335863305620acc5048a8d32820a9c82883f3053a1ba424243f3983a074416a950107e50a762e1955d0b8d07f60e281dd053a19ac01e86f50c6620b47cf41c583ba0a74335803d0dee1bd43778633010e00640e281fd1076630430d868301125ce20fed6ff010e006431981dd0cd607f430d86870dde1bdc603841f264200245cb8f0c83fb0714377808700320774335803d01d2099437b86f50c66184c3ec88371ffe176c3b089670f1a5de44298c7f08c25a6468e900a838b1bdcae686ef010e00640ee866b007a0a7437a8633038a20ec30d86870d0602242a8994120a207f4a69973883fb1384b9c8fe303fa11ac7b792d083fb400c94a8406838b1bbc01e86f50c66071492886e8838b1bdca69982681d3077401e86f70dea1bbc3198087003207f4356832d107620dc07486e91a3e0712374c537083e14ea0e2c6f50dee0774043801903fa0cb437780e90c660a7433581c5007a20ecae6905104ce2fe428fc51f090b534c03997ba838b1bbc37b81dd053a19ac24240e98dde1bdc0ee829d0cd607140748485890a099a074c1dd0cd61bbc074829d17f2099a242c2272bde22ca0e2c1fd0d5a1bbc37a803d0dee07740438019065a20ec3198d1e81d300f437786f50dee0774043801903fa0cb441d86ad0c66121431993e10dee077433586ef151a650431981fd007a1bd40438019065a20ec41b87d90532071415982b52166327c3af905101d1071604380190ebe1ba43c68c1d10a207140b2913a8dd3171c2e18d1d023250aa0fec29d03ba19ac01e863306ca1ba40fe882d9ffe1daa0fec6330dee07f49f0973883fb00f404380190c6607741b286e903fa1a245fa8266890b07f463f855486832e0c7018484853b32cc656808700321bbc0ee866b007a1bdc31983650d723ffc37486870d121da4597875f010e414414e42e18682099a14ec769010e4784bb882e1053a04b4416809c996732b40ee866b0dea1bbc319808700321ab47fc4cad86d207724b3c1fd0aa9077637b81dd304d0b863af81da853718ccac286b883bb1bdc3af86f71fc607747b0829b30461a3214dc6332879077604386f70dde18cc00c932112ce002400581dd287a2ef4522829b0141077631980870032561454f403d83ba00f214dc4a320a1077637b86f503964cec71481d903ba32cca978e211aca32b4342829b05c2384a659c66b0dee1bbc0438019261e32cc6d38e2908b238044298e169967021c00c866b261e1bdc37a81cb2676077437790510946214c71484511c2d32b6bb89785154931fe3268a8d289a1ffa4b3c64d2889214e32686332642534c0048f0d08725e140eb81d912ce214a603c6f7304d2fd633886f50dde18cc3268fbf1eae089c7ec8265313e153463f8346968719ac1364259968619d210dc62f004a0c3c12c821a97e70acc35b4bbf8b0210625bcc19b027a04ec5cf4adf9e8a09b24efc9df078a0efc5bc49df95ba0ee456f499d8f8a1fcc6f74753933a277c3a94ba7930e543a5cec60d0d122fb25cbd4d910a52dd600a84ca96bb02542104b518fd21dea5a4cac3096e34d25a1d43d02fd229e453841692d700acb46896a964300ac0128eac922759ac489867a95fb1fcca324ad3952201645ac49d383ae274a558c2a102ee2bc2557c55b0aae1f143e5859b12c12a2627c941f09f529f630386031a263e3a531c63b0c66625a30fd3912c4a570a205c40b0c3d29160ed915129b128eead798ba944f02849a4905093ff)))) (q (q (ReplayFast.packedGroup 6 0x2c44623812703c60294407814f190d079ea2881e703d629c2076cc9f1fc208842e980ec85231b44a088bec844332145878cb507be1e240a783fe81db327c3ee80ed16ee31bc6438c3d0ace268a076cc9f0fba3f841ef87892c921f04498886b0f0223c479a89c90ace08843884057b26e011464f8fe1011255041e4865b011650ec1a695030fe6021c02b89fd05220bcc5c08c8518f203b465242f38fba15a43c089312c922ddc63789a318790a4663e8aad196e5da4655428f810e2c5465d8b8718fa2ab465b81e30fce159ca2889a3094e4e2462440bfaa063b3ca3a40a1817e0284044954107920114a81993700ae12f46408ca1031b2dec6498c7301db31048b38c9e817f011464f9503326e021c5bd8aa318e63f9464d40a1b26e540c04587f30e0649ec9a493892a8202241e4804503f2021c15d87d5025e1d7c5138b708113022ca8187f32a8207e407695850112028438193892692204405f9311051e5ce205fd77f136e1154c1540a1aa82540c045943b01da0224ac281f907ca1bcc05080bf136e60ac22c994a8143021c05087f319860272050c6f32876550404595031d9e03b4ac287f3326e07e41f29311281a02fc1c4869b150a04bc8bb8bb9017a015c26240898c6e028433989e107120222076c045193e64dc5ea875917ce1f740438a912a062d6404581f91d9e51d47f28be300ae4cbc4d28bcf227244dc3cc957118b22f7205fc291052a503c03740a1ab0a18dc339943d13c2567c7e58089a8ee4c42022c3e50fe602843798d7d2a06011431b867313c20224aa099370ca606ba044d695008b02241b283e5287664dc3f980a10de603b46b3813b01fe022c6be95032a8207e4043801901ae063405f864d262a28ecac282f3023604545298045098a10048a8806f05765cb2200c0110862654cb888832808b561404390bb2ae216ec786801132a60a4c02242f3a6fe0bccab88f0c831b04ec0fc83e50802330c08c80af022e044c54b8bc5269902fe1f281f92a8203b4a1d813b01120d94c9b87f301421bcc6b38d7d031a046c1799571017d0bce26e85cb126d063604383e503f25504076943b0276035c1b299370fe6028437980ff1afa022ca8180192b0a063417984c5217616ec29385570a6e278422887968a6f0f94339876b0d364fbc228c3c9071201169888af1152a305c60a8045181d0bce0fc83e5065212940ef8b7f00ea14dc2c78480831b02241b283e5287664dc3f980a10de603b46b3813b1afa540caa0811f017e03c425e855705e50226a1d9937014203b409d95032a8207e435c86030112114206bc03503361732044c4f902760f943f986f31afa07e404497c31e1a02bc0048706811313e425e849303be063427d808901ad114605080ed06ca13e41f2943b326e1fcc3798d67027635f4aa081f9017e12f42fa8c4b053a55943e58451015e067c24794cc88a313e42e589cc817f1bcc3f981f907ca021c0df84c52176067c22880bf0d365f1c542817903bd17d627c85570be91ae6ac284f907ca1fcc3798d7d010e006433987ff13c2312c27d819f08a117d60ed8c2688a30f9404385cb0b92015cab8858b1ada02fa1b2d5031d9d0bce9bf85cb09ba543c19985f51d5d03b61f287f301421bccaa0993703f203b44b286532f8a0e044009469184503b61f287f301421bcc6be81ae816b00e4295946e814364dca81808b0fe61c0c93d86cd269255040fc83e5010e3b3c33994750c6e5ce4bc3864514c20bcc05089d5176602d422c8a12814302840a484513045022e01e808b01da1ae41f287f30d961bdcc9b81f91d623ffc531989706ca16a481340ed8dde1ae41f287f30d961bdc928950312d603b4c62496b8fe61ae4c9b83e52a820f244b286af24a2107c0d746efaa062dea365c96b0d735504a81869703f2021c37786f1141e1ae41e4855d056a1b2c2d485f7177a3d8453746cb8dde1bc422946b98de21b2c37790e90d71283ec9b950324f61bc477e875f0d9e2826043905083fb2acc5b0408b8fe664dca81942124f61c14aa09315287607e41f28a090486091489f81fd212a0044009804b025618343078d15325a28c42c5808b21761312504c7f3326e540ca10927b0e0a4c54aa08b9d1412356c8704a09810e0ac4a4781be93bb47a485291bb23320c3c17149db93be2e845c383b715d108e6867861b04720bba4b5c03d2a5525162ac85570caa10da3fecf23018e479222ec45f08ba3c8a3ebc7d70fda1f8e3f18d568faf33fc3ef8d02819712dcb2880ca8aef13e4514418180c2524c0c0867d055625ac2d5857685ef0bdc8c7472989165b0a38bc6870b024c9c448801709ea258430386f92cf51a0e9598f81089e4b7a24ad7570ffa12943e59904888f00f43eb98a1088e1fcc34184530c76125435c4447807a111c22984958d5e0a6401e8fe3318214c438b9321001a12544a28f6c892b00f413498a11fda021c00c865920e63d5c8bd930f092a125c79f872929c20baa223c03d13b60f6c1aa925d088e18ecc6096e520e609a24edcfff007a62842e089db0c766304298871726425b94134800d20e63e3c7b685551ae1276e01e84528faf1f243eb8704934306ac5584951982212dc54a48b3942212b425b8ca890a706ac578484f88e62dba169d49105a62d0c125483b8f3a179a04dc035013520b6bbe8c690cdd) (q (ReplayFast.packedGroup 6 0xef64f683b5077a32c24f6cc2907722f7a2a8c5511929278e35b91f48beb1fa437e85f493b30c04b7449d38c56530c10c4181a15247d47e691f10302475a4e4ca551415270e0a7837c8ca70cd432941cbb0fe2df206ac1cb01a916460e5859085e7072c17946158396185238bc1cb0e2d151e0e58546865b072c19642d383960b4a037c1cb00dd259e0e58966936f072c6cc477d83961df2415c1cb1055050e0e5814280b7072c02d49a583962e42057c1cb015d03660e580d883ef072c0fb49a3839636321c1c1cb070503ce0e580f2930f072c808497f8396490a4b5c1cb15a90e9e0e583a684d7072c1354969839628aa0c9c1cb032525960e58b7e92c7072c5cd496183963afa499c1cb14a5244e0e58c66920b072c4b448f1839630021f5c1cb07d523960e58b449187072c6b7488b83962e22435c1cb176921a60e5925090a7072c7654837839644fa419c1cb1b0d209e0e589868e33072c38c4645839619120e6c1cb039920560e589629023072c4b0480f839624ca405c1cb11c920060e588c28fb3072c4344763839620da353c1cb104d1a860e588148d37072c4054643839645da260c1cb10010e960e587d886f3072c843436583961a82075c1cb01d50c760e5869a83bf072c0ef42ddabae1384c2942cd802a53a2165cc9f17ca2f740de8be08537072c0378296851b002c7d041ad9d8e051207bc28d2a8d02ce4e18af1074a02ca049c09300321d8a062ca091a9d030e1b580c316c20114a3694d71ac1030e06182650c9e0a6c02293b506ce42fc1fc864301ee04045ed40c383960a6c13283f90596193c02293b506ce06b454a8ba702962fac1f090bf265e4c5460986a70cb630543218ced01ee2f6c3f2940d05ba3434a4780c5018e030c3e886bd1812156c37585d5181a5fcc49042cb83960a6c35382650c9e0fec1fc886905960c7419a8bdb035e4ed4043809d06f22e24a6a82cd1af90a6e1fc826505360d9c165c1cb2a1e5c145d3429b8596099414d42cb83961a9c13283f926220b2c03784c106ca0e1c9e6804519d91a5696e8661096a1a52402c00b002e1b923e7c00b0f9d1ffe0f181e50fbb005455c47d58da2177231fc267046609b401e95030da2005431f814521165244a70828122b253a4c7d47d3839607bc53347cf802e3fd23e4c1fb227512ae25c84ab15811b9683d86e48c0316c430047c18792598a38ac30b0e2a15623d6c7f101410eb61d68c8a8f4f14a4297803d2b9a1f043d6803d0f4d1f0601e9603010e36f23d6d771146650123d3d3110a5e573401e8a330a5219ac04386372642002c7a584190f4e1eb43098293266e5de48288a492ee11eb604380190cd618dcb5f861a8f4f580c6de4177872e05dc42947998d9e02fa02ac0550d6d1e2e2458b948e4b266c121470d898a022c2524707af9a30fa29bc537203d1c16022836c8e0700f49ea46ef8d9e57bc6d846cb8ee2408a35ccf6710851abe00a8a94876f1abc1db8c71077e31f21dbc3c5076e3312357cb1716060ee458d41c58cce0712342c02b0c56244a2c7c58f0f4d19061f189048b9b072c01b85cc8baf18ac31291fe89a30a64156440b802a2a0a045c08b099d074e320840a8397593c0e981cb1c71074e45e84d0839737ac0e98685039638cc6e196dd1c161344181870d1c521dc42eb85112e6e38b20e5c4d11c525b7470581d31b861f240e587d30d5e13e429585310a6a501471285f31c721c2c18189e30bad1abe56d84d08d1b3f4c06391e688c31c74230410988c647d2002c005021118a622c91f48c3330ec44546158df61bcc6be4611949a505a304c68d151517962b385e48207039408145f583ca5ac22eec7f3017d164619d913e85e7451c4998fcb2f420bcc34d42c58d8a0b122c7c7ad0bb9158e29b901f007a1c9229bd01b08c63b02272c015099d12c61ff812488fb18242918421001600342c84455a476021c258445180e2399c23f431781ca0c5ca2b936688770054b4940d5825e21a406a44018bd6172a1ffc84b005e0c64c2d43e5863200bc6b4892887bf074c4bf43a9adba359a0aac78b02a9060631581808743074c5bc43898c524dd21b2c7d310090c460e98a6c8617003427242fd8fe227f20eec7d103b90bce3e889d280eb01d423e42af80963d52148c7cf15e90a3e357861884870924307820d0c060c44121422183da00546b54211849a377a0eac65703a9035606a970083cf4d2c4ec40fb842203ea0c6c39f05f9055e0e98b9e81db184461a40d787420c2a05fc705007a1c0a050c5bb2851022e36784c480af0ea40f78156808b01140458ad70d9a1b3c0fc8057028210ec044c563250d015e02b99372a06022c0229541287607e409d8ad724f61b3c35e87f328ca0f94043808907921f5406b82ba81135084346962b28ca021c30a904926222db45ad8b632ed22d9a02bc08b008a2b5cbb586cf098a1c02022c0890aba028402283e503f204bc43480872e010116c9b95410fe6540ca1d804501120f242ae80bf01420abc148807b0532327c32d808b073e0d341f2808701da27f47679585150a079c2e980570d7a1a6ca3b8e8f0f2e5ccc97d9221208232c40c68c8283cf3f845c08c85196e31e4622914d194903b664f80870dbe0a3c07687bd0f7e1af438184a703ce32145548b0f196a27bc4f6953e83cf327c0f38aab18f6) (ReplayFast.packedGroup 6 0x11ee71d85110a3613e4c7698651cb911be000846f1d3d0cc603085d50ba25b1c198446f800236ec000847b1cc616dc237844d1ce916de0008e3b0a3214446f397371d4911be000847b1cc65ae47408dbb00c2000423d8e631c7617542e884631d4e18dc23788bb11a623ac26b8e970aa2379c1988ea50a46106a2a8c52b31fd11ee0008e9f08b236ea087c48b274e11ecb7740078baa17442e98d251a4e138469140018002386471d8551000e043c6e685510d05043e31687130a2a38aa003c0010d0e043c70d8e571cf6115c00343318ba2173cb764007866239fa000c10f0002001c741803d0d6d001e08780010d6e1bdc71a40019372374c71d85510d0e534c27c863b021e17442e780070e521cc40008df50b6e37f2398c5d10b9e36942db8db280030c6427c902b10964fd43988e7d02e60002398c843115e6222394cdc91b7e36148158843115e11d49818dc0800f38ec2a88687319663040038dbf1b9a372c3948d84800f18ec71d85d1000e1d84129873111ae63a46fa476188c63a42398c5d104a6235c4688831109a22e4754902b08ea37c451a8de88e530ffc81546879c461a1c08789c11c6a38ac2318d948e2f17542e885cf183612f46184007800e36b2389d889116e5202341c4591b09158ec6a8e5a821f00542a8810f1c750f9642688ee821f00646e28ded0c5e00ac7118299021e38bc1f28e192e6a374c2b181b31d8638541818e0d051e3fa407782910d5a1bc437c89c88ac7388c421884b115e22acc4484171c3e13e428487171c4d0f9631d841f3182158c71583e51c4d043e3418e190c76534c20f84f91ba624a418c810e8d07388c420851b1146240471e88cd061e0c0c26b8e111c1a389c7cc857d930a50822a8ce3b0aa215f415a8e231c0a37b470a8d95004a247c42188af08ea387c3948e1d1fc6110c70c457d8afa1ada2dfc4411c3915f671186f71c6a3f8c70c845b1b2915465f98e23002a0acc0358cc10dee38646ca845b1c690e267d893230711143646088e109121edc2be45018f66340c2e88cfb0ba633e42e78cfd0f7206ec0da805503f604bc593898919ee041464543c187823272274c79d0a22169a24ad0130a02143221ac15d03de04bc3218965092612521f5d4d909450ef608c84f286933a1cbca90c4861307bc00a801928664f3a179c1e930f503ce00a8019178a0a0407942d7a9562d3214ec7f10dfd06fe44582b8823b068c35b405583de015408e81bf053a1284a0089ab0c0621aa14ec11930c906fe08e81ef312e06fc250940107d506fe02a992b312e19d4c41811d0c9a19bc31a974f03de17cc3e180150be243dc24597ff0f8a42ec08c9425280a13ec1f5834902b61542094c1ef002a00642df808d012a07340c193ce823b07bc00a80550be217cc3e39639037e5184a0094d9072204ac09484a50b7e2a04b988037053a13a408e871b28ea438214ec055037e0e440f785f30f8e00542f894d9094a518409585bf2e6200dcc959427025204b4a0096390f860a742cc88c32e9e438214ec5f30f8e17c425287c3217610649d586131ae906fe08c81be81e742140ef40558b8216f414e85bd0b8207bc40582f30d06056c21a80f303de17042de880b05e61a0c0ad843500aa0fb400a8019022e067c3a582d7260e4c6c184834120021c4c14283bc85af07bc2e085bd10160bcc341815b086a0b5a341c5c10d06619439882d785ae3b5a398c5c10d066194179805507da16f40f78147260e04ac33485eb120a2114184c3490ade0c22341c1ef0b8216f440582f3280203cc21ad513083a106cc85948b09be180c4358865256a11347c140f381e63b5a182d46328c10bce2e081ef05e6061cc32830510d60fac9cf83f3aeb26312182c5c1037e0bce0f785c10b7a202ca00830501e650041828ed681e750040f783eb312d01562de85c103de015417984a12802202c07983058836522c26f860310d61a0a079c5c10b7a015407982f3094251840f7880b025619a4a008305208233da182d39f0e3221aca0542f380aa03cc179930712f2466a179c5bd05e6268c16b42f38b8206fec328ed681e71fd407985c1037e1d2c1b581ef0b7a0a749cd85f7002a50041798045099219d47d2883724c630148fb42f3a8c204ac3fa82f280ab16f42e087610fea0a740df805505ae518409582f39986241216bc1ef002a006409d8113022e061c0c98e6703ab073421a41bf828a067c9f540558fea0154079c19f28b101561b581ef0b8216f414e880b27361fd42fb94d901e6334c0df830500aa1b6c99982f30832075416b42f38f2e0c7202ac36b322619d4a0085c10e9616f414e939b0fea07bc41b9459079e0684bb7805505e6508460297e8860b27f42fb41bfa9b2500400a83cb12ee0fcccab839931623da43e684a5037d03cea6c85c10e960dac0f785bd053a202c9cd87f5002a181c767841b2082330c0798aa718423b241828731193d0c165dd830531b5202e4c194d910150a760f789a305391d862de8a0f142204bc2ad96ff09421d84c664a118b82341a507c5c11a0e16f44d1c12f002a00640f794611346044c08b8187009a399c49989450c1e633214ec12f0aae156c3b0829c8f2f239423c8796941331b4c5741c583d207124fec04513df00542644179825e07ec245848f02f2077a4f6c65b284113b600e84ed1485))) (q (ReplayFast.packedGroup 6 0x4cb400580d30b9e120423f962505fa040c98882bb1821040e23f86cf09023f0c14a864f057e50b43b184e73265034e70c932d001e002c000863d083614bc4e88049019e22f42e985cf0cde2b64326864f0902259cc819625140a3f0c15d8c2b0cee1ae41eb89a0819f00f411640499c3237140248e1f000222f46e980010baa033cabd80d309f214a41988e9309b2234445c8fb108ea3a9470486f70bb1034ec858000819f0004c85800109f214bc1988e768093000470c863d117a3714abd841b13a213e402480cf0662374a067c5d11bb2391c6fa80cf1cf101262e88dfd1bc6393c0678e9280871f0c16e40318baa3ec4457890d117e213440d87bd036a07043d9862b0556524c50c955f26e900ae2de815d03ea0692013c493106500060158dc5004e00dc00084f9083900060138037083a38ac01380310a46010c23180270062148c021844b1b46009c01885231c46000471d96b91b663694b218dba8087388c0139477000238ec7538e9d1d46590c73f96b91ce611346db40318062009ca3b8e3b0ba2010c0248de51d2a008c08183191bfd01260188e3b08c6378474898eb09ad010e6d68e3b09ae23344938e3b0e1600c401394771b6e36bc6c580490632363a018c015004e51dc01b80011c7600c402180d31d4e3a746ff84ff09ae235c426821b270e390c728819b013204ec09e87d881a7009ca3b80310086034c231844f1cd9034e0138e23000238ecb5c973730ca13e42318e7b1d32590c74f40439c761c2c01380011b6e36bc6dd84ff0ee2135c46689272e6e1d046d94031804e51dc0188e911b5a118c74a40318d0e009e71d8031004e58bc013803131be38ea013c03100860f940138459000238ec0878e9880870054018802b000238ec2e885cf1b8e398c72f879d2c86395c021884311ce16e40b5943f013a375c14c80d2808700ac6e38e3b0002398c0188e5f2c86395c3ce80150ba2173c0d985b902d650fc04e8dd700860a644968df3109a24a20d9ce3b0002398c0188e5f2c86395c0158dc707ca005447788ed109a24ac021943f033606ca021ce3b0ff6388c0008e630062397cb218e570f3a0f942ea8dd700863954245853f1ab9010e2ea85d3008610b42fe895b063237ca1f2cd9f006238ecc6f803107ca36ca087c10f1d3d0f960008dbb1c76043c0198d8e836739146f9410f8c5a229c881403180623862069c9291be500c60878e23036636bc06980310886116c73683e51d39034e6d7802700023a7c7118e3b0886116c7368e9d0c9a1d9c7488509024a39eccb5848b01a611b2237c459087e36dc6d1848b0c9a11b62c4864487cb122c1f38589098a17b40e641b388b23652018c0011c763a7c6f08e7b00621484092410f8056043c6e3412588da22dc4a0410f80563734341802b821e38ec0008e49005639dc6fb8d0907ca34f4288910311de23ac476884d122224ac0d9895709d22184703898b1c7d00ae0878e3b00023924684802b1cb211646d4402b87ca34f423e8e1b1bee17547d888bf109a206c1f28d3d00560aac092968508f6376a1f2c3e51cb216d473b8d0908de14c46ed84b11bed11be1f284df1cb10f960169486821f38ec23783e5005a521c7138e3b08de043c1f2802d0c4e105c45488eb2206145471d846f021e0f94278879f005a189c20b88a911d6440c3898e1f0ba2173c2c080071a8e122c25e8d490b7e07fc3de87b90ba21ecc3758919124a352ca0a8c9889e300b43138417115223ac88185d109e214542c08d4c8a2b3a6422c8db289e3189c3898e1e87cb16dc70c84f1021e11bc71d85630d0e0f946e78de30f3a440c47788eb11da2134488892b0366255c2d390131ba2262c6ea43e59c7611bc08784f11c3216dc2b1868707ca145474c96b91cde11346d94515821e11bc71d85d30f3a440c47788eb109a244409289571bd2145420c43e59bea39f46ec910307ca0492343c52b30c9158e23e8523291639fc6d284630ac516de70c84f1021e11bc71d85b71cf2135c46b88d1109a23a48818e7d2e6e37640928df48b6f38642e985cf2d721a1c2db871f2dfe34fa38fd6b90e521c7a2dbd48b09be3a542db8dac8e5357e43e281f08e3f043c2378e3b0baa174c69285d3097a12fc56287bd036a07043d985d31a8a34c46a0879d0b76557c7498dfd2d4e524a35cc5bd03ea32fc955468795a25ae4b7f451b89165bfa28cc5d50ba634c40bc8d228a2b34ec2708d4489e3043c71d846f1c3217547d888bb11a6135c457890d117e213440d867d0c4e1ef40da81c10f6613c428a82ab1432524caaf86a48a2b37ec6fc8523291637fc2318d8e89e317547d888bb11d6637223dc16b0169043e71d84f908f6043cc6f98e330ca397a087c4f908de38ec28d85150a325cdc07886871cae5bbc08784f10e3e5592343c5d51be63ec445f884d0c4e0aacc70451989f214542b185190baa375ca45847d1b9e63bc6ec82ab31e21ae479545638baa3974b9b847d1bf6378473d86b90249145627c85150a4237840788563005a105431385d50d0e17ac39488751cf6160444888108e5313e42ea879f0e7e392c0cf85c91bf64e9c9bb86b91cf51a1e27c85d50ba2173c6a393a71cf63ec445f881b2d825a122b1c2ab1bf5146e28d8563005a1454a438e908a3713e4b9b84df0a36146474845b7889e39a228dc4df1bb9) (q (ReplayFast.packedGroup 6 0x21c00c819b031e060c41383d702720c340468f89057203c49648c890506205a1ebc18f0306209c336841f06e104e60c1818f006a021c00c83d707be4b2409c893287bf3f643d796a087af063c0c18827010e006497683d70da21a820fac29903ea4d04ca543d7806a4bb412592c11436007202dc05b169d0b8619c82e0878f33c4178439d892210ca1c9c11903b506aeac68ecd03550cc609d82ac80030004320432d800217ba16dc00127c50a560009330838700040e1424980022032114c0011211086e000890283ff4c440cd915e83eb0cac0cd960283830da40978a850ed6195c13441b5806632e484f4033806600bc80a41b383de01bc463418d9646063482c8ff2834b4e3c0d74171822e1f4a092c18302b60e4a057c191015d04160d7833514bd040e413824881a7495c86983032419033e29593f90b31014600a8a98809304ec09e83de806316444138814805b1a5c1e19311081e3aca013c6350ec6186a000ce2b1b2a11640008e18800f014400980350306063c4994001800e58ec00040078092001c0678031088636ba003ce23005a001c01385ed0bd6122c2c48587039a214a067ce6d006300b47118007004e17b4024845708dd001e0188049000e378422c8d8a800f009c7118007097a12fc067400781a600c402484150baa348c0038538819f009c0168e230992122cb1c80272176140401885d315a2350401580cf166d034e02480d30206147474c410381a600c46f040d38062040c024402d806201240168e2b01a6040e28b850f1bc5034e6e2802d1c5600c402484590e62362a016ce2b004e040c2dd859f006201240698457005a145c6e9402d9b8a01240138e23005a000439587bd0f7217540928d231a76130c25e8d3681a7009c08185bb006200ac711859f00923714000872b03fe1ee42ea81b503821ecc6ec80d3166a348c69d8171097e1ea4561894d08b26052081c103004e388c02481ff0f7a17542e881b503821ecc69384bd097e3524563845708b24f6a081c1031b8a012401680011cf604943898e9f0c461c0c74e4103804e174408180551671034e018804901a63762081c16b09f21722013d9090baa173c69485d31a7e0694082859f004e388c000872b0f721ecc0d98103092207d4a80935919ce332c6a983b30f52250c44489c305b6326a0fac5250b061534200831c820704140138001020614942e541f1802a022a0d9c5cf0baa34a40828e230b0206ca0ddc01514f106962e780271675043e00a83c6820b009c6e285cf167604140b98e2e820b00c46e940cf9b8a07fc3de817302e239bc0678620804f10f4711990902ba63f408280271c390416024843f1c55034e28b8e7a806300c42e7810501a6086c3768ce7034a34d407f80010e561ee40dd81b50f66354c087800103e21c6c0d284f301e200c42ea85cf1a5228fc082815d03e9086e00081f10e36069427980f1006217542e78d29147e04142c285cb03eb20cc08b8e6683e303fc0698031020a173c0d28d3503e2175469498fd1c4621442e58791086907c6a8085cf19ce000439587b9037606d43d98cd51aa6043e0878b3a834b041401880d30002174c2e785330a5a16542cb87cb039e575c69f41058ba2173c6a380318baa17440188d270062015406980010f7217540dd81b50f6606945998d231a5e041464941a58a6614b4ca180a08063034c000803103e214cc29681a48063388c25e81fb01a63714000934f15a250143e285f30a665b242e88d331a9615bc0188dfa834b165402187c30349034e06981f18e9600020d9c48b02075bfcc7e40d381a6388c00085d10b9e14b408181b303e207d424585550aae1f2c0e785991a8d07d671180d3000214b408181b3087a07c62ea85d103ea122c693804383e21f1402141f58aaa2fbc2ab41b383fe1ef42e998fd217635045688cf92c4a06943e192ab1a8639840be9984834b028456841038ba6173c0818e230baa17440d284bd0fe207c469341a5800214b471185d50b9e146c69441039a7e388c2ea85d3097a3492069ce23000214cc11480d3091a122c08180011c4617ac3b181a51cda033c3a68e9c834b012471185eb0002146427e8e69019e26dc74a41038ba6173c69f8e2301a6122c00082292dfd034e07f80d3000214cc11481a52dfe040a0d2ce230206161c2c4843d0bda17ac0d2975511220cb20d2c0010b121aac2c3839d0e561ee42ea81bb036a1ecc2de8d231666338c697810f87665d4a081c5d50ba63492069c0010092105471180d300023b1c98681030a5a1d2a081c5d50ba258945688d2709165802069c71d261a14cc114874d21c24d643c540cf88820122018ce7b00623a7a024cdc51c32012406980010c7a106c29789d1117a033c081949d005648cc3e2855915a1034e0698d088207040c6d484631d05040e000863d083614bc27c89d1117a12642e981031d46233c6f2410388c6112c6c58da30f161cc2069c0010c7a106c29784f9117a37846d78e991d3a0cc42278e7b2d7239b2067c5d30b9e34fc70c80010c7a4c840078009083614bc4e880cf0f963234c8485990b2a073c23b8944819f386400089d1280901260008e190092033c31e85d50ba6106c4e8932d0a5e002400580d302061a4cac2931105761e9c38b847712e630640e789448207000470c863d0092033c20d89d10a5e) (ReplayFast.packedGroup 6 0x24006812f0f062afc21b874905de19e4519804d320206bcaeb95e708323aac01691fa804f19b4003841f29b2051401e866d2a06001c031866b010e006403a95651466522ca3b95650fa21f142628027094901d601e866d000e01cc031c75f0fe251dcb4a942908364c8441585230a5e1c3c22690a123aa474c0e39016800f001c02a81fb00ea04bc06a81411dae1fc4a1481fb00aa644ca81866b007a063c0314075800e644c33584331dad001e0038073946e15942b88d42800f001c097814103de01cc335866d010e006455f96bf06b501ce0039503049a076c097814103de1d2c03192f9053232bc09a890108b23b72031c3db0ae50136a45800728024bfca818edd1fe619b401e866b009a285403190ab00e61d249d489ab1a3101ce4f293910a75018e50a8ff3215e14bc9a5852313ca1d4c02781ef10d611340e4404f87aa04c41ed404d800e4bfca818edd1fe600f4857866b010e0064250878328ea42c402685232dfe50148538a33062e04dc358909c809b42ac29d84e1272257140d78270800f19b4003804d00e6540c0278edd08b2427c1c9806302fa0f5484e40638726154429890ab2c4a3462027c007009a0e4c039804f142a540c27c866d007a19ac12680870032018c48091c50aa222f4298920323f60c5468c91b30f1a27c2027c04f04ce04f409d803d010e0a640ab8079072d018e003804d00e6013c133813d02760e4c043806305320aa4155815700f23f12031c063117a1854c134063800e013403984f90cda0934031841f0d69018e003804d00e613e412689012ee22854027826706d200f404386df0afe018c2988f151fba0a8c20795b902620e04cb5890a80c7001c026807309f209342bf8a150606013c133836907261b7c0318f0f1e42187c68c4063881e009433f85f9126e45ac51191ae809b013c133803d049a021c36f91f52152007478f8343004a2b6c45e853123ee17e48f84007809e19b401e824d010e006436f800723ea42a400e804d081e3c7a026c6790cfa19fc64691d722d201dc13383430aa200e44eb401d83ea580a003c04f007a021c00c8007003a01340088f0d016e64042539503025e05c4133834d07d204f41b2806f02c6059498882bb02fa1684047404d803a19b401e80870032107c02694051466131421891510e965d64c5a404d8cda107c00e8087009a5d64b3298b4809b0064270852722a204642188407098a41448f1401d8cda107c76b40078cda00f433580870032013401a806d0d76001c4c7960d0c2628cca1f9731037e1312003c04d00da021c00c80350d7600f4003848b086228cc688801c800f013404380190cd610dc003943e809b013c336803d0cd6021c00c80631476281405a82bb154a2afc026801108f23c32026c66b010e006401e804f22a210c4026826706ca01d4bbc84c5146502d6336866b010e006403b942d0d263bbc275848080c719b4043801900c61a4c54f4063807a093498882bb154a13e408c812f2dfe02d403185270b424012013c369265a0034505800b28025ae411b80270c261a4c0e0876b05761e3c94a855707a211f40bb4027991a009c6b84237863a1e3447241bfa85a123c0df41c9a14247540e3cfc90962472a0c7c2bf033e3c34322801100264dfc5178a56826f1e2c1f3848b0012004c09b84c50b1217b4499414d9416261c400413994ee40ec564411f86aa57cc1d840fb874a186a069c2330f09033e512896c809f03ec336803d009e580c20f8cea80f30114a11404f81f600f412686df009e2b6c03c9827019e034a03cc66d317a422c9fc80fb007a19ac039935d10662a9415f82bb0c7e01e49bf824a81a73f3485491f5142e475a067d7bd1dad01e69ac898b26c9013e07d866d317a19ac043801927f2422c022804f22a2033c03c80d3019e021c00c804f22a2045408d8119008a03ec01e811f14661d7c4bd8a3c823f011433698bd21164fe433586f302724bb408f4139807a25ec528977103f6266a069c0cf010e00640279151008a19b4c5e908b27f213e407d866b049a034c20f8138823f40c452840d3810e006403cc22722f62afc369848b00f20a2435140cf8cda62f48cd80870032013c8a8811502360464022866d317a422c9fc80fb007a19ac067899b025a07ec0699785157e4d941788a6b07b603da069c03d12f65dc2067c24b05a61b44402828b07a205f48c8404f8232011433698bd01f600f40438019002208cc11b804f00a61f24067919b108a22f42a885310aae2854bb882bf0746167468c80d2819f021c00c866d317a00443e48053046e08cc08c804509f203ec01e824d14a227dc54e82bf05760e8c25b839f1dca047c09c9479019e47c4c058b2a827343fc48091be823f15c42b28c9f178e5bfc2a8852d029903ee04381392d2604e404394e90cda62f4033806b05a6047c035806d00ce19b401e808700322e14a4880fb044e04e4c5e866b27ca134c4b587c30df608ec17383d502fa111208fc06b0cda00f4043801900da2e140338069002e04e401a98bd049a1f1c89186f30d9e266c0e383470e3a047c27c96e7083e41444ee40fb827200d433698bd007a19ac0438019031e072414183d700d601b41698a0325da4d649b2824f01f61b3c37d896a87af021ca7442838272021cb49418f8cda62f49e14139806a19b4c5e803d0cd6))))) (q (q (q (ReplayFast.packedGroup 6 0x12b456543a1894e3df4ca09050846b13e42fd82348727300c0438a92829f053cadd420b8416594a1c2c3011d810deeba7947486bf4a0487282ab1fbd05860b08e8486b30d7c8dd835923c10d7e8f08f1b08c6479431b844d065647221adc01507410d1e1a391e123ca118c78d435988b23c6a1a3d695304d0cae326823a863704b4acd4317a11a00f44dc845285ff088455d8b2c85ef1f143e587d12be62002173c2e716d50bce11b94d485cf597c42242e38c6e08ea16ac31b1dc10a4e0c2819103bd010e2dd8042842b1834302823a83cf08c4aff95a32b2650e43e8827f05aa258ca7c407f898208ea015c02b020d0136b4e8558805701fc31b93210016106c20f9477094e196c11d98bd0c1a183c324804d1f4e1d2400a84cf0992079c1cf802b042a654c11f8293035e29c45838af9162607a44c64293809a18dca3b807f047618343078649317a3e9c3a480152642002c0f38215047e654c1cf841f094e196c0d78aa303c60812015c23b0c1a00acb56848103a220b210ad4770c6e107c20d9321001a08ec30786490c96013403f860d317a3e9c3a48015099e079c0058293042a4c440d78bda842b0a2c94783fb2069079e026863728ee01fc11d860f0e920054267841f057e079c9f4835523661d4c1e0404d8c2a01320bbc2bf02ed0136003808700fe18dc20d9321083e51dc02682bf072e0852026c63704761bec2609321001a0a4400386370476192cc5e804c842b05dc3a9852315a61c3a102cc9d1916263462041078c6e4f8203fc6f715b2618203ec02900fe041c03e8083042901fe102802910524d443fc884900fe58f2169cdb509b50aa64d288f085170c741c2880085074b64282926f259a443496d870b05050a267eb8e9a85070aa44ac892d109a4e1c4948ed085032b1425b8d3e84e30c3c17b4243aa0215349c9423b8ce6001c3374099806e027404c8fe3314905ce31b97dd299e19ba002c81927ea05cc0024237800e0ab40a2803d0da2021c022908b268a5244a70864f297a0a040a381ef29d20ab432794bd028e07bcc7d4201877e66220fac37b26d5076e3e79902838f005400c86030c1a170a0e2c31505fd0706a3b8130837f2294577416586220a82093c0870bba2ae2090c0070e0103f60938b3f02ca048457080fd166e1d5c0438a77038a07d20b2c0fd166e15a459f412781fa2cdc59f8569167e04845708997167a059407e8b370eae447c49e889f037e071c593412183b62c9c59f80fd166e1d5c0908b3b0442159c5848a751681048659f81db164e1fa40b280fd166e1d5c00a8a7703d20fdc44c89350ad21e0446d81fb024e113c9bc854b1632048475e4127967e03f459b81db164e07042b48165002a29dc0f4812716320da47a14127967e03f459b8569024e08dc3af41c182ca076c5938b3f0fd2005453b81e907ee226449a80fd166e3ee459e416582ca2c9c0e08b3e81fb08045938165167e03f459d857104022c9caa5899f0c62021c53b40fd84022c9c07e8b3e840308ec59f81c104862c6459f8201167607ac34a993716790806100824316322cfc1b39399038d090e12181f5002a29dc59f80fd06ae65ec59d4243802a29dc59f8759167a071c33084b9164e03f41ab96bd167508ee00a8a76846f021c53b84a7097a236459941f5808a2c9a0edc1db167e540c1b581f927862cdc3ab8b3d0fca08dc00a8a7703d612ec2b381f515e22d04584962929ba2adc1e487c50f8e2c6458f95950f12000457d41f5aa0607d45a04237aa062cfc1b581f927862cdc59e801514ee23ec11b8403167508de2b393ac842f1f7c10b89350b1e1dec4a587bb3011085e3ef891b12921b620facb3d0d3e0a644f141dbaa362cea0e3c1c7038307047da8b3a838f2cf400a8a77038e100c59d81eb0d29071e59e801514ee0d9c1b5970716322c24570875900b2071c49e885b03af411c10f9420838f19844dd8b40838307e41a6801514ee1f9c2b8961b11f224749cc8b3d0cc258d457d8b0906be0d4c570892f163105960e38b3e81fb005453b812f03f60704c898b330be203f40b2805902822b84b9b81c9800e625a07ec34d06ae03f458c41c786ba2c220e0d35d167a1fa400a8a77069a3a1c44c889b126a247425c98130cc21eec3bd8b410e6e2c220dfc01514ee0fb43f6818f971662020b2c0a7095a52e459f41639e0e03b209bc00704d103ee121942081af13e4461904081971a743d240b781ae085a05ac8cb1c6d023e25293331b3901e63f482f280eb1f9c06540638a3e405428991be809b01146f7404980ce0122013d7790ab2075cc80401d8c56136c3ce8358800f19b401e8087049a540c003802709f201348df90a912020b8c14c9831003a580c19589f5120e0684bd8404d8cda107c003804d28ee3f3401e91f50de61bec01384f90cda19ac04380190dbe093480d90a92c060f0c4ec867901f64622026c0070cda00f420f934b028a09948fa8f1f21523d84b018f77226100b684083ea804f001c3a58fac800f19b401e800700c6009c0f7802d03b62b6ca34402d83de04640a0812f00e5009e0138007005a5ae437986fb094e00f4336950300c619ac0438019083e106c99092ff028a5004441800d14160d345c58615080e06bc803402d800e009c01e866d00c619ac04380190dbe093420f934b08364c8403992ff29b2) (ReplayFast.packedGroup 6 0x5400c81ab06ca399ca29820f03e506ae0c3815b02ba0aba0d4c1ef07fa059402b8c39023246441d88b25041646820b2c057066200540b24193841646d2069cadf21c1015e02b811702260aa409d801500aa064c00c8e67018b1314038c0c506b1015e03882a906d604ec0898119022e01540f780150032015c06981ab03460c5c37c86f1098a399c1b2874502ba31dc40880b681a7015c038820d02260afc186826880af01c4154813b022e07bc00a83112832015c0d480d30da906a60f78071002a0aa409d831128320dac1068119035206ac1d897e0835301c40f78015055204ec188877d03520574a0c836b0232015417482af876201f63a5820b01ba4a0a038c0150032044c08b82a9015e399c5e281850336067c09d820d023201540f7826915be01f441382af0c1e33bc8ac83bd00e2335415a8ecd21c10ad63a582bb26222fa406e820b25d10aa6106826c8503176c5c6834f06ba3362113c11328720bdc9b94171844e04bc0898117002a0064029917b1cce05c2069c0150032034a12dc0190473399c0f9420d841a001c02a8015045f3df41ac420d800e015427241e185520bba074c1eb01d1071e2398c16838b09c490541b9838a483a0a7c3ab029d069e00386ee834b1f94679413f825604fa0b9c6510739006e00d830a829b0da40e34127841a08e208ec4b90735039625387268137005425b85df094e167c0628f7d0272039456785ad1586047404d815d0d9e0464a6084af011a0ad41e696a50e022a8c4f895ab057a069205fc7c3017d026e2ef813903de129c2cf85df018a3df4367813901ca057404d85df094e167c0628f7d01ca2b3c2d68ac3023a2ae455183d32c4a138414085491599047636783ed024d026e0d481a7317e026a072c5df01ca12dc043846a81cb177c25a94088183020c565869f159d02d62c98c148163523c28395ae808f011c9be81b9045e23d2045d89706ee022203ec1ef31061a82026c7f30169009e01383590056003a013c4a70ebe129c013808720a21b3c84584a2804f009c446800e804f001c007c145132a09b412d8bae801b02c426e400b8c760134990800f0016158431d804d26420024013802b001a09a403e84bd22f6022203ec01504d21324b1886b72d96523c83581a2801b18ec0269321001a002420f802700560b5c33b93e90fea022451a92290ce25c84a108b7b029a06ba026c0270c764d2c990800900fa274404587c50f8e1be4b65822d099e65540268438811701f40138015011621a203ec02709ca009c01580890182009c37c86f10c764c84007800d00160024262841f08364d2c01584a700fa039418e93930f1a5524758842f0cb20adc0399421026e0e7c0228e3681cb18ec013802b2696106c20f93210012003400796b900fa1954a00888280fb021c08e8439044e01cc3079421026e44c47e6901b1e3e42a48fb84f713662a0c020831923d6039403e411d894e1a5c022814528d25d841a681e11716101c16e40c1804e18ec990800f098a106c015948f2b5e1a240448835044d009e0b9875f018204740b9803d1352009c1ac84b71aa105ce7f180270c761adcb65817304762d1c3fe8fd0823b4f54013957b0c76106c9a5803d2b9a0472060c0270c76030420d934b007a1d7c08ecf6100e66284a8a94052ec2148c82240c1804e03041ac8f7d0bee047216ec2dd19fa33eca768d0285bb25542134027802a0b74013835915060e94687822d0176508216ec0270d6e05ce4e383591efa0e942fb822d02e6068c13640278c761b7c520830f000e62847f683430d5a106c99081370786002400584470112196421c861b09c60b746bf802686870c3c003813707861dfc044849d22f50c3e0438a8306b200f422e907e85fb0b04a6a42bd8c6a5afc3a4874b09ce1202139c3a708320af2132c3f529761f8a127ccff09722ae20f9c4cd03e5007e1278035001a007c1eb8265049a3b3c53586750e0a00e40048117008a3b5cb2f8aed04e509961eb824f0072007c14c800902360d0c76b8f0d061e56bc132867505fa2eda187c00907ae00d401c824f0576007c09e813b1dae3c3410a829b145e0d942499826849f00e47f4820f807a625a0f9d20906b1007e00f83c304da046c2c6801f041e00541e1825703e6100c1a341f3806a07cc127830e868f29642678346861f083c00f826d04ce193c01c800904964d941b8420f803e099c01a81f3001a002c09882eb14d608c4107401f8012007c12d8a0129aa08dc33a424f822e2bb200fc03907be41840f98299006a007c006983b12de114c87083d10432210c45783e514d604c438e82eb318a093c18784830916327c3b985a31f62476a1f2c3df007243841f2922f28710f961ef803908a6129cc1d803503e60aec13782bf30ae045c08d83c908061d2c12b8ae682d305a422943df8072002433a82f385e605fa0f9c03907ae07cc1eb8633078661e21ebc039312d0f4684f8edd08b642b217cc9ff0606358212bc25704e20be485842e785ce61621e1c00704d9096619d82c703bd08fe09b899c841f184c11f41f38c660962035c01503e601ac01a959d206603bc1b39875118d07ce03581f30aba53a20f9c06b006a4fa410783c3030640cc0f980ef0c2e077c73384cb24120d1a1e1d37f209e057c7af9458848f1b4436686cf048e4bc21d2c4ab1a56)) (q (ReplayFast.packedGroup 6 0x62ecc5e86372e7101ae04380b3000e00f40c3806b094e2bc404e834d17a22a545b0805903c60294066882311f2226c0cd8c1126fa305a0cdd3e917fa3dcc60b406b807a5a94c138087007a061c1a686372d2a08ec03f806b13c21fc45ec8c9f152265ec5f140b3aaa603b4096819a813b1b44a0780ed008a027401e82c101663c4c8d9909d1f8a066c18f819d114244a4a4980412de608aa0cec00716ca0a8a0cdc00706d902ce003836d033a066c37d86d1033e02cc19c831d0d220e3cacf40b3833e4d140e88d170f960e64059419f8da2576c0cd803d030e001c5b28335030a3b5c78681c7097a1d1c0be419d8da2001c1689335291e2d9405c8f0d1dad066e01e818706b25a94519894708aa001caf7948f2b5e4cdc9e88610833300f47444187872e457c14c82151fe20276368940f010e02741889460830b51d40038ece8307002c7f44171806a582a0b2cb8f140d058e272835882bb18ac83c409ba85e026cc054159ae56302a0abc3610cc6660c1fb87bb0df904ee018830482334e0447194c4822f0d340188a5c82270cd4a1040fb802a04f409d815681e7093407d40ed8062518206ec05519f902de0188390815f07bc0189468813f00c40a2408d80620fa203ec3c3055901be2b395fb286e1792035c18d06421d4a02bc3cf009300c40f78141061202540cc403183de045c08c803100d60f3caa880b700d600c43c980150032044c08b80491cce01bc0f7803100d60f3caa88057023201540ce9209099601f433a8efc80fb1d2c6028bff25b501260378113022e015400a808d006201f40c1815900d60f3c02496d080fb01ac01883cf06ca58a2037c03100d63fdc3c9406b83de045c0898057009201bc057806b0062015400a817101ba01f435680ed013e0ac40798a7f02ba31dcadc81bf0742131417a8d9b16f503b601881ef022e044c02b804900de02bc0b181d1178a44b4076883681bb044c08b8055002a096c06e807d815e00c40378ff700ae044c08b81ef05760afc0c2807d0729037608b80af006207bc00a801901ba3a84037803102c73fdc15b805703de0614413872481bb00c40378ff700d6015c08c81ef013e0adc0c2899b18a1027e158809e816f514c7f440af806201bc7fb80570226046408b80b71d9a1084301912d015e0afa05bc06f02e204ec0188ff700aa07bc00a80b703be02bc0ae82730e1a5ce205bc06f02e2015c089811703de07445e2891321c101be0898119022e015400a801901ba058c037945302fe0834057406f806201bc05b416380de00c405b801503de045c06e81850226046402a945304b6077c419812b06e1037602a801501ba0496267822e81bb01bc01880b700de045c06e80310232514c15b812921c10376018806f007a02de15c819b057501be089811700aa0054037808d945a56bc0f9406f80d6012408c811703de02340c280b708426264302942105360a5c09d8057023201540f7806f025a04bc75d40b7809204640f780b72afe037205bc0491ce2015c08c8055002a006405b860f0c0e27e424383331c6102de0248e710226046402a81ef002a006476280b70aa613d4097806f0de902de2cb84fb090e24dc64a408d809239c40358031023204940468e9b0dea1814309942516ba02da092c1ef006201ac15f809f85661a247d4406b809200c40898119022e07bc0c3806b28a6027c34480f301bb0a6c095812f06e1027e0188119033e044cb3382b680fb03cc037812d106d01ae01881130232599c68d4049802a0064089811702b601241b28e6700aa0312024c031022e07bc0248031079a044c15b8341061a089a024c285072900c602b833100620124845895e8093059402b83310226045c0f7804903be2f1440781ff0226015c198803100d6045c0f7804903be2f141e98163013e066c0cf880f02ca046402a816b00fa1d2c1058a9722e6496c8a292571fb643645b485ad0d09027eadf937280fb01ac089811700ae0cc40f7804903be2f1401883d302c64fecc90835080d7015c19881ef0226045c02481df178a203c01881652c520ec48c881ff1871012601881852c5205740c281870062015c08c80550762012461c80dd247d01260ae81850306061c018816500ae0cc40898119022e015417481b30c2655fc883834506bd00c608980310232599c0b2819f072e01543a5806a8063059402b83310226046408b805503de00c41b3874b00922f141b280af0e8a0574092847300fa56e406e809f17cd012602481ff00d7082c55291f68093203c1e5806b1e0d00c60188057002a00640898117066207bc02a8119035608e40ef403182321d2c36f8113022e015c198811902ca06a401881ff127e06ca018c113022e015c19881ef00aa04640d581df178a05940b580150062066c1e9820b23fa42c49018fd501ba18ac59086ed03ea451c8b840318032399c5e2884f240a11cc0248031090a30dc61485473046157c61741ab830a04940d541a9939a609c00a805706620d340b2811900aa06a418887a08353129c12f8bc882c706140cd819f00ae04640f78c5102c625fa0b2c05500ae06a40b28113022e0cc40f7818503be005400c820d9cce005426383168353015c1988113022e1a240d9416582ca06a4106836706820d9c02b8119008a4fb4359820b12ea182a106c1a902ca044c08c811700aa) (q (ReplayFast.packedGroup 6 0x30600a80c085ff005417f402d803200b2191c01909d907f600a81fc86430064206431780321c52188c0190f910c3e00a85cc861b0054304415f8032057a185c01513790c2600a8b4885ef00543d740ab802a02aa09cc01502710bd600c906e85e300544d842ef8032399a174c0191f650b9600a8ab285bb006419442db80324f3a16ac01515750b4e00a98d685a3005487542c580320de215ec01515210ade00c861a856b005454d42b3802a2b02158c01515910abe00a8acc85530054551429f802a29c214ec015159d0a5e00a8ac684cb1b3c56b4163853e058c2f341e583ca09920fbc1f7178612a45e0429380160a72147cd61093e0c6480442898fb264f49a580c50a76180cc4f8a80850b001c141c00b2c55049600a812482b7056cb56401d85a617fc00e41c7a2be071a070c5391652022a01fc03f01c21fe2139c5232cf1098e31e905a84bf2a5402c8b608243002c090425b8f121a0212cc00728c90906005800727ad08a6052822905b621bc1918710817f1f3405f423b80620f6a0aec62f02b908e61d182bb050a5b8a117c01f028908b600a8fb10c8e4dd20efc1df052640bc1a5422b961a116416a422796021c1a10bcceb2c05042e60f83b90215083ebf786e6841b098c37541ff843e56bc62e41f78aea2b9425485a515d107d63308665175d026600a809883e70054c7a41d195da0f6a0e1d421150d06fe327823a836702947a64033806608720d5c157057e01aa00cc015003106a60e1886d0589069e3ac81a2833f067c1bd408d802a02320d1cb512dbe5ac20cfc321008a001c1b6812d0c6a23220cec0a70d864f04a65419b8c6a61e20ccc6c50fca1baa0c3c635065503c654484fb01e261420c2c01507d1060e00a8e8e82c74e0c10e4047808e1d72072c987075102ce07280b282b3002c0c141578016054c7f4822d051e00f40fd80152d965fe420f93210b5253640048439094a13242fb81a282a7002c35b414f9fe6097480f403d801600542678359002a3df401e80151efa050625380b8810f25f40438afe826f260445641298c6e0caa056d58f0e21022e0458d37026e33dc00a8ac3097234e433080ad1816282469d40ad8252022c09b801500aa03f469b8d390cc233dc56181e909721fb40568141069a0da41fb90f90eb6325466388951a461edc362888918b6053cac88ce4828304a409b8d3919ee32541ae919b0ad24d7469841378252546c0564129811634dc69a84b502c5022e69d8129010e03f4056950319ee4e0444e88fb026e02b400398a3011504de69a8b4926f904a669c80ad2a06021c02a8d35169215c45c9849a824712cc9dc40f9843e27b2056cba51a7203e40438ac302460d6402c81291a6a12f469180a7008a33dc05694b88253021c56187e703d615c42f488ff113e01149898cf6824703e40438ac3024612b46914123824603e4c8984a7010e1e6412040f981f204dc07c84a702465b9a07cc015025203e467b4129802a2b0c094805501fa078c69c8d370fca25c45d280ad330620fc3628d2318b656bc10f805913f504a669c8d370fca2e9469a8015158607ac0948cf7015a255474381571136247426a8d0a8253005407c41238252050400a812301f303e469d4141825204dc3fa8122826f00544f941298fe2021c69a87f319ee2b0c056997b1a71048e69d8d3719ee02b400a8ac312e234e43f481e907ee226c48e8ba50fee12e43f4835902ae342c2f5879d0cea47e207ccac3174a34dc69c80f918b6219c0d280a5198e245c9e582c5043e07e41b3944681f325c469c8d3701f2100c9f4834d06ce0e7cbac8c95042e331c09181592a6a339207cc4cf06b103d60058701098a002c14e87f128ca07ec02294292e6e0504bfb813705ad02e6005870080e31d7c038400b807a002cc4b40b39e9e49c42318c2c80c7147c03191c0808f16c402340ad974a0d8469c409d8062413a04ac0072e42069a03ac09500ea001c382803d00d604b40fd8055314a0afc043929a812b001c382806b007a0afc19c80071d9e085403598a50572025402a875f0fe2021c379831d1d1e0e3c17840958672027404a82970df61bcc55a81f680eb001c767947500d600f415f80ad1322021c04e8c9f00f6326c5518c410ae2029403a40ad817201aa04ac06b314a0afc0598007012a2234c13409586b202540038ecf28ea01ac15c82bf010e51dc05683a0812b28ccb52800700d60ae415f809d042a3a6cc528087003203d407c9553012a0db46f783591a5a0b9422883a081f3172c04e806b057e0ae4b5280f5000e021c1ac800d066625f207ac0071d9e51d410a8e9b010e62f453e81a713220e646c088b3141a5a7c1bf85c505050276368940f01da0274262806b0da2503c0c2809d042a1bdc15f82b928ee03d407c827f000e56bc2e598bd2a52409207cc27f0a7e14f4b4484c5017a4ccc4b0854f051103d6035809d0dee02e615f98a50167021c01894e8813b0274ad7803d00d60afc00381a7111a108c9c49539317a54a419e8a390176523c519821503320614368940f010e1564b44812901f202cc12c813d1322614429f8cae8167323c05991ad0e6a21fa059c97d01e90276035803d1466001c0c286d1281e0b0414c8087003262ec2ad809d0f9e4d1405c8a453046275496b910b1ef2454c95692d50c4e00947c38152813b) (ReplayFast.packedGroup 6 0x523c66d817d04de0552074c04701d2601407e40e98196011cb738043021a27bc68086db017a05e40749332825f011c065810d025e0bc44f78358825f033407e8469008e032c0868cff0fba1b6c05e93330862340409780e919f606d46818cd717fa201417441b5808e1724a1440e9808e50a42cf8043048603a40458cdb1072340c4a681b4821b1fc40af40e9808e07ec68187ff0c86059c66d84132121033602a804681970db49ae80468147009c0bf404799fa1f7425b8d010ae21f9c0868b9900b203a47f280cb1e0a033405180a5197a33d43678c53008e03f40709306808f1b7c3ee84b7143a28840418bfd29c2336c0238d02821b049467e8d0107860d340708c8b01fa5d7468140cd8fba33f42b884b70f4a23e441181eb019a029462987e71e0a33d40868cfe838b00cc0a2410d88ce108c08641bb8f761d6a087c10f182106de0bf9307262901be3f3806e836b0ecc12d40e581ca258a0d8c157057d06a60058264834312f412040fb806203ea0cac00b15ad06260059464830b002c37f415f80160962014c00b30c500160148004826704cc18b40f782be03da0c1c95322e105be01991b0807f00fc070c031008a0c1401884a101da04ac0038aeb0111014636f805101c20e4a0b6c5eb25d21c64972416387c60c9419381a881530b5411080a905fd058615484b91939053e138822b0389049e07e8c1501060aba00bc011002e049a0a4c00b15f9037e06f901e826f140c0fb8b5502c1044617582ed002623f2086c4e52bdd03ce0fc836b2785038625381392951037e3718358815307a40dd40338066018cc4b4033806600c4031819f034261440f14069a03e1b2c80d4063806e00cc0c481a100620654b1d8063024a0314367828905b5018e02a8032807f0154092403385a6008c019947704d200fc044405d95ee092a01fc3691fb100cec4b818503b2008c14c82d30876055c0cf8ed7049a06c40da80e10432212c4558843115e193421b848325f2609c1f3841723725aec8b0402f808a5c1a011c03f312e055c019803f0bae008c017818503b20a6416980370cba017403195130a4614dca58884300d2019c79383ff1e3901a68fb913123ea45a48f981d323d5019e231920107fe47b2031c6712e410176044803fa8ee3b5c01181d9053200cc0c281b5030610ec0318157033e420c10c8843119a62dcb2f8541033e5cd401f854d25f2609c4ec868b24520a2c8c0403fa37a4104b574033806651dc07040339dba42b423190a8804700bc01980232162067cb3f9896804706140198ff305a610ec011803f036e0f4201fd0ad2842019c079831f066a426482a90a88047076401981851fe60b4c844802f053210ec01f805d28ee008a02ecedd04e6427c22c90a88047427c202872b1dba01a483a8157215e189c33f82091fe60a64853870b0046218c41e822310e2428c0ed853d18b5008e84f8edd0046595a01fc65b02ae42bc33f859f069a087ca6a80a92a1e09841609099063e21644c088b510ee21cc46a885f10e209e413b90a329b6017421482530b02429a019c02f030a07641698183087600fc01981b7021a037c76090090222053a086c9750222358206fc067053224a442180df021a09cc088982307fe44bc1288f1c822300dca6a950f14fe360a086d42101e60c7c19a8136806710ec0ec8299030a00bc01f803280d340240a485211ac100ce97c80331e2a127c71e4033a5f2018c0ab908304ba058c019884b27ea1c8c0da84591f3a052408680a901c64602031cec1202a116480d403f833e59fcc0d907e805f06140ec829905a6060c21d839f02ae01a403181f3036e00dc02e8067046a00fc088819f209614a4a1085d701e6186482f831f0676197c18788ad005e0fe4180821d1086037c6c482de8223055c84180fd02da3c847928ec1093e00bc088416d82ae420c12e802504a2058c0b69021022240720b6d08302de04448b58efb066647640b691fc82df480c8b7984323ba44dc0b6c2fd20a5044610e8843115e04443ce85ab22e25a1c8ef4111843a211c48796970cf6459201fc157215e42ac76e90891fe6428c84982090046102407e808b02de05b419690b10c4e1e7408886a90af2243442e88af007e09ec13c96bb09065074364886d111e0ca4103837c865b067c2949421215a186422790a080c7018c070d0a91dba116484f406380c603847ce819f03c714fc04540e180c6038483f98231c7a067c082950e81c311647608e3d01c20c0424f8f0f033e15f20b1c28f14ca02a40d74069830a01a40318ba50a7e01ee0cf989680d306140ec829905a6055c0f981b7006e01a411a833901fa2e9403d85290b2e2ea42d58bb080f701ec8fa90a9203645a48fb867f005e1e744e9407b82c642bc76e90b11fe6424c313879d004601ec9944163a106078c24f8f271e4a3c0c760879d005e058a0f1d083004a08644218847121e01ec81090231076403203dc40b03c626bc4d9806700ba01ec0b6803f067a0d641968b73291e4b04a488b750f8e50a219ec4a70bc243dc5d54339830a00dc11a81b700ba076414c82d30306055c80e90ab22d647ec31589d92962462c421885d04f60dbc401938f0a76544a00ac01512a1097e00a825e836f00540db424f802a093a00cc0191df1045e00c8116866300541d0432b802a5c22194c0151ff5)))) (q (q (ReplayFast.packedGroup 6 0x234012406dac76625a012c00b0dbe009427c80e91e2201f414c919f021e043403691972286009c8c9410f845e01f2086c07d01260a1a074c007008a2312069c29903b100de00384d0804b0514018828d0599001e1e180e101a600dca898007087600942e581690525009606980372a260234019834d004900de0698037011a0f0a01bc14501a607240198099006e034c01984ee806f034c0e480370242001c29180e90b82062c0cb830b03e202241348493039a18747ab92c1058903a6069803301310096069843b004a001c005833f01a23d940b497e1052606540ba87a32b8a04e4598997b16a5034e07480d3021a0094003824d00161b7c062896f067e0f440878a172372116c78c40e9804e034c0038149021a0a0c0148121004a002c09196b91fae04ac07480e1025d03a61268181015e118c074412f8b8e579c0e789c48257001c0698149001603845764123800e0222069c0d300163c94084802481a7048c069824d0dbe04ac78c8a171db904ae091802501a6093436f846323ae285c8544123804a3ab42318fcc81a7001c06981212d720222069c00701a5043e09080070916438207fc08b0e962732078c16b01e22f4c61b810f0776080a078c7ef0402305c39d8c6281d30f6c1aa8f1280cf0ad446f82b2804b0f0c07080071e460724856802504d203a436f83c3049a002c07e806723f203c434388bd240202242fc8f57053245b417b94d080cf072400390ad1e4609a412697372af6407c90084db011245ec8f998a3136a019a078d01f02ea05bca5940e9800e002c8ff40e78532054a06ec3db02b60f4a06bcc11182e272c3ae8bf68197100c0228124814f048c41f844f0691004605380cb01ae5d642dd804321ee004476b802b0111035e06580a701ae16ec02190f700223b5c01588bd20c9035ec3298b88197029c050802f21765cccb9b874b07e5029e053805501420d3407f80cb01ae00bc85d9737312d035e07e801b0ffe1f5c5c583f7113a20e406e80d71a92253c6ab40dd9a9665346ac40d78ffe035c25c829d129e0a5a06bc6610fae1ffc00d83f71136247444c89353026248c3dd86bf0d8226ec2fa8a4b148e353439c872f02a24dec06097d08197015407e82a9193a327c0b08ca119321f940a885ab0162006c5c5856a81633274154836b06ce17dc5bd8c7313de219c0588c40814f02845e69737008a1fc476b80a714c225a469082852809029e3af8bcd2e6e3b5c0fd95710fe205cc20881848143028402287f126ba07eca148147157a55c4b9b812b25160b9cc2b800721c10286050935d03f6051c09580a700560dc2053c05501fa07ec0a38abd27f202849ae80a70236032ca1490bb0f86006c3ff8b8b03ca22644408935019a035c07e87ff0036350c6668d592c8e0d3c67495ad05b22bcc1cc40d7803621f48cd85691a8a350466487370cc2069a066cc9d192e327c63983571f71032e27c97370bd616ec29980cb0552327464b8c9f19423264330856919ae27a2065d0e107a2053c0b98a72814f01540fd908b0d36007c39e40a1a6ba07ec0a390f702565cdc3344047982612e43574011808e1f0c00884390142029c2dd90f70f1650042cd40a78c1e180c0fd808b273e106ca6c80d68143004421c860f0c06011c3e1841f0142022c9cf80f10bd619a2050c5bb21ee046c3c582f48023011c3e187db00aa03f43ff81fb0036002400881cd072a0b6c0a58167069a03fc0be83f7113a20e40bd859f21ee1e2c2ca868707aa0a8a023c1fb2852011c353858b03a9011e02a81fb2dce50a40509913091609aca80817d01160f54023990b0b1a5f82023c16530ca125200dcc8b019633fc3ee80c917320164023805501fa1ffc0fd801b19f22f34ab8875f0b3e33d425380a7084a4ee440e881f1182249424487b10f6e033467d87ad01160cbc68140cd803633e421287dd014e03245cc8059008e015407e87ff2772207446084890f7e208445881510a1a09242a294990cce3402065c0c91732199436f801b19f2340433a856923e5032600d8cf91a02011c3ee80c90fe2057c00398a319ea15a4256823d029a0da4219802721c1032602385df0192037407e40c999fe340c12783ad1a02006c67c81bd19ea198438495dd126224e46298889123a30945fe9591291e559c66d401b8192006c3b480470fba340497680e72bfe032c10f917b18a6644c052987d19fd03265cc80cd00361da402381fb25da5014680866714c203243f89571179a0c74571813312d22e2c14889ad2361032600d804703f64f0c6458b991a02199c1a692ed08461f7402c80cd01fa1ffc50e8a2119fe093c3f29945313633d462995af043e411c106885910ae21543dd86bf0d82224c412893912361dec4dd84650192617c316872f01064dea065c0470fba093c0d097f48037006c67f80470196001cbb5829280371b7c127801b18a61f7436f87d7197a011c680875901d233ec021808b071619843b2856f30b903a665e87590dbe1f5c681801b18a61b141f087870cc20a5200dc0cb008e1f740868cff01d21f143e38d031a02093c330805501fa04bc021801b19f6335c5fe86e502364242097c0471a02340c045838b0ade16cc0b6835881d303a467d812f008e032c0868cff0fba093c06680fd1a021f94330819d285233d42cf815517fa335c6814155ab22) (q (ReplayFast.packedGroup 6 0xa64b5f940d0e962bdc0208255001a3e8c0418091298255ec292809904f902460cf829907b60dac0fc836702065084048808681072bdc0cf829902d6020c1ed836b03f20d9c081829d28421a7c043409b853205640a2823b00624c4414c81f908064edc1ec874b19c21f0c1c3852d207a1ba204cc50b214d02560ab80fb2622010404a83db06aa064a04ac15700820f6c1aa82a30a62071a003c0070161023e00380cc808f001c0234089800e066a043c007175902160038c1280ff001c2c9407d800e081203cc00730f101de00383c080eb001c1654073800e1ed2038c0072e9d01b60038fe680d7001c36e4067800e19d2031c00718ad01860038c6480a7001c6354051800e3132026c00709c901260038c5e808b001c64e40418e96067c29a989680773f347e884631d5900b6003800f006602640168157001a01241e040038632000a01bc397057e00dc57883c5182d00de0188752804b001c0ac800d016a007401d800702b20094006803719be0ed41ae83f1113224d400e8d571f723514008909080771cdc0088002806f001c0ac8025001a0074201859327d200cc3fa9395006e1cdc07e80c11fa900de003801d0fea4e540ac8025001a100c9f48033006e1ed4109829d2ac203f201bd51b003900960038159001a02d40128bfd003a305c1dc8737006e46d42e083da806f009460b873700060564a118472804b305c0038159001a007420180b527d2304c39b80c32402198c012402d806602343a9402586d61ed2005c003026a127c22c8b4a800762dc012875314be42c40ab800b00560d6400180631fa9000e8588753035e3c9c0638003049a0a3c082811106de0e040c14003a9260a9c4258003102621ea014c46323ed009690091f708c63c9a011c007042100760038124802b06e47bd82fb231d00367928629238a0054b4a800c802b3c9400a8629238900568578f250016003608491fe8017001c8108145033e480c18c90830c6e3c940158eb928ee44dc346804104a229a2003c023001a002c01287f3002a0e5c003813b07b50056011800716c2001c00e8023002a00943f98705025a03b41ed83551abd009600a828300520c74367801d01ea0092013c03f07b50056012802b017e0d6431b8015025201fc3f88330804b625c011801d00d60e7c013804501c20092013c007004600340058f1f2c06097a012c00b000e008c00a800d01fa1ffc00e834d00360fbc44e88250dbe00945b086af04be296c7de8f251e320e2478a4025801600346754023853200741a68015001a002c36f804500360afc011839f1e4a3c647568edd0cfa01845908a170c561a941d78085121a1ffc45783ef08e222744128a5a804701140038023027603f2011c01d069a003400582bf073e011400d87ff07de22549e5816b057609bc5768023053a019cc8982b10136117c3004023803a0d341cf801b0ffe0fbc44a93cb000e008c02c8b7305862e8cc8980870c022eaa011c00700b22ec200ec015004e028c01180c5003a07c400380cb004a00b47888483001a002c36f8f151e4a3c6475681b700da0e22016c0070059009600e80150146001c01180c503e2009c012802d811e4382012c007005a028cb9080250046032c00d801d094e009c0c4981b009a01641b082ae805b028c0298007004e0bca012c01d002a028c0038023018a07c4013802500a60bccc1d4025811e6162011c0a10289007600a8007014602ec0384015803a00540118007046e009404a972100563b5a012c015003a041c0bf401d803a008c24580b8803b43840138015802a0504003870500460d64245801531464bb40398023002a03840d498a3069a02a4003801b20da2eac15880590049005600a802b0046122c76b401580461b3c00a948b025200b200ac00d0016008c1ac80370076005415f80071d9e0854070804500a2007c09e807501fe074408a801c80eb008c84b8365092e5ce2028c19f25f20c2434785c70a7d00eec8980238d56008c006800b057601f2011c03f006e002c355800d05762bc4003834d008a008c4048fbb20ee15ec01d80b90526508425383db023e01440788b5e8077002c00682bb0075008e022800b0d56003415d802300770f6c0d540238172129c022800700161aac00682bb069a00dc36f80230da2091ca10830d16ae07f45af8baf015601e2011c0b9094e2bc436f829307b610ac011403780ea02e4006800b262200dc0cf80750532001c3558a1f282e451c20c84970c9a059c3ea82e31d9e0d9420c87950d5601dc006800700761a3c0448e8b06462efc69040898872004c2bb808a80eb01d4006800b262101d6b45800d00160224015821680db0a64172812706c2006a012c01b018a001c6a88bab0562009433387e9014a07fc4fd40259aa252e41584023939e035a006c025006601d4006401d8f320bbc04a81e1047d00360748025008a001c1b6813b05ae0034019801d13b605f40898746803b00940228007027600cc04c97e0801b003427c80e9004a011400382d7027601b429f81f3004600cc84e90131e2646c412e9353071a404c003800b0dbe04dc8c78991003a485a011c1f313b605f437684071df500360748025008a001c16b813b00da0d34011800d0b9602cc25391af01b624ec4ae856d137e41b4bdb92e88167009402280070276008c5c580b281d3) (ReplayFast.packedGroup 6 0x5e004800b003a1d44390939104ce08cca0283708013002c018800b003a00243a887212f8a4e4400b8365280a011c9bf8370808f0d6c0ac82dd009e01ac1fd80e4808b1d4430797c50496012c1b2401986d6025200bc009003a056401982388013002c00e97c50ea24c3400b83830322002200bc60f048a3b3c0e14009801600743a886070c26183cadc815904ce092c00b8009003210ec0274043866a0cdc07781dd003e2f1409e939b03bd00760058031273600740ac8033009d007600e80012736006c46e8776803b0da455e801c8017002c03d81448017002c000403da07e4802003c04316e600f4a8d8c5318c601240008c61000e0ad201ec03d18b9001e0f484b90cc21cdc1ae8006807b318c15a8c61007a011404f8051097607ac1a680010e6e29ec02380af18a9011e39b84bb03d61f841ee96b10dae25540858007112a1e6c3b6804680a3018c0008549015e018201ec03d008b011407e40478dc2086a022c049008a010c5b9953301910116000804531ee313c0218b7328361f045e840458b6207ac029873700862dcc079806100de0d4c9cd80508087093415a804916e631843318b7300b2019c791403d8076015c5e8402b807a00ec015804706b100f601e819f011100f631b807900e25a5431b803d00020f1c0d7403d82ae5a5400081c1035d00860ae8218800f06ec0d140018086022c000802119165ccc000803d094e00846458c9f000e100a021c0010042322ca8d8c9f0ade0114330806723e500f600080830043327c02f805b008a00841f682a900020154021803d13be072a021c3ed0552010c87c987f06ae0eda021c07500ee1984154809103d2000463a89eb13ce2c2c1ab8543034e0efc9c089230eb6328c39687330f3a227434c86c1008620f49d98ca7100e3ec408c4075855215a40de811d06ae31d201ec00100aa0114048805f05521984504805b03d20da401e807500ee06f458583bf27022634310889718861edc35e8925100a1a041888ca280ef0aa46528b0f077e61fa02fc05b0552011401083ed00022e1c65590f9037a0a0401e8cb680b7328402287ed0552024402d98811132226c49a891d0cc2604c3dd86bd00be5d442b7877880bf00040fd8055055201140f48091041e1fb4c408899126a00841f68b7b00ee01f404595911a0a20141ea808f062203540d8405b877e0aa4022809103d20fb4000866100aa0d540be9591044e1b143ad834d06ae2af4581403d86d24d72010c045055209340f48c9f00ce2fecb58889910aa01640eb4001855200046458c9b008a0084a998ca08043008402f80011916326c02287eb15f22c5404b818e80430204010834d2a3100860408001191601140488c9b00fe2552000cca10002326c0228093004200f40fa805a8043015c010403d808a024c362800119361fac0488add007a21b4490871101f21baa049c05f1881000664f8021008a024402b966306d60f2400086c5007a21b449087112b1e066201ec045193623ec22493de8003017c64d8001008a024457c8c3d0b6200f203fc021012609d202fc05f04ea017c224807f0042024e4c984af0066024a03fcfeb00bf011464d93df11fe227c03f805f1916500c743834d17f6027c4ed40818002325203fc07f004201140488c9b125e322c4aa834d03cd01fe6398c9b008a024402f8c8b149e255202fcca10042015c07e80212a6a326c02282c100020244640803da7be23d449293c711e622240f587eb2b521eac92393a5270a0204071805f105e218a010c0770131000601d802100022d6464d82bd09f2011464f856d0cc6082c47b40018076008415e809b15e200f427c8045193600041cf940319160f2c5f3820b28fa2f5a000c0012cc6322a000cc9b007a011401d8021057a4f7c47f889f00022f3c04d8af107da3a1c1a68a51006207bc09f83208043326c051807f191600f4022809112aa0084a5640a3813601fc6458c9b007a011414f800115f202440f694ff11fe227c743834d193e2fec1ab8add03ce2c0a03fc001013613e40228c9b00ae0a7c57c81eb2a6a2c1464f8b152f561e24a03839f2c520d341b397168003000401ec4f91fd50006022809b0122326c01e8c8b03da2554a5680a300020a7c010c39f022d0006a7f88f3279623ec362949510f21fac86681b32a6e4f9c3888021054a0dcc1ba800100fe1dbc1b188871eb1028e64d80450122322c0f694ff11e64f2c362887912aa0d3401d82bd187206cc23180a2807b326c02287eb0122327c2b6902911f2247401e80772c9900f60228091193e326c2b6902911f224740d288f32796026c01e8057053e2b749f3826f01460ae41a6839f044a2c5204dc09b193d028e36280ad0e85028613f82b8813713e40b585cb193616bc64d856d23e1026601e800c812312e415440838bee322a03fc6c5014a0f8c0b1822880b71b142d88754807700ec02d807f0389016e073829922be020c006807f028a536404881ef00b6063403b409181ce034c1cb4083853201fc073875300ee003203fc299006201fc0a98299072e05c48af407f85320cac01dc0e7001a01fc0418091007657f4b01800d0eea00bcb034091807657f4b01800d2c121dc403f408381060a641ed803f013d020e0ac839680770a6401d8397054218e4981403b82b2026c0cf800d01060aac01d4083a622))) (q (ReplayFast.packedGroup 5 0xc0d7819f1109004e00080050056004c0208017800600f2009c001000a00ac0018884800b0dac00280010006004c020801480270014000800b80060632002c0050cb6625a002c0050082000400583031e4e0014000800b06060104014400b800a1a1c02081570002002c0018064801700ec7958849122a000c8c7865b001a42d48c49187208613fc3a09737231500160198013049a0004008803b1f2a3c2c421884b108e22bc48780050602196c0ab803b010a037c312800d0cbe3e5cb5c800b045a4062002c0032af60012009c033000200440ab82bb002609fcabd80b707a9004e000801100260c04000801113a2196c134865b1eae197a009d57b007609347ca8f0b1096000c002c03b23123f04807918b0a260012008c003035d003e001814e801722f406e990a8013114c008804c80070024015800f001200ac00180130059000e00482630002002c0048021000600e404e80170049000e00580030001002e0058009005640b2005c00b0027098c004400b8012007400580090026008431e88bd02b20062010c159000200ec004802b0ea60afc01b8039013a357c298884e80270024009815908c202dc0274013801200ac0078157002600c4027401781de055c15d813114d656e43098337027a010c14d40138002002c001c0090056127c532800304ba01a45d7400b80160024015826d04d2005c010905f05a2417c00983352cde055c050805c8043002400ec02b0059005e0058009005609b40ab80170c7a22f400cc74f0a5e05da00bc009005609b40ab800b057e00043a98039004a0272005c009005609b400b82630066002a00bc009005609b413483352f8a00e407780230089002e004802b04da0004134833502ae093401d8f950042210c42e801907a6002c1b7801680330024015826d04d20cd40ab81310ca608e415d82c902860b1c06c81fb00d9005e0068003201a3eac7cb400b8702269a004c00b0012067c020801680130004004801880170004005800902b2007415682b904fe06b45f8401d80120004005826704622fc49868144801700040058009312e067c00cc2a3062a62da00bc00100125f8418980d080170024005800117e21c7418d954480170024000801717e2051476382ad02b2002c0984017801209b40ac82670c9e093400080170e3a18d473282b705c23dc40a28ec701ee00d43a6803b09f2033c18389012345005e0048bf10001002ec5282cc8013002c01880170012002c00e95b907021d44be2930d007603bc011801f0032046c767820b3189008e5e28364802f002c00e95b9070200243a88607261a03bc00b82ad003e0b3ca1e8023150d) (q (ReplayFast.packedGroup 3 0x54080801104ba005c017864f011a001401f813d15da0f54517897e800f0004006800500e6001c15f808d0015001e00280030036001c1e4907d0bc5006e015819f0039001ec4b8005010e0d341cf801b0d8e22744128033057609bc20581e92bc6029c0038ba30db602f4010813d003e03ac4cc836c80430014043834d003600cc15d826f0816578c0038003035e55ec05b8aec8033000c12b81871dad004e0208003115a25d418180008023000c17c400f8022067c0018019115a09741c24005800a09b4133802b001e18d40df400f801e0002002c013000a0104000801d800604047ee8459184d001600080050033) (ReplayFast.packedGroup 2 0x200ac003800508b2000a000c001000a118c0014001800242b2003c001213d001600090a880073b74000c159000a000c01580190001000e0018005028a22f40044003800a00040018256800b000c003803b000a000400780410016005406180268017004c0034005800e000c000800f0082)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36938 : (runProg 6 (evenMask 217) (s36938,get4 s36938 0) p36938).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4389 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4397 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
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
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6351 := (m.poolC false [23, 24] [46] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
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
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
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
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h38 h68 h76 h82 h88 h90 h102 h108 h124 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u100 := (R u36 Z1818 36)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36938 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3321,(R Z7046 u82 82),(R u1 Z5 1)⟩,⟨(R u79 Z794 79),Z4450,(R (R Z7565 u24 24) u88 88),(R u79 Z794 79)⟩,⟨(R Z1656 u88 88),Z5369,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2524 49),(R (R Z6238 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z258,Z3575,(R (R Z7183 u82 82) u108 108),Z258⟩,⟨Z1052,Z4772,Z7728,Z1052⟩,⟨(R Z1922 u102 102),(R (R (R Z5523 u38 38) u90 90) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2719 49),Z6623,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z465,Z3765,(R Z7262 u82 82),Z465⟩,⟨Z1296,(R Z5101 u126 126),Z1296,Z1296⟩,⟨Z2140,(R (R (R Z5723 u38 38) u102 102) u124 124),Z2140,Z2140⟩,⟨(R Z2908 u88 88),(R Z6778 u68 68),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z697,Z4026,(R (R Z7491 u24 24) u88 88),Z697⟩,⟨Z1478,(R Z5229 u90 90),Z1478,Z1478⟩,⟨Z2326,(R Z5867 u126 126),Z2326,Z2326⟩,⟨Z3096,(R (R Z6869 u68 68) u108 108),Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3394,(R (R Z7093 u24 24) u88 88),(R u1 Z36 1)⟩,⟨Z922,(R (R Z4519 u38 38) u102 102),Z7596,Z922⟩,⟨(R Z1763 u102 102),(R Z5396 u126 126),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2543 49),(R (R Z6374 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R Z299 u102 102),Z3620,(R (R (R Z7206 u24 24) u82 82) u88 88),(R Z299 u102 102)⟩,⟨Z1084,(R Z4815 u90 90),(R Z7760 u108 108),Z1084⟩,⟨Z2027,(R (R (R (R Z5558 u38 38) u90 90) u102 102) u126 126),Z2027,Z2027⟩,⟨Z2771,(R Z6686 u108 108),Z2771,Z2771⟩⟩,⟨⟨Z512,Z3831,Z7296,Z512⟩,⟨Z1343,Z5134,Z1343,Z1343⟩,⟨Z2156,(R (R Z5752 u124 124) u126 126),Z2156,Z2156⟩,⟨(R u113 Z2953 113),(R (R (R Z6802 u24 24) u68 68) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z717,(R Z4182 u124 124),(R (R Z7511 u24 24) u88 88),Z717⟩,⟨Z1501,(R Z5267 u126 126),Z1501,Z1501⟩,⟨Z2349,(R Z5994 u68 68),Z2349,Z2349⟩,⟨Z3196,(R Z6902 u82 82),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3465,(R Z7132 u108 108),(R u1 Z91 1)⟩,⟨Z963,(R (R Z4610 u38 38) u102 102),Z7640,Z963⟩,⟨(R u36 Z1821 36),(R (R (R Z5422 u38 38) u90 90) u102 102),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2598 49),Z6450,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z353,Z3680,(R Z7223 u82 82),Z353⟩,⟨Z1129,(R (R Z4868 u38 38) u102 102),Z7794,Z1129⟩,⟨Z2066,Z5604,Z2066,Z2066⟩,⟨(R u63 Z2811 63),(R (R (R Z6734 u24 24) u68 68) u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u108 108),Z3868,Z7332,(R (R u76 (R Z613 u68 68) 76) u108 108)⟩,⟨Z1382,(R (R (R Z5164 u38 38) u102 102) u126 126),Z1382,Z1382⟩,⟨Z2189,(R (R Z5804 u38 38) u102 102),Z2189,Z2189⟩,⟨Z2986,(R Z6820 u68 68),Z2986,Z2986⟩⟩,⟨⟨(R u15 Z739 15),(R Z4250 u126 126),(R (R Z7527 u24 24) u88 88),(R u15 Z739 15)⟩,⟨Z1517,Z5303,Z1517,Z1517⟩,⟨Z2387,Z6043,Z2387,Z2387⟩,⟨(R u63 Z3247 63),(R (R Z6946 u24 24) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3522,Z7157,(R u1 Z201 1)⟩,⟨(R Z992 u24 24),Z4698,(R Z7692 u108 108),(R Z992 u24 24)⟩,⟨(R u36 Z1837 36),(R (R (R Z5479 u38 38) u102 102) u124 124),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u36 Z2664 36),Z6559,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R u1 Z408 1),Z3733,(R Z7241 u82 82),(R u1 Z408 1)⟩,⟨Z1259,(R (R Z5064 u38 38) u102 102),(R Z7836 u108 108),Z1259⟩,⟨Z2110,(R Z5662 u126 126),Z2110,Z2110⟩,⟨Z2860,(R (R Z6752 u68 68) u82 82),Z2860,Z2860⟩⟩,⟨⟨(R u79 Z657 79),Z3911,(R (R Z7401 u24 24) u88 88),(R u79 Z657 79)⟩,⟨Z1412,(R (R Z5199 u38 38) u102 102),Z1412,Z1412⟩,⟨(R u36 Z2244 36),(R Z5831 u126 126),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u127 Z3056 127),(R Z6845 u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z758,(R Z4374 u90 90),(R (R (R Z7547 u24 24) u88 88) u108 108),Z758⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5334 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2465,(R Z6151 u108 108),Z2465,Z2465⟩,⟨(R u63 Z3267 63),Z6990,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3327,(R (R Z7054 u24 24) u88 88),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4466 u126 126),Z7571,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5382 u38 38) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2528 113),Z6335,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨Z275,Z3589,(R (R (R Z7188 u24 24) u82 82) u88 88),Z275⟩,⟨Z1059,Z4780,Z7734,Z1059⟩,⟨Z2002,(R (R Z5531 u90 90) u126 126),Z2002,Z2002⟩,⟨(R u113 Z2733 113),Z6639,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R Z481 u12 12),Z3774,(R Z7271 u82 82),(R Z481 u12 12)⟩,⟨Z1300,(R (R (R Z5106 u38 38) u90 90) u102 102),Z1300,Z1300⟩,⟨Z2144,Z5734,Z2144,Z2144⟩,⟨(R u49 Z2914 49),(R (R Z6788 u68 68) u108 108),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z705,(R Z4042 u124 124),(R (R (R Z7496 u24 24) u88 88) u108 108),Z705⟩,⟨Z1482,Z5236,Z1482,Z1482⟩,⟨Z2330,(R Z5958 u68 68),Z2330,Z2330⟩,⟨(R u63 Z3128 63),(R (R Z6876 u68 68) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3412,Z7098,(R u1 Z40 1)⟩,⟨Z937,Z4534,Z7617,Z937⟩,⟨(R u36 Z1774 36),(R Z5402 u126 126),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u49 Z2547 49),(R (R (R Z6382 u24 24) u88 88) u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u15 Z317 15),Z3637,(R (R (R (R Z7210 u24 24) u82 82) u88 88) u108 108),(R u15 Z317 15)⟩,⟨Z1094,(R Z4820 u90 90),Z7767,Z1094⟩,⟨(R u36 Z2035 36),(R Z5562 u90 90),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R Z2778 u38 38),(R Z6713 u68 68),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3847,(R (R Z7309 u24 24) u88 88),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1355,Z5141,Z1355,Z1355⟩,⟨Z2170,(R (R Z5792 u38 38) u102 102),Z2170,Z2170⟩,⟨Z2961,(R Z6806 u68 68),Z2961,Z2961⟩⟩,⟨⟨Z721,Z4202,(R (R Z7515 u24 24) u88 88),Z721⟩,⟨Z1505,(R (R Z5280 u38 38) u102 102),Z1505,Z1505⟩,⟨Z2355,(R Z6003 u68 68),Z2355,Z2355⟩,⟨Z3200,(R Z6906 u82 82),Z3200,Z3200⟩⟩⟩,⟨⟨⟨Z113,Z3493,Z7137,Z113⟩,⟨Z967,(R (R (R Z4618 u38 38) u102 102) u126 126),(R Z7647 u108 108),Z967⟩,⟨(R u36 Z1825 36),(R (R Z5430 u90 90) u126 126),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2621 113),Z6507,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R Z376 u24 24),Z3686,(R Z7227 u82 82),(R Z376 u24 24)⟩,⟨Z1168,(R (R Z4872 u38 38) u102 102),(R Z7811 u108 108),Z1168⟩,⟨(R (R Z2079 u100 100) u102 102),(R (R Z5619 u38 38) u102 102),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u63 Z2826 63),(R Z6738 u68 68),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u108 108),Z3876,Z7352,(R (R u76 (R Z617 u68 68) 76) u108 108)⟩,⟨Z1392,(R Z5176 u124 124),Z1392,Z1392⟩,⟨Z2198,(R (R Z5808 u38 38) u102 102),Z2198,Z2198⟩,⟨(R (R (R Z3013 u90 90) u124 124) u126 126),(R Z6829 u68 68),(R (R (R Z3013 u90 90) u124 124) u126 126),(R (R (R Z3013 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u79 Z744 79),Z4270,(R (R Z7532 u24 24) u88 88),(R u79 Z744 79)⟩,⟨Z1528,(R Z5309 u126 126),Z1528,Z1528⟩,⟨(R (R Z2399 u102 102) u126 126),Z6071,(R (R Z2399 u102 102) u126 126),(R (R Z2399 u102 102) u126 126)⟩,⟨(R u127 Z3252 127),(R (R Z6950 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3538,(R Z7165 u108 108),(R u65 Z225 65)⟩,⟨(R (R (R Z1019 u68 68) u82 82) u88 88),(R Z4718 u126 126),(R Z7700 u108 108),(R (R (R Z1019 u68 68) u82 82) u88 88)⟩,⟨Z1871,(R Z5505 u126 126),Z1871,Z1871⟩,⟨Z2669,Z6579,Z2669,Z2669⟩⟩,⟨⟨(R u1 Z426 1),Z3745,(R Z7247 u82 82),(R u1 Z426 1)⟩,⟨Z1280,(R Z5072 u126 126),(R Z7845 u108 108),Z1280⟩,⟨Z2116,(R (R (R Z5678 u38 38) u102 102) u124 124),Z2116,Z2116⟩,⟨(R Z2883 u24 24),(R (R Z6756 u68 68) u82 82),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z669,Z3943,(R (R (R Z7406 u24 24) u88 88) u108 108),Z669⟩,⟨(R u76 Z1428 76),Z5204,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u36 Z2250 36),(R Z5841 u124 124),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u127 Z3063 127),(R Z6849 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4390 u90 90),(R (R Z7551 u24 24) u88 88),(R u15 Z766 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5341,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2479,(R Z6175 u82 82),Z2479,Z2479⟩,⟨(R u63 Z3271 63),(R Z7028 u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3352,(R (R Z7083 u24 24) u88 88),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4490,Z7581,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5386 u38 38) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2533 113),(R (R Z6355 u24 24) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨Z285,Z3596,(R Z7193 u82 82),Z285⟩,⟨Z1071,(R Z4785 u90 90),Z7740,Z1071⟩,⟨Z2009,(R (R Z5541 u90 90) u126 126),Z2009,Z2009⟩,⟨(R u113 Z2744 113),(R Z6655 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z485 u12 12),Z3814,(R Z7277 u82 82),(R Z485 u12 12)⟩,⟨Z1304,(R Z5111 u90 90),Z1304,Z1304⟩,⟨Z2148,Z5739,Z2148,Z2148⟩,⟨(R u49 Z2927 49),(R (R (R Z6794 u24 24) u68 68) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z709,(R Z4134 u90 90),(R (R Z7501 u24 24) u88 88),Z709⟩,⟨Z1492,(R Z5245 u124 124),Z1492,Z1492⟩,⟨Z2340,(R Z5970 u68 68),Z2340,Z2340⟩,⟨(R u127 Z3164 127),(R Z6882 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3420,Z7104,(R u1 Z44 1)⟩,⟨Z948,(R Z4550 u126 126),Z7629,Z948⟩,⟨Z1809,Z5408,Z1809,Z1809⟩,⟨(R u49 Z2551 49),(R (R Z6388 u24 24) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3654,(R (R (R Z7214 u24 24) u82 82) u88 88),(R u79 Z334 79)⟩,⟨Z1111,Z4831,Z7779,Z1111⟩,⟨Z2039,(R (R Z5571 u90 90) u126 126),Z2039,Z2039⟩,⟨(R (R Z2800 u102 102) u126 126),(R Z6723 u68 68),(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩⟩,⟨⟨(R u79 Z550 79),Z3858,(R (R (R Z7315 u24 24) u88 88) u108 108),(R u79 Z550 79)⟩,⟨Z1364,(R Z5147 u126 126),Z1364,Z1364⟩,⟨Z2180,(R (R Z5796 u38 38) u102 102),Z2180,Z2180⟩,⟨Z2972,(R Z6811 u68 68),Z2972,Z2972⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4218 u38 38) u102 102),(R (R Z7519 u24 24) u88 88),(R u15 Z727 15)⟩,⟨Z1509,(R (R (R Z5284 u38 38) u102 102) u126 126),Z1509,Z1509⟩,⟨Z2364,(R Z6014 u68 68),Z2364,Z2364⟩,⟨(R u63 Z3234 63),(R Z6915 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3500,Z7144,(R u65 Z129 65)⟩,⟨Z973,Z4638,Z7677,Z973⟩,⟨(R u36 Z1829 36),Z5450,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u113 Z2632 113),Z6523,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z383,Z3701,(R (R Z7233 u82 82) u108 108),Z383⟩,⟨(R Z1177 u88 88),Z4884,(R Z7823 u108 108),(R Z1177 u88 88)⟩,⟨Z2083,Z5638,Z2083,Z2083⟩,⟨(R u127 Z2841 127),(R Z6744 u68 68),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z622 15),Z3880,Z7375,(R u15 Z622 15)⟩,⟨Z1396,(R Z5188 u124 124),Z1396,Z1396⟩,⟨Z2231,(R (R (R Z5812 u38 38) u102 102) u124 124),Z2231,Z2231⟩,⟨(R (R (R Z3017 u90 90) u124 124) u126 126),(R (R Z6834 u68 68) u108 108),(R (R (R Z3017 u90 90) u124 124) u126 126),(R (R (R Z3017 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u79 Z748 79),Z4282,(R (R Z7536 u24 24) u88 88),(R u79 Z748 79)⟩,⟨(R Z1547 u90 90),(R (R Z5318 u38 38) u102 102),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6111,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3257 127),(R (R Z6956 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3553,Z7172,(R u65 Z233 65)⟩,⟨Z1025,(R Z4754 u90 90),Z7715,Z1025⟩,⟨(R Z1894 u38 38),(R Z5510 u90 90),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2695 u124 124),Z6590,(R Z2695 u124 124),(R Z2695 u124 124)⟩⟩,⟨⟨(R u65 Z441 65),Z3756,(R Z7251 u82 82),(R u65 Z441 65)⟩,⟨(R Z1286 u90 90),(R (R Z5079 u38 38) u102 102),Z7850,(R Z1286 u90 90)⟩,⟨Z2131,(R Z5704 u126 126),Z2131,Z2131⟩,⟨Z2888,(R (R Z6760 u68 68) u82 82),Z2888,Z2888⟩⟩,⟨⟨Z688,Z3986,(R (R Z7410 u24 24) u88 88),Z688⟩,⟨Z1452,(R Z5208 u90 90),Z1452,Z1452⟩,⟨(R u36 Z2259 36),Z5853,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3085,(R Z6853 u68 68),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z786 79),(R Z4402 u90 90),(R (R (R Z7557 u24 24) u88 88) u108 108),(R u79 Z786 79)⟩,⟨(R Z1628 u24 24),(R Z5350 u124 124),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2502 u108 108),(R Z6191 u82 82),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨(R u127 Z3298 127),Z7036,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3378,(R (R Z7087 u24 24) u88 88),(R u65 Z29 65)⟩,⟨Z887,(R Z4506 u124 124),Z7587,Z887⟩,⟨Z1758,Z5391,Z1758,Z1758⟩,⟨(R u113 Z2538 113),(R (R Z6363 u24 24) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3616,(R (R (R Z7202 u24 24) u82 82) u88 88),(R Z295 u102 102)⟩,⟨Z1076,Z4795,(R Z7754 u108 108),Z1076⟩,⟨Z2019,(R (R (R Z5554 u38 38) u90 90) u102 102),Z2019,Z2019⟩,⟨Z2755,(R Z6675 u108 108),Z2755,Z2755⟩⟩,⟨⟨(R u76 Z498 76),Z3827,(R (R Z7286 u82 82) u108 108),(R u76 Z498 76)⟩,⟨Z1308,(R (R Z5118 u38 38) u102 102),Z1308,Z1308⟩,⟨Z2152,(R Z5746 u126 126),Z2152,Z2152⟩,⟨(R u113 Z2943 113),(R (R (R Z6798 u24 24) u68 68) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z713,(R (R Z4154 u38 38) u102 102),(R (R Z7505 u24 24) u88 88),Z713⟩,⟨Z1496,(R (R Z5259 u38 38) u102 102),Z1496,Z1496⟩,⟨Z2344,(R Z5982 u68 68),Z2344,Z2344⟩,⟨Z3182,(R Z6896 u108 108),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3456,(R Z7123 u108 108),(R u65 Z70 65)⟩,⟨Z952,(R (R Z4598 u38 38) u102 102),Z7634,Z952⟩,⟨(R Z1815 u100 100),(R Z5415 u124 124),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2572 113),(R (R Z6398 u24 24) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3665,(R Z7218 u82 82),(R u79 Z343 79)⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R Z4850 u38 38) u102 102),(R Z7788 u108 108),(R (R Z1124 u82 82) u88 88)⟩,⟨(R u36 Z2049 36),(R Z5577 u90 90),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R (R Z2804 u102 102) u126 126),(R Z6730 u68 68),(R (R Z2804 u102 102) u126 126),(R (R Z2804 u102 102) u126 126)⟩⟩,⟨⟨(R u79 Z557 79),Z3862,(R (R Z7319 u24 24) u88 88),(R u79 Z557 79)⟩,⟨Z1371,(R (R Z5160 u38 38) u102 102),Z1371,Z1371⟩,⟨(R Z2184 u108 108),(R (R (R Z5800 u38 38) u102 102) u124 124),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2980,(R Z6816 u68 68),Z2980,Z2980⟩⟩,⟨⟨(R u15 Z732 15),Z4234,(R (R Z7523 u24 24) u88 88),(R u15 Z732 15)⟩,⟨Z1513,(R Z5296 u124 124),Z1513,Z1513⟩,⟨Z2371,(R Z6022 u68 68),Z2371,Z2371⟩,⟨(R u63 Z3239 63),(R (R Z6932 u24 24) u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3514,Z7152,(R u36 Z160 36)⟩,⟨Z984,Z4680,Z7685,Z984⟩,⟨(R u36 Z1833 36),(R Z5463 u126 126),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u113 Z2636 113),Z6543,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),Z3716,(R Z7237 u82 82),(R (R Z402 u68 68) u88 88)⟩,⟨Z1235,(R Z4897 u126 126),Z7828,Z1235⟩,⟨Z2105,(R (R Z5652 u124 124) u126 126),Z2105,Z2105⟩,⟨(R u127 Z2850 127),(R (R Z6748 u68 68) u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z646 79),Z3885,Z7393,(R u79 Z646 79)⟩,⟨Z1403,(R Z5194 u90 90),Z1403,Z1403⟩,⟨(R Z2238 u108 108),(R (R (R (R Z5816 u38 38) u102 102) u124 124) u126 126),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3025 63),(R Z6838 u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4306 u124 124),(R (R Z7542 u24 24) u88 88),(R u79 Z752 79)⟩,⟨(R (R Z1551 u90 90) u126 126),(R Z5329 u90 90),(R (R Z1551 u90 90) u126 126),(R (R Z1551 u90 90) u126 126)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6139,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3263 127),(R Z6977 u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨Z244,Z3561,(R Z7176 u82 82),Z244⟩,⟨Z1046,Z4764,(R Z7724 u108 108),Z1046⟩,⟨Z1913,(R Z5515 u90 90),Z1913,Z1913⟩,⟨Z2700,Z6607,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z450 65),Z3761,(R Z7255 u82 82),(R u65 Z450 65)⟩,⟨Z1292,(R Z5088 u90 90),Z1292,Z1292⟩,⟨Z2136,(R (R Z5719 u38 38) u102 102),Z2136,Z2136⟩,⟨Z2899,(R (R (R Z6765 u24 24) u68 68) u88 88),Z2899,Z2899⟩⟩,⟨⟨Z692,Z4006,(R Z7469 u108 108),Z692⟩,⟨Z1465,(R Z5224 u90 90),Z1465,Z1465⟩,⟨Z2303,(R Z5859 u126 126),Z2303,Z2303⟩,⟨Z3092,(R (R Z6864 u68 68) u108 108),Z3092,Z3092⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4426,(R (R Z7561 u24 24) u88 88),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1644,Z5356,Z1644,Z1644⟩,⟨(R u49 Z2510 49),(R Z6211 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3317,(R Z7042 u82 82),Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3324,(R (R Z7048 u82 82) u108 108),(R u1 Z8 1)⟩,⟨Z811,Z4454,(R (R Z7566 u24 24) u88 88),Z811⟩,⟨(R Z1657 u88 88),Z5370,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2525 113),(R (R Z6294 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨Z261,Z3578,(R Z7185 u82 82),Z261⟩,⟨Z1053,(R (R Z4775 u38 38) u102 102),Z7729,Z1053⟩,⟨Z1977,(R Z5525 u90 90),Z1977,Z1977⟩,⟨(R u113 Z2727 113),Z6631,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z476,Z3769,(R Z7263 u82 82),Z476⟩,⟨Z1297,(R Z5102 u90 90),Z1297,Z1297⟩,⟨Z2141,(R (R (R Z5724 u38 38) u102 102) u126 126),Z2141,Z2141⟩,⟨(R Z2909 u88 88),(R (R (R Z6779 u24 24) u68 68) u88 88),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z702,Z4030,(R (R Z7492 u24 24) u88 88),Z702⟩,⟨Z1479,(R Z5231 u90 90),Z1479,Z1479⟩,⟨Z2327,(R (R Z5871 u124 124) u126 126),Z2327,Z2327⟩,⟨Z3097,(R Z6871 u68 68),Z3097,Z3097⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3395,(R (R Z7094 u24 24) u88 88),(R u1 Z37 1)⟩,⟨Z924,(R (R Z4520 u38 38) u102 102),Z7602,Z924⟩,⟨Z1765,Z5397,Z1765,Z1765⟩,⟨(R u49 Z2544 49),(R (R Z6375 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z300,Z3632,(R (R (R Z7207 u24 24) u82 82) u88 88),Z300⟩,⟨Z1085,(R (R (R Z4817 u38 38) u90 90) u102 102),(R Z7761 u108 108),Z1085⟩,⟨Z2028,(R Z5559 u90 90),Z2028,Z2028⟩,⟨(R Z2774 u38 38),Z6691,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u15 Z524 15),Z3832,Z7305,(R u15 Z524 15)⟩,⟨Z1349,(R Z5136 u124 124),Z1349,Z1349⟩,⟨Z2167,(R (R Z5789 u38 38) u102 102),Z2167,Z2167⟩,⟨(R u113 Z2955 113),(R (R (R Z6803 u24 24) u68 68) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z718,(R Z4186 u126 126),(R (R Z7512 u24 24) u88 88),Z718⟩,⟨Z1502,(R (R Z5277 u38 38) u102 102),Z1502,Z1502⟩,⟨Z2351,(R Z5995 u68 68),Z2351,Z2351⟩,⟨Z3197,(R (R (R Z6903 u24 24) u82 82) u88 88),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3488,Z7133,(R u1 Z92 1)⟩,⟨Z964,(R (R (R Z4614 u38 38) u102 102) u124 124),Z7642,Z964⟩,⟨(R u36 Z1822 36),(R Z5423 u90 90),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2608 49),Z6483,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨Z354,Z3682,(R Z7224 u82 82),Z354⟩,⟨(R Z1153 u24 24),(R (R Z4869 u38 38) u102 102),Z7795,(R Z1153 u24 24)⟩,⟨Z2076,(R Z5606 u124 124),Z2076,Z2076⟩,⟨(R u63 Z2814 63),(R Z6735 u68 68),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z3873,Z7340,(R (R u76 Z614 76) u108 108)⟩,⟨Z1387,Z5168,Z1387,Z1387⟩,⟨Z2191,(R (R (R Z5805 u38 38) u102 102) u124 124),Z2191,Z2191⟩,⟨Z2989,(R (R Z6824 u68 68) u108 108),Z2989,Z2989⟩⟩,⟨⟨(R u15 Z741 15),(R Z4258 u90 90),(R (R Z7528 u24 24) u88 88),(R u15 Z741 15)⟩,⟨Z1518,(R Z5306 u126 126),Z1518,Z1518⟩,⟨(R (R Z2395 u102 102) u126 126),(R (R Z6046 u24 24) u88 88),(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,⟨(R u127 Z3248 127),(R (R Z6947 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3524,(R Z7158 u108 108),(R u1 Z211 1)⟩,⟨(R Z995 u24 24),(R Z4706 u126 126),Z7694,(R Z995 u24 24)⟩,⟨(R u36 Z1838 36),(R (R (R Z5480 u38 38) u102 102) u126 126),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2665,Z6563,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z414 1),Z3735,(R (R Z7243 u82 82) u108 108),(R u1 Z414 1)⟩,⟨Z1260,Z5068,Z7839,Z1260⟩,⟨Z2112,(R (R Z5672 u38 38) u102 102),Z2112,Z2112⟩,⟨Z2871,(R (R Z6753 u68 68) u82 82),Z2871,Z2871⟩⟩,⟨⟨(R u79 Z658 79),(R Z3919 u90 90),(R (R Z7402 u24 24) u88 88),(R u79 Z658 79)⟩,⟨(R Z1418 u12 12),Z5200,(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨Z2245,(R Z5833 u124 124),Z2245,Z2245⟩,⟨(R u127 Z3057 127),(R Z6846 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4378 u90 90),(R (R Z7548 u24 24) u88 88),(R u15 Z760 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5336 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2475,Z6155,Z2475,Z2475⟩,⟨(R u63 Z3268 63),Z6991,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3328,Z7066,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4470,(R Z7573 u108 108),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5383 u38 38) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2529 113),(R (R Z6350 u24 24) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨Z276,Z3591,(R Z7190 u82 82),Z276⟩,⟨Z1063,Z4781,(R Z7736 u108 108),Z1063⟩,⟨Z2004,(R (R (R Z5533 u38 38) u90 90) u102 102),Z2004,Z2004⟩,⟨(R u113 Z2738 113),Z6643,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z482 u12 12),Z3794,(R (R Z7273 u82 82) u108 108),(R Z482 u12 12)⟩,⟨Z1301,(R Z5107 u90 90),Z1301,Z1301⟩,⟨Z2145,(R Z5736 u124 124),Z2145,Z2145⟩,⟨(R u49 Z2920 49),(R Z6791 u68 68),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z706,(R Z4046 u126 126),(R (R Z7497 u24 24) u88 88),Z706⟩,⟨Z1483,(R (R Z5238 u38 38) u102 102),Z1483,Z1483⟩,⟨Z2331,(R Z5959 u68 68),Z2331,Z2331⟩,⟨(R u63 Z3140 63),(R (R Z6877 u68 68) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3415,Z7099,(R u1 Z41 1)⟩,⟨Z938,Z4538,(R Z7623 u108 108),Z938⟩,⟨Z1785,Z5404,Z1785,Z1785⟩,⟨(R u49 Z2548 49),(R (R (R Z6383 u24 24) u88 88) u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3639,(R (R (R Z7211 u24 24) u82 82) u88 88),(R u15 Z320 15)⟩,⟨Z1095,(R Z4822 u90 90),Z7768,Z1095⟩,⟨(R u36 Z2036 36),(R (R Z5565 u90 90) u126 126),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R Z2779 u38 38),(R (R Z6714 u68 68) u82 82),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3848,(R (R Z7310 u24 24) u88 88),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1356,Z5143,Z1356,Z1356⟩,⟨Z2171,(R (R Z5793 u38 38) u102 102),Z2171,Z2171⟩,⟨Z2965,(R Z6807 u68 68),Z2965,Z2965⟩⟩,⟨⟨Z722,Z4206,(R (R Z7516 u24 24) u88 88),Z722⟩,⟨Z1506,(R (R Z5281 u38 38) u102 102),Z1506,Z1506⟩,⟨Z2358,(R Z6006 u68 68),Z2358,Z2358⟩,⟨Z3201,(R Z6908 u82 82),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3495,(R Z7140 u108 108),(R u65 Z126 65)⟩,⟨Z969,(R (R (R Z4619 u38 38) u102 102) u126 126),Z7649,Z969⟩,⟨(R u36 Z1826 36),Z5439,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u113 Z2622 113),(R Z6515 u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R Z377 u24 24),Z3688,(R Z7228 u82 82),(R Z377 u24 24)⟩,⟨Z1171,(R (R Z4873 u38 38) u102 102),(R Z7818 u108 108),Z1171⟩,⟨(R Z2080 u102 102),(R (R Z5621 u38 38) u102 102),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u127 Z2834 127),(R Z6739 u68 68),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z618,Z3877,(R Z7357 u108 108),Z618⟩,⟨Z1393,(R Z5177 u126 126),Z1393,Z1393⟩,⟨Z2214,(R (R (R Z5809 u38 38) u102 102) u124 124),Z2214,Z2214⟩,⟨(R (R (R Z3014 u90 90) u124 124) u126 126),(R Z6830 u68 68),(R (R (R Z3014 u90 90) u124 124) u126 126),(R (R (R Z3014 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4277 u38 38) u102 102),(R (R Z7533 u24 24) u88 88),(R u79 Z745 79)⟩,⟨Z1529,(R Z5310 u124 124),Z1529,Z1529⟩,⟨(R (R Z2400 u102 102) u126 126),Z6079,(R (R Z2400 u102 102) u126 126),(R (R Z2400 u102 102) u126 126)⟩,⟨(R u127 Z3253 127),(R (R Z6952 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3540,(R Z7166 u108 108),(R u65 Z226 65)⟩,⟨(R (R Z1021 u68 68) u88 88),(R Z4726 u126 126),Z7702,(R (R Z1021 u68 68) u88 88)⟩,⟨Z1886,(R Z5506 u124 124),Z1886,Z1886⟩,⟨Z2680,(R Z6582 u108 108),Z2680,Z2680⟩⟩,⟨⟨(R u65 Z434 65),Z3746,(R Z7248 u82 82),(R u65 Z434 65)⟩,⟨(R Z1282 u90 90),(R Z5074 u90 90),(R Z7846 u108 108),(R Z1282 u90 90)⟩,⟨Z2121,(R (R (R Z5679 u38 38) u102 102) u126 126),Z2121,Z2121⟩,⟨(R Z2884 u24 24),(R (R Z6757 u68 68) u82 82),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z671,Z3959,(R (R Z7407 u24 24) u88 88),Z671⟩,⟨(R u76 Z1437 76),Z5205,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R u36 Z2253 36),Z5844,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R Z3068 u124 124),(R Z6850 u68 68),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4391 u90 90),(R (R (R Z7552 u24 24) u88 88) u108 108),(R u15 Z767 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5343 u38 38) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2494,(R (R (R Z6178 u24 24) u82 82) u88 88),Z2494,Z2494⟩,⟨(R u63 Z3272 63),(R Z7029 u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3357,(R (R Z7084 u24 24) u88 88),(R u65 Z25 65)⟩,⟨Z875,Z4494,(R Z7583 u108 108),Z875⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5387 u38 38) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2534 113),(R (R Z6358 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨Z287,Z3613,(R Z7194 u82 82),Z287⟩,⟨Z1072,Z4788,(R Z7749 u108 108),Z1072⟩,⟨Z2010,(R (R (R Z5551 u38 38) u90 90) u102 102),Z2010,Z2010⟩,⟨(R u113 Z2745 113),Z6659,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u76 Z486 76),Z3817,(R (R Z7283 u82 82) u108 108),(R u76 Z486 76)⟩,⟨Z1305,(R Z5112 u90 90),Z1305,Z1305⟩,⟨Z2149,(R Z5741 u124 124),Z2149,Z2149⟩,⟨(R u49 Z2932 49),(R (R (R Z6795 u24 24) u68 68) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z710,Z4138,(R (R Z7502 u24 24) u88 88),Z710⟩,⟨Z1493,Z5247,Z1493,Z1493⟩,⟨Z2341,(R (R (R Z5974 u24 24) u68 68) u88 88),Z2341,Z2341⟩,⟨(R u127 Z3165 127),(R Z6883 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3451,Z7106,(R u1 Z45 1)⟩,⟨Z949,(R (R Z4590 u38 38) u102 102),Z7631,Z949⟩,⟨(R Z1812 u100 100),(R Z5411 u126 126),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2568 113),(R (R Z6390 u24 24) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3656,(R Z7215 u82 82),(R u79 Z335 79)⟩,⟨Z1112,(R Z4836 u124 124),(R Z7782 u108 108),Z1112⟩,⟨Z2040,(R Z5572 u90 90),Z2040,Z2040⟩,⟨(R Z2801 u126 126),(R Z6727 u68 68),(R Z2801 u126 126),(R Z2801 u126 126)⟩⟩,⟨⟨(R u79 Z551 79),Z3859,(R (R Z7316 u24 24) u88 88),(R u79 Z551 79)⟩,⟨Z1366,(R (R Z5157 u38 38) u102 102),Z1366,Z1366⟩,⟨Z2181,(R (R Z5797 u38 38) u102 102),Z2181,Z2181⟩,⟨Z2976,(R (R Z6813 u68 68) u108 108),Z2976,Z2976⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4219 u38 38) u102 102),(R (R Z7520 u24 24) u88 88),(R u15 Z728 15)⟩,⟨Z1510,Z5288,Z1510,Z1510⟩,⟨Z2367,(R Z6015 u68 68),Z2367,Z2367⟩,⟨(R u63 Z3235 63),(R Z6916 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3506,(R Z7147 u108 108),(R u65 Z130 65)⟩,⟨Z974,(R Z4646 u126 126),(R Z7680 u108 108),Z974⟩,⟨(R u36 Z1830 36),(R (R Z5455 u38 38) u102 102),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2633 113),Z6530,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z394,Z3703,(R Z7234 u82 82),Z394⟩,⟨(R Z1179 u88 88),(R Z4887 u124 124),(R Z7824 u108 108),(R Z1179 u88 88)⟩,⟨Z2084,(R Z5641 u124 124),Z2084,Z2084⟩,⟨(R u127 Z2846 127),(R Z6745 u68 68),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z630 15),Z3881,(R Z7378 u108 108),(R u15 Z630 15)⟩,⟨Z1398,(R Z5189 u126 126),Z1398,Z1398⟩,⟨Z2235,(R (R (R Z5813 u38 38) u102 102) u126 126),Z2235,Z2235⟩,⟨Z3018,(R Z6835 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z749 79),Z4290,(R (R Z7537 u24 24) u88 88),(R u79 Z749 79)⟩,⟨(R (R Z1548 u90 90) u126 126),Z5323,(R (R Z1548 u90 90) u126 126),(R (R Z1548 u90 90) u126 126)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6115 u24 24) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3259 127),(R (R Z6957 u24 24) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3557,(R Z7173 u82 82),(R u65 Z237 65)⟩,⟨Z1037,Z4756,(R Z7718 u108 108),Z1037⟩,⟨(R Z1896 u38 38),(R (R (R Z5512 u38 38) u90 90) u102 102),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2697 u100 100) u124 124),Z6591,(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩⟩,⟨⟨(R u65 Z446 65),Z3758,(R (R Z7252 u82 82) u108 108),(R u65 Z446 65)⟩,⟨Z1287,Z5083,Z7852,Z1287⟩,⟨Z2133,(R (R Z5707 u124 124) u126 126),Z2133,Z2133⟩,⟨Z2891,(R (R Z6761 u68 68) u82 82),Z2891,Z2891⟩⟩,⟨⟨Z689,(R Z3994 u90 90),Z7433,Z689⟩,⟨Z1455,(R (R Z5213 u38 38) u102 102),Z1455,Z1455⟩,⟨(R Z2265 u12 12),(R Z5855 u124 124),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3086,(R Z6854 u68 68),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z787 79),(R Z4406 u90 90),(R (R (R Z7558 u24 24) u88 88) u108 108),(R u79 Z787 79)⟩,⟨Z1629,(R Z5351 u126 126),Z1629,Z1629⟩,⟨(R Z2503 u108 108),(R Z6195 u82 82),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3299 127),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3380,(R (R (R Z7090 u24 24) u88 88) u108 108),(R u65 Z31 65)⟩,⟨Z888,(R Z4510 u126 126),Z7588,Z888⟩,⟨(R (R Z1759 u100 100) u102 102),Z5392,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2540 113),(R (R Z6366 u24 24) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R Z296 u102 102),Z3617,(R (R (R Z7203 u24 24) u82 82) u88 88),(R Z296 u102 102)⟩,⟨Z1081,(R (R Z4804 u38 38) u102 102),Z7755,Z1081⟩,⟨Z2022,(R (R (R Z5555 u38 38) u90 90) u102 102),Z2022,Z2022⟩,⟨Z2762,(R Z6678 u108 108),Z2762,Z2762⟩⟩,⟨⟨(R u76 Z500 76),Z3828,(R Z7289 u82 82),(R u76 Z500 76)⟩,⟨Z1310,(R Z5126 u126 126),Z1310,Z1310⟩,⟨Z2153,Z5747,Z2153,Z2153⟩,⟨(R u113 Z2946 113),(R (R (R Z6799 u24 24) u68 68) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z714,Z4158,(R (R (R Z7507 u24 24) u88 88) u108 108),Z714⟩,⟨Z1497,Z5261,Z1497,Z1497⟩,⟨Z2345,(R Z5986 u68 68),Z2345,Z2345⟩,⟨Z3185,Z6898,Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3458,Z7127,(R (R Z87 u68 68) u82 82)⟩,⟨Z953,(R (R Z4600 u38 38) u102 102),Z7636,Z953⟩,⟨Z1817,(R (R Z5417 u124 124) u126 126),Z1817,Z1817⟩,⟨(R u113 Z2573 113),(R (R Z6399 u24 24) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3666,(R Z7219 u82 82),(R u79 Z344 79)⟩,⟨(R (R Z1125 u82 82) u88 88),Z4855,(R Z7789 u108 108),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2050,(R (R Z5583 u90 90) u126 126),Z2050,Z2050⟩,⟨(R (R Z2805 u102 102) u126 126),(R (R Z6731 u68 68) u82 82),(R (R Z2805 u102 102) u126 126),(R (R Z2805 u102 102) u126 126)⟩⟩,⟨⟨(R u76 Z594 76),Z3863,Z7321,(R u76 Z594 76)⟩,⟨Z1375,(R (R Z5161 u38 38) u102 102),Z1375,Z1375⟩,⟨(R Z2185 u108 108),(R (R (R Z5801 u38 38) u102 102) u126 126),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2981,(R Z6817 u68 68),Z2981,Z2981⟩⟩,⟨⟨(R u15 Z734 15),Z4238,(R (R Z7524 u24 24) u88 88),(R u15 Z734 15)⟩,⟨Z1514,(R Z5297 u126 126),Z1514,Z1514⟩,⟨Z2375,(R Z6023 u68 68),Z2375,Z2375⟩,⟨(R u63 Z3241 63),Z6935,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3515,(R Z7153 u108 108),(R Z162 u12 12)⟩,⟨Z985,Z4682,Z7687,Z985⟩,⟨(R u36 Z1834 36),(R (R Z5474 u38 38) u102 102),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2647,Z6547,Z2647,Z2647⟩⟩,⟨⟨(R Z403 u88 88),Z3719,(R Z7238 u82 82),(R Z403 u88 88)⟩,⟨Z1236,Z5057,Z7829,Z1236⟩,⟨Z2107,(R (R Z5654 u38 38) u102 102),Z2107,Z2107⟩,⟨(R u127 Z2852 127),(R (R Z6749 u68 68) u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z647 79),Z3886,Z7397,(R u79 Z647 79)⟩,⟨Z1405,Z5195,Z1405,Z1405⟩,⟨(R Z2240 u108 108),Z5818,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3035 63),(R Z6839 u68 68),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4308 u124 124),(R (R Z7543 u24 24) u88 88),(R u79 Z753 79)⟩,⟨(R (R Z1552 u90 90) u126 126),(R (R (R Z5331 u38 38) u90 90) u102 102),(R (R Z1552 u90 90) u126 126),(R (R Z1552 u90 90) u126 126)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6143,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3264,Z6981,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z247,Z3563,(R Z7177 u82 82),Z247⟩,⟨Z1048,(R Z4767 u126 126),(R Z7725 u108 108),Z1048⟩,⟨(R Z1918 u102 102),(R Z5517 u90 90),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2701 49),(R Z6611 u108 108),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3762,(R Z7256 u82 82),(R u65 Z452 65)⟩,⟨Z1293,(R (R Z5093 u38 38) u102 102),Z1293,Z1293⟩,⟨Z2137,(R (R Z5720 u38 38) u102 102),Z2137,Z2137⟩,⟨Z2902,(R Z6768 u68 68),Z2902,Z2902⟩⟩,⟨⟨Z694,(R (R Z4014 u38 38) u102 102),Z7488,Z694⟩,⟨Z1469,(R (R (R Z5226 u38 38) u90 90) u102 102),Z1469,Z1469⟩,⟨Z2304,(R (R Z5862 u124 124) u126 126),Z2304,Z2304⟩,⟨Z3093,(R Z6865 u68 68),Z3093,Z3093⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z4434 u38 38) u102 102),(R (R Z7562 u24 24) u88 88),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1645,(R Z5362 u126 126),Z1645,Z1645⟩,⟨(R u49 Z2511 49),(R (R Z6215 u82 82) u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3318,(R Z7043 u82 82),Z3318,Z3318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3325,(R Z7050 u82 82),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4458,Z7567,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5371 u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2526 113),(R (R Z6295 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3579,(R Z7186 u82 82),(R Z270 u38 38)⟩,⟨Z1057,Z4776,Z7731,Z1057⟩,⟨Z1978,(R Z5526 u90 90),Z1978,Z1978⟩,⟨(R u113 Z2731 113),(R Z6634 u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z478,Z3771,(R Z7264 u82 82),Z478⟩,⟨Z1298,(R Z5103 u90 90),Z1298,Z1298⟩,⟨Z2142,(R Z5731 u126 126),Z2142,Z2142⟩,⟨(R Z2910 u88 88),(R Z6780 u68 68),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z703,Z4034,(R (R Z7494 u24 24) u88 88),Z703⟩,⟨Z1480,(R Z5232 u90 90),Z1480,Z1480⟩,⟨Z2328,(R Z5955 u68 68),Z2328,Z2328⟩,⟨Z3124,(R (R Z6874 u68 68) u108 108),Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3397,Z7096,(R u1 Z38 1)⟩,⟨Z927,Z4522,Z7604,Z927⟩,⟨(R u36 Z1770 36),Z5399,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2545 49),(R (R Z6378 u24 24) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3633,(R (R (R Z7208 u24 24) u82 82) u88 88),(R u15 Z308 15)⟩,⟨Z1086,(R Z4818 u90 90),(R Z7762 u108 108),Z1086⟩,⟨Z2029,(R Z5560 u90 90),Z2029,Z2029⟩,⟨(R Z2776 u38 38),Z6695,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u15 Z530 15),Z3837,(R (R Z7307 u24 24) u88 88),(R u15 Z530 15)⟩,⟨Z1350,(R Z5137 u126 126),Z1350,Z1350⟩,⟨Z2168,(R (R Z5790 u38 38) u102 102),Z2168,Z2168⟩,⟨(R u113 Z2956 113),(R (R (R Z6804 u24 24) u68 68) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z719,Z4190,(R (R Z7513 u24 24) u88 88),Z719⟩,⟨Z1503,(R (R Z5278 u38 38) u102 102),Z1503,Z1503⟩,⟨Z2352,(R Z5999 u68 68),Z2352,Z2352⟩,⟨Z3198,(R Z6904 u82 82),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3489,Z7134,(R u1 Z102 1)⟩,⟨Z965,(R (R (R Z4616 u38 38) u102 102) u124 124),Z7643,Z965⟩,⟨(R u36 Z1823 36),(R Z5425 u90 90),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u49 Z2609 49),Z6495,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨Z364,Z3683,(R Z7225 u82 82),Z364⟩,⟨(R Z1154 u24 24),(R (R Z4870 u38 38) u102 102),(R Z7798 u108 108),(R Z1154 u24 24)⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z5607 u126 126),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u63 Z2815 63),(R Z6736 u68 68),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),Z3874,Z7342,(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨Z1388,(R Z5170 u124 124),Z1388,Z1388⟩,⟨Z2193,(R (R (R Z5806 u38 38) u102 102) u126 126),Z2193,Z2193⟩,⟨Z2990,(R Z6826 u68 68),Z2990,Z2990⟩⟩,⟨⟨(R u79 Z742 79),Z4262,(R (R Z7529 u24 24) u88 88),(R u79 Z742 79)⟩,⟨Z1519,Z5307,Z1519,Z1519⟩,⟨(R Z2397 u126 126),(R (R Z6047 u24 24) u88 88),(R Z2397 u126 126),(R Z2397 u126 126)⟩,⟨(R u127 Z3249 127),(R (R Z6948 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3525,Z7159,(R u1 Z213 1)⟩,⟨Z1005,Z4710,Z7696,Z1005⟩,⟨(R u36 Z1841 36),Z5496,(R u36 Z1841 36),(R u36 Z1841 36)⟩,⟨(R u36 Z2666 36),Z6566,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u1 Z415 1),Z3739,(R Z7244 u82 82),(R u1 Z415 1)⟩,⟨Z1273,Z5069,(R Z7843 u108 108),Z1273⟩,⟨Z2113,(R (R Z5673 u38 38) u102 102),Z2113,Z2113⟩,⟨(R Z2881 u24 24),(R (R Z6754 u68 68) u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z659 79),Z3927,(R (R Z7403 u24 24) u88 88),(R u79 Z659 79)⟩,⟨Z1425,Z5201,Z1425,Z1425⟩,⟨(R u36 Z2247 36),(R (R Z5837 u124 124) u126 126),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u127 Z3061 127),(R Z6847 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z761 15),(R (R (R Z4386 u38 38) u90 90) u102 102),(R (R Z7549 u24 24) u88 88),(R u15 Z761 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5337 u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2477,Z6159,Z2477,Z2477⟩,⟨(R u63 Z3269 63),Z7006,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3342,(R (R Z7068 u24 24) u88 88),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4478 u38 38) u102 102),Z7574,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5384 u38 38) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2530 113),(R (R Z6351 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨Z281,Z3593,(R Z7191 u82 82),Z281⟩,⟨Z1069,(R Z4782 u124 124),Z7738,Z1069⟩,⟨Z2006,(R Z5535 u90 90),Z2006,Z2006⟩,⟨(R u113 Z2739 113),Z6647,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z483 u12 12),Z3810,(R Z7274 u82 82),(R Z483 u12 12)⟩,⟨Z1302,(R Z5108 u90 90),Z1302,Z1302⟩,⟨Z2146,(R Z5737 u126 126),Z2146,Z2146⟩,⟨(R u49 Z2921 49),(R Z6792 u68 68),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z707,Z4122,(R (R Z7498 u24 24) u88 88),Z707⟩,⟨Z1490,Z5240,Z1490,Z1490⟩,⟨Z2338,(R (R Z5962 u68 68) u82 82),Z2338,Z2338⟩,⟨(R u127 Z3162 127),(R Z6880 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3417,Z7100,(R u1 Z42 1)⟩,⟨Z940,Z4539,(R Z7624 u108 108),Z940⟩,⟨Z1791,(R Z5406 u124 124),Z1791,Z1791⟩,⟨(R u49 Z2549 49),(R (R Z6386 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3641,(R (R (R Z7212 u24 24) u82 82) u88 88),(R u79 Z328 79)⟩,⟨Z1096,(R (R Z4825 u90 90) u126 126),(R Z7777 u108 108),Z1096⟩,⟨(R u36 Z2037 36),(R Z5566 u90 90),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2783,(R (R (R Z6717 u24 24) u68 68) u88 88),Z2783,Z2783⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3849,(R (R Z7313 u24 24) u88 88),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1361,Z5144,Z1361,Z1361⟩,⟨Z2172,(R (R (R Z5794 u38 38) u102 102) u124 124),Z2172,Z2172⟩,⟨Z2966,(R Z6808 u68 68),Z2966,Z2966⟩⟩,⟨⟨Z723,Z4210,(R (R (R Z7517 u24 24) u88 88) u108 108),Z723⟩,⟨Z1507,(R (R Z5282 u38 38) u102 102),Z1507,Z1507⟩,⟨Z2360,(R Z6007 u68 68),Z2360,Z2360⟩,⟨(R u63 Z3232 63),(R Z6910 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3496,Z7142,(R u65 Z127 65)⟩,⟨Z970,Z4630,Z7651,Z970⟩,⟨(R u36 Z1827 36),Z5440,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u113 Z2623 113),Z6518,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R Z378 u24 24),Z3697,(R Z7229 u82 82),(R Z378 u24 24)⟩,⟨Z1174,(R (R (R Z4874 u38 38) u102 102) u124 124),Z7819,Z1174⟩,⟨(R Z2081 u100 100),(R (R (R Z5623 u38 38) u102 102) u124 124),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u127 Z2837 127),(R Z6740 u68 68),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z619 15),Z3878,Z7360,(R u15 Z619 15)⟩,⟨Z1394,Z5178,Z1394,Z1394⟩,⟨Z2229,(R (R (R Z5810 u38 38) u102 102) u126 126),Z2229,Z2229⟩,⟨(R (R Z3015 u90 90) u124 124),(R Z6831 u68 68),(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4278 u38 38) u102 102),(R (R (R Z7534 u24 24) u88 88) u108 108),(R u79 Z746 79)⟩,⟨Z1534,(R (R Z5312 u124 124) u126 126),Z1534,Z1534⟩,⟨Z2401,(R Z6083 u108 108),Z2401,Z2401⟩,⟨(R u127 Z3254 127),(R (R (R Z6954 u24 24) u88 88) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3542,Z7170,(R u65 Z227 65)⟩,⟨(R (R (R Z1022 u68 68) u82 82) u88 88),(R (R Z4730 u124 124) u126 126),(R Z7713 u108 108),(R (R (R Z1022 u68 68) u82 82) u88 88)⟩,⟨(R Z1892 u38 38),(R (R Z5508 u124 124) u126 126),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2686,(R Z6583 u108 108),Z2686,Z2686⟩⟩,⟨⟨(R u65 Z437 65),Z3747,(R Z7249 u82 82),(R u65 Z437 65)⟩,⟨(R Z1283 u90 90),Z5076,(R Z7847 u108 108),(R Z1283 u90 90)⟩,⟨Z2122,Z5693,Z2122,Z2122⟩,⟨(R Z2885 u24 24),(R (R Z6758 u68 68) u82 82),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨Z678,Z3978,(R (R Z7408 u24 24) u88 88),Z678⟩,⟨(R (R Z1442 u90 90) u124 124),(R Z5206 u124 124),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨Z2254,(R Z5848 u124 124),Z2254,Z2254⟩,⟨Z3079,(R (R Z6851 u68 68) u108 108),Z3079,Z3079⟩⟩,⟨⟨(R u15 Z768 15),(R Z4397 u90 90),(R (R Z7554 u24 24) u88 88),(R u15 Z768 15)⟩,⟨Z1606,Z5345,Z1606,Z1606⟩,⟨Z2495,(R (R (R Z6179 u24 24) u82 82) u88 88),Z2495,Z2495⟩,⟨(R u63 Z3273 63),(R Z7030 u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3372,(R (R Z7085 u24 24) u88 88),(R u65 Z26 65)⟩,⟨Z885,Z4498,Z7584,Z885⟩,⟨Z1712,(R (R (R Z5388 u38 38) u102 102) u124 124),Z1712,Z1712⟩,⟨(R u113 Z2536 113),(R (R Z6359 u24 24) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨Z290,Z3614,(R Z7195 u82 82),Z290⟩,⟨Z1074,(R (R Z4790 u38 38) u102 102),Z7751,Z1074⟩,⟨Z2015,(R (R (R Z5552 u38 38) u90 90) u102 102),Z2015,Z2015⟩,⟨Z2750,Z6663,Z2750,Z2750⟩⟩,⟨⟨(R u76 Z489 76),Z3823,(R (R Z7284 u82 82) u108 108),(R u76 Z489 76)⟩,⟨Z1306,(R (R Z5114 u90 90) u126 126),Z1306,Z1306⟩,⟨Z2150,(R Z5742 u126 126),Z2150,Z2150⟩,⟨Z2935,(R (R (R Z6796 u24 24) u68 68) u88 88),Z2935,Z2935⟩⟩,⟨⟨Z711,Z4142,(R (R Z7503 u24 24) u88 88),Z711⟩,⟨Z1494,(R (R Z5249 u38 38) u102 102),Z1494,Z1494⟩,⟨Z2342,(R (R (R Z5975 u24 24) u68 68) u88 88),Z2342,Z2342⟩,⟨(R u127 Z3166 127),(R Z6884 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3452,Z7107,(R u65 Z66 65)⟩,⟨Z950,(R (R Z4593 u38 38) u102 102),Z7632,Z950⟩,⟨(R Z1813 u100 100),(R Z5413 u124 124),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2569 113),(R (R Z6391 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3658,(R Z7216 u82 82),(R u79 Z340 79)⟩,⟨Z1122,Z4838,Z7784,Z1122⟩,⟨(R u36 Z2047 36),(R Z5573 u90 90),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R Z2802 u102 102),(R Z6728 u68 68),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u79 Z555 79),Z3860,(R (R Z7317 u24 24) u88 88),(R u79 Z555 79)⟩,⟨Z1369,(R (R Z5158 u38 38) u102 102),Z1369,Z1369⟩,⟨Z2182,(R (R Z5798 u38 38) u102 102),Z2182,Z2182⟩,⟨Z2977,(R Z6814 u68 68),Z2977,Z2977⟩⟩,⟨⟨(R u15 Z730 15),Z4222,(R (R Z7521 u24 24) u88 88),(R u15 Z730 15)⟩,⟨Z1511,Z5292,Z1511,Z1511⟩,⟨(R Z2369 u38 38),(R Z6018 u68 68),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3237 63),Z6917,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3510,Z7150,(R Z139 u68 68)⟩,⟨Z978,Z4658,(R Z7681 u108 108),Z978⟩,⟨(R u36 Z1831 36),Z5458,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2634 113),Z6535,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z3704,(R Z7235 u82 82),(R (R Z400 u68 68) u88 88)⟩,⟨(R Z1180 u88 88),(R Z4888 u126 126),(R Z7825 u108 108),(R Z1180 u88 88)⟩,⟨Z2102,(R Z5648 u124 124),Z2102,Z2102⟩,⟨(R u127 Z2847 127),(R Z6746 u68 68),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z634 15),Z3882,Z7380,(R u15 Z634 15)⟩,⟨Z1399,(R (R Z5192 u124 124) u126 126),Z1399,Z1399⟩,⟨(R Z2236 u108 108),(R (R (R Z5814 u38 38) u102 102) u124 124),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3023 63),(R Z6836 u68 68),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4294,(R (R Z7538 u24 24) u88 88),(R u79 Z750 79)⟩,⟨(R (R Z1549 u90 90) u126 126),(R Z5327 u90 90),(R (R Z1549 u90 90) u126 126),(R (R Z1549 u90 90) u126 126)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6119,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3260 127),(R (R Z6958 u24 24) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3559,(R (R (R Z7174 u24 24) u82 82) u88 88),(R u65 Z238 65)⟩,⟨Z1038,Z4757,Z7722,Z1038⟩,⟨Z1897,(R Z5513 u90 90),Z1897,Z1897⟩,⟨(R (R Z2698 u100 100) u124 124),Z6595,(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩⟩,⟨⟨(R u65 Z447 65),Z3759,(R Z7253 u82 82),(R u65 Z447 65)⟩,⟨Z1289,Z5084,Z1289,Z1289⟩,⟨Z2134,(R (R Z5717 u38 38) u102 102),Z2134,Z2134⟩,⟨Z2896,(R (R Z6762 u68 68) u82 82),Z2896,Z2896⟩⟩,⟨⟨Z690,Z3998,Z7442,Z690⟩,⟨Z1456,(R Z5222 u90 90),Z1456,Z1456⟩,⟨Z2295,(R Z5856 u126 126),Z2295,Z2295⟩,⟨Z3087,(R Z6855 u68 68),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4418 u90 90) u126 126),(R (R (R Z7559 u24 24) u88 88) u108 108),(R u79 Z788 79)⟩,⟨(R Z1630 u24 24),Z5352,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2504,(R Z6203 u82 82),Z2504,Z2504⟩,⟨(R u127 Z3300 127),(R Z7040 u82 82),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3392,(R (R Z7091 u24 24) u88 88),(R u65 Z34 65)⟩,⟨Z889,(R (R Z4517 u38 38) u102 102),Z7590,Z889⟩,⟨(R (R Z1760 u100 100) u102 102),Z5393,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2541,(R (R Z6367 u24 24) u88 88),Z2541,Z2541⟩⟩,⟨⟨(R Z297 u102 102),Z3618,(R (R (R Z7204 u24 24) u82 82) u88 88),(R Z297 u102 102)⟩,⟨Z1082,(R Z4813 u90 90),Z7758,Z1082⟩,⟨Z2024,(R (R (R Z5556 u38 38) u90 90) u102 102),Z2024,Z2024⟩,⟨Z2764,(R Z6679 u108 108),Z2764,Z2764⟩⟩,⟨⟨Z503,Z3829,(R Z7291 u82 82),Z503⟩,⟨Z1311,Z5127,Z1311,Z1311⟩,⟨Z2154,(R Z5748 u124 124),Z2154,Z2154⟩,⟨(R u113 Z2947 113),(R (R (R Z6800 u24 24) u68 68) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z715,Z4170,(R (R Z7509 u24 24) u88 88),Z715⟩,⟨Z1499,Z5264,Z1499,Z1499⟩,⟨Z2347,(R Z5990 u68 68),Z2347,Z2347⟩,⟨Z3194,Z6900,Z3194,Z3194⟩⟩⟩,⟨⟨⟨Z88,Z3460,Z7128,Z88⟩,⟨Z960,(R (R Z4602 u38 38) u102 102),(R Z7638 u108 108),Z960⟩,⟨(R u36 Z1819 36),(R Z5419 u90 90),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2575 113),Z6410,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3668,(R Z7220 u82 82),(R u79 Z346 79)⟩,⟨(R Z1127 u82 82),(R Z4857 u124 124),(R Z7790 u108 108),(R Z1127 u82 82)⟩,⟨Z2064,(R (R Z5599 u38 38) u102 102),Z2064,Z2064⟩,⟨Z2806,(R Z6732 u68 68),Z2806,Z2806⟩⟩,⟨⟨(R u76 Z603 76),Z3864,Z7330,(R u76 Z603 76)⟩,⟨Z1376,(R (R Z5162 u38 38) u102 102),Z1376,Z1376⟩,⟨(R Z2186 u108 108),(R (R Z5802 u38 38) u102 102),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2983,(R Z6818 u68 68),Z2983,Z2983⟩⟩,⟨⟨(R u15 Z735 15),Z4242,(R (R Z7525 u24 24) u88 88),(R u15 Z735 15)⟩,⟨Z1515,Z5299,Z1515,Z1515⟩,⟨Z2378,(R Z6026 u68 68),Z2378,Z2378⟩,⟨(R u63 Z3244 63),Z6939,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨Z194,Z3517,Z7154,Z194⟩,⟨Z986,(R Z4686 u124 124),Z7690,Z986⟩,⟨(R u36 Z1835 36),(R (R Z5477 u38 38) u102 102),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u36 Z2653 36),(R Z6551 u108 108),(R u36 Z2653 36),(R u36 Z2653 36)⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),Z3722,(R Z7239 u82 82),(R (R Z404 u68 68) u88 88)⟩,⟨Z1241,(R Z5059 u90 90),(R Z7833 u108 108),Z1241⟩,⟨Z2108,Z5659,Z2108,Z2108⟩,⟨Z2855,(R (R (R (R Z6750 u24 24) u68 68) u82 82) u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z648 79),Z3895,(R (R Z7399 u24 24) u88 88),(R u79 Z648 79)⟩,⟨Z1407,Z5196,Z1407,Z1407⟩,⟨Z2241,(R Z5822 u126 126),Z2241,Z2241⟩,⟨(R u63 Z3036 63),(R Z6841 u68 68),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4310 u126 126),(R (R Z7544 u24 24) u88 88),(R u79 Z754 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5332 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6147,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3265 63),(R Z6987 u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z249,Z3572,(R Z7179 u82 82),Z249⟩,⟨Z1049,Z4768,(R Z7726 u108 108),Z1049⟩,⟨(R Z1919 u102 102),(R (R Z5520 u90 90) u126 126),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2706 49),Z6615,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z455,Z3763,(R Z7257 u82 82),Z455⟩,⟨Z1294,Z5094,Z1294,Z1294⟩,⟨Z2138,(R (R Z5721 u38 38) u102 102),Z2138,Z2138⟩,⟨Z2906,(R Z6772 u68 68),Z2906,Z2906⟩⟩,⟨⟨Z695,Z4018,(R (R Z7489 u24 24) u88 88),Z695⟩,⟨Z1470,(R Z5227 u90 90),Z1470,Z1470⟩,⟨Z2318,(R Z5864 u124 124),Z2318,Z2318⟩,⟨Z3094,(R Z6866 u68 68),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z792 79),Z4438,(R (R Z7563 u24 24) u88 88),(R u79 Z792 79)⟩,⟨(R Z1653 u88 88),(R (R Z5364 u38 38) u102 102),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2515 49),(R Z6219 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3319,(R Z7044 u82 82),Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3326,(R Z7052 u82 82),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4462 u124 124),Z7568,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5372 u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2527 113),Z6323,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3581,(R Z7187 u82 82),(R Z272 u38 38)⟩,⟨Z1058,Z4778,Z7732,Z1058⟩,⟨Z2001,(R Z5528 u90 90),Z2001,Z2001⟩,⟨(R u113 Z2732 113),(R Z6635 u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R Z480 u12 12),Z3773,(R (R Z7267 u82 82) u108 108),(R Z480 u12 12)⟩,⟨Z1299,(R Z5104 u90 90),Z1299,Z1299⟩,⟨Z2143,Z5732,Z2143,Z2143⟩,⟨(R Z2911 u88 88),(R Z6784 u68 68),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨Z704,Z4038,(R (R Z7495 u24 24) u88 88),Z704⟩,⟨Z1481,(R (R Z5234 u90 90) u126 126),Z1481,Z1481⟩,⟨Z2329,(R Z5957 u68 68),Z2329,Z2329⟩,⟨(R u63 Z3127 63),(R (R Z6875 u68 68) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3399,Z7097,(R u1 Z39 1)⟩,⟨Z936,Z4530,(R Z7613 u108 108),Z936⟩,⟨(R u36 Z1773 36),(R Z5401 u124 124),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u49 Z2546 49),(R (R Z6379 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3635,(R (R (R Z7209 u24 24) u82 82) u88 88),(R u15 Z309 15)⟩,⟨Z1093,(R Z4819 u90 90),Z7765,Z1093⟩,⟨Z2030,(R Z5561 u90 90),Z2030,Z2030⟩,⟨(R Z2777 u38 38),Z6703,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u15 Z531 15),Z3842,(R (R Z7308 u24 24) u88 88),(R u15 Z531 15)⟩,⟨Z1351,(R (R Z5139 u38 38) u102 102),Z1351,Z1351⟩,⟨Z2169,(R (R Z5791 u38 38) u102 102),Z2169,Z2169⟩,⟨(R u113 Z2958 113),(R (R (R Z6805 u24 24) u68 68) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z720,(R Z4198 u90 90),(R (R Z7514 u24 24) u88 88),Z720⟩,⟨Z1504,(R (R Z5279 u38 38) u102 102),Z1504,Z1504⟩,⟨Z2354,(R Z6002 u68 68),Z2354,Z2354⟩,⟨Z3199,(R Z6905 u82 82),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3491,Z7136,(R u1 Z104 1)⟩,⟨Z966,(R (R (R Z4617 u38 38) u102 102) u126 126),Z7646,Z966⟩,⟨(R u36 Z1824 36),(R Z5427 u90 90),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u49 Z2610 49),Z6503,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z366,Z3684,(R Z7226 u82 82),Z366⟩,⟨Z1167,(R (R Z4871 u38 38) u102 102),(R Z7808 u108 108),Z1167⟩,⟨(R (R Z2078 u100 100) u102 102),(R (R Z5618 u38 38) u102 102),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u63 Z2824 63),(R Z6737 u68 68),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),Z3875,Z7343,(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨Z1390,Z5174,Z1390,Z1390⟩,⟨Z2197,(R (R Z5807 u38 38) u102 102),Z2197,Z2197⟩,⟨(R (R Z3012 u124 124) u126 126),(R Z6828 u68 68),(R (R Z3012 u124 124) u126 126),(R (R Z3012 u124 124) u126 126)⟩⟩,⟨⟨(R u79 Z743 79),Z4266,(R (R Z7530 u24 24) u88 88),(R u79 Z743 79)⟩,⟨Z1520,(R Z5308 u124 124),Z1520,Z1520⟩,⟨(R (R Z2398 u102 102) u126 126),Z6063,(R (R Z2398 u102 102) u126 126),(R (R Z2398 u102 102) u126 126)⟩,⟨(R u127 Z3250 127),(R (R Z6949 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3536,(R Z7164 u108 108),(R u65 Z221 65)⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),(R Z4714 u124 124),Z7698,(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨(R u36 Z1843 36),(R Z5504 u124 124),(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R u36 Z2667 36),Z6574,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R u1 Z424 1),Z3742,(R Z7246 u82 82),(R u1 Z424 1)⟩,⟨Z1274,(R Z5071 u124 124),(R Z7844 u108 108),Z1274⟩,⟨Z2115,(R (R Z5676 u38 38) u102 102),Z2115,Z2115⟩,⟨(R Z2882 u24 24),(R (R Z6755 u68 68) u82 82),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u79 Z660 79),Z3931,(R (R Z7404 u24 24) u88 88),(R u79 Z660 79)⟩,⟨(R u76 Z1426 76),Z5202,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2248,Z5839,Z2248,Z2248⟩,⟨(R u127 Z3062 127),(R Z6848 u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4389 u90 90),(R (R Z7550 u24 24) u88 88),(R u15 Z762 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5339 u90 90) u126 126),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2478,Z6163,Z2478,Z2478⟩,⟨(R u63 Z3270 63),(R Z7027 u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3345,(R (R Z7082 u24 24) u88 88),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4482,Z7577,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5385 u38 38) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2531 113),(R (R Z6354 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨Z284,Z3595,(R Z7192 u82 82),Z284⟩,⟨Z1070,(R Z4783 u126 126),Z7739,Z1070⟩,⟨Z2007,(R Z5538 u90 90),Z2007,Z2007⟩,⟨(R u113 Z2743 113),(R Z6654 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z484,Z3813,(R Z7275 u82 82),Z484⟩,⟨Z1303,(R Z5109 u90 90),Z1303,Z1303⟩,⟨Z2147,Z5738,Z2147,Z2147⟩,⟨(R u49 Z2926 49),(R (R (R Z6793 u24 24) u68 68) u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z708,Z4126,(R (R Z7500 u24 24) u88 88),Z708⟩,⟨Z1491,Z5243,Z1491,Z1491⟩,⟨Z2339,(R (R Z5963 u68 68) u82 82),Z2339,Z2339⟩,⟨(R u127 Z3163 127),(R Z6881 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3418,(R Z7102 u108 108),(R u1 Z43 1)⟩,⟨Z941,(R Z4546 u124 124),(R Z7626 u108 108),Z941⟩,⟨Z1808,(R Z5407 u126 126),Z1808,Z1808⟩,⟨(R u49 Z2550 49),(R (R Z6387 u24 24) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3642,(R (R (R Z7213 u24 24) u82 82) u88 88),(R u79 Z331 79)⟩,⟨Z1110,Z4827,Z7778,Z1110⟩,⟨Z2038,(R Z5568 u90 90),Z2038,Z2038⟩,⟨Z2792,(R Z6722 u68 68),Z2792,Z2792⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3854,(R (R Z7314 u24 24) u88 88),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1363,(R Z5146 u124 124),Z1363,Z1363⟩,⟨Z2179,(R (R (R Z5795 u38 38) u102 102) u126 126),Z2179,Z2179⟩,⟨Z2969,(R Z6809 u68 68),Z2969,Z2969⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4217 u38 38) u102 102),(R (R Z7518 u24 24) u88 88),(R u15 Z726 15)⟩,⟨Z1508,(R (R (R Z5283 u38 38) u102 102) u124 124),Z1508,Z1508⟩,⟨Z2361,(R (R Z6011 u68 68) u108 108),Z2361,Z2361⟩,⟨(R u63 Z3233 63),(R (R Z6912 u82 82) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3498,Z7143,(R u65 Z128 65)⟩,⟨Z972,Z4634,(R Z7655 u108 108),Z972⟩,⟨(R u36 Z1828 36),(R (R Z5445 u38 38) u102 102),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2624 113),Z6519,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R Z379 u24 24),Z3699,(R Z7231 u82 82),(R Z379 u24 24)⟩,⟨(R Z1176 u88 88),(R (R (R Z4875 u38 38) u102 102) u126 126),Z7822,(R Z1176 u88 88)⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z5636 u124 124),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u127 Z2840 127),(R (R Z6743 u68 68) u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z621 15),Z3879,(R Z7365 u108 108),(R u15 Z621 15)⟩,⟨Z1395,Z5179,Z1395,Z1395⟩,⟨Z2230,(R (R Z5811 u38 38) u102 102),Z2230,Z2230⟩,⟨(R (R Z3016 u90 90) u126 126),(R Z6832 u68 68),(R (R Z3016 u90 90) u126 126),(R (R Z3016 u90 90) u126 126)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4279 u38 38) u102 102),(R (R Z7535 u24 24) u88 88),(R u79 Z747 79)⟩,⟨Z1540,(R Z5313 u90 90),Z1540,Z1540⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6103 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3256 127),(R (R Z6955 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3543,Z7171,(R u65 Z232 65)⟩,⟨Z1023,Z4751,Z7714,Z1023⟩,⟨(R Z1893 u38 38),(R Z5509 u90 90),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2694 u100 100) u124 124),Z6587,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩⟩,⟨⟨(R u65 Z440 65),Z3749,(R Z7250 u82 82),(R u65 Z440 65)⟩,⟨(R Z1285 u90 90),Z5077,(R Z7848 u108 108),(R Z1285 u90 90)⟩,⟨Z2130,(R Z5700 u124 124),Z2130,Z2130⟩,⟨Z2886,(R (R (R Z6759 u68 68) u82 82) u108 108),Z2886,Z2886⟩⟩,⟨⟨Z684,Z3982,(R (R Z7409 u24 24) u88 88),Z684⟩,⟨Z1447,(R Z5207 u126 126),Z1447,Z1447⟩,⟨(R u36 Z2256 36),(R (R Z5852 u124 124) u126 126),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3080,(R Z6852 u68 68),Z3080,Z3080⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4399 u90 90),(R (R Z7556 u24 24) u88 88),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1627 u24 24),Z5348,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2501 u108 108),(R Z6186 u82 82),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨(R u63 Z3274 63),Z7035,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3375,(R (R Z7086 u24 24) u88 88),(R u65 Z28 65)⟩,⟨Z886,Z4502,Z7586,Z886⟩,⟨(R Z1737 u38 38),(R (R (R Z5389 u38 38) u102 102) u126 126),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2537 113),(R (R Z6362 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z294,Z3615,(R Z7201 u82 82),Z294⟩,⟨Z1075,Z4791,Z7753,Z1075⟩,⟨Z2016,(R (R (R Z5553 u38 38) u90 90) u102 102),Z2016,Z2016⟩,⟨Z2753,Z6667,Z2753,Z2753⟩⟩,⟨⟨(R u76 Z496 76),Z3826,(R (R Z7285 u82 82) u108 108),(R u76 Z496 76)⟩,⟨Z1307,Z5116,Z1307,Z1307⟩,⟨Z2151,Z5743,Z2151,Z2151⟩,⟨(R u113 Z2940 113),(R (R (R Z6797 u24 24) u68 68) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z712,Z4146,(R (R Z7504 u24 24) u88 88),Z712⟩,⟨Z1495,Z5254,Z1495,Z1495⟩,⟨Z2343,(R Z5978 u68 68),Z2343,Z2343⟩,⟨(R Z3175 u126 126),(R (R Z6887 u24 24) u88 88),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3455,Z7117,(R u65 Z68 65)⟩,⟨Z951,(R (R Z4597 u38 38) u102 102),Z7633,Z951⟩,⟨(R Z1814 u100 100),(R Z5414 u126 126),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2570 113),(R (R Z6394 u24 24) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3661,(R Z7217 u82 82),(R u79 Z341 79)⟩,⟨(R (R Z1123 u82 82) u88 88),Z4842,(R Z7787 u108 108),(R (R Z1123 u82 82) u88 88)⟩,⟨(R u36 Z2048 36),(R (R Z5576 u90 90) u126 126),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R (R Z2803 u102 102) u126 126),(R Z6729 u68 68),(R (R Z2803 u102 102) u126 126),(R (R Z2803 u102 102) u126 126)⟩⟩,⟨⟨(R u79 Z556 79),Z3861,(R (R Z7318 u24 24) u88 88),(R u79 Z556 79)⟩,⟨Z1370,(R (R Z5159 u38 38) u102 102),Z1370,Z1370⟩,⟨(R Z2183 u108 108),(R (R Z5799 u38 38) u102 102),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2978,(R Z6815 u68 68),Z2978,Z2978⟩⟩,⟨⟨(R u15 Z731 15),Z4230,(R (R Z7522 u24 24) u88 88),(R u15 Z731 15)⟩,⟨Z1512,Z5294,Z1512,Z1512⟩,⟨(R Z2370 u38 38),(R Z6019 u68 68),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3238 63),Z6931,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3512,Z7151,(R u36 Z148 36)⟩,⟨Z980,Z4678,Z7684,Z980⟩,⟨(R u36 Z1832 36),Z5461,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u113 Z2635 113),Z6539,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z401 u68 68),Z3706,(R Z7236 u82 82),(R Z401 u68 68)⟩,⟨Z1181,(R Z4896 u124 124),(R Z7826 u108 108),Z1181⟩,⟨Z2104,(R Z5649 u126 126),Z2104,Z2104⟩,⟨(R u127 Z2849 127),(R Z6747 u68 68),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z645 79),Z3884,(R Z7388 u108 108),(R u79 Z645 79)⟩,⟨Z1401,Z5193,Z1401,Z1401⟩,⟨(R Z2237 u108 108),(R (R (R Z5815 u38 38) u102 102) u126 126),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3024 63),(R Z6837 u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4298,(R (R (R Z7541 u24 24) u88 88) u108 108),(R u79 Z751 79)⟩,⟨(R Z1550 u126 126),(R Z5328 u90 90),(R Z1550 u126 126),(R Z1550 u126 126)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6131,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3261 127),Z6970,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3560,(R Z7175 u82 82),(R u65 Z239 65)⟩,⟨Z1045,(R (R Z4759 u38 38) u102 102),(R Z7723 u108 108),Z1045⟩,⟨Z1911,(R Z5514 u90 90),Z1911,Z1911⟩,⟨(R (R Z2699 u100 100) u124 124),Z6603,(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩⟩,⟨⟨(R u65 Z449 65),Z3760,(R Z7254 u82 82),(R u65 Z449 65)⟩,⟨Z1290,(R Z5087 u126 126),Z1290,Z1290⟩,⟨Z2135,(R (R Z5718 u38 38) u102 102),Z2135,Z2135⟩,⟨Z2897,(R (R Z6763 u68 68) u82 82),Z2897,Z2897⟩⟩,⟨⟨Z691,Z4002,Z7445,Z691⟩,⟨Z1464,(R Z5223 u90 90),Z1464,Z1464⟩,⟨Z2300,(R Z5858 u124 124),Z2300,Z2300⟩,⟨Z3091,(R (R Z6858 u68 68) u108 108),Z3091,Z3091⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4422,(R (R (R Z7560 u24 24) u88 88) u108 108),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z1631 u24 24),(R (R Z5354 u38 38) u102 102),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2505 u108 108),(R Z6207 u82 82),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R (R Z3316 u124 124) u126 126),(R Z7041 u82 82),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3393,(R (R Z7092 u24 24) u88 88),Z35⟩,⟨Z917,(R (R Z4518 u38 38) u102 102),Z7593,Z917⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5395 u124 124),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2542 49),(R (R Z6371 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R Z298 u102 102),Z3619,(R (R (R Z7205 u24 24) u82 82) u88 88),(R Z298 u102 102)⟩,⟨Z1083,(R Z4814 u90 90),(R Z7759 u108 108),Z1083⟩,⟨Z2025,(R (R (R (R Z5557 u38 38) u90 90) u102 102) u124 124),Z2025,Z2025⟩,⟨Z2768,(R Z6683 u108 108),Z2768,Z2768⟩⟩,⟨⟨(R Z510 u90 90),Z3830,(R Z7292 u82 82),(R Z510 u90 90)⟩,⟨Z1341,(R (R Z5129 u38 38) u102 102),Z1341,Z1341⟩,⟨Z2155,(R Z5749 u126 126),Z2155,Z2155⟩,⟨(R u113 Z2952 113),(R (R (R (R Z6801 u24 24) u68 68) u88 88) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z716,Z4174,(R (R Z7510 u24 24) u88 88),Z716⟩,⟨Z1500,(R Z5266 u124 124),Z1500,Z1500⟩,⟨Z2348,(R Z5991 u68 68),Z2348,Z2348⟩,⟨Z3195,(R Z6901 u82 82),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3464,Z7131,(R u1 Z90 1)⟩,⟨Z961,(R (R Z4606 u38 38) u102 102),Z7639,Z961⟩,⟨(R u36 Z1820 36),(R Z5420 u90 90),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u49 Z2597 49),Z6423,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z349,Z3670,(R (R Z7222 u82 82) u108 108),Z349⟩,⟨(R (R Z1128 u82 82) u88 88),(R Z4858 u126 126),Z7793,(R (R Z1128 u82 82) u88 88)⟩,⟨Z2065,Z5601,Z2065,Z2065⟩,⟨(R u63 Z2808 63),(R Z6733 u68 68),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),Z3866,Z7331,(R u76 (R Z612 u68 68) 76)⟩,⟨Z1381,(R (R (R Z5163 u38 38) u102 102) u124 124),Z1381,Z1381⟩,⟨(R Z2188 u108 108),(R (R Z5803 u38 38) u102 102),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2984,(R Z6819 u68 68),Z2984,Z2984⟩⟩,⟨⟨(R u15 Z737 15),(R Z4246 u124 124),(R (R (R Z7526 u24 24) u88 88) u108 108),(R u15 Z737 15)⟩,⟨Z1516,(R Z5301 u124 124),Z1516,Z1516⟩,⟨Z2381,(R Z6035 u82 82),Z2381,Z2381⟩,⟨(R u63 Z3245 63),Z6945,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3521,Z7156,(R u1 Z200 1)⟩,⟨Z990,Z4694,Z7691,Z990⟩,⟨(R u36 Z1836 36),(R (R Z5478 u38 38) u102 102),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2656,Z6555,Z2656,Z2656⟩⟩,⟨⟨(R (R Z405 u68 68) u88 88),Z3726,(R Z7240 u82 82),(R (R Z405 u68 68) u88 88)⟩,⟨Z1256,Z5062,(R Z7834 u108 108),Z1256⟩,⟨Z2109,(R Z5661 u124 124),Z2109,Z2109⟩,⟨Z2859,(R (R Z6751 u68 68) u82 82),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z656 79),Z3907,(R (R Z7400 u24 24) u88 88),(R u79 Z656 79)⟩,⟨Z1409,Z5197,Z1409,Z1409⟩,⟨Z2243,(R Z5830 u124 124),Z2243,Z2243⟩,⟨(R u63 Z3037 63),(R (R Z6843 u68 68) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4334 u38 38) u102 102),(R (R Z7545 u24 24) u88 88),(R u79 Z757 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5333 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2454,(R Z6150 u108 108),Z2454,Z2454⟩,⟨(R u63 Z3266 63),Z6988,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z250,Z3574,(R Z7181 u82 82),Z250⟩,⟨Z1051,(R Z4770 u90 90),Z7727,Z1051⟩,⟨(R Z1920 u102 102),(R Z5521 u90 90),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2707 49),Z6619,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z459,Z3764,(R (R Z7260 u82 82) u108 108),Z459⟩,⟨Z1295,(R Z5100 u124 124),Z1295,Z1295⟩,⟨Z2139,(R (R Z5722 u38 38) u102 102),Z2139,Z2139⟩,⟨(R Z2907 u88 88),(R (R Z6774 u68 68) u108 108),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z696,Z4022,(R (R Z7490 u24 24) u88 88),Z696⟩,⟨Z1471,(R Z5228 u90 90),Z1471,Z1471⟩,⟨Z2319,(R Z5866 u124 124),Z2319,Z2319⟩,⟨Z3095,(R Z6868 u68 68),Z3095,Z3095⟩⟩,⟨⟨(R u79 Z793 79),Z4446,(R (R Z7564 u24 24) u88 88),(R u79 Z793 79)⟩,⟨Z1655,Z5366,Z1655,Z1655⟩,⟨(R u49 Z2518 49),(R Z6223 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3320,(R Z7045 u82 82),Z3320,Z3320⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36938 ok36938)
