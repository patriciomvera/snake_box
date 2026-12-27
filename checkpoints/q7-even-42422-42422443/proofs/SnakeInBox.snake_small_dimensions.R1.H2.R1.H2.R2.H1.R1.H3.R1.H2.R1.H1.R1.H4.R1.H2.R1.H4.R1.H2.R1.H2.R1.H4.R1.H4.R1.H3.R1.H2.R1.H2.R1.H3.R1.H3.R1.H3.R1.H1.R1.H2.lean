import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s33709 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195139) (lf 57349) (lf 57349)) (node (lf 121508719730837) (lf 13087801408) (lf 121508719730837) (lf 121508719730837)) (node (lf 9445602264933595545760) (lf 138553498501216) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 6912794663) (lf 936830092259754004) (lf 6912794663) (lf 6912794663))) (node (node (lf 10268778629) (lf 3506479) (lf 10268778629) (lf 10268778629)) (node (lf 160531180961796) (lf 1117015863829921888) (lf 160531180961796) (lf 160531180961796)) (node (lf 43435743043599) (lf 860277697908342792) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040943823) (lf 11945787440) (lf 16040943823) (lf 16040943823))) (node (node (lf 26939175854089) (lf 3342685) (lf 26939175854089) (lf 26939175854089)) (node (lf 91277957943850287122169870) (lf 9297861658262689251352) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16376365204) (lf 1004406082942500914) (lf 16376365204) (lf 16376365204)) (node (lf 7986667575) (lf 9003056044246666379320) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429905047) (lf 9664225296) (lf 14429905047) (lf 14429905047)) (node (lf 12416639129) (lf 113261375242286) (lf 12416639129) (lf 12416639129)) (node (lf 1810589) (lf 90169080578056) (lf 1810589) (lf 1810589)) (lf 68726792364093))) (node (node (node (lf 1204363) (lf 3244301) (lf 1204363) (lf 1204363)) (node (lf 86441664369572614215221262) (lf 16643981347) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12027736550504384708614) (lf 8855419042361449857082) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1621357445551800420) (lf 828752498637864996) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 11476770955) (lf 3178809) (lf 11476770955) (lf 11476770955)) (node (lf 100617059360903) (lf 85771570872336) (lf 100617059360903) (lf 100617059360903)) (node (lf 1712209) (lf 14966423564) (lf 1712209) (lf 1712209)) (node (lf 111225898279995991999184976) (lf 1098981670956531760) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 7674566190327676371080) (lf 3228009) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1369155862660497424) (lf 131951596797976) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1108007568553853078) (lf 14966816828) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 66528306077753) (lf 1044938474891575356) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 101715094462613) (lf 1134996725959720976) (lf 101715094462613) (lf 101715094462613)) (node (lf 94902964506261946789871642) (lf 8265006131814288850990) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 106389051217826615441096736) (lf 8560226073697495678984) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 1056879))) (node (node (node (lf 11074117765) (lf 3375389) (lf 11074117765) (lf 11074117765)) (node (lf 1318945) (lf 1080966176089964602) (lf 1318945) (lf 1318945)) (node (lf 15570878600) (lf 8265105228598277226574) (lf 15570878600) (lf 15570878600)) (node (lf 1974505) (lf 97867675353126) (lf 1974505) (lf 1974505))) (node (node (lf 86321394720907) (lf 3260743) (lf 86321394720907) (lf 86321394720907)) (node (lf 127555698213000) (lf 119856431841296) (lf 127555698213000) (lf 127555698213000)) (node (lf 1843409) (lf 12819136548) (lf 1843409) (lf 1843409)) (node (lf 7718199347) (lf 127550328864816) (lf 7718199347) (lf 7718199347))) (node (node (lf 12013756563) (lf 3539313) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 9298140881439586730008) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357961242) (lf 14093639762) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141303956185273) (lf 14093582418) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 3959644179) (lf 1116999920173121560) (lf 3959644179) (lf 3959644179)) (node (lf 68723570860061) (lf 136351656640566) (lf 68723570860061) (lf 68723570860061)) (node (lf 942147) (lf 7674692288364302270476) (lf 942147) (lf 942147)) (lf 2056383))) (node (node (node (lf 13355901063) (lf 3162407) (lf 13355901063) (lf 13355901063)) (node (lf 12953329817) (lf 1117005970372755534) (lf 12953329817) (lf 12953329817)) (node (lf 120410416439435) (lf 9298140915524447191126) (lf 120410416439435) (lf 120410416439435)) (node (lf 13429788193594314408036) (lf 936842186350526506) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 3154239495) (lf 3244369) (lf 3154239495) (lf 3154239495)) (node (lf 8633913991695749628042) (lf 9150512881256066826256) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16309248211) (lf 1004423674591936554) (lf 16309248211) (lf 16309248211)) (node (lf 139104933028083) (lf 108863999754296) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 702645114753925252) (lf 3416479) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 9076653869361651925158) (lf 8264961085922410414108) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101305051) (lf 16376127604) (lf 15101305051) (lf 15101305051)) (node (lf 16980599019) (lf 127550597431384) (lf 16980599019) (lf 16980599019))) (node (node (lf 33537050976269) (lf 11677491246) (lf 33537050976269) (lf 33537050976269)) (node (lf 516151) (lf 119860592590926) (lf 516151) (lf 516151)) (node (lf 7852597349) (lf 91269397528596) (lf 7852597349) (lf 7852597349)) (lf 8657969249)))) (node (node (node (node (lf 90119) (lf 3285391) (lf 90119) (lf 90119)) (node (lf 8117414157133615939724) (lf 13826023502) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 581699) (lf 7896071254737473241142) (lf 581699) (lf 581699)) (node (lf 15638257831) (lf 747687701318516772) (lf 15638257831) (lf 15638257831))) (node (node (lf 1187977) (lf 3244337) (lf 1187977) (lf 1187977)) (node (lf 1351813) (lf 1117024657037197347) (lf 1351813) (lf 1351813)) (node (lf 114912858300615) (lf 9127583752) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040714415) (lf 12348489776) (lf 16040714415) (lf 16040714415))) (node (node (lf 44531361882121) (lf 3440993) (lf 44531361882121) (lf 44531361882121)) (node (lf 131403384971407) (lf 7084333434206809341976) (lf 131403384971407) (lf 131403384971407)) (node (lf 48934106587159) (lf 1004423675128807474) (lf 48934106587159) (lf 48934106587159)) (node (lf 16712130743) (lf 114361826410556) (lf 16712130743) (lf 16712130743))) (node (node (lf 31337759301641) (lf 837759150552727568) (lf 31337759301641) (lf 31337759301641)) (node (lf 136902151184537) (lf 131953073193006) (lf 136902151184537) (lf 136902151184537)) (node (lf 794719) (lf 74772696662024) (lf 794719) (lf 794719)) (lf 114852675792889672121417788))) (node (node (node (lf 7158066364012550996100) (lf 3375377) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1564833) (lf 16912449571) (lf 1564833) (lf 1564833)) (node (lf 15503909063) (lf 8043708263219759530048) (lf 15503909063) (lf 15503909063)) (node (lf 16175145191) (lf 115459727441956) (lf 16175145191) (lf 16175145191))) (node (node (lf 11476885643) (lf 3506491) (lf 11476885643) (lf 11476885643)) (node (lf 15637733541) (lf 8855139796094808195088) (lf 15637733541) (lf 15637733541)) (node (lf 62128917192721) (lf 122604942622732) (lf 62128917192721) (lf 62128917192721)) (node (lf 1153054011731804368) (lf 14093533232) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 936836693155217544) (lf 3178861) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 63225878437907) (lf 7896071238244798824472) (lf 63225878437907) (lf 63225878437907)) (node (lf 66526426882073) (lf 1099000917242314812) (lf 66526426882073) (lf 66526426882073)) (node (lf 113643749955258445950943320) (lf 127556637229126) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 101715094446217) (lf 10939990040) (lf 101715094446217) (lf 101715094446217)) (node (lf 94905178124557991190806554) (lf 8855401021365870575662) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 141302345474209) (lf 90169349013516) (lf 141302345474209) (lf 141302345474209)) (lf 974959))) (node (node (node (lf 1543577607) (lf 3522845) (lf 1543577607) (lf 1543577607)) (node (lf 6509830173) (lf 1008911880586788928) (lf 6509830173) (lf 6509830173)) (node (lf 50033081278475) (lf 8265123242996786741326) (lf 50033081278475) (lf 50033081278475)) (node (lf 8255283307) (lf 8117414160427787976742) (lf 8255283307) (lf 8255283307))) (node (node (lf 86321394720901) (lf 3195211) (lf 86321394720901) (lf 86321394720901)) (node (lf 10994736881380318601250) (lf 138548129792016) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 15101206673) (lf 1099000915631702052) (lf 15101206673) (lf 15101206673)) (node (lf 16443662515) (lf 1099005860212703280) (lf 16443662515) (lf 16443662515))) (node (node (lf 1220629) (lf 3277173) (lf 1220629) (lf 1220629)) (node (lf 31339772698647) (lf 9298239960631389061144) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956933029675210) (lf 778328) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1121531563521933496) (lf 15570108504) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10537361547) (lf 10469531676) (lf 10537361547) (lf 10537361547)) (node (lf 139101174472891) (lf 123157785346106) (lf 139101174472891) (lf 139101174472891)) (node (lf 1990885) (lf 114358605185036) (lf 1990885) (lf 1990885)) (lf 1958111))) (node (node (node (lf 13745036271623) (lf 3309863) (lf 13745036271623) (lf 13745036271623)) (node (lf 15101075617) (lf 1008923975214694486) (lf 15101075617) (lf 15101075617)) (node (lf 14027415693) (lf 9150593986731289870426) (lf 14027415693) (lf 14027415693)) (node (lf 1639378441600868452) (lf 101166478721066) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 11745239183) (lf 3277139) (lf 11745239183) (lf 11745239183)) (node (lf 12684927117) (lf 8855401004873196158992) (lf 12684927117) (lf 12684927117)) (node (lf 133605092909203) (lf 516144) (lf 133605092909203) (lf 133605092909203)) (node (lf 16980582645) (lf 12348751928) (lf 16980582645) (lf 16980582645))) (node (node (lf 3691192343) (lf 3383707) (lf 3691192343) (lf 3691192343)) (node (lf 1515577) (lf 8043708243428550230044) (lf 1515577) (lf 1515577)) (node (lf 16980353243) (lf 122609505861712) (lf 16980353243) (lf 16980353243)) (lf 16846315707)) (node (node (lf 85835946946058649289785356) (lf 1008913530592428078) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564855) (lf 138552290541646) (lf 1564855) (lf 1564855)) (node (lf 7852564517) (lf 9932505108) (lf 7852564517) (lf 7852564517)) (lf 17249050865)))) (node (node (node (node (lf 1106053) (lf 3178761) (lf 1106053) (lf 1106053)) (node (lf 270351) (lf 15033172003) (lf 270351) (lf 270351)) (node (lf 1663171) (lf 8855364996966898057270) (lf 1663171) (lf 1663171)) (node (lf 16577781927) (lf 801730896981262372) (lf 16577781927) (lf 16577781927))) (node (node (lf 1812045835) (lf 3227955) (lf 1812045835) (lf 1812045835)) (node (lf 10847144912193109418018) (lf 5756068777307456864272) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 113813078204559) (lf 1004393985764278284) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129856946257) (lf 1044936275599491120) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 44533509529617) (lf 3539297) (lf 44533509529617) (lf 44533509529617)) (node (lf 1071961176664227982) (lf 9150368770466037219352) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 47834326425623) (lf 14966784056) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577781943) (lf 8117459208518689669180) (lf 16577781943) (lf 16577781943))) (node (node (lf 48932092846101) (lf 927848735286345744) (lf 48932092846101) (lf 48932092846101)) (node (lf 33539064487979) (lf 7084369475098456277038) (lf 33539064487979) (lf 33539064487979)) (node (lf 1843423) (lf 7674674271766769500168) (lf 1843423) (lf 1843423)) (lf 1153060609606975708))) (node (node (node (lf 2483101701) (lf 3522833) (lf 2483101701) (lf 2483101701)) (node (lf 1564827) (lf 864791194952532022) (lf 1564827) (lf 1564827)) (node (lf 8486466157489704943750) (lf 8265105220901695832128) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1908967) (lf 11006738468) (lf 1908967) (lf 1908967))) (node (node (lf 1155085) (lf 3408193) (lf 1155085) (lf 1155085)) (node (lf 12416491657) (lf 7895990169053459496976) (lf 12416491657) (lf 12416491657)) (node (lf 1513271053890756624) (lf 1004406080929234964) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 1153054011731804368) (lf 884784) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 3422773267) (lf 3309933) (lf 3422773267) (lf 3422773267)) (node (lf 133603213631667) (lf 7896134288639582126104) (lf 133603213631667) (lf 133603213631667)) (node (lf 1549304248486510616) (lf 13557555274) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 113643749955258445145505848) (lf 127556905664586) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 828746454143238280) (lf 864780748853870616) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 7010609527555859234970) (lf 9150593962542034059310) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9445746397716005126304) (lf 846753699786522636) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 2105595))) (node (node (node (lf 4765048839) (lf 3490079) (lf 4765048839) (lf 4765048839)) (node (lf 4362346513) (lf 1135012670153392192) (lf 4362346513) (lf 4362346513)) (node (lf 12175328519691862294538) (lf 8855446074954330406990) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040943819) (lf 120957419880486) (lf 16040943819) (lf 16040943819))) (node (node (lf 10537246853) (lf 3359055) (lf 10537246853) (lf 10537246853)) (node (lf 11745452171) (lf 7600923328666862616592) (lf 11745452171) (lf 11745452171)) (node (lf 63227757748243) (lf 122606687289382) (lf 63227757748243) (lf 63227757748243)) (node (lf 16846315699) (lf 11946098738) (lf 16846315699) (lf 16846315699))) (node (node (lf 1243008891726479364) (lf 3424633) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 65424633258023) (lf 105563585773596) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956382669815962) (lf 14967079004) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8389615731) (lf 14764834908) (lf 8389615731) (lf 8389615731))) (node (node (lf 14698111123) (lf 963877533110681628) (lf 14698111123) (lf 14698111123)) (node (lf 12953559197) (lf 113262583201856) (lf 12953559197) (lf 12953559197)) (node (lf 1990887) (lf 9396125708) (lf 1990887) (lf 1990887)) (lf 2105473))) (node (node (node (lf 1188963496369373188) (lf 3244331) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 319523) (lf 1117010368419266646) (lf 319523) (lf 319523)) (node (lf 120960239353996) (lf 9298240000213807661152) (lf 120960239353996) (lf 120960239353996)) (node (lf 7584210991) (lf 114360618450986) (lf 7584210991) (lf 7584210991))) (node (node (lf 11745222791) (lf 3424599) (lf 11745222791) (lf 11745222791)) (node (lf 12617859212) (lf 9298167898639304491024) (lf 12617859212) (lf 12617859212)) (node (lf 14832787605) (lf 122609103093808) (lf 14832787605) (lf 14832787605)) (node (lf 2023543) (lf 134152767569976) (lf 2023543) (lf 2023543))) (node (node (lf 10268893331) (lf 3506559) (lf 10268893331) (lf 10268893331)) (node (lf 66524816023577) (lf 9150566931048665137180) (lf 66524816023577) (lf 66524816023577)) (node (lf 139103053766813) (lf 122610311331932) (lf 139103053766813) (lf 139103053766813)) (lf 9298289549712696230074)) (node (node (lf 85837127663781805736230924) (lf 12215148598) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 70922862534705) (lf 136353804124246) (lf 70922862534705) (lf 70922862534705)) (node (lf 134155989721252) (lf 101165002326036) (lf 134155989721252) (lf 134155989721252)) (lf 17249018081)))) (node (node (node (node (lf 1597573) (lf 3293449) (lf 1597573) (lf 1597573)) (node (lf 221199) (lf 16107044899) (lf 221199) (lf 221199)) (node (lf 56630151012359) (lf 8855446061760190873654) (lf 56630151012359) (lf 56630151012359)) (node (lf 66528037642343) (lf 97867541135396) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 2885902347) (lf 3359031) (lf 2885902347) (lf 2885902347)) (node (lf 11745419399) (lf 7895891089861657165840) (lf 11745419399) (lf 11745419399)) (node (lf 8191291231262545068174) (lf 1004403881369075724) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129722695729) (lf 103359999082544) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 82209907429036952849072140) (lf 3309923) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 62125695688721) (lf 113259898847256) (lf 62125695688721) (lf 62125695688721)) (node (lf 103367511432038939215052822) (lf 122607895412792) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528440295513) (lf 8117513251714218213436) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 84628054252196339615170568) (lf 1008913528579162128) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 67624059232299) (lf 8855274920576303972398) (lf 67624059232299) (lf 67624059232299)) (node (lf 1843297) (lf 9127526408) (lf 1843297) (lf 1843297)) (lf 1139548161054572732))) (node (node (node (lf 9463472261) (lf 3293461) (lf 9463472261) (lf 9463472261)) (node (lf 1826967) (lf 1080963977066709046) (lf 1826967) (lf 1826967)) (node (lf 15638077577) (lf 9150593972437638709312) (lf 15638077577) (lf 15638077577)) (node (lf 16712016101) (lf 11140464678) (lf 16712016101) (lf 16712016101))) (node (node (lf 1206973497100812292) (lf 3522881) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 101166211170440) (lf 102264245534736) (lf 101166211170440) (lf 101166211170440)) (node (lf 14027448465) (lf 1004423673115541524) (lf 14027448465) (lf 14027448465)) (node (lf 7852679251) (lf 114355115524144) (lf 7852679251) (lf 7852679251))) (node (node (lf 12013707411) (lf 3441009) (lf 12013707411) (lf 12013707411)) (node (lf 1089973376620322978) (lf 9150512885654113337368) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 51133398212635) (lf 13960208464) (lf 51133398212635) (lf 51133398212635)) (node (lf 136905775456441) (lf 120960238452816) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1946378259) (lf 981891931351760920) (lf 1946378259) (lf 1946378259)) (node (lf 9224227823600260169882) (lf 105565330604086) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942181) (lf 97865930522636) (lf 942181) (lf 942181)) (lf 2105535))) (node (node (node (lf 13355786375) (lf 3227941) (lf 13355786375) (lf 13355786375)) (node (lf 10805813393) (lf 1008919577168183374) (lf 10805813393) (lf 10805813393)) (node (lf 15772377291) (lf 9298239990318203011150) (lf 15772377291) (lf 15772377291)) (node (lf 15772246187) (lf 91266713583654) (lf 15772246187) (lf 15772246187))) (node (node (lf 1140973575) (lf 3490127) (lf 1140973575) (lf 1140973575)) (node (lf 15771984011) (lf 9150449830861283524624) (lf 15771984011) (lf 15771984011)) (node (lf 102158438020456222074355730) (lf 1004406082405629994) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 68727597867109) (lf 103366441533496) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 86321931657349) (lf 3187075) (lf 86321931657349) (lf 86321931657349)) (node (lf 101717107957927) (lf 123155772080156) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718605853) (lf 15571083368) (lf 68725718605853) (lf 68725718605853)) (node (lf 8255332443) (lf 1044949469739286608) (lf 8255332443) (lf 8255332443))) (node (node (lf 8043618171440365453450) (lf 1116999920441557020) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1135012671898730652) (lf 131954281152576) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990851) (lf 1044912086343942156) (lf 1990851) (lf 1990851)) (lf 8658067521))) (node (node (node (lf 10268778631) (lf 3359023) (lf 10268778631) (lf 10268778631)) (node (lf 1368227) (lf 1117012567442522202) (lf 1368227) (lf 1368227)) (node (lf 14765654156) (lf 1564767) (lf 14765654156) (lf 14765654156)) (node (lf 16175194347) (lf 11409391658) (lf 16175194347) (lf 16175194347))) (node (node (lf 1187857) (lf 3293529) (lf 1187857) (lf 1187857)) (node (lf 26941189316623) (lf 7084252369413516525592) (lf 26941189316623) (lf 26941189316623)) (node (lf 14765670548) (lf 120952655151152) (lf 14765670548) (lf 14765670548)) (node (lf 8121147447) (lf 9002947957855609290808) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282159251) (lf 878287698908119056) (lf 12282159251) (lf 12282159251)) (node (lf 1405189058732695576) (lf 9298275991627431346204) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 16980386013) (lf 6789032397843495747592) (lf 16980386013) (lf 16980386013)) (lf 70926889558125)) (node (node (lf 103914654638229) (lf 13087752250) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115557171361) (lf 136354072559706) (lf 106115557171361) (lf 106115557171361)) (node (lf 7449927751) (lf 114359142055956) (lf 7449927751) (lf 7449927751)) (lf 17248821441))))) (node (node (node (node (node (lf 90117) (lf 3219847) (lf 90117) (lf 90117)) (node (lf 6936696433977169445004) (lf 13825064995) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1153027620231151776) (lf 136355548954736) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16040927463) (lf 8560226080294565445652) (lf 16040927463) (lf 16040927463))) (node (node (lf 1122437) (lf 3522863) (lf 1122437) (lf 1122437)) (node (lf 160535408844834) (lf 1117015865977405536) (lf 160535408844834) (lf 160535408844834)) (node (lf 100949364644900102929465358) (lf 122604673695752) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943791) (lf 936846584397054000) (lf 16040943791) (lf 16040943791))) (node (node (lf 44531361898505) (lf 3318163) (lf 44531361898505) (lf 44531361898505)) (node (lf 91277957943850287122137102) (lf 95667712540696) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1761367) (lf 12819251250) (lf 1761367) (lf 1761367)) (node (lf 16712130803) (lf 1098979471933669432) (lf 16712130803) (lf 16712130803))) (node (node (lf 7896026202252887867526) (lf 13087408144) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16711622839) (lf 117659421818926) (lf 16711622839) (lf 16711622839)) (node (lf 16980353181) (lf 828737101985349640) (lf 16980353181) (lf 16980353181)) (lf 114852675792889672658419804))) (node (node (node (lf 1335435) (lf 3260685) (lf 1335435) (lf 1335435)) (node (lf 1319067) (lf 16644333688) (lf 1319067) (lf 1319067)) (node (lf 14430101703) (lf 9298140900131284402234) (lf 14430101703) (lf 14430101703)) (node (lf 1621361843598311524) (lf 103365099356196) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 13624254603) (lf 3277113) (lf 13624254603) (lf 13624254603)) (node (lf 8486322024707295297670) (lf 7084252365015470014480) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 62128917192783) (lf 1004411577950584844) (lf 62128917192783) (lf 62128917192783)) (node (lf 111225898279995991999184944) (lf 13288128560) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 936828446616682632) (lf 3260777) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1369155863667154960) (lf 136349643374616) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 9076798001593970114710) (lf 122608163684412) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528305946681) (lf 114362497499206) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 101715094462601) (lf 1135014318145765392) (lf 101715094462601) (lf 101715094462601)) (node (lf 94905178124558541550665770) (lf 9150449847353957941294) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 106390194929471084095537184) (lf 936823496532164616) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 1056863))) (node (node (node (lf 11074183301) (lf 3391773) (lf 11074183301) (lf 11074183301)) (node (lf 2214830105) (lf 1135014320964337722) (lf 2214830105) (lf 2214830105)) (node (lf 15570960520) (lf 8855401038958056620110) (lf 15570960520) (lf 15570960520)) (node (lf 2040041) (lf 101166210285606) (lf 2040041) (lf 2040041))) (node (node (lf 10537246859) (lf 3293511) (lf 10537246859) (lf 10537246859)) (node (lf 127555698196616) (lf 123154966773776) (lf 127555698196616) (lf 127555698196616)) (node (lf 1974481) (lf 11006631972) (lf 1974481) (lf 1974481)) (node (lf 16577896691) (lf 7248478256) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161240211) (lf 3178869) (lf 14161240211) (lf 14161240211)) (node (lf 31339772796967) (lf 8855446045267516456984) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357895706) (lf 14966997074) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153058410315284712) (lf 127557442535506) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 6107127819) (lf 1135014318682636312) (lf 6107127819) (lf 6107127819)) (node (lf 68723839311901) (lf 138550679928886) (lf 68723839311901) (lf 68723839311901)) (node (lf 106994141370981130044981282) (lf 846753701665669132) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 2023663))) (node (node (node (lf 13356032135) (lf 3211559) (lf 13356032135) (lf 13356032135)) (node (lf 15100813465) (lf 1135020366734786638) (lf 15100813465) (lf 15100813465)) (node (lf 129206509461643) (lf 8855446079352376918102) (lf 129206509461643) (lf 129206509461643)) (node (lf 1639371844329750628) (lf 990885382684278826) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 5301985295) (lf 3293521) (lf 5301985295) (lf 5301985295)) (node (lf 12684976293) (lf 9298086833846011674640) (lf 12684976293) (lf 12684976293)) (node (lf 14698569875) (lf 122606955888682) (lf 14698569875) (lf 14698569875)) (node (lf 16712114419) (lf 111063023042616) (lf 16712114419) (lf 16712114419))) (node (node (lf 1237015) (lf 3506557) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925142) (lf 9297996768450533867548) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103322218715) (lf 16375513183) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980599003) (lf 1099005860212736104) (lf 16980599003) (lf 16980599003))) (node (node (lf 51129237020685) (lf 13087653934) (lf 51129237020685) (lf 51129237020685)) (node (lf 516143) (lf 123159127523406) (lf 516143) (lf 516143)) (node (lf 7047258149) (lf 93468420816916) (lf 7047258149) (lf 7047258149)) (lf 8657969217)))) (node (node (node (node (lf 155655) (lf 3293443) (lf 155655) (lf 155655)) (node (lf 8117414155484147122316) (lf 14362894422) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 614467) (lf 8265006136212335362102) (lf 614467) (lf 614467)) (node (lf 16040911047) (lf 91270471270436) (lf 16040911047) (lf 16040911047))) (node (node (lf 1253513) (lf 3326257) (lf 1253513) (lf 1253513)) (node (lf 1876133) (lf 1117024662070427760) (lf 1876133) (lf 1876133)) (node (lf 114912858300559) (lf 14966390792) (lf 114912858300559) (lf 114912858300559)) (node (lf 8855513644349823500462) (lf 936849882931986480) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 44533509398541) (lf 3473761) (lf 44533509398541) (lf 44533509398541)) (node (lf 855780147877691534) (lf 7895990173451506008088) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 65426915254343) (lf 122607492759602) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577880279) (lf 12617187388) (lf 16577880279) (lf 16577880279))) (node (node (lf 48929945346057) (lf 864780748316999696) (lf 48929945346057) (lf 48929945346057)) (node (lf 16711622809) (lf 136351119769646) (lf 16711622809) (lf 16711622809)) (node (lf 778331) (lf 97865662087176) (lf 778331) (lf 778331)) (lf 139105067245757))) (node (node (node (lf 1089541) (lf 3440913) (lf 1089541) (lf 1089541)) (node (lf 1826977) (lf 16912769148) (lf 1826977) (lf 1826977)) (node (lf 14430036103) (lf 8265069192104676802624) (lf 14430036103) (lf 14430036103)) (node (lf 16175145191) (lf 11006574628) (lf 16175145191) (lf 16175145191))) (node (node (lf 13624369291) (lf 3522875) (lf 13624369291) (lf 13624369291)) (node (lf 12416508041) (lf 9297861653864642740240) (lf 12416508041) (lf 12416508041)) (node (lf 1513271053890756686) (lf 1099000914021089292) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 140753663541480) (lf 720944) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1204243) (lf 3195245) (lf 1204243) (lf 1204243)) (node (lf 11289920813158002606098) (lf 8265006119719660945432) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 66526963769369) (lf 13289119814) (lf 66526963769369) (lf 66526963769369)) (node (lf 113643749955258445950943288) (lf 13288439878) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 6789122479188201341064) (lf 10201096216) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 103916399648939) (lf 9150548926545760272430) (lf 103916399648939) (lf 103916399648939)) (node (lf 1153045214564942032) (lf 91268860657676) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 974943))) (node (node (node (lf 2617319431) (lf 3359007) (lf 2617319431) (lf 2617319431)) (node (lf 2214797329) (lf 1080969474624847936) (lf 2214797329) (lf 2214797329)) (node (lf 12175328519692063694914) (lf 8855419053356566134862) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7315742795) (lf 111061815083046) (lf 7315742795) (lf 7315742795))) (node (node (lf 10537279629) (lf 3260747) (lf 10537279629) (lf 10537279629)) (node (lf 10994736874783047434250) (lf 7084369458605781860368) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16174948497) (lf 1004406082137194534) (lf 16174948497) (lf 16174948497)) (node (lf 16577880275) (lf 828760193877082162) (lf 16577880275) (lf 16577880275))) (node (node (lf 15944596496403) (lf 3309941) (lf 15944596496403) (lf 15944596496403)) (node (lf 65424767508519) (lf 95667980976156) (lf 65424767508519) (lf 65424767508519)) (node (lf 8191345281055680184474) (lf 1826904) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153058410315186360) (lf 884824) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12550643867) (lf 13087506460) (lf 12550643867) (lf 12550643867)) (node (lf 12685107357) (lf 131953878499386) (lf 12685107357) (lf 12685107357)) (node (lf 1876163) (lf 115458116829196) (lf 1876163) (lf 1876163)) (lf 1958079))) (node (node (node (lf 13745036271621) (lf 3326247) (lf 13745036271621) (lf 13745036271621)) (node (lf 8265006124671490523280) (lf 1008923977362178134) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 14832722061) (lf 9298239996915272777818) (lf 14832722061) (lf 14832722061)) (node (lf 1957999) (lf 828755795830571050) (lf 1957999) (lf 1957999))) (node (node (lf 13892722831) (lf 3293523) (lf 13892722831) (lf 13892722831)) (node (lf 103365502861452) (lf 9150548910053085855760) (lf 103365502861452) (lf 103365502861452)) (node (lf 133605361344659) (lf 1564720) (lf 133605361344659) (lf 133605361344659)) (node (lf 16712114405) (lf 120958627840056) (lf 16712114405) (lf 16712114405))) (node (node (lf 5838675991) (lf 3408255) (lf 5838675991) (lf 5838675991)) (node (lf 35737953558553) (lf 8265069172313467502620) (lf 35737953558553) (lf 35737953558553)) (node (lf 14832853149) (lf 122610311200856) (lf 14832853149) (lf 14832853149)) (lf 16846250203)) (node (node (lf 85837127537679366701088780) (lf 1080971124630487086) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1564847) (lf 119861129461846) (lf 1564847) (lf 1564847)) (node (lf 16443580645) (lf 936830091722620948) (lf 16443580645) (lf 16443580645)) (lf 17249050849)))) (node (node (node (node (lf 1138821) (lf 3211529) (lf 1138821) (lf 1138821)) (node (lf 516129) (lf 15033720928) (lf 516129) (lf 516129)) (node (lf 1728707) (lf 8265105215404137693238) (lf 1728707) (lf 1728707)) (node (lf 15503777959) (lf 11006246948) (lf 15503777959) (lf 15503777959))) (node (node (lf 2885787659) (lf 3277107) (lf 2885787659) (lf 2885787659)) (node (lf 10847144907794593103878) (lf 6420151563962208682000) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 131405532717199) (lf 1004396184787566604) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129856946225) (lf 1098979471933243440) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 82208726765350394861289480) (lf 3162467) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 8781505959233624260750) (lf 100065759117336) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 65426780905495) (lf 105015709204536) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577650871) (lf 8117504244514963456060) (lf 16577650871) (lf 16577650871))) (node (node (lf 48932092846089) (lf 963877532305375248) (lf 48932092846089) (lf 48932092846089)) (node (lf 33539064487963) (lf 8855256906177794457646) (lf 33539064487963) (lf 33539064487963)) (node (lf 1827035) (lf 103363220307976) (lf 1827035) (lf 1827035)) (lf 1153060609606975676))) (node (node (node (lf 1409392645) (lf 3178773) (lf 1409392645) (lf 1409392645)) (node (lf 1826971) (lf 927841589735833654) (lf 1826971) (lf 1826971)) (node (lf 15638077639) (lf 8855401031261475225664) (lf 15638077639) (lf 15638077639)) (node (lf 16175145189) (lf 936838888352776228) (lf 16175145189) (lf 16175145189))) (node (node (lf 15944059559947) (lf 3440961) (lf 15944059559947) (lf 15944059559947)) (node (lf 15637880997) (lf 8855220860888101011472) (lf 15637880997) (lf 15637880997)) (node (lf 1712335) (lf 12819005460) (lf 1712335) (lf 1712335)) (node (lf 140753663492304) (lf 16375513136) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 5570453523) (lf 3342701) (lf 5570453523) (lf 5570453523)) (node (lf 133602945163411) (lf 8043708241229526974488) (lf 133602945163411) (lf 133602945163411)) (node (lf 1794139) (lf 13556768842) (lf 1794139) (lf 1794139)) (node (lf 113643749955257345633878072) (lf 13556875338) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 828750302635278472) (lf 927848735823216664) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 9224227824150620029098) (lf 9150666020136072118318) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1153045214564843680) (lf 9395634188) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 2105591))) (node (node (node (lf 9597689991) (lf 3522847) (lf 9597689991) (lf 9597689991)) (node (lf 6509830161) (lf 963883580894396494) (lf 6509830161) (lf 6509830161)) (node (lf 14698537163) (lf 9150593980134220103758) (lf 14698537163) (lf 14698537163)) (node (lf 16040943787) (lf 127554489745446) (lf 16040943787) (lf 16040943787))) (node (node (lf 1155205) (lf 3408207) (lf 1155205) (lf 1155205)) (node (lf 15772016811) (lf 7896071233846752313360) (lf 15772016811) (lf 15772016811)) (node (lf 12470404365078690807826) (lf 1004423674323501094) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16309182643) (lf 127555295051826) (lf 16309182643) (lf 16309182643))) (node (node (lf 86321931657363) (lf 3449251) (lf 86321931657363) (lf 86321931657363)) (node (lf 65424633159703) (lf 113260167282716) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810525) (lf 15570108479) (lf 1810525) (lf 1810525)) (node (lf 8389615723) (lf 15570141288) (lf 8389615723) (lf 8389615723))) (node (node (lf 12550627467) (lf 981891931620196380) (lf 12550627467) (lf 12550627467)) (node (lf 16980123837) (lf 117660629778496) (lf 16980123837) (lf 16980123837)) (node (lf 1892547) (lf 8117504218126684389388) (lf 1892547) (lf 1892547)) (lf 8658067577))) (node (node (node (lf 1188963496839159812) (lf 3260715) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 352291) (lf 1008926174237950042) (lf 352291) (lf 352291)) (node (lf 13960298636) (lf 9298276029010826690656) (lf 13960298636) (lf 13960298636)) (node (lf 7449927759) (lf 11409227818) (lf 7449927759) (lf 7449927759))) (node (node (lf 13892706439) (lf 3490135) (lf 13892706439) (lf 13892706439)) (node (lf 12617810060) (lf 9150666003643397701648) (lf 12617810060) (lf 12617810060)) (node (lf 16443400341) (lf 114355585286192) (lf 16443400341) (lf 16443400341)) (node (lf 8121147507) (lf 936849883469054008) (lf 8121147507) (lf 8121147507))) (node (node (lf 10268893319) (lf 3539327) (lf 10268893319) (lf 10268893319)) (node (lf 1405158271937331224) (lf 8855446047466539712540) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1843421) (lf 1099000919389798492) (lf 1843421) (lf 1843421)) (lf 2072701)) (node (node (lf 86322065875085) (lf 12214362166) (lf 86322065875085) (lf 86322065875085)) (node (lf 96718788228421268288241696) (lf 138552827412566) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7986815079) (lf 7674674278363839266836) (lf 7986815079) (lf 7986815079)) (lf 17249018049)))) (node (node (node (node (lf 1138823) (lf 3326217) (lf 1138823) (lf 1138823)) (node (lf 778267) (lf 16107462768) (lf 778267) (lf 778267)) (node (lf 12027736550504854511682) (lf 9298167919530025418806) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 66528037642341) (lf 6936804524210208047140) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5033517067) (lf 3424567) (lf 5033517067) (lf 5033517067)) (node (lf 15503581351) (lf 8264825971336519286800) (lf 15503581351) (lf 15503581351)) (node (lf 8781650092566125297806) (lf 1004406080392364044) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 70926084186161) (lf 990895278289027120) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 82209907429036952849072136) (lf 3342691) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 62126769446929) (lf 117657945423896) (lf 62126769446929) (lf 62126769446929)) (node (lf 1108007568553951430) (lf 1099000916973879352) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 66528440295481) (lf 990895278289256508) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 84628054252200188107210760) (lf 1080953530431176720) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 32439015923739) (lf 9150422825756193669166) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332555800657) (lf 120955406614536) (lf 53332555800657) (lf 53332555800657)) (lf 1153060609204125884))) (node (node (node (lf 10000343173) (lf 3375385) (lf 10000343173) (lf 10000343173)) (node (lf 1564815) (lf 1116992774085738550) (lf 1564815) (lf 1564815)) (node (lf 15570960582) (lf 9150666030031676768320) (lf 15570960582) (lf 15570960582)) (node (lf 1908965) (lf 891803990382477350) (lf 1908965) (lf 1908965))) (node (node (lf 1206980094371930122) (lf 3547567) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 127555698213028) (lf 105562780467216) (lf 127555698213028) (lf 127555698213028)) (node (lf 15101206735) (lf 122605479493652) (lf 15101206735) (lf 15101206735)) (node (lf 7852679219) (lf 990906273405468720) (lf 7852679219) (lf 7852679219))) (node (node (lf 14161191059) (lf 3457393) (lf 14161191059) (lf 14161191059)) (node (lf 1089971177395601554) (lf 8043744270026546003992) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 67626072694859) (lf 13959422032) (lf 67626072694859) (lf 67626072694859)) (node (lf 141303956283625) (lf 127557308317776) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1946378251) (lf 1008913529116033048) (lf 1946378251) (lf 1946378251)) (node (lf 1548349) (lf 117659958689846) (lf 1548349) (lf 1548349)) (node (lf 876647) (lf 6936804511016068513804) (lf 876647) (lf 876647)) (lf 2056439))) (node (node (node (lf 11208351879) (lf 3260709) (lf 11208351879) (lf 11208351879)) (node (lf 12953329821) (lf 1008919579315667022) (lf 12953329821) (lf 12953329821)) (node (lf 14698504331) (lf 8265123247394833252438) (lf 14698504331) (lf 14698504331)) (node (lf 1126030764498567338) (lf 1044926380263669798) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 3154255887) (lf 3539279) (lf 3154255887) (lf 3154255887)) (node (lf 102816082649227) (lf 7896134284241535614992) (lf 102816082649227) (lf 102816082649227)) (node (lf 14698602707) (lf 11409023018) (lf 14698602707) (lf 14698602707)) (node (lf 13724936103172250681444) (lf 7453331383668640809016) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10537345173) (lf 3219847) (lf 10537345173) (lf 10537345173)) (node (lf 101717107859607) (lf 131951865233436) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725987057693) (lf 1564780) (lf 68725987057693) (lf 68725987057693)) (node (lf 8255332411) (lf 114356457766992) (lf 8255332411) (lf 8255332411))) (node (node (lf 1286173) (lf 1135014318951071772) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 136352327729216) (lf 1564735) (lf 1564735)) (node (lf 1990819) (lf 76973062422540) (lf 1990819) (lf 1990819)) (lf 8658034801))) (node (node (node (lf 1122439) (lf 3408175) (lf 1122439) (lf 1122439)) (node (lf 1400995) (lf 1135026965952036954) (lf 1400995) (lf 1400995)) (node (lf 1695823) (lf 122609505796159) (lf 1695823) (lf 1695823)) (node (lf 16175194343) (lf 8560226092389193351210) (lf 16175194343) (lf 16175194343))) (node (node (lf 9346855575561) (lf 3359067) (lf 9346855575561) (lf 9346855575561)) (node (lf 61026184060967) (lf 8043483061248158040088) (lf 61026184060967) (lf 61026184060967)) (node (lf 134155184259220) (lf 122610311200816) (lf 134155184259220) (lf 134155184259220)) (node (lf 7986896983) (lf 990893079266000952) (lf 7986896983) (lf 7986896983))) (node (node (lf 14429642899) (lf 878297594512916496) (lf 14429642899) (lf 14429642899)) (node (lf 12953526455) (lf 100067235512366) (lf 12953526455) (lf 12953526455)) (node (lf 15101304989) (lf 76974940848136) (lf 15101304989) (lf 15101304989)) (lf 68727329366109)) (node (node (lf 103914654638221) (lf 12885426211) (lf 103914654638221) (lf 103914654638221)) (node (lf 141300197728441) (lf 138553095848026) (lf 141300197728441) (lf 141300197728441)) (node (lf 7449927719) (lf 120956211920916) (lf 7449927719) (lf 7449927719)) (lf 9482761497348356702400))))) (node (node (node (node (node (lf 286725) (lf 3227907) (lf 286725) (lf 286725)) (node (lf 8117288054694580748428) (lf 13825761358) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1153027620231119008) (lf 138554572243056) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16577798375) (lf 936830093601931284) (lf 16577798375) (lf 16577798375))) (node (node (lf 10268844169) (lf 3178801) (lf 10268844169) (lf 10268844169)) (node (lf 1315106069256880132) (lf 1135030262339436640) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 100949364644900102929432590) (lf 1004406080123928584) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040911055) (lf 990889780730806320) (lf 16040911055) (lf 16040911055))) (node (node (lf 44533509398543) (lf 3375457) (lf 44533509398543) (lf 44533509398543)) (node (lf 96218744414351) (lf 6715398552731947221016) (lf 96218744414351) (lf 96218744414351)) (node (lf 48934106587207) (lf 11946156082) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712130791) (lf 108864268189756) (lf 16712130791) (lf 16712130791))) (node (node (lf 1253401) (lf 819744752043212816) (lf 1253401) (lf 1253401)) (node (lf 12953526425) (lf 119858445107246) (lf 12953526425) (lf 12953526425)) (node (lf 16980353181) (lf 846751500763267080) (lf 16980353181) (lf 16980353181)) (lf 114852675792889672658419772))) (node (node (node (lf 1335443) (lf 3293453) (lf 1335443) (lf 1335443)) (node (lf 1319063) (lf 16643981379) (lf 1319063) (lf 1319063)) (node (lf 15503843527) (lf 9298167921729048674362) (lf 15503843527) (lf 15503843527)) (node (lf 1621361844068098150) (lf 111061680865316) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 11476787339) (lf 3359035) (lf 11476787339) (lf 11476787339)) (node (lf 12416508069) (lf 8043483056850111528976) (lf 12416508069) (lf 12416508069)) (node (lf 53331750412305) (lf 122604942458892) (lf 53331750412305) (lf 53331750412305)) (node (lf 111225898279995991998988336) (lf 13556596784) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 936836693155233932) (lf 3309929) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1466419) (lf 138548666662936) (lf 1466419) (lf 1466419)) (node (lf 66526963769431) (lf 1004423675799896124) (lf 66526963769431) (lf 66526963769431)) (node (lf 70926620893241) (lf 13288276038) (lf 70926620893241) (lf 70926620893241))) (node (node (lf 88520954912905) (lf 878287699444989976) (lf 88520954912905) (lf 88520954912905)) (node (lf 94905178124558541550665754) (lf 7896134300734210031662) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 106390194929471084095471648) (lf 1044909887589253128) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 1007727))) (node (node (node (lf 738671712145571973) (lf 3440925) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 2214830097) (lf 927847087293972544) (lf 2214830097) (lf 2214830097)) (node (lf 1663051) (lf 9150548944137946316878) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 828753596807315494) (lf 1925227) (lf 1925227))) (node (node (lf 10537246859) (lf 3342663) (lf 10537246859) (lf 10537246859)) (node (lf 1400875) (lf 131951059927056) (lf 1400875) (lf 1400875)) (node (lf 1712273) (lf 14966620196) (lf 1712273) (lf 1712273)) (node (lf 16846332147) (lf 134148203937840) (lf 16846332147) (lf 16846332147))) (node (node (lf 14161436819) (lf 3195253) (lf 14161436819) (lf 14161436819)) (node (lf 31339772796951) (lf 9298167903037351002136) (lf 31339772796951) (lf 31339772796951)) (node (lf 121510733439179) (lf 720959) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445854497302812360888) (lf 14093746258) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6107389979) (lf 10469269532) (lf 6107389979) (lf 6107389979)) (node (lf 12953559227) (lf 105565599039546) (lf 12953559227) (lf 12953559227)) (node (lf 1892581) (lf 108861046964236) (lf 1892581) (lf 1892581)) (lf 2023647))) (node (node (node (lf 7305658333200028598407) (lf 3227943) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12953329809) (lf 981902377450422358) (lf 12953329809) (lf 12953329809)) (node (lf 8634058124478159274122) (lf 9150666042126304673878) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1639378441600868458) (lf 97867943788586) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 9731956875) (lf 3342673) (lf 9731956875) (lf 9731956875)) (node (lf 11476967565) (lf 8043744265628499492880) (lf 11476967565) (lf 11476967565)) (node (lf 16309182611) (lf 122607492284464) (lf 16309182611) (lf 16309182611)) (node (lf 16980549875) (lf 114361557975096) (lf 16980549875) (lf 16980549875))) (node (node (lf 1677910035) (lf 3539325) (lf 1677910035) (lf 1677910035)) (node (lf 9076653869361651826838) (lf 8265006121918684200988) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709890977949) (lf 16376389748) (lf 123709890977949) (lf 123709890977949)) (lf 16980598971)) (node (node (lf 51131384569877) (lf 864786790463569966) (lf 51131384569877) (lf 51131384569877)) (node (lf 1581247) (lf 131955220676686) (lf 1581247) (lf 1581247)) (node (lf 7852630117) (lf 828743699055116308) (lf 7852630117) (lf 7852630117)) (lf 8657838145)))) (node (node (node (node (lf 155659) (lf 3318163) (lf 155659) (lf 155659)) (node (lf 8117414157133615890572) (lf 14631067738) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 680003) (lf 8855301946572114755638) (lf 680003) (lf 680003)) (node (lf 16040911015) (lf 6789167521225479897124) (lf 16040911015) (lf 16040911015))) (node (node (lf 1138699) (lf 3162419) (lf 1138699) (lf 1138699)) (node (lf 1368103) (lf 1135043453861691459) (lf 1368103) (lf 1368103)) (node (lf 114912858267791) (lf 122604674023432) (lf 114912858267791) (lf 114912858267791)) (node (lf 1974385) (lf 101160975794224) (lf 1974385) (lf 1974385))) (node (node (lf 26940249612297) (lf 3490145) (lf 26940249612297) (lf 26940249612297)) (node (lf 1071961176664260774) (lf 8264925054926368129048) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 48934106488855) (lf 1004406083345154104) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577880247) (lf 127555966140476) (lf 16577880247) (lf 16577880247))) (node (node (lf 31337759285257) (lf 878307490117713936) (lf 31337759285257) (lf 31337759285257)) (node (lf 1116998273120780440) (lf 138550143057966) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 778327) (lf 6936804508817045258248) (lf 778327) (lf 778327)) (lf 141304224719037))) (node (node (node (lf 872488965) (lf 3457297) (lf 872488965) (lf 872488965)) (node (lf 1269911) (lf 16912449603) (lf 1269911) (lf 1269911)) (node (lf 15503777927) (lf 8855365002464456196160) (lf 15503777927) (lf 15503777927)) (node (lf 16712016103) (lf 120957285662756) (lf 16712016103) (lf 16712016103))) (node (node (lf 13624500363) (lf 3350935) (lf 13624500363) (lf 13624500363)) (node (lf 15637880999) (lf 95667175669776) (lf 15637880999) (lf 15637880999)) (node (lf 1513262256791076880) (lf 860277698713649172) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 132507124957392) (lf 14764703792) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 3422724115) (lf 3244397) (lf 3422724115) (lf 3422724115)) (node (lf 11289920815357025861650) (lf 8855301930079440338968) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1549304248956297302) (lf 13288333382) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 113643749955258445950812216) (lf 114362765934666) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 720660063086346376) (lf 13087473688) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 138001394393259) (lf 8855419035764380090414) (lf 138001394393259) (lf 138001394393259)) (node (lf 1013431976714698912) (lf 93467883945996) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 909407))) (node (node (node (lf 4764803079) (lf 3440927) (lf 4764803079) (lf 4764803079)) (node (lf 4362346521) (lf 1080971125838446656) (lf 4362346521) (lf 4362346521)) (node (lf 12175256455500754599946) (lf 9150566958536455831630) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7315742763) (lf 114360350015526) (lf 7315742763) (lf 7315742763))) (node (node (lf 1187981) (lf 3293515) (lf 1187981) (lf 1187981)) (node (lf 10994736881380117200906) (lf 8855256889685120040976) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 16175079633) (lf 12819152934) (lf 16175079633) (lf 16175079633)) (node (lf 16577880243) (lf 8117414167024857743410) (lf 16577880243) (lf 16577880243))) (node (node (lf 15944596496389) (lf 3252619) (lf 15944596496389) (lf 15944596496389)) (node (lf 65424767508503) (lf 100066027552796) (lf 65424767508503) (lf 65424767508503)) (node (lf 9224371956933029675162) (lf 14765514844) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153058410180968632) (lf 16375513176) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 14698127515) (lf 864780749122306076) (lf 14698127515) (lf 14698127515)) (node (lf 16980091067) (lf 136351925076026) (lf 16980091067) (lf 16980091067)) (node (lf 1876131) (lf 9395961868) (lf 1876131) (lf 1876131)) (lf 1827007))) (node (node (node (lf 9739988966106397196292) (lf 3162411) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1335331) (lf 1080981569252753494) (lf 1335331) (lf 1335331)) (node (lf 14832771213) (lf 9298276025712291807322) (lf 14832771213) (lf 14832771213)) (node (lf 7584211047) (lf 103365502009386) (lf 7584211047) (lf 7584211047))) (node (node (lf 11745222795) (lf 3342675) (lf 11745222795) (lf 11745222795)) (node (lf 12617859236) (lf 8855446040869469945872) (lf 12617859236) (lf 12617859236)) (node (lf 8929206034056095482002) (lf 778288) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980549861) (lf 127555697705016) (lf 16980549861) (lf 16980549861))) (node (node (lf 3691175955) (lf 3441023) (lf 3691175955) (lf 3691175955)) (node (lf 66524816023607) (lf 8043744272225569259548) (lf 66524816023607) (lf 66524816023607)) (node (lf 16980353243) (lf 14966161496) (lf 16980353243) (lf 16980353243)) (lf 16846250171)) (node (node (lf 85837127663781805736280084) (lf 1116999921649516590) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1581121) (lf 123159664394326) (lf 1581121) (lf 1581121)) (node (lf 15638241445) (lf 81369766428692) (lf 15638241445) (lf 15638241445)) (lf 17249050817)))) (node (node (node (node (lf 1204357) (lf 3227913) (lf 1204357) (lf 1204357)) (node (lf 778273) (lf 15033172035) (lf 778273) (lf 778273)) (node (lf 1630279) (lf 8855401025763917086774) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 891802890870849572) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5033271307) (lf 3309875) (lf 5033271307) (lf 5033271307)) (node (lf 10847144912192639614982) (lf 83572547584016) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 131405532684431) (lf 122604942131212) (lf 131405532684431) (lf 131405532684431)) (node (lf 70926084186217) (lf 12616958000) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 82209907356971112272592904) (lf 3195235) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 35737416622097) (lf 102264782405656) (lf 35737416622097) (lf 35737416622097)) (node (lf 103366625961301253300994070) (lf 122607895248952) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 9150697582724241866934) (lf 8560226102284798001212) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 84626873552489231146975240) (lf 981891930814890000) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 67624059232307) (lf 8043618181331607306286) (lf 67624059232307) (lf 67624059232307)) (node (lf 1827031) (lf 7674692286165279014920) (lf 1827031) (lf 1827031)) (lf 9445872513900345000124))) (node (node (node (lf 2483134469) (lf 3195157) (lf 2483134469) (lf 2483134469)) (node (lf 1237135) (lf 963870386754863158) (lf 1237135) (lf 1237135)) (node (lf 14027382921) (lf 9150548936441364922432) (lf 14027382921) (lf 14027382921)) (node (lf 16175145189) (lf 8560226089090658467876) (lf 16175145189) (lf 16175145189))) (node (node (lf 15944059559941) (lf 3473729) (lf 15944059559941) (lf 15944059559941)) (node (lf 15637717129) (lf 9150368766067990708240) (lf 15637717129) (lf 15637717129)) (node (lf 15101206735) (lf 9932890132) (lf 15101206735) (lf 15101206735)) (node (lf 1990771) (lf 936859778536783920) (lf 1990771) (lf 1990771))) (node (node (lf 10134659219) (lf 3285391) (lf 10134659219) (lf 10134659219)) (node (lf 133603213598867) (lf 8265069170114444247064) (lf 133603213598867) (lf 133603213598867)) (node (lf 51133398278219) (lf 14966931530) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905775554793) (lf 115462680232016) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 828750302635262088) (lf 963859940656201752) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 9224227824150620029082) (lf 9298239972726016966702) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 843877) (lf 936825693676109836) (lf 843877) (lf 843877)) (lf 2105583))) (node (node (node (lf 10134560903) (lf 3178789) (lf 10134560903) (lf 10134560903)) (node (lf 6510092321) (lf 963883583041880142) (lf 6510092321) (lf 6510092321)) (node (lf 15772278987) (lf 9298167932724164952142) (lf 15772278987) (lf 15772278987)) (node (lf 16846250187) (lf 11140956198) (lf 16846250187) (lf 16846250187))) (node (node (lf 1286285) (lf 3440975) (lf 1286285) (lf 1286285)) (node (lf 12550758539) (lf 8265006115321614434320) (lf 12550758539) (lf 12550758539)) (node (lf 12470512451469747699730) (lf 122606687453222) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 9224480056519836713138) (lf 11946262578) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10268876947) (lf 3506553) (lf 10268876947) (lf 10268876947)) (node (lf 93696104730989123407855638) (lf 117658213859356) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725987057755) (lf 15570821224) (lf 68725987057755) (lf 68725987057755)) (node (lf 8389615707) (lf 134155988795496) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698111115) (lf 1008895937198424092) (lf 14698111115) (lf 14698111115)) (node (lf 139101174472861) (lf 119859653066816) (lf 139101174472861) (lf 139101174472861)) (node (lf 1990891) (lf 8560226075896518934540) (lf 1990891) (lf 1990891)) (lf 8658067569))) (node (node (node (lf 9731907719) (lf 3309867) (lf 9731907719) (lf 9731907719)) (node (lf 417827) (lf 1008926176385433690) (lf 417827) (lf 417827)) (node (lf 120960239353996) (lf 9298276037806919712880) (lf 120960239353996) (lf 120960239353996)) (node (lf 7449927727) (lf 120957688315946) (lf 7449927727) (lf 7449927727))) (node (node (lf 13892968591) (lf 3211609) (lf 13892968591) (lf 13892968591)) (node (lf 1433647) (lf 9298239956233342550032) (lf 1433647) (lf 1433647)) (node (lf 16443482261) (lf 122609505796144) (lf 16443482261) (lf 16443482261)) (node (lf 8121147495) (lf 8560226100085774745656) (lf 8121147495) (lf 8121147495))) (node (node (lf 12282175639) (lf 878285499884830736) (lf 12282175639) (lf 12282175639)) (node (lf 1405189058732695606) (lf 9150593952646429409308) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 16980386013) (lf 127550597431391) (lf 16980386013) (lf 16980386013)) (lf 68727732084845)) (node (node (lf 103914386186389) (lf 13087719478) (lf 103914386186389) (lf 103914386186389)) (node (lf 96718788228421268288176160) (lf 123159932829786) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7047274567) (lf 103364025614356) (lf 7047274567) (lf 7047274567)) (lf 17248952545)))) (node (node (node (node (lf 1204359) (lf 3178765) (lf 1204359) (lf 1204359)) (node (lf 188431) (lf 16107044931) (lf 188431) (lf 188431)) (node (lf 12027664488512300269574) (lf 9150666024534118629430) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13282196226605860044900) (lf 101166076067876) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 9597722763) (lf 3506487) (lf 9597722763) (lf 9597722763)) (node (lf 12282290311) (lf 8855121781696298680336) (lf 12282290311) (lf 12282290311)) (node (lf 8781650092566125265038) (lf 12818939916) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129722499121) (lf 1044938474622779440) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 82209907429036952849055752) (lf 3178857) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1369129474381430800) (lf 119856968712216) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 999917328870719638) (lf 12616982588) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 66528440164409) (lf 1044938474623008828) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 84628054252200188107194376) (lf 1080971122617221136) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 67623924949035) (lf 9297996778346138517550) (lf 67623924949035) (lf 67623924949035)) (node (lf 70925010280529) (lf 9127690248) (lf 70925010280529) (lf 70925010280529)) (lf 1056891))) (node (node (node (lf 11074084997) (lf 3424537) (lf 11074084997) (lf 11074084997)) (node (lf 1826959) (lf 1116999922186387510) (lf 1826959) (lf 1826959)) (node (lf 13960265864) (lf 9298239982621621616704) (lf 13960265864) (lf 13960265864)) (node (lf 16712081641) (lf 936839987327270950) (lf 16712081641) (lf 16712081641))) (node (node (lf 1206980094170578948) (lf 3162439) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 127554490237064) (lf 113259361976336) (lf 127554490237064) (lf 127554490237064)) (node (lf 16174948559) (lf 860285396368900132) (lf 16174948559) (lf 16174948559)) (node (lf 7986896947) (lf 114356457701424) (lf 7986896947) (lf 7986896947))) (node (node (lf 12013723795) (lf 3482023) (lf 12013723795) (lf 12013723795)) (node (lf 1089973376418857106) (lf 8855401009271242670104) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 50033349713947) (lf 14966980688) (lf 50033349713947) (lf 50033349713947)) (node (lf 141303956283577) (lf 13959528528) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 3959660571) (lf 1080953530968047640) (lf 3959660571) (lf 3959660571)) (node (lf 35738222026781) (lf 123157516910646) (lf 35738222026781) (lf 35738222026781)) (node (lf 942183) (lf 101164465455116) (lf 942183) (lf 942183)) (lf 2056431))) (node (node (node (lf 13355835527) (lf 3309861) (lf 13355835527) (lf 13355835527)) (node (lf 15100813469) (lf 1080977171206242382) (lf 15100813469) (lf 15100813469)) (node (lf 15772246155) (lf 8855419057754612645974) (lf 15772246155) (lf 15772246155)) (node (lf 68727060930667) (lf 828755793683021866) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5301739535) (lf 3178833) (lf 5301739535) (lf 5301739535)) (node (lf 129204361715851) (lf 8043708236831480463376) (lf 129204361715851) (lf 129204361715851)) (node (lf 16309215443) (lf 12819185706) (lf 16309215443) (lf 16309215443)) (node (lf 1675405039932162148) (lf 7748479288848530505784) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 10268876933) (lf 3375485) (lf 10268876933) (lf 10268876933)) (node (lf 135802102669479) (lf 136349911810076) (lf 135802102669479) (lf 135802102669479)) (node (lf 1567320846287716380) (lf 884831) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 8255135803) (lf 9003056057440805912656) (lf 8255135803) (lf 8255135803))) (node (node (lf 33537051025429) (lf 11677319203) (lf 33537051025429) (lf 33537051025429)) (node (lf 532543) (lf 138551351017536) (lf 532543) (lf 532543)) (node (lf 8929278100447367282850) (lf 1098955282677694476) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 8658034785))) (node (node (node (lf 9731907717) (lf 3440943) (lf 9731907717) (lf 9731907717)) (node (lf 1466531) (lf 1080987068958376032) (lf 1466531) (lf 1466531)) (node (lf 44535523139655) (lf 14965997631) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175194319) (lf 1044928579286925354) (lf 16175194319) (lf 16175194319))) (node (node (lf 26939175854093) (lf 3391835) (lf 26939175854093) (lf 26939175854093)) (node (lf 91276186993368266130636814) (lf 8264843990133075312664) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 16376283284) (lf 7248535600) (lf 16376283284) (lf 16376283284)) (node (lf 7986896951) (lf 101162318233656) (lf 7986896951) (lf 7986896951))) (node (node (lf 12282159239) (lf 9663963152) (lf 12282159239) (lf 12282159239)) (node (lf 106115288719513) (lf 102266258800686) (lf 106115288719513) (lf 106115288719513)) (node (lf 139103322218653) (lf 666607514862911496) (lf 139103322218653) (lf 139103322218653)) (lf 68727329366077)) (node (node (lf 103914386137229) (lf 12886237248) (lf 103914386137229) (lf 103914386137229)) (node (lf 869299194305118368) (lf 131956428636256) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7986798663) (lf 127553281785876) (lf 7986798663) (lf 7986798663)) (lf 3162371))))) (node (node (node (node (node (lf 548869) (lf 3260675) (lf 548869) (lf 548869)) (node (lf 8117414157133615939732) (lf 13825065027) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1597507) (lf 138555109113976) (lf 1597507) (lf 1597507)) (node (lf 15638257863) (lf 1044916484659019796) (lf 15638257863) (lf 15638257863))) (node (node (lf 10268844169) (lf 3211569) (lf 10268844169) (lf 10268844169)) (node (lf 1315106069256880132) (lf 1135030264486920288) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 100949364644899552838074382) (lf 12818907144) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040911023) (lf 846777889042399280) (lf 16040911023) (lf 16040911023))) (node (node (lf 26939175837705) (lf 3408225) (lf 26939175837705) (lf 26939175837705)) (node (lf 131403384971431) (lf 6862972505321892069400) (lf 131403384971431) (lf 131403384971431)) (node (lf 65426915254355) (lf 14966734898) (lf 65426915254355) (lf 65426915254355)) (node (lf 16712130775) (lf 111063291478076) (lf 16712130775) (lf 16712130775))) (node (node (lf 13745439023113) (lf 878301992559493136) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711688377) (lf 123156980039726) (lf 16711688377) (lf 16711688377)) (node (lf 1826911) (lf 9127198728) (lf 1826911) (lf 1826911)) (lf 114852675792889672658288700))) (node (node (node (lf 1597587) (lf 3326221) (lf 1597587) (lf 1597587)) (node (lf 1319055) (lf 16644595832) (lf 1319055) (lf 1319055)) (node (lf 13893165191) (lf 7896134310629814681664) (lf 13893165191) (lf 13893165191)) (node (lf 1621361844068098148) (lf 114360215797796) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 13624270987) (lf 3391803) (lf 13624270987) (lf 13624270987)) (node (lf 11208532105) (lf 8264843985735028801552) (lf 11208532105) (lf 11208532105)) (node (lf 62127843434513) (lf 1004423672578670604) (lf 62127843434513) (lf 62127843434513)) (node (lf 111225898279995991730552880) (lf 13959299120) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 936836693155233928) (lf 3342697) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 63225878470707) (lf 8855256894083166552088) (lf 63225878470707) (lf 63225878470707)) (node (lf 53332287348761) (lf 122608163848252) (lf 53332287348761) (lf 53332287348761)) (node (lf 66527500640313) (lf 120959567364166) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 101715631349909) (lf 10200834072) (lf 101715631349909) (lf 101715631349909)) (node (lf 94905178124558541550600218) (lf 8265105211006091182126) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 106390194929471083827036192) (lf 666609713886167052) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 1007711))) (node (node (node (lf 1105927) (lf 3490077) (lf 1105927) (lf 1105927)) (node (lf 4362346525) (lf 963875884313002048) (lf 4362346525) (lf 4362346525)) (node (lf 58829979639883) (lf 9298122896727891165262) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449976939) (lf 103365233573926) (lf 7449976939) (lf 7449976939))) (node (node (lf 1155211) (lf 3162443) (lf 1155211) (lf 1155211)) (node (lf 58827831894059) (lf 136349106503696) (lf 58827831894059) (lf 58827831894059)) (node (lf 16175079633) (lf 945860936114782244) (lf 16175079633) (lf 16175079633)) (node (lf 16443662547) (lf 120953527566384) (lf 16443662547) (lf 16443662547))) (node (node (lf 7748434236364146507923) (lf 3228021) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424767508531) (lf 9150666008041444212760) (lf 65424767508531) (lf 65424767508531)) (node (lf 120410684874907) (lf 1564760) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153058410315284664) (lf 14764703832) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10537361555) (lf 10940022812) (lf 10537361555) (lf 10537361555)) (node (lf 106115557187741) (lf 119859250413626) (lf 106115557187741) (lf 106115557187741)) (node (lf 1925349) (lf 111060070252556) (lf 1925349) (lf 1925349)) (lf 2023615))) (node (node (node (lf 1122313) (lf 3260711) (lf 1122313) (lf 1122313)) (node (lf 15100813457) (lf 981902379597906006) (lf 15100813457) (lf 15100813457)) (node (lf 14832771275) (lf 8855446081551400173658) (lf 14832771275) (lf 14832771275)) (node (lf 1639378441399517284) (lf 6936804527508742930474) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 9731956871) (lf 3162451) (lf 9731956871) (lf 9731956871)) (node (lf 12684976269) (lf 8265105194513416765456) (lf 12684976269) (lf 12684976269)) (node (lf 120410953375891) (lf 122608163455024) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104933028069) (lf 115461069619256) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1677910023) (lf 3359103) (lf 1677910023) (lf 1677910023)) (node (lf 9076653868811560468630) (lf 7896134290838605381660) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810651) (lf 122608834773062) (lf 1810651) (lf 1810651)) (lf 16846315739)) (node (node (lf 51131384569869) (lf 878307492130979886) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564859) (lf 136353267253326) (lf 1564859) (lf 1564859)) (node (lf 7315693605) (lf 846758097833033748) (lf 7315693605) (lf 7315693605)) (lf 17249050873)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 270359) (lf 14631329882) (lf 270359) (lf 270359)) (node (lf 1630403) (lf 7896134305132256542774) (lf 1630403) (lf 1630403)) (node (lf 16577781959) (lf 93469494558756) (lf 16577781959) (lf 16577781959))) (node (node (lf 1006739467) (lf 3195187) (lf 1006739467) (lf 1006739467)) (node (lf 10846928735012479320070) (lf 1135043458626453624) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 131405532717255) (lf 1004384090159480844) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129856946281) (lf 990893079265738800) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 44533509398537) (lf 3514795) (lf 44533509398537) (lf 44533509398537)) (node (lf 1071961176664260750) (lf 8855220865286147522584) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 65426781003847) (lf 12819300408) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577781975) (lf 12617351228) (lf 16577781975) (lf 16577781975))) (node (node (lf 48929945329673) (lf 927831143100301328) (lf 48929945329673) (lf 48929945329673)) (node (lf 1531963) (lf 6863008546213539004462) (lf 1531963) (lf 1531963)) (node (lf 778319) (lf 101164197019656) (lf 778319) (lf 778319)) (lf 139104664395965))) (node (node (node (lf 1409359877) (lf 3490065) (lf 1409359877) (lf 1409359877)) (node (lf 1269903) (lf 16913031292) (lf 1269903) (lf 1269903)) (node (lf 127008023044231) (lf 8043744292016778559552) (lf 127008023044231) (lf 127008023044231)) (node (lf 16712016103) (lf 127554355527716) (lf 16712016103) (lf 16712016103))) (node (node (lf 7453250302387237781643) (lf 3375425) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15637733513) (lf 6715398548333900709904) (lf 15637733513) (lf 15637733513)) (node (lf 1513271052884099088) (lf 122605479002132) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 140753663541456) (lf 15570108464) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 5570207763) (lf 3260781) (lf 5570207763) (lf 5570207763)) (node (lf 102816619585683) (lf 9150449835259330035736) (lf 102816619585683) (lf 102816619585683)) (node (lf 1549291054346977304) (lf 14966898758) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 113643491687329514818043960) (lf 13556711498) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 828750302635278484) (lf 878301993096364056) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 138001260109979) (lf 8855446057362144362542) (lf 138001260109979) (lf 138001260109979)) (node (lf 1153045214564941984) (lf 828739301008605196) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 115457138689183988937637950))) (node (node (node (lf 2617434119) (lf 3473695) (lf 2617434119) (lf 2617434119)) (node (lf 6509830169) (lf 1116998271643877440) (lf 6509830169) (lf 6509830169)) (node (lf 12175328513094792527882) (lf 9298140911126400680014) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7181262891) (lf 11140792358) (lf 7181262891) (lf 7181262891))) (node (node (lf 10537246853) (lf 3342667) (lf 10537246853) (lf 10537246853)) (node (lf 12550791339) (lf 8855274904083629555728) (lf 12550791339) (lf 12550791339)) (node (lf 1728595) (lf 14966636582) (lf 1728595) (lf 1728595)) (node (lf 16846315731) (lf 114361155321906) (lf 16846315731) (lf 16846315731))) (node (node (lf 1243006692703223812) (lf 3375481) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 30239992635415) (lf 102265050841116) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956933029609626) (lf 14764728412) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056315) (lf 127558113624156) (lf 2056315) (lf 2056315))) (node (node (lf 12550627475) (lf 927831143905607708) (lf 12550627475) (lf 12550627475)) (node (lf 139100906021021) (lf 138550948364346) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925351) (lf 127552744914956) (lf 1925351) (lf 1925351)) (lf 9445859000902036996286))) (node (node (node (lf 1188959098322862084) (lf 3195179) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 303139) (lf 1117010366271782998) (lf 303139) (lf 303139)) (node (lf 14765654218) (lf 9150666047623862812768) (lf 14765654218) (lf 14765654218)) (node (lf 7584211023) (lf 111062083518506) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892706443) (lf 3359063) (lf 13892706443) (lf 13892706443)) (node (lf 11409850508) (lf 9150593946049359642640) (lf 11409850508) (lf 11409850508)) (node (lf 16443482323) (lf 1826864) (lf 16443482323) (lf 16443482323)) (node (lf 1135043461982863588) (lf 12348915768) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5838921751) (lf 3473791) (lf 5838921751) (lf 5838921751)) (node (lf 66524279136281) (lf 8855419025868775440412) (lf 66524279136281) (lf 66524279136281)) (node (lf 14832853149) (lf 134155384815704) (lf 14832853149) (lf 14832853149)) (lf 16846119099)) (node (node (lf 85837127663781805736280076) (lf 12214255651) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 35738222010417) (lf 131955757547606) (lf 35738222010417) (lf 35738222010417)) (node (lf 16443547813) (lf 990873288056373268) (lf 16443547813) (lf 16443547813)) (lf 17249018097)))) (node (node (node (node (lf 1335429) (lf 3260681) (lf 1335429) (lf 1335429)) (node (lf 221207) (lf 15033983072) (lf 221207) (lf 221207)) (node (lf 56630687948871) (lf 8265123229802647207990) (lf 56630687948871) (lf 56630687948871)) (node (lf 1908841) (lf 945846087204601892) (lf 1908841) (lf 1908841))) (node (node (lf 2885804043) (lf 3326259) (lf 2885804043) (lf 2885804043)) (node (lf 12282355879) (lf 7084234350616960499728) (lf 12282355879) (lf 12282355879)) (node (lf 8781650092566125297862) (lf 1004400582834143244) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129722695761) (lf 936852081955274800) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 82209907429028706310520840) (lf 3228003) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 62126769446959) (lf 105563317338136) (lf 62126769446959) (lf 62126769446959)) (node (lf 103367511432038939215151126) (lf 1004423675531460664) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2039929) (lf 936852083834486844) (lf 2039929) (lf 2039929))) (node (node (lf 84628054252200188107210772) (lf 1008895936393117712) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 33539064422427) (lf 8264979110216524578862) (lf 33539064422427) (lf 33539064422427)) (node (lf 1827023) (lf 114358336749576) (lf 1827023) (lf 1827023)) (lf 1153060609606779068))) (node (node (node (lf 2483200005) (lf 3277077) (lf 2483200005) (lf 2483200005)) (node (lf 1564823) (lf 1008913531129298998) (lf 1564823) (lf 1564823)) (node (lf 15637995657) (lf 8855446067257749012544) (lf 15637995657) (lf 15637995657)) (node (lf 16712016101) (lf 93469628776486) (lf 16712016101) (lf 16712016101))) (node (node (lf 9887580933094851559428) (lf 3506497) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 15637880969) (lf 100065222246416) (lf 15637880969) (lf 15637880969)) (node (lf 16174948559) (lf 14966489108) (lf 16174948559) (lf 16174948559)) (node (lf 7986913395) (lf 990902974870536240) (lf 7986913395) (lf 7986913395))) (node (node (lf 10403094675) (lf 3375473) (lf 10403094675) (lf 10403094675)) (node (lf 837769598262853778) (lf 8855364980474223640600) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 67626206978123) (lf 13959299135) (lf 67626206978123) (lf 67626206978123)) (node (lf 136905775554745) (lf 13959364688) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1269787) (lf 963877532842246168) (lf 1269787) (lf 1269787)) (node (lf 9224227824150619963546) (lf 102266795671606) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 876645) (lf 990868890009862156) (lf 876645) (lf 876645)) (lf 2105567))) (node (node (node (lf 11208302727) (lf 3195173) (lf 11208302727) (lf 11208302727)) (node (lf 10805813401) (lf 981897979403911246) (lf 10805813401) (lf 10805813401)) (node (lf 13893197963) (lf 9150666037728258162766) (lf 13893197963) (lf 13893197963)) (node (lf 16846250155) (lf 8560226090190170095654) (lf 16846250155) (lf 16846250155))) (node (node (lf 1171471) (lf 3457359) (lf 1171471) (lf 1171471)) (node (lf 15772115115) (lf 8855301925681393827856) (lf 15772115115) (lf 15772115115)) (node (lf 12470512453668770955282) (lf 122606955397162) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 2007157) (lf 8560226096787239862322) (lf 2007157) (lf 2007157))) (node (node (lf 10537312403) (lf 3539321) (lf 10537312403) (lf 10537312403)) (node (lf 93696104730989123407757334) (lf 119857237147676) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555816989) (lf 15570108511) (lf 53332555816989) (lf 53332555816989)) (node (lf 8389615675) (lf 16375513196) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698373275) (lf 1008913529384468508) (lf 14698373275) (lf 14698373275)) (node (lf 16980091037) (lf 123158187999296) (lf 16980091037) (lf 16980091037)) (node (lf 1925315) (lf 936825695555420172) (lf 1925315) (lf 1925315)) (lf 8658067553))) (node (node (node (lf 10268778631) (lf 3326251) (lf 10268778631) (lf 10268778631)) (node (lf 1351843) (lf 1080983768276009050) (lf 1351843) (lf 1351843)) (node (lf 14765605004) (lf 1826879) (lf 14765605004) (lf 14765605004)) (node (lf 7449731119) (lf 127554758180906) (lf 7449731119) (lf 7449731119))) (node (node (lf 7600842263877932630150) (lf 3277145) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 26941189349415) (lf 85772107743256) (lf 26941189349415) (lf 26941189349415)) (node (lf 16376365266) (lf 122609640030256) (lf 16376365266) (lf 16376365266)) (node (lf 8121147479) (lf 936849884811231288) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429659287) (lf 734172510832263184) (lf 14429659287) (lf 14429659287)) (node (lf 1405189058262908952) (lf 9298239962830412316700) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 15101304989) (lf 134155384815724) (lf 15101304989) (lf 15101304989)) (lf 68727732019293)) (node (node (lf 103914386186381) (lf 12483584058) (lf 103914386186381) (lf 103914386186381)) (node (lf 96718788228421268019740704) (lf 131956025983066) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7047274535) (lf 846758099712180244) (lf 7047274535) (lf 7047274535)) (lf 17248952513)))) (node (node (node (node (lf 1335431) (lf 3195149) (lf 1335431) (lf 1335431)) (node (lf 778255) (lf 16107724912) (lf 778255) (lf 778255)) (node (lf 12027736546106338197510) (lf 9150449853951027707962) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13282196226605860044900) (lf 7453313358275015016484) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 10403029131) (lf 3522871) (lf 10403029131) (lf 10403029131)) (node (lf 15503646887) (lf 9150269686876188377104) (lf 15503646887) (lf 15503646887)) (node (lf 8781650092016033906830) (lf 9396019212) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129454063665) (lf 103361341259824) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 720655664502898824) (lf 3211625) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1369155863667154990) (lf 123155503644696) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1108007568553951382) (lf 12819333180) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 66528306077785) (lf 103361341489212) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 84122774184073) (lf 1116999919636250640) (lf 84122774184073) (lf 84122774184073)) (node (lf 67623924949019) (lf 7896071250339426730030) (lf 67623924949019) (lf 67623924949019)) (node (lf 106390194929471084095537232) (lf 936823495189987336) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 1056887))) (node (node (node (lf 10000375941) (lf 3490073) (lf 10000375941) (lf 10000375941)) (node (lf 8191210140627507527822) (lf 927843788759089210) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 127557309087880) (lf 8043744299713359953998) (lf 127557309087880) (lf 127557309087880)) (node (lf 16712081641) (lf 990883183661023270) (lf 16712081641) (lf 16712081641))) (node (node (lf 1206980094371930116) (lf 3211591) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 1044936279761125512) (lf 117657408552976) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 123709085573265) (lf 860288694903832612) (lf 123709085573265) (lf 123709085573265)) (node (lf 8255332403) (lf 990907372917112880) (lf 8255332403) (lf 8255332403))) (node (node (lf 14161207443) (lf 3506545) (lf 14161207443) (lf 14161207443)) (node (lf 8929061901273685835922) (lf 8265123213309972791320) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 67626072629275) (lf 14094426194) (lf 67626072629275) (lf 67626072629275)) (node (lf 136905641238713) (lf 134154378182736) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 6107144219) (lf 1080971123154092056) (lf 6107144219) (lf 6107144219)) (node (lf 68723839311931) (lf 131953610063926) (lf 68723839311931) (lf 68723839311931)) (node (lf 942187) (lf 7674674273965792755724) (lf 942187) (lf 942187)) (lf 2056415))) (node (node (node (lf 11208417415) (lf 3326245) (lf 11208417415) (lf 11208417415)) (node (lf 10805780625) (lf 1117005968225271886) (lf 10805780625) (lf 10805780625)) (node (lf 129207314800843) (lf 9150566962934502342742) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727060930661) (lf 11408900138) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 3154239499) (lf 3211601) (lf 3154239499) (lf 3154239499)) (node (lf 129205167022219) (lf 8265069165716397735952) (lf 129205167022219) (lf 129205167022219)) (node (lf 14430134419) (lf 14966669354) (lf 14430134419) (lf 14430134419)) (node (lf 1675407238955417700) (lf 846777890921480248) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 10537312389) (lf 3391869) (lf 10537312389) (lf 10537312389)) (node (lf 7010591510958326464662) (lf 138548935098396) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101305051) (lf 1826924) (lf 15101305051) (lf 15101305051)) (node (lf 16980599027) (lf 120953527566424) (lf 16980599027) (lf 16980599027))) (node (node (lf 51129237069837) (lf 11678277678) (lf 51129237069837) (lf 51129237069837)) (node (lf 516155) (lf 117661569302606) (lf 516155) (lf 516155)) (node (lf 7315726437) (lf 1044912086612508684) (lf 7315726437) (lf 7315726437)) (lf 8658034753))) (node (node (node (lf 10268778629) (lf 3457327) (lf 10268778629) (lf 10268778629)) (node (lf 1351717) (lf 1117015860944044067) (lf 1351717) (lf 1351717)) (node (lf 61028197556295) (lf 860268901815189512) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194287) (lf 828760191729549360) (lf 16175194287) (lf 16175194287))) (node (node (lf 44531361898509) (lf 3490139) (lf 44531361898509) (lf 44531361898509)) (node (lf 91277957943850287122169894) (lf 8855139800492854706200) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 134155184259220) (lf 14966161456) (lf 134155184259220) (lf 134155184259220)) (node (lf 7986798647) (lf 1044936275868319800) (lf 7986798647) (lf 7986798647))) (node (node (lf 14429642887) (lf 10939924496) (lf 14429642887) (lf 14429642887)) (node (lf 136902151184567) (lf 105564793733166) (lf 136902151184567) (lf 136902151184567)) (node (lf 2072797) (lf 7674512142180183867400) (lf 2072797) (lf 2072797)) (lf 68727329235005)) (node (node (lf 121506572181645) (lf 12885450816) (lf 121506572181645) (lf 121506572181645)) (node (lf 1153027620231151800) (lf 136354475212896) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986798631) (lf 9932996628) (lf 7986798631) (lf 7986798631)) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p33709 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23ca44dc9531135425e3b78bf8a12b19fc3555093859e0ec2848c1cb0405423e12d8402a11b0984201508b80c6184c218508981e203b401450878b121f942d150858aea16ba6f7cdef1d3607846db49e783a6279a841c17720dd42060de81eca0ff092448881ed109322ec424506d84aa41b283ec7650765169e2c485a68cf719ec33c85dca0f70fa40ba835ea0f324244a8c95312a141de3d987bb0f2141d620984fca0e707240618202a0e31fa43c9506f8b2a1c3c2148520a0db16243f285a31ff60fd2835c4110cb217721dac3e7076941a613185aea0cf193404985c30596246c43bc8ad10ed418e8318257045a081a308c6110c1a1f3a832c2cf07650cae13a832aa0c7095c0d54ba386322e8a830c76507693eae49288199206206243ccfab10f1417e06d8302a0bb17fc35e83510b860a54407891aa0b709641e7858520ad0ede1f383b6a0b30f9c3b283b6a0af072c104431187d60c4282ac3e504b60ff2829c30d20a31a1c34185dc8a63141429845b384e6024c16644cd899a1fd42d94daf88863dc422044058ff210126c1c277054a0d8c1514d799f4e2072084cd791b0604246d74d798216043c6bc4de59bca360c0c78e8ca09f413c8288bb906e22f02828c36b06de2f6a827cb2316260db458b504d80860582825c7bb0f621d2a824c7d50f0d411e0bb851e9f3f102c3278f9f20814116111822d0359410e1f386c50d920eca820c27301360b3281fc6c709f140f6111822d0365245e2f786ee9073240c41c48718fda1e5a416c4a904a61f842c4867107c6036c1c78905121625a449e884b10f2259c416893b20720c0c08c811b0d4a1a9c16285f70096024c016864d0bbe0b3443a887112062534405891710ca003c2e1829502da1bf411087af036e1d3c1db503b8ff209a420150398ce20f8c18c80db060140de074812487ab0f5481ac7ed080540ce3ec83f2a06316243f084a90b4940be1328402a05b36cc815c2e91d293e962f28fa4a053402c3f387cea04f103c2cb85950861408e3fc9022a04b1ce43a087ce911b026c165412992b22232091c129044e048a811c59104d216ca090c0eb024106d679e85e51e7d06c60d88225036940860a284ec86ab0f841aa501f805a37227fbc3dd1fed4076207805d01ea10c280dc0291f020ccc1b150198b2a3e0c01481c7047d405e457901592d221e20f5c5890b4a07ac809c90710872584421501182ee06ca807c52b1f6140363538fab11a1402e3b0875f0bb94026328868aa00f0f943f9837f080940161f28404a00709940945001837e150a3cdc59701ea1e6a24dc40f0622126c03184309fff1d9c270854c9ffb162412a8ff70b4a3fee45b890d921e24327fcc3d30f253fde12a83f69feb05d4130837d03653fce3ae81c507493fc637487949fdf1b4c0a2833a841b03a4132811e8417082c111820c9fbb170c7ee86669fdb180402884209fd70a140378fe990ae204e4ad88128e9b19fc35747498e9a1ecc3a44fe7925a21627f2c46908853f8e477896910753f8642e82849fbf170c7eec92912b2244a7edc6990cc53f663bd86de850f09bc01a82869faf1a5c7eac64b0cc53f4e32686629fa317dc7e7c6990c4124b64a6892c9f9b1df436f4fcb8e2606041b14fc9820e02e2463c8c712b221520cfc1a5033e08fa7e3c6d10ede0cf27e2c12f02a13f0e38981810a3d3f0612482210b46212c4b489049f7f05447dec85b106f24d441b4fbb817a231c4ac881c9f731cd439d87ce9f6f20fc4878954896f12dc33e86ae9f6b089c11283110f860d927d9c67f06213ec61f081690df20d5c398889912d2253a7d7c7630a9919a62c885b28ccb19a42db86648d673e8c11f81a102c11ab635687b50d653ea632586669f4704dc09a823e911f188c430cfa910c1001e08080db02060374003888e8f371a2424d430f87d60c3a3ccc7990f621e6a003c0071f453db613e8f6c90d7165c24d480f901e21aa7cbc8691187240c461488f8202223a436cf9710d93eb63d786a712ce3eae4b48936917b256446347ff8ffe22f2002c005000217dc1494fa992b224727d3c95910d93e8645f88c8919b19347d0480d800a000c32682ca800f001c00280031d4e0b947588e5f0c9a0b2c43a880d119a11a42278ea49f4b1df433348e98c9a192c7374809901223a248fc6231007200c48f48939012224a45fc803117d223e0168db290c7218c4ad888e9f4700c47094fa19252199a7cfc44f1f3b3e4c43a4f9b805a36a27ccc8c71f2f25644944f9592b6218a185c3eb06153e4e40688cc9f23218c4ad886e9f1f1f6c3964f8d92b22182450c86112b22282448c8911f1725344384f898bee188a7c3c90b1f0b24f44164f8382f605fc0144f8182fa05e40144f7f82e605c4014440387ca100a7bec763039a15327bdc0db062a046a7bcc593096e114c24d43f587ba0fd27bbc13906753dd603a807d00513dce3dc87b505a20c3a7b8c4b308613dbe34f869d1dfd3db609c86c906753c86112822d04113a7e113822f04110a161378284949b09e42e883310545279e3dc87b105aa0eda4cec7b90f62072c1da498d933a29344c6831913cd26767b689eb062a267274ece9f0d3a1a5c74e4e9f9d3e1a7c7904f6d862e0c6c4bd4f6b80b6017c11f4ab5862e0c6c55a4f69854a0bca7b3c38102ea06c27b2c25507e5) (ReplayFast.packedGroup 6 0x452625091478112048a8a2c1c50eba0e9a884c5530aae2fe43b19145220244228a2c55322871b943c851418b0213da89fc1c50a85417e222845320be2fe289ec227046a06b289dc17506c9432e86585a4a27305ac0cd457d84ba15f42d851378af216c289ac301171544ce3378482a26313142598ac7220f2f9c3379106a25f06fc2ac912d8eaa150a895c4530a9d44a62f390a9224f3f9c33350ff849243fa892c25702b60812891c4530f35448649f86a6a23f114c88ec1d70ede153a88dc42309314466211849d0f86148288bc0cd0249445612391138fc60fd2888c4c50249443e41788b6a21b03a4187510b8fca0fd2884c67b098611bc35484590c521772883c0dd07760f4c5ed83f5116e20bc46c8119090644160589103888a11da880c6ed0f2143fe81890fda02607ba87dc4a50952300c25b8be6a1f3169487bc90d110143d63f283f521e73fec2d250f181ba120a877c93b0d4d43b60668478a1d72fe4874c7630a9d439e8328118a1cb22e44a050e3a1ba169a870c83f116d437e2d290dd921a24fa86dc8d110514366344830ea1af19dc18150d5920e210c48288a507760f145e681bd0eae0e9c0f782c501620bba869c4c7180542c685886a6a1a31d542a050cf82b61402866c2350365432e3c490c99292241a863d031218b3e1c08d440587ca1012832c0dd17cd3de633e8f7920ca21aa43bc87710a5430e0aa81aea18305ac0cb50bf922a241285ec1cd17f142ee405890480ab014c02a823ea173055c01450b7801e214285ac221123542ce08c86a5216320c44a050af8aa61402849c257214142160628028a0cf108c290506597f2111482fc75512a5417606e811aa0a71f5c819c55b0b45406e2618c02a01f19fc1865001898219a27fec8ab12213fc60a286d306793fae41e819a9fb31e1c2f28788905b0f9c416449b87d6126a7e0c27320cd3ed61f4901a9f6316247e04f9f84e241727bdc3eb20a507ae12481ea9ee300c47f54f6586de3ec24b9c5e51fb125c61ee8ffc92df0dbc807496d87ce424a4b4c5912109258604d8f9e92bf0f8c82f495b87d641924acc3dd20652236327888c92a7162c800494d84523ed249ec7e71fe1243e2f18284850309bc14043f787ba0fda180c3e306010b2613982c8859b09cc16642cb84e60b2a481c2511ef516962c485a48837102420d4421881210821abc3e106ad0a561388294852309c4148429384e20a4a147c271051d0c0e1f1830285fb0f8c17e444f8816113a1d1c3df07450bfe1f182fe850709bc141432d84ea0cb247fc3dd1ec90fce1ee83f29177103c7b844d5881a135220ec4090839107e204841e89b3103426c44d3881a134a2a1c58b0a85120e2c78482909b22ec42648b9917622e2455c8bb1155227e45d889e910722ec4414831917620c2110c90f0441211e487884691b3243c46c48ad921e23fa417c90f105d20fe487883e911722b4445485f915a217a413c8ad104d206e456881a912f22b444b400f9206003a47cc90311f1238e48188e2904b240c41248eb920623aa49dc93d1275235e49e88d690ff24f443f48f192a623c24a4c96112bd23f64b088fc914f2584453491592d22452405c969101523ee4b488fa91df25a447748d192d22342452c969114922664b48898926b24d44a448f7926a23da451c935114523864a688e0911325344444821929a208247ac95b11e9237e4ad88de910f256c443491392b2244a3fec9590ff9239e4ac88e68f5f25bc3d7496b92e61eba4b3c96b0f5d246e4b887ae923325b43d7491592ce1eba2e1c9150b85244e48985c290a7246c2e148519232170a110c8510441213e4278220909b214c110484b909a0882405c84b0441003e405800e900f201c0074805900a003a400c801001d1ff63fe800ea15b1194855c48908f10ea61ef83a887430f7c1d043a587be0e921d3c3df074d15062c585408a2f163428b45158b1a145228cc58d0a31121e2c78486890b163c242444d88161132228c40b08a1112e205844a89af103426b45a38b12168a2cfc5890b3d16862c485a0a10f0954843507d87ce41f27d7c5931f5d13362c884cc880b09a420250478b2a411a835c27b20d541861f39060a0b7032c82d503184a640c27fbc7e51fed41063279040a06f099481b50218da64082854c5e7050d3f1e13e8fc69fe70f7c7f94fed88123fb27ffc5931ffd3ece1f58fb29efb15c47be430d87d60c32189c3eb0625127e2cb849e8a93164c2a44465882211927bbc27d1eed12662cb8498892f165c24b449d8b2e12721b0c3e906c10d961f4836486cf0fa41b343b987ce0ee21d9c3e707650ec61f383b0854709e4151433784fa0cda19dc27d067513b620984ec8a47165429145218b2a148228fc5950a3d0d7e1f4835e86c70fa41b14f7381da3dca19fc27d067d0ce613e8338867b09f419e42e184f60b82218c40f0861146e2ca851a8a3b165428e43ff87ca0ffa200c3e508010ff61f283fc8b5f16442d74f798cfa3de22a8c5930aa115362c9854c8a97164c2a5454f8b26153a2d6c5910b5916ae2c885aa8b6316442d8508b881e422a1eac25b07a93f0e2ca8fc29fdf09f47f74fcb87d23f2a834c5910ae641a2853c5eb0ddd42960cb90a3921220f64a9883ca143056c0d6509f898a048a84ec4c30e99426e2e886eea133250c36e48f3921e)) (q (ReplayFast.packedGroup 6 0x468e058919fa3462f6c3f080db00ea468481885a70aa63c848cf8881202a20bc457811b1fee019c1b481931646095c0d951a780ea154c79090bd0aaa088c12b8bf91646149c5f891a589b615343dd851ea34703541ea8c0704b601d485e91a1206142f603a85530aaa42f410451a1920a40548cfd039058a0bc28cec0db0ce242ca8cdc1bd077a07ba8ccc3c30fb20fd280dc7eb2035465e122918b0ceb0f0433a519585a617728c9c76f076d464606d83150231462e2ad87d70b4928865108b5ca1d71fb48465065859e1ec43da83b7045e454a510c4c11441406e2bc879694432ffc563901b17b6425460384c31441289603a85530aae1e5c3b18bf894432ffc563824500ea28945108c03063641941de8bcd21d62e2c06d882d2062079c2ab811917f220a40eb901520b246161629038a1d71d94167905905e208bc23691530f6a1e5a832cac718060c6c5ff87e5048a40dc8898553116e236488180b10966419284ac7e5048a01d45128a210786156c81b90f50b4a300c18a867517162f3433f82cf22a60c34176822f05520edc3d89094a03701d48c2822304c22c8c8c58c070fda0ffc1bd901b178205a41f080750afe12cc5f390eb037e06f45fc8bcd1f5e3fbc83050eb81ba19bc2c48245109e202c46b8905090640c4222855721d5462e8c28227044609142ad87d70b4a406c48288a5202a01d45128a21231646441e08bcd105a463c5c5482d863220b28c8c55b00ea3a6c18c8b8b23122f348c7c2cf231b454c3de83b6a313156c0de90ff016246228c5c07508da46241e08bcd05e20b3c16290391715462603a82f1058a40e45c582cf179a06f48c3c757074d46162c4824500ea100c1fe87b10fee1fb41c2837b1806301c5918bc10ab60f840b49031120a23442598be70cde03744058483036e06fc0de844517f22f342a88fef076945fe1fa878902b325244584075a2fe453403a415382b2054c0145183852e0d9411a8fb2a3031fa425b5065a0ca455a8bfc4c300e945f62a78bf8a2f71fac260857ca2f31fe48b251778af60974090c7f90b5d01d609084c100e945d605e86231006207a03ac07522e715ec8a1c25d0b5904866018bff0242450a895c1cd2255048603a84a10952128c5638be704b2032c0448120a287450c03a916f819613148a350e3a1c61a928a1cc0317fe01d41dd8ac704a6450c5ed90370636154c88988b711b2035423c9103958e300c2598be70cde03748818482a08f136c823514387a201d2884c4b32245441e2d390a3033543ee068815f04094276401892a9d8f111424146358fd615e42d544c7a02a20a203ac4c7158e3b1c03a83cd0c6919e611a81aa8c6b1fa426580cd0d5a1abc3a681230cf20ad417782e1015a15fc23a44c780ea3b1c84e8bff0fd2289c5118579098e1ab435786350f7a450c33d509d9d8e01d43f490fb1d8e01d43f483d317b6441c18a909d1715441e76383d317b601d43f48b5d048e0eec5138a23221243d203ad10700ea2ffc76387eb04ce45bc89b5171a1c2066a8b5c369209e0a5c185831105a21f0c03ecf8106c901d6883914b220e300c76383cd179a0f4c5ae8a27144645ac2a9855717f203348b7812308ea01d403e845b005207442718faea2df1314883516d81c612128b5cbdb0fc606f412383bb0b4a43d4482890712220c5c452884311722e2c0f788ff01d202c41b48085209e0a5c1858311058a1f0c1d0832506c1441e763910722631fac2bc84c10b55441e1dd8c0316ba3b1c1e98bdb158e0c6c3f1824717fe12a481b85530aae2fe4898846f08a6441a898cec717fe2b1c60184a9226145a63b78550a2cf1904358516584c20e1480251639f020d7a763cec72293300c86ac4c32299400e38086ff82de146233ac757037a0f7c2ad87d7049216244828907114a210c4a483a7074a07b40f787890f0e3f64049864d0d7604b433189291f4e04a448982cb06561bfc33a89149d8f2d746038ec717fe156c12483bb20062f6c1ec9037158e03348a483bb17b640dc56387d70b4a43d4488831711722e2c4ac82cf01d20c2c14b904f010b021484cc25f023d40de254831b21e9400e2ad87d7049216241e28bcd07be06f43ab916321322b1c13280cd222e40dc801914901ae08d45c580850b4a19c4591890521aa245440582b1054e1bc40b48365178142661e28bcd0eae06f41ef855b0fae09242c483bb144a288484c9030a2c71d5c0de83df0ab61f5c12485890776289451084a10b4a42664828907114a210c4a483a7074a07b43c490491fb2193435d812d22be42628b0c17506c5457e094891306561bfc3368914a2bb1bfc1954ec79d8e300c89ac4c722993b1e6038ec716ba0eec8ad8bdb07b24574563831b222a22dc46c857309823aec2ac8bf90ede075c89a854f17ce1114878c66f21e1457613384c9019a049406b80e901d62e2c5f38671062e445445b88d9090615cc2228474a2b713048115159862a036c8abc3f5221e04628aac769039e0cd41dc5153859e0c3a8a8cfef07713b1e7638c0309424532763d14b158e129c5f38c0716ba12841dd914f0f621ed43fc8bdb07b20c6c1c79115116e22bc45690150ae644d45fc85591d8d44d622981d70a9d3b1e5f384a120be3b1c75b886b0f361a444b080d72269453e2b985aaa29b1904356514b819a4522424c84912c9) (ReplayFast.packedGroup 6 0x466445b88ad121a0f742be84a100ea162425484a50ab6421c6018be71ef219f482f80d7092e108c5f8850917f2159c8df4509915a06fc3aa82210a121502319c075235615f4250863300ea40bc601826509462f9c07591168c672d7456386331646301a319cdd318061fdc3148bff04d23a5a314c57d094201d45138a23094a2f9c33e86a90c5218cc805857f0f2d2c8e6e98c03048a15f42508e97044e09a41308bff164612943eb855b17ce19f47bc849d11f6108c4828bf10a4e168a74bcdd318061fdc03a84029ba715f425084a920462ffa6e0c25521e9288616a91c28afb15f4066857d1442451a6dac57317fd365612b8208978323f44834b8b87ea07bc512c847116d1d3606e81188afb28945ed8ac70e9a15f406a8a210636300c18a8b8b1ba6301c03a8a2714463ecc5e683bf1b82041c6ca82f3056a1ab22bec0d517b628845e08bff1b6a1fac2be4db584ba288403a8e97180e0efc5e6857b20ad2f0651080751d2e2f6c5138a2317822e2c7d98bcd077e36d46034deb888a1e6a6daca210b0a11e25e0cbdb0fca28846da91ad00ea036c8d18c0317821fa435782f10cd61ef416287970602154c87c4bc1944201d474b8c071d7a1e0475d474d944a2f6c5638b5d17820c6c18a8c03171628846e98c07212a2ffc3fa874c9ba71fa43a64bc196ba28945ed8ac7235a288403a8e9707860ef46038bcd178202c46e98b8b059e398482c822f03ae074c1878bf90cd619fc3418689180611945f387e31d6a03742239041023242cc7d3882f125224fc33385df0d4d374e5638b5d144a2f6c03a8a211d2e0f0c60383bd179a2f040588765235a46447c2890b1ba6406c5ff4dd380ea288474b83bd179a0f0c60387e50b4a154c2ab81e517f237ac0eb8faf09e61e625e0c07514423a5c5ae8db503ce3c4a512cac7144a01d412d919f18060f5482a836920762ffc8d6907106f60e145e08b2307c205a406a8c070b1201d485e90311212241441e90e7144216046e950e781fa041c4058195036e0524101507180ea096c1ea903b17fe035460390bd14423aee2c08eba944b2b1c5ae8a2500ea300c3fb840304c22c8c115822307fe40ec5ff8589235a28848388909120a226c873874d1715439e46883690fee0f9403a83e301b60dec5e08169101606fc0de8bf9179a1dbc1da83251fde0d542a886f10f5211143e784830cfa2f9a838ca2100ea289c511918b180e1ab435787bd20e217ac372867a944b28945634f138afe3aea512cb5d21ce461c058807520762ffc512807523422e2c8328bcd20762ffc8d68a212062471c7895065a0ca0b3c2018223044e46328c4c7bd22a53c4e8188905144201d478990ff231206dc0df81bd23262fe28c3c07520762ffc512807523422e2c8e48bcd20762ffc8d68a212062461c8e3c905239623ec06e91c717cd472683291c9239b089c20151cb80ea40ec5ff858907be06f41e0880b180e43ac3f68b2307fe05a41bd8bc0a393419416783ff05d60a94185518780ea40ec5ff9031120a46845c58a211b823c4c0838d9523120bac8c382b1044e0ff28c4c8a5202a0b141678bcd037a46241d38c070eba15b45fc50e796ba46845c5807520762ffc8e491a1171601d481d8bff21ce28962ad8a24a1cf02c48d68a2120623aec485846b1f0a1e6c87351c980ea288474b8b5d1b6a079c818890511a223ec8e38be70cde0374241844508e5471e3cd868901ea1114229915317f22f343ae8952a34301d481d8bff235a288406d8319234202c408c8f85121640c48c58a25980e1fb451251a186323a5c6da91a103ce40c28e2c8ef120a169a150c2a123870cbc0145193a3262f32817c7f7205d461e18582a705d5201e0b381650656224c40341c9837a461a0e3c1c7039200a28e0c28d058128862628a20a30f0f048c3517d836e06fc8be51bf8ab60f0c74d51bd839a08228dccf85109d434e49b86a49f271ecc3dd87969d3f209c4994a21958e01d47c98a2120762f6c18d90d294433e4c5638a2100ea46f48cf8bdb062a3a7c5c54fb3a31e089c8dc4e9f80ea035417882f305a20a2403a8a27144616041058e9f1f660a6485c51bd97fe3e4c56391ad144201d4601831b06322f6c5c5825b20aa0f54201837b070a301c8328bc116462f341f081690b1201d406a84b3217a2f9c81880dd120a202c0db81c5041215bc5fc51bb8fb20efc8ab51b9839625b4167918f040604e4175804321113e4e2608f92a36f1c2c3e751a78cee120a366c6cd0f9d467e12d919e9f27130c7c9519f8fee100a8b5c67706013e4e7c98ac7235a467c5ff8c030fc2469c6038a2107aa2f6c56391ad00ea289c51180d50b0a082c74f82f30086056c8b583f7116e20bc25990e6a34f3e4c5ff8c030fc22b1c8d6919f144203548d38bdb04b642f42c08db6a36b188c881c80310ad3e4e0588bff18061f8456391ad233e288403a8a2714463e4c5ed91a7180e16141058e9f05e6010c0ad916b07ee22dc46c9102a35f1ed418851a780ea46bc74f918f179a0efc87a910b234e46ce45b91b1921a169a8c7c1cb231d46be03a855321ea0bc41df82cf17993e4e0588ac7235a467c510807504b6415420187b50b023a7c7b4831090a33e4c42851ad80ea09441298bdb235740ec5ff519f971613048cf51a98eda0eda8cfcc03158e28845ff80d5233d))) (q (q (ReplayFast.packedGroup 6 0x226c425528982661ff2943cfb7032d21e618c919f10f2257a942c04d00e14a0e3908074a503041c037527f8baa1bba919c185246549f6026927b831a01c293cc3e707d2358491e8d02a4ef02841705275812602e2939c8030c4149c61f383eb24df196405682e0a4db00c4487526b8b86188a934d1030c41113e327844ea4cf00c40178caca36346c444e51b590122302577c5e3236a243a573c5290a562b9a575caeb153e149c57752658b1e038c1104801917e20027dec12d1f79498e475885ca4c3243c92fc00f10b949761f483eb24b7184c03182a2a4b318f43a1525790aa217442c88bd104a24b422780b9094e198a92ac19300e1493604a924c883717d420d52538d2e198a928c09b0c9e1142927c89d107e065a926c85d104a02f2925c3e707d249260a286d3067d491e4968660a48b30ec1b78c0ca487220c4b5524197b20c545c4523f8bbe3f6a91ec6c9067148ee1de8bcea473024c05e45b38c9a16ca91bcb51169e0efc5af52358e3e01d2918c8571006216449685e30d3248c27dec14f1f7a243a919c717071948c633185bb0c3d48be2fa804d084148b601b9222a4571c8c03a5229811606ca913c6c102661352912cb1d0aaa2c92911c14f106e216c14252218d761b7290fc28510b624d436e519f8ce2467a28bc5290a2d48761ef87571229452e113822f2295486e3f182510636455a6f1c0371bc5486613d82790619485e2748522a42b1fbc31f86aa8d9b1b4436652138eae1e225ffc02921122ffa908c0370501483e37286ed20a14836187831105a60a6c2ee520b8f661482904c22710d53ece30b86991f6611028d3c0e3234d461e12980dd230e169a903c0cb04b20822902c26107f9480e01885e9240301c48ffcfe9050947f60eb876f0a9943263f386e90e8d039e3eb90c881cb039407380288aef15dc8f9c7f123e544de13187eb226d443e88783f6a3f706f43ab83a4a3f30f3482c45b184d216c28fbc71106cd47d63eb85550b4947ce12e85ae8e9b094c252874c86af1c040b78356a3df0e1c8f751f18ab607ba28bc16b0dee145a8f7c7f32009227e44f8910a1fb09240df855721fa168a8efc36f23bd3d8e0db854e9e070dbc0b486f906ad3bfe7818eff0e463d8a781c71f0e4e3c0a8f6c6f723c2255448688f30b4e083c28b51eb830208fa8f4c66f1229479e0c08522a20f093c8834b018aaa2c028f2c7552195478e127819aa3c31bdc39651df82d2476a0a1c143027e08fa8eec4db0a35476e3ee824f0a56441a610c7570eaa30828ecc3e7039608fa8ebc1cb076d428622c854e98a7095c0b890a095c32b846378af3094a315a570cae10952129c6294ae195de128c57051d58d1203d424e51d383f23e8a885c255221544fe3ae913ea3a3072c83051cf84a240e43f19015115e0fda8e5c57f2393114c23750d3922a434a8e3cf870231470e0aa815d005146e68dc8118a37f136c28f50bb8b12149c0b590bb0b4d21160de83df048a21140f480fd020e212c41e8194908b2114420883d101604040ca51ad80960a528d5c4e309f1439e34490e6a3470c2c8d0c23506cd467e18c86a4a32705e41af5187890645f646b890aa0af03541e59056a2e313042d6514b81aa080a8a4c139066d447e0c08520a22f05dc29050c98b4643243c350cb8fae432a87cc299062143d68448310a17b42f426d87bb0a9943b620984110a95439e07a8310a1b316040ad83d1210b035410541718b0208b40b98171224a43ec84250c3843a046a85ec4db0a96147c22d8f82a16f0f44201509589824252859d0b3036606c40ae8f7ea16701dc03f8f7f218600a284bc01d02c142562b985ac9ef3114c7bc5071909a236a832c16f0e0242d282fc1d1047d40be42381ec9f67019c08d45b18ff216c27bcc7b10f6a153c117886a9e270dec8028ebd8f661ed45ed4ebb909207ba43dc8a710f53ad6338828d12bd374e02585f7216d36d62b3854e980f111405884729807159c88f4bff85a20c3a5fcc17720cd2fc61ef88a510160e940b1832506c52f9e117854e8b87200c2e14bcd852e0c3418587c317992c8e2b387b50f6203d42298311093e152414d82991645214624284830bea21442284bdb852e0c445e6c23506c92d7626d8fc29647136c45d4ac783820e92513c3c520c9288e07a90d88fd30b34025862b801e21d22bec067051a185c160407580ea2b1c8a5857c80eb452403a831b1ba62f6a03ac57d094201d431580d508f118ce8b883f68c57160403a46298eda0b5c1db40558076015401440758c5201d42be84a121d918a62bf8b5d0c662f6c1238c07233222c44a488b7108e22b43ec83c30aa6159c5fc81bf0eaa07b43c3854102921b5c26784fc80eb2c8c3148ac70afa128403a8a2714462f3460187e90f2e1e643de86a90bd618ac8054bcd8afa12842548bff0fd616aa314cb23158e15f42bc8bff0952300c3f486289647301c5638bf116462ffc2be84a1179a300c3fa85aa979b2fc45918bff16ba18cc5ed8247233222dc42388ad0afa12842538be71b6a02c45e6855917f23a5e22985ad0b56088c3d8854e979b0f0c123905f03de466c0df917d212e2f326dac57d094e2f9c5f88b5d094236d42ac8bf908e3114c2384db58afa129c5f38bf116ba18cc5ed8247233222dc45684a120be11d25f8cdb516472d743198bdb048e) (ReplayFast.packedGroup 6 0x1e443a1864d04e6177c96a8d511aca1dec5468fdc9b07193413985df24d64acc6c152e3a5c62474311526b8c9a09cc2ef86c71b07350c96a840d24d51f366ac87cd0e3e352a3e6d2b91aca337c2f78d590e2e177c139864d0f9a4acc37787730cce24a46a192d5081a4b8a3e6c23d25721f2418787cd04721f142c985970ba21ad42ea86c908ca006c6c190270bbe34bc96a8cef199e102417b8fc0a5cb012c7b852e38c9a3e9c48985b30d821ae41c78d070a1e3592635cc6b0aae31c27edcfdb19dd49a693482849fb74b2c95c8d5925be216449685e31abe337c3268fdaa5c304e40b052df806a243a96dc6b925b94b2e6af8cb725964b6c96ec4f51ac94b6e96d864b1a694b6e69a87c50dae1edc9658cb70e861f243558d5909e2102c2ef8d4325aa352c67786b90e3e3f6c34c89291512244a96cc47d0a0a2cc26b7c2550fca0fdc7fd90869a37346c390871f1a29346e6b787271a3541c68388482a5af20ec4778518a5ab16542cb85f70bea333c8458d2ea5a714e429b90b49acf422c2204cd18b2a165c668908b1acd4b461558440a56716542c992b2a59f14d495652cd82720cf2965c0b108ed0d661ac8f6ca593209c05e49198e52254448c52c78b2a165c5ef441f80a2180420f52c58a563112961d0790e61212e478884a9f773eec22852c18baa13b27f0c8251fc14ae62c98597168b02b432c84648a1f04e4240c6c9067911fe288850f090211fc85a4b4186364ae23c2c1590f092cfe2ca859320412bee57d8b45167e156c5a04b458aae15645a252bf82720f2c19e516b81c645aa95ed0dd0b494aee3e487b70d554ae63f1866f04a2129c95bd0ef07ed47fe3f084a92062437686e86a6900b208440250efa1de22d2039d1ff00e54ad62fb804b05ee0a4a959c13b09d94a962948beca52b04e4826502188264082949c76f03ae0eda8bfc7d90eaa45fa946c26107124012580c27904ee0aea57dcafb16022bf292bc7ef0e95492e1c0836495cf2b9c575521180a20a4a8f3c0950c96495a411c837104523ae47588949fbf3f7c929515f8ec615227dfcfbf0509187638f861c8b7f16fc3304fcd812a02e27e2c5f700960a4a6bdcfcd03c2252c41c8fc49a9b17dc8d64d478e26479a512c43100b2110a4f2c035006235ea4b9c2d503a60ec2431c293064222244324779835a0adc0d745b98fca169226accc10f8208a41f383e907ca340c64e8cb3006e04b42dc8343069e0d4468784d510c6356c142885d107205440a781db030a1de46b083d90dd20e323bcc0370f82340c0968c9d05ce3374142885d107205440a7824310b2222442d893510aa04a432683bb18f208a413883db07d60f9435d832d0dbe25cc1cd839d0ef228940f78ceb254a2794420915f063d218e2f38d5a89ab340c1148cb30b720d0c68792111a3e340c659812d006e0fa41f2885510ba216c42b88e7107224d44018151029e07940c28d4d09aa35841c685e90d764a4a26ac12d045213bc69f8d470d8213540c78529190e0adc9468f891aa916e6096803710c635842dc8d1f050204b442a885d025220e419581510d82079469f84ef1a9916e601b812d04524a542dc48638bd21aec142832b025221522dcd24b10aa0a142dc85b50656218c148524b9f1a04a4925529585ce4a52958d199101622ba5c5c24717152896195832d06860e6c0f78a2512b14ab609992aca55f1e3c1ec52ad8d82135a955d26512354aa60c78070801b003419652a78c9a199a612c7df0e5a0fdc611c8b912ad2d8e6118c250aae2d8a44bc935125d214e196889710a54a9611483db05f20bec85a52a38fbe0fda8ddc2512375492e14885bd06551f0692587c119814a7e3fe88328f834a7c1f383e9066e0ce42ea83eb00420b846ad929904521f043dc8c9d19ba0ba43c98d1f19d60bdc3be8b8ca4f33e34149524b864a492c2f49278a543012c900529987ce0fa491e524ba53a3274659803719d60a1442c892d2496337417392991a3e356c3228d398cce1e046a6846d24f61a7469c4fcd8d723f32925c22919d600dc9258d3f050a216c49a885d107221544738fa7025e09c417b888d1a624a7c35c8fc50dbe135c2ac846b1a994a7e1929278a53b0f9c1f49148a5370bdc18f529987ce0fac93b5297809601c294accdd05ee33aa947c89b105549ee1418fe79fce198a43bc7270c4508de34f8620845308a411b85e3050633ac42c892d046e08a42f18d5b10ee3f6a933c191029d42760188284990319346404ccd990e00b464e48778c9a192c43b42298452355240fc81f102601ba663c699197f17d43104cbd817a3a7c7d44cada4e624aa640c621213a198a11bc237198131fe43a882524712c2618c831b161108de666928f045333341f483eb0552182415782ad0546011c1148237190232fc6569267031a32f40388817106e053a11bc229199a0abc1548c7f050232cc666822907d20fac11b82a9055e31fc30482a3008e2174643881924f531fe01b926718fd08de1568d0e845333341f483eb0c120a8c00e8011055a0abc1548cc1190e33ac018828110ba2094643822903b608dc06a8c9c846f041c93880ba845308dc11481b302c132f6096812f197a492c66352938e2e1b72938c093012a21de66e92711a61193e327887720814a4640d8070a51f0a9c92e8440a51b35542f18cc0a517)) (q (ReplayFast.packedGroup 6 0x1a6470152f38df205a485a52f18fba093c29585a685273e4414948c390d2230c7f652ef8a5244e28d9c25523654b9e12692e6a5db028418552eba14a169a974c41508814b9e29591b2a5c73e9c44652db9f460582965c235023d421e8438ffb11fd46ce3f291b311fd42fe3ae90be8287050c27652c3a586169a952c29706c947ee14b91faa54320947e6529f9042219205fc6f90e6102ee05f800301754a3683c85a6a4fb03a4185527b860e1a2a935d29f02a1307e60f806ea4cf16ec91f52658bee188224dd01d0935494e2f3927a8c9f102c3274bffa4322ffa906d051241947b629291eca177093c85d50f981e243e2150c27d0541467618c919ca2af09448ab4b239646448a7dac5d91f69417e385905e9af717946bd524b8bbe494a7e7c5df1f9d47962aa91e49f7b00dc7de5187894a461a43cc67110f147c612491f082e308940b8515984a245624dbc249136d342e1298d0a99cb155c6724cc78a4a331a911c03705093f5e2ef8fd6a42f0f8c93251cf8636473a8c7c3cb231d43ee2c090faa20315fc880519184a2464281bc253206d25be3ee896e9a5305f469451fb82ea492a8e2c70b242d466e1e091faa333091c8cc518b8492462a895c56f225525a63f58968911b09cc44648ff8fca23fa686c4b51a1917060a485c09efb164c7be4e7b9cf60bdc72b511f812642de32682caa0bf176c2ec8f83005210ac2904fdf88ae03bc24c4fdb8e26447a7e8c25b216d3efe37c83549d2f0ae42f682c09b0716948be84849aef07342a64d73845a08941024d718ca211926b5c05d047d34a614e83649a4f038c33b84869a4b17dc1494d19849a065a4dbc5570b4526d64da89b70bb933561238251049a2a42540c52519a929be53785271501345e1de8b588d031a042ee4d0d8ac23a5a685c31901b612a48e3903092e31f944b84d0981ba129c3378484824309a40904d018f6a1ef43c84cff8fce1d0a67dc59320bd33de3f9928c99eb096c2004ce78cde47fa672c1bf19b1338e12481ec99c3094c25291f499b309240f74cd7848e466a66ac7dd23c1334e48888b91fed332e11582330b060812663c7dd049e471428b4cbb8a0a489a65cc5cb0ddd32c636384ec9947325c20a86170882328c66785950b2632c46a186c709da32e41538cc4997304ac2f180372446333c65c8d4a9963328c6a58ccf054e33146588cb983220aac6884cb18bc604bc9164ca39a96325c20a87c90f6e16542c986170b7a32dc65084f31abe350c28284f51aa2328c69a853519de1aac34c8c5c995f1b243774cab806e3efa477c8ef129d32a63ee90fc994f14d459d4ca388d210ea64dc2cf23f13266017927c992f34bc2cb85952116333a64ac12f24cd324e2f1823722060a12648c8131069323e01b814e98d7215c1424c1f9f1a20425dac03f01aa05825d7c27305ee22325d6c1fd02c12e5601892a096ef16442ca8a89944a4a9458f4a258a4a14ac58d42378bc608da3bfc5930b2e028c23245c3996e17062e1877f16ee1702354ca25087517063e487b708da1aa42358d59172a13c43e28d5f25aa34446a18d351a7a1a5c206864b09ea1d146b287210d722a242e04b958bbe357a093c23d0456049a5bbc5c30efe11b4546c2b108851dfe2de8ca08b8716f46ac87bf0f6e165411985970b861dfc3b987910f2e0b8c17491f9192632a464a850f0c9a177c34c8c970cc224a44958f8d10062a3464c8b771922422c6638ca296ef17dc17b834305212a362ef82e9054a3f44648477f8b8616f46ac87c90f7e08f43db85910466164c5468b77175e0ba417286ab061e0edc3bf8bb50a1e0a945d68d7119aa33fc6938ce31a160bdc1c88b950aaa2e5a5d6c2330f7e0edc11e87c9061e2eb467d8d091a4a3384669869907220bdc5cc4bad847a1f2418785910b261e046738ccb175a33625d7cd590f9208f43db85910b26329c654878119360b8c152830f19261aac64a8c91175b0bdc34c8bad0aaa2eba5bbcd590f9208f411c87b70f8a2ddc1b28c1f194e32a464c8c910ef61e046558c9b1eda0b8c64b830f19261aac64a834305ee1a645c94c1f8f8a1edc3a582390f8a2ddc1b28d590f921efc3db822b04660ba417286ab200a0edc3bf8bb51eda31ac67f8d191a1635b46938ce307de0e443938c1e98d708ac3db900518d61e0467d8d171ad60fbc34c8727187531ae11c87c506ca34346808ce71996348c1a186990e4e30725dacd771ae61e046944b778f6e08ac5bb85ef054e401461e8bb51932346468b82e90f02343261ec7b70f8a1d2a5dac23904561f1437786c906c606cc8274b778efe32ac6bb8d730f020ba4694477f96ee1dec3bf8ca905d2349a5bbcca71ae21df41748d24951b16f46ac87c90f6e1aac5468c050d32357a546c5910b26325467f8cfb05d20b942ef8ce719ae2ddc678846901aa2a3467a4b778c9a3ea404d89291f4e22f48208451072214d46728b3f19ed2a3634b87cd98d62dda2e1ccb9197616f46478d590f921efc11e87b704560ba417280cd19621e5c657830f0d56100c3c08699187a2ed418a8af48b83170c30f45bd996e3f6c6628d591abe177c96592b90b7a13c42e084f125b6350a2e0ccdf25aa350c139864d081a3f7c2338d3c8b7b4ae466f87cd1ab2177c1398a8d0b8216f435a92b325c6350a546c7cd1ab21efc3db87c51b06) (q (ReplayFast.packedGroup 6 0x4c5c334483f907e4e8a2d0c55b0b412abe5658aaf15992e4618c8b9098770f4c4384c3795920f0c5504c3393360c5c4c54b93862a2e4a557c317155d2ea65d48aac9757490418d831916fd2c463de87b51ff12bae090846d204504960928169177d2b666378ad906322eac58693b116212b665738aeb161a149454c4ad3970e0c645fe4ab195b22b4c5584ba9958a0c5c55d4ad995b20c6418a8c3297472a545cfcb0306322c8256ccb9f06362ea2569cad3062e2ba255acad9156a30ec18a8bb2956b2ad45d14ad995b22bca588cb4716220c6454f4b09a7022c2454b831715252e869dd8c3715aa0c645d05381965a2a7418a8b0e961b2c345a1831915352b6655a8ad897631f0c9c0868097572e9c5d8852717552e9e2958529174d2b9e0c28ae6a7c704ec27b53e19fe2143c27c53df884e01929eed0051c0308941b24d9f9b3e3804779496f8d3e25ba9edc6c7122d4f6688182828b4306f42d0530b8112368a092cb8916b62f945df8c05024a2f2a25fc2d5015d04961f18243037a1f4c98540eb84ce03ac25f8124a79f1f8c1f953cd85620a9c1b253c389024ee67f884fca61b0d8c1558366a6171d5c37c858f255542fe3ef83f29e2f0f7c85f4c6fa61a31bc78b8b4298df14ac2948c6296172c2c63793b9279a3c5e2928b3c98df2c2c637930b279d2c2e78b93b9279a1494594831716154ee6295852927713c5e63793cf0a4e4f0a78ac60b0861369678b86991e29368e26293c09b43368434f86991b4536866d0869d1b494f5e364833aa7ab03ac24c53d3a77e2f6297cc7df25f14d3e0de934ea57f4afc94a533d964e0db45965245a67a49127b0c4df0a3d381e703869f0d3a3d829e8c2550492093c57c4e01831a3802965c22525954f3e5a38b2f062e2c429e6cb4316560c5c5864fb59a523ed2399d3730e654f2e595824316c94f2614585f0a78f09ec13b82eea78b1ef43da85690f2d4f0e5d5831718694ee69dc8ba6a783033409141f1849207c2609c6f9182534063768d0097771bdc5dd53bf96b60ef45e553bd87720f62637cc6f18720c5c5d853bb97fa0c5c5c353b998c60c5c61853b78d92245a9dac09f013a08fa275c4eb0a994ece292816f27494ec62928b0a8a2f145c26791fca75f13e428086c70ddd4eb627b813b02c14eae11783b8a753159c2a4536d844a4db29d3c1bf044142fe2c490bf136d4e962ab81bf1f614e8e033819aa743159c8fe539f86de2dea9a7c55b269e47c29cec8f3116d4a1e37b816b250e1cc29bfc56b26fd41e61b79078a34709ec13c827d23454e6e46c88b6a733094c25285a6a72f17442ea868a842f090c1f988b3116e20f44238216a6bb05a437c935ca72b089428f5393837a202a9b6c235024941e6127935920f24db29c8c8a907494db629587dd26d94e3e1118402a71b08b47d7538b899e145a44ac4230a351d46295824f0b121be40b483e10fb6156c2d18909120a20f444d921d122a065c7df8f030ea2052c017832d009601bc40c8894a71300fc0b0538789b606dc2a653858b02082a9c1c27904fa0d82397d0790e5d085e10b8196a703108c9b346818d0a1a02134c26923dd4dfe2708d76a6fb1ed499d537b853201929bcc29707064c829bbc4dd0a3d4dd61c5936ea6e7104c207851aa6e31b8c2ee4f1386f63c4c4a6c29712994dbe3da87c30c861d2a9b6d1b123be15f405f536b86da02fa9b4c75d038a15023cfc27b04f249f2399cf830a411cbe399879f0e5d4d9e26e851aa6cb0734102536384922a8a9a6c56d0a9d16869a685a0a14b093c0b490a490931d540df8787109207b21d1c75707454d862c08478a5cf0dc4973535f8fae441a402c80501794d76943872ca6b71be490e53598a564d5e3ee85a6a6ab008400e80f6a14b42942d0535383020d9a83fd07f0b494d461bf8744a69f404c2d1534da02633629a5cbfd23be2efa9a4d17d1a114d1e4619210a68b05a43ed91df23c61a7c41f8955017d4d0e7c28114a68315842d5533f8446153299ec37106d630727f1cfe30335421e2ad83c3210d4cee260914e9cf705a41b78e7b017d4ce60b49106a66f05a47df50f38fca43cc47f53358fba46c228cc6f70a3146c612791b0a6671f842d3533182d2065a2cfc7e10b3d4cbe14b838ca3633c0c29591b0a65b17d45775325a64a32fa995c6f906de1cc2039c03100e54ca6211868a9cfb050411f4e7b9f6e066a72dce7b0d3a396c17b8e7ca64f1dd448a4f9185ee48447c8888ca64b2474991cf8d24214c860c08364a4f349e442a5247a48e216298fc64d263b198c98dc92912663e9c42f880d05094c667c38114a42318049085317844a1482635c88718d54c5612383c312b14c4e47e88b09fc3160489248c78ace1192107c0351fc202ea0cec8c708a106660ce820f0331085e10b81eca62306ec00741f18ab6462c80981f0a61f422c80e830aa61b31bc5a3930b8a4e3192984cbe5158a12945fe5307815a11ca982c075152a0dbc55b4f6f80ea2efc1b78b209def3dbc77b86991de94c0e2b68790a603075c1dc52ff8982110a97ec52b15394bb607692eca5f717dc7e2886190c21882616cc2d094a30da97cc3f318461cc297bcbd923662ff297acbfd0a562c827adc56709b613da702c6991e79380e7028e02995314ac6544e079eb21a647ad4e058d3e1a747034e039c0a) (ReplayFast.packedGroup 6 0x12b66ae8c9f095a355c2c785891aba1a5c25588e3124a237c4958ced247e16ec7e744ad8bda330ca29858f0b1212b4472885f215130e66b18d5d1a9e1dec676858f0b121a7461c84aaa8ab16ec11b444d8b1e162c2265453821633b2a28c0a30051513e050802891ef1a74676444b8b1e162c325844a8837163c2c6841a8a5f23dc297444d812a1132a26c13b0051512e026841c91c3238442c54499f4e026416681c10ff9511e360832aa7ff16149ff54458fda0ffa228c64b08a101be016806ea887156c1e19036a8831f842d2543f8952129c5f150f384aa43caa1ec3e90e121f3aa1dd2090b5950e613185aca86f1ed424e4f6b9ed60a8aa1ac70f0a4150ce36683388d9f17a490f46cb8d9e1b2c3e75431a5be2164444831e98d731ac18f542f8d8a1b0c3e753e584a21f7c9f283f6a1af055c0af90889a2b038c86b4d139a2a344c11f542d8e0a1c0c2ee52158ce2257a33fc67f242950ae33784a70d49443e128910ea8531bdc2948730a84f1c1c3a154258e0e508e2119067046a127292bc63d24ad443e887811aa8431c248fd4c31863630c228cc16b0a521462870d0e11861507e316941ea8331f84a0c541f8c6e402aa0ec7e70f21506e21191d4a833094c25485a6a82f0dc47fb46e18dc233faa0ac7070a41504e25d85aaa823183c3e7540f8fe216ba189c2790625503612893f4a6f701dc9bd540b882211da658c501196213e2a04c25107e9490e2c783e30cee490c181482b92a220aaa03d10f023150160ba81aaa80715eca00c25d22e14ffe1eb8798a7fb15fc3cc537f8dd233fa95ed16b234e23644404ca39946356292fc7f10cd118fe31f87ef0d610a0692f82809bcf1f8412492bc98cf078c0f38de696e7319c638855916e535ee0198d7a8c1b194c3064aa384962a8a9bbc70b26ed4de63849378a66f0dbc99b53678e164d9a8b6c67722d94c863b3937ea3a31c4c99051c582f647121e7c3cf23a13ece34b8fb2a5a7162c969447f8b1e11fa284c58b0a1141c62c7907090a709d442950bda1da42f28e5c4b32395201e0b488069b5f4e4c6d753eba7d64cca9fdc7dd0b453b2676287230e4e3b229fcc6030d154fde2118fdaa7d308b42a64c3991be24ac3324b2b965630e286fc7e121be1a9293dd3e918611836306927aa5974b2c0d653f5a2264fa687293e8889f026c22753f38096307a9f8c5e30bce3d4a9e8c3bd27a14fbe3f092bca013123c80453ed8bce0a129e5c6530d152bf657e93caa7d71f8486e50ef8fc643bc88a53d1837a2e2a9aec36f26b94f2e9e893ca99c706fc2ab8ce298631f8c1fb4b2b986214a45954c138dee304a9f4c7e30d493b167468ec10e423b12871c7e121c54f9e12a87e50b4e3fec88546a38fc61a8c9ddd0e522254e4e2078440a6fb103c21e4afda7a209341238afca6b3051427e5345859e0f3417653438eaa06fc2ac8540a65304ec36a4ffda3163ff40e451b18c164ca2540c7dd0a4a4a34540503381160b027d8d0d5173d3d961168235015e3dfa6dfc7b520d12e7e09287b522ca2eac5cf4ba9839a44925cfd30b0f6a4d0c0924b938df22aba588c08b05710e8619283a0824b4354092495d9b7e041c6c848a7914e466a4a7cff11a8d1d460288294817f185c05f41258f6a04947e88bab024a4c2c3da8fd11751049698587b50f8604949a7837b07fe401420283c507a609041128363064a253c5cf875116960c645ad475180ea1d446028bfd1796286450e86750b411d4618c8b8d15a61d445be494f952a2a8403a8ab915922b0c3a8d19b1ffa16863e9852b2065049698585a107764d3c1e283d30ea201d45cf8125177e0c645bd41258cd6253c0b483e116b62e245e58c0501b606f409287d317fa4bd42ad8fb0929f0dbc4a7937d15a5253e2548b108ea32a5455b8ac50cd601d43da87510a564cec561475180ea4c143a88ac315421f6c5648aad15722e4c4a7895d017e1a64909855302411d469a28aa10ea22b227b1c52b27752e4e44c88a51e060bdc0e445a1a6fa16825c8c2250b5d16863da85a106d20ffc82745a197222b4c5c88b9f1722094c03a930b0f7a3d8c5c985a09623094c9ac89050b1246c45df8b5b17122f2c1f0816901b64e4a2d0c25326b224244a8889b120a1ed420182230a561f742c487bd23622efc5ad8b8907c21be40b491df266e036c39692eb020e0c9440586d7076a077458885a09ec72eac5c8d30b158601d4985930517222ea25c9c4a9020a043c3ee852b1ec52e465c98a94955f2e44557435b85860d6c15e483f82d23d9405f828d12aa20fc15e53e598464782551c24d04862a8a092c125096a408a9ddd33b17414e8e12a85a6a7030a2c1615343a2ca2ea2988c52b0fba169c8ed890b043a4d0a7b1c5990b122e245df930916b60f8c0b4819b274a20ec5fb880b0ace114c7b151b184a64d6448489511136241429587dd0b120c644f089dd16962dec1f08169268a46c499b80bf25d60404034806b1f8a04b4405931110d12e4e29587b51fa21ef43358aa1156e2b149a28751262e2b225c8cb9106362e4a9a7d30b26332eac5d4531787a615fc43852c3a63216922d0c7dd173e14ac2d08c0517964d3c5ad45a1863212a45a58b7d0b422e32920c7dd0dee14949614c0d80ea2aec1b88a9497232e446064ff9957601d41b68ab6959b24543ba87289597))))) (q (q (q (ReplayFast.packedGroup 6 0xf9c9378d311ab62ccc64e864b05c6347c5f38d0316d2333459d8fcd1ac2209c4998fa497cf0f9c1f4924925324a7469f8d611af632ca5b4c2e31a3e356c67587cb0f720f9415a82b11aaa1aac687869916cf0fbc5ec4b3b87d60f9c9378d3116663274938840b045209c46438ccd00963f3440e87fd026604b469f84f319652cce67582e519820b9c68f8d5b0bce0a0c42c892d07d60f9c9378d310c9634e2582c0210026058256ec34316092b6e21b8d2a8b6f337411485b714a708a417b8cdc91ef319c6d381e51b610cae2fb83430c4624747c68129052a002c1954897816211e2411c27301261ff23d3c6dd112e198a3c2c823029d135e35c84d68b6f1e142db85b505270a4c1654785850a19ec42a85bb1f4e0b2a33dd279050917b601b926881cf156c12480e68acb50647fd8c308ac7089480245478dd64dc224bc3eb0d0e1f3a133c67b0d61086e56d85630ae6163c24b858b09422b6c8118c2904361b5c3d382150f4616b4a1c91430b56099c5998b690fe21fd43f58add189a312c627831b06e20f0c2a383f68ac7128456d821b0bda172c2e685eb0aca1e14111822504c623dc2d58b6d0f661ec42a7856309ce148423c8443085629ca47bc56115b51e162508b3b15b515962508adb1676128456d822317ce16342508adb0aca125c2c78b6709ce158410d85ed0bd6128456d843b088601642e685cb0b561ec42a78a7308f117b62508adb0aca125c2c7858d14a62cec11282630bda41bc5b345eda0de158e2508adb0ac6408c24b821b0dae1e9c2c782150f4616346138c4716620f0c2af85ab11ee1fd41b885ed1885151e2a3878494a7128456d821b14a61b14363855f267e16b22b2c5652285294e2508adb092e163c2c68c23185e136c5294c2f89422b6c61184131676088c3b385dd0abe42822b1c7eb0ac616aa611cb3b04462f9e2af8b6d8a9a1ec42d54b3b8abe16b256dc4970b12163c5f141d583aa518a539c03928a1299e38387f30e951fe60bb82570359126675d8786892f125c24c84a10ace3de22f6c5470f0a42fa24bc49909422cec24b85ed0ff211842508adb14cb15cca1c47ab84ca0ff22f6c4a10932162c2c4858d0bd9125e24c858b0b1a162425084970bdb118462d44979676163424c87f50b1629cc62e87f9185e151c10d84970bd617b224bc58d0b1629945338499092e1ed425090950ae6516ca2b943a8a8f086c36b87ab042a1e8c34b869d0a8d2cee24c8a730b1616342c48c5b0fe2317a539c4990942118224bc49714e62cea0acc78702b242fa59dc58d0b162faa539c49904361b1c3da87b30942108c539449784361b1c24c87b50f621284229849718c221aa539cbe70939126624c8c23043612845b644999846108c61193671676308c24c858b0b12358c6228a7314ea1284340849d046a1154a1a85dc9ac7086c25085eb08753116250846e8933308c250845308461262611cc23167616242c6858b18b612848e44c23967616342c4858b0ace316a59dc57316752db627784ac967712842d54adb8b1616346178371167517b62f68d7494d31b143638d7691bf075c3b783b487130e2413084008f5b1dbc89546a38e0e419a2a3c3f718461caa256c423205d08ee2089456843712845b6823b2682086c11d8b6d09421ecc2af91bf044a16b2230c7b50f66508a10dc23b16da163c2c6821b08c21fc46868c4488c3128411d934116d9086e250823b20462db446f8d630f5a163c10d82150f4616342308c270abe18d4a1c85ab228616b46238b310fea2d9c133837118860f0c56d83f3063622dc35188470ef607b40a4850088c308ec6868b6c847708eca2e8b6c8477517c5b684ad0b0e16342c484a1082636d421e84db14d2138c2708681092e127423085470a8a089c11d80550a0136d6209945f16da12b42c685890942108c2128a690ece138434085dd08be21ac1178db497f3108c5fc87c3092d518e0e88028a8c316242c7858d1eb63102a2fc58f0b1216346208f5b16d951762b384f6a8b311642b6846ea75311649d45185a02a4612630c22f092215425b6c58f0b1616342c484a116da318462d8c4911ba40be28e851b046a1f0c24e4cf98fe24cea630cb6d0ae613da5b6c58b0b1a1284a2c902f16da18d46304b6d89425164811858d0b1640bc61788df1ac61eb410a933b0fea31748b98b6d078633e42a9877b0b5a1a8c133831b15c933e62c6902f0b165164250933b0fea31748118c2f0ae616b41338ae5063633e2817c4a128b25174211858f0b1640bc31a8c4ea05f163c2508d6311be5164a2e84230b1642541318b3304ce2b748b98b69204630a43d6821b042a0f0c2b9933b0fe21fd42808c4d189605241b8831b217e1a8c45b877b205d517684a82250a421ecc99d545b8b1e162c2c68225044e41bc61f8685884a1a1424e54598b12162c539858f1892163462d8413095a128446e8bb1093a08d4a1a90670f861c2c24b945788aa17725f3c2350a45126624b84990f7a2f9a8b4c1d722d1514e2b4915e8ecf1d9c3b585dc99fb181438585dc91bf358c6ae86970bc2163c2c484ab11be238c4958925187216ec3314c399f9e33b247bc58f0b1a16246228c4111cb1fc42d548dd8b1e162c2c6858918b6108c62445ed8d3e33f2256cc390b1e16246ae84ad0bda237447b84aa8bdb22f4225846b1a65) (ReplayFast.packedGroup 6 0x183c24b92570fa22f649a4939891ab0374252824f2096163c383937924ae1d2c5dc8bd90fa21f9c3378d091b062f7446d85530aaa1e0c9c38bd48c7f2aec06e8b7f22da236c418811b2632495c3e1863e8f4303a4188451397a201d420a808b01122c5c55d852b094a31fc2898909120a413c47888d10a3234248b68bd317b22dfc38991828a0f019c5e883690f4201d44fd8bd302d6022428391da8f430da4127841500ce2f441c18bb902d21e842938bd30e0e337421a808917ba2aec3eb84a501ba27fc46a88db11a220f44188905032a045467085a5231605240588bd50aa62d446b991be93ff0374684848517b219ac31f47a187062ee40b48369082a019c5e891e3107620f4468890901122aec25280dd0f424e624fdc2ab030a0e344998075086e2f447e181450a560ac41b4824f00b2019c50089fb13fa27fc21a8083011200a455d808d094a4c448ed8f591c6600d40b2816724c1144e21a80891de6141e2528aba89971c1c28f41278996164c5ea859517a6049c55d859717a203742618bd90cde141c3f09187283224144688d09082a50644858f85120a1f84129858918fa144c6a8846d194a35b47d98d5923fe10e40838c8c8a2714dc29c89150a26202a283c4cb09862f642cb8bd1024e2aec252859517a6164c5ea85270a4a2c5c03a8507120a2344684850518f635442bf858117ba2d443aa8bc1837e2f0263dc59517a6149403a8527162e164c5ea82390f8a155c2aa8b5117ba424c21c937e8a0f1f842cb8bd1024e2aec252859319962f52265c59717a2049c55d84a50b2a2f4c2c98bd509962f643f085070a4e149458b807518f623444828ccba062340c675855317ba2d4437490ce98f716545e985070a4e2c5c2cb8bd11a1210544a9c08b0879141e2cb8bd1094a35a2265c7c90f6e459a093c0890a0e2f6426581268a0f16545e9859717a208e43e285890fc219bc2518d0f120a31ec283828d12a6245437b870100ea2ee41c1836492a7332c6a8859312a62f52283c59717a2128c687890518f6332c6a8859317aa347c5a8850712a71d542bf8bdc8a0f164c5ea81bf049223ec2cb8bd1094619bc3f0859517a616244a98bc1122a11fc2838cd098f7131463d4d1f847a08ac065c0cb2221332e6878905114a242441e859717a219bc3f0859517a6164c5ea823904661f142c485530aae15545a88bdd20b6032c903912519962f141dd8b1702920f7c3ae8ff3049e149c0b58197122a0c941a3836906c62ee2687c59717a2128c3f0859517a6164c5ea822b0466340c5ee8ceb16a2032c2c2820502b62c5c12785270b4d340e2cb8bd10946164c5ea918b0aaa2d442c08d5099d709242ab85a48f431e842424cdda6fe0adc8644cd78a8e509a63fc25326ad0cae35d832a92671c4c9a943f198fe16ca17dc2d31ef5023e85488591112217441288551f1a179c01a810b0d3a083c05c8321064624cc004808f01220bec12383f10b76192414a8349069642d243bc5f710ed221e0c9928490df012c92a44d1809a10343ff87fd09a248ba30fc86f110e0c82148c6990bee177c62382f710de3e5440188870522187c1b6929a999b0a5c1884c9d81ba091c1ee858f18622d0445b93a71939330611a8227010205740d64cb384c605d41c09228993b22d449d88b711b220bc18d87e304a250ac33780dd0bbe120c08c864b0166199c7cc8450990f05a4945933698f30e149024c67877a4452630c36b062e49ea62fc1bd078207ba1c4c7f30711253e4a78fca978309242ab94411782150262ec08b01122a52627d03f0ddd313634c931c9897179c17b869d263d311e17b911e985f079491b4c2987a6100a613c8b711b2129c33780dd1d8e037425388b7105e04640588474984716548db4be789b64e820e8c1d109c6152a5c7ce5d1cfe0e447434b698162335a108d245168d047601d944c822f045c108811c8f070f840b4884c8db31b6432f878296771f640df85591715150e2d28bc10a852cce3b7916903ae454256dc7dd2765294e259941a904f1fdc1ff47cb87a651123e0c37f0f731c243a54661863219c42fdc7e1283212a486e45b78266511a26ac5e305050f6e31786390bb90c4e2f18eec859309ec189417987d205e473e828f8e120d8a04cc08b0361025e11483e707d20fac675882719ba294c56d8c9d0f82340c3dc809705d2347c1c88b8f06860acc687409799d608a43dc8b33190e012c56d87c11a0632746ad882719ba19345298c7907ce0f6c1f583e51982135417685e7263600c40fe85b7050a19ec1ec8099012e21542ff85fb0ee63e9c7c6866105920a3c34d839d069e25ac5a58b7f048e21323dccceb104e294c6ad87cb0f720fac6aa86ab0d322e22599c2b7104e2b6c3e08d0319d6294c11483e907d6343c1a18b7a95b7209c66e8d5b19d6294c88f886f1f2a08a49088d2b104e33746ad8ceb14a6447c7d389290c9a48fc6aa8437104e33746ad8ceb14a6447c43a882524e202c46438ccd1f91209e6758b33193a209c0838c87167633ac5998c9d104e041c6438b6907d60f9c9378d311ab6192c11490a91266215434c8f8d1aaa484456d4b6987d60f9c9378d311ab62ccc64e864b19d6209c18c8107190e24cc59dcb69198124ce2f38fe72151209e5998c9d07d60f9c9378d311ab6209c66090a9006a4a8442e482787d6)) (q (ReplayFast.packedGroup 6 0x14ac03a484ba0461ab454e8b4310962d1c7748c6f084605ec9bb8b37094a3bd438f8ef90bde1f2c377484b84ee103c445463f8d5a2b145909023004209dc3568415081e2ff42c4863f1ede4744789823700fa0cbc3d9900504b6092c5ad807517962fbc5c483df037a05ac28c80db109518fe13b840f0e92412c3f988c70bde0ffc3a5850305c61f0c307863e91a71c2403e48c78fe61d2c3838bee824b09dc207812511171d2482587f30bde0ffc3a582e30f86183c383863fa85a10c422a865a824b3bdc70390230d5a0a2c3e5812507fa0ffc11282270f661ed41b28311260a01d418c863f0dde4ddc5d393b1161904963e5828b20460f9413b82e905c631f4092888b0f661f1403a863f285e1bba445cef70042103c03e930500ea0c6477b8e070c7e1c9c3778caf1526175408584e91cae3b5c5d38adc8c7f381c77b87271dfe1c8c34e8f5c89af3a746d244afa5ae066a191c4df09f909fe1ec82f0846f0094010801522c502e6772810b1b7902760468021025610d420a8e27013a042c7188e2b1c1617dc310891d124a249c49088e7104a238c445892d017612c42578323064248fc7eb86650ab6167423d83c31a4e19143248e251c5a234c23289490a6615143c384d71c5102767188e0b1b5217dc310891d12423e9c7c6892d08c6383c04e8e2d0cca1e041738e22813b1884490892d1fae11ac712408f8c1e1c1c218408d811e10d402c840f011a395479e85f704fe39e413d809d1ba208dc05c8e30846f08dc88192de84ff023c0468e550bee10d479e843705ee09fc71893f1046e144e48e89271f1a217c002828484ff023472a82f7011e10d479e869f086e1ab402c840f04ee00f4014827f1ba2042c2898089156509fe207805904ee39542fb8f4b14e63ccc1588eef0e4e1894971891c817300f49838028813b09ec02c840f0072513a046c09d011e1a642ef843504fe17dc31089251242238c496863f04f602347138e2b01723f5c712408d8c7e09ec04786990bbe027413f85f70c422484496843500b2103c01e808d00523cdc0568fd71e5d18fe0478699013a09fc2ef85f70c4224747d38f8d08c6383c0468e7288c70bdc3268d2500120b2a05cc4351c4e01642078a731b523f4c331810b1c1e191425884af015a166c23d88c71c59023604786990bbe027413f85f70c422484496891d1f4e10d402c8415081e09dc01e8029011a02e453980a111d2235c7eb84630c7d235e796880d975e39c205cc6990bbe17dc3108921125a24747d380b91b92311c73880ad1faa3cb205cc08d260e1a642ef85f70c4224844968fd7124e222c49288e3104a24747c680b92495118e17b82ca8173086c32486470c9a36b466d810b0cca12bc05c84b106420c8c05d8d27000216741e188db11ae0a5445c87af069623fa13fc5df086a01642078e4d1c9e382c13b803d005209fc3138921125a3f5c72580ad1c6e1934925427f8e4e0ac4721409d811e1a642ef809d041e0a1204ec037081e016421a808f08c600e413f86990bbe02747268df90bee2eb43108029123a02847d38e7105ee203204ec037081e016421a808f08c600e413f8097191a333c6f08bad0052027404f819f018a05825d6c03904f6022c5d682ec991b09fc2fb8237123a24847c6892d000a3f5c17b863f04f6378c04582ed175707f49c4463f807201642078a730052028473744638bbe118c96f82851b56372401585f7046e24744908f8d125a00147eb82f71b8e32346d644638d32177c107c8590c7e215a047c435086e105423193f117563cec7298d531aae3d4c6e7810b0d3a023c01a90a9041e217442c91e711c6222449684af06420c8c3328d2727364c525d5c43708c610d402c840f00723294014827b175532960508bab9e76394c7a98c4b1ced2a4e6ef869d1ba9118e02c840f194a09dc01e80290a2610d4207805904ee00f40148bab086e10d4231840f00b209dc01e80291cb602245494ccb87a643aa549ce070d5a022c1588ef719962a4c5849023161a12a479d4ccb8322380c82680c305e2080423c4bab815a02842394513a1120b441854463886e10d4207805904ee00f4014808901160ac40638eed0d5a2b142898b2108c601d47b7852923a22fba231c40f04ee00a4231936f17fe2eaa289c5131eb1118e1458277081e47bc3f98223044e0ffc3a582e30c1e1c1ca1680af08c610c2652c4371c5d323613d80ad005131fe21885cf08c931f6207830d14460c2c17d87c31e2a13a484442fb8baa0bea63dc227062127fe97e8aec93f7391417b8e6a89d3103c214817b09d1235604e886a89d3147c27485dc8feb15cc23c46b18f664e5233ec2f301420bb231fc803125a499c310451382163762283c2dd061d00361c8800d05991336231886a892f3fc47e542678a5205ac7f18518824f10d421b8497024e2f5c044808b162e0a9c1588059140227f4145850704ce425499d8225044e1ecc3da87f1279a0c4482793191d15049e0458b17024e149c2118bd284cf13343fa822504ce1ac49bb867d1e29141e55d90d517b2129c2548bd117ae108c99d8bd30fe214a403a4497886a10dc28384971d821ab4761869717b1141e75c84978d5a381c5ec4127824e141c0458b16824f049c21b8059082a019c5e88513011610d4044904b162e2aec12784a50c7e23545e984310a4e) (q (ReplayFast.packedGroup 6 0x49fa0cdcaed153a149c5d38ae8824f10d421b84d7011604fc21a84370d5a1054033808904ce049c59e8b0f16122a7421180db20460e1c59b8b0d168e19dc25282530fba12146c188db0aa620c444b8114824f04fc2578387086a408c13382dd086e1ab4093813f070e10d481182ab086e1ab45fe819b084631942838c14833710d421b86ad177e10d421b86ad0112133409f82ab06d210540338169033620ec46885071766315c570916c8a0f04fc1b48435086e1ab404484cd00ce05a40cd883b1132049446987dd1e0620fc2fb809d27b21882257c13f011210d421b86ad04ce2ac416e838d027e0aac5d3808c84cf022416e813f06d210d421b86ad082a019c2818267070e2c2455784cd095e33e442544af8e0205ac7f186fe84cf022416e813f06d210dc21a86ad082a019c590850302d613341338ab5183a408c3808c6f095d1336126824f04962bb48118ad685bb04fc155808d06d210d421b86ad082a019c0bc808906f60e0c5588ab51612099c126824b15ad05e649981451f8504fe21b84350d5a1f040449319086e049415d808b086a0a5c09f84cd1ded04fe21b812505760a5c045813f0f82413c436817905ba05ec0458437024a0aec92e808908461f0421a850708f20084177830505a6119467d856f0ac209aa283c86d05ba10dc09282f502f2108c23580d50a0e0b9c46a4a73844e1ed418748d582f6008426f851f09f21eec09b854d08ca19144698e1d1dde3bb46268e6890db10d423982f5086e049446980d50a0e0b9c4368ee31dde3b947768e6926363f5a436ce211c1a387c7e9886d1119141e3e08437024a10d435682ed059e4f4c76c44cb89be13e216ec40f00b2020c16e8029024a0b4406382ee82f304fc21a84370d5a01640bc8f150d122e7a0bcc125086e05e415d44918ada3eba0bcc435211612443cd81788923422c248828d027e1f0421a84370d5a022c0448179052e132c2668ef700ea141c2948bee8a0f31bc54e8b2d164e2cf412883571132454c457917327a642fa266c13f0f82413a265c13f0f82126e8278ee882f302243e08435086e1ab498c413f85ba10d421b840f0e922eb4265828d0c26328c04185071566422c46a8179028a04fc147849b24b505e616e843709962acc845874902f2184c20784550a8d05e621a8437175a132c559908b099a21ac113925f09f216040bc48d580b2103c0148a7311a92ace21b87070e961fc40bc80d50a0d249616982ec8a0f103c02c808305ba141c0148437024a1d24265861305de0b642a34507886e10d404484cb0f820b745598145027e0a3c26f850724b5126e24d892514452b765df8b2106d62f62559c6ad26320604283c749051a328c3098bad081e407455944cd886e1d242798083099610dc5d6904b0e920b7421a8059099a2ebc0bc87f109ea16aa266c613081e151c2668add08623f0c283925a975f103c85c44cb886e049415d42dd84f20094046418182f6132a0bcc437175a412c3a487c1024a10d4207808b01122c0415d826b051a49743098ca30a8e05e4266908b15ba0604187865b24b602ac8f54181a4ba02a416e8181047d2b7605280a70cb505e621b81250576184c3a48b01081e1bac37187c1011602241358083086a1ab402c802902f208d456e901d263105e62078059010610dc58080290e920a346518179241a496a5d6c7c30f6a1d2a266c0ef0999234e9f88e310bbe38ba0c0c18124b51f060928435086e01642078b010576184c81388d30e9247bc3f982270f821d2c92d87c30e0e2ace24d830f124b19642a348d3886a049421b84d711a62492549c3d120a9249679b8ee51c4e3cec9f8872727b2189a469c437086a049481180890116020c26b82bb16021ab402c840f11a631bc2118ae113fe042c49280b9018e00a47c184df0a3e3f0c3d987c324b60ffc80282e7044e0c3a492c7271b9e031c01484df1f863dba469c437086a049426b8f491e9638ac2ef828324a6215c2dd927289af135c34f8e0489af3cec34e8f52846f1fcc3e04127a5ea01d2092c089056200f413b8435086e1ab402c840f01160a9c046812511a6381c77b8237209e1d242f78127152606445578e0318fa0bec09a813b05c650b426584d70e960fbc3f88c090a4e302a093c03d086e0ac421a88d31dee0494045805904ee0a9c0468e07046e413c3a485ef0d5a2c2463e82e309ae0fbc09342379dee0084356840f23a208dc03e81390c1e380c218819121ce2c22469c125054e023401082b1007a09dc21a84370d5a016420788d323a201f4307843121ce4c62469c8d3011610d421b86ad1ede24940458435086e1ab44698125054e023401e8059081e2acc21488d70f661f0c3858bad061a09dc1459194975b234c092808b086a10dc3568ab51ec62c22559c27718de0a2c5d68ab316112eb6637807504ee14a45588ab398fa0b943fa48d782f63d82469c125054e0234010808b056200f413b8435086e1ab402c840f11a62acc49288d7174f05ec56ec4df09952ace5df8b2115270dac093492585623ba246bc7490bde09dc356840f1116497c3f882270e961f0c307942d08621154435488b97de2ff42938b2090972e845848527156104961588277086e0164207888b024918fe22a8430824b0a9c1588059086e10d401e808b011a049431f884b20461ab47748bfd118f) (ReplayFast.packedGroup 6 0x37347558f491dd2393c17482e51e161a847a58e7307de1a6417b808513d512be2c6858b09b1049678587511d55039e26684ae8197049406584110826160427c81fd08ed032e0928e2b07aa019c065857f1082272a065c5d90b96104c07384f70dde032c4e58a2f142e156c7a340e7877617642e584130ace15cc07386ef09fa05244e58a2f141e285c3eb8ce3202626da073c5730ace154c1dd841108263cbc7a085110dae272c5178a0f142e14ec073451188263d042088f2f0e2e0f5401380191e9a13f435c816103521d244e58a0f142e1b3c043863d0a7a00d44c190ff143d049678587c10ce615fc4e5840f0822104c51783c1078627e40428a0122d2278c50783e3024a456c50b884b1e4a14447a0484b8fae4e92092c0db01c6260c0928a088a23103c20981630a22147450546738f820f5403384110826272c4208a2f07820f0c4fc8a0122d204843398f46908310444308a0f08ee11bc05880cd0942130425984c31306285c5048a1f048a155c06e87e125851f0620888410f823cba420c4131e811f062c087c11e8e14d450746a186d21a8478548278062179c7f382848ea30eec1f78a010e631fcc1ff46a1904e0fbc500467f89fa1e3c27c459f89ea11da25cc6710cde298442589ec87ab0f5420784410c82287a1eaceab081e1104321864126fa130459b84b3098a185c25084b9131a0f544cc831913d10f561ea866113c50f562c48991133e25ec33783e30cfe1a842cf92f107aa25d466589a28d432424482890b12a224ec3508731159a0da43e589a28cff1bc437b9373132512e62078413010a0c6c4cf899904aa4ccc484895126d6261c6a384b9132619fc4ba46ff8c021d4233fc371248112e62ec802707020a5c5e6907b059e0cf21eac5530ab6155433f4125881e104409242658ae61284a1c412589724f52065c7f10ae641a45544085824a032c1ea8a0104ca47bc2ec85cb0dde0064013808502c241d2042c0e922ca31e404287b505ce4432339c9d314f6276a1eac125082215fc262846e8197049412c80e9019504961ea81250b02272a203c3c70dfd049650083d5132a049478989f486fb02c462f4125824a289c4c1884b145e27e412281bd1412163c06e8783122215cc2b38a1719c2283a092c9831096049406e8a08824b289c4c18553080e26b42ec8027067a27d4130837d02ea04941b144079096148c5138407037a27e2291c40f082616342c789b311322952203ca27048a148c4d68cf7164e0f844058221108222a44fc8a2f12ca0f8442582f5080e1d5c1e08c5f0392466c1938a0900ea1f4c37c88971fb225ac3398fc08a470f84122884d02c605bc2914b438f860c3259ec89f14152c9e0b781631416103c209851c8a4726b4207841322ca1ecc2918a0a932b15fc1ea49798fe63f421eac3d5130519fe4bc87c113290f56500867f07aa2c9a59bcb3715061f845454b378fb61f7453e4b2784b647bc5674b0d9f0e1d32567c5d90b96104c37784f694f729ec543467f9402502c33f89ca9553009c00c8413155119fe2ec80270b96104c33f903b22f209a41e993890dde13fa33fca270162285c4fc8b27159e19fc2ab8a2f161a283a33fc1bd0b123c4c122884b0cfe0eec63c8b370b4a24444fa8a09135a03743c14b378fa21f741ff838700e919fe0de824521fe336442189070b4a1f7403a867f143d2b3e0de8407159e0f048c58ffd21fe09cc33a4b2788223112587c7b1080529ee2ab8a7a961b1044209915e95db19d48c54ae98fda0f249c7906093a7274c2ac855b14e9274e4eb855513a52b3e4e5855b142d2ace3fe881100e12abe38393729553058427c496d8afe11ba471c57f08ed23563219392913f103c209889982ee147244bc3c1242521b6131896890c31044209945290971a24207841101ea127a41fc22d044a081a41dc0d508ed1f060e690ec898f1d34263916a8dff2674847464786fe1c241b18225200d17b612785a1113e4cda289c905114a0e8a283c25723b113361e19236895f48ec91b44ab84ae4d92243c3bf21e50eb6937847685bb0f2c848420f8ab6092486540ab815611920cdc657075a0b820cac567217904fe295816906de478a093cc7b080504963d9900482231ec436a409d860e0bba046c089086a10dc26b8111086a04fc04e81270556023409b813b004215cc873846f16da16b46b88c7a822310dc21a8125027e049c16e809d029206a4155808d0272083c09b90e706d21ab4033819b0222065441e88b3185a121c093813f0556023409c8137077625b409282f301aa10dc21a86ad27a5121e1b488ff17f9065624384a5168606540b5816918c605e460c4487966e06540b58169188605e4608419b95ae2bb454e848711fe22cc41e819913fe066c570448787760bcc4b680d5159e0ef4554420fa1ce1ab456290230d5a2ff42528be4813b04fc15582dd024e04fc1b48437024a234c20a820f013a38ba107c2f5041e37f47a98f49006e31ac142885d10b2238c444892d0642198c33281110216041432586470fb2373c798846b1e9e166c3c084ab07e64e6c243420f895e083c1428001006e37842fb88611a4912be72a84af1bfd0b7609f8437086a0aac26b82dc895f17dc2f642dd824e0bd421b812511a610d416e8e4d1e7617dc289862085bb10dc09288d3086a027471a42678b8e)))) (q (q (ReplayFast.packedGroup 6 0x2fe4da8a1313be09e413d927d017d0f3e3da91cc873f0c2c3da822720090e763f0866f21621d3205fc39f073a1f844ef80bf094209e413d830b01ae25fc18d89d9135e455a1cfc39d0fc2277c05f84a104ee09e490c87c323460e7c4c58a3104a60f3c1b484851362022c9ba82bd149e185c2199241222e291a242c0bf0942277c90c87c3234628c41b4827b04f20c2c11a89b504ee06141c68643057a019c21a9339282a27421cfc97f13be48643da9165073a094c4d4827b04f2277c185822724321ed4802836923de02fc13e87bd045e0ee43e191a3046a035c33587e1094209dc24282bd00ce10d4290899b073e476c0b58a34933702fc25089b5147629bc99c44858fc202fc25086170866148403a839f248228d21cfd2f11212226c48889050b120f8437c93370f0627dc1cf8914873b277c4e98a1a817f277c1ce80bf0f3e26fc4f184a513a6266a05fc9df017e121247fc5571b8112163cf897e817f277c90c87c3234602fc4f843518a4228d205fc9df073a0d4405f89fc879f09e413b82b91602022c03389b123be190c52740bfa43209ec13c830b044e1ed48078277200a45948f78369143626a403a87e10a56477c978806712120af44a880be86a30e7412980f90b12277c164827904f60f3c242831b11fe270488589db24320c2c3e1866b01ae468c1a88a3291ff277c1ce83cf090a0c6c13e827b1d060e44730448584ee09ec4f189d313ae0374129827704f209ec90c830b0f8619ac3de822f046a468c51c848506d20dac15c808b137912163f283dd11fe43cc45b855311b212142418415088a14842a78a6d14ee1c040b792d2879f277c1ce83cf04fa09e413d9219201e0c2c3de93ab1481278e164827904f6403c52e43cf84a60b2413e831b13b2370488589db147e075c52b85570aaa273c1e78a6293b7154c18d8c2693b309dc13d89d787760bb21cec9b514250d461f0827d04f209ec18d87e304a23a0c7308e3d07360d3e1ce834f06a242d24e9c27904f6403a4e8ca491362149c52349cb81ba443a4dfc9b513be0b244e58997937e265a4e5c9b513be0b244e1c4a9094e29624e0d0371b8226fe251898e9377156c6e049b9877e5022164c0f50d120b224dac9df243209e413d830b044e1ed480049b384fa09ec1e6907c935f02c49e349ad87ae268a4d2c3d3134709dc13d82ec8ac70d841af87b30ac5260e1d88223161e0eca0ebc1d71305267e3ef910e9333006437487bb283e33fa4cac66f12c923bea1488ef0a31264e2fb85e30c4526463e187b50e851c16382861491ef23dc6f7498d978a0f045ee49878492091c1228ad4930709f413d876f077125ee1238245131525d600c823501de03cc0d9811d035d25a60c681911b1125963f192b68197006437186eb2419006600c80ca91ab09348708d18913f12a48ce47ef8fde496231ec7e50c79144e1df8512899313249e048918c860b02430c0dd094a43149cc484987ba06fc95848418e120d922d1c7d70b450f1e1e38cf48f831fcc1e283fe804f163c01346a186e209346184673862e0db47fb463d99a64e8a2ecc24f25d5100613087ed07a610022ebc7dd136d174e85193fa8b97094c862458381d2333229dc28d1a29104e1b8931488230f04840440f88921ff2013c677255500660138aaf00ea0064013889f0a5626b200cc40f0826009c28e822500324dcc3d985af142d009e29d80270822285a29dca0b0a4a14ec03a457b8aae09243eb88488a7719cc01345238fda30a2208c413003213dc2ec85cb04c6503c4b486ee804f00642eb802714d610448bd91f3159d104600c8aa8804f00645548019004e10448bd8ace804f15dc50b4019804e0064207846d12a5009e013863c882326ec2948a82804f009c0ed889f155e15ec20840278826227c55780190bb2009c2e5857f0dde4e2427e40858d8214ea00cc523010a1a842928583003227422c1c5230d42149438b80850b32160c2e9475184ae080c367c22d035d1a86042852300ea175c339c08b11a918f629185d79416149c4d645238ae6285a266c38b013112e617982ef078a0b8224fc7e3062e1a9a042caaf113e02142b9841188221a84295858113ad10462c089d8810b103c9b987c30822104c28e8235093e08b43dd85510ce60f84378889f155e15fc26685230bae2cdc0428a8314f229845478a8b097216243aa84a31236243467540858486103c208849f07c214ac1b78a7514b629f4543858b037e19bc3aa92f3122a038c457808513d1175e20784c30c8210ea291c411137627044dc89b30a46270c3ee875508e612842618ceb137e47a448245d394d617642e585d70ba629c429589b502b618f200cc57f0e2e076c20986cf003213f2367c5d9197114261ee8509116e4662350c581134913369b987b3081e104c266851c810b021498a90bf077a454c5214673881e104c44f8aaf1a8e26bc51e852b0ae628da31ec4130dde13f229ec7f120d107b612381bf03d900660138019167a0582266c22520010f563848360824b1d2403a40cb87aa032c15a82b11e923ba40928f4d0e924a0a092c0cb07aa0a9c72782b11dd20ad47a48eab099a04947a582e3052239ca092c0cb07aa0ac47748eab0bb23c2c09283ef1402511448b453b82660e441968891208114460e583b089b32c34a0c44cd81960f5415a82b1054e) (ReplayFast.packedGroup 6 0xb1c3a6850d1f0a242c99942c78816094c05f80db06321f842c4867113460eec1f183510cc24ccc43085df120a00b40269015114a24541f882c706050d4620a87e10b1202fc33883e304fa09e431286a71f5a24fc49b86f10a16485c80a816306a20c0a312c5df0bea3ea4494893112561ffc41288032472188c00085250841131e224825301b60c643f086712072131c4409015121a20bc49b8ceb0236467c353802d0bbe32f21a9c415017e0c6433883e304fa09e443c86a521a624fc378850b242e058c1a8c35306ce0d42286c253017e036c18c87e10b1219c41f1874d237220a42869015122a0c0c1a9862488a319dc35b85ff0aba43c432780bf06321f843388451110224fc81c919f0cbb1a9c2ef865c8abb15744d14451817e268c228855d94c60f4c522445184a6036c18c882f0232046c01687e1121a1694a0c858907c643c4684809508a2143411081df0aba4b24480445181b60c643388451126e405481c830324a23e847f64451863219c48cf86a708a23e8491746778bfe268c4d0867707a6262a37dc4db0a3919de2ff89a1131e193c05f86b70ce2268c1dd83171382442c12a93f5116e22bc45a88d9202a24ec8d3916b093e177c4d689770aae197692888bd119917fe4bf864f0d6e17fc12987e1017e197444f80db063219c4352893f105e046c0168937202a236486f855b13460eec8f290e30cee261232ec65d017e156c4d78d0a8cbb02fc18c867101b61f844c289c3224202fc18c80db04a609dc13c86170cba236c418811b00ce0af232ec0bf0632036c33889c311020c0c81c865d0cbe1f842c483e304da43c4684840b0136014448f89cd0e9a342c41485550eee245442886fd0df6189248fc0bf110240e4878809b08160c6406d8671060617dc32e865f0fc216241f1826d0bf215543bb925110a2246c46486f3123d273645489a3077602fc1f1826d005a0fc491c8757103a246ca2482c693871974129890d105e23648fa811b023200b487880951f7526164d189cf07a22912458c65f063219c412980db0fc216241f188b7115e243441790152832169408d811920720c0c3bb802d012617dc45889148bff02fc35b83190ce2193c06d87e10b12268c1dd83e32886503490d89c127ce442c4df865f0eee22dc45788b5122a20bc80a893b0bfe240c81c849f005a024c458c71922e9193e05f86b713460eec4bf80db130a193c4588a488c9f261405f897f01b61adc32789a30776500c45889cc930b193c4c289a307a227524c2c64f22ee271a2bcc579098211d2327c64f12fd25ee0de80bf01c6163c4d183bb04fa09e44bd898b07ea22dc4579217202a48740b183030de20d4c1b389849367188c91980708c9f268c32783d30d6e27f4467c0bf01b6268c1dd88b08c9f1adc32788cf1366456c52c49b39456163c12280bf01b619c43ea89f7142609a63ab81bd080a45e4134837b135201d450489f0919f193c0ed83d9134522c64d7921a8c9f1adc4d183bb017e193c4588319048a0f144d98a8514a2298c3f19409098215cc61348b193460f344d0464f92fe1dcc0ed89a3078a193c50246b7a1aa286a33bd1a722da45ac68a9251119e232440d88bf250a149c7f6464f817e19dc2c789c7048a28ac4d183bb07c60f644fe838f03ae0c543ec9199141a22dc45788b10eaa15648bf88ad11b2405448a89490f0e1794897916d22d617f435b864e932f270c4cb4b3b94aa06b259bc4e302ae13e2030c0611ad5015602a8204964f03cc0144b0f89b646fc2b4938c91fb06fc86893132629150e0df82490a8517e62548253218d10763aa8421083a17e423e896711fa44b230fc61f223d2c36032802896031d542aa8915120a168a140c26f0501230e2af85af044a46fa313c3d70415189646186fe8b6b189c2da8624959f00bc9544acd8c165042557c4e50d92051a00cc01921e90bee00c82fa9553006466b411d803204721edc01907b5151e00c85468ecf00643b34a8f803233f20eac01903a92a2e00c90d6838f00640e34a87803250b203ec01900f92a0e00c8f64944300645104a7d80322ec2340c0190d0129ee00c920e94f300645ff40e58032039253bc019241929d600c8c5282a700640a94a718032470a537c01920a105c600c817085430064150405580320152536c019216529ae00c8f7a94c300648144a5d8032406252dc0192015295e00c8f8094ab00647bf4a4f80323e0a525c0191ee900a600c80288bbb00642ee4a4784c645c2521c58120ad290654480748ccb1dec3324a3d898a4db251dcfaf07b1214e09686bb10a5276e4ed847293731f644dc449f8ce2127a073c3ed01cd28e61e18b3a946f1d8c981456584aa159251ac0f126f527b62ed89ec94631fc48a74a2f8fca4e8a50fc76326991c0e1288c308dc31c0c3704a17843633ca507c21b1a75282e00c82f5017e4222504c3e125e52806124907e93f3094c961480784ea201a4fac3691d9127b63868fb493d7179c98d464f84e6193a4f4c7dd23d9168612185a093c703cc9ef49df94464c3a4edc4790ade11924ecc5db0b9a1cfc37749d7817e275c18a83191495275e61980be93a740544af49d182b642124dfd10b202e0c0a1d2c35304410b1e1d282c7074d26f60e6856b224926d68e385a49363095c0ad820693370e1c398448584b646f2163c2c71f3d)) (q (ReplayFast.packedGroup 6 0x203c29b8901199e09e430482390f8a23b41b186c90bba143c20a822b0a0a0abc0d9843d0986131415092b908d20bba150c553054200fc23b42a1847214dc3e2836302721edc2ca859302c20f1c16f82a11562320c6788193194d0b7e11e823305be031405748ed8aa613e427b889f101e14dc4808ccf1eda0abc6628d431a0e322c65d8193009a00c494888ec920308e43db822b0f8a0aa432182b506ca06cc802904e901f203c6a588db1a85203e2a984f709f214dc3e28239051a0d947b68d07118a203c1a186fe91fb40847b684f6919f181c218489f8a6e34423dfc50511b646d4913475985e60bbc16b83d88c3b17ac30e46658076058229bc5370b2a165c84582ad25a118762a985c90eb1170e96a861c8b8316542c98597003600742ded2c108c914de3df8d59199e14dc38b85c1119e264c48e8fa71f1a170c2de8ca11abe33bc23182e719bd170e96a88b08b8314dc38b87bf199e17046628d590bc6264c490892d1a42357c3c08fa9254e23a229bc7bf199e356433285c106d21f2411e85c30622331444f8cb72576352c3db822b080616442ca8cef161606a429b489f9ab2178c96a86d70aa616442ca822b0466052401b82071a4233bc0f2807519262d645aa8cab025e27a229bd2d5198a322c2f1804b0a6d170e3df889f0b86356426185910b2a352c63788c19abe1a6467745c3913e1efc2e088c1029216f46628cef19420b9c2e148c19ab206142a98cb709f22cfc6628fbd1a0d227e69e8553094211bc25087bf0aa616542c9859708f2110c21d80a300b231fa3dfc7c50472154c44f84f9167e0d9c332873f0bd61efc6279317047208ac1c682b70359227e460889e91b714147f648c18cca13cc6678d431a960144300850508422314460880f1012489c6838f6d06821bfa44fc5c11a5e181c21b8433204e011c69e8c8b113e33146af8c8b0bce3dc23bfc5910b2e4c22332c8db0cca154c69784330efe19da46dc8cf11b6359420485530eb21ad447e8601199d23f62f4826f1abe1b7c4a189130c961934474cd352572337a46dcd5f0ef63592467c5c1198919de2a986768eff11e43ac85d50efd19de219846e8ccb33bc2e08d591aca19dc96a8d5f0d3232b433245c388d2333c6ac8cdf05ee357c47489eb247d17062e182b30b8242ba2e1c2b30b86170415888cf11b608ac11e82e9023e322c2a98233045608142c8859319de32840f1810715562a942aa8aa691b708ac29182b30dd208ac15885c10aa608e42ca87c50b2606b446d48cf8566170415885530f7e08e43db859504561f142c98403035a233c49e88db871a236c1b348cf84720ac411582b30b8206b43db84030aa608cc10385c30f7e16442ca859315f6233c61783b511b7408427c48cf990a063c69148cd8c621772458c03715dd227e0878cee90f301e40144861862e4fd2418c16b0bb11fde21c8d3c8eb3140495984f68d9f206456746b9830e300233bc5e10bc63322327c6b90d76350c59f8d068abb29bc00c44b784da2ce42928b3084db149c962426984963c0c9478118801b1aec2f2877d0c9a1b7c4a18fa702520032079c0ef01e629c20ebc5eb0e7e32ba0c3cb590ab22fd2089c97f03ae09a4515826d1436268c1e989fd07ae271c1dd9115116e20bc42383cd13ee06f412880bf01b60f8c46793c70942086c25480b10442284c0f48113226e061c4d4426da30209b2134c0bf062a27f44d28a2a83af075c05f897f062a0c6450d84b713f9075e4bf90d504d215740eb826c874b22d449d87d50ce212a4a21919f11621a9a0ebc0bf01b611ec4d183bb143627f433887d504a2444c45b88af117222b480a903912be075c1e580d513ee1d5c1d28a0d0ade11c21d2c0bf07c609f413c858b038a245411083a50de2058c1b389f083af1dcc4d183d9138e0e3c0eb8961225e2832134c0bf01b6157413689a307a20f1425b8a171436271c4fb86710faa09141348a130c4b12a426345ff8e9e0ee22aec4b304d912de13687f7096d0e961d2896a8a73207491c4537a4da00c442a885d10ae3e3440c88031a9a0d044d9450d8ae61402285c0b122b1134606a8fe0898f12cc753445184ae44940ad86ce8893094c08c43518ab223f2136c6b704da12844cb8351131e112489889a0889302fc338868d0faa408c4eb902304fa09ec8b9933b212a25dc3d8822312f60ee44c44351817e19c410d84a10632129c8988a630faa0d448118a4486a3268c1dd940906a222ba1a9c26321290d468988a6306a228c452f435184fa09e413d933b212a1ecc3d88223044a0d9c1dc8a3326b628fa136c9a3077602fc1f186b70ce2193c2c487e10bfe19dc18c80db04a60b1c136940d2436442c4df88b7115e22d441790151276240c81c849f005a012c32685df0bee199c494893112563e9c7c68819104a200c2d98d4d00e248e431181bd069e321a163c25301b60c643f085890ce2236c4688883106224dc81c8303023604648cf86a7009600b432685df0cce24a44988fa71f1a206441285b31a9a01c491c81bd0f0509b635b85ff0cee15743278253017e0c643f085890ce243c4684845104da437c87185370a720d4a136c0bf098e111c224840b01b60c6413682c7206217e46858ce7120a00b402685df0bea23ec3338fdd12521d64a2484d10a810b1e05f84c704a60c642ab85370a72) (q (ReplayFast.packedGroup 6 0x1fbe0e382328f9f04e40144499837e1d5424c47c980ea4e7c58147c586da01d23dbc1d50a9911d60638475015a0bba2a4c7670a911e9e0ec82328423491499e821089631a7408590a911c212c23caca4f0a391e162a381f2833b192c0ce477f9ffe1192366c41906751b2e7f8911d20411ace01987851f991abe0ea845b015d1aae0e98679839e00a2331c5ad0b560894905464f844e19e2308d0d5180917f69788ffb282d17a683584728b87136c9d4459d85b6074c8c6405f8912422a02dc05f00b608ca2cbc5e11f11165601d852c87931d941e487948b2714ac3ee932b1f6e04fa2c8c0a90465161e38493508ae308cc0e3852c8a431c1c3a54061886a1482023c04700c114de0238acc80ab011c02a4531808e50ca296c04725b5141e023850689a7011c9da44b7808e1b2a23ec047285d111e0238f6a883b011ca1e419f808e067a20cc0470d99105e02391d2881f011c30842df808e4092150c04714c109be0238fb884db011c359423f808e3e8a11cc0470f9d08ce023823e84570f5c0e685711b29050e02386cb028507ce54387468367011c0f992da823f0f0c87940479a96047c045822b0b22165c5f1822b03663594327811f008e35443db85910f8a164c11c8d3d087210d46ac87431a5e178438f8a7f046631a422384671a6908e60d98d650c9e047c11c8d2f00b20b7c6ac85e10e3e1b744a288030b861a5c6af4239845611f469a92b919be357c2ca85910366359432782730bca1934544823388121b744a1894b122623e420b852c845706cc6b2864f023e1edc3e2822b0e2e1d0c3f784370872247c6978d3d0b3a08cc11c84a308fa34d495c8cdf1abe179432687a6847316542cb8b190a4e2f7a119c11f0b22165c043826d0efe50fc55e422b823e08ac21b8439123e34bc69e859d0472021c1368233258d09b60d98d650c9e31dc02385950b0e164c25184a508fa34d495c82a119be357c65082730bca19343318929126224bc7d387ff1226209449a85b30bfa106420b80bb0dbe06f420e8ae4847334f43e487b70b22165411c84a30d5e31ba11cc5950b2e12da115c1b31aca48d46ac41b3808e354411c822b04da06cc27a81ae836709b40c280471aa213bc6a1811f056206a46628cb7025e00dc647883710b617a408f8d4b04da06a465b82b1198a06140238d5109de350c0978c8f1066239c01b826f036632841508d35081a16542cb84371a5e14142698bdf0a6e103a136c1b319420a8469a80471aa213bc6a1811f0b2216542cb8d4b0a621aac21b84390ffa34bc69e850508fa09b462046ab8b2a164408f87f71a960ac466280471aa213d465b8d5925aa1aaa298c0471aa21fdc27a8cb70e7e14c23fbc7f71a951ff60d98ca1054234d40238d5109de350c08f85950b2e10dc21c8d2f25b234f23fbc1b319420a8469a80471aa213bc6a1811f0f6e16543e2859716ee01d43a584371a5e14145ef847d0fed06ce0238d5109de350c08f859509ea352c65b81b3101e14c421b873f1a5e344428287fc901f06cc6a58b7700e91ff60c88b1a8d572a2445841b3808e35442778d4309ea32dc09780330366103408f8239045606140d7814f056220cc41b8cc510b609bc3fe85370bd3243c6ac4537823e10dc6978051120114c66ac92d5023e1edc3e287170e9622c41588cc48367025404988e8823f322c6a581b30a62064c6b2811f0bd2480c5ca804d192d14c66a580471aa213bc0d9811f006214dc6a18531196e205c41b8c948a6321bc4438c968543011c2358d50836706cc6a5423d90ae200c65f41b3991634440d9823d008e354411c85910b2a08ac03a8a8925ba06b211ecd11036601d438f8d590b2a1644544811f0bd206145ca890083671c5c0d9873f023e00c46b285e90c9e487a08fc11f198906ce08f87b70f8a1d0c407818f03663312119c52500e906ce6ac8ca311fa49b208fc1b30f8a047c3db82a10d5506ce08f85310b2a16440d98233047a08e41158a891a251aae3a380748a63047c3db822b200a06cc150811f04721edc3e2874700ea413c68d8365055235620d9c11f047208ac0d942a19916047c68880471aa213bc6a180471aa213d4150811f045608e40d780471aa213d465b8d4b031a325441a881311ea21bc64b8b770a61047e677823d0f920a9418882b3199e35643db811f0d5623045c482f705ca337a08fc2b3191632846ac87c9047a1edc115811f19de1aac460892b820e2b1248fc4091a5d24061568cce91fb3fa4476c031252d227e34c8c6e901f011c6a884f5196d19de54d8a990a4a2a7a30ec011212d170601d808b25c114de02384f51aa10f1e5ea8bd70aaa2f72023c89f008e35641e38d4b0e4e01d21e3c0470a6e30f20c3c1870ab615545ab42a1996e00bc64540478a6e08e42ca87c50b2e227c15083c70c3a422c21b82df06ca011c40785c109e6240466286771a96322c0c9803100e119de4088129192e341c6a183430b6d170630e82df0aa613dc2e08676901f154c2ca859311f918761508d2e878f0a842a985950b2632c400e8d2f05bf16542cb88ce8543227c29b85530472165411587c50b260a8459f836305be06bc658812b1a9632dc683819116260d0c66782af0552322c6628c8f1922326216fcd4b05421f1429b87b709e61d1c44f922b1ac90a866a58d430c3a154c27c84f7113e) (ReplayFast.packedGroup 6 0xf045e447c78f761f0c3e389448283050419d4cb796b630141e08bca995b01d458c837117a132ae03a8bd706da2ef2653ce871b1a041c6dd4ca58fba4a34651c7dd0e51328652d8792993b29540324c99918244ea327c0f30c9d16460528590992f03440628a54992b49bc17848278c96209a649cd99020e3732648c2f71559323e17b92fa986f30dc55d40c9846a03223fec2270ff9323603a8bd706e22c7a645c0d526c12a6e1228a9a9523094c1248a9098d3156463448878dca221a643c0cf018601f22a2c5452041321651091f89907261417383b498fb0b5c2ee448b891603da63dc0a305b2196a63bc06300f931c60698044961b055c53c4a83815e2a0c5864c65a48e0a12629cd91031e37ca4b4cde518a625a24f8c9f10675318e2598472919f233c21e4c61844e433262cc42b00c9315e33a876a92d33a344b48dec92bb14d45454109821225747454c5591820d82629c193032235f2137c6530cae09ba626c6070879311e2599424988719bc5f14c3d8ce2438a57ac9f106792bc63e191a08a8b13f42a2850095c72f241df8c008ee31cf423e8770906f2bd441b8af1094e315241bc4a309522b8a3b8c771106d30ce7e18b2e8adb15b42394b2f8d123c52594cb290a4a2cba11dc42504752a161168a848ec71d8c98b4c31968e3a9a598c3d91d2907ee70a8e09166238420fbc1fb03ee08ca1f4c3e913e2464a4bfc7c312fd30be2e2909a985301f4611c7b307fd2bd657a8c71094a31624f8c13d13e11ee63f887b8983b2c9457b8ffd162930665778546982b0f441054c1195862a542938abe967b0bbc59e82f298170f4c1794c099e922ffe34c8f4a938f38e474087bf1d5105060a0813d138e0ce23d3c9f500e90f961f283f9078a1e9a5d9ca411d552ec61718816975f0bbc17983cd24dd2e7e3168784902711cc409847896ef18b42a34b6f878a49ba32ad39708f91946328865496db0f442424b578ace46aa199c33306cd2d1e984943f157a128c5614b3f86e201d259ec2cf07b12ce609c935886ff1fcc384837e966f0eac19e4b318f7e385a577c6570ca620da240c3ab0901252e1f4894a8bd3173c2e385e88c7f1c44389863f11812b9e22a86a88e871eec3d8874295cb49bc46f8b4495b713842a449479042251a566c2d5005127d64fa8ec51d221c7c7494aab8d021272552ca6f06212a7e6d980331bd12a66460807c951f289403a4a8b911a3e74928437f86fe4f72542c2250405263e2cc898e888f0abc22348318a4e20c22a1c5570a850e9618d83a4873b128c1ce40cb8f3e032a4bac22712e92126123884894b3093452c42c789520b1a53fc56b166d006690c801885f7171c17d4a778f3e29da535c79f14d526963ed89a48ed7092482945c38ed6170a2cec0ed0b390f263f683c8946b129c878417382e628d21d7c6d1075d1e7e3cf811294c7020c03d8089022600a2114c28d045129862c690648a1315642844a5f894e3272013c3e3004d21262c5884894b319c46304a5184e65122524c03518d5291618d940c8db31f6c36c4a3f87c22b6a510c27d1441028605082e724ee00a419ac1cf066902a605280a9033d28de1738472931b039c4c69236946749bc23945e98baa17a2515c47308ca159c23c4a1b98022f5c1e18b58942f0d8c9c18a5694270bbc17083ab85de0eac17941598fa6056203ed38300f928361e68ff10cfd28265e891a716fd281617193bc87730b541dc49fd97ae2c7c1b58bbc93ef0f34170433593460cd41db49f1828208ca409c81305dd27a65eb8d171791275e1c383d8866b0b5c19a83b493ab496c15e49cf949e147a4e6c0a905c125164a28238931311ac2a6477f8efe1772407c7bd0f2d18ce0b58632881f1eec4c442298452103a2a5cd93101e3b620eac1d50a95032611680af14ad030606080c913990ebe1d78141067d1b361db81cf0d9a0eca4e6c3e914ae00a4119814106cd060e0c1823281c7038c921451d8fbe4f420bdc17b0a39271e1f38232938710ac01446058c0a1c524e0c24b154d26ce0b4924f1e0526be11a8227035d26b623984790ac22d124d4c8c106cd111e13083e51fea40f4223451d89be1472274d05f09d247124d2c7dd0fa631c24d0c5eb08fa1bba223c609088d265e27b813b2711264e18382b8931f1f342ad855516dd1d1e3e187b50e8d262e3b4876d07b5262632d8a8e91d723ac91349858ed20ee24bfc7bb0cb623023b7c76f2601060e00d818292f7115c4354977a116125e24b8fc292df15fc23c496188fa245a2c3c7f30b0d20ce41980749297230411c48e981e223a24a2cc230e1e17724a1cb1f127b0dbc5de492f97860dbc592432b9e9a3ba47688f490656393a48fcabb152a24061b58ab691fb01d45928f03178523e617a80bf151514de1f58537203923d63f38a3691d329c40d6456d968a15b423c48e18afe13da460c7110e1a177233bcae70ced22c617a80bf0d0e1a0c2a389908cab195411c48878dda177241bc7370e7a08e20c1c021030520d60a38a0a90672c845f78cc717f91ff65458204882f105c0fc81f50ff920964b79334901f064c407481787fa0ffc390c227235d0cae39085e10655204e2b38b44901f06346fb4207845e089c10347458f761ec43a247fd830608ca19ac3350bb90a8654382a0824f1fb40934145828a13fa3fbc40f0545)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x270e87b90388c4f19f45314585a7fe0f5c06a82f10b0a189c2798f7d13862d144ffc4b308f1270e06a88e28e5f4bc4295872e8f231ccc3b0ccdb13850cfe014829d067d1d162f38c64850f1e4414387610ebe0f6a143c7450f2100d601a924d050d086691c8e9f254d03fe10c80ff03dd174e4ff8af2893b174c24e4e33916e0fca612c4b322312f6e3848bda9597093429486f706e23092334c1490dae143224ec4bb08461184334849c8ba712ec21187b50f862b2a0cbc52b049e174c0cb48cf919e110a718c03f0076427a717c64d0599389618b93bb093d388e18b849f21ca442a710c2ef0cfa0b541ec42938c020a4a3c4c7d90f11203e3da880e824f0f4c0934aa98c6e2aa2461c445146916be2af84db118616bc3dd933e81ef00c4900405380a603da088c7b30221387e1e882f28fef08e41ae87f69c2f25fc1b34c21848e090c58b460b8c1640220accc2102b138560f08dd085270bdc02882929c2317dc14a4e0f926647dc2184ca18c5a4f2c16f45f1934617c46504e0d854a0b941854e099d5a3d3c34c8f50975f2ebc23b4e05a2be076269dc27900c600a266bccd720861bba60dc6e927f9021e0668086982f498c95647c59a7601d212fc7c5177d03962b3845b08ed021e043825f02aa057460b827701c9305e12f815502ba039413d82ee8f271ecc3dd8f9309ea1e4a12fc25f25952d8652a8a71035d28ee8fe8a3a8db7306c5b08559182d17862f086da9c072e34602831717b937f65ec897117f90ebe1d789f08db71c7c36d468f8d1e4c9a006ceb31cbe3a040068eb09537090c54d4df785ae0bb20a1c14326aa13b26f9c7d70b4d19d633a85a09bdf39e40498dd098f731ec16c82f09bdb384c2f18eae99b7008426f89ce985b190c2214537852e439a251c4a3185a12a466d43118a6e0c426f2c011003a36b266acbf30a4e300257cccd515f1378e759922b1d1137869b38a409b7736ec03a4c418b1216342c78c40845308a41514ddf86862eda6ecce8f1d1a166c7454dcf8952371e58f893d00e90cd6010833505c1045612581149b1b020c15c4cd3857610e415c49cd8f66334a4b9cd8d17ad19e61d889730cf10ea66498eaa830706f41d440a585c2273405281829b772b0c2928abe9b6b3c6c7668f191e221efc7244d699d663a249158eaa815302a45384b9f950e2e7c3a54d67865e35a2641c5e327b2188a60ac0c9108108c63218748836708c40d94b2d81aa3052552c76919051f3e3cf8aa48e1f1c3c59645218fe2148217dc79f05f50d3e13e87ce84b30f7c1a740a184f60282060c259018113a62e484e89603162c580440f8f86103a24cc559093106ce11181b294c30f845304509848e1422634cd67058125ee259897a96f3298c21e4b758d1225ee6d6897a96e331a45ba8b790aaa2dc2032c43300c92a361598a8c9b630aa42214dad884e3582539c3ff14e60ff26bcc3ff07fa1ed49044209812648e46bc82ca838f071c1044c6d82be055c0144c6998d2156c2ab8c6c9b532d545ac8cc715ed369e3e48f6f06324c126d2c2ad0556110a6bfc191032635fa548c24f152136561c094049b230a5c8e84d779aee01d243cc08110f11f1e3d987c69b1b094c55d417d80f60a740be89e29b13094c9b14b9186c20d7c3d98b909afb0cec19a83389af7110422184bb08610afe318829f057d35de5bf8371160535d65a8837115ed2d265ec837116412cb6214851a95ff2d2457f83c3165935b60c38bf29ad71a044354351899e0d426b4c9e7005129e614c8a789acb04ec3ca47218b561c842d6498594d60c2c11789849ac70b3c98c4d53826a055c6a94d6181de127268acab51a2a2c226afcfb11765356e0418a6315af0b44691497b805203bc4bd44a389462b5a6accb471e11355612d8a429aa70e34970930c8cd3089c3344d5199fe26326a5c3fb0ff52eee37c8bba9a8729ac8aa8d22879f0c2c1e7830c982b160460a4d3f830e2b2267dc33119f52b5669788348947128c56a4d3d931a3a5269dc52517dd34e65d08ab50a562c2269ad3e30a01327664e80289a632d6455084a916b534be53584e51a4534ae5a68af7266a2d62693ca6b238a348e505830a98e714ac60e4c6998d231ca690c2990051347e5db8b15266a2f224eac37b13a9346e3ed86a48e5b1f743964d19a03a0c4268bc50109ee04ec8264d158a522ac2689c0c71a23034c01442a184f60a6c18382a09a1f0af41c1925a9a0f2f5c18d8bfc961b057c5864d038186033c0144cff807e4e249708137076133f602182a519c133ee4b98cce99eb0a5c15e4cf3a52a413409a836699e3099c4d4838c906b0c2c117823510692d0e113820286672d0c1994cef888612342204ce7a65e0af2671c8b1061933861868a6b06161f0c3de8a0b02724ca2568ca0b061d0396072909891d30c2c113823501da23a2199ca6b061608d41998a0a8947128c2548ad099bf3db47f784f899bb16044e846d38da613da66dc4a718553366338891a99a312a44c74b2799a208e2077c0ef164d335e83e91f9039e4f5a669c7b50c293346114868a8da345247bb86d123ad333e52b8366999b4e7428c4cc99f8e35da662c1770a3e25163d98944997b2c5459283bf162d2b8e5718bd6928b1eec3e1894493e327c419c93970a6127c61db86cd045e4e5c4f84cbb9f2e1bfa65ccc0116b2) (ReplayFast.packedGroup 6 0x207a037c2b11b3a3ac46ff806f01f2041c0068dd080df37fc2cb84f31e8a0ac415982a51caa27540378dd103ff0334006406f9b3a3d4c2fb804b016201bc178881103fe3e347b68341235907fe76a8f531b3a012c03788111f1a3f1417a802d03fe02547998c9515c9165e6ff82b11b3a0a9472a8eb105663d4c7ab8e37001a37440838f4b00961c7c0378fab0b2d275617189d5056236724eac9d5054a39524eac2e91ba20acc7588f53009600b473c8107183e4ad240fc88d08d23cca05bc02d020e02c473c8def256a4a7c05b40bb903e02ea2f2c5e5072a1924429498f931e370a4d9ce3508f1263e6ee877d1bb523a66c2818f1d3121ee25991d48f2f12cc5ba43038ce20c0a357ca5b0f2d13ae3de846b09d635c2011c0230d5d13a62ea84e8881b268c43d41ff881a07fa01ac5e70069174600a8cda803f007c47445c98ba217220d9c22f03650ee60e983b89313092454d498384aa166457e80871b110e6e6578cf084b30e6c12c43e587a20f924aec9a319f50fae4ea82c285430fac15046cd9a1e0b0a1f3c3e70d991abe00d86ae89d3176c274495b8fae2c02474c0111b5917262e48ada919b0dbc4d9441f9976107a077c22721f603ba447c56f01aa2db243bc6e928390df68c58ffd120e0b14421837d05dd21be31d88cc9003090c1228247152d0cee52685dd053e0cea3e6c27b23fa49bc0ea4793960a0d3a358c6eb0c6e1d222f1ce270bc63cea2a8c2f313ee0bba0ced04b175a196a01ac0952152067432580350ab244a229ac8771f5621ba288c04d1ee10ebe0c980f687230134400922e8657056c04c4275931e2dca0ffc275251102161fe86b107fd0036174800d18f207fc042813b161507fe01f82e9001a266c63c903b05160b9408981ff08d613d4826846d06662904195433399b61eec3e1865b0f8d0cae63c929506660ac415382b506550cce30e8443056635e4467408581aa0ba400682e5007e0ccc27b8f6d130631e44cd903b05164354089904d026a04dc04282b3054a0ac41e783af0aa22b6478585110a6a0e4472c4551826a336c9bb8793122d0e461c88e788a6b04dc089803f0aa20e447398e750a6a39da1c8c39105ee2e645cb8b9b160e14ac6044551826e044c7278e511ca614d656c87810d32336c0ca87930f9914467208ed51b163b4c73286990bbe323a1d7ce951c723a047588e5f04ea19347578ea91d5a177c2fb840d0d821e047ee40858c3a3db44c1903b14e6511461786ef0aa20a8c9bb83af0a223a3c7428e3f010a377a288cb71030e2d8c4978b8e875f369c56c8efb1dbe3bf47358ecb13f61e04447433398f20dec82a8b05252a06961bd8c23142d021674d8e850722398a006c085054a0a2c86a82e5022600fc00693191c1a288c67e833314d60c3469192ed01aa08bc27a8f6d0dc63ffc6b88155158d0036815808505620a94159828b21aa0b941748113012e0694288815b0342069c1c5815511d2134c538853512b64bfc22089e3001a1fec1d780468a6b025c9fe857f19ae13cc221844108d238140234511871a035460d8d50834b0a9417282e90702035467987931aa10216174895d0a2203540428e95160a0ba41728cff252a00fc4c686e90f26285c061d04f1d110216089803f010a069403b80c716c102164ae82e91d2a030c17487930a220b9481e91f90a1e458427a84f310da1ba406a895d21aa4f4c4f4808508d237647fc84a91d4d02160428ea51d52397c29a925111963a0440492ce810b3a147318eb7010a3afa061c0c701aa257417282e9022629c403b903d1d2a263406183b092b7245c8218d3c8a23257428882e91d423a1c74c8723046201d2288c51105d24ff4061c139007e256c8a4833d131a030c4f6495b81aa0a2c17282e902264a545ce903d12b5144617282e9022600fc4c486790a2233fc1d880772079262617493fd1c2d257606390d526320b94089803f12ba262411781371a420c2a4aec11321aa4c644ae82e5044e0c2c14c8a709313044c86a931912ba00fc52a80971c2a08ca2a8c1130ece26242a8495da1aa4c6406a82e514460a2c1748113007e4134671895d1b6a1e4c9fe86e514d6336c1548c689b6b338c71e495da09a04dc09d81350c3a2c1494a82e514460bd414582e9007e0a9c6708a6b061a13d43728fff26ee35c478a8d511db636d4733895d1db9338e82682e5179a044c01f904f174e391472482a719c539265118c689c8b0a2c154862f19c20bec2a34e3d85ca0ba46a88ed8801b003474a4e1781aa263270ac15514152e7601f8077018e0d3a585c0d52099256e1db895b0ed23dda563d04d071a04d470b49939616021c5d08ab10a4a2ad2447c39117391d6e4478d4c86531d6c1948ac6860f0b4418387c313260a2403e495b876218a419885dd035f0a7c64c41a382b6095c043811307960b7483980cf14a905c612b815b034606bc043811302e1068e0ad8e150346256c2834e15810e044c53a46d183961b441d8495b8796452a4a2ce151bfd21ee3559058838f0f444d1825b02be31b406181c6904346244ad451b928a146a064c0c912fe0d9211ec5e3047a488a2d9c87b12bd02f60498f8b104224b42d980bd07824a9a640c5df190138de1588da2841f1d5c1e0820e9c6b11dc2598b44992b11042448442990f035464a847698cb1c246438f211081)) (q (ReplayFast.packedGroup 6 0x1b3a0d7c087022617142e781ae83b3175409d84f109c207643bf847691972ae45508ac31ffa2b22464c19b1601213e80283ff044e213a11fc03f047e34ea2e3c5c50b8e2aa2462c98b209522fe2929418909f0b8c185484d803631da2e8cfaf185d10be307842f0ba200a2422c2fb1531209e7158f2f1e96209c6cc420582b608121d6c2f305de0f2c10083ac907f2abc377481b87560f622cac2ad21cd067e0cf826b0b29202e03a8d1f128634ac7fe892e8a233aac7158d991e96324c2888f24901301d45ac852516a91a063408052865f008419782e08fcf26cc17747af879a143c50647a387060ae23c1cd871c263ac40188b268ecf07143ae86c084533e1ca0c420785ea02fc537405785760b0c02b822880ef056c831883f040e01da2cecb2b1652149c2958c34826704cc2ce468f82661a3a12cc13304b11b0609990b48b5f04cc3c1458f826624622c6c1332439162e09988448b1304cc5f8452f8266213a110c1330441139e099880a896b04cc42644b182661eba257c13312d512ae0998966891704cc48d444d82662452225c78d0f1608e21adce13006e37a20fbd16f0226325c0fb428781163a5a119c7e7050d08166b98257035a0814117807680b708cc02d82bc84672c1c1ad8233014e122a20dc5f51c7509de2e187c6843f375434c8dd6842b177c97d41339a9209dc6968a0f086a322420d8133031e16342c4852f119504ce65a8b8f09e608545078d410836232c4048133043e341210ac21508da283a13bca0f083609dc464441b842a11a42258d5c84ef22fc507841b0962355a10dc5af0f66086a10fcb8f0a1e3db42c7858b0b1a162427991fd1f86316c25a8c3e84371ec45634215941e12cc2578c9f04ee283c2268cb50436163c2c58215043e1e8c2c48c49039a1b0456f856f0986082c255820518a20eec59a825b18560c6ca0488b7105e139c08d46c184ee1624257858f196a021c0448b351912139e0c78d48895f1304507444d996a13042c7858909662dac0f1858f0b12353c2c58567189109de5078c9f0d8211342578b8f086a32245cb926d198609dc02185ef08ee1224260846711ba310422d842908561d9c273444d90aa22f42268d3309122e5c2c785890982130c6288b991ab91b066968a0f10361b02258c4b11189206e40d88c58872322240dc02d009a12c4462881b250233b2360cd5708361ffc48e85f518723572257c4f5171d04ce3608133095d112e2258d32971f2e3c5074b998d3233b25cbc4331aad2e3e2c7858b0b121304259946118912bce3e391dc8963163c2c6944a82132dd409181091d1236f46c78ee91c3a3bbc77285e70d3a12c4039852b15e52dd62198e891b7a363c0838e1d1dde3b84288c5e70a212dce381939b1a111fbe12b8087022641cc59d407f84a2501a03bc087022601fc03b87ee96db133c9a14b6386d22a4a273c02909ce1eda593c5e7224e0a12585cf930c2a1aba583cce705851e663b293168b231b5c3cc4097812e164228dc0970a351fde04b87f69603025c6504af9812e30620a1c097028502a604b80a8814b025c0524af5812e2c9a577c09719891dc604b877095b7025c57a426f812e09ba56bc09715dd07de04b81f68ca3025c3284655812e19524d0c0971341258604b8960882f025c20b405b812e016a2b8c0970ae1165604b8594808f025c0234055812e0152298c0970a6114b604b852c89a7025c26944b7812e12da23ec09708f9067e04b819e8833025c20c42df812e0b7a52ec09714b909b604b826c847f025c11f4239812e08e2119c09704652b3618d84a927cd2b1e8df84db27d12a8e2ad82492316404c62f4a9b812e16441704a979afe367a121c24326611fe60ad87f894f3004c0108852942f004c50b4a5587960b3c1f482ec8f430dc485f43e9854a0a2c144875a860f03a43cf8bcd052e0fa416887a114960c1a526c64314991e163a586390f09293606587488fdf025c12b87ee942f008456b485394f2006208fc55b023d209638391be8ea70dec3e541978a561dac48489510ce22434482855b0b121f6c1b785ed0df205a4412932b243a3e3c2ce81970bee186c3a988529047208c29c49fb802a0cbc50b43b1876226324fbc2cf255d27c611d8d6a93ab09ec5664769a4b63f0c845460394420a7430144639f4e3e3423143359346177417087690669208659283c315ed1d6e1678d428d670c6c8cc45418ac2291a097c5590eaa06fc12388b7108e22b40f681ef225a150409786b28d1700fc23c460385ae0b5454c459d87c633621d8c2cf076208bc41042eb8bee1d6a0e7c9a3059e16741db82eb039e0a244a2802883a7074c4c683bb0d160bc20e9c98d0776034c04b87bd0d160edc0e981cf04460ecc3da87c3134600a44a289f10c0634a24a2c2991a45019621c80648d170b3c16b93f88c07180c15982ed1bee0b3c3454863870e148c48b481f8632036c2244801812a20122cbc80115462be207cc6f90e5902ee82780871ff102de3e389ce80df02dc73c80f905623674037802f02920a9472a804b13aa3c3c1728dd1128a02ea05bc0f90562367403782b31ea60a9472a85f700963ac44ea8f0f058a0bdc95a886310ca135c7c5888d1e66119c7a881e5016e11a46e840f985663d4c1528e55056236747588107021e374479e82e51cf20bdc95a88651f16) (q (ReplayFast.packedGroup 6 0x2ddc5d941238bd615248af862d185d00ae01f8479007e048c2798043002a12041778027005610cc4d985331d5e384c7408ea9182e243a091c03f0086048c01d868b08ee10cc02f82bc824700fc02184f709b61f9a013c02702460e0c0ec42a1933215fc43b41d9804e048c021803b007e005c00982a106f633d414b85370c6218ec17d82ef0bba0b3c1068b3d110e076447042a18076368c013803f00864354179801305de066c1508fb104721f441d6812307020dec00a8109007605242cb82a3057a0a7c021803f05de048c01d80111b5e3f0c5ae84f113650a8e1bd838116122ad41b48617055a24cc5588d15250d0a8601f8043004e0eb417781230076005c1ae870d0e220dec15e863b10de41ac471875882132cdc2ea8a12804f048c021803b007e005c00a801305720b0c14b86410c8618ec7d8802705de04242ea85e9166e10cc7e58511098a264c2238ad882130bcc177819b0972252c2a887fa804f048c01d804305720a5c01f83ad0246101401d80430586190c32082b9052e00fc00b801305de042401386590af21d62013c2ef0aa20b8450980268247010c01d803f0246057415082a3080a0b0c82783068547048c0ae82a122b60e32150c1230076190c97f4123a1aa057401f80430542048c1c68e1f05de00ec15182bd05e60f141e982c5051a38c40a483a10b420ea45618a91183a01d44668ab687430bcc1c682bd05de0f141e98e1f058a0eec1b483a10b4312846d243a1857a0a3403a83a11a3e31cc58f8ac30b422ef2151c15d007e048c02182ad0546439c17d82a10076005c0098a2b086621bc6f08510854700fc021864105de0a84718803b054617a4219815d0a221824340cad31585182603a852b17450a8e091803f00860a8400984b902ba0e32150c643008600fc177803b00860a843668440854300ec02182bd024600fc1678305041a032c17993c90542275a106c017002600446364123808600ec01f801105720b0c30482a30a7a1a040438123041a413c5ba46818a7a00ec02182c3007e0c1c340815d26091a0601d8043058600fc183853d0d02302c0ae904e8d0300ec02182c30c76004415c8609054600fc177830514ee027429e86410d0212dc3fd8a9309e2004401d804305860ae430482a3007e0bbc16782c5060e14f414684790942057440546818076010c161853d007e0bcc18380110572182415182ef059e0c1431d8a77002a0cdc1628641051a1a0423c84a102ba057c405468180ea080427a83d9022245944058f6f0952250a29ec03b008614f22d0c1690b150a8616982a087670b5c1d9458393ca3e6c6c0407d8e1201f22bdc1a703421e7c0ae8a7102aa2452119c6e90afe08ca2afc4a1185914f632182c28a5f3c7478f8f1b1d321a6413a4513844e50da271cbad0e0906460c8922c899b14bc43f83008993367c54b8c52810301e404086aa890703348a340eb9306261c5b24027a632021c7018369209e35dc03a8fcb07c61f4c5a48d750ce20c5c6108b1717a614a40b586f709062f540df875512b6009c64680eb17a1120e0438483191a168448488f10ace145a241c55f23fa138c52584c8874f1eac39888171b4d0e8e0898a6f0d010e866988d2a861f2b642028d14860f190432181088457081c187421b88a62fe20e2ce811d5638e475487bf1d45054e2af821a827b035411540e982a6120c60240c19e262f641ee8d9117de0a5c590824d02d603045ad8307158a439c09e8bcd17ca0b1416780dd17964efc0de83a704421e7471940c1852e0bd405f81c501d2160c3e192a51a52030451e41c5827a0712143c585180907167898bd91642093414b82f5017e16145e682fb180a0b141678bcb077e256445788a507460c948c98c551ab63a5a09ecac50a6e2f9406e8f1317b209445e682cf179636445f782c5052e0a1c2c28c05077e13345a483a100ea07141ea884117ee3fc409e856f19911336a018b470a250a1e562853717ca03747898bd904a22f341678bcb1b222fbc162829705f61e7c5ad93bf037a0e841438c9887432f641ee8b21169205ac03a822107aa22a41d04307929a0c1a241c38b0116190c1188c610dc21b9c53b415382a614f45fe415382a6120c5ad41538b32021c35b857b09422d1c3cd84cd26ea379422b81528af70e2c497448399ee50841c58087158a287450c857b0906465c5e5457b99ee2f641e185990716021c2508b47099a08c489181490dae15ec5fb448397b20f0c2ad87d9010e2b148c58dc1120a241c6b188d11292288c5f280dd09061e1c36b87490e8e454c18682af18c1120e3d2875509062fdc2228b32862b0c54a04451386d22a4c5ec8087158a500c5fe82530b0a30144b5892f00ea0db45df82971b222f3483d87c5058a0b3c1928df30a262f2a497c0d515262f642c28c0502e22f2c1df875728062ff43f28087158a094c4b38907129224bc3c386d7046125ae2c28c0506d22a4c5ec8087158a500c5fe825317124c6406d8171179626e48dd88b7016224344b3d40317fa1f5c2d2892f8aa6114248dc0dd09cd1f7e3ef87d918e924661388dd291d7022c81e459d8b3a31bc18d8676881f103c39945b791d616da48ac09715a100e601c803d05e503b60768a71135d0e9e0de822111520e9a3fec22f0ff9237606d811b21b6469a367c3c313751716916885d0016) (ReplayFast.packedGroup 6 0x1fb431886ae808f11cc305848f130a0b6c515401185664c2c3208010804b3aac0fd8eb11bd217146c340118e7e17ac01283d3055a0adc37786c707f6268413389d907f21e9c30b8011046a011c63880cd0a3646c450b80b6819b1cfc01283d30bd61e9c1fc861713b20fec4d082b7055a004411a8047275e159c8ad8bb31f621a241858b4505ce11cc21980cc808f00ac296401187a6456c37786c30d8e099c1e283f90a3e004400e804705ce2a6c59780cd94821442023c011003a00541e986ef0d861b1c28f915b06f61b1461783f9098a0da436b82ef016203340a484f5036614b43db80d7008e10f42508469061229047a58f47104e1a6c5b88afb0e5e1d1c9ae86da86130da47558ead0cee2dc457d824b023228944d28c1310561caa066c8351abd00461fc8011002e344c177401785ce025c0148017008900461e98267185e0fec2628011003618744f193af0676159c56a830907c9009639f85eb098a1e9c1c682b7055a24cc3c782e7004a031c06680d3022617346678a5708d611a431f88c107360074a2c8cb0804b0e3426282e7160a00ac5d5861d004a333c2e6863f8c7e11a421e478f8e7e18c415682b7071a17ac26287a7278e0bbc3c787ab160a00ac66784770d8641aa3d5d3c70e7e17ac3d58baf18e20bec50b88c1199d1eae9e387aa8f1f4f1c262878f09ea1eae02286ef1c421b0c66747a78b0217ac39f85850dde1b1c27c873f0b0a17ac37782b314d203544d981fc8f4b2e8455a8a8115611e869828dcf1edd1e7e62a904e8f1319bc3c4479d81ba19bc80691328f2f365c0c68df88f2719c43c4c7db0d4d07a62ef885081f703ec0f4477584a626d2396c6f906de1cb23b6c1770d451d860a48d948eb3190c1c38a668ea33cb44068e4c8e8f262454889c08d07056c3a846538d221dd425744958fe6194a023c047092a10c22e2c5e7031e17149f640f1908e22b46728c07225d03b6341915301e203b2341c6830e8e1a1c2a34389878a0e222dcd0130b711d0e3838760849b093466692a28b73091c2ab85b88c6f18dc8cc421f9b42041c10f4741882a21ea39cc18902351c3633787e1230d1c2e2ea833105c11b9e0d3826a89571d5c89d907b0de20c9445384aa8dc306f43ab86c08dab2ff45e58b5b158a301450e919681133d5c15a86d50562022c118840505160a9c37087a701123dbc7784089856a022401e86990d3a3c047ae8da7074e10d41718d268dc30ad47ab86e11eaa1a6475946e19ede31bc77446d58562022c1538a930ac64a543708225279a1ecc36a83fe8dc3022c15882a70ac62a4c94a83fd0dab0f149dc46cd979a0b4442246b786162bc418644dd8ce221821aec7c7016e235c26e835c8d2b27c4555468f82f62de233cd0c323b5090e1b782428caf130447246558bee3202329ca870e9502fe17a80bf14f6112a242c0d5090918e63598637a62644ba31ac567239118b634e87888c13257c3f483008c0b193491f8463125117a606a85810409176e58f8af70ab62c922e6c97f199d17260108d64835b056c12b81ad0fde033c54241fd85da07f417745c7808e11020cdc19b06c916865ec83bf1795165e2ea86050ca115e622b8c628abb00a414c80188aa3022c616421b8966086a2a4c5cd0b8d14f6254881e8a67179c7e9417f82fe3162011c0111289004e009802289d31c2c27443b38eda0eca270c6e911e913163d78cae8973004442644b7804227ea240c24d0f41007e00e801e88e3176c2e441b3807e06ca0d7c381035d0cee32a85dc84f309e419d4391802a354a199c0150665050e25b8142867f10241c8427d84fa0cfa20cc4b308e10f6e34a868e875b268c6b340ff848a03fa1d4c6b1173d0e864d1867886bb1e7c2ae43378e1a2572183c27b15f102a613d80a885930b243cb42df844a08d456d42c3897618d2040c08120790a8e7e887b521f22c34596425f89823a9a106c61d00561e4a0f9c639279107665ec8b3f1641066e83d870d2599044612f8bd882130fd488987de811f091c1288aa08057083400bc03f00860bcc01d8017002a004c008815d005613d427882ef011e10f4221811103b204240f9819b14660f1416b838d0c7621bc46086d483e7004c16981f3084628aa0f9c60700221654218410988860eac1568109066e439c7e188ce83b3044401d802b011e110c21e803f00860bbc27884f505e6005c00a801300221d040f983db03b210641d5810918660cda0f9c6530cae0b7a0ecc739002e0f6c36a875f1316275a088c03b0056023c221803f00860bbc27884f505e6005c0ec857f0bd204420ecc02b004e13d46b4408f805613d4013808f03b207cc21987a683e70764047802b09ea009c6f182a283b314f4047c4b3098600ac2bf803f00860bbc27a82f30076004c00881d9011e23241c38b3c811f11043a18991011e08e43f98b3d0d99076601580271d5613d40ec8eb3246a3aba0ecc02b0afe130c01f804305e613046a5802705de13c400a8011086607642ea865305a6195c59b87f703890766219802b004e3aac26084f102ba005c31d851b1481044631b83db03e61fcc40d8110805700fc021803b002e00ac0ec844105de13dc4d9847709c2196443741d9805600ec279815d007e010c013801705de07644d942a3808600ec01f851083b30bbc22085eb087a048c32c8af30982)))) (q (q (ReplayFast.packedGroup 6 0x393401b8e7105ca24ac6e44037a536118c442400d89063a9c772803700da365c0838dc905d2003463c8797174501b677284831d4e0a9c036802598f2266c1ff83fd004a369a01bc4831589000e8a680370006085624193191d4d00de21e80031e46120c75380371dca0ac415b82ab070a0e1c26b8f3b0bc6393465f891d0ffe408c7f6850305ed00de4a9843d00063c8c2418ea7042a3cec2fa8271078a01b471380371b4e1c5c641403786d2000c4a783090e2e161c323826f0a1e00dc6fc430986d210142418ea705ef2b6479b42719e46085479d895306d210f400184831d4e266c1ff83fd1b4e1ecc11293cd1c4e178c14188571006135c65f421592a60da421e80031e463a9c1578e4d0c02014410a83ff07fa00941d34215856a389c13d82af1c9a0da42028a930f96120c75383c5042a37e401592e102c2190c8c98da6842b09c401b86d50cf60c6417b88ca80db3a9c15382b505d20b8c7268f3d1e7637241488e7080073a9c17a800300da3cf415982b1054a3cec26b8d97042a393216dc2b5087501b6772800323aa0bd4791848302263a9c144828b05b60aa415a8e4d142e1b346cb804b242221a443288191f16222403682e51a460c2c535830d0ea208bc275406d89063a9c6e4901f020e01b4480831c85b73c8c17a80031e7617d4753843f054e39349088f8d123a3f3c79e429385ea0b440518e71111a3cb2001ce2705ea3c8c7538f3d0bce000c772829305560adc7268f3b09ae4c92149cf231b2e10fc84e82ad10aa4c8c72640039c4e3cf42f382f51e463a9c0018f0907de0a0c42a88591f1a2224908831f1c9a135c157843c8007389c79e85e705b60bd47918ea705ce39c432689eb0612365c19a82af1c9a18040288293000619ea19acf3d05ce39c43268ea7247e3cea184c06708790b6e8ea881284f7179c79e426f9e464cb479d407380e6064c79b426d946a45f481841fb931a1d6c98c41d7a76e08dc91e41d38b56144c2d641ad81b60c642fc4173979644fc5fb415987060a7c2714123859e1dba079c4c5288a32ba066c39f061902de75384c9161102ae04382b9001a06c2050cb5115ee0dac5a6409f844222041814047995e099c3cf40258f66380200bc62f0e6a1cec008827b04de1e12008c09f00220e1415b8017055a13d489e80ab004a0c2c2c089f6804b02ac008873f0c8217ac05082b7002e13d482290a709de099c0eb8385055a0acc7d8835b0b020f6455280250866011a055c0110e7e028415b801709ea41140eb83850f7a0ab41da80ab21ce3ec474a81ad131902ae05087bd00221cfc32082b7002e13d482281d7076a02ac1c285530566021c08983690dae29d42b3898d1e1e3a54179867d01a611b459d8f090482128c57088370d3a0562055c0a11b7e0042050c011013e0d4c0fd409f8afe005e00b903f013e005c0088223045a1de204fc0110bd61cfc377886d013e005c32082ad0566021c08983690dae332c0508f9305da19f40558c4521d213e4069846f086610e4399913d167640843e7824120c21e940919276815717ac318906a814300442f5873f0dde027c00b82ad010e044c173878d0f160adc1c0886f14d644f405080a30b2e05fc2658d1081430adc39f865b1f62048a04fc2b30022021c089886f05de196423b401989661a5200bc2ad0022021c08981a90342069c0ad815d002e03cc4f1826d14e2027c4ff4017815602dc050801102aa056c0d381a1035213cc15980870226006423c82ef05e610cc0668173002d0066008838502ba05540d381a109e6190404381130e7e134c0148019086622640b98992803300440aa815d010e044c0d081a709a600a40ad8641070a18c40d4873f055a10f4215805d13260c2c17d801905ce221c0e98d58815702dc0088641010e30c405b801102ba05540d381a1035219041568087022610cc05584d3193a048c50593f903f61b9443741fb8c82004439f89a1070a1fea055c011010e10cc0ae815502b6069c0d484f30bd61cfc156811308ee048c05580e5193a08bc2e8877e82470acc39f864504ce1dcc3c140ab81561194053826c819b11dc32c8a9b23fa26ca05bca47002102860088a470022021c0d4873f0c820ab4755815d02aa056c08986d70c2e0e145a380a11e6e285c5058433193902860438b4717422ad41c0898317263292008c0a10982028484a80a10bd61cfc00882ad016e16a499d40b7a076268c2d685ab044a1fac1cd40a18bd61cfc3d38011019a0acc1798641055a18c40508433261607ec33e82ed08da02dc09182da816f1cfc05b826685b7268c2ee82e1066a1b245749389189d048e15980cd01420044179846d1e8e11a42f5873f0f4e1904156863108664c2c0fd84a113460da436b8617124a177436386c5024621c457d8b710e5e1ae20fdc4a10cfa268c1b486d715fa0e347ed80d31d56295c3d289250bba1b244d440a1a61618c415682b70c82004415980cd0e7e17ac17680a120d625b437740a19e6e10f417982ed0baa1b145a3842721ce034c05040cd8e7e033415682b3071a00440fd89a305e637dc069833710dd07ee39f80cd055a0acc1c68011134617ac33e82f301a6295c1cd857f1f264f841b340cd80221cfc05b90a704ce1b1c36182b3019a225433e9367086613a40698a2a819b1cfc8ad8a40816f00444d185eb0afe) (ReplayFast.packedGroup 6 0x28e08980a284234c2c108419582260652327c1130c9d0436089810c8ba74c2c2e9402582260092023c113008d1c8e0898790861f4c2c187459da61616720fdd30b03f502de98580b68e174c2c3d046e7a6161b9a24ac1130929020608980808dfb044c3a140ed822603b22e4c1130b911a0698586808543044c150455d822615721aec11306b9023e985808e8467044c11946d582262312075d30b01d51b46985935487474c2c1d146cd82261ff2207c113081d1b0e9858d3e885f044c217419fa616067a35ad30b1ac51abe0898d0280b74c2c02d46ad82262c2a13bc11304ed180e08986028033044c00c40ef822603ba355c11310dd1a6e08986ae8d2b044c355433382260cca345c113199d032608980c88a37044c28d4053a616014a33ed30b1b75050e98581428cf74c2c69c4679822631b233bd30b12e519660898c148753044c1d44645822625ea320c11318a9075608981d48c7f4c2c6d3462ba6163452310d30b1a61187e9858ba28c0f4c2c56c4601822635821cdc113073517ae0898aee8477044c11d45e38226221a2eec113193117469858c368b9b044c54145c582261e522ded30b168d16ee9858c108b6b044c4e745a982261dfa2cbd30b123d15c6089857080ab044c02a4587822626622b6d30b130d15ae0898974823b044c08e45478226151a29ac113150d14ce9858c0c8a5b4c2c558451fa6162e82289c11314f91446089873289d74c2c55a44d5a6164c12266c11314e113260898a6c8947044c52e44858226296a241c11314ad118e0898a4e888f4c2c4c0443fa61625f2135d30b04d5109e9858a9c87f74c2c55c43efa6162b221f5d30b15750f969858ab6873f4c2c55f4395a6162b0a1bcd30b152900a6089802886e7044c2ee4367a6162ab21aad30b15790d469858ac486934c2c550433da6162a9a19dd30b1581044e9858112866f15ac2424335a442251c93a432186a2147a022c3df00890c7e5ad8a1d1796315c602431d93ea0492185d2f112163e1433c430982d21bf422686bf06a90bde2ef802d0a690b2e9f98d4c814711bc23c80a30a0234d427b868b0052109c2de42b980ea0db45db42939146248a0cac1cd104a065411290fa85230f8c266427b8cda3f02138c0db095e1b04441834912bd09be6f68eaf0c42249c42f890f1c2508465648ac30aaa2b02043c0870226008400e8b60801f05940b3800e840b0b3c1e581cb231e1b445a141b588da44720c8c7cb07a60a94176410d85120a2c14b86cc80e7154c036c0d5040901160de8220807325dc92d403780560112018ccd5164900963858c7d0679003643491ac8017024c315911e800b00ac1a74003804a000c002800d086e365c753800b1dca00440da82b31c4e427442e8819055a0bec50b8e4d0906044c43788ed1e6e13a40c780271bf1009600682f5000a002c77282ad1c9a00440da82b31c4e3a9c00184371b2e00c4025867b0b76427442c892d1e7e3cf430389df1ee2041c6e482e71f4a3c22005c003000a003421b8d9705ea120c0898ea71a6e0da401282a91c4e09ec018909d10aa216c09488a3006e288c169807310de3cf479b8107021a040435a8193075e3724005804905ce3c241f7837306f231ac37c87230e4a1a4c79f86c91d9e0cb41ca83930d8100de0018005001a10dc6cb8ea706d200941548e2704f6427442a8fa7211618ec0398f37020e0ebc6e4800900160a4c01b84e9004e06446fc40378006001400684371b2e0aa4713827b213a21547d382f50c0e120c0898a770bba0c1432282cb1ce100960018005001a10dc303848302260ae48738a1705f63a5c14485dd0eb613a400682fb142e000c00286071a32277c3da82e505c615b442789db131a3c22006cea7000a120c0068641263100360128369001a001400184831d4e190421b8d9705723cdc22381931745009679b8ea7000a190424193191dca001415b8d97001a389c7538011036a427442e8819055a39340258acf1bf24b940838dc901aa00ac5ca81850c86215447386410906408c56c8bb525c2140c26f8ecf244e3cd2006c005001a0acc772400d800a0aa47268641000610dc6cb84831d4e4c6400682e905c637247388107192100361b48024800b1ab475384d7000a37240068f3b006e3cec2ef8f3c806f0bd475380371c4e00e4772806d05c63cf4738861f0522041c72682a71b2d01b67728ea71e120fbc5ec8f130e6231e47b7403785ea4b7ca18885910ae0fb44448803064249942da81071c9a1c5c6cb829705563b940458210800b003417a8f3b1d4e3cf401b806d05ca389c13782ab1c9a17dc7e7891d124e3e3442f8005121d09be03682e71e120b94713800d059e3cec75384d71e7a177c17a8d97006242746358857100618841f685bb0b421d12036cf3b1d4e003426b80371e7a177c17a8e710072389c4f5853280730ac41528d9725f6393201bcea7001a135c772803705d20b947848a7316cd00de7138f3b09aa389c79d8ee51d4e3cdc39392311e79003610a800d1d4e135c00183eb006e0aac92d87cb1526101401c82ef05da02c41e2805997962d6c6028aa317f900e6001805900da3c2401c867d034a288465b4037801a3a9c26b8f3b006e3932036cb6f146d00de79e8e270bbe4994493885f09a9003675384d71e7a3cec241821507da003415882a51b2e)) (q (ReplayFast.packedGroup 6 0x3bbc000800306260a0c42c8857125a200ca2a923e80033bb477786991c3a0c4c77684351dc23ba42fa8cbf047a24744938923124237c43ff885f126a24b448780010842141477384f109e63bac778877b0b7e1782046cd8f05863a2404682da8587363c21a8ee1054e390c02884b308723bb477785df0bea3ba474486991f9e181448e89211cd21ffc7c6892d05c6236c69286ff1faa3b9c17a83411dc63fbc57242638dd21d2201bc853051200da117c67101b60f8c12993330b9630f43308229120a2444034806b202a40e44af864d0126086c05eca51017a14e210dc5af09ce08566a6800f10d102f606d80bc8373012c03840bd837a06e430440718c9a024c01680711566204440a8fa7122602f41948e2e803f086c2a983eb042a2d44122801f045e2f6433784a701ba15cc2bf856717ae2f745ea87e10b4a360c3aa81bf122210545e084cf04c60b0c58b85af1772351c5e9816b21761cd41ef8b7f178a0b3c59e83e917990b0e10d857317ae08545a8822f17b20fac00f84a70ace2f542bf8bdd0eaa2f0426785530cde091406e87e11b06105413681bf11322f4c2828d4508fd098e10d822f17b20fac00f84a708da000a10dc21b04c62f74161821516a2086c5eb83c70aae2f5400f826317ba058c03a822f17b20fac22284590e1a14ac2928b1717a6103e841868a878f098c5ee821b045e2f645eb801f07d609b422282c388ee03dc4b6426384362f5c10a8b51003e0fac1178bd90ab609b4222847701ee11ba10dc3eb045e2f6400f84a70982000a10ac2630aee2f5c2c0858507d617a458b801f045e2f6410a83c7032a2f4c293821a842b098c2bb8bd70b020fac00f822f17b2085413642638b0201d4a0183eb045e2f6400f85e9162e2f5c295821b8e1a0856222883a82c7161c43b40f58796237a00fc22f17b20fac00f84a109522f5c8b9822f17b203d403a83eb003e12a45eb8bd11a1a2f545a88265058615cc58b8bdd081e15647a340f5845e2f641f5801f09522f5c06cc4a11461007e5e8821519f2130c33b8bd7045e2f6434480f501b22d442f48b170966311c43d801f0d0a1e6c5e9841508ae11540b58527266624244788515099e19e42c0854709f5036638b822f17b2086c131816301b1098e117862510f5086e5eb910917ba08bc5ec87e117aa1d542a184b31bd5085610d822f17a2098c827841f17ae12ec29b8214883f01d410d8bd104c62c5c1b7904f06d24bc4484890511e2405425e8bd30a32107c29b822f17b212941f544bd845e2f641f591d11b220a34252426386d2098c5e9842302ee22642b58c2484c701d426183eb06d208bc5ec826317ae22fc292890911e214dc5dc87412005098e51184bb04c61e6c05684c8843701d45e8822f043612ec24e8ea717a64d3c29b90e723aa2ee4146841506ae2274479851906a62c5a10dcbd100ea2f5c25e84c321ce0a3410d89091136294c5e983570df5086e2f48b51045e2f643ed83eb117e33ac5e9821b17a9130e11784c2897b2f4403a822f162e12f45dc853709874d3c26344bd86820e3483c44a596fe4d3c90a440f8a5614a45eb849d17a508be89a8bd7094a15b207bc0f709862f6207bc4b317a219bc1f580dd01aa2d4405884a1097a2f5c3f0846908da031c0698677045e27e46c180f7082a15747a786430c7601d47a38e2d0a4a0b942078bd28abb185c704422f97ae156c2ab8bdd17aa287c23881d1045e15746808a76897b2f5c3f0868d0cee0fac5bf934f233a342c338853d0ab6155c414882f17ba0b1c5ea9015127e472c504865d207112961f584a5095212f237dc5371771058e3b783eb01622f5c5ec84a90cee4d3c07e887b17a219bc3bc8bc507be06f42bf82a108ee01d4222870d04da41c4292855702c62f4c37d8bd48ef30f343b281ce8edf02c45ec877917a21dbc3bfc2a100e91de6259896e8edf10541f580b117ae1f84254867701ba19bc6848d8311a2154c2ab890517aa22fc23b8bd308b210a4345c5e31eb518961f58bd9082a2f5c3f084a90cee01d43128bd101ba19bc6c1855b0aae1a2a312cbd707d618945ec40d997ae0fac60d83bb079a2f140de90ff0aae0362345cbdd01b313845ea40b38ab640c4483894910862414452891109521f5c1ef8897233606f462f87571ffa02cc3c386bb100e1cd406c84e6897b2f6425e8bd08a6b2c1434540d981b2002a1f3c82d0b4908e620e823907ce0b5c29a462f9a0e0e5220bc15b082d021e1c18bda802b005404341598c5e0562126c3710499172600a85c880470074011412f878604ba1c8c15507210ec61dd83b08ea314a494340ef845e03ba2b6c4c30005123e14b87a3070604321a5c5732825027e1f1834b069a027a224d18510510cf62478644845312a4114844881d715b44c1833d01d51d1e66886c28e8b37146d58db90f7e372a1e4c57f0791172e25485cb2831179e6028a19143a2d6c62b8bca8a231c1c28844e387b234f225ec4bd22990ebe271854681ef38247a884330bce3d1c793804d01ee0ebc0c2818f1dd637ec0088996863f286486c8a2719960c7a143c5a1050e4f4a3a1d34b16411cfe463861e8e77264c63c860689d3285c53584e90512363239ac3e301b612d2399c42513991cae1308385011640422e3c5c71af50cf6128833c8d5b203c35647258556356a089c11310f1) (q (ReplayFast.packedGroup 6 0x13cc27a801b00c63ac47568db31c260a1442a88e71d523a0401a92271d4a140c02f406380c611dc244805f0ed202742bd8027160a05842318137234a1f9a01dc039002213d423c8435057900e627984f50036004402a82ab007606a4332807b0b8210ec09b85c9038a130417982ef136612448fe8a3b0f9a275c1f682f5007243547958f25113e3ca201cc8d30072026c05290a91492215460486990ffe3d0c46d8e52814b1d146e6409b9e963d1476a87bf1ca900e67058e291c561efc70c401b807213cc27a815b0b0a004415882a50bde006c2bb825d024230bc1c6839b1f8608b42e3401b81aa167c02d85ef054a13cc06a809b0e7a1cdc37183830ca20dcc00d842d0cf1006e00d80ad014e0bc438784168137435427a8585122e099c99090ad0036285c0e3860b0ff6258202dc2b100ab00442204041a156167a01cc0d505e60f2c0fe81f900722b5c18384f302b60e0c020870f0149010647c80ca8073035417981f903ea07f470f815709ea056c008838d08f211dc056805500b500be34b8eb080470bb400ec02f05d2008c60d82e503fe0a2c00e832927fa1b941158a6b044e08d415282a7052e06ac061401d80460ba42bf8f93018e00bc60d804103fe0074014809b00720acc15a8d290362030a01cc2e90082008c017857f018e00a404d8f930516306c17281ff007234a47448099209d00e62bf8f93101e4ff437282a5056208f47f2803881370a2c3e587ed05660a9434d842d0d59007617482e5004600bc0ff809b0afe203c60d8041003a10340758ccb0f9640d43f6837b04460894298814709be2eca075d0d500460ba402082e5003a103401781ff1bd23a542bf8c1b0b0a02c49e989e90fc23ab472f8ce903ca02dc753807501ee2d2c1a48b4f0a7a19c406d8399105201fc114871d089902de86a8620813744c4011402f804600bc4b6802305d215fc40782e5018e4ff4017809b061a3e4c02086e50bde07fc05b80eb0c2a051403d8a630e4608ec5ab8c7e828b110c075c2b5189902de86a857f1f264ff437285ef090a0dcc80d931708aa03ac15982b5013216f405b40eb8e461aa204dc2a71b6100be86a802305d215fc407804127fa1b942f780c705ca07fc2348039005e0a9414d9445269d00be9fe85ef0dca15fc40780391f26306c186802f0c62185439184b321aa13ac36b85850982435429684a10a3e03ac540843506d231a201cc4850cb60dca017c57f101e0c347c98c1b2076332c3e582b321aa1284391873b09f2133c86a8c091065008e86a82e500820ba40ff828b0742031c06a802f00464d3c01c899b084d008e86a828b0652008c0fd898d00520a6c1f54039a1aa00e421b81d901aa031c1d0828b05ca010417481ff01624d3c81d8c7913360ff41ff82230f620edc14f81451852026a0a2d0d5269e31e481d809b13da0694377814504f90a7e86a934f07fa088c1ff87b1076e3ec463c903b016211ac32d809b13da30a414f83728137435431f8ef700b100e686a802f03b203541d0828b00820ba41548428805f0ba417283a103b210dc0178003055211a42198e6d1c8e3c1c7c88f04805f07fc6fa8f0d08720a9c6c9802f1e1e1a642ef854b000639b42348fd31e0e24a4498809b1f4e22f440c8e2f216e113c942838f05ea11ec01c8f0488733c3421c8f0e886f0e8417282e905660a9421b8f0d00de10e673686051c8d10de86a82a50082076406a83a105160ba4214c1ff03f6266c001842788da4eba0ecc4a1151a435406a80c707420a2c02082e9084e022c15382b5085207ec74e81d91db110a686a8427018e298c250828b05d207fc81d899b07fa16f41118225044e10a46bc4427a1aa035406383a105160b9402082e903fe109c2af8437207607ec9a7898d0536008c1f58028886f4354250804103fe16f4511934f1f620ff46bc864504460894113842988d620fc00c84e509fd109e2508ed9185a43546fa8d93031a043c04c84d50a66109c61482a91d390c4e86a831288430c6c1f7441fa1aa4d3a1d0c04105d207fc06380d5074215cc236846b083d0fae34a83ea883f43547538e95083e1084546844301320a9c2de8e891af2076656e807d03b110867538eb10d2e3aba20fd0d51d4e0acc15a81b112d216f46bc85d1143612a457f43a185d23a5406a80c705160b9402082e903fe0e8423493af21aa3a9c4cd88e5131a286c94987471d590e8628084f90d8e4f6c4cd898d2526107c36584ed003a0e8220fc6fd0a21106e86a868087d745548d48372879f120c1af43c7a1aa0762194c3cf054a29ca189cb8d07de0c6460242db80ce0002161c3ef072a0d247fe83fa855f0efc1fd428f81aa4b8429a42838bee106a11ec42d0c2906d61c6849a823b11a40da40b9851e143c3a4408da1aa119c3fa84670886022c77b843b1dd202344458749010610a438384ef0b6a11742a3408d8116119c77b8ee918de159c2118b4505de0a9c14584e90e7e1a0200bc289005100066c78001002e022c21c808d1dd2000c7778e890d3a02e4321914d0ba5023621c914d018e3ba421b843900063bbc744869d0c861a3c6374017811a363c00080170872000a00bd1351c3a12847448405055e390c08e8eef1dd2312c73482af0ae6005c53287210c5610dc331411d894215cc286807b09ee11d408e40019b1e02347448eed1c3a) (ReplayFast.packedGroup 6 0x492064c28b054e007401e81b501920bec1ae85730355032601e812502c2171424e8435135902a615382b1209a356c549841e80f301e405440898116023417180c9056a0a9c1588231063a01d404483232326049440b904f05b504960d981471dd1022615a82b1063a0a9c6ad841f047a0222064c08d007a2ce403d89d527850236158808d003a00f409284fd1fde0a9c14591d10a8a0322092c22b011a00f404592e1257e0804369408d811a0ac415a8124811b0ac401e808d011204d415a89f5054e0a2c56a841e826b023404482b1056a27d420f803d054e0a2c670408d856208fc15a89f50e2e00f4153828b19c2107c153803d0516338404582b5056200742028a930ac6413468b81471dd202341998134847f0ac401e84fd056a022c153828b1a5e08f64fa8717083e158c0a38ee90e3e3bb2115c01d05e100be34f802e843718441f78c0109b22fa20ffcb1f06f212a402940fb83b20102022c847037a03ec022404989521f84675890b12763e1448288a5202a24440df855704a60f8c33880db0e6a0c0c81c853d035a467c8ff80490bee024c05a85df043601c20fec0d51b6503462ef806b0431031606880c50e4507ee2508c8a83f310545b941f588421842001c02b00064eb20f2d0d5050d076686a85e683ab435418f41c7a1aa1d0a0b9d0d502e5071686a92f68367435418741aba1aa16720d4d0d50e15069e86a85a0811343540444109a1aa0422088d0d50221068686a83a681d3435407440c1a1aa03020cfd0d50d69060686a827482ff43543e24179a1aa37f20b0d0d50cf5051e86a863e828b43543174137a1aa187a09ad0d50c0d03de86a8af481d7435465b40c3a1aa16f2056d0d51115029e86a8adc814b4354306409da1aa4efa04dd0d527a5025e86a84ea80df43547b74063a1aa2d6a02fd0d5177d017686a8bca80b743545c44059a1aa2f9202ad0d506a1014e86a8b20808743545f74041a1aa2ff201fd0d5143100ee86a8a1c806b43545fb401b8562006c7518003006a13bc2bf89c70d920bcc1d5881b06f60ce201ac2ef006a0b544d98b5714c500d623b82ef136649bc5ab8d5a80370ac40088eaf1d62000c1ad828304de1a5c753846908da13e475684c106b6384c03a8a890072136c0c34003803600d401f84f300824b8402182ab0006014c01d81c480a713cc27a801b0082187401a803f00860044001843b08d2075426084b305562c140d986eb0dd21b8c1c3819f00a60e8c17d875b0ee100ee27984f50036010430e8035007e010c0088003087611a40ea84c109422ed42e482ab0dae015401d805921aa38246378f4680b3435413a805b15f500ee376803a80ab435427984f50036010430e8035007e010c0088003087611a40ea84c109662ed42e482ab25c22c140d9819f07220e342ce80530e220bec35b85e305ce0ec429740038022010c155801b008200d45da84f5086a01540018aeb11ca16ac3d9839080074354001846f0b7a1094229845500b2178c70382751e8d016686a90e70846109422a85470c0d015686a803509ea010c020843508de004400d861d007e4b847588eab1d5e3ab4753869700aa01642de842508a611542f1827480b32bac472838c80ab43541558bb5026a00fc0bc8383051e383c63787b30695010e01a801b008213cc27a81ff002201540218ead08860af4309828d1d562ed4582861d007e02c42508469117607540c08fc30b6a496c1c687bb15d6289c61d8afb16e21b0c29586db197209a474a80d707f208fa021c03503fe004415e804309e613d400d80410c3a00d401f8011088611a40ea84a100aa2ed458281ff11a61b5c30988bb03023f0c2da925b071a1eec17a83ed15d630ec02c8e0900b70da45b886b90e5e14ac5ff4059a1aa209c13a85d31b3601ac6358e2c8087435427984f50036010430e8035007e0044221846903aa128402a8bb5160a07fc05882bd0c2622ec0c08fc30b6a496c1c687bb15d6289c61d8afb1c120162020c011006a07fc01f81a1034e06a40aa84d300aa34ec15e403b87a61fb435640358076016c01a403b806a13cc00d803b008206840d38381070a0e2c7b6891704ce1b1427a804300ba47f4856859e80bb006c01a803b008206840d3838507023db41c589170d8a010c1338011054a0ac44c683d905e23a547868d9305c201bc17a805e8087025c1dc827e808300ec01a8043054a0ac400d80110c3a08340b084f5026a0104617838700ba1b9c2b88063091a11e2031c3870da20bd41f483b113ae138c7868d9300de017e34c85df25f6391a02ec0350562004497f4041806a13cc01d801b0086058409a805f0c3a0ac4008804100ba15c202fd3770302245a02eccef0861010601a801b008618740b0813500760ac40088041122e4ddc6d74041974e0e1c616843109761b9a01dc03b09ea010201dc03b0dca1ba401a82a50562006c02e861d070205fc21685e30e2a167c22c8651168a1e34178405d89ea1ba401a84f30bde010c00d805d1f86017c24285e318760e342cf845d0999017e2e7842f0bd62c1202ec0350dca17bc01d8a7709ea13cc02184311e2a183c22582f10f9a26ca01dc6e50dd200d415282b100360044113823500ba218c01d820d071a33bc707403b899a029c2cf4039964e192c752403589ea11e401d82ab0b0600e41ac801111a6))))) (q (q (q (ReplayFast.packedGroup 6 0x9941bc85330a5200bc97c4085802a01e4250913107de1c5c8118a6502a615cc00f853322e60cec2d585ad06921ecc112832080f3005425080c3072a01e421193f71fbe10ec0bd843d07ca185c03381130b2607fa03cc0150942030c31a833b072a01e405185570109028e250807912da11142bf8015073e1bdc38b867d018618d419d83951ebe1a5c34e80a3121224144a888fb194644fc36b83fb27fa0f241dd906d003d028e2eb80858b0a02da03cc0150942030c31a833b07de1d54108839f0dee1c5c33e83950fb601e4042869d0d221df48368c8b003e02dc1248f1712b60fec1e28d1c810b005438b867d1e9501e67a587db0d2e1a44651858f12aa084c48685a2802b128403c80c30c6a01e406184a1002a108c7ef868e802b005418d825107ba0fb4254807917da2fd406187db0e2e128464580b7037e02340428b1f15123234350816b0c6622dc0818220811b0fb4237847312da154c0588a1b171502165fa844508aa18e4600857f0116110c21e86310bc6028a00ac07909522fd400f8085011a01e406184a100290236254807917da1bdc06187db163e2a24125816b03f602dc0df802f0e5225544ab88f30e6a14643a08b86810b128464586d700f2007c2548bed17ea030c25080b7048a06fc0428c01011a00540ff409f818e15e200ac261070a022c80280990c9e005421e87b500560cf4435408d8dee01e406184a90fb605ac017808d1e2621ec49e841511dd02362548b8708360f8c39a86531d6102161e993fc80f302a404f9131094e1f6c2508d0d0192094418d808514ca15cc0e989ff082a028c05886d700f202341268b5514722fca046c82115ee1264592407980f202349f28bea81931284057d023003d02a62b9809f094e2f7c38b84a10b62291c00f8b19195a0c6c2948acb02d619a446a409fa262129c250849d17d2408c00f917306362d4c04f815317c1027e51c8c070c6d02365f08b1d093a14a45f54085894245ca03ec3d3183501ee040906080f30dc458e402380460bc2037d07b22761ebc83b405781aa1062028c66f01ba298438081b70916153c46c88c2808f092c24586c1105e1ce201ec67101b60c641f1809f04e1008616d806f014e1fcc25082310c862eb423e904b00261ac421d823b0f36015a009c0670562000401080130e2e007403c85ef056200f4153808b008e413c26a84050f96025c9ed8267028e1f2406d871709aa01bc03381a91d4e10d428d8943144a172a023c35f0c820f3c11682350b9e175416c8047015d00860098717003a01e42f782b1007a019c9db84c5011601eca2282f1209e0f1c2998a21021a4f846bb85530aea06b46464013802601d403c82b1056a014403d82a70d9200742f7803d175a412c01082f100fa48f46be81cf04722734399841f0fe210d40618ea680fb210451082de804301e4158808b054e1b2401e92bf010a48f49e1802100f9021617180790796023466f85530109023603c82a7056a0ac45d6830d20960144364801d0bde00f432c807d0f72107402381590e6610d4061841f1d4d021603c82a7056a0ac45d6830d00a2022c3648067083e165c0538cdf010a15cc4fe40858b3217e413580d7028101462f787cb01e61f040eb404788ba0dca009c0790bde0ac404582a7011a0144009804719f2413a023c3d5172215d40234051878e0f540534013811a021415a82a700f6022c00e80790bde0ac40098585008e2eb482583d50b2e27f42548ea7086a1c14028854718f619e49c24051854e01e404585ef0562023404280130b0a011c15a83d50b2e27f42548ea7086a0ebc15380790562022c2f7808d0b0a011c04283d50b2e12a47538435003a0b8c04281db054e01e42c28e39011617bc158808d008e0ad40ce807b08ba298c33c812b153e0b8c1dd902d1d46397c20480511045004e15a82a700f6022c00e80790bde0ac401e826b01521ba4827810d23a20d7c32083cf06c208d42ea82d9160a1ecc3e1801900260bc40a1867e815301e42f782b1007a011c82583d50b2e27f42548ea7086a02a41d783b31a7902a6502869507b1023604282b5054e01e42f782b100ea1cc424a82e3033a02a4064808d08ce3822064ceb11d5e38e432a8e5e815301e415887cb0bde0ad40458085080a2a4c1538563012e01d424a91ef04821cc4171819d0eb2032406680a908b20602066c4590d85032622c86b88153111403384a91d4e116457d84b30152032406e8b80819312a408d85cb1052149c4688a35174902a625480db11ba172c2938e811c720d0c607409797620332042c2a701160ac404280970ac606840a382e30199025e04b810d209d021615a82a7011601e42f782b1175a412c1ea8085086a02a481187f10a420c4420f40a9803a11e42a98473088a02a406484950eb2173c22f86a88193107c053859713fa439c18d826d17a102a6046841f05f6439c50b8464811b12543ac85cf15cd021603c82b1056a098c5d682a7011617bc36b843b094202141dd82e3061a107c2028a93092a47bc3ac83c5033a090404484590626106c0c387d52882241c4a487870eae1d545e34089815a03ea042c2b5054e01e4158899b083e0bec1d74079807a0234044807900f60214970800505aa3fc48a04085811a022403c82a705620ad43a482e3063a02a40108d350276464c0648817010a) (ReplayFast.packedGroup 6 0x188a006c757037a0f7c006834d068e08849c8400d8eae0f7c257808511560d148cd4005944e0f140058369133648141ff83fd0046371c3d989e7044a0b5c1b283631a5212dc13c8005075a298c1458c708017010400a8a11142a0e5400c800b070a0e1c1bd8b1f00ea2ef412587db0df20f840b4800f00362f8c33780dd001a2f2451383c5170e106c0118eb1058a0a4481c92bd012221f4440901510fe192c44d88d9126e12c47df87890a7e1afc0f4400d872a006c5f180dd008219bc00c800b070a2c7c1bd8bbd02d20f841c380750df21f6c125800c803712cc00780b1003600640208015072a3a9c10f85950835003e00c8041002a003c5f184b31d4e106c87382ad09ad003e00c800b070a2c7c1bd8bbd02d20f841c380750df201043ed8395049619bc06e800f179200360068b59111e1d9c5fa400f872a00640058385163e092c0208015144e0f145c3841b0046112408c400d872a0374020866f0032002c1c28b1f06f62ef40b483e1070e01d437c87db049606f404286c118021d3c98b400b808200541ca801f028a1f8c753800b00fe0374051400b808200540a28ea7072a007c38188b711b21f8c5088a1509662f8c5a08b73139628d4026802d012a002c0068ab302d60cfa006c01902ca05b458f83811779002e1ca8a151422010400f81450106003400a8b871d4e12cc5f187e31396002c38188b711b228d404a802d16e6013406e80b104a20f7400c8221001e2d644028a5503822f22007c00d170e0e54020801f0e0622bc452801903b6297c0e4877317920fa459e400b8e0622dc46c8a350c9600b45a08b730bea01342ef80dd115e22940058209151601c40b2884914bd003604183950082007c38188b5127622bc4529015116e20bc12883dd028a00545088a150ce2036c48191cf093e257c8c8802d012619342ef85f7009601c404684e702d2003c006408d92be012c049802d0179020e0a28eb08037010400a839500ce006c00f81450fc6272c0518ea680370064020839501160adc1c3837b163e2ef4125801b08361c9426b80750fb6019c21a808317fe39ea041c17b1481006e00c8041056e005475384351d5e3aac1c380750556022c0098a410e3e05ec759862707a2006a022c28918e1006616d80c9018e2c7c00c804501063ba2022c041003201d43ed808d05b6363c1ca80c7163e092c0a480151e262ef41f086f902d22a4c51387cb16b22f2465c8c010eae01142c5848b1d4e12cc6214019811a190c00c801f23de03661138a4c811b0b6c06c801f01e6190c046823724b62242079c04100ea1f6c1ca8b8701b619c41f1841b018e2c7c1258149002a046c14680f30ea21e4c5f68939126e25048e8889b202a2ef481c86f9266e16bc1628259089a0c940db85ff1791046e020807501b2007c1ca8b870ce2106c0638b1f049605244af887d107a226c7818bbd152608347e58bed14824302079c61705b6470206cc395170e036c020867108360b6c6c780c7163e01ac1258149002a284450a83ed0fc61c0c8e7896500fe22bc0498617202a00644af808311aa05a410a40c785b6363c0208015142228541ca8185018e01d43ed80d9003e051438188b7115e22d44179015114a24ec0798b870ce2127c8e7895f2322467c30d8619037103ce06c801f028a0b6c1ca804102b62d640ae815501e6185c1648be325d22dca079c395048a010400a899505922f8a06cc2610992033420d8e88819b3dcc8b240c99dd237c46c781b1031e2c7a063c643003233dc00f40b7882a3424051c4b317c5006616d839500821c0c45b88d9011a1d2420a8d090d621b8c5f18cef0031023616d84408107007c0c28a41011a0e34041408d80820e549fb8fdb03f22f8a041c0750a52061452083950082007c38188af202a0514017818b01062ef46c891d11d6a2e1a041c39500d601040a28015003e1c0c45a893b116e236441788b3113622bc3f183dd049628547819337010619c406d879314b2473c8c883090442186c326809302622462041c28d00820e545c3934721ce34245f1402f803e01040a28395049606140008c8d13fa02344148f85202a22d488983bb005e306c50d848f170e19c44af828d0b023192017c7091a52190c00f8041072a020c3a58263180200bc3598bc916b20eb44ce408d803e061400089fd028a0e541258041002a240c82e8b870a6e2f8a042c2450dc100be1ca801f028a26e200ac085014612a406184a1018e1e6c5c380db0ce2005403a802f17da02341508635180211bc5fa87d50eaa160405b8245037e29845de8643046d031e00a807501460234061845501531fcc1c383a8811b128464580a3010a12a425080c30c6a2fd400a80750542300400f87e3028a02dc31c81bf088a0232051c01501b201d2042c01500ea1284518801500ea12840618395054218d41f7833b04221d5404287f3003e322c05b85d101e222dc4b1862d2215021600a8395094201d40618079073e18d419d82a107de02140ff85bb02d6028c1b486b10752175422a80190f3611bc06b83670b020f8c42580b68147128403a80c300f20e7c31a85bb03fe0a841f783950422093c2d18909107a44e40338c2c810b005403a84a10aa101e662384610a92144a017c6a3046a446a00ac0790942408c00f801522e60d2412391310ba202141cf86f70e2e)) (q (ReplayFast.packedGroup 6 0xb1429592f1121224144a88093051a01640318a930b0a0da41bd86110616017c033816901f217643be88e880b34054753805504a6025402d8a271e26439c02e805f00b20f7c0de8169123502568b584b300b1024e9788905202a015499a805f1e26016c06d82fc8123005c022c99b003d009600b801f000a009430880691336011403a4069807e00ec1e283d100ba2bb40314045800a005c00f802518f2014c29592f112163e1404980fb008a02440e34045800a005c00f80250c22011463c80530a56015404980fb00c64bc448388430076019c083806b00d232a40f891f1006a06340a581bb11be0a0419285ed00be0dec70d801d194d024e0028017003e00943088c7900a64bc4484889b122214ac3eb805504a600fc01d81db15260da41bd805f038e0f840b48fbf020201ac03483370bb212d40968035038649aa022c017003e0eec4cd8075008a31e402940458776008c0128017003e001402a82530a564bc44848911107a226c04980670202025403180eb008a289c16b83fd07fe41e411182250f661ec402f83b51a520d9425b833104f21aac9c0409595260da41bd805f02d23efc2d783250726101c02e4093800a4bc44858f85120a23ec484883d0a5606141dd80250c22005c00f803f007601540e3809101d6076c549825b06d24d7c0cc821d02ce05940a48115016200cc10582030aa6073440081728123008c02a8a2700b6036c1bd811507fe02c43d982f31a5212dc042c28913a9009600b801f000a015412987cb00fa332c2c2836900ea014c03187dd0a564bc4484890b122220f47c28025008a441c0cc821d03c20452022c05502020dec02f824303ba16ba012c58500c6005c00f8ccb00a601f403a8055000a00940838ca90ec600d2012c017003e01f403a8ccb0f960dec0e3401787da005c0298045004a107c0428369022202360868297162102161f68025010a18442c2802b0136018c0228075002e014c00287e500aa094c85f81c5116e05fc841890d011900ae1e6802a810b00941f6809100c602141dd802b034d02461f68025083e011401f803b000a047c5768369022201740cf8bcc810b0fb4022801700a600140ad8257010a43cc1b4811101165012042c555010600d2012c01700a600143f283ed00aa009430886cf00c6024488588b7121a0212048c25702b60eec0d381a303960b7428389b10162035c2a98774804b011400b8053000a1f941f6805504a602441dd8093121624447c288b907ee0da408881af001e016c8c889030162019c341809d207a47e4830862905aa0cbc012828b0755024e3f2805504a628bc2d2817f0aa605dc83789d1011a018a048c7e527ce442c6e0817f116e154c0bb890d20de023403183d713a1023667580350b861a2a022c01700a6001401380452216370445b8553121a02140b18610810b015412991f5231600d40318083839a1342022c3ed0776306c30883c3034e05c4031402787da03a420f4017800a1f941f6805504a606140418075004e010c05685a7121624447c280170c7a01148d94017917205ac0c287e507da01541298369014e1c240608d2900b6240c18a873500ce0eec0db8c1b0c8618440d38629096e08c43a5854713ce005c15f4027810601d40c283ed000a009c2708b5d0c22029c08f819500c5009e041802700e9020e1f680050bfa4b9c022c3bb03ca00ae0cf8022804f0fb45d3802b083e190c4588a7910a6298c0138044805700d41f680050056018c36785570c2205e41b4823280571c1c01a818507da00142c280d50c2215540bc8dc106d2029c1dd81a71fb63f2c9c284b90daa00ac51091d680cb1f744db91cb0069013606e87e104da44143ba404b87de154c00a801b018a27fc5f440478ade11da020c0bf0dda09da017c553042207dc5d4401b800a1f84129890d105e23642d2874d146a154c882400d8692018c51a8b528017154c7f784f70aa6337a002c00b06d2010400a8395000a007c0a2800d163e32344fe802f06e20dac384800f0c86019c6948b8700360eec60d874b15c6279c25b8029051200ac638401b8ce209443f183f509ba389445785df05d6274a006c005001600346558369008200540a2800f170e19c403a839501160064146895f202a24dc3c986170e4e006c2598f36803700141ca8b8700820514338895f110223645f192e91a11006604c8175033641ec19880990272022c63088eb02ea3a9c160802b015610cc35580650052288422e85cc801f043414b8cd31d4d00361ca8005003e094402087e3028a00341fa88b711b201041ca86430116110405b8c2c801b0eec60d8a1b02e22b8a002c04100160da400c840118021f540078b59001a00145f18395240a0f145e48757037a006c5de803d170e439c0668299099a026200dc041002a006a00cc00d000a2f8c0058041002a00646e3801b9e26106c26340198082002c1b487cb18021f540078b59001a0e544cd87f3078a2f243ab81bd00322ef401e8b8714460b4c1d4401980820e54789864706fe2e1c20d8325051a19c42d9919a801f2d8c005400d872a09141258b5921b22c7a002c39501ba010433783ed00160da400a800517920f7c5498b590f9606f46008cb90faa1d5c0068bbd1e262e1c20d8eb10cbe003c02380e3163e0a34255400f86d21bc42c489370d4e1c6c2f983750526) (q (ReplayFast.packedGroup 6 0x474598401b807e154c036801f000a094c00b831b1d6200fc0058077006e1e0488988b70ef6155400a8ea70aa6012c00b8015003612cc5f0404ba64203543668a77051629fc0728eb30dd6429c5318b06806f007c2a98005002e00545af8037222622dc0398b25006217f403a8707009500de1dd89d10776008c16882cf003e005c00a8005197a00c42fe807503fa190c5d380b11162298c01b40778016005c00f831b1d6200fc2a98015000a1594566836907761e04007802316be2f0c167807706d632f2005c017003e0c6c01f8005288602540058acd03ce086a005c017003e0c6c0029443007e155c5fd81db013a01d432188b1010e002c09183b11661027600f80050a4a2fcc5f380e71661025600b8005003e510c01f855722122fea042c00500ea1494404855717d500fe01f8017002a0014789801f063625c41b4800e807f021404a8bc3007e025e1e99035044e4c5c9fe875f0dda29da01fc085000a005c8188911117202545e18585169a007c18d903718ce0eec01f8bb6812b021400280172062244445c8095013a2d3486c8096813b02540028017206202144f989071292210c48282f504a61f8400a9443003e289c67b8c79176e01d41dd87570112317c44b8ffd1fb2027204ac005002e40c404289f3122222e448389491086241417a82530fc20054589809500ea1a8400f8a27176e1d5c36c82a3169a022462f88971ffa027637a86f31f81025600280172062021448888b9012a2d344bc8097803e0c6c06a820513722eda04ac005002e40c404289f313de241c42182532886007c513899b176e0eec208814b013502160028017002a021400f831b206e25c41dd836906d60db403a8c1b0776007c01182cf01ce0cac65e4091a062241c4a48843120a229412987e10eae317c44b84111ffa466c1e08fd9209202d4096911f064e21d44398839126a053c36e806b80d64cd2042c005002e40c448389491086242444d890504a602440428095012e01d48f7838701b1026e81889071086094c059814d0821025e14c8017002a001437c93351356025c12d83d115263f4401183691ed23dcc1828357019e128c58d4097802e005438b8a271a3e0a6c17a80051a56022447e83d30fda1f2c0c882a5055a0b4c2f185f0811322943f08c5f0eae466c44b858d0782022204ac26122ca0e14049cf73099102267fe86d920921aec13d40858122001400b9031120a0224042809300e902161f08017002a001437c93350109024e17d80a881230a3417d80a9051a0f8400280172062241417a801500ea1be4035808501130e1404b8b10810b439c5138005002e1f8458a8b190cde16342268b250eba0f4c09393c5163901ae37c83e12062241c4a4890912a2226c41e89050fc214ac1b79337027e4294396932b0d7604b4035861b1f8a21a44338839126a224c0a886df065a0f6c44b4079a33610440968c5f006602ca034c3cb007d0196011808505e5017e1df8bb680bb0da400b83490636005403a836d001e2d3202dc671120a242c48890151f0a24ec45c895f1206127c35282f707ed00b606d82550ce228bc2e585fb187a08a4482802d0bbe405410c9038807b51044829015121a244433890df27de1f8468581ad2072257c01683f1072e0e6439a8133007a062438d83771142353202cc2f5000a092400b80152882076c00f841f1b821b3c1dd8c1b0ba228b4514882d01cd008601081f480131f84338849f187a186c38d81330c92199c4948fa71f1a0164166800901be3844181405986020bfc0708294808b19c40d686610afa257a01fc2cf004500ee30c866d1bcd009e3958bf2804300ac1de83fa802f00ec013805f07c2001401087dd0e2e005c06184a100aa18d4645803500c6027c022804302fe28fc0b7803f01b604440ea805a808b108c0bd8113087900fe2ab8055274a041406d8d6f00b6075400f403b804e017c1f0800500421f7438b80170186128402a825300a606a429581690c6a322c01a8063136e4e9448481031fd5009e00280210fba1c5c00b80c309420154129863519164fdc01a8063013e010c0bf81bf136e242448888f1004e014c1c0809902fa1332013c05502d6146439a841523aa016a010c03b00ea011401d80751836184400b84a100420f0c02c402187da01d401d80170186015401f841f021e009c29b90e71b260aac010403f8076306c3088017018612840028089221500ee01f877f000a00ec00f87e50776005c061805504a61c5c02e88b7217e01a4a04405d807e0f3402e83d700c600ec00f801701861284002890d108e01942cd8b6912dd00fe01d83bb002e030c250800500aa094c308803f00f2022645b86351916018c078803480f301d400f8109217e01a620f8537022100fe308803b003e0eec00b80c309420154002803f004e1db48858043116e24344238c8b00c60f642ad876b01fe14246018034807f005c250803f00b3322c031403f800a00ec00f87e50776005c06184a100aa156c31a8079006a02b487e810b20d900ee00b80c3094200141e283d307a2017430881d900c600ec03a8cf700f2022201dc0170186128401f803b000a1c5c33a817f00a600960bb84ad17f2108c88c84df092633043004017800a005c00f802507a601a43084025804a005c00f800500aa094c04880750fba31e4758802300a6) (ReplayFast.packedGroup 6 0x35dc5c68b4b16060dac5bd87091a52003481b83bb077e2df425b86af03964e14077867908ae12fa006c003000a154c2aa80571709001e001800b000a005c0068b4b16be2bdc05080070326149c0d68b5516ba061a006c01d0776003200ec0030016107c00f800504a6005c3f08015206e2b3488988b7116a20bc49d86a70e4e01d400e83a51206064c592401d800600145c68b030aaa149c5c28013832a2e0a006c3690006002c00f800d1aee2e3458183bf06d62df45bd80d5270a1c240ab8d2900c90036001800b083e00141298017002a00f42a983690016007c0068cbd01aa4e1459f836b1e42190c05c805f178500362a983690006002c20f801f000a005c00a80d5001a489459f86d51366475a006c0d5270a057c1b493210f5a011c07a9293088a116c7bb834f058a4af414e8c651959002e0058ccb0039002e00e80170016003400287e1002a33dc1c280750026243445f8026803b002c00b8319001a001400a801d07a628b45148b25045e00c4295875900e90076005800d002e0054002801d164a266c0118075058a270c978401d80fa002c00b80050a46088c1128023058a40e4440890d105e40c4a0c853d0aa62a3c05891a51365002e0068003002e00540028b8d00fa0f4c03a801d16064bc429589090ea625445bd800b0e5a154c2c8401d800600346658b8c803712cc012400d8006001400b87e1002a003403a8cf712f2266c1dd83c5003627744f08b0316962df42ad81bd0136052c500401b801a01d41c38979000a005c3f080150036004e18c8671110224fc4af86a7051a185c008c2bb00260b02006c017002a003486c826118f20e148b283bb078a1ecc008801d0ce2006c440893f12be1e4c14686172065006e00b8015000a243441788d92062462c29e8553030e02c400d401d8006001412980170fc200545a58b7d0ab602440de837d16f6280400987608023000c0028253002e005418c8b4b16fa156c8c58757012206f4551890516f603f42c4400d800600141298017002a0034549801125e241e44828907114a210c00e831913ba27845bd8b4b0ab600dc5be83c100f1007600b8015000a004497889071292210c4829015001a41e42958a930006094c003855b008a27845bd801d01122df401bc3c500460ffc16a80298f6634a425b802901a6019200ec00504a6005c00a87a927d61c6c7744011801a2a4c3b98003002e00540028b03026e176c57b86711d6240c46f38905202a004438c8044801b1dcc0018017000a0dec006813716263ac437c8011120a40c42ed888f2449004600b8003160619c41f189a71356001412987e1002a16342268b150eee0f141f3400d802e005400292f1120a4054295800d0aa6002c18c90391d4e09cc233822f08163a92006c0050a56000c006800704b60f445218c86801b005c00a800525e2242c49d855b00160c643c986171c12005a005c003002e0054002806b16f5001e0018017002a00144e489c516960c641174003800a005c3f08015007e154c0038a270016000c1e9801106d200742ad8b4f1e260e1c1c28b4d00ea176c37c81690a564bc42ec890502921634335800c803b00fc2a980070016000c1e98b5f144e2f3c0de83df00220da40028253002e1f8400a8f13070e0e145e180750bb605a429592f1266a477c2ec8905051a078c27390e70202086a008c00700060f4c01f85530016005c00a8005003a2d7c2ab8bfb1e2600445e1807520f22c94130809322c9007601f8553000e002c0c380050ab6000c1e98017002a3c4c5a6801100ea41e42ed803f0aa6001c00580050ab63c4c5a68a27169e1d5c1ef818704a6005c3f091650f661ec4591904716a601445aa4011a3de088c1138fff019607cc53b4003807e001c2a9800b002e005400280030f961cc440b92050bb601d414693351e262f0c2ad8d2a80070da40038023007e154c00580370f861ed43de880f0d0e1a24052908d0806176c1118225000600740088500803b005c00a8005000e00fc2a9800b133601d49788909107a008c16882d304a600e400e82f309ae0af4234806700c2153c9778d6c803b007414585a908ed00e600b8015000a4bc448288d1000e008c01f85530016094c1858067057a007447b801b136500de003899b000e31e40038003012e00fc2a9800700163c4c006c017002a001403a85db25e224244a8852b06d2154c0068bbb1f1e1b5c27f84cf198e36a42ad8bf2801b140427c84cb27b6214c3928c708007001c01f85530006002e7e883d10f6a43e45869084800f002c3b98017002a007c18d8ea71d620014129800d016200742349345009622dc4178119022e001c01c8e12801b002c01f855302c6005c002800b0ef2012c45b890d2832236401b8585007e154c042805d0aae294c23b84450019017601f8553002e294c23b88c317c1012e0058585002e007c18d80150e060da400782330572319c02e403780161de42c28017003e0c6c00a800509c201d401b88b70e06442c1b4836d00ba0ef40078bb6806f005c00a801f0636001400584e100ea17f401f8553121a236445f8477088a11642298a3517be103c58c401b80da11da005c017003e0c6c758803f0aa60014129800b00ee00dc3c09113116e236400d818700962cf4145828900da11c40e8820710a501b622284530019012e00b80151d4e)))) (q (q (ReplayFast.packedGroup 6 0x8c179828b051201d41bc82d5032e0f941bd86030349006600183ef002e0054002834923162414452855b000e111c21f87e107f60b0c0de83c1041e1934500865f0d261634019919b0d7a49d4096881d02524574489400992f20022009c0070162000c00b8015000a007c20f801307de047c1a4800d0016095c0ad89bd05ba084424383fa8027107c00f8003002e0054002858500560d241fd83bd21e646cc2a985570676138433e8b0f005a00c2003c003002e005400280070692004c03a801d07da00640178021023e19f429583ef06f200ac84183fb077a43cc2a98557004e0cea010c02f003200741f680050006001c1a48249002e005451789111172421c01093ce805f00741f68019083e004c0038003002e00541b48533017647ec75e8bcd052e1eec162819f05a6177488082c2803300741f680130006005c00a8005003200bc31e8369001e02ea017c02f0032000c00280070692007400b80150d9e0fbc00980750bfa0de433e80310676155c28e897107f60da40408c9a806315a47c98b0e805f00640018005000e0d2400e8017002a1b3c1f78013077637049f385530aae19f419d8b0f005b010483b4019800600140038349003a005c00a86cf07de004c03a85fd06f200641dd8dc127ce00a62a985570cfa0cec841802789b6170c2f184f68033000c00b8015002601d400e80050bfa0de4003834906ce19c436783ef07ba0fb43f080190cfa009c1f280bb0ce61be44b888af089a154c2ab874f1f262b1c19d402781160e0424b8f6727ee3f6c38991d11f9602043b2862902ba03dc21583ac8033000c00b8015002601d400e80050bfa0de400383490d9e0fbc1f693e70c7a0ef41b480bb07f6026400c808100f6057414e8c84803b004c03a8003000e0d242238005002e1f8400a801f003a0fbc1e987630676155c0df8ceb03d6242448289071216226c4a8884312763394013803b00520d9c1f186711a3643ac3a9837907ca14ac37c93370e5a17942264029803e000c00e809707dd009e001801f003a0fbc04b8003003a0fbc6658379000a005c3f08015000e0d243b1833b19d624440df801300ea09241b3875307ca4cd417c85ae803b004c03a80050006001c1a48447002e005455183fb144e0f141b3802318f20b1416a8379003a065c1f2837b00520ffa00ec0170006001c1a48015000a462c48290151d4e45ac25983548027001400180070692005c00a801307de2a8c1fd801d004a007c1e2899a804b000c00b8015000a0fb4367811f083e067c1b48bcd0b2d0076002855b0006005c00a8389003e016408f836706d203b2009c003000e0d2400b8015000a01f460d84e1003e0eec19d85b919c9001e0018017002a0014003858507de003400990d902e2007c20f83fb077e370404182108027000c003800d0b0a0fbc00983cb1aaa107c2c080d5210a36dc108819523fa16ec279898e8027000c00383fb002625e400f4013800600341b3858507de005c00a8005062e0efc6e0801327cd006e0ca85ba801b000c03483fb01aa1604366800d06d22932006c003000a25e400f858507de005c1df800d002a46cc87980138b760654108400d8b0203541c58450800f1614002800b21b2007c0038003002e005400683bb0b020354366802f002643ca006ccdd0017001c03a8003002e005400283790012007c97383bb0b0a008c1f782cf055d0026151800780ea000c00b800506ce0f8c338800706f2093c295800904b62a4c1e8852306f60cdc1f783e506761be44ad4009802e0054002801f083e17f2003c01700060054002818521b2007c20f8c5d06561fe41b4867d0c79000e00380030016107c00f8005002e1f8400a857f02c601d42c2801d001a001c2bf8003002e0054002800917022e145a584b30aae3ce2004c017002a002c00f8003083e0014003857f02c601d42fe8773004a00240168af716a6006c40440098aae0022012c017002a002c001841f001a131c5f0400d800e138403a857f0006002c20f801f000a005c3f08015001a007600e80b108ee111451a88d90e1a1e7445b87270e05007606e87e100fe08a4393839c801b001c8e58017002a002c00f8003083e001427080750bfa15fc3b983dd04a61f845c08b19140e280c33880db027a2d4c004800d159a444c52290ef22b226fc45b88af0bbe17dc39381df044222948e7899f009e01c2006c0031702036c00b80150016007c20f80050bfa2c6400383bb03ce3e4c11490470a4a2f7a004c2530fc240c4685803b206e25c4482890b121a016c1de836d202a24ec00440078006002c20f801f000a005c00a800728862e345168a29009200745fd8567001a01345f4401d802e0014005801f000e510c2ab8bfb0aa6000c5c682c703b61f8400a800d17d2469c222911d08ee2634285400d896618d2003c01d001a001a00ec0030016107c00f800504a6005c3f0801516962d7c1d283150e06263401e87810aa6061c8cf911d127e2364036400d801a004e1b4832a801b000c005841f003e005c00a800500e625c2003c003000e004c0068b4a8027005c005801f0e0622d449d88b7105e005400287e1239e0e9429e8903233e127c0688b24801b000c005841f003e005c00a800512e218f45c68b030aaa17f42938b85002601d2003c0030016007c002801706d2001c33786711702) (ReplayFast.packedGroup 5 0x154c0038a4706f1001e000855300ea0154001913107de1f540c28121003e14cc1ee800700120d242e884130ab222cc457833b12a2054c1cf85290dee50a48f083db1e3d002600180010aa65002003c003280601d400180010aa6048400f83bb090222cc478913107de0d241ec85590676054c00340018002456c00140078a2e0e7a000c0050002007c0018349000e32cc05d40078006061489883ef262a04bc2a0833a8003007c00191310ba20d2403a8055002a0de42998001071a097c1a0801f0692000c89885d107de104c45b88ad1166254441e808f00aa1f5420f8297000e0e7c29494292272085c34c814d05963962003c00322620fbc0a98fc316da0cea000c00322620fbc20988b7108e0004774818f0a5207b41cf815306750016a018003801a000c00b8015000a00242c28349000e306c270807d07760cec47f801e800f001400180090b0a0d240068007002e005403a800b003e00441b480bb001e0d9c00987271d55004e338824927de079c71140118006005c00a8075001a0014005801f0bfa0de40048585069225c4014863c8017000c00485850692001c00280170fc200543e583d30ec6332c1b48020801300347588003002e005400283ef00220da4004834923161b3c48489051216007c4a8893b001601d4009836707c61e4c1bd838507ca0de437c852b07b63e3a005c00307de005c00a800500120d2400686cf003e0e1c008400980220da40018017001a001c0588015000a002400f89710c7a08444de801b001500460018017001a3ac41f78015000e02c40028011003225e42c0801f1d5a08443c08195137a16ec9f3401980221c5c00b800d1d62000c1f7865f000e005400283490492156c8c586cf120a241c00f88a51086252439883bb078a0fec1618757233610448248033066900460018017001a3ac41f780151d4e001403a80190692004c124855b23160d9c4828671202a4fbc30b84b3002214ec1aa40198656002a009c2f5002e000c1f7865f001a001c2238015000a0d24124855b23161b3c01d8905120e007c45288431292289c1fd82c32336022435e8fc0801b000c0098369003a107c0068533011a02ea006c00300460fbc00e841f003e004c1b4800d0692006407680248047007420f801306d2001c058800304660da429980bb021a0a5c179857f00dd007600983690f960072009c0070006001400b87e1002a004c0048349003a01f41e98763199601d4010c02306760de4162855719d614ac4848905107a229447d879907f61d748a2818326d2078412188310b6d007600180090692001c0588447002e00141f78019144e0f141b3899b18f2)) (q (ReplayFast.packedGroup 2 0x4cec84a81530f62088c021938b0a99002e45b88ad108e0f0c2ac81bf225e301c0f740098002000c005831b0011002e001913100160d4c592400b8016000c002800104a2003457b86b3098215cc613846f163211142298639163900361a980028017000c004c35300a5001e1c180c08003000c67c80030002) (q (ReplayFast.packedGroup 1 0x18c1e187d900120614000825107da502424083f3083e01d400380a68017000c260800500c644c430880090002094445988f1001600d42b0865700ea) (ReplayFast.packedGroup 0 0xc2608003015e00040018005002a0c6c12f40058016000c8988611000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33709 : (runProg 6 (evenMask 217) (s33709,get4 s33709 0) p33709).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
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
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6309 := (m.poolC false [20, 33] [30] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [30] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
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
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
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
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h26 h34 h84 h86 h88 h90 h100 h102 h106 h108 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33709 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3319,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z716,(R (R Z4380 u26 26) u90 90),Z716,Z716⟩,⟨Z1655,(R (R Z5583 u26 26) u90 90),Z1655,Z1655⟩,⟨(R u49 Z2610 49),(R Z7153 u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u100 Z182 100),Z3542,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),Z4714,(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z1990,Z5962,Z1990,Z1990⟩,⟨(R u127 Z2846 127),(R (R (R Z7491 u34 34) u88 88) u98 98),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z359,Z3749,Z359,Z359⟩,⟨Z1153,Z4920,Z1153,Z1153⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),Z6408,(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,⟨(R u63 Z3037 63),Z7686,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z3995 u26 26) u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u84 Z1428 84),(R (R Z5423 u26 26) u90 90),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u106 (R u102 Z2392 102) 106),(R (R Z6754 u34 34) u98 98),(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,Z3197⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3375,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u15 Z741 15),(R (R Z4413 u26 26) u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1789 u36 36),Z5699,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z7236 u118 118),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z226 65),Z3581,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z960,(R (R Z4754 u26 26) u90 90),Z960,Z960⟩,⟨Z2030,(R (R Z6064 u34 34) u98 98),Z2030,Z2030⟩,⟨Z2880,(R Z7521 u88 88),Z2880,Z2880⟩⟩,⟨⟨Z401,Z3795,Z401,Z401⟩,⟨(R (R Z1205 u20 20) u22 22),(R (R Z4976 u26 26) u90 90),(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨(R Z2240 u108 108),(R (R Z6496 u34 34) u98 98),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3086,(R Z7730 u118 118),Z3086,Z3086⟩⟩,⟨⟨Z594,Z4046,Z594,Z594⟩,⟨Z1468,Z5460,Z1468,Z1468⟩,⟨Z2476,Z6866,Z2476,Z2476⟩,(R u63 Z3234 63)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3451,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z758,Z4502,Z758,Z758⟩,⟨(R (R u100 (R Z1868 u98 98) 100) u108 108),Z5824,(R (R u100 (R Z1868 u98 98) 100) u108 108),(R (R u100 (R Z1868 u98 98) 100) u108 108)⟩,⟨(R u100 (R u84 Z2692 84) 100),(R (R Z7322 u34 34) u98 98),(R u100 (R u84 Z2692 84) 100),(R u100 (R u84 Z2692 84) 100)⟩⟩,⟨⟨Z275,Z3647,Z275,Z275⟩,⟨(R (R u84 Z1021 84) u88 88),(R (R Z4821 u26 26) u90 90),(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨(R u102 (R u100 Z2067 100) 102),(R (R Z6194 u34 34) u98 98),(R u102 (R u100 Z2067 100) 102),(R u102 (R u100 Z2067 100) 102)⟩,⟨(R u49 Z2932 49),(R (R Z7558 u88 88) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3832,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1341,Z5050,Z1341,Z1341⟩,⟨Z2318,(R (R Z6547 u34 34) u98 98),Z2318,Z2318⟩,⟨Z3115,(R (R (R Z7754 u34 34) u98 98) u108 108),Z3115,Z3115⟩⟩,⟨⟨(R u15 Z630 15),Z4116,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1510,(R (R Z5519 u26 26) u90 90),Z1510,Z1510⟩,⟨(R u49 Z2521 49),Z6985,(R u49 Z2521 49),(R u49 Z2521 49)⟩,(R u127 Z3256 127)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3498,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u79 Z790 79),Z4644,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1912,Z5856,Z1912,Z1912⟩,⟨(R Z2775 u22 22),(R Z7404 u88 88),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u15 Z317 15),Z3691,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1075,Z4881,Z1075,Z1075⟩,⟨(R u106 Z2115 106),Z6336,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z2992,(R (R Z7643 u34 34) u98 98),Z2992,Z2992⟩⟩,⟨⟨(R Z506 u90 90),Z3875,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1389,Z5123,Z1389,Z1389⟩,⟨(R u102 Z2376 102),(R (R Z6566 u34 34) u98 98),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3152 127),(R (R Z7846 u108 108) u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z688,(R (R Z4315 u26 26) u90 90),Z688,Z688⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5561 u26 26) u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2543 49),(R (R Z7058 u34 34) u98 98),(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3324,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z721,(R (R Z4392 u26 26) u90 90),Z721,Z721⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5602,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2624 113),(R Z7174 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z3547,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u86 (R u84 Z902 84) 86),Z4721,(R u86 (R u84 Z902 84) 86),(R u86 (R u84 Z902 84) 86)⟩,⟨Z2004,(R (R Z5991 u34 34) u98 98),Z2004,Z2004⟩,⟨(R u127 Z2852 127),(R (R (R Z7502 u34 34) u88 88) u98 98),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z366,Z3760,Z366,Z366⟩,⟨Z1171,Z4955,Z1171,Z1171⟩,⟨Z2193,Z6436,Z2193,Z2193⟩,⟨(R u127 Z3051 127),(R (R Z7690 u34 34) u98 98),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z573,Z4002,Z573,Z573⟩,⟨Z1439,(R (R Z5428 u26 26) u90 90),Z1439,Z1439⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6801 u88 88) u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3201⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3392,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u79 Z745 79),(R (R Z4417 u26 26) u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u100 Z1799 100),Z5727,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u100 Z2679 100),(R (R Z7251 u34 34) u98 98),(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨(R u65 Z237 65),Z3595,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u84 Z1000 84),Z4765,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z2050,(R Z6096 u118 118),Z2050,Z2050⟩,⟨(R Z2906 u118 118),(R (R (R Z7525 u34 34) u88 88) u98 98),(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨(R Z405 u88 88),Z3810,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1254,Z5006,Z1254,Z1254⟩,⟨Z2252,Z6532,Z2252,Z2252⟩,⟨Z3092,(R (R Z7738 u34 34) u98 98),Z3092,Z3092⟩⟩,⟨⟨Z605,(R (R Z4066 u26 26) u90 90),Z605,Z605⟩,⟨Z1473,Z5496,Z1473,Z1473⟩,⟨Z2496,(R (R Z6907 u34 34) u98 98),Z2496,Z2496⟩,(R u63 Z3241 63)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3458,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u15 Z762 15),Z4538,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1886,Z5828,Z1886,Z1886⟩,⟨(R u49 Z2705 49),Z7349,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z284,Z3663,Z284,Z284⟩,⟨(R Z1045 u22 22),(R (R Z4825 u26 26) u90 90),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u102 Z2071 102),Z6232,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u113 Z2947 113),(R Z7565 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z459,Z3847,Z459,Z459⟩,⟨Z1349,Z5055,Z1349,Z1349⟩,⟨Z2342,(R (R (R Z6551 u34 34) u98 98) u108 108),Z2342,Z2342⟩,⟨(R Z3121 u108 108),(R (R (R Z7760 u34 34) u98 98) u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4135 u26 26) u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1530,(R (R Z5528 u26 26) u90 90),Z1530,Z1530⟩,⟨(R u113 Z2527 113),(R (R Z6994 u34 34) u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u127 Z3260 127)⟩⟩,⟨⟨⟨Z146,Z3505,Z146,Z146⟩,⟨(R u79 Z794 79),Z4678,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u102 Z1954 102),Z5864,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z7424 u34 34) u98 98),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u79 Z334 79),Z3703,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u86 Z1119 86),Z4891,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2125,(R (R (R Z6361 u34 34) u88 88) u98 98),Z2125,Z2125⟩,⟨(R u106 Z3003 106),(R (R (R Z7647 u34 34) u98 98) u108 108),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u15 Z518 15),Z3881,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1394,Z5167,Z1394,Z1394⟩,⟨(R u106 Z2380 106),(R Z6636 u108 108),(R u106 Z2380 106),(R u106 Z2380 106)⟩,(R u127 Z3163 127)⟩,⟨⟨Z692,Z4356,Z692,Z692⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5565 u26 26) u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2550 49),(R (R (R Z7085 u34 34) u88 88) u98 98),(R u49 Z2550 49),(R u49 Z2550 49)⟩,(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3351,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z728 15),(R (R Z4405 u26 26) u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5629,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2635 113),(R Z7202 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3557,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z939 u20 20),Z4733,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2016,Z6040,Z2016,Z2016⟩,⟨Z2862,(R Z7509 u88 88),Z2862,Z2862⟩⟩,⟨⟨Z373,Z3764,Z373,Z373⟩,⟨(R Z1180 u88 88),Z4964,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2204,(R (R Z6456 u34 34) u98 98),Z2204,Z2204⟩,⟨(R u127 Z3062 127),Z7701,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z581,Z4020,Z581,Z581⟩,⟨Z1452,Z5432,Z1452,Z1452⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6822,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R Z3224 u118 118)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3399,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u79 Z749 79),Z4426,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1817,Z5739,Z1817,Z1817⟩,⟨(R u100 (R u84 Z2683 84) 100),(R (R (R Z7255 u34 34) u98 98) u118 118),(R u100 (R u84 Z2683 84) 100),(R u100 (R u84 Z2683 84) 100)⟩⟩,⟨⟨Z247,Z3615,Z247,Z247⟩,⟨(R u84 Z1010 84),Z4807,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z2056 u36 36) u38 38),Z6128,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R Z2910 u88 88),(R (R (R (R Z7529 u34 34) u88 88) u98 98) u118 118),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u1 Z423 1),Z3816,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1274,Z5030,Z1274,Z1274⟩,⟨(R (R Z2266 u36 36) u42 42),(R (R Z6538 u34 34) u98 98),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨Z3096,(R (R Z7745 u34 34) u98 98),Z3096,Z3096⟩⟩,⟨⟨(R Z615 u108 108),Z4078,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1494,Z5504,Z1494,Z1494⟩,⟨Z2504,(R Z6948 u88 88),Z2504,Z2504⟩,(R u127 Z3248 127)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3465,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u15 Z766 15),Z4550,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1896 u38 38),Z5832,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2738 113),(R (R Z7358 u34 34) u98 98),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u102 Z291 102),Z3680,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u86 Z1052 86),Z4851,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2099,(R Z6276 u108 108),Z2099,Z2099⟩,⟨(R u113 Z2956 113),(R (R (R Z7592 u34 34) u98 98) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z3860,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1356,(R (R Z5104 u26 26) u90 90),Z1356,Z1356⟩,⟨Z2347,(R (R Z6556 u34 34) u98 98),Z2347,Z2347⟩,⟨(R u63 Z3125 63),(R (R (R Z7764 u34 34) u98 98) u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4168,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u86 Z1540 86),(R (R Z5534 u26 26) u90 90),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2531 113),(R (R (R Z6999 u34 34) u98 98) u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3264⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3521,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4688,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 (R Z1972 u98 98) 102),Z5870,(R u102 (R Z1972 u98 98) 102),(R u102 (R Z1972 u98 98) 102)⟩,⟨(R u63 Z2815 63),(R (R Z7446 u34 34) u98 98),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3719,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),Z4900,(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨(R u106 Z2169 106),(R Z6372 u88 88),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3018,(R (R Z7651 u34 34) u98 98),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z539 79),Z3885,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1413,Z5185,Z1413,Z1413⟩,⟨Z2384,(R Z6696 u118 118),Z2384,Z2384⟩,Z3175⟩,⟨⟨Z697,(R (R Z4370 u26 26) u90 90),Z697,Z697⟩,⟨Z1624,(R (R Z5575 u26 26) u90 90),Z1624,Z1624⟩,⟨(R (R Z2593 u98 98) u118 118),(R (R Z7108 u34 34) u98 98),(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3357,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u15 Z732 15),(R (R Z4409 u26 26) u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1784,Z5647,Z1784,Z1784⟩,⟨Z2652,(R (R Z7217 u34 34) u98 98),Z2652,Z2652⟩⟩,⟨⟨(R u1 Z211 1),Z3572,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u84 Z949 84),Z4745,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2025,Z6056,Z2025,Z2025⟩,⟨Z2872,(R (R Z7517 u88 88) u108 108),Z2872,Z2872⟩⟩,⟨⟨Z377,Z3773,Z377,Z377⟩,⟨Z1192,(R (R Z4971 u26 26) u90 90),Z1192,Z1192⟩,⟨Z2214,(R Z6488 u118 118),Z2214,Z2214⟩,⟨Z3079,Z7719,Z3079,Z3079⟩⟩,⟨⟨Z589,Z4036,Z589,Z589⟩,⟨Z1456,Z5451,Z1456,Z1456⟩,⟨Z2454,(R (R (R Z6843 u34 34) u98 98) u108 108),Z2454,Z2454⟩,(R Z3228 u118 118)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3418,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u79 Z753 79),Z4458,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u100 Z1863 100),Z5748,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u84 Z2688 84),(R (R (R Z7310 u34 34) u88 88) u98 98),(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3619,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R (R u84 Z1017 84) u88 88),(R (R Z4814 u26 26) u90 90),(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨(R u102 Z2060 102),Z6156,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u49 Z2920 49),(R (R Z7547 u88 88) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3828,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1283 u90 90),Z5034,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2304,(R (R Z6542 u34 34) u98 98),Z2304,Z2304⟩,⟨Z3106,(R (R Z7750 u34 34) u98 98),Z3106,Z3106⟩⟩,⟨⟨(R u15 Z619 15),Z4104,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1499,(R (R Z5510 u26 26) u90 90),Z1499,Z1499⟩,⟨(R u49 Z2511 49),(R (R Z6961 u34 34) u98 98),(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u127 Z3252 127)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3491,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u79 Z786 79),Z4634,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1905 102),Z5836,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2745 113),(R (R Z7390 u108 108) u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3686,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u86 Z1059 86),Z4857,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2109,Z6308,Z2109,Z2109⟩,⟨Z2976,(R (R Z7633 u34 34) u98 98),Z2976,Z2976⟩⟩,⟨⟨Z496,Z3866,Z496,Z496⟩,⟨Z1369,(R (R Z5111 u26 26) u90 90),Z1369,Z1369⟩,⟨Z2358,(R (R Z6560 u34 34) u98 98),Z2358,Z2358⟩,⟨(R u63 Z3136 63),(R Z7824 u108 108),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z669,Z4184,Z669,Z669⟩,⟨(R Z1549 u90 90),(R (R Z5539 u26 26) u90 90),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2537 113),(R Z7028 u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,(R u63 Z3268 63)⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3536,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4704,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u118 118),(R (R Z5915 u34 34) u98 98),(R (R u102 (R Z1976 u98 98) 102) u118 118),(R (R u102 (R Z1976 u98 98) 102) u118 118)⟩,⟨(R u127 Z2834 127),(R (R (R Z7451 u34 34) u98 98) u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z353,Z3730,Z353,Z353⟩,⟨Z1135,Z4910,Z1135,Z1135⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),(R Z6387 u88 88),(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,⟨(R u63 Z3025 63),Z7672,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z550 79),Z3980,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1420 u20 20) u26 26),Z5192,(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u102 Z2388 102),Z6719,(R u102 Z2388 102),(R u102 Z2388 102)⟩,Z3188⟩,⟨⟨Z709,(R (R Z4376 u26 26) u90 90),Z709,Z709⟩,⟨Z1644,(R (R Z5579 u26 26) u90 90),Z1644,Z1644⟩,⟨(R u49 Z2606 49),(R (R Z7130 u34 34) u98 98),(R u49 Z2606 49),(R u49 Z2606 49)⟩,(R u127 Z3300 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3320,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z718,(R (R Z4389 u26 26) u90 90),Z718,Z718⟩,⟨(R Z1656 u88 88),(R (R Z5584 u26 26) u90 90),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2621 113),Z7155,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),Z3543,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),Z4716,(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z2001,(R Z5976 u88 88),Z2001,Z2001⟩,⟨(R u127 Z2847 127),(R Z7494 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z360,Z3756,Z360,Z360⟩,⟨Z1154,(R (R Z4952 u26 26) u90 90),Z1154,Z1154⟩,⟨Z2189,(R (R Z6410 u34 34) u98 98),Z2189,Z2189⟩,⟨(R u127 Z3045 127),(R Z7687 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z562,(R (R Z3996 u26 26) u90 90),Z562,Z562⟩,⟨(R u84 Z1429 84),(R (R Z5425 u26 26) u90 90),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u106 Z2393 106),(R Z6794 u88 88),(R u106 Z2393 106),(R u106 Z2393 106)⟩,Z3198⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3376,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u79 Z742 79),(R (R Z4414 u26 26) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u100 Z1796 100),Z5701,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R (R Z2671 u20 20) u36 36),(R (R Z7238 u34 34) u98 98),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z227 65),Z3585,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z969,Z4757,Z969,Z969⟩,⟨Z2038,Z6068,Z2038,Z2038⟩,⟨Z2881,(R (R (R Z7522 u34 34) u88 88) u98 98),Z2881,Z2881⟩⟩,⟨⟨(R Z402 u88 88),Z3797,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R (R Z1208 u20 20) u22 22),(R (R Z4977 u26 26) u90 90),(R (R Z1208 u20 20) u22 22),(R (R Z1208 u20 20) u22 22)⟩,⟨Z2241,(R Z6516 u108 108),Z2241,Z2241⟩,⟨Z3087,(R (R Z7734 u34 34) u98 98),Z3087,Z3087⟩⟩,⟨⟨Z599,Z4048,Z599,Z599⟩,⟨Z1469,Z5462,Z1469,Z1469⟩,⟨Z2477,(R Z6867 u118 118),Z2477,Z2477⟩,(R u63 Z3235 63)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3452,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u15 Z759 15),Z4512,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R u100 (R Z1870 u98 98) 100) u108 108),Z5825,(R (R u100 (R Z1870 u98 98) 100) u108 108),(R (R u100 (R Z1870 u98 98) 100) u108 108)⟩,⟨(R u100 (R u84 Z2693 84) 100),(R (R Z7333 u34 34) u98 98),(R u100 (R u84 Z2693 84) 100),(R u100 (R u84 Z2693 84) 100)⟩⟩,⟨⟨(R u86 Z281 86),Z3649,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R (R u84 Z1022 84) u88 88),(R (R Z4822 u26 26) u90 90),(R (R u84 Z1022 84) u88 88),(R (R u84 Z1022 84) u88 88)⟩,⟨(R u102 (R u100 Z2068 100) 102),(R (R Z6195 u34 34) u98 98),(R u102 (R u100 Z2068 100) 102),(R u102 (R u100 Z2068 100) 102)⟩,⟨(R u113 Z2940 113),(R (R (R Z7559 u88 88) u108 108) u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3842,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1343,Z5051,Z1343,Z1343⟩,⟨Z2319,(R (R Z6548 u34 34) u98 98),Z2319,Z2319⟩,⟨(R Z3118 u108 108),(R (R Z7756 u34 34) u98 98),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u15 Z633 15),Z4120,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1516,(R (R Z5520 u26 26) u90 90),Z1516,Z1516⟩,⟨(R u49 Z2524 49),(R Z6987 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u127 Z3257 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3500,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u79 Z791 79),Z4646,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1913,Z5857,Z1913,Z1913⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z7407 u88 88),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u15 Z320 15),Z3694,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u86 Z1107 86),Z4882,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u106 Z2116 106),(R Z6344 u118 118),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u106 Z2994 106),(R (R Z7644 u34 34) u98 98),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z512,Z3878,Z512,Z512⟩,⟨Z1390,Z5137,Z1390,Z1390⟩,⟨Z2377,(R (R Z6567 u34 34) u98 98),Z2377,Z2377⟩,⟨(R u127 Z3153 127),(R Z7852 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z689,(R (R Z4316 u26 26) u90 90),Z689,Z689⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5562 u26 26) u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2545 49),(R (R Z7072 u34 34) u98 98),(R u49 Z2545 49),(R u49 Z2545 49)⟩,(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3325,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z722,(R (R Z4400 u26 26) u90 90),Z722,Z722⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5604,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2632 113),(R (R Z7178 u34 34) u98 98),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z3551,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u86 (R u84 Z903 84) 86),Z4724,(R u86 (R u84 Z903 84) 86),(R u86 (R u84 Z903 84) 86)⟩,⟨Z2007,(R (R Z5992 u34 34) u98 98),Z2007,Z2007⟩,⟨Z2855,(R Z7505 u88 88),Z2855,Z2855⟩⟩,⟨⟨Z369,Z3761,Z369,Z369⟩,⟨(R Z1176 u88 88),Z4960,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2197,(R Z6444 u118 118),Z2197,Z2197⟩,⟨(R u127 Z3056 127),(R (R (R Z7692 u34 34) u98 98) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z574,Z4006,Z574,Z574⟩,⟨(R u84 Z1440 84),(R (R Z5429 u26 26) u90 90),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6808 u34 34) u98 98),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3210⟩⟩,⟨⟨⟨Z35,Z3394,Z35,Z35⟩,⟨(R u79 Z746 79),(R (R Z4418 u26 26) u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1800 100),Z5728,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u84 Z2680 84),(R (R (R Z7252 u34 34) u98 98) u108 108),(R u84 Z2680 84),(R u84 Z2680 84)⟩⟩,⟨⟨(R u65 Z238 65),Z3596,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u84 Z1004 84),Z4767,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z2051 u36 36) u38 38),Z6100,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R (R Z2907 u88 88) u118 118),(R (R (R (R Z7526 u34 34) u88 88) u98 98) u108 108),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨Z406,Z3811,Z406,Z406⟩,⟨(R Z1259 u26 26),Z5008,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2261,(R (R Z6534 u34 34) u98 98),Z2261,Z2261⟩,⟨Z3093,(R (R (R Z7739 u34 34) u98 98) u118 118),Z3093,Z3093⟩⟩,⟨⟨Z612,(R (R Z4067 u26 26) u90 90),Z612,Z612⟩,⟨Z1478,Z5497,Z1478,Z1478⟩,⟨(R Z2501 u108 108),(R (R Z6922 u34 34) u98 98),(R Z2501 u108 108),(R Z2501 u108 108)⟩,(R u63 Z3242 63)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3460,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u15 Z763 15),Z4542,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1892 u38 38),Z5829,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2706 49),(R (R Z7354 u34 34) u98 98),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u102 Z288 102),Z3666,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1046 u22 22),Z4827,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u102 Z2072 102),Z6252,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u113 Z2952 113),(R Z7573 u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z460,Z3848,Z460,Z460⟩,⟨Z1350,(R (R Z5088 u26 26) u90 90),Z1350,Z1350⟩,⟨Z2343,(R (R (R Z6552 u34 34) u98 98) u108 108),Z2343,Z2343⟩,⟨(R Z3122 u108 108),(R (R (R (R Z7761 u34 34) u98 98) u108 108) u118 118),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4136 u26 26) u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u86 Z1534 86),(R (R Z5529 u26 26) u90 90),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2528 113),(R (R Z6995 u34 34) u98 98),(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u127 Z3261 127)⟩⟩,⟨⟨⟨Z152,Z3506,Z152,Z152⟩,⟨Z810,Z4680,Z810,Z810⟩,⟨(R u102 Z1959 102),Z5867,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2806,(R Z7429 u108 108),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z335 79),Z3704,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R u86 Z1123 86) u88 88),Z4892,(R (R u86 Z1123 86) u88 88),(R (R u86 Z1123 86) u88 88)⟩,⟨Z2128,(R (R (R Z6362 u34 34) u88 88) u98 98),Z2128,Z2128⟩,⟨(R u106 Z3005 106),(R (R Z7648 u34 34) u98 98),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u15 Z519 15),Z3882,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1400,Z5168,Z1400,Z1400⟩,⟨(R u106 Z2381 106),(R Z6676 u108 108),(R u106 Z2381 106),(R u106 Z2381 106)⟩,(R u127 Z3164 127)⟩,⟨⟨Z693,Z4360,Z693,Z693⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5572 u26 26) u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2569 113),(R Z7088 u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3352,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z729 15),(R (R Z4406 u26 26) u90 90),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5639,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2636 113),(R (R (R Z7205 u34 34) u88 88) u98 98),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3559,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z940 u20 20),Z4736,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2019,Z6044,Z2019,Z2019⟩,⟨Z2863,(R Z7511 u88 88),Z2863,Z2863⟩⟩,⟨⟨Z374,Z3765,Z374,Z374⟩,⟨Z1181,(R (R Z4966 u26 26) u90 90),Z1181,Z1181⟩,⟨Z2209,(R Z6474 u108 108),Z2209,Z2209⟩,⟨(R u127 Z3063 127),Z7714,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z585,Z4028,Z585,Z585⟩,⟨Z1453,Z5440,Z1453,Z1453⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6829 u34 34) u98 98),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R Z3225 u118 118)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3412,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u79 Z750 79),Z4438,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u100 Z1850 100),Z5740,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u100 Z2685 100),(R Z7273 u108 108),(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨Z249,Z3616,Z249,Z249⟩,⟨(R u84 Z1011 84),Z4810,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u102 (R u100 Z2057 100) 102),(R (R Z6130 u34 34) u98 98),(R u102 (R u100 Z2057 100) 102),(R u102 (R u100 Z2057 100) 102)⟩,⟨(R (R Z2911 u88 88) u118 118),(R (R (R Z7530 u34 34) u88 88) u98 98),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R u1 Z426 1),Z3817,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1277,Z5031,Z1277,Z1277⟩,⟨Z2295,(R (R Z6539 u34 34) u98 98),Z2295,Z2295⟩,⟨Z3097,(R (R (R Z7746 u34 34) u98 98) u118 118),Z3097,Z3097⟩⟩,⟨⟨(R Z616 u108 108),Z4092,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1495,Z5506,Z1495,Z1495⟩,⟨(R Z2505 u108 108),(R (R (R Z6949 u34 34) u88 88) u98 98),(R Z2505 u108 108),(R Z2505 u108 108)⟩,(R u127 Z3249 127)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3467,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u15 Z767 15),Z4626,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1899 102),Z5833,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2739 113),(R (R Z7359 u34 34) u98 98),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z3682,(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨(R u86 Z1053 86),Z4853,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z2105 u42 42),Z6280,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u113 Z2958 113),(R (R Z7594 u34 34) u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z486,Z3861,Z486,Z486⟩,⟨Z1361,(R (R Z5107 u26 26) u90 90),Z1361,Z1361⟩,⟨Z2348,(R (R Z6557 u34 34) u98 98),Z2348,Z2348⟩,⟨(R u63 Z3126 63),(R (R (R Z7766 u34 34) u98 98) u118 118),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4172,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u86 Z1541 86),(R (R Z5536 u26 26) u90 90),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2532 113),Z7018,(R u113 Z2532 113),(R u113 Z2532 113)⟩,(R u63 Z3265 63)⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3522,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4694,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u118 118),Z5871,(R (R u102 (R Z1973 u98 98) 102) u118 118),(R (R u102 (R Z1973 u98 98) 102) u118 118)⟩,⟨(R u63 Z2823 63),(R (R (R Z7448 u34 34) u98 98) u108 108),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3722,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R (R u86 Z1128 86) u88 88) u118 118),Z4901,(R (R (R u86 Z1128 86) u88 88) u118 118),(R (R (R u86 Z1128 86) u88 88) u118 118)⟩,⟨(R u106 Z2172 106),(R Z6375 u88 88),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3019 63),(R Z7668 u108 108),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z543 79),Z3886,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R (R Z1415 u20 20) u26 26),Z5187,(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u106 (R u102 Z2385 102) 106),Z6700,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,Z3177⟩,⟨⟨Z702,(R (R Z4371 u26 26) u90 90),Z702,Z702⟩,⟨Z1629,(R (R Z5576 u26 26) u90 90),Z1629,Z1629⟩,⟨(R u49 Z2596 49),Z7111,(R u49 Z2596 49),(R u49 Z2596 49)⟩,(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3359,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u15 Z734 15),(R (R Z4410 u26 26) u90 90),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1786 u36 36),Z5649,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2658,Z7227,Z2658,Z2658⟩⟩,⟨⟨(R u1 Z213 1),Z3575,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u84 Z950 84),Z4747,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2027,Z6060,Z2027,Z2027⟩,⟨Z2874,(R Z7518 u88 88),Z2874,Z2874⟩⟩,⟨⟨Z378,Z3774,Z378,Z378⟩,⟨Z1202,(R (R Z4973 u26 26) u90 90),Z1202,Z1202⟩,⟨(R Z2236 u108 108),Z6492,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3080,(R Z7723 u108 108),Z3080,Z3080⟩⟩,⟨⟨Z590,Z4038,Z590,Z590⟩,⟨Z1464,Z5452,Z1464,Z1464⟩,⟨Z2465,(R (R Z6844 u34 34) u98 98),Z2465,Z2465⟩,(R Z3229 u118 118)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3432,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u79 Z754 79),Z4462,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R u100 (R Z1865 u98 98) 100) u108 108),Z5750,(R (R u100 (R Z1865 u98 98) 100) u108 108),(R (R u100 (R Z1865 u98 98) 100) u108 108)⟩,⟨(R u100 (R u84 Z2689 84) 100),(R Z7311 u88 88),(R u100 (R u84 Z2689 84) 100),(R u100 (R u84 Z2689 84) 100)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3620,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R (R u84 Z1018 84) u88 88),(R (R Z4815 u26 26) u90 90),(R (R u84 Z1018 84) u88 88),(R (R u84 Z1018 84) u88 88)⟩,⟨(R u100 Z2061 100),(R Z6164 u118 118),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u49 Z2921 49),(R Z7548 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3829,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1285 u90 90),Z5042,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2312,(R (R Z6543 u34 34) u98 98),Z2312,Z2312⟩,⟨Z3108,(R (R Z7751 u34 34) u98 98),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z620 15),Z4108,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1500,(R (R Z5515 u26 26) u90 90),Z1500,Z1500⟩,⟨(R u49 Z2514 49),Z6971,(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u127 Z3253 127)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3493,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u79 Z787 79),Z4636,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1906 102),Z5853,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2750 u118 118),(R Z7395 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u15 Z308 15),Z3688,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1063,Z4877,Z1063,Z1063⟩,⟨(R u106 Z2110 106),(R (R Z6309 u34 34) u98 98),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z2986 u42 42),Z7635,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u106 Z498 106),Z3868,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1375,(R (R Z5112 u26 26) u90 90),Z1375,Z1375⟩,⟨Z2364,(R (R (R Z6562 u34 34) u98 98) u118 118),Z2364,Z2364⟩,⟨(R u63 Z3137 63),(R (R Z7825 u108 108) u118 118),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z671,Z4188,Z671,Z671⟩,⟨Z1553,(R (R Z5540 u26 26) u90 90),Z1553,Z1553⟩,⟨(R u113 Z2538 113),(R (R Z7029 u108 108) u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,(R u63 Z3269 63)⟩⟩,⟨⟨⟨(R u100 (R u84 Z177 84) 100),Z3538,(R u100 (R u84 Z177 84) 100),(R u100 (R u84 Z177 84) 100)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4708,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1977,Z5926,Z1977,Z1977⟩,⟨(R u127 Z2837 127),Z7471,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z354,Z3733,Z354,Z354⟩,⟨Z1136,Z4916,Z1136,Z1136⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z6388 u88 88),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u63 Z3030 63),(R Z7678 u108 108),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z551 79),Z3992,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u84 Z1425 84),(R (R Z5418 u26 26) u90 90),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u102 Z2389 102),(R (R Z6721 u34 34) u98 98),(R u102 Z2389 102),(R u102 Z2389 102)⟩,Z3194⟩,⟨⟨Z711,(R (R Z4377 u26 26) u90 90),Z711,Z711⟩,⟨Z1645,(R (R Z5580 u26 26) u90 90),Z1645,Z1645⟩,⟨(R u49 Z2607 49),(R (R Z7133 u34 34) u98 98),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3316⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3321,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z719,(R (R Z4390 u26 26) u90 90),Z719,Z719⟩,⟨(R Z1657 u88 88),(R (R Z5585 u26 26) u90 90),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2622 113),(R Z7156 u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u84 Z184 84),Z3545,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R (R Z887 u20 20) u22 22),Z4718,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2002,Z5988,Z2002,Z2002⟩,⟨(R u127 Z2849 127),(R Z7497 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z363,Z3758,Z363,Z363⟩,⟨Z1167,Z4953,Z1167,Z1167⟩,⟨Z2191,(R (R Z6411 u34 34) u98 98),Z2191,Z2191⟩,⟨(R u127 Z3049 127),(R (R Z7688 u34 34) u98 98),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z565,Z3998,Z565,Z565⟩,⟨(R u84 Z1437 84),(R (R Z5426 u26 26) u90 90),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u102 Z2394 102),(R Z6795 u88 88),(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3199⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3378,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u79 Z743 79),(R (R Z4415 u26 26) u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u100 Z1797 100),Z5704,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R (R Z2672 u20 20) u36 36),(R (R Z7249 u34 34) u98 98),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z232 65),Z3589,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u84 Z998 84),Z4763,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2039,(R Z6084 u108 108),Z2039,Z2039⟩,⟨Z2883,(R (R (R Z7523 u34 34) u88 88) u98 98),Z2883,Z2883⟩⟩,⟨⟨(R Z403 u88 88),Z3799,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1235,(R (R Z4978 u26 26) u90 90),Z1235,Z1235⟩,⟨Z2248,Z6520,Z2248,Z2248⟩,⟨Z3090,(R (R (R Z7736 u34 34) u98 98) u108 108),Z3090,Z3090⟩⟩,⟨⟨Z602,Z4052,Z602,Z602⟩,⟨Z1470,Z5482,Z1470,Z1470⟩,⟨Z2478,(R Z6881 u118 118),Z2478,Z2478⟩,(R u63 Z3238 63)⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3454,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u15 Z760 15),Z4522,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1871,Z5826,Z1871,Z1871⟩,⟨Z2700,(R Z7338 u108 108),Z2700,Z2700⟩⟩,⟨⟨(R u102 Z282 102),Z3651,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1023,(R (R Z4823 u26 26) u90 90),Z1023,Z1023⟩,⟨(R u102 (R u100 Z2069 100) 102),(R (R Z6196 u34 34) u98 98),(R u102 (R u100 Z2069 100) 102),(R u102 (R u100 Z2069 100) 102)⟩,⟨(R u113 Z2943 113),(R (R Z7560 u88 88) u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3843,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1344,Z5053,Z1344,Z1344⟩,⟨Z2326,(R (R (R Z6549 u34 34) u98 98) u108 108),Z2326,Z2326⟩,⟨Z3119,(R (R (R Z7757 u34 34) u98 98) u118 118),Z3119,Z3119⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4133 u26 26) u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u86 Z1528 86),(R (R Z5521 u26 26) u90 90),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2525 113),(R (R Z6992 u34 34) u98 98),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 Z3258 127)⟩⟩,⟨⟨⟨Z139,Z3501,Z139,Z139⟩,⟨(R u79 Z792 79),Z4674,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1923,Z5860,Z1923,Z1923⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z7413 u34 34) u98 98),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u79 Z328 79),Z3696,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u86 Z1108 86),Z4889,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u106 Z2119 106),(R Z6352 u88 88),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u106 Z2997 106),(R (R Z7645 u34 34) u98 98),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u15 Z513 15),Z3879,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1392,Z5144,Z1392,Z1392⟩,⟨Z2378,(R (R Z6568 u34 34) u98 98),Z2378,Z2378⟩,(R u127 Z3154 127)⟩,⟨⟨Z690,Z4327,Z690,Z690⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5563 u26 26) u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2546 49),(R Z7083 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3326,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z723,(R (R Z4402 u26 26) u90 90),Z723,Z723⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5605,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2633 113),Z7190,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z194,Z3553,Z194,Z194⟩,⟨Z917,Z4731,Z917,Z917⟩,⟨Z2010,(R Z6012 u108 108),Z2010,Z2010⟩,⟨Z2859,(R (R Z7507 u88 88) u108 108),Z2859,Z2859⟩⟩,⟨⟨Z370,Z3762,Z370,Z370⟩,⟨(R Z1177 u88 88),Z4962,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2198,Z6452,Z2198,Z2198⟩,⟨(R u127 Z3057 127),(R (R Z7694 u34 34) u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z579,Z4008,Z579,Z579⟩,⟨(R Z1443 u90 90),(R (R Z5430 u26 26) u90 90),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6818,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3216⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3395,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u79 Z747 79),(R (R Z4419 u26 26) u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u100 Z1801 100),Z5729,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u100 Z2681 100),(R (R Z7253 u34 34) u98 98),(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨(R u65 Z239 65),Z3613,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u84 Z1005 84),(R (R Z4799 u26 26) u90 90),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R (R Z2052 u36 36) u38 38),Z6102,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R (R Z2908 u88 88) u118 118),(R (R (R Z7527 u34 34) u88 88) u98 98),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨(R u1 Z414 1),Z3813,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1260 u26 26),Z5009,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R (R Z2263 u36 36) u42 42),(R (R Z6535 u34 34) u98 98),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3094,(R (R Z7741 u34 34) u98 98),Z3094,Z3094⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z4068 u26 26) u90 90),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1482,Z5500,Z1482,Z1482⟩,⟨(R Z2502 u108 108),(R (R Z6936 u34 34) u98 98),(R Z2502 u108 108),(R Z2502 u108 108)⟩,(R u63 Z3244 63)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3463,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u15 Z764 15),Z4544,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1893 u38 38),Z5830,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2707 49),(R (R Z7355 u34 34) u98 98),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z3668,(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨(R Z1048 u22 22),Z4835,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u100 Z2073 100),(R (R Z6254 u34 34) u98 98),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u113 Z2953 113),Z7584,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z470,Z3854,Z470,Z470⟩,⟨Z1351,(R (R Z5102 u26 26) u90 90),Z1351,Z1351⟩,⟨Z2344,(R (R Z6554 u34 34) u98 98),Z2344,Z2344⟩,⟨(R Z3123 u108 108),(R (R (R Z7762 u34 34) u98 98) u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z648 79),Z4146,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u86 Z1535 86),(R (R Z5530 u26 26) u90 90),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2529 113),(R (R (R Z6996 u34 34) u98 98) u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,(R u127 Z3262 127)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3517,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z811,Z4682,Z811,Z811⟩,⟨(R u102 Z1965 102),Z5868,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u63 Z2811 63),(R (R Z7434 u34 34) u98 98),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3706,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R (R u86 Z1124 86) u88 88) u118 118),Z4898,(R (R (R u86 Z1124 86) u88 88) u118 118),(R (R (R u86 Z1124 86) u88 88) u118 118)⟩,⟨Z2135,(R (R (R Z6363 u34 34) u88 88) u98 98),Z2135,Z2135⟩,⟨(R u106 Z3008 106),(R (R Z7649 u34 34) u98 98),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u15 Z524 15),Z3883,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1401,Z5178,Z1401,Z1401⟩,⟨(R u102 Z2382 102),(R (R Z6684 u108 108) u118 118),(R u102 Z2382 102),(R u102 Z2382 102)⟩,(R u127 Z3165 127)⟩,⟨⟨Z694,Z4364,Z694,Z694⟩,⟨Z1606,(R (R Z5573 u26 26) u90 90),Z1606,Z1606⟩,⟨(R u113 Z2571 113),(R (R Z7090 u88 88) u108 108),(R u113 Z2571 113),(R u113 Z2571 113)⟩,(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3353,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 Z730 15),(R (R Z4407 u26 26) u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1765,Z5640,Z1765,Z1765⟩,⟨Z2645,(R Z7206 u88 88),Z2645,Z2645⟩⟩,⟨⟨(R u1 Z201 1),Z3560,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z941 u20 20),(R (R Z4737 u26 26) u90 90),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2022,(R Z6048 u88 88),Z2022,Z2022⟩,⟨Z2870,(R (R (R Z7512 u34 34) u88 88) u98 98),Z2870,Z2870⟩⟩,⟨⟨Z375,Z3767,Z375,Z375⟩,⟨Z1190,(R (R Z4967 u26 26) u90 90),Z1190,Z1190⟩,⟨Z2211,(R Z6476 u108 108),Z2211,Z2211⟩,⟨Z3068,Z7715,Z3068,Z3068⟩⟩,⟨⟨Z586,Z4032,Z586,Z586⟩,⟨Z1454,Z5449,Z1454,Z1454⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6832,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3226⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3413,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u79 Z751 79),Z4446,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u100 Z1851 100),Z5741,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u84 Z2686 84),Z7275,(R u84 Z2686 84),(R u84 Z2686 84)⟩⟩,⟨⟨Z258,Z3617,Z258,Z258⟩,⟨(R u84 Z1012 84),Z4811,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u102 Z2058 102),(R (R Z6131 u34 34) u98 98),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z2912,(R Z7539 u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z434 65),Z3823,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1280,Z5032,Z1280,Z1280⟩,⟨Z2300,(R (R Z6540 u34 34) u98 98),Z2300,Z2300⟩,⟨Z3099,(R (R Z7748 u34 34) u98 98),Z3099,Z3099⟩⟩,⟨⟨(R Z617 u108 108),Z4098,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1496,Z5507,Z1496,Z1496⟩,⟨(R u49 Z2509 49),(R Z6952 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u127 Z3250 127)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3488,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u15 Z768 15),Z4628,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1900 102),Z5834,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2743 113),(R (R (R Z7360 u34 34) u98 98) u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z3683,(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨(R u86 Z1057 86),Z4855,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2107 u42 42),(R Z6288 u118 118),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2961,(R (R (R Z7595 u34 34) u98 98) u118 118),Z2961,Z2961⟩⟩,⟨⟨(R u106 Z489 106),Z3863,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1364,(R (R Z5109 u26 26) u90 90),Z1364,Z1364⟩,⟨Z2351,(R (R Z6558 u34 34) u98 98),Z2351,Z2351⟩,⟨(R u63 Z3127 63),(R (R Z7767 u34 34) u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4174,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1542,(R (R Z5537 u26 26) u90 90),Z1542,Z1542⟩,⟨(R u113 Z2534 113),Z7019,(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u63 Z3266 63)⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3524,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4696,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R u102 Z1974 102) u118 118),Z5872,(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨(R u63 Z2824 63),(R (R Z7449 u34 34) u98 98),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3726,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1129,Z4902,Z1129,Z1129⟩,⟨(R u106 Z2181 106),(R Z6376 u88 88),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u63 Z3023 63),Z7670,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z544 79),Z3976,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R (R Z1416 u20 20) u26 26),Z5188,(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u106 Z2386 106),(R Z6703 u118 118),(R u106 Z2386 106),(R u106 Z2386 106)⟩,Z3182⟩,⟨⟨Z703,(R (R Z4372 u26 26) u90 90),Z703,Z703⟩,⟨Z1630,(R (R Z5577 u26 26) u90 90),Z1630,Z1630⟩,⟨(R u49 Z2597 49),(R (R Z7118 u34 34) u98 98),(R u49 Z2597 49),(R u49 Z2597 49)⟩,(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3372,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z735 15),(R (R Z4411 u26 26) u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1787 u36 36),Z5650,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2668 u36 36),(R (R Z7228 u34 34) u98 98),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u65 Z221 65),Z3578,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z951 84),Z4748,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2028,(R (R Z6062 u34 34) u98 98),Z2028,Z2028⟩,⟨Z2875,(R Z7519 u88 88),Z2875,Z2875⟩⟩,⟨⟨Z379,Z3793,Z379,Z379⟩,⟨(R (R Z1203 u20 20) u22 22),(R (R Z4974 u26 26) u90 90),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R Z2237 u108 108),(R (R Z6493 u34 34) u98 98),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3081,(R Z7724 u108 108),Z3081,Z3081⟩⟩,⟨⟨Z591,Z4040,Z591,Z591⟩,⟨Z1465,Z5453,Z1465,Z1465⟩,⟨Z2471,(R (R (R Z6846 u34 34) u98 98) u118 118),Z2471,Z2471⟩,(R u63 Z3232 63)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3434,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u79 Z755 79),Z4464,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R u100 (R Z1866 u98 98) 100) u108 108),Z5751,(R (R u100 (R Z1866 u98 98) 100) u108 108),(R (R u100 (R Z1866 u98 98) 100) u108 108)⟩,⟨(R u100 Z2690 100),(R Z7313 u88 88),(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3642,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R (R u84 Z1019 84) u88 88),(R (R Z4818 u26 26) u90 90),(R (R u84 Z1019 84) u88 88),(R (R u84 Z1019 84) u88 88)⟩,⟨(R u100 Z2062 100),Z6182,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u49 Z2927 49),(R (R Z7550 u88 88) u118 118),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3830,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1286 u90 90),Z5044,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2313,(R (R Z6544 u34 34) u98 98),Z2313,Z2313⟩,⟨Z3110,(R (R (R Z7752 u34 34) u98 98) u118 118),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z621 15),Z4110,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1503,(R (R Z5517 u26 26) u90 90),Z1503,Z1503⟩,⟨(R u49 Z2515 49),(R (R Z6972 u34 34) u98 98),(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u127 Z3254 127)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3495,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u79 Z788 79),Z4638,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1907 102),Z5854,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2755,(R Z7399 u88 88),Z2755,Z2755⟩⟩,⟨⟨(R u15 Z309 15),Z3689,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1065,Z4878,Z1065,Z1065⟩,⟨(R u106 Z2112 106),(R (R Z6310 u34 34) u98 98),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R (R Z2989 u26 26) u42 42),Z7637,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R u106 Z500 106),Z3873,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1376,(R (R Z5113 u26 26) u90 90),Z1376,Z1376⟩,⟨(R (R Z2373 u38 38) u42 42),(R (R (R Z6563 u34 34) u98 98) u118 118),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u63 Z3140 63),Z7831,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z677,(R (R Z4313 u26 26) u90 90),Z677,Z677⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5541 u26 26) u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2540 113),(R Z7030 u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,(R u63 Z3270 63)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3539,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4712,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1978,(R Z5934 u108 108),Z1978,Z1978⟩,⟨(R u127 Z2840 127),(R Z7486 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z356,Z3735,Z356,Z356⟩,⟨Z1150,Z4917,Z1150,Z1150⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R Z6395 u88 88) u118 118),(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨(R u63 Z3031 63),(R (R Z7680 u108 108) u118 118),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z3993 u26 26) u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1426,(R (R Z5419 u26 26) u90 90),Z1426,Z1426⟩,⟨Z2390,(R Z6734 u88 88),Z2390,Z2390⟩,Z3195⟩,⟨⟨Z714,(R (R Z4378 u26 26) u90 90),Z714,Z714⟩,⟨(R Z1653 u88 88),(R (R Z5581 u26 26) u90 90),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2608 49),(R (R Z7134 u34 34) u98 98),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3323,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z720,(R (R Z4391 u26 26) u90 90),Z720,Z720⟩,⟨Z1659,(R (R Z5586 u26 26) u90 90),Z1659,Z1659⟩,⟨(R u113 Z2623 113),(R Z7170 u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u100 Z185 100),Z3546,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R (R Z889 u22 22) u26 26),Z4720,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2003,(R (R Z5990 u34 34) u98 98),Z2003,Z2003⟩,⟨(R u127 Z2850 127),(R Z7501 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z365,Z3759,Z365,Z365⟩,⟨Z1168,Z4954,Z1168,Z1168⟩,⟨Z2192,(R (R Z6412 u34 34) u98 98),Z2192,Z2192⟩,⟨(R u127 Z3050 127),(R (R Z7689 u34 34) u98 98),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z567,Z4000,Z567,Z567⟩,⟨(R u84 Z1438 84),(R (R Z5427 u26 26) u90 90),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2401,(R (R (R Z6796 u34 34) u88 88) u98 98),Z2401,Z2401⟩,Z3200⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3380,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u79 Z744 79),(R (R Z4416 u26 26) u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u100 Z1798 100),Z5726,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R (R Z2673 u20 20) u36 36),(R (R Z7250 u34 34) u98 98),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z233 65),Z3591,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u84 Z999 84),Z4764,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2040,Z6088,Z2040,Z2040⟩,⟨Z2884,(R (R (R Z7524 u34 34) u88 88) u98 98),Z2884,Z2884⟩⟩,⟨⟨(R Z404 u88 88),Z3800,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1248,Z4988,Z1248,Z1248⟩,⟨Z2249,(R Z6528 u118 118),Z2249,Z2249⟩,⟨Z3091,(R (R Z7737 u34 34) u98 98),Z3091,Z3091⟩⟩,⟨⟨Z603,(R (R Z4065 u26 26) u90 90),Z603,Z603⟩,⟨Z1471,Z5495,Z1471,Z1471⟩,⟨Z2479,(R Z6887 u88 88),Z2479,Z2479⟩,(R u63 Z3239 63)⟩⟩,⟨⟨⟨Z88,Z3456,Z88,Z88⟩,⟨(R u15 Z761 15),Z4530,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1885,Z5827,Z1885,Z1885⟩,⟨(R u49 Z2701 49),(R (R Z7343 u34 34) u98 98),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z3661,(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1038,(R (R Z4824 u26 26) u90 90),Z1038,Z1038⟩,⟨(R u102 Z2070 102),Z6210,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u113 Z2946 113),(R (R Z7562 u88 88) u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z455,Z3845,Z455,Z455⟩,⟨Z1345,Z5054,Z1345,Z1345⟩,⟨Z2339,(R (R (R Z6550 u34 34) u98 98) u108 108),Z2339,Z2339⟩,⟨(R Z3120 u108 108),(R (R (R Z7759 u34 34) u98 98) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4134 u26 26) u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1529,(R (R Z5527 u26 26) u90 90),Z1529,Z1529⟩,⟨(R u113 Z2526 113),(R (R Z6993 u34 34) u98 98),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u127 Z3259 127)⟩⟩,⟨⟨⟨Z141,Z3503,Z141,Z141⟩,⟨(R u79 Z793 79),Z4676,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u102 Z1952 102),Z5863,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R (R Z2778 u22 22) u38 38),Z7423,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u79 Z331 79),Z3697,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u86 Z1110 86),Z4890,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2122,(R Z6360 u88 88),Z2122,Z2122⟩,⟨Z3002,(R (R Z7646 u34 34) u98 98),Z3002,Z3002⟩⟩,⟨⟨(R u15 Z517 15),Z3880,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1393,Z5166,Z1393,Z1393⟩,⟨(R u106 (R u102 Z2379 102) 106),(R Z6584 u108 108),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,(R u127 Z3162 127)⟩,⟨⟨Z691,Z4328,Z691,Z691⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5564 u26 26) u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2548 49),(R Z7084 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3328,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u15 Z727 15),(R (R Z4404 u26 26) u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5626,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2634 113),(R (R Z7192 u34 34) u98 98),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3555,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z938 u20 20),Z4732,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2015,Z6032,Z2015,Z2015⟩,⟨Z2860,(R Z7508 u88 88),Z2860,Z2860⟩⟩,⟨⟨Z372,Z3763,Z372,Z372⟩,⟨(R Z1179 u88 88),Z4963,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2203,(R (R Z6454 u34 34) u98 98),Z2203,Z2203⟩,⟨(R u127 Z3061 127),(R (R (R Z7695 u34 34) u98 98) u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z580,Z4018,Z580,Z580⟩,⟨Z1447,Z5431,Z1447,Z1447⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6819 u34 34) u98 98),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3222⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3397,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u79 Z748 79),(R (R Z4420 u26 26) u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1811,Z5738,Z1811,Z1811⟩,⟨(R u84 Z2682 84),(R (R Z7254 u34 34) u98 98),(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨Z244,Z3614,Z244,Z244⟩,⟨(R u84 Z1006 84),Z4800,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z6116 u88 88),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R (R Z2909 u88 88) u118 118),(R (R (R Z7528 u34 34) u88 88) u98 98),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u1 Z415 1),Z3814,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1273,Z5010,Z1273,Z1273⟩,⟨(R (R Z2264 u36 36) u42 42),(R (R Z6536 u34 34) u98 98),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨Z3095,(R (R (R Z7743 u34 34) u98 98) u108 108),Z3095,Z3095⟩⟩,⟨⟨(R Z614 u108 108),Z4072,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1492,Z5503,Z1492,Z1492⟩,⟨(R Z2503 u108 108),(R Z6947 u88 88),(R Z2503 u108 108),(R Z2503 u108 108)⟩,(R u63 Z3247 63)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3464,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u15 Z765 15),Z4546,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1894 u38 38),Z5831,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2719 49),(R (R (R Z7357 u34 34) u98 98) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u86 Z290 86),Z3670,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u86 Z1051 86),Z4846,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2083,(R (R Z6256 u34 34) u98 98),Z2083,Z2083⟩,⟨(R u113 Z2955 113),(R (R Z7590 u34 34) u98 98),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z3858,(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨Z1355,(R (R Z5103 u26 26) u90 90),Z1355,Z1355⟩,⟨Z2345,(R (R Z6555 u34 34) u98 98),Z2345,Z2345⟩,⟨Z3124,(R (R Z7763 u34 34) u98 98),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z656 79),Z4158,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1536,(R (R Z5531 u26 26) u90 90),Z1536,Z1536⟩,⟨(R u113 Z2530 113),(R (R Z6998 u34 34) u98 98),(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u127 Z3263 127)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3519,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4686,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u118 118),Z5869,(R (R u102 (R Z1971 u98 98) 102) u118 118),(R (R u102 (R Z1971 u98 98) 102) u118 118)⟩,⟨(R u63 Z2814 63),(R (R Z7445 u34 34) u98 98),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3716,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R (R u86 Z1125 86) u88 88) u118 118),Z4899,(R (R (R u86 Z1125 86) u88 88) u118 118),(R (R (R u86 Z1125 86) u88 88) u118 118)⟩,⟨(R u106 Z2168 106),(R (R (R Z6364 u34 34) u88 88) u98 98),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R Z3013 u90 90),(R (R (R Z7650 u34 34) u98 98) u118 118),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z531 15),Z3884,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1404,Z5184,Z1404,Z1404⟩,⟨(R u102 Z2383 102),(R Z6688 u108 108),(R u102 Z2383 102),(R u102 Z2383 102)⟩,(R u127 Z3166 127)⟩,⟨⟨Z695,(R (R Z4369 u26 26) u90 90),Z695,Z695⟩,⟨Z1617,(R (R Z5574 u26 26) u90 90),Z1617,Z1617⟩,⟨(R u113 Z2576 113),(R Z7091 u88 88),(R u113 Z2576 113),(R u113 Z2576 113)⟩,(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3355,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u15 Z731 15),(R (R Z4408 u26 26) u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1782,Z5643,Z1782,Z1782⟩,⟨Z2647,(R Z7209 u88 88),Z2647,Z2647⟩⟩,⟨⟨(R u1 Z206 1),Z3561,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u84 Z948 84),Z4740,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2024,Z6052,Z2024,Z2024⟩,⟨Z2871,(R Z7515 u88 88),Z2871,Z2871⟩⟩,⟨⟨Z376,Z3769,Z376,Z376⟩,⟨Z1191,(R (R Z4968 u26 26) u90 90),Z1191,Z1191⟩,⟨Z2212,Z6480,Z2212,Z2212⟩,⟨Z3071,(R Z7716 u118 118),Z3071,Z3071⟩⟩,⟨⟨Z588,Z4034,Z588,Z588⟩,⟨Z1455,Z5450,Z1455,Z1455⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6841 u34 34) u98 98),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R Z3227 u118 118)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3417,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u79 Z752 79),Z4456,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u100 Z1854 100),Z5747,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u100 Z2687 100),(R (R Z7297 u34 34) u98 98),(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨(R Z268 u22 22),Z3618,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u84 Z1016 84),(R (R Z4813 u26 26) u90 90),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u102 Z2059 102),(R (R Z6132 u34 34) u98 98),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u49 Z2914 49),(R Z7542 u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3826,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1282 u90 90),Z5033,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2303,(R (R Z6541 u34 34) u98 98),Z2303,Z2303⟩,⟨Z3101,(R (R (R Z7749 u34 34) u98 98) u108 108),Z3101,Z3101⟩⟩,⟨⟨Z618,Z4100,Z618,Z618⟩,⟨Z1497,(R (R Z5509 u26 26) u90 90),Z1497,Z1497⟩,⟨(R u49 Z2510 49),(R Z6955 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u127 Z3251 127)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3489,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u79 Z785 79),Z4630,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u102 Z1901 102),Z5835,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2744 113),Z7380,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z300,Z3684,Z300,Z300⟩,⟨(R u86 Z1058 86),Z4856,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2108 u42 42),(R Z6296 u88 88),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z2965,Z7615,Z2965,Z2965⟩⟩,⟨⟨(R u106 Z492 106),Z3864,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1366,(R (R Z5110 u26 26) u90 90),Z1366,Z1366⟩,⟨Z2352,(R (R Z6559 u34 34) u98 98),Z2352,Z2352⟩,⟨(R u63 Z3128 63),(R (R (R Z7768 u34 34) u98 98) u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4176,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u86 Z1546 86),(R (R Z5538 u26 26) u90 90),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2535 113),(R Z7020 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,(R u63 Z3267 63)⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3525,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4698,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R u102 (R Z1975 u98 98) 102) u118 118),(R (R Z5914 u34 34) u98 98),(R (R u102 (R Z1975 u98 98) 102) u118 118),(R (R u102 (R Z1975 u98 98) 102) u118 118)⟩,⟨(R u63 Z2826 63),(R (R Z7450 u34 34) u98 98),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z349,Z3729,Z349,Z349⟩,⟨Z1130,(R (R Z4907 u26 26) u90 90),Z1130,Z1130⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),(R Z6380 u88 88),(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,⟨(R u63 Z3024 63),(R Z7671 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z545 79),Z3978,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R (R Z1418 u20 20) u26 26),Z5191,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u106 Z2387 106),(R Z6712 u118 118),(R u106 Z2387 106),(R u106 Z2387 106)⟩,Z3185⟩,⟨⟨Z705,(R (R Z4374 u26 26) u90 90),Z705,Z705⟩,⟨Z1631,(R (R Z5578 u26 26) u90 90),Z1631,Z1631⟩,⟨(R u49 Z2598 49),(R Z7123 u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3373,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u15 Z739 15),(R (R Z4412 u26 26) u90 90),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1788 u36 36),Z5661,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2669 u20 20),Z7230,(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R u65 Z225 65),Z3579,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u84 Z952 84),Z4749,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2029,(R (R Z6063 u34 34) u98 98),Z2029,Z2029⟩,⟨Z2878,(R (R Z7520 u88 88) u118 118),Z2878,Z2878⟩⟩,⟨⟨(R Z400 u88 88),Z3794,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R (R Z1204 u20 20) u22 22),(R (R Z4975 u26 26) u90 90),(R (R Z1204 u20 20) u22 22),(R (R Z1204 u20 20) u22 22)⟩,⟨(R Z2238 u108 108),(R (R Z6494 u34 34) u98 98),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3085,(R (R Z7725 u108 108) u118 118),Z3085,Z3085⟩⟩,⟨⟨Z593,Z4044,Z593,Z593⟩,⟨Z1466,Z5458,Z1466,Z1466⟩,⟨Z2475,(R Z6864 u108 108),Z2475,Z2475⟩,(R u63 Z3233 63)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3437,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u79 Z757 79),Z4482,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u100 (R Z1867 u98 98) 100),Z5823,(R u100 (R Z1867 u98 98) 100),(R u100 (R Z1867 u98 98) 100)⟩,⟨(R u84 Z2691 84),(R Z7316 u88 88),(R u84 Z2691 84),(R u84 Z2691 84)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3644,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u84 Z1020 84),(R (R Z4820 u26 26) u90 90),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z2065,Z6186,Z2065,Z2065⟩,⟨(R u49 Z2930 49),(R Z7553 u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3831,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1287,Z5047,Z1287,Z1287⟩,⟨Z2315,(R (R Z6546 u34 34) u98 98),Z2315,Z2315⟩,⟨Z3112,(R (R Z7753 u34 34) u98 98),Z3112,Z3112⟩⟩,⟨⟨(R u15 Z622 15),Z4112,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1504,(R (R Z5518 u26 26) u90 90),Z1504,Z1504⟩,⟨(R u49 Z2518 49),Z6975,(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u127 Z3255 127)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3496,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u79 Z789 79),Z4642,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1911,Z5855,Z1911,Z1911⟩,⟨Z2764,(R (R (R Z7401 u34 34) u88 88) u98 98),Z2764,Z2764⟩⟩,⟨⟨(R u15 Z314 15),Z3690,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1069,Z4879,Z1069,Z1069⟩,⟨(R u106 Z2113 106),(R (R Z6312 u34 34) u98 98),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z7638 u108 108),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u106 Z503 106),Z3874,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1388,(R (R Z5114 u26 26) u90 90),Z1388,Z1388⟩,⟨(R u106 Z2375 106),(R (R (R Z6564 u34 34) u98 98) u118 118),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3151 127),(R (R Z7844 u108 108) u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z680,(R (R Z4314 u26 26) u90 90),Z680,Z680⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5560 u26 26) u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2542 49),(R Z7034 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R u63 Z3271 63)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3540,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z864,Z4713,Z864,Z864⟩,⟨Z1989,Z5958,Z1989,Z1989⟩,⟨(R u127 Z2841 127),(R Z7489 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z357,Z3739,Z357,Z357⟩,⟨Z1151,Z4918,Z1151,Z1151⟩,⟨(R u106 (R Z2187 u98 98) 106),(R (R Z6396 u88 88) u118 118),(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨(R u63 Z3036 63),(R Z7685 u118 118),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z3994 u26 26) u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1427,(R (R Z5420 u26 26) u90 90),Z1427,Z1427⟩,⟨(R u106 (R u102 Z2391 102) 106),Z6741,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,Z3196⟩,⟨⟨Z715,(R (R Z4379 u26 26) u90 90),Z715,Z715⟩,⟨(R Z1654 u88 88),(R (R Z5582 u26 26) u90 90),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2609 49),(R (R (R Z7135 u34 34) u98 98) u118 118),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3318⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33709 ok33709)
