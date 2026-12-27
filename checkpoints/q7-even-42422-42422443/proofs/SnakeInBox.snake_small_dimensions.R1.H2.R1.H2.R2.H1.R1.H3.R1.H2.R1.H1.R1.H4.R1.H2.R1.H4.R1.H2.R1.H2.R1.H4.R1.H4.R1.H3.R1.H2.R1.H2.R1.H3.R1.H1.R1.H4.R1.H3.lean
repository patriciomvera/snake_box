import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s26880 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440993) (lf 57349) (lf 57349)) (node (lf 8191210140627507527822) (lf 136352327729216) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1468229559387742214) (lf 1004423676739420234) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 7449960527) (lf 7969840207837843128358) (lf 7449960527) (lf 7449960527))) (node (node (lf 1006739467) (lf 138546787287075) (lf 1006739467) (lf 1006739467)) (node (lf 1400875) (lf 122607492390962) (lf 1400875) (lf 1400875)) (node (lf 64327135158293) (lf 8560036922513145774088) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528306077753) (lf 8117540273311982485564) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 46731190542357) (lf 83569326489624) (lf 46731190542357) (lf 46731190542357)) (node (lf 3154452497) (lf 1004400583371014164) (lf 3154452497) (lf 3154452497)) (node (lf 53332555817045) (lf 8707691942095406694412) (lf 53332555817045) (lf 53332555817045)) (lf 9445872510601273245884)) (node (node (lf 7969822190145161576584) (lf 786472) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 32439015923739) (lf 1044940128051331110) (lf 32439015923739) (lf 32439015923739)) (node (lf 15638241445) (lf 8707836061681529323540) (lf 15638241445) (lf 15638241445)) (lf 3522847))) (node (node (node (lf 7158066364012550996100) (lf 3195245) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351843) (lf 16912449632) (lf 1351843) (lf 1351843)) (node (lf 58829979639883) (lf 1062968272133914712) (lf 58829979639883) (lf 58829979639883)) (node (lf 8255332435) (lf 7969822195638356869162) (lf 8255332435) (lf 8255332435))) (node (node (lf 13624500363) (lf 5637472272) (lf 13624500363) (lf 13624500363)) (node (lf 4094009387) (lf 1004403881100640264) (lf 4094009387) (lf 4094009387)) (node (lf 103367511432038939215151174) (lf 7453331357280361742344) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905641238713) (lf 9003056061838852423768) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1677910023) (lf 83569326850072) (lf 1677910023) (lf 1677910023)) (node (lf 1466419) (lf 1044957719029415956) (lf 1466419) (lf 1466419)) (node (lf 16980353181) (lf 8117306064141126238228) (lf 16980353181) (lf 16980353181)) (lf 2023615)) (node (node (lf 1286173) (lf 138546787516456) (lf 1286173) (lf 1286173)) (node (lf 68723839311901) (lf 1062972119015325738) (lf 68723839311901) (lf 68723839311901)) (node (lf 16577781959) (lf 8707628904894762926116) (lf 16577781959) (lf 16577781959)) (lf 3309875))) (node (node (node (lf 11074117765) (lf 3506553) (lf 11074117765) (lf 11074117765)) (node (lf 56628540203047) (lf 119852807913550) (lf 56628540203047) (lf 56628540203047)) (node (lf 15906611341) (lf 5460866824533992112136) (lf 15906611341) (lf 15906611341)) (node (lf 112434676557187077582389332) (lf 8117513246216660074546) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 11611119757) (lf 638992) (lf 11611119757) (lf 11611119757)) (node (lf 59926403915789) (lf 1004392886252634124) (lf 59926403915789) (lf 59926403915789)) (node (lf 53332287348761) (lf 9003001974662858768392) (lf 53332287348761) (lf 53332287348761)) (lf 16980599003)) (node (node (lf 13745439023113) (lf 8043555121041219354652) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107859607) (lf 1004406082002976804) (lf 101717107859607) (lf 101717107859607)) (node (lf 876645) (lf 6789203541226405904404) (lf 876645) (lf 876645)) (lf 3187075)) (node (node (lf 121506572230805) (lf 981879283209945132) (lf 121506572230805) (lf 121506572230805)) (node (lf 1135012671898615964) (lf 1004413779926663224) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 7449976939) (lf 8117459195324550135844) (lf 7449976939) (lf 7449976939)) (lf 3260741))) (node (node (node (lf 11208351879) (lf 83568521142296) (lf 11208351879) (lf 11208351879)) (node (lf 3825541159) (lf 1135043453861691476) (lf 3825541159) (lf 3825541159)) (node (lf 12470512451469814947858) (lf 6789140484234552836104) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 7986798647) (lf 7969939296925250109496) (lf 7986798647) (lf 7986798647))) (node (node (lf 5570207763) (lf 138546787287056) (lf 5570207763) (lf 5570207763)) (node (lf 8707709974640019669132) (lf 1004421473555382284) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 67626206978131) (lf 8560027917512914272268) (lf 67626206978131) (lf 67626206978131)) (lf 114852675792889672658419804)) (node (node (lf 119307280507029) (lf 1134992876326518812) (lf 119307280507029) (lf 119307280507029)) (node (lf 35737953443865) (lf 1099000915631702052) (lf 35737953443865) (lf 35737953443865)) (node (lf 1990851) (lf 7453331363877431509012) (lf 1990851) (lf 1990851)) (lf 3457297)) (node (node (lf 270359) (lf 981880383795314734) (lf 270359) (lf 270359)) (node (lf 9445602264933595545760) (lf 1004423675799896124) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15772246187) (lf 7453250308979743342630) (lf 15772246187) (lf 15772246187)) (lf 3359063)))) (node (node (node (node (lf 90119) (lf 3539297) (lf 90119) (lf 90119)) (node (lf 2214797329) (lf 14362001492) (lf 2214797329) (lf 2214797329)) (node (lf 1777863) (lf 1099000918181838922) (lf 1777863) (lf 1777863)) (node (lf 16040911023) (lf 7969939287029645459494) (lf 16040911023) (lf 16040911023))) (node (node (lf 5033287691) (lf 702645106632753168) (lf 5033287691) (lf 5033287691)) (node (lf 102816082665643) (lf 122610042732607) (lf 102816082665643) (lf 102816082665643)) (node (lf 7852466261) (lf 8560054936911655288840) (lf 7852466261) (lf 7852466261)) (node (lf 113643749955258445950812216) (lf 8707908141265799938108) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10182981044251920580612) (lf 100065759117336) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 7583686673) (lf 1004406080929234964) (lf 7583686673) (lf 7583686673)) (node (lf 51133398294557) (lf 9002956940865608237068) (lf 51133398294557) (lf 51133398294557)) (lf 115457138689183988937637950)) (node (node (lf 6107127819) (lf 1135012667535654952) (lf 6107127819) (lf 6107127819)) (node (lf 103916399648923) (lf 1099000915765919782) (lf 103916399648923) (lf 103916399648923)) (node (lf 1099008067021611172) (lf 8707908119275567382548) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3260709))) (node (node (node (lf 2483101701) (lf 3285391) (lf 2483101701) (lf 2483101701)) (node (lf 1351717) (lf 864793388674187322) (lf 1351717) (lf 1351717)) (node (lf 1486246156383641610) (lf 1044956072647655516) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 16846332147) (lf 8117513241818613563434) (lf 16846332147) (lf 16846332147))) (node (node (lf 80999653353768227677749252) (lf 136347495235600) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 24741897609229) (lf 1004418174752014344) (lf 24741897609229) (lf 24741897609229)) (node (lf 135804250415315) (lf 8560136001704948105224) (lf 135804250415315) (lf 135804250415315)) (node (lf 9445854497302812360920) (lf 9003074085033454960744) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 5838659603) (lf 963853889584152600) (lf 5838659603) (lf 5838659603)) (node (lf 102816619585683) (lf 1099000914557960212) (lf 102816619585683) (lf 102816619585683)) (node (lf 778331) (lf 6272640663966070390804) (lf 778331) (lf 778331)) (lf 2105473)) (node (node (lf 18143888187405) (lf 102266124582956) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115557187741) (lf 1004411580500721714) (lf 106115557187741) (lf 106115557187741)) (node (lf 66528037642343) (lf 9002812838871671652388) (lf 66528037642343) (lf 66528037642343)) (lf 3359035))) (node (node (node (lf 1006706695) (lf 3375485) (lf 1006706695) (lf 1006706695)) (node (lf 88859811120682653817520134) (lf 981902372551442516) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12322848423038629232654) (lf 8559919828922833928200) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 13724936103172250566740) (lf 8560262125584258891826) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 5301739535) (lf 786448) (lf 5301739535) (lf 5301739535)) (node (lf 130303739125925) (lf 860285394758287372) (lf 130303739125925) (lf 130303739125925)) (node (lf 66526426865689) (lf 6124985642184786214924) (lf 66526426865689) (lf 66526426865689)) (lf 16846250203)) (node (node (lf 31338296188949) (lf 117658213859356) (lf 31338296188949) (lf 31338296188949)) (node (lf 7010591510958326464662) (lf 1004413778584485924) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 942187) (lf 8560090972305744085012) (lf 942187) (lf 942187)) (lf 3285391)) (node (node (lf 121506840682645) (lf 1116987273641852972) (lf 121506840682645) (lf 121506840682645)) (node (lf 516151) (lf 990896933730746424) (lf 516151) (lf 516151)) (node (lf 7449960523) (lf 8117513238520078680100) (lf 7449960523) (lf 7449960523)) (lf 3211591))) (node (node (node (lf 13356032135) (lf 1597524) (lf 13356032135) (lf 13356032135)) (node (lf 57728185999399) (lf 1135024762163822678) (lf 57728185999399) (lf 57728185999399)) (node (lf 1089990970954113218) (lf 7969732104954111623176) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130775) (lf 8560262128882793775160) (lf 16712130775) (lf 16712130775))) (node (node (lf 5570453523) (lf 119853210615824) (lf 5570453523) (lf 5570453523)) (node (lf 96218744414351) (lf 1044957718492545036) (lf 96218744414351) (lf 96218744414351)) (node (lf 67626072694859) (lf 7305658327697637818380) (lf 67626072694859) (lf 67626072694859)) (lf 139105067245789)) (node (node (lf 101715631349909) (lf 819749693805658152) (lf 101715631349909) (lf 101715631349909)) (node (lf 106115288719513) (lf 860288695038050342) (lf 106115288719513) (lf 106115288719513)) (node (lf 7315726437) (lf 8707709960891962720276) (lf 7315726437) (lf 7315726437)) (lf 3326229)) (node (node (lf 1319067) (lf 102266795671606) (lf 1319067) (lf 1319067)) (node (lf 1663171) (lf 1062972120223285308) (lf 1663171) (lf 1663171)) (node (lf 110016824881924623630630956) (lf 9002776811174164250662) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3211609)))) (node (node (node (node (lf 9518673074317735018500) (lf 3309923) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 10805813401) (lf 16912449620) (lf 10805813401) (lf 10805813401)) (node (lf 14564253833) (lf 1044957723190165586) (lf 14564253833) (lf 14564253833)) (node (lf 7584211049) (lf 8707836071577133973542) (lf 7584211049) (lf 7584211049))) (node (node (lf 9597722763) (lf 981868287690473488) (lf 9597722763) (lf 9597722763)) (node (lf 102816082649227) (lf 1004384089891045384) (lf 102816082649227) (lf 102816082649227)) (node (lf 6241820693) (lf 8117369107938839773192) (lf 6241820693) (lf 6241820693)) (node (lf 136905775554793) (lf 8707854105766852788298) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 86321931657349) (lf 119856968712216) (lf 86321931657349) (lf 86321931657349)) (node (lf 7583834157) (lf 1004413777510744084) (lf 7583834157) (lf 7583834157)) (node (lf 68725987057693) (lf 9003001976861882023948) (lf 68725987057693) (lf 68725987057693)) (lf 2105567)) (node (node (lf 12550643867) (lf 7516880936) (lf 12550643867) (lf 12550643867)) (node (lf 9224227824150620029082) (lf 945860936517435434) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7047274567) (lf 6936723459416915230756) (lf 7047274567) (lf 7047274567)) (lf 3211559))) (node (node (node (lf 106501) (lf 3228021) (lf 106501) (lf 106501)) (node (lf 10773348921001831055364) (lf 981890277923520576) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1941707) (lf 1098999268176199772) (lf 1941707) (lf 1941707)) (node (lf 16577880243) (lf 7969822200036403380274) (lf 16577880243) (lf 16577880243))) (node (node (lf 9887652997285959254020) (lf 94564442800144) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 59926403964941) (lf 1044957718224109576) (lf 59926403964941) (lf 59926403964941)) (node (lf 9076798002144061571222) (lf 8117513223126915891208) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 9445854497302006923448)) (node (node (lf 12282175639) (lf 981868289167409176) (lf 12282175639) (lf 12282175639)) (node (lf 1089971177395601554) (lf 1004393987374891044) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1827031) (lf 7969741118750436147220) (lf 1827031) (lf 1827031)) (lf 8658034785)) (node (node (lf 51129237020685) (lf 11543511084) (lf 51129237020685) (lf 51129237020685)) (node (lf 106115557073053) (lf 990896933328093234) (lf 106115557073053) (lf 106115557073053)) (node (lf 13282196226605860044900) (lf 7969822192339821985828) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3522875))) (node (node (node (lf 2617368583) (lf 3359103) (lf 2617368583) (lf 2617368583)) (node (lf 1035927981531652258) (lf 119853210615892) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 63227757764691) (lf 6789068426640514777096) (lf 63227757764691) (lf 63227757764691)) (node (lf 1135043461982863588) (lf 9003074055346641010738) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 11745222791) (lf 105559559241744) (lf 11745222791) (lf 11745222791)) (node (lf 103915460010125) (lf 860290892316508172) (lf 103915460010125) (lf 103915460010125)) (node (lf 12691900403601495457816) (lf 7748299120674179547148) (lf 12691900403601495457816) (lf 12691900403601495457816)) (lf 68727732084845)) (node (node (lf 48932092846089) (lf 138548935098396) (lf 48932092846089) (lf 48932092846089)) (node (lf 9076653868811560468630) (lf 1004421475165995044) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892581) (lf 7453313349478921994260) (lf 1892581) (lf 1892581)) (lf 3293449)) (node (node (lf 121508719730837) (lf 105564793733166) (lf 121508719730837) (lf 121508719730837)) (node (lf 1564847) (lf 1062972119954849848) (lf 1564847) (lf 1564847)) (node (lf 16040960235) (lf 9002983975657512042532) (lf 16040960235) (lf 16040960235)) (lf 3244363))) (node (node (node (lf 9740061023700435124228) (lf 1597552) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7046766629) (lf 1135026961187209306) (lf 7046766629) (lf 7046766629)) (node (lf 8929206034056095482002) (lf 6272640657369000624136) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781975) (lf 9003002001051137835064) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161191059) (lf 138546787385360) (lf 14161191059) (lf 14161191059)) (node (lf 855780147877691534) (lf 1099000914021089292) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 104576584825608357357895706) (lf 9002758782482003574796) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 139104664527037)) (node (node (lf 119309428007061) (lf 11677319208) (lf 119309428007061) (lf 119309428007061)) (node (lf 105565532897432) (lf 846767995786592294) (lf 105565532897432) (lf 105565532897432)) (node (lf 7852630117) (lf 9002920916466635718676) (lf 7852630117) (lf 7852630117)) (lf 3522841)) (node (node (lf 1826977) (lf 138550679928886) (lf 1826977) (lf 1826977)) (node (lf 21744091140) (lf 1004418178912763974) (lf 21744091140) (lf 21744091140)) (node (lf 13429788193594314358828) (lf 9002812839971183280166) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3440987)))) (node (node (node (node (lf 1335429) (lf 3309929) (lf 1335429) (lf 1335429)) (node (lf 303139) (lf 14630518874) (lf 303139) (lf 303139)) (node (lf 1908873) (lf 1099000918718709842) (lf 1908873) (lf 1908873)) (node (lf 1990771) (lf 9003056034351061729318) (lf 1990771) (lf 1990771))) (node (node (lf 11476787339) (lf 85769423388688) (lf 11476787339) (lf 11476787339)) (node (lf 8633913990596238000266) (lf 1004393985495842824) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 48934106587207) (lf 7969822176946659196936) (lf 48934106587207) (lf 48934106587207)) (node (lf 141303956283625) (lf 9003002015344788996178) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 83572884127876) (lf 819738700702728216) (lf 83572884127876) (lf 83572884127876)) (node (lf 7583637521) (lf 1004421474092253204) (lf 7583637521) (lf 7583637521)) (node (lf 12839492372788973043740) (lf 6789140490831622602772) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 2056415)) (node (node (lf 12550627467) (lf 1117010363385823272) (lf 12550627467) (lf 12550627467)) (node (lf 35738222026797) (lf 1004423674591936554) (lf 35738222026797) (lf 35738222026797)) (node (lf 15638257863) (lf 8117315080136474017828) (lf 15638257863) (lf 15638257863)) (lf 3309867))) (node (node (node (lf 9463472261) (lf 3252619) (lf 9463472261) (lf 9463472261)) (node (lf 125355869642914) (lf 981890279399964736) (lf 125355869642914) (lf 125355869642914)) (node (lf 15906463885) (lf 1099005865245966440) (lf 15906463885) (lf 15906463885)) (node (lf 9224480056519836713138) (lf 9002857882564526833714) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11610988683) (lf 1135002771930857488) (lf 11610988683) (lf 11610988683)) (node (lf 7315365933) (lf 1099000913752653832) (lf 7315365933) (lf 7315365933)) (node (lf 53332287348821) (lf 8560262102494514708488) (lf 53332287348821) (lf 53332287348821)) (lf 8255266907)) (node (node (lf 12282159239) (lf 85767544438812) (lf 12282159239) (lf 12282159239)) (node (lf 31339772796967) (lf 1004400584444756004) (lf 31339772796967) (lf 31339772796967)) (node (lf 106390194929471084095537184) (lf 6789167512429386874900) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 17249050817)) (node (node (lf 85837127663781805736280084) (lf 981879282807242796) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 864795044787617948) (lf 1098983324385181746) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 16712016103) (lf 9002839860469435924516) (lf 16712016103) (lf 16712016103)) (lf 3547567))) (node (node (node (lf 9597689991) (lf 3506559) (lf 9597689991) (lf 9597689991)) (node (lf 2751782949) (lf 7516979284) (lf 2751782949) (lf 2751782949)) (node (lf 50033618214931) (lf 8117233999950018412552) (lf 50033618214931) (lf 50033618214931)) (node (lf 138555110105316) (lf 9002857885863061717048) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 1140957193) (lf 119852807913488) (lf 1140957193) (lf 1140957193)) (node (lf 846771849111306380) (lf 1004413776973873164) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16711884953) (lf 6125057699778824273932) (lf 16711884953) (lf 16711884953)) (lf 68727329366109)) (node (node (lf 84628054252200188107210760) (lf 963856087936303132) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 66524816023607) (lf 1044957720103157796) (lf 66524816023607) (lf 66524816023607)) (node (lf 1876131) (lf 8560117993903508357140) (lf 1876131) (lf 1876131)) (lf 3244301)) (node (node (lf 8117414157133615939732) (lf 864786793483468846) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115557171361) (lf 1004413780195098684) (lf 106115557171361) (lf 106115557171361)) (node (lf 16040943819) (lf 8707908128071660404772) (lf 16040943819) (lf 16040943819)) (lf 3539279))) (node (node (node (lf 10268778631) (lf 117660831105108) (lf 10268778631) (lf 10268778631)) (node (lf 3825541129) (lf 122605479125012) (lf 3825541129) (lf 3825541129)) (node (lf 6241820755) (lf 7453232278088559411208) (lf 6241820755) (lf 6241820755)) (node (lf 66528440393833) (lf 8560199080687033729084) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14161240211) (lf 774702701744554008) (lf 14161240211) (lf 14161240211)) (node (lf 4362461229) (lf 1004393986301149204) (lf 4362461229) (lf 4362461229)) (node (lf 9224371956933029675162) (lf 9002812825677532119052) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 9445872513900345131196)) (node (node (lf 6789122479188201341064) (lf 12885426216) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1116998273120780440) (lf 972882534013272102) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 7852564517) (lf 8707809040083765051412) (lf 7852564517) (lf 7852564517)) (lf 3522845)) (node (node (lf 1237135) (lf 12885590080) (lf 1237135) (lf 1237135)) (node (lf 56630687948871) (lf 1062972120894373958) (lf 56630687948871) (lf 56630687948871)) (node (lf 16980484269) (lf 8560118003799113007142) (lf 16980484269) (lf 16980484269)) (lf 3277149))))) (node (node (node (node (node (lf 90117) (lf 3473761) (lf 90117) (lf 90117)) (node (lf 2214830105) (lf 138551351017536) (lf 2214830105) (lf 2214830105)) (node (lf 15503909063) (lf 1044957722653294666) (lf 15503909063) (lf 15503909063)) (node (lf 7449927727) (lf 8560136018197622521894) (lf 7449927727) (lf 7449927727))) (node (node (lf 2885787659) (lf 117655261069347) (lf 2885787659) (lf 2885787659)) (node (lf 90068884532267570048622626) (lf 122608834625599) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 6241853525) (lf 8707610875103090622472) (lf 6241853525) (lf 6241853525)) (node (lf 66528305946681) (lf 8560262131081817030716) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10182728842672787832836) (lf 83570400231448) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 7583686697) (lf 860288693830090772) (lf 7583686697) (lf 7583686697)) (node (lf 68725987057755) (lf 8560136003903971360780) (lf 68725987057755) (lf 68725987057755)) (lf 1056887)) (node (node (lf 7969822190145161560200) (lf 917544) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 94905178124558541550665754) (lf 1044957720237375526) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16443613413) (lf 9002983966861419020308) (lf 16443613413) (lf 16443613413)) (lf 3178789))) (node (node (node (lf 1089541) (lf 3244397) (lf 1089541) (lf 1089541)) (node (lf 1368227) (lf 16643981424) (lf 1368227) (lf 1368227)) (node (lf 50033081278475) (lf 1062972122102333528) (lf 50033081278475) (lf 50033081278475)) (node (lf 8255332403) (lf 8560118005998136262698) (lf 8255332403) (lf 8255332403))) (node (node (lf 7453250302387237781643) (lf 117653515862032) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3020251149) (lf 1004406080123928584) (lf 3020251149) (lf 3020251149)) (node (lf 103367511432038939215151126) (lf 7748479262460251439112) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905641107641) (lf 9003074076237361938520) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 3691192343) (lf 83570400591896) (lf 3691192343) (lf 3691192343)) (node (lf 63225878470707) (lf 1062954525352886292) (lf 63225878470707) (lf 63225878470707)) (node (lf 138553297944732) (lf 8560027921910960783380) (lf 138553297944732) (lf 138553297944732)) (lf 1958111)) (node (node (lf 15944730714125) (lf 1135043453861691432) (lf 15944730714125) (lf 15944730714125)) (node (lf 11658900734477227884572) (lf 1098983323848310826) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 16577781927) (lf 6789203550022498926628) (lf 16577781927) (lf 16577781927)) (lf 3326259))) (node (node (node (lf 11074183301) (lf 3539321) (lf 11074183301) (lf 11074183301)) (node (lf 56628540137479) (lf 6443139150) (lf 56628540137479) (lf 56628540137479)) (node (lf 129757137682572) (lf 6124949611188743929864) (lf 129757137682572) (lf 129757137682572)) (node (lf 13724936103172250681444) (lf 8560235103986494619698) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 774704907278172292) (lf 688144) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 59927477723149) (lf 1004393985764278284) (lf 59927477723149) (lf 59927477723149)) (node (lf 66526426882073) (lf 8707908112678497615880) (lf 66526426882073) (lf 66526426882073)) (lf 16980598971)) (node (node (lf 31337759301653) (lf 9297933718055750565916) (lf 31337759301653) (lf 31337759301653)) (node (lf 135802102669479) (lf 891817740586237988) (lf 135802102669479) (lf 135802102669479)) (node (lf 876647) (lf 6936777493816350752788) (lf 876647) (lf 876647)) (lf 3219847)) (node (node (lf 103914386186381) (lf 981879284283686956) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564735) (lf 1004418177973239864) (lf 1564735) (lf 1564735)) (node (lf 8255283307) (lf 7969903257133114802212) (lf 8255283307) (lf 8255283307)) (lf 3293509))) (node (node (node (lf 13355835527) (lf 1335336) (lf 13355835527) (lf 13355835527)) (node (lf 2751782921) (lf 981902372954128470) (lf 2751782921) (lf 2751782921)) (node (lf 12470512453668838203410) (lf 6936714436824497684488) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 7986667575) (lf 8117513249515194957880) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570224147) (lf 117654187327504) (lf 5570224147) (lf 5570224147)) (node (lf 1062952877763625100) (lf 990896930777956364) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 51133398278171) (lf 8707601870102859120652) (lf 51133398278171) (lf 51133398278171)) (lf 114852675792889672658419772)) (node (node (lf 101715094462601) (lf 981870487116922908) (lf 101715094462601) (lf 101715094462601)) (node (lf 66524816023593) (lf 1004396186532397094) (lf 66524816023593) (lf 66524816023593)) (node (lf 1990819) (lf 7969840197942238478356) (lf 1990819) (lf 1990819)) (lf 3227925)) (node (node (lf 221207) (lf 9298140893534214635566) (lf 221207) (lf 221207)) (node (lf 1153027620231151776) (lf 1044938474622804028) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 9224444023324234301610) (lf 7969759143044550311974) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3424599)))) (node (node (node (node (lf 155655) (lf 3162467) (lf 155655) (lf 155655)) (node (lf 6509830169) (lf 14630469716) (lf 6509830169) (lf 6509830169)) (node (lf 1908935) (lf 1004421478253002834) (lf 1908935) (lf 1908935)) (node (lf 131407344877742) (lf 8560235097389424853030) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 2885902347) (lf 83565568262160) (lf 2885902347) (lf 2885902347)) (node (lf 96218878664843) (lf 127558314950719) (lf 96218878664843) (lf 96218878664843)) (node (lf 5973385237) (lf 6936777487219280986120) (lf 5973385237) (lf 5973385237)) (node (lf 113643491687329514818043960) (lf 9003056046445689634876) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10182981046450943836164) (lf 105563317338136) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3020234769) (lf 891817739512496148) (lf 3020234769) (lf 3020234769)) (node (lf 68725718605853) (lf 8117540246923703418892) (lf 68725718605853) (lf 68725718605853)) (lf 2105595)) (node (node (lf 6107389979) (lf 5637783592) (lf 6107389979) (lf 6107389979)) (node (lf 103916399583387) (lf 1004403883382341674) (lf 103916399583387) (lf 103916399583387)) (node (lf 1892455) (lf 9003056024455457079316) (lf 1892455) (lf 1892455)) (lf 3309861))) (node (node (node (lf 73733) (lf 3457393) (lf 73733) (lf 73733)) (node (lf 10773096719422698307588) (lf 9298140900131284402234) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1486246157188947978) (lf 1044957723861254236) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 16443662547) (lf 8117540263416377835562) (lf 16443662547) (lf 16443662547))) (node (node (lf 9887580933094851559428) (lf 138546786926608) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 59926403964965) (lf 1004421473286946824) (lf 59926403964965) (lf 59926403964965)) (node (lf 135804116164807) (lf 8707709954294892953608) (lf 135804116164807) (lf 135804116164807)) (lf 9445854497302812360888)) (node (node (lf 5838921751) (lf 963853890657894424) (lf 5838921751) (lf 5838921751)) (node (lf 133603213631667) (lf 747687702325149732) (lf 133603213631667) (lf 133603213631667)) (node (lf 778327) (lf 6789149498030877360148) (lf 778327) (lf 778327)) (lf 8658067577)) (node (node (lf 51129505521685) (lf 105564659515436) (lf 51129505521685) (lf 51129505521685)) (node (lf 103916399599773) (lf 1004413779524010034) (lf 103916399599773) (lf 103916399599773)) (node (lf 62129454243881) (lf 6936804524210208047140) (lf 62129454243881) (lf 62129454243881)) (lf 3391803))) (node (node (node (lf 1543577607) (lf 3391869) (lf 1543577607) (lf 1543577607)) (node (lf 100617059360903) (lf 117654187327572) (lf 100617059360903) (lf 100617059360903)) (node (lf 12322920488879339945998) (lf 9002641686692668473352) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 139104933028083) (lf 9002983983354093436978) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5301723147) (lf 917520) (lf 5301723147) (lf 5301723147)) (node (lf 103915460059277) (lf 1004400582834143244) (lf 103915460059277) (lf 103915460059277)) (node (lf 66526963769369) (lf 6567707499954620760076) (lf 66526963769369) (lf 66526963769369)) (lf 16846119099)) (node (node (lf 31337759285257) (lf 119857237147676) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076653869361651925158) (lf 945860936114782244) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 876579) (lf 9002812830075578630164) (lf 876579) (lf 876579)) (lf 3318163)) (node (node (lf 103914654638221) (lf 1135001672419770412) (lf 103914654638221) (lf 103914654638221)) (node (lf 1581247) (lf 1004423675531460664) (lf 1581247) (lf 1581247)) (node (lf 8255266891) (lf 8117540260117842952228) (lf 8255266891) (lf 8255266891)) (lf 3293511))) (node (node (node (lf 1122313) (lf 14630469667) (lf 1122313) (lf 1122313)) (node (lf 57727112241161) (lf 119854284406874) (lf 57727112241161) (lf 57727112241161)) (node (lf 981902380672499858) (lf 8117306057544056471560) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130743) (lf 8707836081472738623544) (lf 16712130743) (lf 16712130743))) (node (node (lf 10134659219) (lf 119854284357648) (lf 10134659219) (lf 10134659219)) (node (lf 131403384971431) (lf 1062954524816015372) (lf 131403384971431) (lf 131403384971431)) (node (lf 50033349713947) (lf 7969741114352389636108) (lf 50033349713947) (lf 50033349713947)) (lf 141304224719069)) (node (node (lf 119307817394325) (lf 94564442800168) (lf 119307817394325) (lf 119307817394325)) (node (lf 136902151184567) (lf 1004403883113906214) (lf 136902151184567) (lf 136902151184567)) (node (lf 7852597349) (lf 9002857866071852417044) (lf 7852597349) (lf 7852597349)) (lf 3375385)) (node (node (lf 1319063) (lf 105565330604086) (lf 1319063) (lf 1319063)) (node (lf 1728707) (lf 1098983325056270396) (lf 1728707) (lf 1728707)) (node (lf 13429734148749317144620) (lf 7969795171841569341478) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3277145)))) (node (node (node (node (lf 1106053) (lf 3342691) (lf 1106053) (lf 1106053)) (node (lf 12953329821) (lf 119861129461846) (lf 12953329821) (lf 12953329821)) (node (lf 15637995657) (lf 1062964973599031378) (lf 15637995657) (lf 15637995657)) (node (lf 70926084186217) (lf 9002983976757023670310) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10403029131) (lf 85764591550480) (lf 10403029131) (lf 10403029131)) (node (lf 6862972516324592599178) (lf 860277697908342792) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 64327672045589) (lf 8560090965708674318344) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905775554777) (lf 8117540285406610391122) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 702645114753925252) (lf 10201333784) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 7583670289) (lf 945860935041040404) (lf 7583670289) (lf 7583670289)) (node (lf 68725718556701) (lf 9003056020057410568204) (lf 68725718556701) (lf 68725718556701)) (lf 2105535)) (node (node (lf 14698127515) (lf 136347495596072) (lf 14698127515) (lf 14698127515)) (node (lf 9224227824150619963546) (lf 1004418177033715754) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7047274535) (lf 7305658340891777351716) (lf 7047274535) (lf 7047274535)) (lf 3309863))) (node (node (node (lf 2483200005) (lf 3277173) (lf 2483200005) (lf 2483200005)) (node (lf 10773348923200854310916) (lf 105560633147456) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1663117) (lf 1099000919389798492) (lf 1663117) (lf 1663117)) (node (lf 16846315731) (lf 8117396152626348228658) (lf 16846315731) (lf 16846315731))) (node (node (lf 9887652997286160605188) (lf 1116987273641295888) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 4094009381) (lf 1062954524547579912) (lf 4094009381) (lf 4094009381)) (node (lf 9076798002144061472918) (lf 8560235080896750436360) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 9445854496202495295672)) (node (node (lf 14429659287) (lf 9298140881439586730008) (lf 14429659287) (lf 14429659287)) (node (lf 1089973376418857106) (lf 860280998322323492) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 70925010313249) (lf 8560036929110215540756) (lf 70925010313249) (lf 70925010313249)) (lf 8657969249)) (node (node (lf 51131384569877) (lf 11543642156) (lf 51131384569877) (lf 51131384569877)) (node (lf 139101174472877) (lf 1004423675128807474) (lf 139101174472877) (lf 139101174472877)) (node (lf 108807751488355205487820840) (lf 8117396144929766834212) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3326269))) (node (node (node (lf 4764852231) (lf 3383707) (lf 4764852231) (lf 4764852231)) (node (lf 1035923583015338118) (lf 119854284357716) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 63228026200147) (lf 6936642379230459625480) (lf 63228026200147) (lf 63228026200147)) (node (lf 138555110105330) (lf 7748479288848530505784) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 95667109314694) (lf 105560632983568) (lf 95667109314694) (lf 95667109314694)) (node (lf 130304812884133) (lf 1004406080392364044) (lf 130304812884133) (lf 130304812884133)) (node (lf 16711885015) (lf 7969660049559096819724) (lf 16711885015) (lf 16711885015)) (lf 68727732019293)) (node (node (lf 84628054144109948558278664) (lf 9297996768450533867548) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1515577) (lf 990896932388569124) (lf 1515577) (lf 1515577)) (node (lf 1925349) (lf 7748461254658811691028) (lf 1925349) (lf 1925349)) (lf 3326217)) (node (node (lf 121508719730829) (lf 11677630510) (lf 121508719730829) (lf 121508719730829)) (node (lf 1581121) (lf 1098983324787834936) (lf 1581121) (lf 1581121)) (node (lf 16846266603) (lf 8560280132286187012132) (lf 16846266603) (lf 16846266603)) (lf 3342667))) (node (node (node (lf 9740061028098481635332) (lf 5637783587) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 31338833158153) (lf 138546787516512) (lf 31338833158153) (lf 31338833158153)) (node (lf 5973385299) (lf 6567788562548890320904) (lf 5973385299) (lf 5973385299)) (node (lf 16577781943) (lf 8707908139066776682552) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013723795) (lf 138546787516432) (lf 12013723795) (lf 12013723795)) (node (lf 1071961176664260774) (lf 860277698713649172) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 121510733439179) (lf 7748398199865981878284) (lf 121510733439179) (lf 121510733439179)) (lf 139104664395965)) (node (node (lf 101715631349897) (lf 864786790262095912) (lf 101715631349897) (lf 101715631349897)) (node (lf 136352328261814) (lf 1004411579695415334) (lf 136352328261814) (lf 136352328261814)) (node (lf 893029) (lf 7969939277134040809492) (lf 893029) (lf 893029)) (lf 3375389)) (node (node (lf 1269911) (lf 105565599039546) (lf 1269911) (lf 1269911)) (node (lf 178127595274244) (lf 1004421477447696454) (lf 178127595274244) (lf 178127595274244)) (node (lf 16980484331) (lf 6936804525309719674918) (lf 16980484331) (lf 16980484331)) (lf 3490139)))) (node (node (node (node (lf 1138823) (lf 3342697) (lf 1138823) (lf 1138823)) (node (lf 319523) (lf 14630649946) (lf 319523) (lf 319523)) (node (lf 15638143113) (lf 990910678095855704) (lf 15638143113) (lf 15638143113)) (node (lf 7852679251) (lf 9003074048749571244070) (lf 7852679251) (lf 7852679251))) (node (node (lf 13624270987) (lf 1116978477548142608) (lf 13624270987) (lf 13624270987)) (node (lf 8633913991695749628042) (lf 860280996443275272) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 48934106587159) (lf 8117396129536604045320) (lf 48934106587159) (lf 48934106587159)) (node (lf 141303956283609) (lf 9003056058540317540434) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 85771907383428) (lf 83568521494552) (lf 85771907383428) (lf 85771907383428)) (node (lf 7583834129) (lf 990896931314827284) (lf 7583834129) (lf 7583834129)) (node (lf 16980353243) (lf 6936714443421567451156) (lf 16980353243) (lf 16980353243)) (lf 2056383)) (node (node (lf 14698111115) (lf 7516979240) (lf 14698111115) (lf 14698111115)) (node (lf 35738222026781) (lf 1044940128319766570) (lf 35738222026781) (lf 35738222026781)) (node (lf 15638257831) (lf 8560036937906308562980) (lf 15638257831) (lf 15638257831)) (lf 3326251))) (node (node (node (lf 10000343173) (lf 3375481) (lf 10000343173) (lf 10000343173)) (node (lf 125355399856260) (lf 9298140903429819285568) (lf 125355399856260) (lf 125355399856260)) (node (lf 1941725) (lf 1099005867393450088) (lf 1941725) (lf 1941725)) (node (lf 2007157) (lf 9002902918560800620594) (lf 2007157) (lf 2007157))) (node (node (lf 95118293049477) (lf 12214255632) (lf 95118293049477) (lf 95118293049477)) (node (lf 7315234829) (lf 860268902083624972) (lf 7315234829) (lf 7315234829)) (node (lf 66526426882133) (lf 9002983960264349253640) (lf 66526426882133) (lf 66526426882133)) (lf 8255135803)) (node (node (lf 14429642887) (lf 1134992876326158364) (lf 14429642887) (lf 14429642887)) (node (lf 93696104730989123407855654) (lf 860288694903832612) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12987084341976450695200) (lf 6936741465019331723284) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 17249018049)) (node (node (lf 85837127663781805736280076) (lf 94565516869676) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1135012671898730668) (lf 1099000916571226162) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 16712016101) (lf 7969840206738331500580) (lf 16712016101) (lf 16712016101)) (lf 3178821))) (node (node (node (lf 10134560903) (lf 3539327) (lf 10134560903) (lf 10134560903)) (node (lf 31338833174565) (lf 136347495694420) (lf 31338833174565) (lf 31338833174565)) (node (lf 63228026183699) (lf 8559955857719852957704) (lf 63228026183699) (lf 63228026183699)) (node (lf 8121147507) (lf 7969885253729721565240) (lf 8121147507) (lf 8121147507))) (node (node (lf 10035172900632860393480) (lf 6443139088) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1062952877763674276) (lf 945860934504169484) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 136354006220952) (lf 6272631652368769122316) (lf 136354006220952) (lf 136354006220952)) (lf 68727329366077)) (node (node (lf 84628054252200188107194376) (lf 981870486714220572) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 31339772715033) (lf 1062954526426628132) (lf 31339772715033) (lf 31339772715033)) (node (lf 1925351) (lf 8707691946493453205524) (lf 1925351) (lf 1925351)) (lf 3260685)) (node (node (lf 8117414157133615939724) (lf 95665028497454) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 141300197728441) (lf 945860937725395004) (lf 141300197728441) (lf 141300197728441)) (node (lf 16040943787) (lf 9003056033251550101540) (lf 16040943787) (lf 16040943787)) (lf 3162451))) (node (node (node (lf 10268778629) (lf 119852807913507) (lf 10268778629) (lf 10268778629)) (node (lf 7046897705) (lf 122606552866852) (lf 7046897705) (lf 7046897705)) (node (lf 64327672045651) (lf 7748380183268449107976) (lf 64327672045651) (lf 64327672045651)) (node (lf 66528440295513) (lf 7969939299124273365052) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 14161436819) (lf 10200875032) (lf 14161436819) (lf 14161436819)) (node (lf 3154485265) (lf 860280997248581652) (lf 3154485265) (lf 3154485265)) (node (lf 9224371956933029609626) (lf 6936804511016068513804) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 9445872513900345000124)) (node (node (lf 7969714099905612644488) (lf 688168) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 136352328261784) (lf 1004421475300212774) (lf 136352328261784) (lf 136352328261784)) (node (lf 827429) (lf 9002956945263654748180) (lf 827429) (lf 827429)) (lf 3359007)) (node (node (lf 1564823) (lf 119859653066816) (lf 1564823) (lf 1564823)) (node (lf 47834057990151) (lf 1099000917913403462) (lf 47834057990151) (lf 47834057990151)) (node (lf 1135037413930598572) (lf 8707691956389057855526) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3318163))))) (node (node (node (node (node (lf 155653) (lf 3490145) (lf 155653) (lf 155653)) (node (lf 2214830097) (lf 688206) (lf 2214830097) (lf 2214830097)) (node (lf 14430036103) (lf 1062972121162809418) (lf 14430036103) (lf 14430036103)) (node (lf 7449731119) (lf 8707709970787567370278) (lf 7449731119) (lf 7449731119))) (node (node (lf 5033271307) (lf 1135024762163740707) (lf 5033271307) (lf 5033271307)) (node (lf 90068884478223274941366282) (lf 122609103093823) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 64327672078421) (lf 9002758780282980319240) (lf 64327672078421) (lf 64327672078421)) (node (lf 70926621024345) (lf 9002983988851651575868) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 83418980732527781374738436) (lf 1116976278524985368) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4362461201) (lf 1004403881905946644) (lf 4362461201) (lf 4362461201)) (node (lf 53332555816989) (lf 9002920912068589207564) (lf 53332555816989) (lf 53332555816989)) (lf 1007735)) (node (node (lf 3959660571) (lf 16643981352) (lf 3959660571) (lf 3959660571)) (node (lf 94905178124558541550600218) (lf 1062972118746890278) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15906676901) (lf 8560280123490093989908) (lf 15906676901) (lf 15906676901)) (lf 3195173))) (node (node (node (lf 872488965) (lf 3309933) (lf 872488965) (lf 872488965)) (node (lf 1400995) (lf 16912449648) (lf 1400995) (lf 1400995)) (node (lf 1486246157188972619) (lf 1098997069152944216) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 7718199347) (lf 8560136020396645777450) (lf 7718199347) (lf 7718199347))) (node (node (lf 1155085) (lf 119852807553040) (lf 1155085) (lf 1155085)) (node (lf 7315234859) (lf 1004411577682149384) (lf 7315234859) (lf 7315234859)) (node (lf 103367511432038939215052822) (lf 7969840191345168711688) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 141303956185273) (lf 8707908158857985982556) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5838675991) (lf 1116976278525345816) (lf 5838675991) (lf 5838675991)) (node (lf 11289920813158002606098) (lf 1062972117538930708) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1826911) (lf 8707601874500905631764) (lf 1826911) (lf 1826911)) (lf 1827007)) (node (node (lf 51129237069845) (lf 95669054717996) (lf 51129237069845) (lf 51129237069845)) (node (lf 11658900736126696652828) (lf 1099000916034355242) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 15503777959) (lf 7969795170742057713700) (lf 15503777959) (lf 15503777959)) (lf 3424567))) (node (node (node (lf 738671712145571973) (lf 3187075) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 88859811120685952419553314) (lf 117654187327566) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 61028197556295) (lf 6936606350433440595976) (lf 61028197556295) (lf 61028197556295)) (node (lf 13724918087124272316500) (lf 9002956961756329164850) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1140973579) (lf 14362001424) (lf 1140973579) (lf 1140973579)) (node (lf 103915460059301) (lf 860280996711710732) (lf 103915460059301) (lf 103915460059301)) (node (lf 66526963769429) (lf 9003056017858387312648) (lf 66526963769429) (lf 66526963769429)) (lf 16846315739)) (node (node (lf 31337759301641) (lf 100066027552796) (lf 31337759301641) (lf 31337759301641)) (node (lf 100617327796375) (lf 1004411579561197604) (lf 100617327796375) (lf 100617327796375)) (node (lf 942183) (lf 7453286327881157722132) (lf 942183) (lf 942183)) (lf 3227907)) (node (node (lf 88521223348365) (lf 94565516967980) (lf 88521223348365) (lf 88521223348365)) (node (lf 532543) (lf 972882535221231672) (lf 532543) (lf 532543)) (node (lf 7315742795) (lf 8560199067492894195748) (lf 7315742795) (lf 7315742795)) (lf 3342661))) (node (node (node (lf 11208417415) (lf 1597480) (lf 11208417415) (lf 11208417415)) (node (lf 7046766631) (lf 9150566962934502342742) (lf 7046766631) (lf 7046766631)) (node (lf 120410953375891) (lf 7305649318299359805448) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130803) (lf 9002956965054864048184) (lf 16712130803) (lf 16712130803))) (node (node (lf 3422773267) (lf 117655261069328) (lf 3422773267) (lf 3422773267)) (node (lf 1433647) (lf 1004423672578670604) (lf 1433647) (lf 1433647)) (node (lf 67626206978123) (lf 9002749775282748817420) (lf 67626206978123) (lf 67626206978123)) (lf 114852675792889672658288700)) (node (node (lf 119307280507017) (lf 9298140883638609985564) (lf 119307280507017) (lf 119307280507017)) (node (lf 66524816023577) (lf 860285396503117862) (lf 66524816023577) (lf 66524816023577)) (node (lf 8929278100447367282850) (lf 8117414150532183326740) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3277077)) (node (node (lf 188431) (lf 95665028595758) (lf 188431) (lf 188431)) (node (lf 1153027620231119008) (lf 1044957721713770556) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1941613) (lf 8560054953404329705510) (lf 1941613) (lf 1941613)) (lf 3490135)))) (node (node (node (node (lf 286727) (lf 3228003) (lf 286727) (lf 286727)) (node (lf 6509830161) (lf 786516) (lf 6509830161) (lf 6509830161)) (node (lf 1630345) (lf 990907379560972370) (lf 1630345) (lf 1630345)) (node (lf 62129856946281) (lf 8117540261217354580006) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5033385995) (lf 774702701744422928) (lf 5033385995) (lf 5033385995)) (node (lf 129204361732267) (lf 860264503768612872) (lf 129204361732267) (lf 129204361732267)) (node (lf 64327403610133) (lf 7748434226463977652232) (lf 64327403610133) (lf 64327403610133)) (node (lf 113643749955258445145505848) (lf 9002983994349209714758) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10182981046451145187332) (lf 10201235480) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 7583670313) (lf 1004411578487455764) (lf 7583670313) (lf 7583670313)) (node (lf 68725987057749) (lf 9002983962463372509196) (lf 68725987057749) (lf 68725987057749)) (lf 2105591)) (node (node (lf 10537361555) (lf 117653516222504) (lf 10537361555) (lf 10537361555)) (node (lf 102816351084699) (lf 860290894329774122) (lf 102816351084699) (lf 102816351084699)) (node (lf 7449944167) (lf 9003074038853966594068) (lf 7449944167) (lf 7449944167)) (lf 3326245))) (node (node (node (lf 1409392645) (lf 3482023) (lf 1409392645) (lf 1409392645)) (node (lf 10773348923201055662114) (lf 1135009369001033786) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1053962173196812426) (lf 1062970471157170268) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16443662515) (lf 8560280135584721895466) (lf 16443662515) (lf 16443662515))) (node (node (lf 9887652990688889487364) (lf 11543085072) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 33538124898317) (lf 1004423672310235144) (lf 33538124898317) (lf 33538124898317)) (node (lf 9076798002144061571270) (lf 9002857859474782650376) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 9445854497302812229816)) (node (node (lf 10268893331) (lf 9150548914451132366872) (lf 10268893331) (lf 10268893331)) (node (lf 837769598262853778) (lf 860278799299035172) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 778319) (lf 6936723450620822208532) (lf 778319) (lf 778319)) (lf 8658067553)) (node (node (lf 51129505521677) (lf 11543412780) (lf 51129505521677) (lf 51129505521677)) (node (lf 139100906021037) (lf 1004418177570586674) (lf 139100906021037) (lf 139100906021037)) (node (lf 66527500754985) (lf 7305739405685070168100) (lf 66527500754985) (lf 66527500754985)) (lf 3440955))) (node (node (node (lf 2617319431) (lf 3416479) (lf 2617319431) (lf 2617319431)) (node (lf 127005875364007) (lf 117655261069396) (lf 127005875364007) (lf 127005875364007)) (node (lf 1728595) (lf 6051198663690790535176) (lf 1728595) (lf 1728595)) (node (lf 139104933028069) (lf 8560280139982768406578) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5301723143) (lf 16643981328) (lf 5301723143) (lf 5301723143)) (node (lf 130304812884139) (lf 860288693293219852) (lf 130304812884139) (lf 130304812884139)) (node (lf 12691792317210438565912) (lf 6789068428839538032652) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 9298289549712696230074)) (node (node (lf 48929945329673) (lf 10469769244) (lf 48929945329673) (lf 48929945329673)) (node (lf 9076653869361651925142) (lf 1004418176631062564) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 942115) (lf 6936804515414115024916) (lf 942115) (lf 942115)) (lf 3326211)) (node (node (lf 103914386137229) (lf 100067235512366) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564859) (lf 1044957721445335096) (lf 1564859) (lf 1564859)) (node (lf 7181262891) (lf 8560262117887677497380) (lf 7181262891) (lf 7181262891)) (lf 3162443))) (node (node (node (lf 22541666230281) (lf 917539) (lf 22541666230281) (lf 22541666230281)) (node (lf 3825541157) (lf 1117012562409160794) (lf 3825541157) (lf 3825541157)) (node (lf 1089988771729391762) (lf 8560027915313891016712) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880279) (lf 9002983986652628320312) (lf 16577880279) (lf 16577880279))) (node (node (lf 10403094675) (lf 1135026961187029008) (lf 10403094675) (lf 10403094675)) (node (lf 131403384971407) (lf 1062972117002059788) (lf 131403384971407) (lf 131403384971407)) (node (lf 67626072694811) (lf 8560036924712169029644) (lf 67626072694811) (lf 67626072694811)) (lf 141304224719037)) (node (node (lf 101715094446217) (lf 94565516541992) (lf 101715094446217) (lf 101715094446217)) (node (lf 136901614297241) (lf 846767993639108646) (lf 136901614297241) (lf 136901614297241)) (node (lf 860261) (lf 8560181044298291658772) (lf 860261) (lf 860261)) (lf 3424537)) (node (node (lf 1319055) (lf 12214501430) (lf 1319055) (lf 1319055)) (node (lf 21744091220) (lf 1099000917242314812) (lf 21744091220) (lf 21744091220)) (node (lf 13429788193594314407980) (lf 8117369124431514189862) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3359067)))) (node (node (node (node (lf 1138821) (lf 3178857) (lf 1138821) (lf 1138821)) (node (lf 12953329817) (lf 14362083414) (lf 12953329817) (lf 12953329817)) (node (lf 1908953) (lf 1062972121699680338) (lf 1908953) (lf 1908953)) (node (lf 7584194665) (lf 8560280133385698639910) (lf 7584194665) (lf 7584194665))) (node (node (lf 11476770955) (lf 10469212176) (lf 11476770955) (lf 11476770955)) (node (lf 8633913991695816810658) (lf 1004392885984198664) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 7852433429) (lf 9002812823478508863496) (lf 7852433429) (lf 7852433429)) (node (lf 136905775554745) (lf 8707836095766389784658) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 702645114753925252) (lf 10201464856) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 4362412049) (lf 1004418175557320724) (lf 4362412049) (lf 4362412049)) (node (lf 12839492374438441861204) (lf 9003074034455920082956) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 2056439)) (node (node (lf 12550627475) (lf 138546787287080) (lf 12550627475) (lf 12550627475)) (node (lf 9224227823600260169882) (lf 1004421475568648234) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6912794663) (lf 7453232293481722200100) (lf 6912794663) (lf 6912794663)) (lf 3162411))) (node (node (node (lf 172037) (lf 3309941) (lf 172037) (lf 172037)) (node (lf 125905692565637) (lf 1135012667535818816) (lf 125905692565637) (lf 125905692565637)) (node (lf 15906611403) (lf 1062977068226936936) (lf 15906611403) (lf 15906611403)) (node (lf 16846315699) (lf 9002839868166017318962) (lf 16846315699) (lf 16846315699))) (node (node (lf 95118293049483) (lf 11677319184) (lf 95118293049483) (lf 95118293049483)) (node (lf 3020201997) (lf 1062972116733624328) (lf 3020201997) (lf 3020201997)) (node (lf 9076798001593970114710) (lf 9002956938666584981512) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8389615707)) (node (node (lf 12282159251) (lf 1116976278525444120) (lf 12282159251) (lf 12282159251)) (node (lf 8929061901273685835922) (lf 1004396186398179364) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12987084341976450695256) (lf 8707610881700160389140) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 8657838145)) (node (node (lf 51131384569869) (lf 136350985551916) (lf 51131384569869) (lf 51131384569869)) (node (lf 139101174472861) (lf 1044957721042681906) (lf 139101174472861) (lf 139101174472861)) (node (lf 13282160193960349040680) (lf 8560118002699601379364) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3350935))) (node (node (node (lf 4764917767) (lf 3408255) (lf 4764917767) (lf 4764917767)) (node (lf 1035927981061849222) (lf 1117012562409111636) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 50033483997203) (lf 7748299118475156291592) (lf 50033483997203) (lf 50033483997203)) (node (lf 136355885498596) (lf 7969840217733447778360) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 9346855575561) (lf 1135012667535654928) (lf 9346855575561) (lf 9346855575561)) (node (lf 130303739076749) (lf 891817738975625228) (lf 130303739076749) (lf 130303739076749)) (node (lf 14564384921) (lf 8559955859918876213260) (lf 14564384921) (lf 14564384921)) (lf 70926889558125)) (node (node (lf 84628054252200188107210772) (lf 864776897878818844) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 35737953558569) (lf 1004423674189283364) (lf 35737953558569) (lf 35737953558569)) (node (lf 1990885) (lf 7969822183543728963604) (lf 1990885) (lf 1990885)) (lf 3178765)) (node (node (lf 6936696433977169445004) (lf 11677859886) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 4362575929) (lf 1099000916973879352) (lf 4362575929) (lf 4362575929)) (node (lf 15906726091) (lf 8707854084876131860516) (lf 15906726091) (lf 15906726091)) (lf 3359055))) (node (node (node (lf 9740061028098951421958) (lf 117653516222499) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 57728185999397) (lf 122604673818632) (lf 57728185999397) (lf 57728185999397)) (node (lf 64327403610195) (lf 6789149491433807593480) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577650871) (lf 9003056044246666379320) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161207443) (lf 85772107743256) (lf 14161207443) (lf 14161207443)) (node (lf 1071961176664260750) (lf 1004392886789505044) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121510733439131) (lf 8707628891700623392780) (lf 121510733439131) (lf 121510733439131)) (lf 139104127525053)) (node (node (lf 119307817394313) (lf 12214255656) (lf 119307817394313) (lf 119307817394313)) (node (lf 1116998273120780440) (lf 1004413778718703654) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 7315693605) (lf 8117513229723985657876) (lf 7315693605) (lf 7315693605)) (lf 3391773)) (node (node (lf 1269903) (lf 12482936890) (lf 1269903) (lf 1269903)) (node (lf 178127595274244) (lf 1004423676470984774) (lf 178127595274244) (lf 178127595274244)) (node (lf 15906726061) (lf 7453313359374526644262) (lf 15906726061) (lf 15906726061)) (lf 3539291)))) (node (node (node (node (lf 1204359) (lf 3506539) (lf 1204359) (lf 1204359)) (node (lf 352291) (lf 138553095848026) (lf 352291) (lf 352291)) (node (lf 127557845958792) (lf 1004423677678944344) (lf 127557845958792) (lf 127557845958792)) (node (lf 7852679219) (lf 9002812842170206535722) (lf 7852679219) (lf 7852679219))) (node (node (lf 11476885643) (lf 327696) (lf 11476885643) (lf 11476885643)) (node (lf 1417261) (lf 1004396184519131144) (lf 1417261) (lf 1417261)) (node (lf 65426781003847) (lf 8560117987306438590472) (lf 65426781003847) (lf 65426781003847)) (node (lf 141303956283577) (lf 8707854113463434182744) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 85772108734596) (lf 963853888913047576) (lf 85772108734596) (lf 85772108734596)) (node (lf 11215908652483279650832) (lf 1004423673115541524) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 14832853149) (lf 7748371182666264117268) (lf 14832853149) (lf 14832853149)) (lf 2023663)) (node (node (lf 14698373275) (lf 136347495694376) (lf 14698373275) (lf 14698373275)) (node (lf 68723839311931) (lf 1044957720505810986) (lf 68723839311931) (lf 68723839311931)) (node (lf 16040911047) (lf 8707610890496253411364) (lf 16040911047) (lf 16040911047)) (lf 3211569))) (node (node (node (lf 11074084997) (lf 3424633) (lf 11074084997) (lf 11074084997)) (node (lf 1026915284114751620) (lf 1135012667536048192) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1810573) (lf 1099008064269221996) (lf 1810573) (lf 1810573)) (node (lf 68727597867093) (lf 9002920932959310135346) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10537246853) (lf 12482723856) (lf 10537246853) (lf 10537246853)) (node (lf 33538124849165) (lf 1004384090159480844) (lf 33538124849165) (lf 33538124849165)) (node (lf 48934106603545) (lf 8560280116893024223240) (lf 48934106603545) (lf 48934106603545)) (lf 16980599027)) (node (node (lf 14429905047) (lf 94568469331996) (lf 14429905047) (lf 14429905047)) (node (lf 93696104730989123407757334) (lf 1004403882979688484) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12987084341976450662432) (lf 8560054943508725055508) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 141304157634752)) (node (node (lf 86322065875085) (lf 1135001672419541036) (lf 86322065875085) (lf 86322065875085)) (node (lf 1135012671898730652) (lf 1004406083345154104) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 136355080093924) (lf 8560136017098110894116) (lf 136355080093924) (lf 136355080093924)) (lf 3195205))) (node (node (node (lf 11208302727) (lf 1335312) (lf 11208302727) (lf 11208302727)) (node (lf 22542605918217) (lf 138546787385428) (lf 22542605918217) (lf 22542605918217)) (node (lf 12470512453668972429395) (lf 9002677715489687502856) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 8121147479) (lf 7969903268128231079992) (lf 8121147479) (lf 8121147479))) (node (node (lf 1204243) (lf 7516880912) (lf 1204243) (lf 1204243)) (node (lf 1062944631225090188) (lf 1004418175020449804) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1794139) (lf 6789140486433576091660) (lf 1794139) (lf 1794139)) (lf 68727329235005)) (node (node (lf 84122774184073) (lf 85768350105628) (lf 84122774184073) (lf 84122774184073)) (node (lf 66524279136297) (lf 1062972118612672548) (lf 66524279136297) (lf 66524279136297)) (node (lf 1990887) (lf 9002839851673342902292) (lf 1990887) (lf 1990887)) (lf 3293453)) (node (node (lf 8117414155484147122316) (lf 1135002771931168814) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 869299194305118368) (lf 1004418178241675324) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16846250187) (lf 6789167522324991524902) (lf 16846250187) (lf 16846250187)) (lf 3227987))) (node (node (node (lf 83572078723204) (lf 6443139107) (lf 83572078723204) (lf 83572078723204)) (node (lf 7046766601) (lf 105014367084580) (lf 7046766601) (lf 7046766601)) (node (lf 7852433491) (lf 7969741112153366380552) (lf 7852433491) (lf 7852433491)) (node (lf 70926621122665) (lf 8117513251714218213436) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 7748434236364146507923) (lf 83568521183256) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7583686701) (lf 1004396185324437524) (lf 7583686701) (lf 7583686701)) (node (lf 9224371956382669815962) (lf 7969822179145682452492) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 9445872513899808129212)) (node (node (lf 7969822190145161576596) (lf 14362001448) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1531963) (lf 990896932522786854) (lf 1531963) (lf 1531963)) (node (lf 15906709733) (lf 8117540251321749930004) (lf 15906709733) (lf 15906709733)) (lf 3440927)) (node (node (lf 1826967) (lf 12885688384) (lf 1826967) (lf 1826967)) (node (lf 1468229559387799623) (lf 1004418179181199434) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 7584211023) (lf 9002839861568947552294) (lf 7584211023) (lf 7584211023)) (lf 3375457))))) (node (node (node (node (node (lf 286725) (lf 3514795) (lf 286725) (lf 286725)) (node (lf 6509830173) (lf 786510) (lf 6509830173) (lf 6509830173)) (node (lf 1035945575395639430) (lf 1098989372571549770) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943791) (lf 8560199068592405823526) (lf 16040943791) (lf 16040943791))) (node (node (lf 2885804043) (lf 1135026961187029027) (lf 2885804043) (lf 2885804043)) (node (lf 90068884532266470469812234) (lf 122609640030271) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 51133264076821) (lf 6936741458422261956616) (lf 51133264076821) (lf 51133264076821)) (node (lf 66527500640313) (lf 8560280145480326545468) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10182981046451145187346) (lf 774702706307989528) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 7583834159) (lf 860290892853379092) (lf 7583834159) (lf 7583834159)) (node (lf 68725718605909) (lf 7969939272735994298380) (lf 68725718605909) (lf 68725718605909)) (lf 974959)) (node (node (lf 6107144219) (lf 16912449576) (lf 6107144219) (lf 6107144219)) (node (lf 103916399648939) (lf 1098983323579875366) (lf 103916399648939) (lf 103916399648939)) (node (lf 16443547813) (lf 9003001981259928535060) (lf 16443547813) (lf 16443547813)) (lf 3227941))) (node (node (node (lf 1409359877) (lf 3342701) (lf 1409359877) (lf 1409359877)) (node (lf 1466531) (lf 864791189650931766) (lf 1466531) (lf 1466531)) (node (lf 1486237360290619402) (lf 1099000919121363032) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 16577896691) (lf 7969939289228668715050) (lf 16577896691) (lf 16577896691))) (node (node (lf 24740957921293) (lf 6442778640) (lf 24740957921293) (lf 24740957921293)) (node (lf 33538124898341) (lf 1004413776705437704) (lf 33538124898341) (lf 33538124898341)) (node (lf 119311441748167) (lf 8117414143935113560072) (lf 119311441748167) (lf 119311441748167)) (node (lf 136904835801273) (lf 9003056064037875679324) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 3691175955) (lf 1134990677303263256) (lf 3691175955) (lf 3691175955)) (node (lf 11289920815357025861650) (lf 1098983322371915796) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 794719) (lf 9002749779680795328532) (lf 794719) (lf 794719)) (lf 9445859000902036996286)) (node (node (lf 51129237069837) (lf 100067101294636) (lf 51129237069837) (lf 51129237069837)) (node (lf 106115557187757) (lf 1004403883919212594) (lf 106115557187757) (lf 106115557187757)) (node (lf 1908841) (lf 8117369123332002562084) (lf 1908841) (lf 1908841)) (lf 3506487))) (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (node (lf 88859811084653856798556166) (lf 119853210615886) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 43435743043599) (lf 8117197971152999383048) (lf 43435743043599) (lf 43435743043599)) (node (lf 13724936101522781798484) (lf 8117540267814424346674) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 3154255887) (lf 14630469648) (lf 3154255887) (lf 3154255887)) (node (lf 95119232770189) (lf 1004396184787566604) (lf 95119232770189) (lf 95119232770189)) (node (lf 53332287332377) (lf 6051198665889813790732) (lf 53332287332377) (lf 53332287332377)) (lf 16846315707)) (node (node (lf 18143619751945) (lf 10469670940) (lf 18143619751945) (lf 18143619751945)) (node (lf 135801968418983) (lf 909832139095752740) (lf 135801968418983) (lf 135801968418983)) (node (lf 843811) (lf 7748434233061047418900) (lf 843811) (lf 843811)) (lf 3252619)) (node (node (lf 103914654638229) (lf 1135001672419639340) (lf 103914654638229) (lf 103914654638229)) (node (lf 516155) (lf 1004421476508172344) (lf 516155) (lf 516155)) (node (lf 7315742763) (lf 7969939285930133831716) (lf 7315742763) (lf 7315742763)) (lf 3162439))) (node (node (node (lf 13355901063) (lf 5637472291) (lf 13355901063) (lf 13355901063)) (node (lf 31338833174537) (lf 1117010363385905238) (lf 31338833174537) (lf 31338833174537)) (node (lf 133605092909203) (lf 7748371176069194350600) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130791) (lf 8117540271112959230008) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570256915) (lf 1117010363385823248) (lf 5570256915) (lf 5570256915)) (node (lf 3154468903) (lf 1044940126306500620) (lf 3154468903) (lf 3154468903)) (node (lf 51133398212635) (lf 6789149493632830849036) (lf 51133398212635) (lf 51133398212635)) (lf 114852675792889672121417788)) (node (node (lf 88520954912905) (lf 11543085096) (lf 88520954912905) (lf 88520954912905)) (node (lf 66524279021593) (lf 1004400584578973734) (lf 66524279021593) (lf 66524279021593)) (node (lf 1876069) (lf 8560136008302017871892) (lf 1876069) (lf 1876069)) (lf 3293461)) (node (node (lf 86441664369572614215221262) (lf 1135002771931398190) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1630403) (lf 1062954528037240892) (lf 1630403) (lf 1630403)) (node (lf 13429788193594314408036) (lf 8707628905994274553894) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3539287)))) (node (node (node (node (lf 155659) (lf 3260771) (lf 155659) (lf 155659)) (node (lf 6510092321) (lf 917588) (lf 6510092321) (lf 6510092321)) (node (lf 15638143175) (lf 1004423677276291154) (lf 15638143175) (lf 15638143175)) (node (lf 7584211053) (lf 8560262118987189125158) (lf 7584211053) (lf 7584211053))) (node (node (lf 5033517067) (lf 10200743952) (lf 5033517067) (lf 5033517067)) (node (lf 102815948431499) (lf 1004379691844468744) (lf 102815948431499) (lf 102815948431499)) (node (lf 7852499029) (lf 7969795155348894924808) (lf 7852499029) (lf 7852499029)) (node (lf 113643749955257345633878072) (lf 8560280153176907939914) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 86321931657363) (lf 117657945423896) (lf 86321931657363) (lf 86321931657363)) (node (lf 4362444817) (lf 909832138022010900) (lf 4362444817) (lf 4362444817)) (node (lf 53332555767837) (lf 8560280119092047478796) (lf 53332555767837) (lf 53332555767837)) (lf 2105583)) (node (node (lf 10537361547) (lf 6443139112) (lf 10537361547) (lf 10537361547)) (node (lf 7010609527555859234970) (lf 1004413778987139114) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7986815079) (lf 6789149506826970382372) (lf 7986815079) (lf 7986815079)) (lf 3162407))) (node (node (node (lf 2483134469) (lf 3178869) (lf 2483134469) (lf 2483134469)) (node (lf 88255274378863047984037892) (lf 105558754050112) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1810635) (lf 1062972122370768988) (lf 1810635) (lf 1810635)) (node (lf 16577880275) (lf 8707854088174666743850) (lf 16577880275) (lf 16577880275))) (node (node (lf 9887652997286160605194) (lf 819749693805658128) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 59927477723179) (lf 1044940126038065160) (lf 59927477723179) (lf 59927477723179)) (node (lf 8191327264458147414166) (lf 7969939270536971042824) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 9187586568371679461560)) (node (node (lf 10268893319) (lf 981868288093667352) (lf 10268893319) (lf 10268893319)) (node (lf 1089973376620322978) (lf 747687704472633380) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1827035) (lf 7305658332095684329492) (lf 1827035) (lf 1827035)) (lf 8658034801)) (node (node (lf 33537050976269) (lf 119858310889516) (lf 33537050976269) (lf 33537050976269)) (node (lf 139100906021021) (lf 1004421476105519154) (lf 139100906021021) (lf 139100906021021)) (node (lf 66528037642281) (lf 7748461263454904713252) (lf 66528037642281) (lf 66528037642281)) (lf 3506491))) (node (node (node (lf 4764803079) (lf 3506557) (lf 4764803079) (lf 4764803079)) (node (lf 819750800901554310) (lf 1117010363385823316) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 50033618231379) (lf 6124985639985762959368) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135043461982863588) (lf 9003056040948131495986) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 11745222795) (lf 16912449552) (lf 11745222795) (lf 11745222795)) (node (lf 130303739125901) (lf 1004403881369075724) (lf 130303739125901) (lf 130303739125901)) (node (lf 103972048137830297584173080) (lf 6936642381429482881036) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (lf 2072701)) (node (node (lf 48932092846101) (lf 10469900316) (lf 48932092846101) (lf 48932092846101)) (node (lf 9076653869361651826838) (lf 972882533879054372) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 13060808272824844976162) (lf 7305739396888977145876) (lf 13060808272824844976162) (lf 13060808272824844976162)) (lf 3211529)) (node (node (lf 121506572181645) (lf 102266258800686) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564855) (lf 1062954527768805432) (lf 1564855) (lf 1564855)) (node (lf 109412288176133265261412394) (lf 8707836070477622345764) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3195211))) (node (node (node (lf 9739988966106397196292) (lf 1335408) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 2751766537) (lf 1135026961187078234) (lf 2751766537) (lf 2751766537)) (node (lf 1089990970752647314) (lf 9002749773083725561864) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880247) (lf 8560280143281303289912) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013707411) (lf 136347495694352) (lf 12013707411) (lf 12013707411)) (node (lf 131403384938639) (lf 1098983321835044876) (lf 131403384938639) (lf 131403384938639)) (node (lf 104576584825608357357961242) (lf 8707610877302113878028) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 139104664527069)) (node (node (lf 119307280490633) (lf 1116987273641295912) (lf 119307280490633) (lf 119307280490633)) (node (lf 136902151184537) (lf 860290894061338662) (lf 136902151184537) (lf 136902151184537)) (node (lf 7047258149) (lf 8707773011286746021908) (lf 7047258149) (lf 7047258149)) (lf 3490073)) (node (node (lf 1564833) (lf 12214730806) (lf 1564833) (lf 1564833)) (node (lf 21743960068) (lf 1004413780866187334) (lf 21743960068) (lf 21743960068)) (node (lf 13429788191944845590572) (lf 8560090982201348735014) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3391835)))) (node (node (node (node (lf 1204357) (lf 3211625) (lf 1204357) (lf 1204357)) (node (lf 105563922071704) (lf 14362214486) (lf 105563922071704) (lf 105563922071704)) (node (lf 1777801) (lf 1098993770618060882) (lf 1777801) (lf 1777801)) (node (lf 13577380161132323242088) (lf 8707908129171172032550) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13624254603) (lf 864776894657298448) (lf 13624254603) (lf 13624254603)) (node (lf 8633859947400709554314) (lf 860278797419986952) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1761367) (lf 6936804508817045258248) (lf 1761367) (lf 1761367)) (node (lf 136905775456441) (lf 9002984000946279481426) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 85772108734610) (lf 138548666662936) (lf 85772108734610) (lf 85772108734610)) (node (lf 7583834153) (lf 972882532805312532) (lf 7583834153) (lf 7583834153)) (node (lf 12839366271999406669852) (lf 6125057704176870785044) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 2056431)) (node (node (lf 14698111123) (lf 117654187327528) (lf 14698111123) (lf 14698111123)) (node (lf 1548349) (lf 990896932791222314) (lf 1548349) (lf 1548349)) (node (lf 16040927463) (lf 7969741127546529169444) (lf 16040927463) (lf 16040927463)) (lf 3195179))) (node (node (node (lf 303109) (lf 3342709) (lf 303109) (lf 303109)) (node (lf 94569074278532) (lf 963875880890449984) (lf 94569074278532) (lf 94569074278532)) (node (lf 14832722061) (lf 1062977070374420584) (lf 14832722061) (lf 14832722061)) (node (lf 16309182643) (lf 8560136024794692288562) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537246859) (lf 95665028186128) (lf 10537246859) (lf 10537246859)) (node (lf 7315234853) (lf 1098983321566609416) (lf 7315234853) (lf 7315234853)) (node (lf 1777753) (lf 8117540244724680163336) (lf 1777753) (lf 1777753)) (lf 8389615675)) (node (node (lf 14429642899) (lf 10469310492) (lf 14429642899) (lf 14429642899)) (node (lf 1499191) (lf 860285396368900132) (lf 1499191) (lf 1499191)) (node (lf 12986944728738600517664) (lf 9002758786880050085908) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 17249050873)) (node (node (lf 85837127537679366701088780) (lf 138550008840236) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 139100905906333) (lf 1062972119552196658) (lf 139100905906333) (lf 139100905906333)) (node (lf 13282196222757368004648) (lf 8707691955289546227748) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3506497))) (node (node (node (lf 4765048839) (lf 3441023) (lf 4765048839) (lf 4765048839)) (node (lf 8486322024707295297670) (lf 1135026961187029076) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 63228026216531) (lf 7969660047360073564168) (lf 63228026216531) (lf 63228026216531)) (node (lf 138554908754148) (lf 8560136028093227171896) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 18143082815497) (lf 117653516222480) (lf 18143082815497) (lf 18143082815497)) (node (lf 130304812884109) (lf 1004411577950584844) (lf 130304812884109) (lf 130304812884109)) (node (lf 136903762043033) (lf 9002677717688710758412) (lf 136903762043033) (lf 136903762043033)) (lf 70926889492573)) (node (node (lf 84628054252196339615170568) (lf 963856087936253980) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 35737953558553) (lf 1044940127917113380) (lf 35737953558553) (lf 35737953558553)) (node (lf 1876163) (lf 8117396136133673811988) (lf 1876163) (lf 1876163)) (lf 3195149)) (node (node (lf 8117288054694580748428) (lf 138550143057966) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 96718788228421268288241696) (lf 909832140706365500) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15906726059) (lf 9003001990056021557284) (lf 15906726059) (lf 15906726059)) (lf 3490127))) (node (node (node (lf 9740061028098951421956) (lf 117658683621460) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 57727112224777) (lf 105012756471820) (lf 57727112224777) (lf 57727112224777)) (node (lf 48933972369429) (lf 6936723444023752441864) (lf 48933972369429) (lf 48933972369429)) (node (lf 2039929) (lf 8560181066288524214332) (lf 2039929) (lf 2039929))) (node (node (lf 12013756563) (lf 702645112269930520) (lf 12013756563) (lf 12013756563)) (node (lf 1071961176664227982) (lf 860278798225293332) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9224371956933029675210) (lf 8560090967907697573900) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 9445872513900345131228)) (node (node (lf 119309428007049) (lf 12482723880) (lf 119309428007049) (lf 119309428007049)) (node (lf 136351858475160) (lf 1004418176765280294) (lf 136351858475160) (lf 136351858475160)) (node (lf 958565) (lf 8560235087493820203028) (lf 958565) (lf 958565)) (lf 3490077)) (node (node (lf 1826971) (lf 12483166266) (lf 1826971) (lf 1826971)) (node (lf 1630279) (lf 1044957722384859206) (lf 1630279) (lf 1630279)) (node (lf 15906676909) (lf 7969822193439333613606) (lf 15906676909) (lf 15906676909)) (lf 3244381)))) (node (node (node (node (lf 1204363) (lf 3178861) (lf 1204363) (lf 1204363)) (node (lf 417827) (lf 917600) (lf 417827) (lf 417827)) (node (lf 1663051) (lf 1044957723592818776) (lf 1663051) (lf 1663051)) (node (lf 7986896979) (lf 7453313361573549899818) (lf 7986896979) (lf 7986896979))) (node (node (lf 13624369291) (lf 102258474024976) (lf 13624369291) (lf 13624369291)) (node (lf 3020251173) (lf 1004400582565707784) (lf 3020251173) (lf 3020251173)) (node (lf 47834326425623) (lf 7305757404690416893960) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905641238745) (lf 9003002018643323879512) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1677910035) (lf 981868287690965016) (lf 1677910035) (lf 1677910035)) (node (lf 11216124835161132335144) (lf 1044940126843371540) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 139103053766813) (lf 7969732111551181389844) (lf 139103053766813) (lf 139103053766813)) (lf 2023647)) (node (node (lf 8043618171440365453450) (lf 136347495825448) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570860061) (lf 1062954526829281322) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040911015) (lf 9002758795676143108132) (lf 16040911015) (lf 16040911015)) (lf 3162419))) (node (node (node (lf 10000375941) (lf 3449251) (lf 10000375941) (lf 10000375941)) (node (lf 1368103) (lf 117653516222542) (lf 1368103) (lf 1368103)) (node (lf 1941645) (lf 1099008066416705644) (lf 1941645) (lf 1941645)) (node (lf 66528306045013) (lf 7969939293626715226162) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 11610988677) (lf 12885426192) (lf 11610988677) (lf 11610988677)) (node (lf 59927477723173) (lf 860277698176778252) (lf 59927477723173) (lf 59927477723173)) (node (lf 66526963769431) (lf 8707854069482969071624) (lf 66526963769431) (lf 66526963769431)) (lf 16980599019)) (node (node (lf 1253401) (lf 774704903452196892) (lf 1253401) (lf 1253401)) (node (lf 101717107957927) (lf 860290893927120932) (lf 101717107957927) (lf 101717107957927)) (node (lf 843877) (lf 9002776801278559600660) (lf 843877) (lf 843877)) (lf 3162371)) (node (node (lf 103914386186389) (lf 963864885774172204) (lf 103914386186389) (lf 103914386186389)) (node (lf 9298023808194401632412) (lf 1004411580903374904) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1925227) (lf 7969885242734605287460) (lf 1925227) (lf 1925227)) (lf 3227973))) (node (node (node (lf 13355786375) (lf 1597456) (lf 13355786375) (lf 13355786375)) (node (lf 57727112241189) (lf 138546787516500) (lf 57727112241189) (lf 57727112241189)) (node (lf 12470404365078758055954) (lf 6125057697579801018376) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 8121147447) (lf 8560199078488010473528) (lf 8121147447) (lf 8121147447))) (node (node (lf 3422724115) (lf 136347495596048) (lf 3422724115) (lf 3422724115)) (node (lf 1062952877763674252) (lf 972882532268441612) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 51133398278219) (lf 7969732107153134878732) (lf 51133398278219) (lf 51133398278219)) (lf 68726792364093)) (node (node (lf 101715094462613) (lf 1116978477548601372) (lf 101715094462613) (lf 101715094462613)) (node (lf 66524279136281) (lf 1098983323445657636) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990891) (lf 7305757411287486660628) (lf 1990891) (lf 1990891)) (lf 3326221)) (node (node (lf 8117414157133615890572) (lf 963865985285799982) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1153027620231151800) (lf 990896933999181884) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16846250155) (lf 7305676356389798494246) (lf 16846250155) (lf 16846250155)) (lf 3277139))) (node (node (node (lf 1138699) (lf 7516880931) (lf 1138699) (lf 1138699)) (node (lf 57728185999369) (lf 122606687084582) (lf 57728185999369) (lf 57728185999369)) (node (lf 5704933397) (lf 8117315064743311228936) (lf 5704933397) (lf 5704933397)) (node (lf 66528306077785) (lf 8560235109484052758588) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1220629) (lf 963853888912687128) (lf 1220629) (lf 1220629)) (node (lf 4362461225) (lf 860285395295158292) (lf 4362461225) (lf 4362461225)) (node (lf 1810525) (lf 8560117989505461846028) (lf 1810525) (lf 1810525)) (lf 9335178535360133824700)) (node (node (lf 7969822186296669536392) (lf 14630469672) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 33539064487979) (lf 1004423674323501094) (lf 33539064487979) (lf 33539064487979)) (node (lf 16443580645) (lf 8560262109091584475156) (lf 16443580645) (lf 16443580645)) (lf 3490079)) (node (node (lf 1826959) (lf 12885819456) (lf 1826959) (lf 1826959)) (node (lf 1468229558850871302) (lf 1004421477716131914) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 7584210991) (lf 7305757421183091310630) (lf 7584210991) (lf 7584210991)) (lf 3408225))))))
set_option maxRecDepth 524288 in
private def p26880 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x39b477e861d1c6215342a4800700fe007c73582a51e1315642aa8f268e933c5c7368efd0c3a38c42a685490a8a001c03f801f0b4e159c2ac85550e92045473585890f761d043ca8f091c420ac4793c28706fa0cca784c0311e4e3c241618e549e0b155c2aa847d1e093bf677e87491cd53c96138829f045d1d262b38f171cda001c08a87c30e961e2c2c28db104321e3c3a44efd800e3c5c7368567022a1eec3a0880b1dfa39740508e21043a171c2a78591081a396a08ac3f1006233f404981149dfb1714003801f1e2e39b42b3880b081a396c2c8854f1dfa08747928e211caa1b6c04a85ef058633f2792c21d043e38847848e309dfb01fc00f85670aae155440f88230e821d1c3e687bf08560fb426e847d1df93c7e40f884510153c4630a85ea9dab186c30e8e6101f638c2765c6d90926191a762c219005e0b0411941c58b8a17aa003c0071b6200dc10c8f171cda159c0e2803b1aaa3b2c77c41c5800e36c401b8219038a3c5c73685670ab2155c0108ec51d971f0c3a5878b0e9309c41184007838a3c5c73685590aae161401e8e6b00421d2430a829d0b0a39ac2b38ecb19fa0b441638e551c421b6c2e385e9103e208c3a087470f3e1efc77c8ec51aaa001c0778e309d970a740188ec50f7e1d1c41185ed0bd61b6c2e38e55058a3882762cef907ea355423e80f11cc11f1e36d85ec8e9300f42ac8236838b004c3a4878f1cd6071472a87c7006200d467e8d5505a2073406147c78e921e3c73581c51caa15642a98bc5178e36c40178cfd0f8e38841658f3105311f1e3a48db100ba37dc12f878f1cd6086c02f8e5b0b22011c1738ec51da91e3e2c287c6838b01746fb82650ace3c5c736804700ba37dc02f8e5b0b2200743a481c51c420abc2e386db0f1e1d04765478f855e171c001821b0ab215543c787950f3e09241438007066e0df419a8e30838b1d240e287c7806e36c20e2c74900b601640098bc5178e00c401a8cfd1aaa0b1c06181bd038a08023a4c05b00b2004c78b8e6d0ace15642a98bc5178e1f1c78f8db10b0a39ac7928e211e5e33f4163829705320b947988e550e9208040c88ee08e931b6c02f8e5b00ba37dc10d8591008e004c06181c507e235543dd87bf0f8212543a087470e923c443c788231066179c12385af0c913cc602d805900263c841c582009e5f3c9471087c700ba37dc78f8db10b0a39ac02f8e5b0b22007400982bb0ace161473583f10f7e1d1c3fb821b1e2e39b42ab85531e4e171472e842d09ba3cbc72a86db085e399c24781b50a313cbe2ac82c5046d3c9e2b383f10f761d0440585851cd6153c796861d0db638c47848e549e4b1f1c02e8df71e3e36c42c28e6b00be396c10d8591008e3c5c73685670b8e3c9414e8f27053a171c10d82d11caa1b6c30a826505ce17a41238ec3103d3c963e38f1f1b62161473585c71e2e39b42b38f251caa0abc36d8f2d87e217bc795c7bf1e5320e44114f258f8e01746fb8f1f1b62161473585c70436159c1528f251e4f33f404183f10f761d043ca82e705093c9602d805900262f145e38f2104023c8e0e180c29e43072c0614f1f80ba37dc10d856704be08c23e3c05f1cb6011c00e878b0e961f0c3c187410f8e164478b8e6d0ace155c2aa840107e6125c23e846d1cc13c7630a85b49e2f159c2c38db1006e3c5c78dc78b1e331d2c3e183f09e2f161c6d880370ace3c5c7894f019e021e5278bc5871b62160c78ac2b71cd53c4e138822e9e23171472e84950a9210dc77c8e670f821b64787c7491066191a786c321043e159c2ac85570aa22f1430e854f0b22164c72d8df700d2101c12a8f0b8cea04f41a64f098ab215541c383329e0f0ac41548e6b0b0a36c2782ce6109e611ba781c7cd1e0321143dd4eff81b2326277ec46f1cc13bee0d880b0822b3be46aa801f002a2f145e383ed07e2123c018802b1cce33f464c81cf012204540b3c16702ba080277cc5771def00d424a83f49deb18d436583329de71204070810a9de319d409e84b09ddf13742798e610c3603842314eed8f121d9641487649dd702c43e688450ea93ba634886990e4d3b9e0d880b29dcb049432e81590d1a1dbe3b7880710813b8e36084f8823b160411c4117823a005c08b4ee1812a030a2f8c59b0682019412a45ed8be215042f64edf8b8a17ba76ec5650c1618a439340ed81da03ac1004ed5854a3b5276dc221046d1c061e882f48dff1bfc38587009d63089c7584ed9855e3b523e5c7fb0f953b1e76387949daf21143e64ecf8e821f1a003c007000a3b3a3e7c8450f291f263e487ce9dab001c00185c705093b4e36d85ee8fbf1d243ef4ed18b6e205e3a188169d9f0dfc30e83268f931d0c3e44ecd8fa220e43ee4ecb903e17ba764c7cd1d8f211440f4ec59d8a091a3c8c8470f210bc61e882f09d8b1e4442387969d8721143c74ec1844208f275fc72d0e66179a75ec5930b6d3aee078811a8ec320b43b0413b826e04ec0104eb9827204d40104eb7825e04b401043e387960f8a75ac06904a9196607783308ca719642aa865299eb0adc15a829f19e93ace26384c5097224b246fc8df11b612fc46b4eb181de18b41984eaf842204c40c04ead83da07d40ed4a6d891e11e4732422f843208ba532ca65098a12ec5314a6594da12e45324eab807e046a6bac473090635d21ebc20f07ad) (q (ReplayFast.packedGroup 6 0x88c12a42578446095a14cc22505310cb6113832c8663089c198447187d611c2235c3eb08d5093e111824e896b14c425a44b38a6212ca258c53109610d261e78348869b0f3c1a64335844e0cd2197c227065d0cce11383328537089414d446f87d611ba256c531095912be29884ae87bf0f2c1ef43e187960f821eec3cb07b913f629784fc89f314bc27c44fb8a5e13ea203c3e7080d3e7e1b68f9e9f1713547c54f878b0a3e1a7bac3eb1ee93d8e1128f629f93161c0c14f2784263c9a778c5311de11d2e113874a9e170f3c78545f1844617c27e3c57f0ca13f160aa8fc390021db641f876c9f8300ec08c803b1ef90bd612782550b3e0bd27dfc80504aa166c20e4fbd85e2034403e4fbb80623eb27dccf9d1a6e3ede2458e129f6b00d41f94fb39f1e042a7d3c57f0b7a28062ae86508f4f1e9c3f2c8070fc91e9641f87a4936b0a241c7498594023e9c4c248cd930a23344da4fb183220752466c30b1199094612782510026154411d4faf8c8a3eb61f98fab8f8620d27d4c0df1f21288e4c288cd0632288a7d3c31511993e9610a83e29f47018406782529f431c9c1778200880f01a42d28406819f034406780209f3f0f3c3358131069935ce244847d092a35ca236c3eb08d93e7624484951a613e2e0998f8a8ef3081c40481b90f721de229ec5270a793e6e26284bb132d3e5e6988e01035e33aa494c4c9098a12ec4944c59879e04c41a44c47900220f641f883c946f149c103850f0a7128ce51b8a32947332a462481af18b528de51b844f147131067cb8c47036606d46204c4798b206bc6234f998b3616f27cbcc53188a06c46534f9580ba00ec03e4f938f3e1eea7c8c03502123e3e79983f288db18dc2364f8d831e02d40ea4f8b8a6219c420184b29f132ca423f8c1888db03ec2364f8780820b547604391879a0e427c2c1e903e605e27c1c03d1d67017403e479b8f6a1e6a533c1f103fa05e2532ceb314ca113c5334f8181e211ba7bfc5a31eed3df600e807c9ef714c426d4f798e1e174437e4f7780ba09527bac52f0a6211a22d1c5a30b3e1c9a192c21f06493dce10881789b930fac078846c9a431b0c1c84d1d9b92347423c8d209b93124423f8dc89ee3171c10e82af0e913dbe1f5846c9edb164402785b700e63dae40c87518ff61d427b4c2230b3609421c9c3cd07253d9e1e686c307253d960c881da9ec71784050829885ef0f4417b4f618796084c1ee423d8442161c11e4f5f8ada16da7aec2f31eb7182430385649eb312642684f57843a020c1434f4185623d027aac40708393d4e2b683f29ea3010c0894f4f8e2a1c2c3584f4d84fa098c6764c83990609946614f4b826612c27a4c3cd0c5218b41ca4f4780620fd27a2c1e903e605ea7a1c21d011e0a1a79dc22105a23cea1fac57307e93d062b985c7043a020c01882871e020fd23e1c7fb0f853cfe2c386508ecf1fec3b34237808208da79ec3670c893cee020823c9e73160c37886509e6f1bcc3294f3583623be43a38f338f8a1da63da8768900b16944024f31898a14e2797c7390df93c9e1da873907c53c7e29387330a753c5e2b983f09da715c47694f158d7a1cdc3934f0d87ce14c42034f098d2e1a943934f07811e0a123cfc8450f3d060e1108043047505fe0bf81eb03053c1607d84709ddf1abc3de4ed580560fc275ac3e700c6101a736c581058e208e0208ec0836f149c29d81b70eeb1ffc35fc84d0ee91af635f86bd0ac9094e1118252900b088c75a43e587961cec1b583e48f9b0f2c1f2451f8d82147c37e4795900e20123a7c73b0d7a192c1d986f88e9718dc07d833083bf189c2b286670ca907760ee81e903bd1d262a78f1f0bdd1d1e24a80df02151d0e2b782308e83165402b84008d671e14357c8470e9d001e2b380071cd216046d88219006e1abc11980071cd216046d8857d1e291abe0038e690f161d2c3e185811b6200dc3a445598c2a17a208ac04f027e01ca003c007193204546d88277043200ac2b38231000e326401585671e3504560038c990056045472e85670b0a39ac1f887bf0e8e208c2e28f171cda18542f385eb0db20aec733843d19f9155e359870d0d5d045608a85570aa615642164589843209dc11845598f9a3c5c73687950e921efc3a387f70ab2355421884dd1cce39b473586d90a3206c42198cfc8ab313743e68e671e2e39b43ca81150e921efc3a387f70f7a1d0c3a787bb0e821f6c2d38eef086216242ac80dd1daa03c42318e608ab3001c64c8f171cda15642ab8585008639ac01086d9008e146403981a1027e044a777c00704fa3262718c7e110a61daa3e6cf171cda1e543a487bb0e821f6c2d387cd09ba13cc7778e611aaa186c23180dd086a14742c4804302351f3608a85570aa610b23cac495091e11f46aa8e671cc203c478247498ace0fc208acf171cda159c08a80071932025c67e80250142388478385670f861d2c3c587491cd616146d8878f84ee08ba3a4c7bb0e82202c3ca809719fa02847108f07043a01fc00f8f171cda171c7848f0d1c61153636c85ee800f3c5c73680070ace1f34733848f07da1eec3e187410e961e543c5874919fa0254710854d0b0a1e3c79347cd8f9a3bf62178e5c8f9b001c78b8e6d1dfa186c730854900fe007c2b385570aaa04543dd87410f9a10ac26e846e9e4f3c946d8454d9e2e) (ReplayFast.packedGroup 6 0xd641ae8978a1232e1c1e783cb008608ec2c08b812122288c1b9868116d1424638983cf0e420f2c35586a902e20dc2847c6a302f5423601e908b8b0e08ea844cb810d422e1a843c3cf07a2093e02e824ea0e3130c838505183da07d48285085806e420e1f68857045d4206112822305e541fe23384b48c6318d431846e78d6e1b9a820c021019e4102115c0330455153e3ef854ea0fb04cc0bd507b842a0f7283cc04d005601cc77783eea0ef0494398820b02aa1db4400853c92531cb44944383830a1adc1c1507587620f8a839c66302560cf2838c1250cba128a837c511132941b62bd83f290571cec3e647078e0e09f41378db48e0f32741388c608c2f2004401883d10561a343838616a0bb0d7c82e506b86be048c32f833ca0d30aec15b8cdc9a03340415a8db6a0cf130c2648a4aa0cb197483088410f2a1f9429e81e109453fd61058ff4a0c7082c0ac50618cba1a2282ec12320b906360c681d481eb03e407a8200a0bf1ccc80d505d8e62082c2658ff4a0b70f340c882009fcf06441c94f67875e3d9a35dc6bb1fcd34860c88d20a0b318b432a505781a2092c17b50558072030a798c52709820494798853ca0a7013412447778eee06e27b2c0c107563d92828c0c103a9413e077832ca09b04f4259504b826612ca494c53912521b927d1c72d1f45412606782f6a08f007408950458ef61f623bbc7770f5d410e0b88116a0830a2c3804fe9874e3fa281fc3f1207b02b481dc75f0f8940e63e283f0a06f205c3de503580763c8401050339e4201f2818c9290a7140be2bf8654a037081c2638101203628da816c13102f940ae2a9855f0ca940a62c38238a04f3b6c11c80150aa60a5a3f7c7ef0ffd400642b83f29fd33fa414483e303d207b4800502583da0f8a811c7e10ffa14f2810c24b065200821c2c1850709407e0c6818f00410e161cf8384a03b064c0ed4f6783223d9a80dcfc302b5406638687150df9405e3af88268c0b181422546318c621c9a80ac2131ec9404e021823ca023010c760500f8b6e205c3c2500d87d2110a805c70f05ed402601880b0a00f189c32a4603873e180a802c5110e5a0f5a801c7391f493fa6144870b0e1e0e4c0fa8fe8a0033fa438b83929fff06141c2c6b707093ff62eb82949ff7044408780209ff31f5c4084ff78bca110a7fac53d1f860562410c81710413fce2bd8ff1806e3fbe1f68fed8462215e3c687c48cc33ae41a746038d6e06141e385110e5a081c29387fd0ffe1ea435f8829070a0e0c0dc81bb0dce1b9442b80830b8e187406f85eb103e1f3c3cf8781050a0c94330860310193fae098834c9fd30a243804fe7831613c27f2c1ed03f205ea7f1c131069d3f8602e82529fbf094c1a84fa39f460f5a7eec59b04a53f6e2c282389fb3067436584fa9faf1c742594fd5807a08ea324cfab0c913f4e29587ba9fa300f479a4fcf85a208da7e6c7df0f813f2e1d383329f7f07e40c04fa38dce24a641487fe8f6f24a43db4fa187e23dfe3e1877c9ebb010c79ac58104753cc63a287fc9e4b084c3e64f2180b2016c1004f078afa16f2773c1e710213b9600d807c9d9715dc7d74a658afa3e624dac03d1db524a63ca83d690131ec4404485b81f618dc19948598026007408d48578dca15c4373485587a23e8217ac22305e9214e1118fbe90a324a4532484d87a23d72425c2231efd06de10381b6908f130c772484584463e8a41fc7311e6120e60168ee6906715c4765454d8ae21532416c3cd1369201e0158f528ff700d479a47f38b9a3c1a3a1c2190e851ee601c8f208e8f00d43a3453b8ade3c92115c21904550a0e10e8282850f08741434285843a0a121ebc5270a750cf61e4833c8493086c124424584360912123c21b048d0cee1e4833a84630864118422d843208b2119c21904650c9e10f8326878b0f141eb44f18a5213c2225c52d08951dee3dc877a8f631ee43d847718f721dc20f3c80703cd1dde40387768faf201c3eb47b5900e1fca008c7b500211ece3da87b28f1b1ed43c6475f8f6a1d7a3a9c7b50ea51e8e3da87a28ebb1fec3ae482b905a20aa3f1c83f0fc520a6426884a8fdf21343f747ab909a1eaa406c85310191d1642987448fdb214c3f647e190a61f823eac8530fa91ea642987a8903b20a441947f990521fe23f5c8290fd51fde41c87f68fa320e43e8475990721d623f4c8470fd11e76423879c8f0321143c0452b908a14aa3edc8450fb51c2642d870890272154384481190b21c22407c8570e11203642887088b9f20742e7454f901e153a405c80d0a9d1e06405854e8eff204c2a7477d9022153a0f3c77f03cd1dee3c081e68e9b1df40f347458ef6079a008c74d00211cfe3a280108a571cfc0084383878e0e0a1c2c3c7070913be29484ee894314ac25044a38a56128a252c52b0949112629684488a73149c29c45358a4e14d229bc5270a6d35d62458d749dc714bc7714f798e2e3de27bbc2231eed3d2e2988f4a9a430f346904f8187d63e0211bc221046d3d0e2e68f429e0b18dc7824ec58aea3b1277ac2271de90476110811c89ef010c76d42f387a20bca11dc221047508e61108238852708941494297844a0a5a14ac225052910b629784f687d30fa42164659844e19621a5c3cf06950d3e1e7834e86a30f3c1a8446987d611a21cac3cd07290e3e1e6838e84ab))) (q (q (ReplayFast.packedGroup 6 0x3ca408585ef07420e7c5144b47888210e45a98b47011e173426f84631d9a10aa573c26121d529de85483cd079e0cb4827832f003e29da56dd101104a17ba53bc3cd0abe0f4414d8b3316962bcc23f825705ce0f444e94a278eca1f0477c484182963e42278c57b220a305c278884115dd13c68828ae7182e2aec8548adb08fe038453b80370c36442411884f10f161e243b3881d0212289c3224c17982e420a886c2590461442e2e385ea982f42a4885847f092a210460b510b9fe2442612c8256a1430fcc79585eaa1070f341e79083065d3f361f98fcd08c1420e8548b1310822c9c23e855f21122bec01b825704b20a7c8414a27879e0f2c1af8365144d13c6278823086f30f3c1e581770d4e0de2420c3cd079e42823dac0dd1f2113c630d848101c2095c10d83c30f061e2c3c487db0ece207423084631de6042432286470986197409286b50a16061c101872b0d1a211c420804d0f6a079c295808909e144161e683cf209d43ae17383d506394356173831ea1130f341e890d4973711f43224ae7806e095c12f9088956711fc1f94aaf879a0f442eb90d49537171c2a642ff810a137c21542938a163b7a12bc25705fe2a6c557829d05262acc14f8ac495670ad412b4a9b95362abe5cd8257155e15bc5738f1295370bfc8438b9b05fe0a741498257155e15bc1f890eb15360aac21f8ab2a1d71f143c68b9b04ae2abc874c2770e8530d60a78108973700dc12b4aaf85fe421c5574ae78f161f0c87483f0955f44145738aaf087e30d2557c257220a0bfc557829d05562e6a557d105155e43a488487c50f1a095c01490ea95cf43a48828ae72216095c88282ff053a0aa45cdc293173543a68828257045243a2885d10504ae2abc01482330f161f0c884c25700520fc2875c26f045d095e17f90eb221243e412b5109a10e0bfa4ecc58503050bee17d830f13b1441e3ab86af00e143ce30a82bb0bd542662c885b49687405c76f4251844609423ccd0990f321d7484f425785fe421c12b90eb05fd095e88282ff04ae43a45ab8b4315261644027827d1daa1f143de8753102e01c42da90f30c2a10fc5ad510585fe0f3c1e88f68a20718ac7b751018f863be287fc6d91dbd43f61ea89aaa1f704fc08c50f9806e00ac54950f78c56159287aceef07e543ce06c8abea1e300ac1f98eef00e10b6617182d90bae0a6a877cf1b045d43b609f8f90a1731f2c3be4f0184fe00ac3e287bd0ea6205c039835f1ebd269678083f0852b22b44d2830513550a4e1e683cf07a20a5485c8292a1d7088c1e783d104a143a62b6857b16ad193e2c186ef0c9d439e40e8644a12342444ba50e5892a3ea286ec03721ba08c2871c04f00e54386009801d0231437e3788656a1bb1e1440b8b64a1b7434411850d9809e052c03950d7902e3c7286ac0950535434e04180aca1a31e2c867c7c31da943361e683d121971784050829aa1931f9440850c780521d0a862c5c70f01403e13a900ea17f15ac85f50c38ade403e8078742a183037c5bc50bf8c3a42ba85ec6250f01095e1e783d10b4a01a412b50bb8066052c5bc50b98ab6006c12b50b78af600dc8565001a00208ca85ac08f0b9a10aa859c085016142c630c8462a15f19fc2468644a15b3c6c11950ab8c56193a854c3cd079e0cd607d86370669429e79485ee97030f341e88b809ffb0f341e88ffc9e7b3cf408450a593fe0c144ea50a38ad23c42850c62d065d427e04180b0a13b036405649f387aa27ca84dc6cf0cad42661bf85c71ead425e1e783cb02e20dd63518374a1273c6c118508f8ade00dc844cf1b0e8541ce37786529ddb18ac3778656970f19fc5114b81812a0a4a5bec1b102152de60848eed0e852da60848eed04612d962c88f5e965b1a0c5114af78c4a03a42304a9781e204623d3c2330c8a20743c44663879a0f3c197832d0c871554242c01704750bfe24283cf07a20f2c4f5897505fe2732242c3cf0796424c8478b2d16d20dc43318b79090a05b457b848b0c8615bc2bc90888c870f3c1e58b6906e212140b68af70c86423c5968033027e424c33b81090eca1d9c3c4883504621e9c5b28a97170e2dbe30e8644952f2da48478b2d21261a841388b808f4f0f341e7832f0c3218b43228b868c870f341e780dd01be0cb45b24485a11e2cb454b826f079e0f340f7866307962da41b881fb02f6413c5b29093152e1e9c5c086a1170e18748478b2d0af200a45bc867712ee25e41188789103a191432184850d9e0e745be8b6f03a20ef23d3d08f165a00a41e783cb16d20dc409f83d104ee1d0c4bc89710f161d4418280768cc70f3c1e58b6906e204fc1a9908f165a424c33b84b702e21a9c0bb84d715ee2e0454b80330ade09dc7b6897d0cc604ac83987a7094942564bd835513f12da65b4908f165a09b45b483cb2122424c0fd871303de1c8484a86b1030226045bc81fb0e4225ec25c897d082612ca84ac4d921254246848835506b6242a848c8fb06ae25e2847d09303f607bc1e590911f92161c57b823b007a2a5c847909516d1423e0fd81ef079e0f2c8478370a123424c38983cf0e420f2c848909706e2426426c86a8a1330f3c1e5837103f607bc35385811faa05ea84bd09115ee424c0fd871303de1c841e58b690d56160411d803d152e42560bc814b11f60d544855093879e0f2c511837316d2) (ReplayFast.packedGroup 6 0x1e3414280ad12330c04117477f835e3bca3b3c55d04a91c4e09f84da8ab30edc17144f1810a02b21dcc38706650e6e042839a8743164402783fe8737171421443798b8e0ac47ab4375867e095219cc59320a50a7e19f833085071da4084425b806e41b2120c5790c3a08c4192879f0f0507be14f824109e2095c0fd81ef079e00dc2bd828315922aec06f8375159a0ce412d82310f063b0c3cf83250a8a09240268057151a2b542088adf02fa122c0a7891886eb0e6c248848b092a2b8c56f8aef06471a8c79b428387360a0c57f8491092a2ec41d08bb885070e6c515828306461244247847909062c7c5938b1306f22c5a191c39b14560a0c191847f091612541ba8c311852303460d83798afe18ac34f865486eb125424580df145615ec01b8257043644241188783074230e4612837506f22adc026852b011e10dc603437584ae0f3c1e88bd306720b9c4e6432384ae2c7c58d83a1164e09642448b1704ae0dd42ca840f16150a0e12b825f0b260a0c1918b1b06ea0e8459343758af600dc12b821b0c3a08c43c187810b9a10dc587432384ae164c12f857b006e123c23c8483164e2c4c58b862b06ea2c0c19c82310f063b0c19143758af600dc35186531e721b3c59182ab0e250a0e12b825f0af600dc1e783cb01be1244245849504621e0c3c58ec30ece0a0c0d081d3020630c460d813f06ea095c2c98bc906720c8e17382448507095c12f857b006e08c43c38f290f063b0c3e7878d079a0f2c1dc82570b26086c14e82d70ab230f42e382e70efe0a0c19182448ab30f341e583a1077a30b436785c70ab128ae5158afb092212545cb83a117450e6e1cd83d1079627e44e982f913590e6e2bd8037073528ae1658b80873303a41cc4a298af627c601b823293d315ec4a9c03720010e861e683cb03a61bcc1de43998c4a118a14fc24107322b4401b857b07421e2c3e1829f17ce0fd414f8be7006e15ec58383a10f0e3ca423f849517b62fac3158953171a43345c0908917ae0a742a9909b1dbd254e583829f17ce00dc2bd83a10f061f3c12b821b0556254c5eb82e70fe5275e37789cf8b06195a14fc0370af60e843c18aaf171a1f3c12b821b053e0b9c3f9843917ad254e248843717bd0e661208399006e15ec856829d054e0afc5628ffd15d50e6612084f1073125160a68072906b003c19347738612091a331c57b006e0fc21d0d10d04ad0e6e14e900087330e841e683cb13ea27e41cc839b135a03044a343a187422bfc248843d17610efe2e385ee8743095c1e683cf07960e841df847f092a12442458663067227a44f58945073203044d346638ee615ec01b866310670afc8564773955e2e8c5c88b970b063bb2331cc3d179e304c6108b9f0c561a8c33190888e371a8c32a46638aa619521e1c6a30ca50efe2bd803715f62e045579089053a2c8c2df85530abe08cc3c38f291da617bc84d8b268743095c1e683d1078509062788b37157e198c59d83bf167e09045798035074211fc24a848b16962d7c5a7862b0d46195432985670aa6160c367908916b62ccc15787138b8e3cb21d0cb3f04ae0f341e883a116660f0e1bf83c287432cfc06f83a08a3f28ac516850512a509061e683bf167e13c459b8abf0cc62cec1208b3306fe095c1e883c385ce273a120c03f167e095c10d8b81155e422414e8b5b0b7e154c2af8573078609045af86570caa1b3c35087490b262d5a1e1c7130c3a18945af8b4b01e23e0432b851f0235090612b821b0e361c4c1e783d10c761b6c37c89d70e9209044f843a197020a74557908916b616fc2b983a0877f13c459b866316760efc5a580e90c4a2afc5a983cd07960f0c5c083bb07722ccc0e681d315e61dcc5a38b5a8ee700d45a9871b0e2617942b986f707e61f0c53e43c3966e198c59d83bf1696189455f8b53079a0f2c1e18af30ee603041de4773806a2afc16b8b5b0ae61b3c3b98b5f1d76191a3b9c8330f8628a21e1c2d716b615cc5a981cd022e095c09f816d152643e4026826314ed0efe55f8c17157e2d4c06f8773106a29f45af861d07860efa53ec825079a0f2c4198b8107762ccc36786f116b615cc2e382a50bdd20ce41283cd07960a7416b82cb16b62ccc2b985c701820ef436785ee8ee700d455f83cd07961d9c3e1877316be28a41dd82d7106528a6378883387ea2d6a3b9c3cd07961d1c1e181a107710efe2bb8035079a0f2c32386cf14520efa1e1c61d0aee00d41cb8abf14fa095c14e82d705962d6c59985c705ce3aec41983c30f8a0fca1e1c0df04ae0f0c3b4879b0f460144085810905060c940c2820302461dca75dc0351f591dce3a287730375014610d808700a200425a9cebb16960f341e58ecd16a6074c1de86f316be125457980f11d553aee23f847308fa2bcc5a7909716bd198e55f83cd0796198c75d908321522d2c23f8af3039a0ef2854d0831d760f341e58ecd077a074c5a95083a1062cda75dcb371d76420e59f825706720f3c1e583d513d53aee59b8ebb1696095c19c83cd079e0f441e58ecd16a6074c1dc82cb139a0b9c5994ecd8922305e579803f182d3aee23e847916be1bcc5a94945879a0f3c1e589e913d60e6c4a24c17839a3aea331cb3704ae0ce43314a7787e63bbc0394663879e27b2278c4f10cc629da514c1a11f650e8601a83cd07960fcc3e287bf0ed2)) (q (ReplayFast.packedGroup 6 0xa8c61b82e1180626f43b189e316422b2451a802f16b1147e14084ff1876029438c871103e207dc2978be50726076c37d81b50dba147c4b2837f09be2ed45a58c10946b2c0c5648c1116b2137c2bc879a93c700b40d88493021926f62e680850eb21f4417f8c1116062c840168efa92c32c0c590477d85622a6a170c5310a5e0b84608877d07d2007c235477d85c230442af8f748aeb03847c8428385061f12170c2e108662ba223dc52f12c2295c2828a5c85c3249c5ce853b0e4607fc0f881f70a5e02943be8b21086230dc17082b10aea30ac5688b5703b611ec1d88701137a1b647e48c3a937b26f42278a3b14e2277618389e2937b28d452f830713b911ee8098c3b0db211ec4de4b578efa2c8417080430a5e046c00f83e90aa608ea568c77d164210c42ba82e10e321c444a1cfc90ded24662b98f2c8aeb0e6c3be8b21086230dc4938b9d05620b842e3857503a2246436786f3187615c42f7882508fa1f0c7a349198a5e148a2bacc37124e1c640fb8be5072615d44938b9d0562020c2e3852f0a460684087803101621e643af8bb5104e0ccc769862d187515d649380a50e321c4437c82df20250b864938b9d07361df45908431186e171c052871903ee2d642ba82c1005e2464170839312861b3c7964943986e0b044a18be5005e14bc29181a1021e1e645688b331769250e5f28c37014a1c6438881f103ee30ac37e81db0dbe06d44a14ad197ca30dc38c871118761be436d89b6923300bc1cd877d164210c461b82c10aea249c5ce80830b8e14ec2988919034207440588c2b0ebe1d74413878b0bde153411786cf1876194c5ab86a302da307c558849915a12d5e388871f179a1ac4139816f156124660178431186e0b042ba8927173a020c2e389190eaa1d7c3ae87cf104e1e2c14285eb060608ba493c52f014302842f083e8923300bc2188c370582434c297891908f211f44938c2a9233020c2e3802f058215d47a387bb0f8a1f3c3c6891905092cfe0778b338c5a0cca156c2ad05522ccc5f2477d81c200b43be8c37086a30ac23f81b1020a1d943e083ee8efb1df45714b138db22582571c02d01c211fc5718f468efb14bc0d081b1035e30ac5f2877d124f30ec428c6f30a451df60d88c2b034212045ad852f0e7f1b3c291449f893e127422384451dcd0e6e39f8c1f0efa300c1cd840917ed1df62178b3e873714ec4288c1116ae2ba459f839b087630da1cdc085006215cc2e283f10f761f0c76b839b08560fe4227845710c21df2428c85116ae2ba2428c52f1eea14c42358b03164218ac61d80dd167e249c3678523034200b451381028e7f2144589873e96af10f459f4b138a762c4c297892f0972247a589c44f1219214625b87110e3e2e043548b2110a224ce5818c10924f2cfc4938b2116ae30dc217843d18062ba42e2802d0ae627c41f987c50f7e1d7c7948edf0bce0c4c58940cd8196033429549278a7614bc5818c1116be24cc227892696bf2e3459f48518a7614c429784db183e21445af4b8d8a42045a5c0cc3b0a761c4438f8c1f0d5212345afc925097e24825adc5310a5e00d42bb8ef90f8a1f043b4881d0212191c06e80e10c3211c46084b5788762cfa5a9c58710452d3e7bd8c1e969714c42978af2968f03bc08c4b3f985614bc48989110a02243259dc62d0cad2cde2bb8f9096672b245ac4b238a5e0b0415e8c3717ca1bbc56f4b1f89b2194a589c2bb09e12b8e79981048fd31fa43de4ad197ee09742038b8293e3125423f8c3b0e7f2c1c608453b8a7614c450b453b8e7e0c6429d473f8a6225f2365c7590e7d14ee29888c485672ba42b68ad115c21b2c4f88ae316362c4c1f98fc90f8a1e34560822f053a2ba42c1853b05662b1c56985d70de217ea58dc473162f2c0c56e4ae395d23f2457149f195a22b8457487110e3e27c257fc5310a5e186430d8add15d703c423846cb95a22b8457487110e3e1b2c4f8caf10d522e1a365cabd15d22b44570848b15fe19dc01a856d07e61ef440b86cb0b061f143c68769162e2bac5698b1b1582042c4f881b3053a0a9c5728ac70dde175c2fd4b1b95de09f45474aff94462af401a856d15c2122c1f987c50ed22b8455e8b170a62042457dc4cb20cd2b465748aff15a22bec55e4b178a6214bc06e80e101be2b74565863708e12bee585897a95a32ba457d8ad1162700dc7e48ac095a32c0c56e8aff0ada2c4c56887530f8a206c1f986cb08f219dc8398ae496272bfc2b6853109b619dc3658f1910312bee5818add15d22bfc2b6853115e22bec23e83f30f8a1ef43a9881715a21b2c33b84da960714c42978b02961f03bc7a84afb806e00ac57d4b0b892a11fc5788add160f18ac7ba4b0381e211aa57fc27104fa2bee5608aef151d2bce1f58f0495df16147ea4aeb95aa2b8e1388ac095bf07442914ad585a63f6a3b9c5b50ee601c2566cacd15ad2b46298813f02de2a3c871807315ae0134566c40715852b261698ac58b0a4042365c56d0a622d9456b84071d7a2b0a0cec6cb033a0e4a55fc5c5157715cc85046238c461adc193483f842a0dbc3e646898a4e143431e883f188e1a2255bd0370b692abe2b68a938d0e09a42db4a8d84fa3c7253ec56b215d29de1be8298945b015c1234a2b8b360dd24e6c54908c51f4e230800b08011e6e2e68083055210ac3e9879b0ebe) (ReplayFast.packedGroup 6 0x1f143c6843709b61a8c5e6805301ba038459081190076010c5588b590ec608c2029c43707e61eec506840917ee14c42978053148221ec52480cd07f614ac043808b011a1dfa043c52f0a622924141820b15163cc43998a5280a710dc1f987bb08122fdc0958b071822014c0448283141a082c0958531027e136c3518bcd096e2c1c6088a8b0a4a021c26f84470a6e105c3fe8ab1028a1d12043c12b160e30446018927173a087421a845707f1014e21b8283025614c409f84db0d462f340298b210296105c558405382562c1c6088531147e0a0c0928437141a10245fb820b096e2a2c29280ff010e014c02781530ed61d14044c4e3031630aa043c0ff050614c451f812510e610dc1f987bb141a082c095813f09b61a8c25b8a8b0a4a14ac0c480c502a61dac3a28089010e1dfe3bf8c02818b14c451f828304162f340958a8b0e2207c43b190f1018a3cc439a87cd145d108e02b859507fd0fe629783fb07f214ac3c0807f084616fc1f48c02886f283460f8283098210d62988a08834b14c4297846b1eea00742ae8f0c825730ec3fd8c3b0aee04ac0188035006e2ba45908b591606304430d8435179a06947c38fcf046e19dc61b8be5053a0b1c36d8b9d0c82171c8538830886b10d460f8283027e1c4438f83530d563dea21ac12b18761c4438f84b70d5206945968bcc834b00dc5ac803115d20a0c09f871103e23f3c1f1837a825730ec2bb83f30f8220740d2861b025619120c5c4eb0316300c4938435086e2e7461b8f4115d11dfe4938b9c8eb70214601412b850630ec0d2861b0aee0fcc3dd87db02560384230813f0fb90b86158909e82570a0c09f8531025619dc7bd8afb183d0ab60778043023104ae5908c3b034a186c095857707e61f0440e87c50ebe0a0c09f8641055a30ac1708c370db62f940e8811685c310ec61542ad8a5e137c28586d9180630dc49384390baa0fa45ce8ae900fe0ab405841a5825630ec2bb83f30f8220743dd879f0f8a0a0c54585310a4a14bc60883eb1e0a2ed44b080518c3a1da42bb874701be191c3228203030e188c19383250a1613bc1cf81230fe21fd43d287b10ef641ac0288ffe825730ec2bb83f30f8220743e287690f761e7c1418a8b0a6214bc1708c1107d63c145da821f0c3a1d6c6158b0316421d1c06f864504060694192812b0a22191a095c5310a4a14bc5318a47025641c4066874d8fc61d323adcc3b0f8220743e287690aee1d6c36785310a5e0fac7828bb51606148c59081a10e8d1d6e61d85310a5e0fac7828bb50c3a0a0c09f86410cee292426d875a85c330ec2bb83f30f8220743dd87db050604fc30d845d08c6038417087d10efe19043eec67709862d3a3e8c283027e1c4438f83530d561f442608b4e8fa314bc528477f850614bc5288125041613043968fc50a710b8661d857707e61eec3ed861b08c6038459080e701ba003c141845d024a1f0440e87c50ebe04fc54587110a4a1c7c2978a5114821d6c10584c11ef619dc355864106a614440aa811702321dac05e82e087370d9c42342e18e8a2ba406480aa85070b84601839b0b8a1dfc61589bd1822137c23c87d1050630ec30d8463001e00142158f0307e90a0e14189e316b11f462e287dd0fbe1f443e0842b00060fd2141c2831f922c824f1c28316421dfc61589bd182211e41708c0309be0e6c2b985c5006e0fd43dd87bf1dae1f6c794842b0732023c5da8b9d0c5a03bc199838717ca1b7c15f85ee85071dfc61589bd182211e41cd803501c20a0a4dec77f18560e6c298852f07d63c145da8b03164200d424880df05070a0c1fa493380be3c323bfc39b05c2300c2e2853b0a5e10f4574808500621dfc29181a1126627c45908b0303a230445f2844f05863bac21549338a5e1dfc29181a1087a2ba401882e1180602141cd853107ea1f143b4875f01620b0c5f281d116422b8c0828c1101ba11aa3bfc43d15d200c41708c03073615cc2e286cf0efe1bcc61d87fb07ea1efc79482bb0bdd1fee24a847d12662c823bfc6cf00620b846018085073615cc2e285e50a761c643888be50df20b0c58385ef1822207c4128ed70f8610ac22783f48ec709cc37acfc916b1147e78787c087370e6c574843f186d0e6e61b82e118060e6c28f8583087630ac0188b071822137c23c86f5160e30441f787bb09b21f6c82c839917691bd62978a51073614ec388871f183e12fc52a86b106de294c46c831b1461147e61b8c3b0a3e30ac37a8b03182211f43b18b590af200bc1f9802f0af22c0c608861b0a5e1f143e0878d103a08cc32382bd0d9e2b7c5f247639606304430d82e1180602142978585006215dc23e83f30f8a1f043af881d0c8e1b3c29181a120220a74058475b8a5e2944388871f183e1aa425f8a548deb30ec590802d0eb6304451380e1092a00b429781050efe06845f286f50a451d6e24a85310a5e11ac06e8a270211147e61d82e11806021461b851f173a00c43b187fb164206c4058875b0eca278a3fdc0310ec60b846018c3b010a14bc2bb848f07e61f143af80b1036a2f941668b031822137c4dc4763853a30ec298852f0ec626f460880f108e2155480887fa937b0b8460184df1876123c2978a53062623623b1c76316411fee15a8b588ec7124c0d887fb1df22ed43e28b4b0ed2304407081048a3f0b846018c3b0a3e)))) (q (q (ReplayFast.packedGroup 6 0x1f0440e87c50ebe16fc2a184e7082e1bec32086dd0be61d0c54f8aa3153a2ad43718387059a005414c47438ada09dc2db45f38a5e17ca37dc56d07e61f143c687530d021bec09f8171154209dc03946fb8cfa1a0425b852f0df629ac2d787428df714942979077112224c4064820d0b5e14f403987fd14ea1d12371c11303420ad405844e78846105c119842308f2152401880530ada0fcc3dd87db09ce3eba2f9c4d914a9139e2e685c5096e014c34084e702e22f4459e84551715139e029867d0d0219e433b854909be118c06e83b9014a17cc59c8a7b167a2a54273826b06ee0cfc59845f383e207dc7a881db1592110a273c5c90a4a172c40887e50f2a137c042852f08ba118c005812901ce1294273853d093e291a273c1ad01ae441c05544e189ce1394773445b880e1072211c71f03121c44354823300a615b401885f307e61f143df878d1e52108c22d86810cfe2ffc5e384e10dc62aac135804d1556014c2b680d921e11b8e3718b5104be1d0a371c03b1db62bbc14e90ff184513862988b7b080e1d8a23dc53116f6101c5f9442380a6108c2c985910a29108e0298c27006215b42f983f30f763b5c604847b0f7a205c3e287531d9e1c7c38886a90a6214bc22d868717aa1b8c270855d0df60fac78283f71776087c3c0842317121d8e20e875b82da3e52211c3f70a5e1d0421184bf09861084497816d08391bee76180530a2a2fec786840d008e2ae413587728dc7309c298852f1832137c52884bf149117ce2478483184d14562988b89080e2fea22dc45b1812309c2418b030a5e306426f8a5489c314c42978aea88f714c429785490c320bfc5758c1888b700c42b687190e2214bc24783f30f82207422d8a5514b6140c282864114c2257c30c861d0c361bec1d7818b1759116e247856d0a6214bc07884710c321912119c189006230cc02980a50886116c5818c0f0c3611242b58c01010a14bc23e83f30f761f143c687810b9a11ec5cc845516aa08cc15a89b884670a74119447b9606303c2988515084228fa22dc219043a2d545cc84558b0a0b2480844498a62164c2c8843596fe101c5fa4189814a014c58384350892021423d8c0f0ada00c422184e108b611cc60e8417155a0fc43dd87c51dae1e340c4842b08a611543c0852b0b2214245fa41898b0616fc2e68b9903122d5413b822f053a0af42fd86f117c1116e0528053086a112423d8443006215b4042852f07e61eec50584e10b06014c2b68b07181e14c428a8879147e21dc21086e301d2116c5d987810c5a162c32b85f30ac91b8e3ed8b07181e1c4438f852b08c214243128bf51766013c02b8eb120b22ab45bf8417067e1ac228ac4590a5614245fa8499009e307420b8aac8a1314c42038b7f081a013455644e1843208745aa8189173111ee2248085014a110c23d850908f22c1c371856d006214542704509810a2c1c26f85090dc615b437ac03109c302c43af903888f702942218449010a2c1c27084df0ada00c41f987c50ebe1b8c05881a1036a142c5ee86f108f51b8e14e90130de9138605284430892021458386e30ada00c41f987bb0f8a3b5c3af842b0b9a13845c980b103121bd615a8b4c8dc714bc5208a51014a110c2c185e50892021431d81f103ee14942b6803107e61eec3e287c11dae1f6c3af87f905fe0ee42a485cb08c6038c07384e112b6146405581db0d9e1cb4064820d072e1b8c32b884f0c5a2a040f344e18a5e29440528443034206d437a851108f60a743789013056a2d02224cb0717fa30042b6803108f20fcc3dd87db0eb630142c1844907322eac31686570de21d8c0da8bd8889330045838bfd08f23014018856d07e61eec29884e309c21dac5258a4310fa115c22c80cd08922ffc2048bef0b220fec3c0852b0c02020c2e7c44b0fae173a224ca430a62292c5428525093612645f78449081a1f6446d8aa701ae1dea3b5cc010a0614145088763814a07c40fb85f90de2404c0ed8bd916920af449f475b814a3fda37ac52f0a2a29444dc85110bf2295a28ac52f0a1e144c4e085f914dd10de2868a1c886b2c1c05281f103ee14bc58e8b1103ae2c5426f83f9086a11e44ad443596222c745838b1509be14bc05388d90a5e143c47443f989be14bc1fc89b91282143c4e043f989be0fe459285690b8a0bfc76b881f1e210fe621a81b516120b4c57a856f07f110d6297895b12c614342fc896487f300bc166879b15f908ce2b7802f04650ee626f83988507205c2d8418b81de0cca0c4c2c92025051631683b882570ac484f903b07e903163df8f290f821fe406285170a2a080c36b849e818b082c75f849e811720f440740898a622bea029c12b160e3044297805313e211e45908c2b01122f943798ade811302245ac857b006e022c4198c36811702245ac857b006e04ac5838c1100a611e461589f1164211045748b23215902260958b071822014c2398c1f0a620a0c09f84db0d462f3423c8c2b13e22c8438c871103e207dc8098043053a046408b80ef0342073c0e88bb507222ba45f283e1011230dc1648b9d06fe27ca044c0310ae60fc43cc87c5173a1d7c493875b0161014e095808900a600d401b86f5164102262b385730af630dc5ac8ad517ca3e1c57481f103ee060c59081d5035e251a043c0d91185014e0958b0718220a0c09f853107e6) (q (ReplayFast.packedGroup 6 0xaec297854d0b7e0fa403f801f016206847a843c780620ac427184a30b8e0ac404180310ad214942978f2d09420fc436b86d30cb61eec3e287bf0f9e1d7c7948379050a427c86985eb078e142c28880c70c1a291c7fc86048947128c61944e3856200c458184e1181e186c2504459924e014c22c867f172a3074270c48f0efa3cac7a344a38b8e19dc2b48f2d09421b3c30c8f3e88b3014c4938fc908b112862e3821d0ad20fc43dd87bf0f023ca42d485ea88b315a45d2803107e20ac42e387bf1e523c42213c0530ada00c4029801104520fc43de88170f8a1d7c5928b5d008611544938ba10a5e11642db8677084e30fc2c390130caa0a742af909f07d2068400f811a884f19dc2138681184602ac5e844598f762c0c60a89271742087422a852f1f9230fc30d847d0f0216fc1f4801b003e1f143af87bb0fb63b3c0218edb04760a742a8909f1e1a06845fc811309ce1264611816f02e22ad413f8bd088ab14c42c98591025110a60b6811887ff1f143af90d2845300442188011124e08a405282dd00a603543c38f290f161f0c3ae82b5005e15bc21783ff185e2e8486980d9156a105c611848307e50ffe29786151e2217b44e289c30b8e140c5cc41a78b8e3c42008c053002215bc0178f1b01ab00bc2b782b51e2500460188010814f14c429781a68023029c581805301aa0ffc0088c150c3610a461184750cfe15ac7d744299606305402984170a6214bc55a827d01b2228c452844f1141109e298867f1ebe2d942c98128802310ec008442387e640ec05843ff8022029c06a843b16ba3f2461f43f981b240fa06ac0a70022014c06a8b0307f2108c30a83fe88472d347e48c1887ff179405285310a5e0ffc5b082bb024e0b8c4dd89bf089e270a1ffc5c5010a15a429782bb1e220ee440f88251dae1d7421580b10342148c36783f30ad214c4227845311061d241fdc5930b223f2428a43f996923f2460440d580a615a400880a716060aec1fc8bfd01aa2d2430d861508fa26ec1f9887f0f761efc3c08f290b8e17b45c786db058a2f621fcc0530ad20ee4029856907e10ee62e28085067314bc3e287bf0ebe0ce2141c2830f790ce679480b10bde06b60d0873e834f2374475844f11c906262b7878e82532fe42038b84824f0744297885081cb164c2c880d79662101c5a240a780222c4401880530ada0fc43df8f2908762c942e290f280230294029853103e207dc292818900222c745888a7903ae2ca4042856b0062123c1f987bb0f8a1ef47618ed70ea61d7c40b81a7096e08cc19c842b0a9617242e580a7161a101c2088af91522013406b826b0a563d7c0398249024e19e4340867d0be60552053cb29163a123c2b5803107e61eec76b8085014a07c40fb81d7096e0ce421585cb0b92152c2a4842704663b3c22380a701ca1004027841715210396247856b00620fcc3dd83fb01ca14aa053cb29163a123c05281f103ee075c297895b07f2029c46c40e58252123c2b5803107e61f043fc881d14f214c4292852f162a0fac7828b0101ca06b432e8644835b128c3f387e30ef6203c0d685330a2d0ce6119848f0ad600c41f987c1103a1eec7678a790a62149429784df09ca2c541f58f051602087c30e8b6f0cf219f43c085c9084220443f283390942128c02a83fe867314c4522850512ad08ce29885930b222be42038b0c834f2ca458e848f00a61c4438f852f16321aa433f8a5514b614144af40e381c61a0433f8bc681c7309c3438bd4815705c47bd401184660624052805308462c0c2b68031002202ac5fe8c0908f2186c1f987bb01aa1e0410c821d16922e3c22a844281ab14c42c9859116ea101c5f740ab8062014c2b68b030a62149404281a7150e3064055848f100e03543dd87c50f7a3b3c7618ed70ea61d7c40b842b0852035c272827d01c62fc42038b770b26013419c824720f216dc2da865f0bfe048c33e84e081c71644027844501c610020d3c03108f20bfc78183f281572c0c07340118466062421180531606150c0088bfd183202142e285c90b96305405580e7882e2aa2055cb0301b202aa071c5b700e619e433e90c920e102ae24780d5006215b41f987c50ebe035c3de8817150e149405581b5034e2f745648b4d04ee1d0c87886790cfa012c77340d5806215b41f987c50ebe012406a90f1015a09dc14e84f7169900462a482330312108c01880530ada149423c83f30f761f1476787db0ebe0ee45428c090dc62a9c0088463001e002c07180e708b2180406b845d01aa43c40568277053a13dc5a4445da08a112a06bc031035a035c055445987421172008ca85006215b423c83f30f7a205c3dd8ec31d9e150c29885250d72138c00883a117de101c5ba804d04d60ce412390790b6e43c42da865f0bfe048c33e80d501ae3b9a008c6b9006215b423c83f30f761f6c76787c50a961bec22c8011019a020c2e746fb89ce11762048bee802314c422c845d00222fbc026840716e9173e05285ce8dc7105c21145cf8c02110c2f285ce8be71dc438444e78a92150c3e9445d88b20fec29543b984660624211803100a615b423c83f30b8a17341dc8c3f174a11545b0845d082e2ae222ec7c50f1a00c487443b98a9208cc21184790062014c2b683f30f761f6c26f846301ce117409480dd00163b5c0428427077217342e287bd102e) (ReplayFast.packedGroup 6 0x1cc102804b00921d3425240e58a621a8c26d40478b22164c07280470197125423f84550a29011e07280350b22164c0a4847b0286152c2c7853f0a8a151c2c585310a4a0cec28a86a307e61eec3e287db0ed2172c2038f0d0822011c2f985ad16ce2d2c11980e108c611847c8810b0a56061c09284a5028e2814065874c8b97039401a853f028616442c9814908f60cec28a86a307e61eec3cf85450b162dcc2c685ad175218b4198801d04a916b623d853101be1c4c7c8458d866e0cfc5d480df06490cee07280350b22164c0a4847b0286163c2c6853f0a8a3ebc33e85ad067610245b9433b806a0fcc3e0881d0c8e3ebc1a9854b0a62149420385cb101e1e943208ba906760cfc4ba4641806a0fcc3dd879f01be0c948358f908b9714bc35a897e8a9714c4541840714fd03962c88593029211ec0a1853f0a8a169c053830501ca2c0c27280370466145423e8faf07e616b47f641498b22164c0a48515096e152a2d5cb7300ba0dd20a4c5910b26052422acb07046511263ad8304829305240a185910b2614fc2a2858b0a8614bc2d386410892196c05382b301ca115401b8ff1141a282c2e585ab0a061efc79485e68cb714fc2a2865a8c8312dc320865b81c200d47c883f30f761f6c23084c1141919062988011060a145c0e78869022e3aac0b6801d1ea905262c88593029214545838473046505262c885930b4e11d424686050465050e2c88593028611ec320823308e6164c2c885a90b4e052405380e504ea050c23d86870e3e1c4435889928c83169c0a4860596060c122e7cba9080e2d9a0a4c1fd03e2050c07f817d0b22164c23d85a9029e1c7c2d387110d621a1c49a8531125a12e449241438b2616442d4853f0c0a2d2c0a185f3029208cc070847f108108ce2988b77080e2fc20a4c5a70b9e0c120a1c6050b22173c11985930b522d2c2c8841117e211fc01a80e1150612dc2c7853f0a8a151c29283f31f221eec3e2814902861f6c3b4846308c2042c25281870fce1dec0668a048c1b09d411846058b2616442d485cf046618345b981fd0e3e0d342c58f770b2616442d485cf046617cc0a586050c1a1c4438f85a71ef61aac4868591160e11fc5f8460d8b2614fc2c585310a5e101c786841116ce2a6400e80df02963e4423f846b16ed18160fe871f069a16442c9858b14ce10447bb8b728be714c455284071531173e2c985910b52169c07f80a701ca09d401b853f04621e2c3e185cb8a7e0fc22e4c6ab09b5152e31d85910b261c4438f85a70a9516a62988bbf080e2daa2a5c6a9170e11ea299c277218d145e2988acc8a17097c13b8a9881cb14c407244e78b06437a272c6a30155138e29884e189c2419c48944e1897e132c48742b3802210fc15944a1806e424a182c011157a0c1421f8b24878f0cfc19743398a5e025c1f44305814e2bd402982298ade00dc1f887c50f1a09c415b822e814f08a421e822900222af47e48af100a6029c56b8591078e0acc576856916062b7438885310e3e0c140e890430d522b8433f849908ea293a182caed15e2128457f8b0315ba1c6438885310a5e2b4c37c8f71158e249c56c85c505721d244438885089e2202053c3c705662bb45818add00a61c8c0ff87110a6207c4297840706722bc409383e305ee185451980a7060a277c4ed844f13c10ce62988407158615a45818add15fe11f419c882f0942190433b867f01562b82250c52f0d9e1b6c29181d115a50ce62c9821b0ad21e0419c85c5158e249c56c442782de3dea1e3cacf05662bb402987110e3e09ec30a8fc90d562bc4340899e867308742b490c484531c6438882290672250c19c822900221c440f883c709c23f3c1f184271f921282270cae515da1b647e48af08947030408b44a1987e30cc36f8bec88b300740608eaa884f116436c86dd15da109c5f4445995ca30bc36d8be1084f0b440e683c0883f0cc41ca43c7867208a4008805309ee107c1e38c2f0c2a289220fc72303fe1c440f8852f14e2185457682d1058e0f8c38089dd14750f1e1e3861515da10cc5818398878f29cc2808a5e8733301426f8c1486732c741148b2507322ca436c87190e221bdc19c8b2500a618544e588f3061626821ccc011157a2d4c19ccb1d04522c940088abd00a61c8c38c81ff0e2207c416882c716121bf438083e30dbe185451e89e7060a23ca114c0111f0e0aca008c011086200440298427073208a44938afd0ad200c419c4229873200444938afd084e2c7411484e1165108a61cc8b1d084e08a41cc8af50b0e00444938afd0b8e0ac402982330ad200c42508f2d0c32426a1ccc427045200444938053078e2cd42178b550b8e0ac40418569006213845b08b03169a11e47a38f410f761f143df837d0fb61d7c7948b3f016217bc59c850b07310f1e2138011085e0f1a19cc3f10b8e0ac4041803106710fee81b8f5e878f014c2b48927078e0fec5cc8b03172611e47a387c1103a116430d841e88b3249c7e48ba4883f1b6432043fb80a62c0c20f83fb0ad2116425086191f92306423c86251e822eec1be818a87f70fec02944a18062171c158821d10161e043a487590f76427c2898f4688b33f24619441f8b8e08742b484e10892303c23e861b1efe3d1a1e3c05308b23f242b48927083e00c41f887c50f7e1d7c79483c717322e943408b8b02e2))) (q (q (ReplayFast.packedGroup 6 0xac01b8a9516aa05bc0e78116801b15b4023852f018a052476782410f020034200844f10d50906298852f08a2114c50941498f760fc2062c56d0b7e171419c8b4921ba08c433b90d1084e2a9a046c04703fa1c7c2d3814916f6023400880a7060a2b0c5988b03043215bc5bb80c5048213945b5834f04ea3ac45b3862506760acc1188b850f0615ac3c0424188fa2e22062c14916f6169c0468305014e2cc45818b770ade0b845c480c50c3604fc19d82411f5d0b860a48b7b0b4e023418280a7166215bc2728b6b04ea0cec7f740c582922dec2d3808d060a029c598856f00922e240628b6b04ea1a0486e40c582e22432046c0c5171203942d3833b0ada0fcc3e28769077205245bd81fd0e2207c438f852f1f22042c09f81a1011a3dec5bf86a30a461bcc5b5834f07c206ae84a89ec811b03140468b88818b03942d3833b0ada0fcc3e0881d088a2ddc1dc814916f6186c7c88645027e0902046c0e50092169c19d856d07e61efc79487c50ebe1da43dd87db1dae11145bb83b914fe149417082ff16ea137c22f84630a9218842158425011a10fc5c280c5020a06ac24f86130dae179a17fc0e5088a2ddc2d3833b0ada0fcc3dd8ed70fb61f143af843305c313fc1dc852f158606c4170858305fe2dd449385d516c60fa484f8015053a0aa47608b3085ff137c4e682fe85c32b0c5c28443124e0b845b144458a620ee4072814916f6169c2b6833b160e3dd45c486191f5e3e4433b8712884304147ac8685030e081c3a287fd07ad0ee6298852f01c2037c5bb8af316cd0cee01a8037014e2cc20a4c56d02922dd402485310a5e0cec561843d16fe120c1f687c1103a0ee45bb849909be29221dcc5310a5e169c1f58f0516062c1c5b383b906090cee2b680490b4e05245ba8a7f008e14c4292852f002200b41f880e50f761f0476787db103a0cec5bb83eb1e0a2c1c5b383b9a17e2e2219dc0e10932292c5248a3f0802118427584e9088e111402a861f11ae293410687331dcd052621781488313153c23041498b4e10cc561801116fe249c5b180e50ada00d41f984330f8a2b0c3af81b10546427a08ac71103e2017419f837506e6157419783e3067e1c940ff853e81cb06240a4804906762c1c019856f0a62122c23f8c0b1552039413b85890d461e2c26d875102290cee0c48b07029200cc2b7848b08fe302c1028bc3046709d484942058a621a8c0bb84da83130524019856f01fe14c429784951f122e241f58f0508d63dd45dd80dd003a157430c8189064a0cdc12a41899e321e820a4c149031212545b0418981fe14c429784951f1211ac3218f74829311fc0248b07169a15b401a848b1816052484680e5978603fc5548a6701c905265838491181e122c6058587006a14bc35181290ca608ec11c855f0dde0054020829d182a0fa45858bfd07720fc2094c5870e3503967bd827f029619dc7b640d797962ab401390d881971c44298871f14ce1722024c56d0091012e2d3841c8093169c02580d7014e032c02485a7029210740a485f3100e1ef440b80470a62039426d867704fa3d7a072c5a70096035c053833b21d901262d3804b01ae029c0a485f3008e069411980490a2a161c072820500263c342ae88070f761f143de8769102e04a40c48654840b012c06b8049211614520c4c1490be6011c33b86a31ebe09fc2d44129867617cc01380ff0a9607f429881f10a4a14bc23d817b029a2474490891b123e21840828457093603343c08187040e1084300845c81cb069423f82328093069411985a70096035c0538481034a08cc0a485f304fa0f9c10285a70096035c053833b029217cc013854b0a4a039433b867f0cf211ec7bd813f100e1eec3e287db0ed21d4c2308463020a061c02440e5808e16dc0a485f310321f0c40340d78a62035a025c1490be6011c2d3856f04ee012c11980e50a2a06240948449002210fc28b44498c3600a419d848104622da43c4813f029a207423d8645048319dc7bd4189805215bc54682b710361e340c441298a6204a2072c0e5029217cc13b844912f50396025823308fe05242f98277067642ec2d4824101ca05242f98277067600a45bc4241829217cc13b833b005215bc23d814d16d1012e0258b070a29012e298852f07d63c14025858d092a05242f98277218e1e2440e8029067609043c288170f061e7c30e856f0a96011c29286450c8e430433e867920d6188c3d2880f0c2216d22c6c5a70c0915ae2df85c506722dd22a3c0ef023511262d380110a2e0c142988b03046611242038479087a2fd2224c5a7060a2c0c11980110a2e11e421e8b7e8677038406f8449046618dc02540e5827e03920a4c40d082e11ec0a48b450ade169c138833b060a0acc5818bf904660adc2399084867710340a4833b168914fe1c382f4889314c429780dd01c211c411942058a6214bc30d861d04663c140254149829215447ea41498e221c7c2d38933040a012c0a485a90a7e2d1484684490a2914fe102804b029216a413a908e894b038423b8c3488ab1204322420592662dcc02e81fd0e3e0c84102834d04a9112634086ab144508164998b731eee08142248b45211a14542b58b730c3a16343d087c31ded1126102833b8ade105c23d848b04e23fc2102cb730b4e11220a4c9330b55050e00e8330809714c42e7404980ee) (ReplayFast.packedGroup 6 0x2ffa066c0890b4e012c1828b03014e00442b68049019a2b2c56e8ac1163618940748499006e3f32066c0890b4e012c1828b03001a012415980a70ada02341fb8047083a10cc0668219006e0fc43dd87bd102e1d6c06b827517862f045d38bd10b8a42f206bc0470a623d7c7cd80d6819b2ce45a68b5d1692087c24c862501d211cc2e28188818b126457b40898b4e012c182800d0092029c008808d07ee03bc758833f083a00ec04480cd21f60312066c56d008e2b045678b1b006e09d434380c987f60fca062c049001a169c0258011014e0acc182808d1d620cfc58180890ada011c2988433018a2cf45e18bd1178200dc24c84730b8a0fcc3dd87c11d9e3b5c3f584011eb2133400486850856137c2758bcb036e073c4ac40c58092169c006804b014e0c14581808d1d620cfc044871f0e221ac42988687018a2d3424c8473149d0316343856d008e00dc80740898ada2d445e380370465012e025808901ca15b400680c51f522eba062c08901ca00342b68b4b0aea302a02ac36902f9012e00680ff03fa07c4062817d160e02340728035009215b41f987c50ed20224064804b211a1ef440b87c10fd61eec3ed8ecf008e14c429280d705fe12640708f5907fa1004266845f08c2256443a80cd0cee01543128505022a2a0421040d7808e14c47af80d5931a12fc4c740c98342041406e80e101be03540458bac818b022402580e5009215b401a83f30f7a205c29880c901aa24744908499097e031206ac5310a5e18ac23840c9811203942b687b481132c1c02580e5001a15b401a83f30f7a205c04480c9008e16d4846827116a103260068089009604fc072856d006a0fcc3e2878d011a18546118f8316a210fc06a8ae08113012c07280490ada00d41f987bd102e02242618499018b2d9484682fe81130394024856d006a0fcc3de88170ada011c298808916ca16c418c88d68097003402483f70095022e316829e801b169c2b6800d018a022c06b80c904ea039c5a08ac1002200b40d780e501c23eca073c27f0ada169c05380e5006a038407340c981ae022c062800d0ada169c06480a701ca00d4070814901cf0fcc3e28769211a2a8c0a08a8e8193035c062800d0ada169c0738011082e2b04064803721b5039e2b680e5006a03841f987c50ed21e34118820481af022c00680e701ae0cec20b80c8867715b42d3802b0292004486d8ac0829300ac024856d01ca43d486c40c98ada169c5478a95002200b406440d781ce022c1a980c5001a01242b680470b4e029c84680e5006a03841f987c50f7a1da43a9881721b216dc54786771e6e2df406b40e784f6022e2d380e709ca0c1407280350ada0fcc3e28769018a0384351833b011605241bd813f020a02340068f370e4607fc29782710742161c8458ad50472004c00a82c50e02094c2ad900c8293023404580e70d460cec1dc827104fa05221dcc72303fe161c845823900260b141d987011e7e157412943a1958206c45aa433b818a169c07384e5060a038407286a303e21c441f1856d21da0dea102cac102822d02073c08b01ce2cf4846827d1541039e138808b801a15b42d3808b006e039c567801101ca0fcc0a3c7c50f1a0352073c08b006e15b42d384e5060a03260728fee81170034024856d0b4e022c56080a7211a039401a8a8f07e61f143de8753102e039a045c5a7002203940458b3d019242345504141835e042a064c0470ada169c008802d07e61ef440b85b70cee03fc0358a671ef5022e02480470ada169c008802d01ca0fcc3de88170b6e16d439787c50ea61eec3ed8ecf018a038425b863b0a4a022c53d8205152a013c1d090e3080243c42fe8141028e127483080c91076210c3bd880d09da1884231408b8092011c2b685a7002200b407283f30f7a205c2db85b50f8a1d4c3dd80c501c212dc31d908d01ce29d419d872f0a6214944c5898d0bfa1274045906086771f6c31084630d72219c3c040e7808e16dc33b90e3027e3dea062c00d009215b458384b70c76011c2d38add002200b407283f30f761f143de8ecf0ea61e3440b80c501ce16dc2da872f01aa2d348468aa9009e438c200907120c21f8441d40e7960e039c17fc2711699039e846827d155103162d38011005a01242b680e507e61f143c68753018a09d413f8b4d211a2aa2062c02d21b22aa4118908d16990036024800d018a00d40728b0701ce15b41f987bd102e011c546843f182903162b685310b4e029c1828b0309ca2d345e1803704ea08c486e90d10cee2aa40b784da801b01242d3800d05c2031418282b309ca2d745e8827505fd0316170800d018a10fc1388b5c818b00d42b680e507e61ef440b87c50f1a1da43dd87db008e16dc33b80c50ada00d407283f30f8a1e341188b5c818b10e4070810b04622d242208b55018a137c8588f3885ff15b429885a7060a0acc5ae8037046243743c586770ea2136c09f816f21c62ad2170c5870483010411d400d8b4e0034272830501c2169c2728305006a15b407283f30f8a1da435185310e260422062cb5503662d02006c00d04f609f41388aa1211a2cf2006c56d008e169c00680a701ca00d41f990d70f790036024800d0ada3fc4062802b0293105c54a40c58ada011c1f987c50f7a1d4c40b85b70cee3dec20b813f21c62a52006c0490b4e039423c8305001a)) (q (ReplayFast.packedGroup 6 0x2156507885193f20c6c46145d38afa156c2e98f090b7901c602786150ad209f4038484987ce2122427c26104f6380a210c027084113ae2b984ea901715ec40546d78cea1b5a33ec5a50cf9117609b845c90970ebc69047e18fc23d52424c59d0ac9211e398853890873cac1f6484184c209ec707483f807a1d2241dc16304011bbe6b9848b08e635ea276c6ef14b1097e12f84ec8fef1fdc3df44a18af61282419ce9b08fe362a324c577006a125432447498b0a3b023a1c7490e8609dc12e8e148ddf1bbc49184b912551bbe26386ee897b12f44cb48318b8a171c70f482592d225ac47c905d12dd1cd610381010e691d2663f8c6b04be32f2324c64907e11d0e6e9826b1b3119e63a187490cf120862bb8dda9037357423e8d529023038423f8f90901f11f4765480b8ae615b46ec459f8b3e094a404c02b1d951fee24a847f1cc91fe63fc8c5508fa31723fcc49508fe32d23fac61b0c8d1fce75b81808cbb3b54015865c8fe300d424a8eca8f9718dc3e5430b8056111c42b90e885470a8c18547e79a060b046de47e581ea11aa08ac10102291f8e0a68d4c85530aa46e547e187ce10721c9c28903220eac1c947df88ae20241c247dd83e607e40518eb68fb3015c12446dd824a1b7483047d78ed2206a3e9c3b30fa51b8641486e08fa717e479747d1904217a23e5c0fb08dd08b62bd822c860f1f2c18388b48f97429418d830913a10c1e4658307117d1b9e28886e68f6f18b419847b19cd6185473440c38ae6030a1f5c01f066504ee1f5813a8f4315cc2d5479b8c5a3cfa049c093012208023ccc013002a034a3c7c4d520951e2623f88068f0f03c408941558202144c39684c702a91cd6263850f0e691e0e106861e8eff24dc080897a8efb0104770477ba0d234023bcc26f18f9182e2ae855f0c151dde718907082730d341a5813904a51afe1118227069506e6623842682ab080c29c88010ffe1db435f81b902a91b9642486e48b2f165c2de453787060e7c0c2877682a7143c08085371f86054a3b9c4731af11c0e6c086151afd0fae1f583e709591a3e263820b02023f1451b468b9cd209c46d845fd9a66096469145cb8b9617f209dc13b0965172e13882591c1d109e34787030d150c2e2e5830a831306242134771832611ba3b5c63d0dc91d8e28d84fa8eb3026414b474d8c7a25ea373d0310dcd1d26138825919011d163968ff48e8709f4131826f1b350a8e67a82a28d971b2c05847359f8a14da392c0d920351c6e09e83508e1309bc6914707929e0404507430b861625b21ebc77907ad1bee1b586aa8ad71ccc2b541e38e66078a2e7c5cf05f51bde396850d0a71078e0918ff4836f078c0db43c58e6a1edc1e242f98e6614d214ac2f905291bbe2608a4c80e301c484c46e38cbe0d7c34646dd8ede056236bc13d069d198e01b8230845b08b43c587c30cc50bee2ca8a2c83c303dc17d415b8f3a1e14117415782b607840ab41b983c606e2189c3130b931724185c30b1365172618685c88627260c18989668da712544f442fd85fa15d235cc27b04c2366a35aca23111e0d7c45d4689944627bc1af89148c43019412a46138c2632741328c748c2709f41318df88c1b09e41308c5e85471884151458d81263c8a2c4c60d0c250c464818991098e266a17ec5890b190be617c831105fa0c344b9467d80d2094a33ccc5f04ca31b232eceef00ed0d0603283408cb71c5c391870f0e3a17c442a464398d2098c6cb46419a46185469246239b9a18546e742a39b420a8c67145d58baa31ba310c2bb054a336a185c30b1195187e32f83388c27232c185898285f70e2419942f985f6234c17c88b68c2305246c5460d861a0c4e189889c8c0b132c4e246018cbe048c77345fd9b9a09946cb45f380ba016c1a845d98e62082c265853c8bab098c6cf45cf8f261f2c3a04341868209522e5c9670b930c6445645ad8f9e114a038cf6b00e1030e02785aa8167007c06140af84fa320a001c0b3000602ba2d5c02b00e216a67778ed48b1f38641318cc48b1b27fc18788ca8b130c4418689788aeb26cc4d5831b115915be01a84950c3a3b2a2b5c1251fe90c9e30e80df064d158e55b83f08ac305b47e0454f81be02220a1c33f02860dd22a5c04d0f761f143de8ec30ea6205c3b9453f861216d2274d03709d1149684090408a2f12fc8324515844e40821fec66d07f913e601a8ab289db15b47f844eb80620fc219cc72b067113a62b48a8c899b15ec842449fa10e212a025c4bf009512762b68fb48937164c557447180620fca22fc5731dbd1096158842488bb19b483f4383873e0e0a22bc2072009114e10e87f2878b1cd41e2445181fe029a046c08d170511261dd83c103220e52223c56d1da911162bd849112a5109e383826d04f631b2212c0830b8e0a12210c48b07e510162bb83f287fb158c2b0813b0042101425943f781da046a1dcc56d006e18321d0c67520990cee10990748673131434442ff85120672159c19309f108ce2ec83e884331474237420580c608020c4c2790e0d052624784951b0905062c98246822b131c2878d7c812b025414c40e78e6e1aa206bc73b107d033610983e081131874192404b8e62082c8119070801b003402385a70ada012c00880a7060a0acc5818089019a2b845a88c2318162ebc10c80370c4a3e842df85c50672) (ReplayFast.packedGroup 6 0x1f62432cd8308fe3a5a377c4b70ddd217e42f8871063221924b2c21506d204c44b2834c9357030417148698d6e21a24d0c60308ad267e68880d91981266e73f84791d0d2666749847d1d3d265e599885b01ee3b8a4c8c36b07bd0f961b5866b069a07ac1f2498b86da40b24c4c21120b525fe865844292e70eac7d848dd8d7205dc2e543d7840e14141eb48698a22081c7d146b990d21ae446e490392e60964481497399da09c466c44039302260c47d905f126d0f9e1f3840321ee12c24b8c4cb02460d7c831496f861225c2475c8eb07c524c645f8930916f160c45b493193fe24c4465496d92f625ae18c88c2917f25ac45f831912f125ae18b8969863622724b2c70d0f99256e262895a92c71c1c48a49618e6e1ac2243c4871a3d256e47e84cb1325255e07d8ef092a707b4387870092871ac439b8656928318ac237493f8e3a1c3c35849358c9619342b2490787623d8240dc73b1035181630289069267285c50f84c1122924c618a8982925f0844439817c925b201417b492b898a12e44cc49298de621e2492c2c513690a961528d8109123632152c48b092a3a8a0a0c2a50281248e2b683ec82830b9c2e3814100120a12490c3b3200510a6078803b08511f1e3e3826504e236723e3cdd904b2385a15cc2b90f8d247e6f4867f1bc512c633484b0923b247413882591c0d24766e282651b29246e2bb90e48b6f157c2db490384ca338247cc1f905ed23ae0f682f691cb00d41f8446787ce100c09b84b108ce159246ec8691b1e09946da486984e221a241acdb50cfe36e2143c37f106a0a1a2a0c031010602b43aa875f0f9e1f14142854107e1175e01a84911f6513be13d826d1b99130e2618a22859f061c27740958bae0b3c04a479786ba27aa3c8c1310c411c6e7c781068ceb19d438d43fb87f6111a279c4f30f9516de146884c8b67164c54942bb9ed616da122c2650c2a0aec2c9856904860b9c3cb8791102e1e7412285b306b24352038c02500e1236e172842491af09547b480610e011fde31584f308dd1fbe33587f683770abc2f78ec71e8506160c2839f03750f8639d83e089df081c2828f1f0fde13ba469c5530abe195a45dc8bb11560c6c4c448bb862e0c6446a48b78c56195a238c48f08e114ae15e89e884870b9c21240898f3e086c30e80df0f0214ac1218088914715ec23844879146124c2438dd09147375c2468dca8d871b0c79748918766220a410c5510aba195a40dc36b0cd61ac23fdc7fb103504e62ad855f066604e2312c74d130d03a607486248ee740ec00147498ae615b42bb8ea88b9b15b4410453f9cc211fc6aa45098ab6154c2de4435a03e0752058c02d035e02c21fcc3d513fd0ade076803b07ee04640e08166848f091c6c0847f1d29091e2458772811f023c15b8b5507f2029c45b847f11a630ca047c3f900a615b415b8b55014e00d41f887bf1e521f143af87bb048e2ab421a8c010a7e2b942e68b99011e14222e6c2b716aa0b1c4da453f87f2014c2b682b716aa029c01a83f10f761f143af87bf1e5210d4600803d014a02142848b9908860b243a44509856e2d541fc80a7006a224402980470ada08742e6852b0f0214244518bf51866015c08644358f9e0adc5aa83f9014e00d4029856d124e10cc21888bb17322b94617842521a60c248854247886a0fe4029856d056e2d54053803507e21ef440b87bb1d86011c46b810d04d6091c29f85aa91af30cc45187c1103a0adc5aa83f9014e2244029856d0a623e443228a7d027e19dc26d8c1c9177249c219843117322b941588c2e87f30adc5aa8fd1155a00ac46e8c2f07f20fbc3e288bb053a23921fcc8dd185e236c60082b716aa3e1c572808507f215dc6198b07181e11cc46b48bb856e2d547c38ae51fa22ab43af80d911750fe615b8b551f0e2b947e88aad0056239414e83f891cb0adc08e8b5491bb236c15b8b550b02179411d80410885236e15b8b551fa22ab40158927086610c45cc8ae5185e020c2b982b107f1235e20a8c1c91a72c1c607407181b201c215bc57b006e0adc85648bb815a434c0428b99124e300245bc49508fa2c745818c0e915b40f476a44358a6201340278434856f0adc15a8ae4914b11f42388fab0fe90ade21f82b7185d224607080df1121228e30e861b11232ecc5a58c0e910f221c6a5847d1a8d221e24a847f1c892216288820712511b260f587cc8c1319a4256419b87a2182439341978336065a04bc039012d14b6108817a87c30dbc10a83e0832f065c01045278a4e14b450346c58d8a1b242b24097812e0082312c62506492186290886091071ce41ef48818b8a10aa43fc593009a1eec7808ec320a517a636d85710bd10f167ea85511fc1083e10783c490fb0f3c335872687370824036839a8ce319c425947a78af21e9a319c63d144518be319862f0e4d12d633687270c6612d218fc2c50239056e0ad831e90f7166c12a46278c52189c39348798b0e195a43bcbc7178a0802333c6670cca15923fbc36d1fc51af62dc85bb0d79039e2f69017000501de32580e680eb19a4259400180ee000403a451989263be43fb85188b43168439348759e8a075a439c111021e0f440678201031e3fea435d0810042033c02e82f690d309641368df890cf04c40bc4861876e17e437f485781820772086c00d00a5041e0868005020d))))) (q (q (q (ReplayFast.packedGroup 6 0x2147e9447b841e014c02384e9100d116e2b680470a62038423f8f91100e04fc3de84db102e19dc7af842180da230a046c9fd15aa3e1c0ec808f03e207dc0ea85850a5e148c2fc823880e301c40ec843b011d01c610780530ada07f40f889fd02f619440388a0b07e240dc046407180a607f4388871f160e2d2c354837714460d44271823f15562b84611807108f5023610785310842116c046442193fa282c0fe81f102f6083c053872309c61084555472380a6011c1328f5e8ca3076421e808e841f160411d8013002e04744fe81d9011e1c8c0ff8a4305ee2914524820f0de61e6c328420f949210540fe81f10e3e05ec10789c706ed180e3018794841f0d4c0fe81f102f6083c1d8837a94931a843538a4914970ec44984a4986a614c4297846b041d291e7658ab8841f0e5c0ec808f0a5e1bbc2918a0d0766083c4fc4a458e2207c41f181ff0e46290c17b8306948707c40ff85810476004c39187111fba1c0418f83e312611e062b480470f02207c8514a418a6214bc54f8af315511ace31688788843014c13584208b431acc2a540c98cee032215dc053096e256c02381fd0a6207c4182817b0b42138415d454b8052013412e807289f315b427c44e583b2023c5838053014e0c14008810d169a13945608b51039e045c239813f02da2a541879078884315b4023854b0842201c23f8c0a8ca3076404781fd03e20c8c0bd81d9011e07f438f86f30d4219441bb855d1fbd26760099046925724ac4ce40e381c6288a51fc57d04ba3e645b54a1d9df21eec3cf80df0c3a153c2bb8ef9166e1f041af90e6941700d40158a90918f07fc0fe81f103ee231a4fecf5d08a127ee13784a08e3700d438d49c796960d423a0c4990e81256630d861d12b22d324afc5310a5e2edc5798c1492bb191c2a48ed292b32d2c59c48c790ee2aac0a58b188a1714c44f986a10a0a2c140a88a908a0b05340a78aa0873325744ac84bf12bd0c3e11f850b04d62a520ecc30f08f20e6458381d90922120c58a8c0b09ca045c5e1816f15521054249c053021a1d8c22343b580222b721ccc30f08f20e6458183b50926271a1dac49116510e662478c18861f07642978a0d141614144a341d98a5e28fc0ec850d11d907660ec830f073228841da89fc8733232418d8a1e861f28fc2978501118e0e64187850103b214bc50e83b513f528fe51f839903b229044fc83b51421290618788c2947f28342978a3d8a06282a51dc1fd03e21a7c7bd841b02f12866298852f01ba03842358c18938f123c59449b180f200824d7c6190c3618747ba8bac91db141c50c439991da07641cc83b713610e661cc89af0a0e23b451049af947a23b61cc81d90a5e14342808a1d076e26ba1ccc52f14160e6450881d9076e26b21ccc5031419076651d81d907321434280852f14390e6651d81d90732140c50843998a5e282a0ecca3b03b223b451e85071419076651d84ff03e207dc0ec8b0303b603045ee8a3d086610fc1cc86df138e297415f848f169a404c60c4a3d8a5e2862476c5310a5e29a4537844f14b9236646c850d11d928ee27f81f103ee076c38c8711087e1bf24adc04d009e0122358c36d0cd61fbc358859b1fc2094c0bf8eaf10b120ee00a801b013a01f40b9883a920b00e4819482f905e256c4c984c7120920be480899d0992263a28fc03507dd0a1e30e85710db6171c323882f0f9e1e7c14344af8aee123c36c851f07e912b62568137095d0efe1df8ec9216928de4ff817a840b15fc32b406780ce081251ac5bb0b7215920ebca3103ad19b61088f8503a912b625683a10cda0cc24a2c71d0e1e1aaa497c59b044615fc34c8ee90c4e177c2b244858b0e121459945a1804e25122cec59d0b41217e42f892e926b217c49a4a3390be41222dbc85f0b6d025e42f80968d8b217c362419790be065a21ac85f086921ae42f886a9463217c80f46bd90be1af2333c85f0ccd21ce42f88728cc3217c33047f390be1fca3eec85f0fb9149642f8524945f217c7fd4a2d90be3d6a28ac85f0a29289e42f9034908b217c422484d90be2132509c85f1e29077e42f81de940f217c76e4a0590be3ae24ffc85f1d6d008642f80208acb217c2b249f389c2288a4c8c6d90bd90a8e17582dd054521fe40e87651e79044e1d581128dcf081c3734153898e054a3b1c26710fd0ca60ca83288c031cec4c845cd8d821d8a238c57708e114a62bd85cc80ef199403b40cf90be217406740518a5201421e4c3c90c011b9e39686e682a7080c0a942a185422b9a28bc7310a2d179e2b985e690df084c80e48638e1e409242ec86f10c621724f8c2f10e1e07b43e648638632218a364c34b06921c34364484786de194a105c20b098e14f23cac2070a22211a29bc203070614443d785370f2a053c29c432986520e524f1c6930d361c9a06acf9b01a92786248847f1cc5219638e870f0d511bbe6b986ef10c9277e335834e8a731cb429c45a9805616a24eec56d093a16447bf46e18dc21ffa4edc25505ed274610881d503e605f23f4c7e907dd273617182dd074e0a6a4e5c66b0d5927162208dce8cc715ec33147a38aee187407487a3106e2e6a4e1c66b069527062ab8a22937f36ec1378ca4937b1cec1ef47798ae63b52321c64304b21de22d4c5a900e526ee38a870b0d5926e61d883e090e3137c85a47d98b2a) (q (ReplayFast.packedGroup 6 0x19e4ba8a2306b225e2006c00d00cd08760068904841f00344974201801a16720ffc00d107507f600689e283ef00344c441f1801a217a0cdc00d0335076600682b6835b00343f241a5801a12d20c3c00d10e5024e0068092830300343174167801a189a0acc00d0ba50536006887c828f00341fb410d801a059a07ac00d0c6103b6006905a81c7003407a40cb801a289a056c00d1e4102ae00685a2814f003424f408f801a3c22043c00d1425014e0068a0680a300340764049801a1c9a023c00d040100ce495899280531cac3b54011802200a44c784c1131900a626384bc802323f447f84b912010016007800501590036014800d0092106402980331816004423f8047021a097c8468b50808f011c613401183b2023c008843d15c1011e23e856d093a1f143e08769103a011a019c00d0052012420c8053151201ac298852f089a2c1c5818b4b184e2c645d78035092a1274019861d0f761f143e087f10f3e1da440e868100a2153c3a3905d0246080c531877702b1012620b800c808f125401a81d9011e14bc77981ad0fe900ce5838b4b184e246c5d74029801a10640ec808f087a00cc29d849900520c140088b16805300cc29d8499010e011c0538053093a1f0440e804901562d8433f80288157051c24e40a780a62c1c086825f1699021e02980330a76126400680a7091612743e28769211a029c245803500a612dc388871f0d522e1c60c8b4b1776037c261810880932b745838b4b15e242fc565403383b2023c0198049087a2b5a024c40d001900ce019800d081a014c02480a5008e097c5a28053096e0034388871f211a1aa45c38bfa80e301747ee4047819611cc2458b07076900ce20c800d8066003413684a1006700341a9807103fa07c454a8033030208745a84033843e01c454a800d04fe011c2d383fb09261a045b0400d8ca201c40198ac1152a003404380ab0cee1a9c351801116c2256424a8808815701c4019800d010e087c0558af50a621c4c0714033801a053420a8032829b061c3288a8f029a228c3e2878d056a28a20c3c651151e00340438a91002205c43538f7a829b125423f8ab9160e2aa2071c56d10222d345838b4b16c2246c59c40338616014a006c00d155601c44fd8b50801b021c0068033157205340388a950cee1a840298187008e00dc861403380e22a540fe853103e2038c548817b091a00cc27084ed034a187430d8a40834b01c454a85790f4e191441b878d061a08c2071c63b16062aa430d847501c601c454a8037148d038e5818aa908ea038a0c3c07100a60c3c086400d810e00340a6ca23029a038a0bcc18707ad05362988127898a12ec50a40e38a62032650684bf141102362aa85bc801b19dc00686a101920234065c48b09122ca42398b03183103260388b6112b2032457a8b03169a11d440440c980e200a64ac87f0801b19dc03881fd0e2207c438f80530d52011c0068b07061e00a45a684e501fe05340bd80c8805300a4861408d84de3fca043c1f103fa023407f817900e22cf40ff853103ee14bc071850510ee021c51d8bd51ef619dc0d2408781fe014c04380ca81c715ec4088bc3160e2d2c5ea891b174d02360388b3d154200a40ff81fd0a6207c40fb8b05011a21dc07184db027e049c5ea820f081e2efc134826f21c509a601487530d5e1f143c28f170cc628fc5e8420f80a604342d08532824f2c0c5e1847d1fe609dc10f40e3960a2c0c5e180290cee038c34f8bd50c36203a071c02900a6011c13b90c2811b07640478b03178601c459e81fd0e2214c40f8871f096e06044f986ad024e2ef423981d9011e27a429582bf159e11045e8407193fa038c20a81f103fa01c40bc808d0e2214c438f86ad13e6309c58c88c7092a2432071c08d00e21c4438f80530d56032c07141a58fe2186430d8469178502360d2808d00a601c40ff81fd03e207dc134818110ee083c7e4850a84d3023410fc41500a506960468053082a0694583807103fa07c40c08c0b043e3f24463421f8a6214bc4868911089e243a0d2c07103fa07c425b8181034a08760a8820f8a62243448984b9121d06967e48b07155201c40fe81f1096e060404680530a162a44064c4771219023603885a7014e1144043c1f103fa05e40068047160e14c401a856d011a2a84554808704d211fc06484da811b15b401a81f103fa05e402385a70a62256c13582bb011a136c33b8f5f10321d443e18073100e052c23f8bc2811b07fc0fe81f103ee21dc60587630f11021e01a8aa115522aac24d87d7094901c604680711f9e010484587110e321be404340e5858e08da043c1d9011e14bc29180c1046d01c60468071041e029c0298087156a2a3c0d28aa7124e0c8c54e8ab9043a0ac42e380e50c361e020d2c56d006a0764047852f0b8a0394070847f09f21f143b4810b034206bc2918aa30d9e1bcc4528ab881cb2aa45208b071696069410f8ab9135e2a9424a89dc810f083c0538035011a01c4029895b01ca2bb4043845b180a257c042821f01be3f4c2234087811a03945768071041e029c1918c3f092a021a072c0e503b210bc04743238a5e422c09480150abe0fa2072c071041e029c02989fd03b2023c0f881f708b603945838323021a2b740ea8bdd04d606bc49b40e5841e014c4ad80a7006a11ec0728b0b092a086c6048a19088e) (ReplayFast.packedGroup 6 0x21d40aa83191302131c47d4155919e22544648155111d0c4640585890622258c3e383f10f7a1efc40b8f290bd6150c2d885fc916324cc260831900211306464888f09822312439c2dd10e60b8a025c37b0096423432988b10f4e0c4a258c8a3096122c62fc83128f4f0ecc171404b882e10341bb83a108321f0c035804b0dbb3f542aa8f6f08d71bbc43a404b93e60d4c2c488750dde1134235804b0f4e10ec28d851d0e06228c36e405180a204620f1c90d141a27b40f18a0e8d5f1edc31680f781ee03cc357832e915f125c7b748ad92d6283a22dc3cb07b20e9c22d48a5936a3e0c42f803d1f7a0b1428548a388c60c644b1487d8b1221f2446c7c509d52216350887690fb09b41164877811a40ba41dc6270e57195c305c60b02cd113e1e5844f065a0cc441d8312896335fc1388d1e88cb0ec4437444188ca12c20a6c4410466053236ec98711f6288c4be89370e561d3436e46e7930e1b9c49b487592da283a1b2c27104590d8e1b188fb12f20d94511487385120ef2435c73b0675217e4218983109b25bc44e484390860c0418c89d49087232c18188b490773fa430547778eee0cca29dc5df0bb614ea308c35d121106967eb81a4829318440a484911d4d0ac615884ee906b13bc26489e9106920de38e87f49033125450e4811808e0ba44ef40e78dbe06d4073480f8f0a04ea404cd7f092a3a823f8c3190fe11ac601886b08c0b1c5438586a88563181418c85af111a22c415888ae8be71f0c3c2807d10d61c742f9408d8aba0232403c4791d2d1fd63c287c310d60c1a3f8c31711a11f5e01e87d7060d1a2e85b8dca89df13bc34547e38fc60c0c18c88b88fcb3a841328e128fc723cc18089e68dbb080c36e47d79f063ef23e1c0171ef91e9e85b84868c0b18144e4471f8b8a1c7a141c56d05060fca3cbc59107d91e5649e89b7073e26a21e7c1eb03a90c3e1e7830e886b217421a41878422061a28fc4910a3d1e4e8408a328b6f154c2db412b806204aa3bec5892145197642e884c863b162418e43eb858e1df214cc72f0cb908fe1c38555058a154c1f58298815708fc05543e787ce01d23c4c02b1159185e397861682b716240ad45d1842221d20acc5d102b11e1600a8ee48ca3120c3284783833a2bca328c4890ca11e06239848b1aa51afe4e9830111851a761a686bf14090d2634e822306911dde16e838705c51dbe653827d1d0d198635f86608ed737dc1318c98883f03dc0234199803e066420f472182661c8482547639be6099472b47218e4206921b9c86506e51d461378dd28e9708b46d846e7873e1b9a3a3c73918c2098c6c7473984b209bc1368c748e4f32dc1378dca8e4732641378db08dfb1c5c37e427784ee1c8c6de827319511c8e13a827f18c509de72b8dab04ee325a38fc573108617aa12bcdb11cd209dc64c40ab84ae02aa38cd06f12711c4e33f83ec8e2311b437746fb993639bc13b8db28df30cc422446e38a1e143449d41a5834a19c42b243ed8ada0a0c1f646b1806a331a1b1c36314450aa671582a91a150d8e1b3836312151abe1e6804687d31544500409f813e065c1f440e99f2603a2355cdcd04fe31a2033c06714460d8c3cb469d8af20d32346c5791fd51a1e511889d08cf0ed44c3421d80723b943dc821c88bb125459b43fd87fa119c22e466f8e5e1a3232ec7310e5629ca328c48b1b0d191638e870f0d5918c62c08f3a8c5f255c78545e38e2a178a313c6670d51178e2f18578843b00e42c6821c84d31cec134404b8096288a06ac01f01a500ce06a80328bf70f44179870100c2173a2eec06104a912fe00d84be8ba71cdc0a644f99db608e400984f88b9f02ac12a44ad8e9612b22dfc491092a375a25fc013097d168e24a8d0c8a072364280850311c1168649a894484030f441008eb480030364000459d88fe125468440e381c63dba2c2ccd708fa33422bcc6730cde15921c5c85d07a20a441c589ff008d158e70985cf1d1913ee0cb84fa8a771a5434e80488a63347c2488dca81fb03f406744e981b2337a025c915142e012c50f449384fa124a272c4e902a21392297c09901a51416282852f1d161a0c741452f8d021a1c742452b842207520b5c16102d6011a285c3dd07be07b480545059cb2395c33f8e5489f3154412a44ed891e3a2a259c4b30bf513a6629814f194913960a58d6289c7325c3f18e5489c31cdc37c44c385f6433c3c944bf803a21aa25ec7150e161aaa25ac27104de32a2259c667010d127e39c88ea893700dc1388591092715b42b1447b82e6058c04941ff82e6058c0234175813207fa0b2c16502ea011a23bca31008d11a6077802088c7230c44781011129116e0cf804681470b34051431b919e0c6c50144518a9216fc23184dd07d1026e04f809b0219113e07a8330888317741f441bb8b8e06ea213c85b1fb22bca207c0e3004106560cc819500410fee0a582790cb90fde012909c87af19dc31984c50a1a3a7a1dac98112f61e0c4ba4323879e04c4023431b86362892187c36d0cd6136439b89610d5a16e42dd8935010e181c358430d870e216a014c51300510c2e0328061008d0c1607d8637053d0aee1638b52856f051c0de8046856b12cc03a90068563132c39886e30ede25c204ec09d008d09a633586fa84bf16bc1b3842684631adc1cf8884843f084c0c883a903a9))) (q (q (ReplayFast.packedGroup 6 0xda41f08353041612dc20e8805024e0c241da867913b241f406443b5876a288a184c5f9061219e416482f30fc50c264d184c51329049e25b889d0cf2276483e812684173e9439483e10bf217940f1820d0a7a082c1f3820d02a60a74511842113de3fa430f830887cf083429e8a230c06054a105c20d0a7a17e42f28a2302a6180c51241e38c4a288a0a4c93104161cec1f181ed03d60cec30085030bf221741e585e506a6144c21d83e7096e1a8c26981e302a60524283827d11ea25344a7856b12910f9e21d85f50bee0a7420e86270c2220141f382f105921ad4008868a82a7054c42f4625913a232c301867082a73fa40a9420b8a0610ec42b85f906a6082a14cc6e30c49082e32985e51446144c14c86ab0a0e23d44a6894f128e082c26586028d571d344c04671912a1aac46445138a2619c23a3c0cf05e1140e49885030e760cec08b450393b210ec2fc8931053a1d1c3298a230ea228344c085030d691d463a686b50a061a323a6c97b113a261c3a6850d133d1d1e43781168e73099413e8c848d57081c29e45078ede310413e86aa8a07140c39c831914d6141c539473991e2141c47445038a061434280831914e11ad635a827d04e231aa35ac7510d69051e18c830113c9035642c814701aa046a397c7f901b21612396c02b006a313238cc0090f111c464b48978816b02d405d8211145e28da373c0d919c903f617881f503f203f2370c2f3060d1b7606787008843288c30184208d871e0c42d41c18392070402346758cea067477846b5a16e31b231ad04f0cb218d47f346ab9b0a19b60d78d0e8c2f19b430b468d947a2842338ca0d128e14442fc8a108cdb123c2418806886f140421b46258e32263a30bc999091211cc74c45138a26143c28685f912a1144e4a685130bf22882301c5af0c2d0cc632c8331025a05ea0cec19d0f950c264e98a0f0612230a210ca1f129e28944fb886d0c0506760ce885a83c7078c486842112f50bfe3e582ff10b503de07b83308c4716bc50746118bf217dc2fa883a8bd7253c512839f13ed134626885ea8ab715442ad855d03161a32306c27304fe374a2e5c5cb0cd91826419849508fa35da2f9c625144516162ce85848bcf2354288889686b3288c4fc835913d9178e01a802b18a500360068047013200822e5c0bb016a27fc7b9409d81320272059c017016502f64b38a2306ba269a05bc0bd016e27fa2d1ceff19f915e624786d9097514ee7b787fa8a731cb4370853889fb13f406c850b98ae125465d44fd8b46334a25dc4bb07e9139e2e38aba89a33cac1f844c988fa328a25dcf2b0bcd0d564e18354824f237c09388e3097623ba263c981130e24dc3ef8976817f02fc02244b980823cd21aac3552121049e26284b911cd03265118127019112fe51184c50992244a0cfc01d033d12c609983a10ce20952216c1ed1f7d107e43d83608193032451142b18e460ac413c872286c31d1c39c860c869f15e41a7425784ae1aac13a83608807166c46b419f8036067c18543cf8af20d2a1cdc7e909a10e26015806e86f715b42b98e7286e300ac01a8c5086c309cc65c435586c2242c1aa890886c30d841ad89ea862316ec18841399fba007409c4351900a188403a43118d321a44043816704090ac61368c68819b1cec066421799b206bc68b41ef8aa23dda0f0c4d300e9060635481811469072e2398d76832f07cc1e74155832e13f2092c72f0735012e20c804a80ef16244d6404b882e0c4c025803900fa055403b873b067626740aa804b007201f402f805b00ea1f0c092908d0db90496025803900fa01dc18981550e760cec02f843f0562016c03a806b0396172c09241cb8022131c499407782aa01dc49f804b00721fd203bc313009600e403e80c1133a012c219843f087a0c4c0608155056201dc1f587d680ef085c025803900fa017c02d807500b21f0c3c280a503de011c1b8866b06a2109c03b82db071a2ccc0cf8605085901de1c481e100ee0ef20e1c1cb0386011a158c04b00723aca10ec71d0bc5029e51180a7144625d41af88fa82ab012c01c807d126205541bb821d00b20174158850b10bd08761e58785009608747b0905482ab1034189804b00721f0c03e8155062203044ce8417087a10fc1d0837b08061c4443a44038ca61b0c599437b809600e42f9885e8623012c01c807d00b2017418982b1859607ee178885e82ab0dec0aa415b806a3eca079c0f3083d0556025803900fa017402d8837069d012e7e0804a82a725dc3738980814f0d9c308404b8832105c02581531e9e24fc498881b0e761f3405381ed05ee217a0a9c04b082e1064206806b126222940a9865311220c4a0a9c93102aa0e844f984ef0626241c092c87512fa260447d8937024a054a0aac93102aa241c511815b0d6a1a2418c898111f641744ba415b944621d42c4815b09de20d4262891282ab162441282b11199012e02584170832055401e908d00fa219425f885e82ab055402589310e76105c20c835300d60c4c19d84b102b7100c43a41559162012c33b8353082e10643c2885d081a16241d086690c1201d41b8813b03d607ec39d8023007a0f8c35483970c56139c405831306760b741d383b30a760a6c32b82e50aa23ddc0aa85cb02b642dc311415b87a6258c0ad8d1e82ab055418844c791461f1c30a85fc82ab) (ReplayFast.packedGroup 6 0x39440138f5d1c9e027c64a831f80560ba2013c09f192a39442338e39004e33e423d8e4f023a0c7c14e8e1d010603641c44027813e32546a580271ca218c41748e4e88cf119c0208f351c9e11ee728809f192a352c01382e888cf352c04f8c951ca233e416181af0ae63b543e2875f01b2000a17dc57309a10ba630a85690b12119c2a184d083af11ec3c2409f813e3f44727409f809601e40bb8e4b0ac2352c0b981630b1200f47288221177215a430a81d71be20f147ea8553091600d424e8abf0f7e38f479482e9013e011a174c58905d2442c70e41d7881a38ec30a85691772099484c88150f9e3b3c76181410e820bec70e8e4505ca075a2acc7390b1d14fe185887a89b700d40188cd683bf01240fe902b03bd02860508442835b06b410884da86c721741b143b781920b8a069c3b70a7e03044308fc901a514fe2fc80c10ab114f60b7804a89c3021437a41878d4641620aec15d030d050e2aa855102850d8e35e84e086ab0d541b145358c8a165a289c0370d61127e38786fc845f0ecc24f41b98c7a06e437b402f805e08ba166c6df0bdd034e29081dc80b3016406940af815e0b32210c42104fa099463b450787620b8a281c5df052d13ee2c489b289bf185465e44ad89be0efa1dac69f10ed08167d382050d32182a1d0c7810a7d0e664a18556871315cc3c443298c1209f43fc42f58b8e0ad216ccd3308fe382a034c22300d2008216bc9e11aad09d613a86fa859b330c1318e16856b15c456d424f871200ac87a420199aa344c48d8cf683eb0b0c67041f183e2374c12c8e1483e309c41328d9881c7038c13e826518fd078e1d084ac82f30dbc17e415384020bda0a4c1770095051e08b8044822b0c4c064c5f901921064498885d019215f40bc85f50cce10ec205814900ea054c16b82d3053a0ec406b873b10561ab40f588b7056a045c0f18011028e04520f1c117056206966ba887482f303242be807502a60b3416983b505b20bd41834149882a03262fc80750192054c0a4804b09b224fc06b807b00f20b5c16684310dc221743ee8557127e3d3c06b81791042094a0bcc1f10dba0ef419481f4819305e40a4840d082e054c025807b00f201d416b82cd10ba17d42fb843108761f7406481f1060d032602582cd05ae21743ee873d077a0f340d282d3019105e60a4840d082e054c025807b00f201d416b82cd05a60e5c2f283b1074e08543e6870d0f1e078c02582150f9a1c3c385872910ba1ae4218843b0fba13ec0be80ff049e149407886530c2e230c27783190732294c0bc8a58849f3f842ad824e85eb17940a983b100ea0e5c44883a703c505260a98a4b02910a6614c8980829317e4498807502a60b4c0c4814883eb0f3417a825503ea07b40fc855d072a19640be4209926a199c0cd40db8412036a210cca904c6380a0a9c42102a601d4220d07b126110de138827d1899108603a89bd126109d63068cbd04ea31aa157c421086e23b4510414184ca0502143c2af050d0ea61d49014826f04dc22044e990ba16da176c5db05d911a61138468856f00fc15b4493909e1d8a233c02b092504564508893114e045444544218d1a2832207c3df12a60f720a9c15306250ff651881da82a7012c03a85f70bf2179449883df07ba1c3c0f6815305921c0442f41539ec20b640a942ed85da1d621f4c0cf145a1c021f3d05704961c7433043e380f210d21ebc07b13610ed67cc808d0cb90dd6025818885b306247cc8360853f10341d040f381e60cb20ecc2eb1fb9049e00b829f0aba0dd203ac12712621c7403a81d9009605dc1b7878f15de1c3c19d843b0191075e0ba852f081d049e03a841700ea17dc7ea82d903b210fc21d85f510ba17e41da817300f201ec0eb893101ae0f5c093872101910f5e06b807510ba01e403d817303ae07641f1870d0f1e032614e851301921a2a1dac04b00e90b662b0807483f70a2c3a341d9881a01d20acc1d903a9049e1ed873c81c732f41318e1481470bc443182f280eb10fc0938415024e24c41e580e30d4a0dac03a82c905a63cd41f1801303da0bd40fd40759262038c06b81270d4a0f2c0ac86970d4201d421d89310676045c051865110e9028e289872680eb035c19d8117008a217451a857d053a0b6400883fd081610c403a81f303d607e405183e281c7049c49885f90afa29947838597011a16641f4843b076a0b241798f35002e1e6407183a11ede0f5a071c3e907960ddc10a8f8b01c60f5e30b8874876b0fa414e83d706d20e844f9864307690f5e1f4829d06ee3e2c1da80c90c850ed60198147115222ac45383d711410c2644b831912a90b660a3889c8417004c79a4149874e0e5c2f281e2824f24c409383b307620e9c1698397087617940a481e3926e26044c3886912ed052614e814882a720bc0a941498a261ad20a3c22d09d231a2093c43f126205247d2870f042a0da40938147041612dc0f1420b883a201421d85d11d5a076c4ec82f7031e0b620f1c931029217e47d2872906d20f842f2835303c6082c18c8a1f041a288c29e8603144a27bc30f8a0e8417119c51141e3913a23244618a23119e143429a86031195051e21d9014824f24c40a48fa50e1e0da409381e3096e107440288c9130219e416482f3028d078e7d2872907c217941a981e313020c6450f4127926205247d2870f042a)) (q (ReplayFast.packedGroup 6 0x56c36a86d10f761f0410181a30f3e20742a7832716de048c1c2865f0f5a1ebc3d587a503ce204c19e80810b82022214bc5c71e5217a214ac2c71c590a46161822483670a440d981b11a050a463368e86851f098c3d04233892a19442488e9e844b1b6c2b8895c843f08142a482b482fb162413e817c840b15c43238fab1e8d07de1bf81ba83bf316c6498327198907162b981c4827304e47b441cf8762116a006c225001906661e88810831b21741f440e78586039a0c1c51d018211920b1c22d19b9057642e821107f9041601683f10f8a1da437a800f0209027e04f8d8b0b12057462e814106ca349a0aec15d1b1a060c04fc41918ba27ec6938581013e090466b409f883231740b182791aba27ec69382631a6e027c17285811f3204742cd82210b1206340ae8d8d0ae62c9c06c83f10a821f1469f875f058a0bac0018d6b06c6023c0d081b50d8a148c6c34163883231742c4815d1b1a15cc0cc8cd701b2058a0ccc41918ba27ec69385810b1206340ae8d8d0ae60fc43df8f29104639b41688d3f1ad6171c166843d1b0d063601b802b1a4e050462e4183863e362a0bfc2c1099905760bf8d270b1208b40bf8d2704de09c40ae417f81923f6a0bec0d902f315b40b1c7190b55057662e84191b1505064da85890832362c2b6815d1b1a18540b184db05a20b1c6b58d3f0282442a0b1c4191b1605746c686150ada16241f884d10f7e171c2e28f291a7e35c42f682c51ad61b7c2178d8682bb10646c5856d0b120b2416982d51a7e35ac66b80830dea06d40ae4141903e1f3c7618ed902820b941e28d3682bb10ec6c3415983ba24f2097c717056608ca096c12d14da39c2096ca6d08fa398a086c061046d018e031841c81db3c0c3bc40d58ae616a2049cf990a120f3a030c4a3016e00fc0768f5d030615840b8815f02d2154415b809301aa2114030834301e23d2c3f040d581da024c05b816902be0adc0c1855102e215847ae82c705a219d475a841c812702dc076816902be0adc0c1855102e23d747e482c705a2177404980a306e60bca049c0ed02be00fc42e80b702d2024c22c8a2f01a903b61688440810f406424f808681971c3438a871d03bd02de1e883cb060d026e26c8066813300c4211407183c611b202dc21110ba14ac0c683d71e89016610884d900b2016c038841902f501c602c809909b201c40bc817e80e3106402dc21100b21364038817d00b60266108885d075625cc7c680bb13fd016e10884d900b2262c03885571e9e05f40fc809b02fe016c49f8099043e27441d788d3104202dc1c58294816f00544ed82968137064418e407186de0bf402c807102c60ba40fb4071813601c426c80590a5a04bc108898b016b214c33c409b89b2016404d852d025a3f941b782111316064427c8239046e40a42aa852b0c0a21941d786f905ee409a04dc52d025e084442e80b512e501c603889828133217405b407186de1c4202cc10f022201641b7815f03ee033c14a807109b201640c883ab0132212c1c886c70c0a21e44e789aa81330db40b68211066215540c180918182026a038c05902be07dc0388111021e033c1e68f3501220eac04c81cf013701d41714099879a01640af81f70222043c0678071012208447b2409181320bb4281808e80e301641b68111021e057c0fb80cf06de0e3c1d5829480b3044408784d903220f34108885d00b2032c00d828f021a057404d809101da1fbc7cf866b065601c41cc85570b06110a076c3cd03220a3c08680590422136408781110196024475683ab0752217404d801b02ba03b47b38159033208144dd4199879a21740cc84490aba157c2aa862d0c8a12cc221428f81da1364757838f07560c4a0acc5571e9e3d240cc40ed84220f340c884d9021e044414780cb90ba032c3f9405989b20744185838f00b2073c0e88111021e06441e6821110ba033c14881590fe501660e8838f0222084442e805901da27fc147c28f06250166216809900b10e3e0c88635071d0c2e088810f09b206441e682110fde3abc191830b019e14bc0388f4f1fcd0c76357839485d30eac8284217842e3642089c0ef0226413a150c73b06d6272a13fc27b04f232a2122c61b08a9082e1ba859b06c1009e21d82de800300046d480271c9e09c484741e98a861df2013c02708323252013c00113f636a2000c1e900020a7416982d1058a394467c8e1d0b8e009c64a802501b2434c3aa875f0f9e209c12184250efa37c4172809f1c9d009e0f4800105a639441628e1d0b8e0b4467c80271c6a3f4472782450efa37c440f83c50f9e236a000c001046e33e2000c11d0062009c71a8e4f136a325413f820b088e352c3e2814b0ea60002105c1e915920ba472841e98416009c71c82a10b120f741ef8f61110607a438583910f290a861058e39004e38d42c490fc8417082c67c82a10972393a150c0271c6a082c67c8f871ca2185415083dd137a0f7c83d81eb0e1a0d3434442a1841633e471c8f871ca2185401383f91c69082e1058c951fa2393c5778fd51ca2159c01882a107e21ef440b840d0c2a426471d42a19fa2393c013827b1c69082e01280271c6a082c1648e5101b215cc1748e4f1eba0fec6a5420b853a387401280d921a61d7c3e287570f3a38e40138e35088e393c13c83d505420c746f882e5013f082c7ee4027822a) (ReplayFast.packedGroup 6 0x1e417b908d1cbe39d404b84950f6902be05480611bf202bc20b8840815f1ae40868d33006a3e1c70b8df90b1212dc24584331c0e2afc18c8303211a0bdc70c85571bca1a0c16388b28153162413d8265015202bc05886b919ce038c0868dfb1a56185401a848b157e10cc6fa40b1820a099405482710162336430a843f1b3904160308265015209c40588cd90ac2345c0578589006a122c219891d157e04546ce40b180c215842068265015e02a4071908d016233c46778ce91992123433f86150b2200d414140b1816e038c030908d0ac20994057804b03ae3f3c07280b10b5e24c406b8a2281631d2401e84b7081a012c09f80b101ba041469a82a51f2104162c48105051e027c6978d290cfe1b6c2c885c70fa216c2082c03509162afc21984e71bc102c6025885d136102be05482650b12018402588dd01c602bc2b0908d02ee26d43f28ceb1c2234c416382d11df218546f18e01052e1efa057c0610096237407180a904ca09ec2c48ce71bf6043430a8d2b006a0bec2e380e51bb902a608a80af014a0994138827b00c21034025813f020a02a410b810b211a05dc7cb80b1035e027c69a8d2f091219fc30a8796816316247028b6d1bfe2dc414786150161042e6f981af1a550416057826504f60184025816d02de1ae483d8df71f9237f42ab867f130902a60828115015e0294132827b00c2012c054907b1bf6185403c82b3042210d2054c0b700c209ec1388265014a02bc08a81050216012c0bb89b505be05d402d80a911320c5c2d7830901ae226a085c5890096363c17181730215041608a80af014a099413880610b12012c09f803b007a345c10b88dd1016122c082410b87c624f2071caef00c102be08a839704ca09c413d8061081a1624025813f015e363c3e388dd1656364c59785610c2a345c058c02d0b2215a4275848b05f60fb43df83150b82170c342867f0cf63ca440686e50bd902be132827b00c216240578dfb0c2a02c44928ddc8163171c01882fa815f01848468265081a012c492856102ee02bc7ea8567009605dc2b0826501623e747db8140816300c404182650b120fcc3dd87c50f9e1d7c8698301063210941428e1b1c22150c38940af9bce34a46ef8de9123e18542c8849507d9018633c858900c200c40d381b5016209940718ad5015e18547a38abf0f76139c63c879f18e20b1427b902904723d8c6278559047e0df41938c7281c702c413281b5034e018401885890842042c05786151e8e2afc3df8c791e5217b436f80e2821719e4058827b05da184a058c1b5034e018433c8c8104c2184c0ef80b105da320a058c421006202942c48f470f8a1da43af821f0ab23f2462d8a390162003c085421f9e8e1efc79487c1103a162411241df8cf206d464081a700c22b540578f470f761f3c3cf824319120b1427b902904723b6c2a9823f002a29dc0ef41b5834e018401885890cf209e413e80d904c6184c10f8559205206d456a82c51c2e37941ff8f46836b09f413180d9036a34cc2c48421035e0ad470b87731e8d0ad603a9028843f09f4131867900c2069c06c82790c2606d46998589056a108410f82ed1c2d087e36d821e856b00c456a8e171e8e1eec3e2879f0ebe434c2788de51c0e0b147b1837d070e0c9c6f741b5806216244ec84f71c2e3d1c3e2875f21a6000c2788de51c0e0b1421081b501c710bc07141a78cf2069c13c827d04c6184c15a8d3300863f242ac848908fa383c1748e0a856b03fc24a848b05b215641858e0e834f19e40d38c8104c2184c15a8c5b092a122c23f855919720c2c65942b580863f242ac848908fa32e41748cb2834f19e413d82650c26069c62780431f921564244847d18fa0ba463d41a7892a122c23f855918fa0c2c63d40618cf2069c03082b504ca0bd462184950082422c2ac42b580c2069c33c8c490082422c2ac810d092a316a0d3c67900c20ad421081a705ea31240868c5a85eb19e41328c43021a313a15ac679056a09947e78c42856b19e47e78c48834f01842c48679034e31247c38041015e422c2ac80e50db60bd464441a780c2162433c856d04ca127462187bf1f0e3ca407280af034e31c2030c5890cf23d3413e82631f0e01047e78e031c2e3b6c84580e50ab2379436d85c700c20ad4699431583620412185c62b02510bb603a8fda85d305c454b4143828608ea147c28f05d2359c1768922851f0c2c667828f18a6105c6b18483087a3592176c30b199e0ba46b381151ad218542c482ed0ae61efc794910b01ca34ea185c2e91ace04546b48615051e314c176803d081a357c2c884171ac615cc27587bd102e16c4845867f013d0bb61768d1a85ef15cc4d2845285db0ba46b3828f18a604546b48615093610346af42e9851e1064629428f822a35a4147831f1acd0a3e4fd8d1b0b02162401581151ad215cc42e8ed50f761f143cf875f05d2333c06c83f7000a13c4869828f0012358469d8d2d0f4217842cd82790aca353430c8f35002621ec5158337064a350a174c9fb0972346a147c04d051d0b0e247809e804f10f401340698c5e01a20a5c14b0362041a160c0850d950ade06f810281571ba437580aa8567255418a88988483129c881420583c61b0a101cfe910bd079e12082de834724dc44a80a98632253a044c0d90151020624a80350c3a037c1028f4708ba)))) (q (q (ReplayFast.packedGroup 6 0x4546ad81a50ae6355c0bc8ccd006206341f887bf1e5206dc20c8581082a02a47cc8d55016204120dbcd570b1206346ac831f0c2a31444c8908d013d06966ad857302f2333401883f10f7a1efc40b8f29034a356430a81e90b69069620c840b18a2030c6a7418d831a31444fd8d18831b346408a840d0832356c6a7821f1ab105e66ab843f1ab60c4c2b9829d086603046a885c502f20fac1688d391a9a1b7c0dd81f7077e2464256837d1a8213741b88d53066a2bcc20b829e82f342dc68c417784fa05e2080c1010a1e06da0b7c4c5037102a60b78c5104c634aa029c0530162035c0bb86a7015221ac18940a98096410c054417780a60dac06b804b02ee0184402841c82ef0c4c06b873b0676045c0bb80d7009602c439d833b114609620bbc5bb10ba014c1b5887b1ed2004c00e8177146a0a340c6417780a61cec1b5887b003a113c7b48fe901ae0cec2dc83510d421a5c2dd80b1022a012c3a78177034a21ec4ce801d003617741a0885d00960f640e781df0d8a18e427a88a310ea121c1378c56834b0b6c4df82810bd60c6445e889511921f7c467417781ae04e649983190981014e058811501ae012c39d8f250f9a0f7c0c48361041621740f685bb0b920e9c12882b104e21a44029817705ba1c04516862b087a045c0d240538272014a138c73b10ba0a8435685351ed2100c146866684a3035c02580b1082a0622058c84301621cec08e833b1eba035c12882710d4e1a8402588a3013e21d47ce80e504c6315a145c0e509f909c63e683df03da0a2a128c0b1023a3fa406b804b1e6a004c7ae887b06d60f9442d8485115a1fe413c87fa8163035c025873b00c202c4128826909f2201419d841d09a6045c14b85510aaa095400e8270852f1cec030826909f20cec06b8117009608ec009801704aa1574138cf6f065221d2128c0d70096161c814823b1fd2004c24283e504aa214c3518891104102c639d825104d20f943008587029a02c212cc271189a096462740a9914610dc054416585e60b144754045808a059408b4291852211fc2458cae8523315c2398c5480ab08540988054815702ac410426d808621e4119811a845709b411541fb8b1207ea0f7cfd11faa07bc030428b858a0bc2143c77f11f5039e2d18cfd1cd6399c0738e54850b0b8c16e83ab03a225fa07ac0f50eed0a0e778830d1e15030e06c80c284f719343258a2d0ba509c613782631a2d053618983ad0de6265c378814d0b0e09c405082dc829b18b41d68333003e1bcc4cb832f0de219540a68271088505ae1168dca82cb05ac0b2804484e309c41d6831284e308cc316833301660ecc498414d8dda0532132c85d14590206293808084c3149c1e4424388d21a720a9c40702a508ce2c48f2701a615d20b9c651046605cc6be41b78e6606dc39a423f8b120fda044c589004a0222112c577080a3b2c3de85451da1087e30a849a82c71dec2058163043e03641168dad018636da10fc22d18c1086e4fc89f5073a284210bc21110ba3e3451b420f90ba033c14589ff008d07f60fe890c83ff137c65f41fd86ae27b20fdc0d91071075e08b828e816f02dc0eb41f1816e07fa065c0b70195014605b8050810f02dc04341ad816e06b20efc0b70a7d03ce05b80f2838302dc0e0400d816e00320e1c0b70621067e05b819e836b02dc0e14181816e06020b5c0b702d5059605b8164834f02dc2e74185816e07f20b3c0b702cd03d605b80f4815b02dc056408f816e023a029c0b700a5012605b8048808f02dc0234177816e0bac10741758a22081c22b8775030905ce24882c2813b02dc04e829a80b301641f082fc80b3035c42e817300b20c3c1e0417390ba0c3c1dd416f84f20984627410b802a042a0a0c0b7042211da085c01f03f5038e2c487230e9502c605b872a815f037c2eb40a98e12316a030c0b100c2012c05781770ac202a4071880901cb1224245809e81c702c403080af0ac202a40718d33013e17f45778d8901ca335427587bb0f821efc3e7881d1e52090c69e89250522359a072c0b701520184057856101c617f402581771afe10346b68aef1b1200f46998595043602c404f810b10ba075c7e780e51ace34f403c85c7050e00846a480fb1aee186c85c874081c702dc0718061009602bc0eb80390162042c42e813f00f21ed401040e380c202c4071810b8ace3f5429440e380c2038c025813f0f6a02dc030804b015e01e401e885d004205d43a386be81c700d41f787c50ebe01840258589027e240c18a81f10b1210bc21d891d0f8e2afc18c84f0816302bc030908d0096237405485610bfa122c071885102160184846804b022a1f1c46e843d0162120c0f8410b81c602bc030908d009604543e388dd0ac2162428982fb0b8a247421781f1020b120c42a40e3815e018402583131242211a058c58908661c7c48e40af80c21ae40548aef015e39cc1308e16815f1ae40308aef211a1d244da80af0152162402580b104c233b470c803107e21eec3e287bf0f9e1d7c79480e3058a3794212830121a5038e701907b117e0ae2058c6b900c22bbc8468749136a02bc0548589009637e467f8e7500620fc43dd87bf0f9e3ca41218e23058a124c83d86db057222ec22f86ff085e397a057c0610d7202a42c4804b10ba04fc7c3810d015e09846ac8e7306f600d40728e2305ce) (q (ReplayFast.packedGroup 6 0x246006811a810f050c009812680eb3de44244067801a172a02dc4cd18d501161d88045008e42340718066808f241c1b48353008e003410883b11f1a26e41e9829d034204fc42b90510a3a030421785211f62016c07984d5035a10543a48687144601d404385850c460802043c749010e0a3c04f803107e21bd43e280850f6635bc36d83a4810f00d406f81030eca1f04472407580ea161438d8cca80eb01d4443871a80eb13846a2404587620112033c00d042205ec10b80bb032d011e03a8906801b0c4c0648313008e00340434047808e003418980c900c70b6c0e682dc808f0034189810f02220844183820f037a06fc1db400d801a0c4c087811104223d7411d810d13b23f242a8855300c6241c023809102c204c43c881330aae01840198067000d011e1898111047615542a989d9021a00340878047013606fc0c780f905be0a6c3c9812f0885026e086821103b6043c08880630626241c02382c50e8e0c1a023c31300c6241c1198111047615542a985511f9227640868f5d001a043c108885d0f2221140238141037e063c07c805d05be1fcc14d80f5013a026c096409d8356086c72b8c9702fa33ea031c063013a2152031c2110222043c189800d021a276411d855302be02440b681710762018c0ae409d842204440878313001a04344ec823b0aa6057c04881710aaa3f2430b80f908de05a40c180cf060d02460e881c105be033c04e40639eba018c00d815f022208ec2a989d9021a05a40e0819320190036189810f022208440c883ab01ee05c40b6815f01223d7408689d90019024607b83130756024207bc0f70626241c18340f786260eac0c8810f022208440678393105a0c8c36380f6801b0b7c006841c82c718cc28683390e0a14e20acc737038504f609e87e6827302940ac40f580260f9a05ac5890455021e0608506808b03041db403f821a0a3a01dc56d010d00664988043007e0c4c00c80c9016a0da4283811680330c4c0648019062600fc02180b50076005c2ae86730eee0d2c1a6859b049a16940f981f9050a011420e4019862600fc02182dd05020b8c01d8019031203d41c38931120e224426340f5926202d4189890712ca045a00cc313007e010c16e828105c602d401d8017002a004c20a8283038a073c144801901ea24c4483889112ca131c09c82b081eb004c189803f00860b740ec828905c602d400b818b068a03d404687370e7621cc0df81c70331006620a8313007e010c16e8289016a00ec00c801706c2058c0eb8b33031615541a7853511f1075e62c86c906a9073e4e68306838b0b742af828d0eee094c4e18508816b004c01f803b008624c405a811506260b7414082e3074e22440e28907098d02d6189807512620c4c021803f0a0e02d41b78116816b073c021803b00260ddc0b880b500860c4c498803f0f4e0b8c1d382dd0502141c26341cf862624c4021803f0a0e045c4988313007e010c16e828105c60e9c3d38507098e24c40218313007e1e9c4238171002621ec2c4803b0c8621d424490b70ba9071620f81888387193410441bb8c3611d424c846082d3057c0b480468277045c11988d280d31b5c034813a83731a7c7e340ad8036004c3dc858d0159056607f84ff036205620dbc50513810656171831282ef22bc1cd413d857e07d202cc05901661eda09ac62d029a195a092c04305d103a6078862b04d9039e0b8811704660f0a071c233163d024e3408224810f16cc81b8f528107225446788bd0c6608c2035c07900f60652032c6530c66027a003c31300ca36c414e8007193208b420c84ee80cb001c64c8419019239ac3d8806519fa0b44219843d058e043472a88311cce02a436f8035092212ea032c0c91cd600c414e8f170f7e3ca403581c500ca39742178e6680d717940038c9908321ec2032c031053a3c5c17d87bf0b8e3ca471085ed058a1b7c72a400780d6001c0328f871cd50196035802b0b12001c0328e690ae60fc43df8f29062639b41688e211caa171c166843d1ccd01ae2c48db100d60ac4116400780d6038c2c480071cd603240414007800e020e032811d1cd1001e0328e69000e102c72d400780d617940418e21058a001c073806b0b4633f404980851df9001e0418e21058a013c03585a30bca088467e80651cd2001c04985730f423b54042876b062e1f1472e8f990b361d7c21789bd010e000c73387f10342179a041c06b0b4633f40418093871233f2032c065063e39aa032c06b00ca0c4c14e82d519fa168c0bb40658626169c0358257053a1d2a011c06510f604d409e81b901d2024c01185f10b4e023429d8a0f121a230c4bd8a09024a288a074c0650b3609541a281c281270194049813d10f5024e032887b026a06dc88185f103d615fc0118f990d3e0e8438787cd10a9008e2f880650b3609541a2813d044606ec011804301d2024c0e1c3e5126103a618985550ace0a7412a83371b9242dc6d78da301d20fc20ddc1b903f207ac02841b98b361e420dbc59b0446070c43b41a584ca1c0201bc0370e59067e3e48880831b1c1c0eb40f981f21dc20bcc19f04a9041606b804a8163135c7b740a9815202c421d8d5a816302a4058843d199902c60828d59015216242178d510b8a02c2082c031015210646288313053a3c5c3e2875f01b210bc2788d50816300c430a82fa8153) (ReplayFast.packedGroup 6 0x6ea066c577018232a477c87c1103a1f143b487bb1d8600d424080e10c36117443f84a5048a04fc741835f1f06380c3ec84111ced030606080ad01b23be43e2875f019a162400140cd827e068423140c181c2117205dc4a11b79024602180ef01220ab201fc43f1d1215cc21e8e8701763a2c27680a11e5600fa05dc589087a3a1c05b828f057611146de40b78b1204346de822d10fa12d42b08e56816303045a940ad9a06043414785771df21efc79480a18b1210f4219843f1d0e39e487f8e88807f096c77c803f1b7900a635b8028812f0064121409581ca142a045c01103c220ba044c281098d01f600c846880f3148c217815480eb27dc35d8a1a80e7241c83d811680df04542dd831300de01c60f382da80df0a04189811500de0d8c42f886b1fd2014c263406f910a26f2013c117004d01964f882f280bf045c04d405d8762033202cc4dd014100e62c489a0804f17cc143809e800f1b3c0324001806a1da43c68107056e125424580270002001c01c8089211a369201cc417000f1da40838035056e009c081800b08fe122c3a980071c7e323420a80cf04fa390a003c769020e00d408180dd092a0adc01380010f1a122c3a9807908fe002c01c800700ba0ed402c862b00ba440c10c84d511ee0c64444405d991e36941378662800f440c315803500ba323c003805f1c9209f4039405f8b3601f41a886a11e15001e6478deb01ea392481786a1000e099c039405d9282440c269858701c500e601a8e471922390431580730072369c09482791c6500e6299854b1c9a02546f64027806a1da408180dd0016041c23f80790f661e343a980ff004e008401c805d00be01bc367814d011601c4056809700e902b60a6862d0b0e0b8432a81dd016101c673e807120522ccc14e837d0745025e1828275012b1a7c03ec57f1f3101d6331807318d501be316847f03721acc1e1827500b1017e02e80390042009c31680350ed2040c06e800b020e11fc03c878d0ea6017c0dc86b300e9017e02e80390042009c01a876902060374005810708fe01e43c6875300be01bc2bf80758e860162037c233006a1da408180dd004e01bc01c40719962347416b82730cc501be0c382270f6e032c7f188f480bf18b41138587025208e43db80cb1fc6034c47a405d8072009c3168227006a1da408180dd00ba161c35982390caa1edc11d86e901a6061413d801311ea167c3f7405d8072009c1da87530f1a1da4083847f006a040c00580dd004e008401c87b700ba016419f818880bb1d4c3c68769020e11fc01a810300160374013802100720ed403080598cc602ea01cc021004e00d43b4810301ba003c083847f09161e343af80ff00720a4402c8dc70cc609cc12e80070116382202cd02905c20a748048d0680730084013862d044e00d43b4810301ba003c083848b00f21e343af80ff1282017401c80590b0e1acc09a865500e21edc77a80750ba500e631680392052161c359892905fe195403887b7046619f43f788f480bb250426e848b01fe0b8402c87f7011231a46e180ed1389016665b85310cc609cc12e8007060a3832010c027044e00d43b4810301ba002c0078107091601e43c6875f01fe423402c894100de00842988a29053a017402f8e81166602b404b8fd880bf0afc1538e9d1c56025421c8fd880bb342c15482bd028a3a02010d08d004200e62c48a292012337a010d1030072008402e807d081a12c2010d10301ee00e43fb894109ba4234316822701f2370c6cb8dcd0b2603f4079805f00421edc05b86d681fb125c33484ab0c9e36fc6e7819f080103e6881866300c203de20981e281e700e4825880e80df03cc02cc027211a00d43b4810301ba041c23f848b00f21e3407f8059082e371a02cc059082e18b474989d7048d016651482bf0556016473d81451c4d016651482ab057e3b1414e841b029201bc0a28e2900b233ca037ce53077239fa02cc0391e6e02b40e9805900f9009e3b481070f1a009c07b84170f1a1da40838027006a040c00584950ea616245148c6f0b7e01bc637843d0dcd03de24584951ba202262c48a28804f00d43b48103001e041c3af80ff004e0224377840d00e1022607f848b092a32ec044831281eb09ac03940898dde022407b8d0c804f00d43b48103001e041c23f849500f21d7c20b80f5196a009c044859c804f11fc24a8e99046e0b1c168802681eb105c01a87690206003c08380790ebe03d411b80f7858e0b440ce40f58626125414e80f52012345416482d3033903d63e584dd2012312c68884f31a0a03b6076888081e711b425484a70f1e012a058c62b016223d205dc03500e631b4633856d2206090424b80bb18c9038e28d90aa819f01cc64640bb8b22100476787bb11c901e6248810680d7199431c40558026006c1258660808f00642a3800d168d00ce189803305a20b1c0258fd500f241ec7d2855106d21c3c12a80ba8067105c1898055009607bc03c8fd50aa209540678921008e088401982df0502131c0358fe90a5e07c2019c40d06260154025810503de01e47ea855104aa033c2b083531446155401e8925074e0f6c42f832f02ca0b9407e871d089a1e3c4c080330a2e158a067c21520f61f34162870f01770bcc42f40558626012c7ea821506d2259402a855507ba03bc7e5409d8c2a13ea04dc4e509c5))) (q (q (ReplayFast.packedGroup 6 0xd601e8ca5006a015e0178c6308e6122c2448ca3051e03a46564035801a00042c4800b188a00c401a8f52807f04fc02f403d8b12002401e800b188a10bc6508085087632ac01f84ea807b002464b802f18c6329c0238cad007a124423c828f01d2328a01ecc970012011c656885d005e318c2c380cb001e00f404881171fd601cc26c8358807b002c004803c808f329c0178c63001a00042b6800b188a1a0424784710f8220745b78c8b012200f66208946806b00d42178ca0806b002c6228085007e00f200bc00b188a0034000856d0d023eec5b74009805e318c00b828f0122322c023804310ba003c0698067192e2a5c08c8ca301d600d465685870ca604ec1a4805d001100d600680010d02243401a835b0f45011e0178c63002e0a3c021885d001e019c0238cad08fa2a5c6514047805e318c00b80419f920a3a00bc1a10b120034000856d0016311407f81dd085e1384650400f801e0a3c2c480770016311409c8ca700620034000856d002e32ac47287c50ebe10bc65080852166068401fc5c50f761efc76b8f290856117c26e873e807b10ec655400f801e00bc5628c62806b0034000800b188a00c423e8092802f124400b400b801a000408a8cab006a185404e82c70016321a01acc63005f00340008115045232aa007ccab001a0274000400d801a1054652800f18c62214656848900790036007800d18c5005e21d8ca6801f003c0378930801f12e46228f35002e04742c0840b1f3216f40468415193e31dc064858b194a015c65584eb0f763b3c3a08401115e328a006c87d192d002e65582810b8e0b7c038810d0b0e178c6568579087a329a004c1fd13f100165a184f0800711fc2458ca306163292000c00d014a04540ca80011cae000c8468004800732a408a8e89001a13ac3e2875f047e00340018e87010a0332002c56100163a2a001c0011cae0454744800d0ae6029427f800f051e00bc01a8e8b09da11c43dd87c50f7e1f6c3af8f29007e13dc3ad829d1952153406c823f08860014001800900fe0684127813f08a23d440788e7e807f000472b81151d12003401a8e8b0db213fc37f800f051e01842b088ab01b232a201ac00f051e3f24017cdbd005e32a413780ba805f36f4007828f09fe00340008e57022a3a243ad806102fe10a44cd400f822a3a2400680a5001e04f41718138801f003c74581151d1200342488f470f8a1d7c84681fb1951003e08a8e89001a124405284ff036604ac71286d900b21462006cd03086600fc21e800d016e0a3a006ce871c4a0454744803509220fd43df8f290f761f3c2b98e790b12028455f84531d160c0c26682e11b790006006828f001e3a0c245802f000236f401ec58913d100be006828f001e3a0c01a802f09160fd43e28769094a39fc0a7810901be38dc31b80dd06a614140bb4001801a0a3c0178035001e3a0c24583f50f8a1da40a7810901be38dc00081a101ba129473f85e506a621742c387b7007a340c219843d07d601045a98427043a02e4034403d801a0a3c0178035001e3a0c24583f50f8a1da40a7810901be38dc06e84a51cfe18dc199837d000202947a081b31c4a10bc4a0838d0b9a2cea007c02f0ae600341478035008e340c04080ad1d0e06cc24883f50f8a1da40ad814b001e32a404c800b007a0a7411e8e8a815b011c681802f111a1d7c0238d03085e39e4042823f082e32a2023c02f001a0a3c01a843d1d0e12441fa87c50f1a02d421e8e87005e0034147803509220fd43df8f290f763b5c2198e79014a15cc0568e8b01620aec7128871216a39fc26e87cb128238dc05980af053a0a4a017c00d1d1210ec21f828f0366340c2188e87005e1f1428f402f801a0a3c73c80350ebe1624859402182a20352006c021001a065401f82db062500360108e89001a32a41a9810d1f92340c01781b70812030c73b402f801a09fa010c00d06a6276413b843f1b7a15ec6548d030b1200bc3c5875d086239e4042823e801b14f4006835300423a242b98081021a3f246818e8b006203840238e371d0e1bfc58786d920f60c6a040c87d1b79008629e8e8308760324743883f090616246de85c909990036006804a80170a3c0058dbd0b121b4a005c00b1cae0454744828f1df21efc79487c50ebe1eec3cf87cf092a15dc01a80c1136a3f5405681491cfe0a742aa840d014a008406786d50da20204712820521a60de4212812b221638dc1c080c7035217fc2b7854f04c2246a040c28f018239fc08a8e890aee2f8c14080811c6e03ec0f18f6e819f3be43df8f2908be03362178e7880433a2414784950c763a1c37f81b303ba2c4a005c28f1df21eec76187c5092a15dc01a88191c6e033c0718e87015a03340d88e890042056c25786d9027e002c2a286491f060d9c1af82491c05038e02380cf851e3be43e2878d016b02d46de4047815a011c14780cd019d011e05680310aee105c07080471c6d03861a9863b1d0614142448fad16dd033e74485891df21efc79487c10fd61f143af87bb1dae206471b80c11cfe1254056803106a618ec2178e790b8a021455f90b308be10ac36884dd082e0b3c5798e830a0a125c0a784ce819b12542bb80cf001e162405280cd0131033e052815b019b10ec0d940c181c2030465480cf019a395a067c0ad022a05247448e83081a13ac73b87bb0fb6) (ReplayFast.packedGroup 6 0xe002800314450016189800506a6003c2628677040e00042878f1f0ffe20a40d0893110be22447f480830632261c0068976800b0c4c498800f098a19dc1038001000a001c467800982de18540b140078016003c00081a106320044003897500122592003c6770ca6001c00040059262000400786cf1242001418c88fb00231ccc3928100800b003c26282070002143c78f87fd0faa200441e87330b12223c080901b0d1e227401281e50c06097c307863f11820014225400b802624c4000800f040e143c78f8801107a131400881a1002a248400540118cbe0d74008400b802624c400782070002143c78f87ff1052261c006800b1fd225da00ac65f066e19dc08b80a706ee19bc05485af050d001e00389168027003c26282070002143c78f8801107a197c19b86770002162405e8967002316bc337400b8cbe003c103800106720d744264001926216244d9800f00162894008886d1196260c42f8fe913ee00e44a7804507622454025806d0001004600589310b1226cc0018a230022245402282030bd500464658011001e176440187610ffa1fb4400876d099616244d9839700162894498886d1196080c2f581a1120e084c1a9874502ae0794090811f01fe036c052802d03ba075427f8193058201d2005c931001e232c2c489b31122000c490823306a6288c48a894f0e62132c2ec880110061db43b0800b00263fd40ab81e5035e036a009c8cb002301b44c1400b846616244d98931124224541d9800a801f287c00788c8800f045c33b800708c61b3c18c8026801f0c644c0400d873e00a2005c13f0319002642f831300120a0414484c68013000c18985891306002406482dd087a0a64011800b1f4e105420c816b1982122402d400b8b1208b46ea86151ba5002642f831301920024038855512623fa405183c7081d002618980030f36217c0058321001a0bc4068807d12623fa442d85f306260b4c1688033001e00244c0400f91561cbc4ca400990be0c4c7f4800908ae1ff43d4838312ed003642f8313001e003400e400f810e0c4c16980030f36002c42f83470496025c00781ed0022219c03d85f30a2a00cc1de401180061e6c013400f810e217c00580030f360c4c380870f001e0ef43e68215004d003e28a832b046a0692005c85f0626005400f80c9001608ec2aa8333001b3fa4498400b90be0c4c00a801b003e149408580b9054500261d889368007217c4988013001e0c4c06b836b0006221403780090e2e181c005846b0032044c035800c8017002c189886b01ae004400c878680230c4c007800300de21ac1d98885002621d42918172801700240018013020a003c189806f07b2221402980d710d6045443a8287022e0a9404a8173013e13d42b8865b1f72013421e828b0b55002618980130e76003c1b58003110a1a5c047806f07b23fa443585b90b76002c0bc84e9002e003c00183130026221406b886b022e11aa001c00f06d61cec1898fe901ae21ac0828013083a201427480210d2a0044001804902ce0bcc475822f0d9a0b141658137028e1e4a001c00f00261cec082841d06d62014010831309d2014c4c180d710d604542c48717005e21d41438117000618ac00488790ace00dc87786408023004c18980531306035c4358115050e045c008870280431aa430288650cd2054a009c313008e003c49880530d4e1a8c13480d706a624dc4ba88fb024621d439a8980801f24c4007802b0e761f340f68409127e206c496400f808200fc025803d00560b94189803b00861a4c34d81850336181c175800f0026015408a80351262241c7f4805307ca260c14c86b310b602fc1518031004100d67e4803480270c4c064803f0056010401e80430d261a6c0cd81850076069c009908b06ea260c870862105d60bbc18982a305b606d414380a910fa1902021c03f009600ac20e403b80760c4a020c041007a00ac01f83131262241c314887906ea260c4e7804b022e00dc0214021804207fa023c86b1261010e3148589050e195c320856721dd01061898891126100fe06b8930807b00f4498401d865a0cbc00e8766807b00ac4a284bd0626241c4488fe90e76014c13480890bf500ae189802b007724c448388911fd2014c0448064805724c40158f35002621ec1898f5d1fa212e4483889101ae3fa402983e506421acc42d88fb10ea1cbc3fd88ab113e224c29b88a680570c4c498890711223fa402980891262014c1898fe91122241c06482dd014a25dc4c3893702ea2602011c02105ca217a010c313130612842198589004200ac0118ea51d22375422382c70f7616b471740238b1218547478dd305ee0a52010c415081612e40b58dd51b8215cc261804f1b3203540108023027e022a01ac063022d00c642e8078805f21740ac401790ba0602007c85d0b41003642e8a3480172174362400990ba2122001c703048e18540e54001800200240178c6300ae3294001828f01ce04942648cac800700240178c63092a000c6564001822a32ac00680010c2a283a004c03d194a0034000800b188a015c64b8589005e318c2b6800f194e002401f8047062a0104656400f807a329400680010016311401880571ea61eec3ed8c97007631dc007802f18c6217401a8067121a026c021809103922a5c0288c8b1946005c57b80c5195a125c64f80ab1d69)) (q (ReplayFast.packedGroup 2 0xc4c4988003034608cc003800f00020014022886b097e0be4400883d1446233c447889d0c66097a003c90706a6011443584bf0002001c18c8986800f003c10680010012288a002c003001e13fc2868501001624c4003800512a1002e007850d0006162449e8233136d001e3e986c10466252a002c183055d) (ReplayFast.packedGroup 0 0x10ea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26880 : (runProg 6 (evenMask 217) (s26880,get4 s26880 0) p26880).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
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
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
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
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6169 := (m.poolC false [17, 18] [30] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6249 := (m.poolC false [18, 29] [30] 0 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h34 h84 h88 h90 h100 h102 h104 h106
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u98 := (R u34 Z1712 34)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s26880 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3760,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z757 79),(R (R Z5540 u26 26) u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1789 u33 33) u36 36),Z6616,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R u63 Z2820 63),Z7348,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4669 u106 106),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1023,Z5902,Z1023,Z1023⟩,⟨Z2146,Z6776,Z2146,Z2146⟩,⟨Z3086,Z7723,Z3086,Z3086⟩⟩,⟨⟨Z472,(R (R Z4933 u84 84) u112 112),Z472,Z472⟩,⟨(R u24 Z1188 24),Z6120,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2349,Z6980,Z2349,Z2349⟩,Z3229⟩,⟨⟨Z616,(R (R (R (R Z5231 u26 26) u84 84) u90 90) u112 112),Z616,Z616⟩,⟨Z1464,Z6282,Z1464,Z1464⟩,⟨(R u113 Z2571 113),Z7165,(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3811,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R (R Z5583 u26 26) u90 90) u112 112),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1885,Z6682,Z1885,Z1885⟩,⟨(R u49 Z2929 49),Z7429,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4777 u72 72) u84 84) u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1078 24),Z5984,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2210,Z6831,Z2210,Z2210⟩,⟨Z3112,Z7847,Z3112,Z3112⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z5038 u106 106) u112 112),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1235,Z6160,Z1235,Z1235⟩,⟨(R u102 Z2394 102),Z7049,(R u102 Z2394 102),(R u102 Z2394 102)⟩,(R u127 Z3259 127)⟩,⟨⟨Z671,(R (R Z5311 u84 84) u120 120),Z671,Z671⟩,⟨Z1516,Z6344,Z1516,Z1516⟩,⟨(R u113 Z2634 113),Z7200,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3863,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z935,(R (R Z5818 u103 103) u106 106),Z935,Z935⟩,⟨(R u102 Z1970 102),Z6713,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2986,Z7619,Z2986,Z2986⟩⟩,⟨⟨(R u102 Z293 102),(R (R (R (R Z4818 u26 26) u72 72) u90 90) u103 103),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1095,Z6036,Z1095,Z1095⟩,⟨Z2249,Z6880,Z2249,Z2249⟩,(R u127 Z3153 127)⟩,⟨⟨Z567,Z5083,Z567,Z567⟩,⟨Z1375,Z6192,Z1375,Z1375⟩,⟨(R u49 Z2510 49),Z7095,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3318⟩,⟨⟨Z704,(R Z5408 u112 112),Z704,Z704⟩,⟨(R Z1552 u90 90),Z6464,(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u49 Z2701 49),Z7261,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4093 u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z975 24),(R Z5852 u106 106),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R Z2107 u33 33),Z6752,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u63 Z3036 63),Z7673,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4888 u72 72) u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1127,Z6084,Z1127,Z1127⟩,⟨Z2301,Z6914,Z2301,Z2301⟩,Z3198⟩,⟨⟨Z595,(R Z5177 u106 106),Z595,Z595⟩,⟨Z1411,Z6232,Z1411,Z1411⟩,⟨(R u113 Z2537 113),Z7120,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3395⟩,⟨⟨(R u15 Z727 15),(R Z5500 u120 120),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1655,Z6520,Z1655,Z1655⟩,⟨(R u113 Z2745 113),Z7299,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3764,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u15 Z763 15),(R (R (R Z5566 u26 26) u90 90) u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 (R u100 Z1849 100) 104),Z6628,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u127 Z2850 127),Z7383,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4733 u72 72),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1051,Z5934,Z1051,Z1051⟩,⟨(R u34 Z2150 34),Z6790,(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨Z3094,Z7730,Z3094,Z3094⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4966 u26 26) u90 90),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u24 Z1192 24),Z6128,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2355,Z7026,Z2355,Z2355⟩,(R u63 Z3247 63)⟩,⟨⟨(R u15 Z633 15),(R Z5267 u84 84),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1479,Z6292,Z1479,Z1479⟩,⟨(R Z2593 u98 98),Z7170,(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3823,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z864,(R Z5656 u106 106),Z864,Z864⟩,⟨(R (R Z1894 u33 33) u38 38),Z6690,(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨(R u113 Z2943 113),Z7475,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z268,(R (R Z4782 u72 72) u84 84),Z268,Z268⟩,⟨Z1082,Z6008,Z1082,Z1082⟩,⟨Z2218,Z6836,Z2218,Z2218⟩,⟨Z3118,Z7852,Z3118,Z3118⟩⟩,⟨⟨(R u15 Z525 15),(R Z5043 u112 112),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1273,Z6168,Z1273,Z1273⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7053,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3264⟩,⟨⟨Z682,(R (R Z5328 u26 26) u90 90),Z682,Z682⟩,⟨Z1529,Z6416,Z1529,Z1529⟩,⟨Z2652,Z7226,Z2652,Z2652⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3873,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z941,(R Z5838 u106 106),Z941,Z941⟩,⟨(R Z1999 u40 40),Z6728,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R Z2991 u26 26),Z7624,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u15 Z309 15),(R (R (R (R Z4822 u26 26) u72 72) u90 90) u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1109,Z6050,Z1109,Z1109⟩,⟨Z2258,Z6885,Z2258,Z2258⟩,(R u127 Z3164 127)⟩,⟨⟨Z577,(R (R Z5109 u26 26) u90 90),Z577,Z577⟩,⟨Z1388,Z6204,Z1388,Z1388⟩,⟨(R u49 Z2518 49),Z7104,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3324⟩,⟨⟨Z710,(R Z5415 u120 120),Z710,Z710⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6478,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2712 49),Z7279,(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4396 u26 26) u90 90) u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z979,(R Z5859 u112 112),Z979,Z979⟩,⟨(R Z2130 u106 106),Z6759,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3050 127),Z7679,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4894 u72 72) u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1167,Z6092,Z1167,Z1167⟩,⟨Z2312,Z6923,Z2312,Z2312⟩,Z3209⟩,⟨⟨Z603,(R Z5195 u84 84),Z603,Z603⟩,⟨Z1426,Z6246,Z1426,Z1426⟩,⟨(R u49 Z2542 49),Z7126,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3420⟩,⟨⟨(R u79 Z742 79),(R (R Z5509 u26 26) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6528,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2775,Z7306,Z2775,Z2775⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3773,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R u79 Z785 79),(R (R (R Z5571 u26 26) u90 90) u106 106),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u100 Z1853 100),Z6664,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u24 Z2866 24),Z7390,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4746 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1063,Z5960,Z1063,Z1063⟩,⟨(R u34 Z2154 34),Z6814,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨Z3099,Z7813,Z3099,Z3099⟩⟩,⟨⟨Z496,(R (R Z4974 u26 26) u90 90),Z496,Z496⟩,⟨(R u24 Z1197 24),Z6140,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2364,Z7033,Z2364,Z2364⟩,(R u127 Z3251 127)⟩,⟨⟨(R u79 Z647 79),(R (R (R Z5295 u84 84) u106 106) u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1496,Z6326,Z1496,Z1496⟩,⟨(R u49 Z2597 49),Z7177,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3500⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3845,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R Z888 u26 26),(R Z5733 u106 106),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z6698,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u113 Z2953 113),Z7573,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4795 u72 72) u112 112),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1086,Z6020,Z1086,Z1086⟩,⟨Z2238,Z6870,Z2238,Z2238⟩,Z3122⟩,⟨⟨(R u79 Z544 79),(R Z5048 u120 120),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1285 u90 90),Z6172,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7063,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u63 Z3270 63)⟩,⟨⟨Z689,(R (R (R Z5336 u26 26) u90 90) u112 112),Z689,Z689⟩,⟨Z1540,Z6434,Z1540,Z1540⟩,⟨(R Z2668 u36 36),Z7233,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3880,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z965 u84 84),(R (R Z5843 u106 106) u112 112),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2086,Z6736,Z2086,Z2086⟩,⟨(R Z3013 u90 90),Z7632,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4855 u72 72) u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1119,Z6058,Z1119,Z1119⟩,⟨(R Z2266 u36 36),Z6895,(R Z2266 u36 36),(R Z2266 u36 36)⟩,Z3182⟩,⟨⟨Z585,(R (R Z5114 u26 26) u90 90),Z585,Z585⟩,⟨Z1393,Z6216,Z1393,Z1393⟩,⟨(R u113 Z2525 113),Z7110,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3357⟩,⟨⟨Z716,(R (R Z5420 u26 26) u90 90),Z716,Z716⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6488,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2727 113),Z7286,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3665⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R (R Z4412 u26 26) u90 90) u120 120),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u24 Z983 24),(R Z5867 u120 120),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2135,Z6764,Z2135,Z2135⟩,⟨(R u127 Z3061 127),Z7684,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4900 u72 72) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1176 u88 88),Z6100,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2319,Z6931,Z2319,Z2319⟩,Z3221⟩,⟨⟨Z607,(R (R (R Z5208 u26 26) u84 84) u90 90),Z607,Z607⟩,⟨(R (R Z1441 u84 84) u90 90),Z6251,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u49 Z2546 49),Z7151,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3439⟩,⟨⟨(R u79 Z746 79),(R (R Z5520 u26 26) u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),Z6580,(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38)⟩,⟨(R Z2779 u38 38),Z7331,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3799,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z5577 u26 26) u90 90) u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 (R u100 Z1863 100) 104),Z6672,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨Z2912,Z7396,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4765 u72 72) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1074,Z5968,Z1074,Z1074⟩,⟨Z2191,Z6824,Z2191,Z2191⟩,⟨Z3108,Z7839,Z3108,Z3108⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z4984 u106 106),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨(R u24 Z1201 24),Z6152,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R Z2373 u38 38),Z7041,(R Z2373 u38 38),(R Z2373 u38 38)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u79 Z658 79),(R Z5301 u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1502,Z6336,Z1502,Z1502⟩,⟨(R u113 Z2623 113),Z7184,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3854,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5744 u120 120),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u102 Z1960 102),Z6706,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2961,Z7587,Z2961,Z2961⟩⟩,⟨⟨(R u102 Z283 102),(R Z4812 u72 72),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u24 Z1091 24),Z6028,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2243,Z6875,Z2243,Z2243⟩,(R u63 Z3138 63)⟩,⟨⟨(R u79 Z555 79),(R (R Z5066 u84 84) u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1343,Z6184,Z1343,Z1343⟩,⟨Z2477,Z7070,Z2477,Z2477⟩,(R u127 Z3294 127)⟩,⟨⟨Z694,(R Z5398 u106 106),Z694,Z694⟩,⟨(R Z1547 u90 90),Z6446,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u100 Z2681 100),Z7237,(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3885,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z971 24),(R (R (R Z5847 u106 106) u112 112) u120 120),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2096,Z6744,Z2096,Z2096⟩,⟨(R (R Z3017 u90 90) u106 106),Z7642,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u24 Z365 24),(R (R Z4884 u72 72) u106 106),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R Z1123 u88 88),Z6072,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u100 Z2288 100),Z6901,(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3194⟩,⟨⟨Z590,(R Z5172 u106 106),Z590,Z590⟩,⟨Z1401,Z6224,Z1401,Z1401⟩,⟨(R u113 Z2529 113),Z7115,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3375⟩,⟨⟨Z720,(R Z5461 u120 120),Z720,Z720⟩,⟨Z1644,Z6504,Z1644,Z1644⟩,⟨(R u113 Z2738 113),Z7290,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u100 Z176 100),(R Z4652 u106 106),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R u24 Z987 24),Z5882,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u34 Z2141 34),Z6771,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨Z3073,Z7709,Z3073,Z3073⟩⟩,⟨⟨(R u65 Z450 65),(R Z4921 u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u24 Z1184 24),Z6108,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2344,Z6970,Z2344,Z2344⟩,Z3225⟩,⟨⟨Z612,(R (R (R Z5224 u26 26) u84 84) u90 90),Z612,Z612⟩,⟨(R Z1445 u84 84),Z6274,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u49 Z2550 49),Z7161,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3458⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5535 u26 26) u90 90) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1782,Z6596,Z1782,Z1782⟩,⟨(R u102 Z2799 102),Z7340,(R u102 Z2799 102),(R u102 Z2799 102)⟩,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3761,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z759 15),(R (R Z5541 u26 26) u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u100 Z1799 100),Z6620,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u63 Z2824 63),Z7350,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4681 u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1045,Z5918,Z1045,Z1045⟩,⟨(R u34 Z2147 34),Z6777,(R u34 Z2147 34),(R u34 Z2147 34)⟩,⟨Z3087,Z7724,Z3087,Z3087⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4934 u84 84) u120 120),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u24 Z1189 24),Z6122,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2351,Z6989,Z2351,Z2351⟩,(R u63 Z3233 63)⟩,⟨⟨Z617,(R (R (R (R Z5232 u26 26) u84 84) u90 90) u120 120),Z617,Z617⟩,⟨Z1470,Z6284,Z1470,Z1470⟩,⟨(R u113 Z2572 113),Z7166,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3488⟩⟩,⟨⟨⟨Z35,Z3813,Z35,Z35⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5584 u26 26) u90 90) u120 120),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1886,Z6684,Z1886,Z1886⟩,⟨(R u49 Z2930 49),Z7431,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z244,(R (R Z4778 u72 72) u84 84),Z244,Z244⟩,⟨(R u24 Z1079 24),Z5988,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2212,Z6833,Z2212,Z2212⟩,⟨Z3113,Z7848,Z3113,Z3113⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z5039 u106 106) u120 120),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1248,Z6162,Z1248,Z1248⟩,⟨(R (R Z2397 u106 106) u112 112),Z7050,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,(R u127 Z3260 127)⟩,⟨⟨Z676,(R Z5312 u84 84),Z676,Z676⟩,⟨(R Z1525 u26 26),Z6346,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u113 Z2635 113),Z7215,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3561⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3864,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z937,(R (R (R Z5819 u103 103) u106 106) u112 112),Z937,Z937⟩,⟨(R u102 (R Z1975 u98 98) 102),Z6715,(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,⟨(R Z2987 u26 26),Z7620,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R Z294 u72 72),(R (R (R (R Z4819 u26 26) u72 72) u90 90) u106 106),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1096,Z6040,Z1096,Z1096⟩,⟨Z2252,Z6881,Z2252,Z2252⟩,(R u127 Z3154 127)⟩,⟨⟨Z568,Z5087,Z568,Z568⟩,⟨Z1376,Z6198,Z1376,Z1376⟩,⟨(R u49 Z2514 49),Z7096,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3320⟩,⟨⟨Z705,(R Z5409 u120 120),Z705,Z705⟩,⟨Z1553,Z6472,Z1553,Z1553⟩,⟨(R u49 Z2705 49),Z7267,(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4198 u26 26) u84 84) u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z976 24),(R Z5853 u112 112),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R Z2108 u33 33),Z6753,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R u63 Z3037 63),Z7674,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4890 u72 72) u112 112),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R Z1128 u88 88),Z6086,(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨Z2302,Z6915,Z2302,Z2302⟩,Z3199⟩,⟨⟨Z599,(R Z5183 u112 112),Z599,Z599⟩,⟨Z1412,Z6236,Z1412,Z1412⟩,⟨(R u113 Z2538 113),Z7123,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3415⟩,⟨⟨(R u15 Z731 15),Z5502,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1656 u88 88),Z6521,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2750,Z7302,Z2750,Z2750⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3765,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z765 15),(R (R (R Z5567 u26 26) u90 90) u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 (R u100 Z1850 100) 104),Z6656,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R (R Z2855 u103 103) u120 120),Z7385,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z4734 u72 72) u84 84),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1052,Z5942,Z1052,Z1052⟩,⟨(R u34 Z2151 34),Z6807,(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨Z3095,Z7731,Z3095,Z3095⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4968 u26 26) u90 90),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u24 Z1194 24),Z6134,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2358,Z7027,Z2358,Z2358⟩,(R u127 Z3248 127)⟩,⟨⟨(R u15 Z634 15),(R (R (R Z5285 u84 84) u103 103) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1481,Z6304,Z1481,Z1481⟩,⟨Z2594,Z7171,Z2594,Z2594⟩,Z3495⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3829,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R Z885 u26 26),Z5701,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R (R Z1896 u33 33) u38 38),Z6692,(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨(R u113 Z2946 113),Z7479,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4783 u72 72) u84 84),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1083,Z6012,Z1083,Z1083⟩,⟨Z2229,Z6837,Z2229,Z2229⟩,Z3119⟩,⟨⟨(R u15 Z531 15),(R Z5044 u120 120),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1274,Z6169,Z1274,Z1274⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7056,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u63 Z3265 63)⟩,⟨⟨Z684,(R (R Z5329 u26 26) u90 90),Z684,Z684⟩,⟨Z1534,Z6420,Z1534,Z1534⟩,⟨Z2654,Z7227,Z2654,Z2654⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3874,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z960,(R (R Z5839 u106 106) u112 112),Z960,Z960⟩,⟨(R Z2001 u40 40),Z6730,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2992,Z7626,Z2992,Z2992⟩⟩,⟨⟨(R u15 Z315 15),(R (R (R (R Z4823 u26 26) u72 72) u90 90) u120 120),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1110,Z6052,Z1110,Z1110⟩,⟨Z2261,Z6888,Z2261,Z2261⟩,(R u127 Z3166 127)⟩,⟨⟨Z579,(R (R Z5110 u26 26) u90 90),Z579,Z579⟩,⟨Z1389,Z6210,Z1389,Z1389⟩,⟨(R u49 Z2520 49),Z7106,(R u49 Z2520 49),(R u49 Z2520 49)⟩,Z3326⟩,⟨⟨Z711,(R Z5416 u120 120),Z711,Z711⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6480,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2717 49),Z7283,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3649⟩⟩,⟨⟨⟨Z141,(R (R Z4401 u26 26) u90 90),Z141,Z141⟩,⟨Z980,(R (R Z5863 u112 112) u120 120),Z980,Z980⟩,⟨(R Z2131 u106 106),Z6760,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3051 127),Z7680,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4895 u72 72) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1168,Z6094,Z1168,Z1168⟩,⟨Z2313,Z6927,Z2313,Z2313⟩,Z3215⟩,⟨⟨Z604,(R (R Z5204 u84 84) u112 112),Z604,Z604⟩,⟨Z1427,Z6248,Z1427,Z1427⟩,⟨(R u49 Z2543 49),Z7127,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3432⟩,⟨⟨(R u79 Z743 79),(R (R Z5510 u26 26) u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6530,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2776 u38 38),Z7327,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3774,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z787 79),(R (R Z5572 u26 26) u90 90),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u100 Z1854 100),Z6666,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2870,Z7391,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4751 u72 72) u84 84),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1070,Z5962,Z1070,Z1070⟩,⟨Z2155,Z6815,Z2155,Z2155⟩,⟨Z3100,Z7833,Z3100,Z3100⟩⟩,⟨⟨(R Z506 u90 90),(R (R (R Z4975 u26 26) u90 90) u112 112),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R u24 Z1198 24),Z6146,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2367,Z7035,Z2367,Z2367⟩,(R u127 Z3252 127)⟩,⟨⟨(R u79 Z648 79),(R (R Z5296 u84 84) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1497,Z6328,Z1497,Z1497⟩,⟨(R u49 Z2598 49),Z7179,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3847,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z889 u26 26),(R (R Z5735 u106 106) u120 120),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6700,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u113 Z2955 113),Z7574,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z273 u38 38),(R Z4797 u72 72),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u24 Z1087 24),Z6022,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2240,Z6871,Z2240,Z2240⟩,Z3123⟩,⟨⟨(R u79 Z545 79),Z5050,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1286 u90 90),Z6174,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2470,Z7065,Z2470,Z2470⟩,(R u63 Z3272 63)⟩,⟨⟨Z690,(R (R (R Z5337 u26 26) u90 90) u120 120),Z690,Z690⟩,⟨Z1541,Z6436,Z1541,Z1541⟩,⟨Z2669,Z7234,Z2669,Z2669⟩,Z3604⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3881,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z966 u84 84),(R (R Z5844 u106 106) u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2089,Z6737,Z2089,Z2089⟩,⟨(R (R Z3014 u90 90) u106 106),Z7637,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4856 u72 72) u120 120),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1120,Z6060,Z1120,Z1120⟩,⟨(R u100 Z2276 100),Z6896,(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3185⟩,⟨⟨Z587,Z5137,Z587,Z587⟩,⟨Z1394,Z6218,Z1394,Z1394⟩,⟨(R u113 Z2526 113),Z7112,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3359⟩,⟨⟨Z717,(R (R (R Z5424 u26 26) u90 90) u106 106),Z717,Z717⟩,⟨Z1606,Z6490,Z1606,Z1606⟩,⟨(R u113 Z2731 113),Z7287,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3670⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4621 u103 103) u106 106),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z984,(R (R Z5870 u112 112) u120 120),Z984,Z984⟩,⟨(R u34 Z2138 34),Z6766,(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨(R u127 Z3062 127),Z7685,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4902 u72 72) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1177 u88 88),Z6102,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2326,Z6940,Z2326,Z2326⟩,Z3222⟩,⟨⟨Z608,(R Z5211 u84 84),Z608,Z608⟩,⟨(R (R Z1442 u84 84) u90 90),Z6260,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u49 (R u34 Z2547 34) 49),Z7158,(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,Z3451⟩,⟨⟨(R u79 Z747 79),(R (R Z5521 u26 26) u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R u34 (R Z1736 u33 33) 34) u36 36),Z6584,(R (R u34 (R Z1736 u33 33) 34) u36 36),(R (R u34 (R Z1736 u33 33) 34) u36 36)⟩,⟨(R u102 Z2787 102),Z7332,(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3800,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5578 u26 26) u90 90) u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u100 Z1864 100),Z6674,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u49 Z2920 49),Z7397,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4766 u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1075,Z5970,Z1075,Z1075⟩,⟨Z2193,Z6825,Z2193,Z2193⟩,⟨Z3109,Z7841,Z3109,Z3109⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z5029 u103 103) u106 106),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u24 Z1202 24),Z6154,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u102 Z2382 102),Z7042,(R u102 Z2382 102),(R u102 Z2382 102)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u79 Z659 79),(R (R (R Z5307 u84 84) u112 112) u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1503,Z6338,Z1503,Z1503⟩,⟨(R u113 Z2624 113),Z7185,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3858,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z5746,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z6708,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨Z2965,Z7604,Z2965,Z2965⟩⟩,⟨⟨Z290,(R (R (R Z4813 u26 26) u72 72) u90 90),Z290,Z290⟩,⟨(R u24 Z1092 24),Z6030,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2245,Z6877,Z2245,Z2245⟩,(R u63 Z3140 63)⟩,⟨⟨(R u79 Z556 79),(R Z5072 u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1363,Z6186,Z1363,Z1363⟩,⟨(R Z2478 u40 40),Z7071,(R Z2478 u40 40),(R Z2478 u40 40)⟩,(R u127 Z3297 127)⟩,⟨⟨Z695,(R (R Z5400 u106 106) u120 120),Z695,Z695⟩,⟨(R Z1548 u90 90),Z6448,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u100 Z2687 100),Z7243,(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3886,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z972,(R (R Z5848 u106 106) u112 112),Z972,Z972⟩,⟨Z2102,Z6745,Z2102,Z2102⟩,⟨(R u63 Z3019 63),Z7655,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z375 u40 40),(R (R (R Z4885 u72 72) u106 106) u112 112),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R Z1124 u88 88),Z6078,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R (R Z2291 u106 106) u112 112),Z6902,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,Z3195⟩,⟨⟨Z591,(R Z5173 u106 106),Z591,Z591⟩,⟨Z1402,Z6226,Z1402,Z1402⟩,⟨(R u113 Z2530 113),Z7116,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3376⟩,⟨⟨Z721,(R (R Z5491 u106 106) u120 120),Z721,Z721⟩,⟨Z1645,Z6510,Z1645,Z1645⟩,⟨(R u113 Z2739 113),Z7291,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3697⟩⟩,⟨⟨⟨(R u100 Z182 100),(R Z4653 u106 106),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u24 Z988 24),Z5886,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2142,Z6773,Z2142,Z2142⟩,⟨Z3079,Z7718,Z3079,Z3079⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4923 u26 26) u84 84) u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u24 Z1185 24),Z6110,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2345,Z6971,Z2345,Z2345⟩,Z3226⟩,⟨⟨Z613,(R (R (R (R Z5228 u26 26) u84 84) u90 90) u106 106),Z613,Z613⟩,⟨(R (R Z1446 u84 84) u90 90),Z6276,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u49 (R u34 Z2551 34) 49),Z7162,(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,Z3460⟩,⟨⟨(R u79 Z752 79),(R (R Z5537 u26 26) u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1783,Z6600,Z1783,Z1783⟩,⟨(R Z2801 u120 120),Z7341,(R Z2801 u120 120),(R Z2801 u120 120)⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3762,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z760 15),(R (R (R (R Z5559 u26 26) u90 90) u103 103) u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u100 Z1800 100),Z6624,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u63 Z2826 63),Z7351,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z201 1),Z4689,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1046,Z5922,Z1046,Z1046⟩,⟨Z2148,Z6778,Z2148,Z2148⟩,⟨Z3088,Z7726,Z3088,Z3088⟩⟩,⟨⟨Z481,(R Z4935 u84 84),Z481,Z481⟩,⟨(R u24 Z1190 24),Z6124,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2352,Z7015,Z2352,Z2352⟩,(R u63 Z3237 63)⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5233 u26 26) u84 84) u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1471,Z6288,Z1471,Z1471⟩,⟨(R u113 Z2574 113),Z7167,(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3816,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5585 u26 26) u90 90) u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1892 u33 33) u38 38),Z6686,(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨(R u49 Z2932 49),Z7441,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z247,(R (R Z4779 u72 72) u84 84),Z247,Z247⟩,⟨(R u24 Z1080 24),Z5996,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2214,Z6834,Z2214,Z2214⟩,⟨Z3115,Z7849,Z3115,Z3115⟩⟩,⟨⟨(R u15 Z519 15),(R Z5040 u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1259 u26 26),Z6164,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2401,Z7051,Z2401,Z2401⟩,(R u127 Z3262 127)⟩,⟨⟨Z678,(R (R Z5313 u26 26) u90 90),Z678,Z678⟩,⟨(R Z1526 u26 26),Z6348,(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R u113 Z2636 113),Z7222,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3575⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3866,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z939,(R (R Z5824 u103 103) u112 112),Z939,Z939⟩,⟨Z1989,Z6720,Z1989,Z1989⟩,⟨(R Z2989 u26 26),Z7622,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u15 Z302 15),(R (R (R Z4820 u26 26) u72 72) u90 90),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1107,Z6042,Z1107,Z1107⟩,⟨Z2254,Z6882,Z2254,Z2254⟩,(R u127 Z3162 127)⟩,⟨⟨Z573,(R (R Z5102 u26 26) u90 90),Z573,Z573⟩,⟨Z1381,Z6200,Z1381,Z1381⟩,⟨(R u49 Z2515 49),Z7099,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3321⟩,⟨⟨Z708,(R (R Z5412 u112 112) u120 120),Z708,Z708⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6474,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2706 49),Z7269,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4200 u26 26) u84 84) u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z977 24),Z5855,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2122,Z6755,Z2122,Z2122⟩,⟨(R u127 Z3045 127),Z7677,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4891 u72 72) u120 120),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1129,Z6088,Z1129,Z1129⟩,⟨Z2303,Z6916,Z2303,Z2303⟩,Z3200⟩,⟨⟨Z600,Z5186,Z600,Z600⟩,⟨Z1413,Z6242,Z1413,Z1413⟩,⟨(R u113 Z2540 113),Z7124,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3417⟩,⟨⟨(R u15 Z735 15),(R (R Z5503 u112 112) u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1657 u88 88),Z6524,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2753,Z7304,Z2753,Z2753⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3769,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u15 Z767 15),(R (R (R (R Z5568 u26 26) u90 90) u106 106) u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z6658,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2860,Z7388,Z2860,Z2860⟩⟩,⟨⟨(R u1 Z212 1),(R Z4735 u72 72),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1053,Z5954,Z1053,Z1053⟩,⟨Z2152,Z6812,Z2152,Z2152⟩,⟨Z3096,Z7790,Z3096,Z3096⟩⟩,⟨⟨(R Z485 u26 26),(R (R (R Z4972 u26 26) u90 90) u106 106),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u24 Z1195 24),Z6136,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2360,Z7030,Z2360,Z2360⟩,(R u127 Z3249 127)⟩,⟨⟨(R u79 Z645 79),(R (R Z5292 u84 84) u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1490,Z6306,Z1490,Z1490⟩,⟨(R u49 Z2595 49),Z7172,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3830,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z886 u26 26),(R Z5704 u112 112),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R Z1923 u103 103),Z6694,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u113 Z2947 113),Z7483,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z270 u38 38),(R (R (R Z4785 u26 26) u72 72) u90 90),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1084,Z6016,Z1084,Z1084⟩,⟨Z2236,Z6838,Z2236,Z2236⟩,Z3120⟩,⟨⟨(R u79 Z539 79),Z5045,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1282 u90 90),Z6170,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7057,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u63 Z3267 63)⟩,⟨⟨Z686,(R (R (R Z5333 u26 26) u90 90) u106 106),Z686,Z686⟩,⟨Z1535,Z6428,Z1535,Z1535⟩,⟨Z2656,Z7229,Z2656,Z2656⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3875,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z961,(R (R Z5840 u106 106) u120 120),Z961,Z961⟩,⟨Z2083,Z6731,Z2083,Z2083⟩,⟨Z3002,Z7627,Z3002,Z3002⟩⟩,⟨⟨(R u15 Z318 15),(R (R (R Z4824 u26 26) u72 72) u90 90),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1111,Z6054,Z1111,Z1111⟩,⟨(R Z2264 u36 36),Z6889,(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3175⟩,⟨⟨Z580,(R (R (R Z5111 u26 26) u90 90) u112 112),Z580,Z580⟩,⟨Z1390,Z6212,Z1390,Z1390⟩,⟨(R u49 Z2522 49),Z7107,(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3327⟩,⟨⟨Z714,(R (R Z5418 u26 26) u90 90),Z714,Z714⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6484,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2719 49),Z7284,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3661⟩⟩,⟨⟨⟨Z158,(R (R (R Z4409 u26 26) u90 90) u120 120),Z158,Z158⟩,⟨(R u24 Z981 24),(R Z5864 u112 112),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R Z2133 u106 106),Z6761,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3056 127),Z7681,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4897 u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1171,Z6096,Z1171,Z1171⟩,⟨Z2314,Z6929,Z2314,Z2314⟩,Z3216⟩,⟨⟨Z605,(R (R Z5205 u84 84) u120 120),Z605,Z605⟩,⟨Z1430,Z6249,Z1430,Z1430⟩,⟨(R u49 (R u34 Z2544 34) 49),Z7142,(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,Z3434⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5514 u26 26) u90 90) u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),Z6532,(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38)⟩,⟨(R Z2777 u38 38),Z7328,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3793,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z790 79),(R (R (R Z5573 u26 26) u90 90) u112 112),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u104 (R u100 Z1861 100) 104),Z6668,(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R u24 Z2872 24),Z7392,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4754 u26 26) u72 72) u90 90),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1071,Z5964,Z1071,Z1071⟩,⟨(R u34 Z2156 34),Z6817,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z3101,Z7835,Z3101,Z3101⟩⟩,⟨⟨(R Z507 u106 106),(R (R (R Z4976 u26 26) u90 90) u120 120),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u24 Z1199 24),Z6148,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R Z2369 u38 38),Z7036,(R Z2369 u38 38),(R Z2369 u38 38)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z656 79),(R (R Z5297 u84 84) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1499,Z6332,Z1499,Z1499⟩,⟨(R u49 Z2610 49),Z7180,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3517⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3848,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z909,(R Z5737 u106 106),Z909,Z909⟩,⟨(R u102 Z1958 102),Z6702,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u113 Z2956 113),Z7577,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z281,(R (R (R Z4799 u26 26) u72 72) u90 90),Z281,Z281⟩,⟨(R u24 Z1088 24),Z6024,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2241,Z6873,Z2241,Z2241⟩,(R u63 Z3127 63)⟩,⟨⟨(R u79 Z550 79),(R Z5052 u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1287,Z6176,Z1287,Z1287⟩,⟨(R Z2475 u40 40),Z7066,(R Z2475 u40 40),(R Z2475 u40 40)⟩,(R u63 Z3274 63)⟩,⟨⟨Z691,(R (R Z5338 u26 26) u90 90),Z691,Z691⟩,⟨Z1542,Z6440,Z1542,Z1542⟩,⟨(R Z2670 u36 36),Z7235,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3882,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z967 u84 84),(R Z5845 u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2090,Z6742,Z2090,Z2090⟩,⟨(R (R Z3015 u90 90) u106 106),Z7638,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨Z354,(R Z4858 u72 72),Z354,Z354⟩,⟨Z1121,Z6066,Z1121,Z1121⟩,⟨(R u100 Z2277 100),Z6898,(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3188⟩,⟨⟨Z588,(R Z5145 u120 120),Z588,Z588⟩,⟨Z1399,Z6220,Z1399,Z1399⟩,⟨(R u113 Z2527 113),Z7113,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3372⟩,⟨⟨Z718,(R (R (R Z5428 u26 26) u90 90) u120 120),Z718,Z718⟩,⟨(R u24 Z1617 24),Z6492,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2732 113),Z7288,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3680⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4649 u106 106),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z985,Z5874,Z985,Z985⟩,⟨Z2139,Z6767,Z2139,Z2139⟩,⟨(R u127 Z3063 127),Z7686,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4907 u26 26) u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1179 u88 88),Z6104,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2328,Z6944,Z2328,Z2328⟩,Z3223⟩,⟨⟨Z609,(R (R (R Z5222 u26 26) u84 84) u90 90),Z609,Z609⟩,⟨(R Z1443 u90 90),Z6264,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u49 Z2548 49),Z7159,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3452⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5525 u26 26) u90 90) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),Z6588,(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨(R u102 Z2789 102),Z7335,(R u102 Z2789 102),(R u102 Z2789 102)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3808,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5580 u26 26) u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u100 (R Z1868 u98 98) 100),Z6676,(R u100 (R Z1868 u98 98) 100),(R u100 (R Z1868 u98 98) 100)⟩,⟨(R u49 Z2921 49),Z7422,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R (R Z4770 u26 26) u72 72) u84 84) u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1076,Z5972,Z1076,Z1076⟩,⟨Z2203,Z6826,Z2203,Z2203⟩,⟨Z3110,Z7844,Z3110,Z3110⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R Z5036 u106 106),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨(R u24 Z1203 24),Z6156,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u102 Z2383 102),Z7047,(R u102 Z2383 102),(R u102 Z2383 102)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z660 79),(R (R Z5308 u84 84) u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1504,Z6340,Z1504,Z1504⟩,⟨(R u113 Z2632 113),Z7186,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3860,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z915 u90 90),(R Z5751 u120 120),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6710,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z2977,Z7611,Z2977,Z2977⟩⟩,⟨⟨(R u102 Z291 102),(R (R (R Z4814 u26 26) u72 72) u90 90),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1093,Z6032,Z1093,Z1093⟩,⟨Z2246,Z6878,Z2246,Z2246⟩,(R u127 Z3151 127)⟩,⟨⟨(R u79 Z557 79),(R (R Z5074 u26 26) u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1366,Z6188,Z1366,Z1366⟩,⟨(R Z2479 u40 40),Z7079,(R Z2479 u40 40),(R Z2479 u40 40)⟩,(R (R Z3316 u112 112) u120 120)⟩,⟨⟨Z702,(R Z5402 u106 106),Z702,Z702⟩,⟨(R Z1549 u90 90),Z6452,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R (R Z2695 u84 84) u120 120),Z7245,(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z3994 u26 26) u72 72) u90 90),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z973,(R (R Z5849 u106 106) u112 112),Z973,Z973⟩,⟨(R Z2104 u33 33),Z6747,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u63 Z3024 63),Z7662,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z406,(R (R (R Z4886 u72 72) u106 106) u120 120),Z406,Z406⟩,⟨(R Z1125 u88 88),Z6080,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2295,Z6905,Z2295,Z2295⟩,Z3196⟩,⟨⟨Z593,(R (R Z5174 u106 106) u112 112),Z593,Z593⟩,⟨Z1403,Z6228,Z1403,Z1403⟩,⟨(R u113 Z2531 113),Z7117,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3378⟩,⟨⟨Z722,(R Z5493 u106 106),Z722,Z722⟩,⟨(R Z1653 u88 88),Z6512,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2743 113),Z7295,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3701⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R (R Z4657 u106 106) u112 112),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R u24 Z989 24),Z5887,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R u34 Z2144 34),Z6774,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z3082,Z7719,Z3082,Z3082⟩⟩,⟨⟨Z455,(R (R Z4930 u84 84) u106 106),Z455,Z455⟩,⟨(R u24 Z1186 24),Z6112,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2347,Z6977,Z2347,Z2347⟩,Z3227⟩,⟨⟨Z614,(R (R (R Z5229 u26 26) u84 84) u90 90),Z614,Z614⟩,⟨Z1447,Z6278,Z1447,Z1447⟩,⟨(R u113 Z2568 113),Z7163,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3463⟩,⟨⟨(R u79 Z753 79),(R (R (R Z5538 u26 26) u90 90) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1786 u33 33) u36 36),Z6608,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R u63 Z2814 63),Z7342,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3763,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u15 Z762 15),(R (R (R (R Z5562 u26 26) u90 90) u103 103) u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1817 u103 103),Z6626,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u127 Z2847 127),Z7374,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z206 1),Z4705,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1048,Z5930,Z1048,Z1048⟩,⟨Z2149,Z6782,Z2149,Z2149⟩,⟨Z3091,Z7727,Z3091,Z3091⟩⟩,⟨⟨(R Z482 u26 26),(R Z4949 u120 120),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u24 Z1191 24),Z6126,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2354,Z7022,Z2354,Z2354⟩,(R u63 Z3241 63)⟩,⟨⟨(R u15 Z622 15),(R (R (R Z5234 u26 26) u84 84) u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1478,Z6290,Z1478,Z1478⟩,⟨(R u113 Z2576 113),Z7169,(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3817,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5601 u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1893 u33 33) u38 38),Z6688,(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨(R u113 Z2940 113),Z7474,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z261,(R (R (R Z4780 u72 72) u84 84) u112 112),Z261,Z261⟩,⟨Z1081,Z6000,Z1081,Z1081⟩,⟨Z2217,Z6835,Z2217,Z2217⟩,⟨Z3117,Z7850,Z3117,Z3117⟩⟩,⟨⟨(R u15 Z524 15),(R Z5041 u106 106),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1260 u26 26),Z6166,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7052,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3263 127)⟩,⟨⟨Z680,(R (R Z5327 u26 26) u90 90),Z680,Z680⟩,⟨Z1528,Z6404,Z1528,Z1528⟩,⟨Z2647,Z7223,Z2647,Z2647⟩,Z3578⟩⟩,⟨⟨⟨Z88,Z3868,Z88,Z88⟩,⟨Z940,(R (R Z5828 u103 103) u112 112),Z940,Z940⟩,⟨Z1990,Z6727,Z1990,Z1990⟩,⟨(R Z2990 u26 26),Z7623,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R Z4821 u26 26) u72 72) u90 90),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1108,Z6044,Z1108,Z1108⟩,⟨Z2255,Z6884,Z2255,Z2255⟩,(R u127 Z3163 127)⟩,⟨⟨Z576,(R (R (R Z5108 u26 26) u90 90) u106 106),Z576,Z576⟩,⟨Z1382,Z6202,Z1382,Z1382⟩,⟨(R u49 Z2517 49),Z7101,(R u49 Z2517 49),(R u49 Z2517 49)⟩,Z3322⟩,⟨⟨Z709,(R Z5414 u112 112),Z709,Z709⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6476,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2707 49),Z7278,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4225 u84 84) u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z978,(R Z5858 u112 112),Z978,Z978⟩,⟨Z2125,Z6758,Z2125,Z2125⟩,⟨(R u127 Z3049 127),Z7678,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4892 u72 72),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u24 Z1130 24),Z6090,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2304,Z6920,Z2304,Z2304⟩,Z3201⟩,⟨⟨Z602,(R (R (R Z5194 u26 26) u84 84) u90 90),Z602,Z602⟩,⟨Z1414,Z6244,Z1414,Z1414⟩,⟨Z2541,Z7125,Z2541,Z2541⟩,Z3418⟩,⟨⟨(R u15 Z741 15),(R Z5507 u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6526,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2774 u38 38),Z7305,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3771,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z768 15),(R (R (R (R Z5569 u26 26) u90 90) u106 106) u120 120),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u100 Z1852 100),Z6660,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u24 Z2863 24),Z7389,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u1 Z213 1),(R (R (R Z4737 u26 26) u72 72) u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1057,Z5956,Z1057,Z1057⟩,⟨(R u34 Z2153 34),Z6813,(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨Z3097,Z7812,Z3097,Z3097⟩⟩,⟨⟨Z486,(R (R Z4973 u26 26) u90 90),Z486,Z486⟩,⟨(R u24 Z1196 24),Z6138,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2361,Z7031,Z2361,Z2361⟩,(R u127 Z3250 127)⟩,⟨⟨(R u79 Z646 79),(R (R (R Z5294 u84 84) u106 106) u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1494,Z6320,Z1494,Z1494⟩,⟨(R u49 Z2596 49),Z7176,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3842,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z887,(R (R Z5725 u103 103) u106 106),Z887,Z887⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6696,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u113 Z2952 113),Z7484,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z271 u38 38),(R Z4786 u72 72),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1085,Z6018,Z1085,Z1085⟩,⟨Z2237,Z6869,Z2237,Z2237⟩,Z3121⟩,⟨⟨(R u79 Z543 79),(R Z5047 u112 112),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1283 u90 90),Z6171,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7059,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u63 Z3269 63)⟩,⟨⟨Z688,(R (R Z5335 u26 26) u90 90),Z688,Z688⟩,⟨Z1536,Z6432,Z1536,Z1536⟩,⟨Z2665,Z7232,Z2665,Z2665⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3878,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z964 u84 84),(R Z5841 u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2084,Z6732,Z2084,Z2084⟩,⟨(R Z3012 u106 106),Z7631,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u79 Z340 79),(R (R (R Z4825 u26 26) u72 72) u90 90),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1112,Z6056,Z1112,Z1112⟩,⟨Z2265,Z6890,Z2265,Z2265⟩,Z3177⟩,⟨⟨Z581,(R (R (R Z5112 u26 26) u90 90) u120 120),Z581,Z581⟩,⟨Z1392,Z6214,Z1392,Z1392⟩,⟨(R u49 (R Z2524 u33 33) 49),Z7109,(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,Z3352⟩,⟨⟨Z715,(R (R Z5419 u26 26) u90 90),Z715,Z715⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6486,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2724,Z7285,Z2724,Z2724⟩,Z3663⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R (R Z4410 u26 26) u90 90) u120 120),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u24 Z982 24),(R Z5865 u112 112),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R Z2134 u106 106),Z6763,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3057 127),Z7682,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4899 u72 72) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1174,Z6098,Z1174,Z1174⟩,⟨Z2318,Z6930,Z2318,Z2318⟩,Z3220⟩,⟨⟨Z606,(R Z5206 u84 84),Z606,Z606⟩,⟨Z1439,Z6250,Z1439,Z1439⟩,⟨(R u49 Z2545 49),Z7150,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3437⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5518 u26 26) u90 90) u120 120),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),Z6572,(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38)⟩,⟨(R Z2778 u38 38),Z7329,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3794,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z810 u72 72) u112 112),(R (R (R Z5574 u26 26) u90 90) u120 120),(R (R Z810 u72 72) u112 112),(R (R Z810 u72 72) u112 112)⟩,⟨(R u104 (R u100 Z1862 100) 104),Z6670,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R Z2880 u40 40),Z7395,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4757 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1072,Z5966,Z1072,Z1072⟩,⟨Z2189,Z6818,Z2189,Z2189⟩,⟨Z3106,Z7836,Z3106,Z3106⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R (R Z4978 u26 26) u90 90),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨(R u24 Z1200 24),Z6150,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R Z2370 u38 38),Z7037,(R Z2370 u38 38),(R Z2370 u38 38)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z657 79),(R (R Z5299 u84 84) u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1500,Z6334,Z1500,Z1500⟩,⟨(R u113 Z2621 113),Z7183,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3519⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3849,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5740 u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u102 Z1959 102),Z6704,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u113 Z2958 113),Z7585,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u102 Z282 102),(R (R Z4810 u72 72) u120 120),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u24 Z1089 24),Z6026,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2242,Z6874,Z2242,Z2242⟩,(R u63 Z3128 63)⟩,⟨⟨(R u79 Z551 79),(R (R (R Z5059 u26 26) u84 84) u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1341,Z6182,Z1341,Z1341⟩,⟨(R Z2476 u40 40),Z7067,(R Z2476 u40 40),(R Z2476 u40 40)⟩,(R u127 Z3291 127)⟩,⟨⟨Z693,(R (R Z5339 u26 26) u90 90),Z693,Z693⟩,⟨Z1546,Z6444,Z1546,Z1546⟩,⟨(R Z2671 u36 36),Z7236,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3883,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z969,(R Z5846 u106 106),Z969,Z969⟩,⟨Z2095,Z6743,Z2095,Z2095⟩,⟨(R (R Z3016 u90 90) u106 106),Z7640,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨Z364,(R (R Z4883 u72 72) u106 106),Z364,Z364⟩,⟨Z1122,Z6068,Z1122,Z1122⟩,⟨Z2278,Z6900,Z2278,Z2278⟩,Z3191⟩,⟨⟨Z589,(R Z5166 u103 103),Z589,Z589⟩,⟨Z1400,Z6222,Z1400,Z1400⟩,⟨(R u113 Z2528 113),Z7114,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3373⟩,⟨⟨Z719,(R (R Z5430 u26 26) u90 90),Z719,Z719⟩,⟨Z1629,Z6502,Z1629,Z1629⟩,⟨(R u113 Z2733 113),Z7289,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3686⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z4650 u106 106),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z986,Z5879,Z986,Z986⟩,⟨Z2140,Z6768,Z2140,Z2140⟩,⟨Z3071,Z7702,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z449 65),(R Z4918 u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1180 u88 88),Z6106,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2342,Z6968,Z2342,Z2342⟩,Z3224⟩,⟨⟨Z611,(R (R (R Z5223 u26 26) u84 84) u90 90),Z611,Z611⟩,⟨(R (R Z1444 u84 84) u90 90),Z6272,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u49 (R u34 Z2549 34) 49),Z7160,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,Z3456⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5529 u26 26) u90 90) u120 120),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1765,Z6592,Z1765,Z1765⟩,⟨(R u102 Z2798 102),Z7338,(R u102 Z2798 102),(R u102 Z2798 102)⟩,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3810,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R (R Z5581 u26 26) u90 90) u112 112) u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1871,Z6680,Z1871,Z1871⟩,⟨(R u49 Z2926 49),Z7426,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4772 u72 72) u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u24 Z1077 24),Z5980,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2204,Z6830,Z2204,Z2204⟩,⟨Z3111,Z7845,Z3111,Z3111⟩⟩,⟨⟨(R u15 Z513 15),(R Z5037 u106 106),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u24 Z1204 24),Z6158,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2384,Z7048,Z2384,Z2384⟩,(R u127 Z3258 127)⟩,⟨⟨Z669,(R (R Z5310 u84 84) u120 120),Z669,Z669⟩,⟨Z1510,Z6342,Z1510,Z1510⟩,⟨(R u113 Z2633 113),Z7187,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3861,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z917,(R (R Z5817 u103 103) u106 106),Z917,Z917⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6712,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z2979,Z7618,Z2979,Z2979⟩⟩,⟨⟨(R u102 Z292 102),(R (R (R Z4815 u26 26) u72 72) u90 90),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1094,Z6034,Z1094,Z1094⟩,⟨Z2248,Z6879,Z2248,Z2248⟩,(R u127 Z3152 127)⟩,⟨⟨Z565,(R Z5081 u106 106),Z565,Z565⟩,⟨Z1369,Z6190,Z1369,Z1369⟩,⟨(R u49 Z2509 49),Z7081,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3317⟩,⟨⟨Z703,(R Z5405 u120 120),Z703,Z703⟩,⟨Z1550,Z6460,Z1550,Z1550⟩,⟨Z2700,Z7260,Z2700,Z2700⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z3996 u26 26) u72 72) u90 90),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z974,(R (R Z5851 u106 106) u120 120),Z974,Z974⟩,⟨(R Z2105 u33 33),Z6748,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R u63 Z3025 63),Z7664,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4887 u72 72) u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1126 u88 88),Z6082,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2300,Z6912,Z2300,Z2300⟩,Z3197⟩,⟨⟨Z594,(R Z5176 u106 106),Z594,Z594⟩,⟨Z1404,Z6230,Z1404,Z1404⟩,⟨(R u113 Z2534 113),Z7119,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3380⟩,⟨⟨Z723,(R Z5496 u120 120),Z723,Z723⟩,⟨(R Z1654 u88 88),Z6518,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2744 113),Z7298,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3703⟩⟩,⟨⟨⟨Z194,(R (R Z4661 u106 106) u120 120),Z194,Z194⟩,⟨Z990,Z5890,Z990,Z990⟩,⟨(R u34 Z2145 34),Z6775,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨Z3085,Z7720,Z3085,Z3085⟩⟩,⟨⟨Z459,(R Z4931 u84 84),Z459,Z459⟩,⟨(R u24 Z1187 24),Z6118,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2348,Z6979,Z2348,Z2348⟩,Z3228⟩,⟨⟨Z615,(R (R (R Z5230 u26 26) u84 84) u90 90),Z615,Z615⟩,⟨Z1452,Z6280,Z1452,Z1452⟩,⟨(R u113 Z2569 113),Z7164,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3465⟩,⟨⟨(R u79 Z755 79),(R (R (R Z5539 u26 26) u90 90) u120 120),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1788 u33 33) u36 36),Z6612,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R u63 Z2815 63),Z7344,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3759⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26880 ok26880)
