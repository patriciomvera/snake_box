import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s30876 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 57349) (lf 57349)) (node (lf 1053944579064422538) (lf 7600923335263932383260) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 120410953375891) (lf 1004410478438940684) (lf 120410953375891) (lf 120410953375891)) (node (lf 13724918087124272185396) (lf 129752305074196) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 81000834017446539126980612) (lf 6641611572038928285712) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16443220149) (lf 981894675969933356) (lf 16443220149) (lf 16443220149)) (node (lf 136903762043081) (lf 1004421477313478724) (lf 136903762043081) (lf 136903762043081)) (node (lf 17248919773) (lf 7305793462074738245692) (lf 17248919773) (lf 17248919773))) (node (node (lf 10182981059645553156114) (lf 16107044908) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 11806492703664705601568) (lf 8265042163909842763828) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 106390194929471084095537184) (lf 311304) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3244301) (lf 1098987168515031110) (lf 3244301) (lf 3244301))) (node (node (lf 6936696433977169445004) (lf 119860458373196) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 99740291233317385855918146) (lf 918844280784126024) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040943819) (lf 7453331359479384997900) (lf 16040943819) (lf 16040943819)) (lf 3227973))) (node (node (node (lf 1089541) (lf 3219847) (lf 1089541) (lf 1089541)) (node (lf 16040452239) (lf 927827290783072284) (lf 16040452239) (lf 16040452239)) (node (lf 46734814781461) (lf 1004421474092253204) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986667575) (lf 12616957990) (lf 7986667575) (lf 7986667575))) (node (node (lf 1140973575) (lf 864770298930003984) (lf 1140973575) (lf 1140973575)) (node (lf 171531867521078) (lf 1117010363385823276) (lf 171531867521078) (lf 171531867521078)) (node (lf 138003542139083) (lf 1099000918181838922) (lf 138003542139083) (lf 138003542139083)) (node (lf 974959) (lf 8707773033276978577468) (lf 974959) (lf 974959))) (node (node (lf 14429642899) (lf 105565196386356) (lf 14429642899) (lf 14429642899)) (node (lf 97926681115941660810297348) (lf 9150449851752004452406) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942187) (lf 103361072824328) (lf 942187) (lf 942187)) (node (lf 3522845) (lf 134154915053656) (lf 3522845) (lf 3522845))) (node (node (lf 1564833) (lf 123159664394326) (lf 1564833) (lf 1564833)) (node (lf 1679437) (lf 8265123241897275113548) (lf 1679437) (lf 1679437)) (node (lf 15906676941) (lf 111060070252556) (lf 15906676941) (lf 15906676941)) (lf 3359055))) (node (node (node (lf 4765048839) (lf 9664036880) (lf 4765048839) (lf 4765048839)) (node (lf 102816619602099) (lf 927837185984806956) (lf 102816619602099) (lf 102816619602099)) (node (lf 48934106488855) (lf 1004413778987139114) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121032793) (lf 103365502009386) (lf 8121032793) (lf 8121032793))) (node (node (lf 7600842263877932630150) (lf 8265123208911926280208) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9224227824150619963546) (lf 864786791604420654) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332555767885) (lf 15839518828) (lf 53332555767885) (lf 53332555767885)) (node (lf 1958079) (lf 9002902928456405270596) (lf 1958079) (lf 1958079))) (node (node (lf 12550627475) (lf 117659958689846) (lf 12550627475) (lf 12550627475)) (node (lf 113812943986823) (lf 927843783457488954) (lf 113812943986823) (lf 113812943986823)) (node (lf 7852630117) (lf 14764703752) (lf 7852630117) (lf 7852630117)) (node (lf 3391789) (lf 1098997064119681112) (lf 3391789) (lf 3391789))) (node (node (lf 4362346513) (lf 1008892084880769052) (lf 4362346513) (lf 4362346513)) (node (lf 130306960629963) (lf 1117024657037197396) (lf 130306960629963) (lf 130306960629963)) (node (lf 1974385) (lf 990868890815528972) (lf 1974385) (lf 1974385)) (lf 3277145))) (node (node (node (lf 11476770955) (lf 7084252365015470014480) (lf 11476770955) (lf 11476770955)) (node (lf 3557187605) (lf 981886979388424236) (lf 3557187605) (lf 3557187605)) (node (lf 9076798001593970114710) (lf 105015306682418) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056411) (lf 7969939289228668715050) (lf 2056411) (lf 2056411))) (node (node (lf 10403094675) (lf 119857237147676) (lf 10403094675) (lf 10403094675)) (node (lf 12685107381) (lf 8043600170231632674868) (lf 12685107381) (lf 12685107381)) (node (lf 123709890863261) (lf 846753699786227720) (lf 123709890863261) (lf 123709890863261)) (node (lf 17248821441) (lf 972885278631592004) (lf 17248821441) (lf 17248821441))) (node (node (lf 85837127663781805736230924) (lf 12885590080) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 48933166964745) (lf 927847081992372288) (lf 48933166964745) (lf 48933166964745)) (node (lf 66528037642343) (lf 8117234002149041668108) (lf 66528037642343) (lf 66528037642343)) (lf 3309881)) (node (node (lf 15302295684) (lf 8043591149838238384156) (lf 15302295684) (lf 15302295684)) (node (lf 131405532717255) (lf 1564680) (lf 131405532717255) (lf 131405532717255)) (node (lf 7718199347) (lf 7305793440084505690132) (lf 7718199347) (lf 7718199347)) (lf 3162467)))) (node (node (node (node (lf 548869) (lf 3482023) (lf 548869) (lf 548869)) (node (lf 59927477723149) (lf 8855301932278463594524) (lf 59927477723149) (lf 59927477723149)) (node (lf 981902380672499858) (lf 14966423564) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712114419) (lf 945837292588253204) (lf 16712114419) (lf 16712114419))) (node (node (lf 112710479093899) (lf 7379508356586416799760) (lf 112710479093899) (lf 112710479093899)) (node (lf 3691405351) (lf 112155823800364) (lf 3691405351) (lf 3691405351)) (node (lf 136354476007638) (lf 1062972120760156228) (lf 136354476007638) (lf 136354476007638)) (node (lf 16443613373) (lf 7969876248729490063420) (lf 16443613373) (lf 16443613373))) (node (node (lf 99516339626131) (lf 102266258800686) (lf 99516339626131) (lf 99516339626131)) (node (lf 565315) (lf 927840484922605620) (lf 565315) (lf 565315)) (node (lf 123709890961569) (lf 891806189405683720) (lf 123709890961569) (lf 123709890961569)) (node (lf 3457297) (lf 129755928952906) (lf 3457297) (lf 3457297))) (node (node (lf 8117414155484147122316) (lf 13825114190) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 99740291233317385788735498) (lf 9150503904843137646664) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15772246187) (lf 7305793435686459179020) (lf 15772246187) (lf 15772246187)) (lf 3162439))) (node (node (node (lf 1409392645) (lf 3506559) (lf 1409392645) (lf 1409392645)) (node (lf 1433745) (lf 981870486714220572) (lf 1433745) (lf 1433745)) (node (lf 51133264076821) (lf 122608700391462) (lf 51133264076821) (lf 51133264076821)) (node (lf 16712130743) (lf 13153894438) (lf 16712130743) (lf 16712130743))) (node (node (lf 5301723147) (lf 900799095949033488) (lf 5301723147) (lf 5301723147)) (node (lf 94902964506261946789871642) (lf 7600869301964008489006) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 138003407855771) (lf 14496235583) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105591) (lf 12617318460) (lf 2105591) (lf 2105591))) (node (node (lf 963870385950048390) (lf 12080283700) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1026932878649893058) (lf 7379562422871689527354) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1990885) (lf 972885277557686280) (lf 1990885) (lf 1990885)) (node (lf 3490079) (lf 15838576744) (lf 3490079) (lf 3490079))) (node (node (lf 1564827) (lf 131956025983066) (lf 1564827) (lf 1564827)) (node (lf 59929625469003) (lf 981897974504915022) (lf 59929625469003) (lf 59929625469003)) (node (lf 7584211023) (lf 118756651761676) (lf 7584211023) (lf 7584211023)) (lf 3490127))) (node (node (node (lf 40133315338245) (lf 102264245534736) (lf 40133315338245) (lf 40133315338245)) (node (lf 133603213615283) (lf 918833285130780716) (lf 133603213615283) (lf 133603213615283)) (node (lf 119311441748167) (lf 1004418177033715754) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153058410315284696) (lf 7969876238833885413418) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1224996691971784712) (lf 9150666003643397701648) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 35738222026797) (lf 900815588623450158) (lf 35738222026797) (lf 35738222026797)) (node (lf 12839366271999406669900) (lf 1004421478253002834) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 8658034753) (lf 115461874925636) (lf 8658034753) (lf 8658034753))) (node (node (lf 14698373275) (lf 136351656640566) (lf 14698373275) (lf 14698373275)) (node (lf 118211393151111) (lf 9150566947541339553850) (lf 118211393151111) (lf 118211393151111)) (node (lf 15906676933) (lf 118754235842568) (lf 15906676933) (lf 15906676933)) (lf 3522861)) (node (node (lf 12953329821) (lf 6862972507520915324956) (lf 12953329821) (lf 12953329821)) (node (lf 121509793800333) (lf 9150666047623862812768) (lf 121509793800333) (lf 121509793800333)) (node (lf 1657386792662171752) (lf 1098955282677825548) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3178845))) (node (node (node (lf 11476885643) (lf 7895909104260166680592) (lf 11476885643) (lf 11476885643)) (node (lf 64324987412501) (lf 900825483422728236) (lf 64324987412501) (lf 64324987412501)) (node (lf 66526426882133) (lf 882810542942093372) (lf 66526426882133) (lf 66526426882133)) (node (lf 16846250203) (lf 1062942977796407338) (lf 16846250203) (lf 16846250203))) (node (node (lf 14161207443) (lf 11677319212) (lf 14161207443) (lf 14161207443)) (node (lf 12953559197) (lf 837768492375031860) (lf 12953559197) (lf 12953559197)) (node (lf 1826911) (lf 972854491231649800) (lf 1826911) (lf 1826911)) (node (lf 3219847) (lf 8707854102468317904964) (lf 3219847) (lf 3219847))) (node (node (lf 103914386186381) (lf 131954281152576) (lf 103914386186381) (lf 103914386186381)) (node (lf 57729259970569) (lf 9150512907644345892928) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282196222757368004680) (lf 882782497342275596) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3506491)) (node (node (lf 1400875) (lf 819740899725983772) (lf 1400875) (lf 1400875)) (node (lf 999912930287337614) (lf 122610042732552) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16443662547) (lf 8117450179329202356244) (lf 16443662547) (lf 16443662547)) (lf 3342691)))) (node (node (node (node (lf 1106053) (lf 3178869) (lf 1106053) (lf 1106053)) (node (lf 1351139265865949196) (lf 900805693018800156) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 51133264076883) (lf 1062954524816015372) (lf 51133264076883) (lf 51133264076883)) (node (lf 16712114357) (lf 972858890352525332) (lf 16712114357) (lf 16712114357))) (node (node (lf 112710479093893) (lf 8043591143241168617488) (lf 112710479093893) (lf 112710479093893)) (node (lf 1107989974220161174) (lf 1117004865827602476) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 51133398278219) (lf 14966898758) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153058959936815292) (lf 9002893916859104002108) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 98966516703378) (lf 113261375242286) (lf 98966516703378) (lf 98966516703378)) (node (lf 1614019) (lf 1008905279020630068) (lf 1614019) (lf 1614019)) (node (lf 1153045214564941984) (lf 1062942977795899400) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3195157) (lf 118761349382226) (lf 3195157) (lf 3195157))) (node (node (lf 270351) (lf 131955220676686) (lf 270351) (lf 270351)) (node (lf 120410282221707) (lf 9150566955237920948296) (lf 120410282221707) (lf 120410282221707)) (node (lf 62129722466349) (lf 7969876222341210996748) (lf 62129722466349) (lf 62129722466349)) (lf 3342663))) (node (node (node (lf 1155205) (lf 11677491246) (lf 1155205) (lf 1155205)) (node (lf 1974465) (lf 8265105201110486532124) (lf 1974465) (lf 1974465)) (node (lf 64327672045637) (lf 1826854) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577781943) (lf 1062958370958917670) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731956871) (lf 927820693713305616) (lf 9731956871) (lf 9731956871)) (node (lf 103916399648923) (lf 7600878309163263246382) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956382669815962) (lf 14765514844) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056439) (lf 8117540273311982485564) (lf 2056439) (lf 2056439))) (node (node (lf 3959660571) (lf 131953475846196) (lf 3959660571) (lf 3959660571)) (node (lf 1026932878448541828) (lf 8043645209526441345082) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1990891) (lf 13288128520) (lf 1990891) (lf 1990891)) (node (lf 3227943) (lf 8707836095766389784658) (lf 3227943) (lf 3227943))) (node (node (lf 1826967) (lf 136355548954736) (lf 1826967) (lf 1826967)) (node (lf 51132458639373) (lf 8855446074954330406990) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194343) (lf 134149814779916) (lf 16175194343) (lf 16175194343)) (lf 3227987))) (node (node (node (lf 1188989885118226438) (lf 113259361976336) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 133603213598867) (lf 1008905279020367916) (lf 133603213598867) (lf 133603213598867)) (node (lf 119311441649815) (lf 1062954526829281322) (lf 119311441649815) (lf 119311441649815)) (node (lf 140754200477912) (lf 8707755008982864412714) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 87970662170764) (lf 100066027552796) (lf 87970662170764) (lf 87970662170764)) (node (lf 33539064438813) (lf 8265069182209072152622) (lf 33539064438813) (lf 33539064438813)) (node (lf 12839366271999003951132) (lf 1099000918718709842) (lf 12839366271999003951132) (lf 12839366271999003951132)) (node (lf 2105593) (lf 129755526299716) (lf 2105593) (lf 2105593))) (node (node (lf 51129237020685) (lf 113262180548666) (lf 51129237020685) (lf 51129237020685)) (node (lf 8486430125394151096454) (lf 8265042170506912530496) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876165) (lf 129749620686856) (lf 1876165) (lf 1876165)) (lf 3506479)) (node (node (lf 15101075617) (lf 8264925057125391384604) (lf 15101075617) (lf 15101075617)) (node (lf 990904631520952460) (lf 14965587976) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16175194349) (lf 8707628896098669903892) (lf 16175194349) (lf 16175194349)) (lf 3318163))) (node (node (node (lf 1155085) (lf 9150287701274697891856) (lf 1155085) (lf 1155085)) (node (lf 64325524299797) (lf 963875879145439276) (lf 64325524299797) (lf 64325524299797)) (node (lf 53332287332425) (lf 945860937725395004) (lf 53332287332425) (lf 53332287332425)) (node (lf 16846332125) (lf 108863597101106) (lf 16846332125) (lf 16846332125))) (node (node (lf 7748434236364146507923) (lf 12885426220) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 516155) (lf 7379562419573154644020) (lf 516155) (lf 516155)) (node (lf 778319) (lf 846758097832804360) (lf 778319) (lf 778319)) (node (lf 3326211) (lf 8707773038774536716358) (lf 3326211) (lf 3326211))) (node (node (lf 121506840682645) (lf 117661166649416) (lf 121506840682645) (lf 121506840682645)) (node (lf 118760746303684) (lf 8855401031261475225664) (lf 118760746303684) (lf 118760746303684)) (node (lf 7315742795) (lf 76972793577484) (lf 7315742795) (lf 7315742795)) (lf 3408193)) (node (node (lf 90068884532266470469812234) (lf 7527109337371195686940) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1728595) (lf 134153237331976) (lf 1728595) (lf 1728595)) (node (lf 16846315731) (lf 108861583835156) (lf 16846315731) (lf 16846315731)) (lf 3309929)))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (node (lf 11142328850567594852366) (lf 9150485866255372320796) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51132995625029) (lf 860290892853379092) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147479) (lf 9003001981259928535060) (lf 8121147479) (lf 8121147479))) (node (node (lf 918820095354028164) (lf 837748701165731856) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 8120705079) (lf 119852807913516) (lf 8120705079) (lf 8120705079)) (node (lf 104576584825608357357895706) (lf 1004418179181199434) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153055660864929980) (lf 8707755018878469062716) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 3691175955) (lf 131953073193006) (lf 3691175955) (lf 3691175955)) (node (lf 1613893) (lf 8855446060660679245876) (lf 1613893) (lf 1613893)) (node (lf 942181) (lf 891816085010481160) (lf 942181) (lf 942181)) (node (lf 3326229) (lf 134154512400466) (lf 3326229) (lf 3326229))) (node (node (lf 86441664369572614215221262) (lf 15033172052) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8043708269824413548682) (lf 8265069198701746569292) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906726093) (lf 9002893890470824935436) (lf 15906726093) (lf 15906726093)) (lf 3244363))) (node (node (node (lf 1613957) (lf 16107044899) (lf 1613957) (lf 1613957)) (node (lf 63225878454323) (lf 9150593952646429409308) (lf 63225878454323) (lf 63225878454323)) (node (lf 102762974726248130400632900) (lf 129757338239014) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 66528306077785) (lf 852006) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 13892706443) (lf 1008885487811330064) (lf 13892706443) (lf 13892706443)) (node (lf 102816351084699) (lf 8264979110216524578862) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555816989) (lf 852063) (lf 53332555816989) (lf 53332555816989)) (node (lf 2023663) (lf 1062952873401057340) (lf 2023663) (lf 2023663))) (node (node (lf 10537361555) (lf 109963377180726) (lf 10537361555) (lf 10537361555)) (node (lf 98530627489893313900199942) (lf 7527172404258653405242) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1876069) (lf 13556596744) (lf 1876069) (lf 1876069)) (node (lf 3195179) (lf 990910672257384536) (lf 3195179) (lf 3195179))) (node (node (lf 1318945) (lf 900805692213264412) (lf 1318945) (lf 1318945)) (node (lf 12249124504285601103884) (lf 1080983764853276756) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16040911055) (lf 8117540246923703418892) (lf 16040911055) (lf 16040911055)) (lf 3408215))) (node (node (node (lf 5033271307) (lf 131951059927056) (lf 5033271307) (lf 5033271307)) (node (lf 1089973376486105234) (lf 900822184887795756) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 135804116066455) (lf 882810542271004722) (lf 135804116066455) (lf 135804116066455)) (node (lf 8255266875) (lf 120957688315946) (lf 8255266875) (lf 8255266875))) (node (node (lf 3422724115) (lf 112160655638556) (lf 3422724115) (lf 3422724115)) (node (lf 33538661785629) (lf 9150593962542034059310) (lf 33538661785629) (lf 33538661785629)) (node (lf 14832853197) (lf 129755190755432) (lf 14832853197) (lf 14832853197)) (node (lf 17249018097) (lf 945863680867319876) (lf 17249018097) (lf 17249018097))) (node (node (lf 85837127537679366701088780) (lf 136351925076026) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 48933166964805) (lf 8043699256020504772672) (lf 48933166964805) (lf 48933166964805)) (node (lf 6912794663) (lf 7305577262904345001996) (lf 6912794663) (lf 6912794663)) (lf 3309875)) (node (node (lf 417827) (lf 7379508363183486566428) (lf 417827) (lf 417827)) (node (lf 1062970472097415308) (lf 105015977410568) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7852679251) (lf 7231970434992514236436) (lf 7852679251) (lf 7852679251)) (lf 3473761))) (node (node (node (lf 42333143965709) (lf 900799095143497744) (lf 42333143965709) (lf 42333143965709)) (node (lf 12148170901) (lf 1116998268757737516) (lf 12148170901) (lf 12148170901)) (node (lf 103972048137830297584173128) (lf 13154902084) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 16846135485) (lf 129754318340146) (lf 16846135485) (lf 16846135485))) (node (node (lf 46731190509573) (lf 688172) (lf 46731190509573) (lf 46731190509573)) (node (lf 1564859) (lf 7896071253637961613364) (lf 1564859) (lf 1564859)) (node (lf 1827023) (lf 972858889278226440) (lf 1827023) (lf 1827023)) (node (lf 3227913) (lf 13288407110) (lf 3227913) (lf 3227913))) (node (node (lf 103914386137229) (lf 136352864600136) (lf 103914386137229) (lf 103914386137229)) (node (lf 14497161414) (lf 9150566950839874437184) (lf 14497161414) (lf 14497161414)) (node (lf 16040960235) (lf 97865930522636) (lf 16040960235) (lf 16040960235)) (lf 3522881)) (node (node (lf 102266259726474) (lf 8855274910680699322396) (lf 102266259726474) (lf 102266259726474)) (node (lf 102157552558725185994768402) (lf 1004400582834143244) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2007157) (lf 115458653700116) (lf 2007157) (lf 2007157)) (lf 3244397))))) (node (node (node (node (node (lf 90117) (lf 3375473) (lf 90117) (lf 90117)) (node (lf 33538124898317) (lf 864776895999770652) (lf 33538124898317) (lf 33538124898317)) (node (lf 133605092909203) (lf 1004411577950584844) (lf 133605092909203) (lf 133605092909203)) (node (lf 112434528969722038816768052) (lf 134150351650836) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 81000834017453136196747268) (lf 6862972500923845558288) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 16443154581) (lf 1008916274136809516) (lf 16443154581) (lf 16443154581)) (node (lf 136904298930377) (lf 1004423676336767044) (lf 136904298930377) (lf 136904298930377)) (node (lf 17248919741) (lf 7453367414664683094076) (lf 17248919741) (lf 17248919741))) (node (node (lf 10182981059645083369476) (lf 16643981356) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12953559201) (lf 918833285667848244) (lf 12953559201) (lf 12953559201)) (node (lf 12987084341976450695200) (lf 6979633160) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3293453) (lf 118760812511306) (lf 3293453) (lf 3293453))) (node (node (lf 8117288054694580748428) (lf 123158993305676) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 99739700883462732043010058) (lf 8043699260418551283784) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040943787) (lf 103363488743436) (lf 16040943787) (lf 16040943787)) (lf 3260741))) (node (node (node (lf 872488965) (lf 3416479) (lf 872488965) (lf 872488965)) (node (lf 131403384971407) (lf 8265069172313467502620) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327135158293) (lf 1062954525352886292) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130803) (lf 103361072824358) (lf 16712130803) (lf 16712130803))) (node (node (lf 3154255887) (lf 8265006115321614434320) (lf 3154255887) (lf 3154255887)) (node (lf 171531867521076) (lf 1117012562409111596) (lf 171531867521076) (lf 171531867521076)) (node (lf 121510733373595) (lf 14094426194) (lf 121510733373595) (lf 121510733373595)) (node (lf 909407) (lf 115461338054716) (lf 909407) (lf 909407))) (node (node (lf 12282159239) (lf 109963242962996) (lf 12282159239) (lf 12282159239)) (node (lf 97926681115943859833552900) (lf 8265042165009354391606) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 106994141370981130044981282) (lf 1062952873400696840) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359007) (lf 14764802140) (lf 3359007) (lf 3359007))) (node (node (lf 1826977) (lf 131955757547606) (lf 1826977) (lf 1826977)) (node (lf 51132458688581) (lf 8855446073854818779212) (lf 51132458688581) (lf 51132458688581)) (node (lf 1080994218402152652) (lf 8117477196528920117260) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3408207))) (node (node (node (lf 13355835527) (lf 95667175669776) (lf 13355835527) (lf 13355835527)) (node (lf 100617462112403) (lf 837768490630152236) (lf 100617462112403) (lf 100617462112403)) (node (lf 103367511432038939215151174) (lf 12819185706) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 113643749955258445950943320) (lf 7969840210036866383914) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1187857) (lf 8855419019271705673744) (lf 1187857) (lf 1187857)) (node (lf 9224227823600260169882) (lf 8265006131814288850990) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332555767837) (lf 16376127604) (lf 53332555767837) (lf 53332555767837)) (node (lf 9445859000902036996286) (lf 111063828348996) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14698111123) (lf 119858981978166) (lf 14698111123) (lf 14698111123)) (node (lf 127008023060679) (lf 981886979388637242) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315693637) (lf 851976) (lf 7315693637) (lf 7315693637)) (node (lf 3440941) (lf 9003074076237361938520) (lf 3440941) (lf 3440941))) (node (node (lf 6509830161) (lf 1080949679992438812) (lf 6509830161) (lf 6509830161)) (node (lf 121509793849485) (lf 9150566962934502342742) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129856946281) (lf 8707854071681992327180) (lf 62129856946281) (lf 62129856946281)) (lf 3359067))) (node (node (node (lf 13624254603) (lf 7379400270195359711248) (lf 13624254603) (lf 13624254603)) (node (lf 7852171315) (lf 1008908577555300396) (lf 7852171315) (lf 7852171315)) (node (lf 1777753) (lf 1062954527366152242) (lf 1777753) (lf 1777753)) (node (lf 2056379) (lf 8117540263416377835562) (lf 2056379) (lf 2056379))) (node (node (lf 12013707411) (lf 123155772080156) (lf 12013707411) (lf 12013707411)) (node (lf 12685107357) (lf 7084387492795500675124) (lf 12685107357) (lf 12685107357)) (node (lf 15101304989) (lf 882782497342062600) (lf 15101304989) (lf 15101304989)) (node (lf 3162371) (lf 8707836088069808390212) (lf 3162371) (lf 3162371))) (node (node (lf 86322065875085) (lf 117660629778496) (lf 86322065875085) (lf 86322065875085)) (node (lf 57729259986953) (lf 8043708263219759530048) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129454227529) (lf 666609717644263436) (lf 62129454227529) (lf 62129454227529)) (lf 3326265)) (node (node (lf 10846928735012479320070) (lf 8264952078723155656732) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 113813078204559) (lf 778248) (lf 113813078204559) (lf 113813078204559)) (node (lf 111830139851395719213236274) (lf 107762072190996) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 3228003)))) (node (node (node (node (lf 155655) (lf 3506545) (lf 155655) (lf 155655)) (node (lf 1351112876580225036) (lf 9150449837458353291292) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 1089988771729391762) (lf 1004418175020449804) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 136905641320629) (lf 8707809040083765051412) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 86321394720901) (lf 7527082309176361648144) (lf 86321394720901) (lf 86321394720901)) (node (lf 3691307031) (lf 963882476215304236) (lf 3691307031) (lf 3691307031)) (node (lf 136354006221000) (lf 1098986074036666436) (lf 136354006221000) (lf 136354006221000)) (node (lf 16443482301) (lf 8117450201319434911804) (lf 16443482301) (lf 16443482301))) (node (node (lf 99516339626117) (lf 105564793733166) (lf 99516339626117) (lf 99516339626117)) (node (lf 581699) (lf 8043708256622689763380) (lf 581699) (lf 581699)) (node (lf 1153045214564942040) (lf 11408850952) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3490065) (lf 134153975529546) (lf 3490065) (lf 3490065))) (node (node (lf 8117414157133615890572) (lf 117661569302606) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 120410416455883) (lf 981894675970031688) (lf 120410416455883) (lf 120410416455883)) (node (lf 9224444023324234301610) (lf 7453367388276404027404) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3211591))) (node (node (node (lf 4630618117) (lf 360483) (lf 4630618117) (lf 4630618117)) (node (lf 1974447) (lf 1008892084881096732) (lf 1974447) (lf 1974447)) (node (lf 64327403610181) (lf 122609103093798) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577880279) (lf 107759119400998) (lf 16577880279) (lf 16577880279))) (node (node (lf 5301723143) (lf 9150485859658302554128) (lf 5301723143) (lf 5301723143)) (node (lf 94905178124558541550665754) (lf 8043591159733843034158) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956933029675210) (lf 14497079384) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105583) (lf 129754989428796) (lf 2105583) (lf 2105583))) (node (node (lf 1269787) (lf 117659824472116) (lf 1269787) (lf 1269787)) (node (lf 918844288368394372) (lf 7527136375461634375738) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1925351) (lf 990899676335603720) (lf 1925351) (lf 1925351)) (node (lf 3522847) (lf 16375513192) (lf 3522847) (lf 3522847))) (node (node (lf 1826971) (lf 136354072559706) (lf 1826971) (lf 1826971)) (node (lf 51132458688525) (lf 1008919572671791182) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584210991) (lf 120955675049996) (lf 7584210991) (lf 7584210991)) (lf 3539279))) (node (node (node (lf 1188959098322862084) (lf 105562780467216) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 133602810945683) (lf 98961684070444) (lf 133602810945683) (lf 133602810945683)) (node (lf 135804250415315) (lf 1004421475568648234) (lf 135804250415315) (lf 135804250415315)) (node (lf 140754200477940) (lf 882798992432857130) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1224996691971768328) (lf 10469343260) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 35738222026781) (lf 9150485876150976970798) (lf 35738222026781) (lf 35738222026781)) (node (lf 105180088500219139439820828) (lf 1004423677276291154) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 8657969249) (lf 118760409858116) (lf 8657969249) (lf 8657969249))) (node (node (lf 8043618171440365453450) (lf 105565599039546) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 127008023044231) (lf 9150593969139103825978) (lf 127008023044231) (lf 127008023044231)) (node (lf 1941733) (lf 1062968266563715080) (lf 1941733) (lf 1941733)) (lf 3359023)) (node (node (lf 15100813469) (lf 7084333436405832597532) (lf 15100813469) (lf 15100813469)) (node (lf 130305886822541) (lf 14965792806) (lf 130305886822541) (lf 130305886822541)) (node (lf 1657395039200723052) (lf 9932423188) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3244381))) (node (node (node (lf 13624369291) (lf 8043483056850111528976) (lf 13624369291) (lf 13624369291)) (node (lf 4094074901) (lf 918839882200645676) (lf 4094074901) (lf 4094074901)) (node (lf 53332287348809) (lf 12819333180) (lf 53332287348809) (lf 53332287348809)) (node (lf 16846250171) (lf 103366038880306) (lf 16846250171) (lf 16846250171))) (node (node (lf 12013756563) (lf 12080021548) (lf 12013756563) (lf 12013756563)) (node (lf 12685058205) (lf 8043618184630142189620) (lf 12685058205) (lf 12685058205)) (node (lf 794719) (lf 990868890009567240) (lf 794719) (lf 794719)) (node (lf 3285391) (lf 9003002007648207601732) (lf 3285391) (lf 3285391))) (node (node (lf 121506572230797) (lf 136352327729216) (lf 121506572230797) (lf 121506572230797)) (node (lf 57730333745161) (lf 981890277923520576) (lf 57730333745161) (lf 57730333745161)) (node (lf 13282196226605860044872) (lf 9395552268) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3522875)) (node (node (lf 32438747504683) (lf 8264961085922410414108) (lf 32438747504683) (lf 32438747504683)) (node (lf 1071978770998050958) (lf 12818645000) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16443662515) (lf 882786897804951572) (lf 16443662515) (lf 16443662515)) (lf 3178857)))) (node (node (node (node (lf 1138821) (lf 3195253) (lf 1138821) (lf 1138821)) (node (lf 1433647) (lf 8043681221830785957916) (lf 1433647) (lf 1433647)) (node (lf 48933972369477) (lf 1062972117002059788) (lf 48933972369477) (lf 48933972369477)) (node (lf 136905641205941) (lf 8707836061681529323540) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 702640716170477700) (lf 8264952072126085890064) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 135252682399894) (lf 113255335444524) (lf 135252682399894) (lf 135252682399894)) (node (lf 67626206978123) (lf 1004421477447696454) (lf 67626206978123) (lf 67626206978123)) (node (lf 1153058959936684220) (lf 108864268189756) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 98966046916740) (lf 11677630510) (lf 98966046916740) (lf 98966046916740)) (node (lf 1630403) (lf 1080962874132299828) (lf 1630403) (lf 1630403)) (node (lf 1153045214564909216) (lf 11945787400) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3227925) (lf 120960372670546) (lf 3227925) (lf 3227925))) (node (node (lf 778273) (lf 136353267253326) (lf 778273) (lf 778273)) (node (lf 120410416439435) (lf 8855446071655795523656) (lf 120410416439435) (lf 120410416439435)) (node (lf 13429720636300764741676) (lf 8117450174931155845132) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3424585))) (node (node (node (lf 13221601413) (lf 13423370312) (lf 13221601413) (lf 13221601413)) (node (lf 1974417) (lf 8855401011470265925660) (lf 1974417) (lf 1974417)) (node (lf 51132995510293) (lf 122609640030246) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577650871) (lf 13556596774) (lf 16577650871) (lf 16577650871))) (node (node (lf 11745239183) (lf 8043708236831480463376) (lf 11745239183) (lf 11745239183)) (node (lf 138001394393267) (lf 7084387489496965791790) (lf 138001394393267) (lf 138001394393267)) (node (lf 1810525) (lf 14764728412) (lf 1810525) (lf 1810525)) (node (lf 2056431) (lf 972880880585080892) (lf 2056431) (lf 2056431))) (node (node (lf 6107144219) (lf 136351522422836) (lf 6107144219) (lf 6107144219)) (node (lf 1630279) (lf 8265006138411358617658) (lf 1630279) (lf 1630279)) (node (lf 1925315) (lf 972886377069330440) (lf 1925315) (lf 1925315)) (node (lf 3260711) (lf 9002984000946279481426) (lf 3260711) (lf 3260711))) (node (node (lf 1564815) (lf 810733698323677212) (lf 1564815) (lf 1564815)) (node (lf 59928551661581) (lf 981902372551442516) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194319) (lf 7969939272735994298380) (lf 16175194319) (lf 16175194319)) (lf 3277139))) (node (node (node (lf 1188989885118226436) (lf 9664364560) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 837769598330101906) (lf 837769590141796396) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 135804250415255) (lf 1099000916034355242) (lf 135804250415255) (lf 135804250415255)) (node (lf 140754200461528) (lf 8707773023381373927466) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 1204243) (lf 102265050841116) (lf 1204243) (lf 1204243)) (node (lf 35738221977645) (lf 9150512897748741242926) (lf 35738221977645) (lf 35738221977645)) (node (lf 123709890977997) (lf 1062972122102333528) (lf 123709890977997) (lf 123709890977997)) (node (lf 2105585) (lf 134153572876356) (lf 2105585) (lf 2105585))) (node (node (lf 51131384569877) (lf 12482936890) (lf 51131384569877) (lf 51131384569877)) (node (lf 8486466154191170060422) (lf 8855337980866691924032) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892455) (lf 134148204068872) (lf 1892455) (lf 1892455)) (lf 3162419)) (node (node (lf 1008911880453062800) (lf 6715425576528734748700) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1062962225558880396) (lf 105014769303560) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17248952557) (lf 97866467393556) (lf 17248952557) (lf 17248952557)) (lf 3375457))) (node (node (node (lf 15944059559947) (lf 810727101253910544) (lf 15944059559947) (lf 15944059559947)) (node (lf 12685058227) (lf 981890277923356716) (lf 12685058227) (lf 12685058227)) (node (lf 66526963769429) (lf 105015977771068) (lf 66526963769429) (lf 66526963769429)) (node (lf 16846332093) (lf 118759201898546) (lf 16846332093) (lf 16846332093))) (node (node (lf 1220629) (lf 13422362668) (lf 1220629) (lf 1220629)) (node (lf 516151) (lf 7527136372163099492404) (lf 516151) (lf 516151)) (node (lf 1843423) (lf 882786895388639240) (lf 1843423) (lf 1843423)) (node (lf 3350935) (lf 115462009143366) (lf 3350935) (lf 3350935))) (node (node (lf 103914654638221) (lf 119860189937736) (lf 103914654638221) (lf 103914654638221)) (node (lf 118760746303684) (lf 9150548936441364922432) (lf 118760746303684) (lf 118760746303684)) (node (lf 7315742763) (lf 93467883945996) (lf 7315742763) (lf 7315742763)) (lf 3440961)) (node (node (lf 102816082649227) (lf 7600896313666168111132) (lf 102816082649227) (lf 102816082649227)) (node (lf 50033618231379) (lf 134155384815624) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846315699) (lf 891794097059708948) (lf 16846315699) (lf 16846315699)) (lf 3342697)))) (node (node (node (node (lf 1204363) (lf 3424633) (lf 1204363) (lf 1204363)) (node (lf 11142328850567594819598) (lf 918820091528314908) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327672045651) (lf 12819005460) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121147447) (lf 1062930883168501780) (lf 8121147447) (lf 8121147447))) (node (node (lf 918820095555379332) (lf 8264979093723850162192) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 8120705077) (lf 123151745450028) (lf 8120705077) (lf 8120705077)) (node (lf 121510733439179) (lf 1004421477716131914) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056879) (lf 9002902924058358759484) (lf 1056879) (lf 1056879))) (node (node (lf 3691175943) (lf 136351119769646) (lf 3691175943) (lf 3691175943)) (node (lf 46734412161093) (lf 8264979114614571089974) (lf 46734412161093) (lf 46734412161093)) (node (lf 942183) (lf 12616957960) (lf 942183) (lf 942183)) (node (lf 3375389) (lf 120960775323736) (lf 3375389) (lf 3375389))) (node (node (lf 1319067) (lf 16107044948) (lf 1319067) (lf 1319067)) (node (lf 8634004080183119200394) (lf 981896874993287244) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175177957) (lf 108861046964236) (lf 16175177957) (lf 16175177957)) (lf 3260747))) (node (node (node (lf 1543577607) (lf 16107044931) (lf 1543577607) (lf 1543577607)) (node (lf 63225878437907) (lf 9150666010240467468316) (lf 63225878437907) (lf 63225878437907)) (node (lf 102762974726248130400518164) (lf 134155384815654) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8121131113) (lf 15838576678) (lf 8121131113) (lf 8121131113))) (node (node (lf 11745222791) (lf 1116971880478834704) (lf 11745222791) (lf 11745222791)) (node (lf 138001260109995) (lf 8855274920576303972398) (lf 138001260109995) (lf 138001260109995)) (node (lf 51133398294605) (lf 1826920) (lf 51133398294605) (lf 51133398294605)) (node (lf 2023647) (lf 1098981670956892220) (lf 2023647) (lf 2023647))) (node (node (lf 10537361547) (lf 112162400469046) (lf 10537361547) (lf 10537361547)) (node (lf 98531217821732469624815622) (lf 900822185693216826) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315726437) (lf 1062960569982205960) (lf 7315726437) (lf 7315726437)) (node (lf 3244331) (lf 8707854113463434182744) (lf 3244331) (lf 3244331))) (node (node (lf 2214830097) (lf 918820090991181852) (lf 2214830097) (lf 2214830097)) (node (lf 121509793849541) (lf 1117012562409111636) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040911023) (lf 972854492306014220) (lf 16040911023) (lf 16040911023)) (lf 3424599))) (node (node (node (lf 5033517067) (lf 136349106503696) (lf 5033517067) (lf 5033517067)) (node (lf 1089973376620322962) (lf 918836583665713196) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 9076798002144061571270) (lf 1004410480989077554) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8255135803) (lf 11409358890) (lf 8255135803) (lf 8255135803))) (node (node (lf 5570207763) (lf 113260167282716) (lf 5570207763) (lf 5570207763)) (node (lf 106115557187765) (lf 7084369478396991160372) (lf 106115557187765) (lf 106115557187765)) (node (lf 121510733389981) (lf 134153237332072) (lf 121510733389981) (lf 121510733389981)) (node (lf 17249018081) (lf 8707809066472044118084) (lf 17249018081) (lf 17249018081))) (node (node (lf 85837127663781805736280084) (lf 109964048269376) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 57729259987013) (lf 8265060184905422045248) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911047) (lf 81373255860236) (lf 16040911047) (lf 16040911047)) (lf 3326259)) (node (node (lf 1482885) (lf 7600869292068403839004) (lf 1482885) (lf 1482885)) (node (lf 43435743043599) (lf 122608163454984) (lf 43435743043599) (lf 43435743043599)) (node (lf 7852679219) (lf 103364025614356) (lf 7852679219) (lf 7852679219)) (lf 3490145))) (node (node (node (lf 42334217707533) (lf 79170474704912) (lf 42334217707533) (lf 42334217707533)) (node (lf 16443154611) (lf 918844280247222316) (lf 16443154611) (lf 16443154611)) (node (lf 12691792317210438565960) (lf 13154115652) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 17248985325) (lf 134152364916786) (lf 17248985325) (lf 17248985325))) (node (node (lf 46732801187861) (lf 14362001452) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564855) (lf 8043645206227906461748) (lf 1564855) (lf 1564855)) (node (lf 1843297) (lf 990873288056143880) (lf 1843297) (lf 1843297)) (node (lf 3260681) (lf 134153707094086) (lf 3260681) (lf 3260681))) (node (node (lf 121506572181645) (lf 113263388508236) (lf 121506572181645) (lf 121506572181645)) (node (lf 14497161412) (lf 8855446067257749012544) (lf 14497161412) (lf 14497161412)) (node (lf 16846266603) (lf 8117369110137863028748) (lf 16846266603) (lf 16846266603)) (lf 3547567)) (node (node (lf 128655344124075) (lf 9150422815860589019164) (lf 128655344124075) (lf 128655344124075)) (node (lf 102158438020455122562727954) (lf 860290892316508172) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 66528305913909) (lf 118757188632596) (lf 66528305913909) (lf 66528305913909)) (lf 3260781))))) (node (node (node (node (node (lf 155653) (lf 3408241) (lf 155653) (lf 155653)) (node (lf 59927477723179) (lf 8043645193033766928412) (lf 59927477723179) (lf 59927477723179)) (node (lf 133605361344659) (lf 12818939916) (lf 133605361344659) (lf 133605361344659)) (node (lf 13724904574675183108148) (lf 7969939277134040809492) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 86321394720907) (lf 6862999522521609830416) (lf 86321394720907) (lf 86321394720907)) (node (lf 1098981675319574676) (lf 1080973869248479276) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1117015867454570696) (lf 107764958167108) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 17248788669) (lf 107764756545596) (lf 17248788669) (lf 17248788669))) (node (node (lf 83418980840616371454885892) (lf 98967723868206) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 17248559293) (lf 8043699249423435006004) (lf 17248559293) (lf 17248559293)) (node (lf 12987084341976450662432) (lf 129749620146184) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3326221) (lf 120959835799626) (lf 3326221) (lf 3326221))) (node (node (lf 8117414157133615939732) (lf 131955086458956) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 99740291179273090748661770) (lf 8265060189303468556360) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846250187) (lf 7969840193544191967244) (lf 16846250187) (lf 16846250187)) (lf 3293509))) (node (node (node (lf 1409359877) (lf 3359103) (lf 1409359877) (lf 1409359877)) (node (lf 1071961176664260750) (lf 9150512887853136592924) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51133264076869) (lf 1099000914557960212) (lf 51133264076869) (lf 51133264076869)) (node (lf 16712130791) (lf 1098981670956531750) (lf 16712130791) (lf 16712130791))) (node (node (lf 5301739535) (lf 8855301925681393827856) (lf 5301739535) (lf 5301739535)) (node (lf 1531963) (lf 1117015860944044076) (lf 1531963) (lf 1531963)) (node (lf 138003407855819) (lf 14093639762) (lf 138003407855819) (lf 138003407855819)) (node (lf 115457138689183988937637950) (lf 118759872987196) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14429642887) (lf 112162266251316) (lf 14429642887) (lf 14429642887)) (node (lf 125907840344261) (lf 1116992771199762486) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892581) (lf 891820483057057800) (lf 1892581) (lf 1892581)) (node (lf 3408159) (lf 129757136912476) (lf 3408159) (lf 3408159))) (node (node (lf 1269911) (lf 136353804124246) (lf 1269911) (lf 1269911)) (node (lf 59928551710789) (lf 9150593979034708475980) (lf 59928551710789) (lf 59928551710789)) (node (lf 1957999) (lf 8707773006888699510796) (lf 1957999) (lf 1957999)) (lf 3440975))) (node (node (node (lf 13355901063) (lf 98965710602256) (lf 13355901063) (lf 13355901063)) (node (lf 133602945179827) (lf 864790088797028396) (lf 133602945179827) (lf 133602945179827)) (node (lf 103367511432038939215151126) (lf 11409285162) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775554777) (lf 7305793452179133595690) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1224988445433233416) (lf 8855446040869469945872) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1548349) (lf 7527172397661583638574) (lf 1548349) (lf 1548349)) (node (lf 53332555702301) (lf 16375513183) (lf 53332555702301) (lf 53332555702301)) (node (lf 8658034801) (lf 8117477227315245695044) (lf 8658034801) (lf 8658034801))) (node (node (lf 12550627467) (lf 123157516910646) (lf 12550627467) (lf 12550627467)) (node (lf 118210990497927) (lf 1008908577555513402) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852564549) (lf 15838576648) (lf 7852564549) (lf 7852564549)) (node (lf 3457325) (lf 1099008059235991656) (lf 3457325) (lf 3457325))) (node (node (lf 6510092321) (lf 1116978477548273692) (lf 6510092321) (lf 6510092321)) (node (lf 130305886871693) (lf 8855446081551400173658) (lf 130305886871693) (lf 130305886871693)) (node (lf 70926084186217) (lf 9003001976861882023948) (lf 70926084186217) (lf 70926084186217)) (lf 3391835))) (node (node (node (lf 11476787339) (lf 7600761199080276983824) (lf 11476787339) (lf 11476787339)) (node (lf 33538661834773) (lf 1080966172666970156) (lf 33538661834773) (lf 33538661834773)) (node (lf 53332287348821) (lf 1062972119552196658) (lf 53332287348821) (lf 53332287348821)) (node (lf 16846315739) (lf 972870984980430890) (lf 16846315739) (lf 16846315739))) (node (node (lf 14161191059) (lf 131951865233436) (lf 14161191059) (lf 14161191059)) (node (lf 106115557138589) (lf 7527109350565335220276) (lf 106115557138589) (lf 106115557138589)) (node (lf 14832738461) (lf 891789696731021320) (lf 14832738461) (lf 14832738461)) (node (lf 3187075) (lf 9002983993249698086980) (lf 3187075) (lf 3187075))) (node (node (lf 103914386186389) (lf 119859653066816) (lf 103914386186389) (lf 103914386186389)) (node (lf 57730333745221) (lf 8265069192104676802624) (lf 57730333745221) (lf 57730333745221)) (node (lf 66528037642313) (lf 8707529812508821061644) (lf 66528037642313) (lf 66528037642313)) (lf 3359035)) (node (node (lf 10847144907794593103878) (lf 8855247889082935050268) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 131405532684431) (lf 1826824) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577896691) (lf 7748515297854340235284) (lf 16577896691) (lf 16577896691)) (lf 3260771)))) (node (node (node (node (lf 155659) (lf 3539313) (lf 155659) (lf 155659)) (node (lf 1351139265865949226) (lf 7527172387765978988572) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 1089990970752647314) (lf 1004421473555382284) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16443662517) (lf 9002956945263654748180) (lf 16443662517) (lf 16443662517))) (node (node (lf 112709673787525) (lf 7600869285471334072336) (lf 112709673787525) (lf 112709673787525)) (node (lf 104465887019158) (lf 981896874993221676) (lf 104465887019158) (lf 104465887019158)) (node (lf 1117015867454570696) (lf 1099000917779185732) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 15906611389) (lf 882808888037507132) (lf 15906611389) (lf 15906611389))) (node (node (lf 810733704834072708) (lf 109962840309806) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 614467) (lf 8265069185507607035956) (lf 614467) (lf 614467)) (node (lf 1013431976714764448) (lf 972870983906312200) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3522833) (lf 8707836091368343273546) (lf 3522833) (lf 3522833))) (node (node (lf 270363) (lf 119860592590926) (lf 270363) (lf 270363)) (node (lf 129206509478091) (lf 1080973869248577608) (lf 129206509478091) (lf 129206509478091)) (node (lf 1941613) (lf 107761535320076) (lf 1941613) (lf 1941613)) (lf 3227975))) (node (node (node (lf 4630683653) (lf 548908) (lf 4630683653) (lf 4630683653)) (node (lf 12953444497) (lf 1080949679992766492) (lf 12953444497) (lf 12953444497)) (node (lf 48933972254741) (lf 1564710) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577880247) (lf 13288128550) (lf 16577880247) (lf 16577880247))) (node (node (lf 5301985295) (lf 918813494458548240) (lf 5301985295) (lf 5301985295)) (node (lf 94905178124558541550600218) (lf 8264952088618760306734) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956933029675162) (lf 14496292952) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105567) (lf 134153036005436) (lf 2105567) (lf 2105567))) (node (node (lf 1946378259) (lf 119858847760436) (lf 1946378259) (lf 1946378259)) (node (lf 8412634141899923931268) (lf 7600923351756606799930) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990887) (lf 1062957271447273480) (lf 1990887) (lf 1990887)) (node (lf 3162407) (lf 134156257230956) (lf 3162407) (lf 3162407))) (node (node (lf 1237135) (lf 131956428636256) (lf 1237135) (lf 1237135)) (node (lf 59928551710733) (lf 1117005965339295822) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449731119) (lf 9396092940) (lf 7449731119) (lf 7449731119)) (lf 3162451))) (node (node (node (lf 9740205138888510980100) (lf 109960827043856) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 102816619585683) (lf 963869282075574316) (lf 102816619585683) (lf 102816619585683)) (node (lf 119311441748119) (lf 1004423674591936554) (lf 119311441748119) (lf 119311441748119)) (node (lf 1153058410315284696) (lf 108863060230186) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 9731956877) (lf 95667980976156) (lf 9731956877) (lf 9731956877)) (node (lf 33539064504365) (lf 7896134300734210031662) (lf 33539064504365) (lf 33539064504365)) (node (lf 12839366271999406604316) (lf 1062964973599031378) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 8657969217) (lf 120959433146436) (lf 8657969217) (lf 8657969217))) (node (node (lf 1286173) (lf 109963645616186) (lf 1286173) (lf 1286173)) (node (lf 8486466157489772093634) (lf 7527172407557188288576) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16443547845) (lf 1098997064119549960) (lf 16443547845) (lf 16443547845)) (lf 3408175)) (node (node (lf 12953329809) (lf 7379481341585722294300) (lf 12953329809) (lf 12953329809)) (node (lf 130306960629901) (lf 105012755791880) (lf 130306960629901) (lf 130306960629901)) (node (lf 1657395039200723048) (lf 6567806583544469602324) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3277149))) (node (node (node (lf 13624500363) (lf 8264843985735028801552) (lf 13624500363) (lf 13624500363)) (node (lf 7852236853) (lf 927847081589604396) (lf 7852236853) (lf 7852236853)) (node (lf 66526963769431) (lf 12617244732) (lf 66526963769431) (lf 66526963769431)) (node (lf 16846119099) (lf 107764085456946) (lf 16846119099) (lf 16846119099))) (node (node (lf 14161240211) (lf 12214255660) (lf 14161240211) (lf 14161240211)) (node (lf 864795044787683484) (lf 8264979113515059462196) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 778331) (lf 76972793364488) (lf 778331) (lf 778331)) (node (lf 3293443) (lf 1062957271447568452) (lf 3293443) (lf 3293443))) (node (node (lf 88521223348365) (lf 112163608428616) (lf 88521223348365) (lf 88521223348365)) (node (lf 12101532535098123534404) (lf 1008911876090396736) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 13282196226605860028488) (lf 972854491231862796) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3350935)) (node (node (lf 25841543503883) (lf 7084387479601361141788) (lf 25841543503883) (lf 25841543503883)) (node (lf 1071978770998018190) (lf 129755190755336) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577880275) (lf 8707745989688981749780) (lf 16577880275) (lf 16577880275)) (lf 3211625)))) (node (node (node (node (lf 1204357) (lf 3277173) (lf 1204357) (lf 1204357)) (node (lf 25841409253391) (lf 8265042150715703230492) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327403610195) (lf 1099000914021089292) (lf 64327403610195) (lf 64327403610195)) (node (lf 16443547829) (lf 9002983966861419020308) (lf 16443547829) (lf 16443547829))) (node (node (lf 918813498284261508) (lf 8855247882485865283600) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4362526773) (lf 981897974504865836) (lf 4362526773) (lf 4362526773)) (node (lf 51133398212635) (lf 13556768842) (lf 51133398212635) (lf 51133398212635)) (node (lf 1153058959399813308) (lf 7969885255928744820796) (lf 1153058959399813308) (lf 1153058959399813308))) (node (node (lf 810733704834072708) (lf 119858445107246) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1663171) (lf 8265105214304626065460) (lf 1663171) (lf 1663171)) (node (lf 843877) (lf 97863514603528) (lf 843877) (lf 843877)) (node (lf 3277077) (lf 14093713490) (lf 3277077) (lf 3277077))) (node (node (lf 221199) (lf 14362001492) (lf 221199) (lf 221199)) (node (lf 129206509461643) (lf 9150593976835685220424) (lf 129206509461643) (lf 129206509461643)) (node (lf 16175177963) (lf 882782499758440460) (lf 16175177963) (lf 16175177963)) (lf 3162443))) (node (node (node (lf 1220741) (lf 13825064995) (lf 1220741) (lf 1220741)) (node (lf 131954281660560) (lf 8265123215508996046876) (lf 131954281660560) (lf 131954281660560)) (node (lf 64327672045589) (lf 122610042732582) (lf 64327672045589) (lf 64327672045589)) (node (lf 9150697582724241866934) (lf 14496235558) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13892722831) (lf 8265069165716397735952) (lf 13892722831) (lf 13892722831)) (node (lf 103916399583387) (lf 7600896323561772761134) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332555817045) (lf 14967079004) (lf 53332555817045) (lf 53332555817045)) (node (lf 2056415) (lf 8707836083671761879100) (lf 2056415) (lf 2056415))) (node (node (lf 3959644179) (lf 102266795671606) (lf 3959644179) (lf 3959644179)) (node (lf 47834058006599) (lf 8855301948771138011194) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990851) (lf 1062958370958917640) (lf 1990851) (lf 1990851)) (node (lf 3309863) (lf 990907373722501202) (lf 3309863) (lf 3309863))) (node (node (lf 1826959) (lf 837755296490553372) (lf 1826959) (lf 1826959)) (node (lf 59929625468941) (lf 1117010363385823316) (lf 59929625468941) (lf 59929625468941)) (node (lf 16040943823) (lf 8117513225325939146764) (lf 16040943823) (lf 16040943823)) (lf 3391829))) (node (node (node (lf 1138699) (lf 119856431841296) (lf 1138699) (lf 1138699)) (node (lf 1089973376620331187) (lf 864791188308672556) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 135804116164807) (lf 860290894866645042) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056315) (lf 115460130095146) (lf 2056315) (lf 2056315))) (node (node (lf 1543675923) (lf 105563585773596) (lf 1543675923) (lf 1543675923)) (node (lf 35738221977629) (lf 981880382318870574) (lf 35738221977629) (lf 35738221977629)) (node (lf 15101305051) (lf 1099000919121363032) (lf 15101305051) (lf 15101305051)) (node (lf 2105569) (lf 7969939303522319876164) (lf 2105569) (lf 2105569))) (node (node (lf 51131384569869) (lf 123157785346106) (lf 51131384569869) (lf 51131384569869)) (node (lf 8486466157489704943750) (lf 9150485886046581620800) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7047274567) (lf 6567707499954620760076) (lf 7047274567) (lf 7047274567)) (lf 3195187)) (node (node (lf 319523) (lf 6862999529118679597084) (lf 319523) (lf 319523)) (node (lf 1062970472097464460) (lf 122606955347976) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 140753663541484) (lf 7969795161945964691476) (lf 140753663541484) (lf 140753663541484)) (lf 3408225))) (node (node (node (lf 15944059559941) (lf 837748699420786704) (lf 15944059559941) (lf 15944059559941)) (node (lf 103915996995733) (lf 1008911876090232876) (lf 103915996995733) (lf 103915996995733)) (node (lf 66526426865737) (lf 1062954528037240892) (lf 66526426865737) (lf 66526426865737)) (node (lf 16846266589) (lf 120958225186866) (lf 16846266589) (lf 16846266589))) (node (node (lf 29139004465171) (lf 13690830892) (lf 29139004465171) (lf 29139004465171)) (node (lf 516143) (lf 7600923348458071916596) (lf 516143) (lf 516143)) (node (lf 1827035) (lf 891794094777597960) (lf 1827035) (lf 1827035)) (node (lf 3178761) (lf 118760544075846) (lf 3178761) (lf 3178761))) (node (node (lf 121506840682637) (lf 123158724870216) (lf 121506840682637) (lf 121506840682637)) (node (lf 13490503876) (lf 8265123235300205346880) (lf 13490503876) (lf 13490503876)) (node (lf 7449960523) (lf 7969759128750899150860) (lf 7449960523) (lf 7449960523)) (lf 3473729)) (node (node (lf 129205167055019) (lf 837755298235498524) (lf 129205167055019) (lf 129205167055019)) (node (lf 50033618214931) (lf 1004384090159480844) (lf 50033618214931) (lf 50033618214931)) (node (lf 16309182643) (lf 8707754996888236507156) (lf 16309182643) (lf 16309182643)) (lf 3178861)))) (node (node (node (node (lf 1597579) (lf 3449251) (lf 1597579) (lf 1597579)) (node (lf 11745452175) (lf 8043699236229295472668) (lf 11745452175) (lf 11745452175)) (node (lf 51132995624981) (lf 9932890132) (lf 51132995624981) (lf 51132995624981)) (node (lf 7986896983) (lf 1062942977795899430) (lf 7986896983) (lf 7986896983))) (node (node (lf 1171471) (lf 7527136352371890192400) (lf 1171471) (lf 1171471)) (node (lf 171528109342772) (lf 131948912214060) (lf 171528109342772) (lf 171528109342772)) (node (lf 138003542139091) (lf 1062960575552520266) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056863) (lf 111063291478076) (lf 1056863) (lf 1056863))) (node (node (lf 5838921751) (lf 100067638165556) (lf 5838921751) (lf 5838921751)) (node (lf 97926681115943860034904130) (lf 8043645207327418089526) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 843843) (lf 972880879511109640) (lf 843843) (lf 843843)) (node (lf 3391773) (lf 14496366680) (lf 3391773) (lf 3391773))) (node (node (lf 1319063) (lf 16643981396) (lf 1319063) (lf 1319063)) (node (lf 8634058123378647646346) (lf 1008918473160163404) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 132507057823949) (lf 891789699013197836) (lf 132507057823949) (lf 132507057823949)) (lf 3293515))) (node (node (node (lf 2617319431) (lf 136347495268387) (lf 2617319431) (lf 2617319431)) (node (lf 92487031301390908245950482) (lf 837765192095219756) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1761367) (lf 1004410480452206634) (lf 1761367) (lf 1761367)) (node (lf 8121131097) (lf 16375513126) (lf 8121131097) (lf 8121131097))) (node (node (lf 13892706439) (lf 8265105194513416765456) (lf 13892706439) (lf 13892706439)) (node (lf 9224227824150620029098) (lf 9150422825756193669166) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 51133398294557) (lf 15839256684) (lf 51133398294557) (lf 51133398294557)) (node (lf 2023615) (lf 108864805060676) (lf 2023615) (lf 2023615))) (node (node (lf 12550643867) (lf 113261912113206) (lf 12550643867) (lf 12550643867)) (node (lf 118211393167559) (lf 8265042167208377647162) (lf 118211393167559) (lf 118211393167559)) (node (lf 7852597349) (lf 14093533192) (lf 7852597349) (lf 7852597349)) (node (lf 3309867) (lf 9003002018643323879512) (lf 3309867) (lf 3309867))) (node (node (lf 4362346525) (lf 927827290380140572) (lf 4362346525) (lf 4362346525)) (node (lf 130305886871749) (lf 1080987063388209236) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040714415) (lf 8707836057283482812428) (lf 16040714415) (lf 16040714415)) (lf 3178841))) (node (node (node (lf 9597722763) (lf 6641530507245635469328) (lf 9597722763) (lf 9597722763)) (node (lf 1482805) (lf 927843783054671916) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571222) (lf 1004413779524010034) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056435) (lf 129753781469226) (lf 2056435) (lf 2056435))) (node (node (lf 5570453523) (lf 10469670940) (lf 5570453523) (lf 5570453523)) (node (lf 12953559227) (lf 819754093865517108) (lf 12953559227) (lf 12953559227)) (node (lf 14832853149) (lf 1099008066416705644) (lf 14832853149) (lf 14832853149)) (node (lf 17249018049) (lf 9002956971651933814852) (lf 17249018049) (lf 17249018049))) (node (node (lf 85837127663781805736280076) (lf 112163071557696) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 40136939708425) (lf 8855355995265201438784) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781959) (lf 7748299120674179547148) (lf 16577781959) (lf 16577781959)) (lf 3178809)) (node (node (lf 1876149) (lf 810733700471226396) (lf 1876149) (lf 1876149)) (node (lf 12322920488879339945998) (lf 122608700391432) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7986896979) (lf 7969840197942238478356) (lf 7986896979) (lf 7986896979)) (lf 3514795))) (node (node (node (lf 42334217805837) (lf 1008885487811002384) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702322573461) (lf 927851479636181036) (lf 134702322573461) (lf 134702322573461)) (node (lf 123709622509769) (lf 14966882372) (lf 123709622509769) (lf 123709622509769)) (node (lf 17248985309) (lf 8707809056576439468082) (lf 17248985309) (lf 17248985309))) (node (node (lf 10182836931262867980292) (lf 14630469676) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1564847) (lf 8265006135112823734324) (lf 1564847) (lf 1564847)) (node (lf 12987084341976450695256) (lf 81370839941128) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3293449) (lf 972886378143219782) (lf 3293449) (lf 3293449))) (node (node (lf 121508719730837) (lf 13690896460) (lf 121508719730837) (lf 121508719730837)) (node (lf 1663051) (lf 9150593972437638709312) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 801717706465624076) (lf 15906726091) (lf 15906726091)) (lf 3178821)) (node (node (lf 128654538793098) (lf 7379562406379015110684) (lf 128654538793098) (lf 128654538793098)) (node (lf 102158438020456222074355730) (lf 1004406080392364044) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13724918087124272316500) (lf 120956211920916) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 3309933))))) (node (node (node (node (node (lf 286725) (lf 3457393) (lf 286725) (lf 286725)) (node (lf 59926403964941) (lf 8265006121918684200988) (lf 59926403964941) (lf 59926403964941)) (node (lf 1089990970954113218) (lf 9396019212) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 13724918087123332661300) (lf 8117513229723985657876) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 112709673787531) (lf 7084360451406527102992) (lf 112709673787531) (lf 112709673787531)) (node (lf 1499191) (lf 1117002666804314156) (lf 1499191) (lf 1499191)) (node (lf 123159866687688) (lf 1062957277017636932) (lf 123159866687688) (lf 123159866687688)) (node (lf 16443613405) (lf 7748515319844572790844) (lf 16443613405) (lf 16443613405))) (node (node (lf 10182981059645553156100) (lf 100067235512366) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1153027620231151776) (lf 8265060178308352278580) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 141302345474265) (lf 882798990016725000) (lf 141302345474265) (lf 141302345474265)) (node (lf 3375377) (lf 13556842570) (lf 3375377) (lf 3375377))) (node (node (lf 8117414157133615939724) (lf 136353133035596) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 99740291233316286277107722) (lf 8855355999663247949896) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16846250155) (lf 8707709956493916209164) (lf 16846250155) (lf 16846250155)) (lf 3342661))) (node (node (node (lf 4630585349) (lf 3383707) (lf 4630585349) (lf 4630585349)) (node (lf 1581231) (lf 963856087936303132) (lf 1581231) (lf 1581231)) (node (lf 64327672078421) (lf 122607492284454) (lf 64327672078421) (lf 64327672078421)) (node (lf 16712130775) (lf 891820483057057830) (lf 16712130775) (lf 16712130775))) (node (node (lf 3154239499) (lf 7527172381168909221904) (lf 3154239499) (lf 3154239499)) (node (lf 33539064487979) (lf 7084360467899201519662) (lf 33539064487979) (lf 33539064487979)) (node (lf 120410684874907) (lf 14966997074) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105595) (lf 120958896275516) (lf 2105595) (lf 2105595))) (node (node (lf 14429905047) (lf 113261777895476) (lf 14429905047) (lf 14429905047)) (node (lf 112713432342661) (lf 9150593966940080570422) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925349) (lf 13153894408) (lf 1925349) (lf 1925349)) (node (lf 3473695) (lf 134155183489116) (lf 3473695) (lf 3473695))) (node (node (lf 1269903) (lf 123159932829786) (lf 1269903) (lf 1269903)) (node (lf 42336231399437) (lf 9150666036628746534988) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584211047) (lf 115458116829196) (lf 7584211047) (lf 7584211047)) (lf 3457359))) (node (node (node (lf 108861718642823) (lf 100065222246416) (lf 108861718642823) (lf 108861718642823)) (node (lf 102816485367955) (lf 900818886352863276) (lf 102816485367955) (lf 102816485367955)) (node (lf 103367511432038939215052822) (lf 14966669354) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 141303956283609) (lf 107763548586026) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1224996691971784716) (lf 9150593946049359642640) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 35738222026805) (lf 7600959373956556062766) (lf 35738222026805) (lf 35738222026805)) (node (lf 51132995575837) (lf 16376389748) (lf 51132995575837) (lf 51132995575837)) (node (lf 8658034785) (lf 8707773037675025088580) (lf 8658034785) (lf 8658034785))) (node (node (lf 14698111115) (lf 131953610063926) (lf 14698111115) (lf 14698111115)) (node (lf 127008023109831) (lf 1116994970223018042) (lf 127008023109831) (lf 127008023109831)) (node (lf 16443613413) (lf 16375513096) (lf 16443613413) (lf 16443613413)) (lf 3506477)) (node (node (lf 10805813393) (lf 6641611578635998052380) (lf 10805813393) (lf 10805813393)) (node (lf 130306960629957) (lf 9150666044325327929434) (lf 130306960629957) (lf 130306960629957)) (node (lf 13577380161132323242088) (lf 1062926485121990668) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3490139))) (node (node (node (lf 13624270987) (lf 702640712344371216) (lf 13624270987) (lf 13624270987)) (node (lf 64325524299827) (lf 1116994970222805036) (lf 64325524299827) (lf 64325524299827)) (node (lf 48934106603593) (lf 1099000916571226162) (lf 48934106603593) (lf 48934106603593)) (node (lf 16846315707) (lf 8707836073776157229098) (lf 16846315707) (lf 16846315707))) (node (node (lf 12013723795) (lf 136349911810076) (lf 12013723795) (lf 12013723795)) (node (lf 12953559221) (lf 7600896326860307644468) (lf 12953559221) (lf 12953559221)) (node (lf 1008927827197264028) (lf 9395339272) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3195139) (lf 990899677141106756) (lf 3195139) (lf 3195139))) (node (node (lf 121506572230805) (lf 123158187999296) (lf 121506572230805) (lf 121506572230805)) (node (lf 48933166948361) (lf 8855365002464456196160) (lf 48933166948361) (lf 48933166948361)) (node (lf 13282160193960349040712) (lf 9002677717688710758412) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3391803)) (node (node (lf 10847144912192639614982) (lf 7379517370382741323804) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1071978770998051014) (lf 122609640030216) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16846332147) (lf 7969876226739257507860) (lf 16846332147) (lf 16846332147)) (lf 3309923)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539315) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11068532865973856059404) (lf 7600959364060951412764) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8929206034056095482002) (lf 105012756545548) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712114405) (lf 8117540251321749930004) (lf 16712114405) (lf 16712114405))) (node (node (lf 112710479126669) (lf 810727103401459728) (lf 112710479126669) (lf 112710479126669)) (node (lf 135252682399922) (lf 1008918473160097836) (lf 135252682399922) (lf 135252682399922)) (node (lf 136354476007624) (lf 13288333382) (lf 136354476007624) (lf 136354476007624)) (node (lf 1153058959936815324) (lf 8707746011679214305340) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 85771907383428) (lf 112161863598126) (lf 85771907383428) (lf 85771907383428)) (node (lf 680003) (lf 981883680853753908) (lf 680003) (lf 680003)) (node (lf 9445746397716005191840) (lf 93465468026888) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3178773) (lf 8707854105766852788298) (lf 3178773) (lf 3178773))) (node (node (lf 270359) (lf 123159127523406) (lf 270359) (lf 270359)) (node (lf 129207314784459) (lf 1117002666804412488) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129722662957) (lf 7748515293456293724172) (lf 62129722662957) (lf 62129722662957)) (lf 3293511))) (node (node (node (lf 10000375941) (lf 11677319203) (lf 10000375941) (lf 10000375941)) (node (lf 1581201) (lf 1116978477548601372) (lf 1581201) (lf 1581201)) (node (lf 64327403610133) (lf 778278) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577781975) (lf 972886377069330470) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731956875) (lf 8265060158517142978576) (lf 9731956875) (lf 9731956875)) (node (lf 103916399648939) (lf 8855247898978539700270) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224371956933029609626) (lf 14967046232) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105535) (lf 8707809062073997606972) (lf 2105535) (lf 2105535))) (node (node (lf 1946378251) (lf 123157382692916) (lf 1946378251) (lf 1946378251)) (node (lf 1026930679425286276) (lf 864793388674187322) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892547) (lf 1098986069003108360) (lf 1892547) (lf 1892547)) (node (lf 3211559) (lf 8117540285406610391122) (lf 3211559) (lf 3211559))) (node (node (lf 1564823) (lf 136354475212896) (lf 1564823) (lf 1564823)) (node (lf 59929625468997) (lf 8855419053356566134862) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175194347) (lf 129751768203276) (lf 16175194347) (lf 16175194347)) (lf 3195219))) (node (node (node (lf 1188989884648439812) (lf 112159850332176) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 133603213631667) (lf 981883680853491756) (lf 133603213631667) (lf 133603213631667)) (node (lf 135804250415303) (lf 105014769811498) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905708437720) (lf 891806191687614506) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10805715085) (lf 98966515908636) (lf 10805715085) (lf 10805715085)) (node (lf 33539064504349) (lf 8043708253324154880046) (lf 33539064504349) (lf 33539064504349)) (node (lf 12839352759550854397980) (lf 1062972121699680338) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 8657838145) (lf 13154189380) (lf 8657838145) (lf 8657838145))) (node (node (lf 33537050976269) (lf 112162668904506) (lf 33537050976269) (lf 33537050976269)) (node (lf 7896134315035445444742) (lf 900825484228100160) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2007269) (lf 1062970465587003400) (lf 2007269) (lf 2007269)) (lf 3457327)) (node (node (lf 15100813457) (lf 7600842270470639566876) (lf 15100813457) (lf 15100813457)) (node (lf 1062970472097464516) (lf 105013292728328) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1657395039200706664) (lf 93468420816916) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3293533))) (node (node (node (lf 7453250302387237781643) (lf 8855139796094808195088) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7852171285) (lf 105558753935404) (lf 7852171285) (lf 7852171285)) (node (lf 66526426882121) (lf 14966816828) (lf 66526426882121) (lf 66526426882121)) (node (lf 16846332141) (lf 882803390479368242) (lf 16846332141) (lf 16846332141))) (node (node (lf 14161436819) (lf 12482723884) (lf 14161436819) (lf 14161436819)) (node (lf 532543) (lf 8855274923874838855732) (lf 532543) (lf 532543)) (node (lf 778327) (lf 1062926485121237000) (lf 778327) (lf 778327)) (node (lf 3318163) (lf 1098986069003403332) (lf 3318163) (lf 3318163))) (node (node (lf 103914654638229) (lf 13422461000) (lf 103914654638229) (lf 103914654638229)) (node (lf 119310502125765) (lf 1116998268757901376) (lf 119310502125765) (lf 119310502125765)) (node (lf 1925227) (lf 990868890009780236) (lf 1925227) (lf 1925227)) (lf 3375425)) (node (node (lf 90068884478223274941366282) (lf 7379535384781250838556) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8781650092016033906830) (lf 129757338238984) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880243) (lf 9002893894868871446548) (lf 16577880243) (lf 16577880243)) (lf 3260777)))) (node (node (node (node (lf 1138823) (lf 3309941) (lf 1138823) (lf 1138823)) (node (lf 11142328850567594852390) (lf 8855337961075482624028) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 48933972369429) (lf 122605478920212) (lf 48933972369429) (lf 48933972369429)) (node (lf 1117027414004498612) (lf 990873288862040084) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 918820095555379338) (lf 8264961079325340647440) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 8120623157) (lf 1008919572671741996) (lf 8120623157) (lf 8120623157)) (node (lf 104576584825608357357961242) (lf 14966931530) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1126034063100707004) (lf 891816087292264508) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 98966516703364) (lf 123156980039726) (lf 98966516703364) (lf 98966516703364)) (node (lf 1728707) (lf 8265123228703135580212) (lf 1728707) (lf 1728707)) (node (lf 876645) (lf 882808885621522440) (lf 876645) (lf 876645)) (node (lf 3293461) (lf 129756465823826) (lf 3293461) (lf 3293461))) (node (node (lf 778255) (lf 14630469716) (lf 778255) (lf 778255)) (node (lf 8634058124478226456770) (lf 9150666034429723279432) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 132507057873101) (lf 8707745985290935238668) (lf 132507057873101) (lf 132507057873101)) (lf 3195211))) (node (node (node (lf 13221666949) (lf 13825065027) (lf 13221666949) (lf 13221666949)) (node (lf 1466419) (lf 8855446047466539712540) (lf 1466419) (lf 1466419)) (node (lf 64327135043605) (lf 122610311200806) (lf 64327135043605) (lf 64327135043605)) (node (lf 2039929) (lf 14764703782) (lf 2039929) (lf 2039929))) (node (node (lf 11745222795) (lf 981863889644453904) (lf 11745222795) (lf 11745222795)) (node (lf 138001394393259) (lf 8043618181331607306286) (lf 138001394393259) (lf 138001394393259)) (node (lf 53332555817037) (lf 1564776) (lf 53332555817037) (lf 53332555817037)) (node (lf 2056383) (lf 9002983988851651575868) (lf 2056383) (lf 2056383))) (node (node (lf 6107389979) (lf 105565330604086) (lf 6107389979) (lf 6107389979)) (node (lf 98531217821735768226848834) (lf 9150449853951027707962) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1089999768121016514) (lf 1098987168514752520) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3162411) (lf 9003002015344788996178) (lf 3162411) (lf 3162411))) (node (node (lf 8191210140627507527822) (lf 864776894657429532) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12249124504285601153036) (lf 1008926169741606996) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16040943791) (lf 9002956940865608237068) (lf 16040943791) (lf 16040943791)) (lf 3424597))) (node (node (node (lf 2885787659) (lf 123154966773776) (lf 2885787659) (lf 2885787659)) (node (lf 1089971177462849682) (lf 864793387331960876) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 135804116164759) (lf 1004406082942500914) (lf 135804116164759) (lf 135804116164759)) (node (lf 8255332411) (lf 118758665027626) (lf 8255332411) (lf 8255332411))) (node (node (lf 1812111379) (lf 109961632350236) (lf 1812111379) (lf 1812111379)) (node (lf 35738221912093) (lf 1008901980485746734) (lf 35738221912093) (lf 35738221912093)) (node (lf 123709890977949) (lf 1099000919389798492) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105537) (lf 8117513256112264724548) (lf 2105537) (lf 2105537))) (node (node (lf 85835946946058649289785356) (lf 131953878499386) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1646665) (lf 918839882737614912) (lf 1646665) (lf 1646665)) (node (lf 7047274535) (lf 7231790286609372577804) (lf 7047274535) (lf 7047274535)) (lf 3227955)) (node (node (lf 352291) (lf 7084360458003596869660) (lf 352291) (lf 352291)) (node (lf 8707854107422429315212) (lf 105015306240008) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1990771) (lf 8707664924895688933396) (lf 1990771) (lf 1990771)) (lf 3440993))) (node (node (node (lf 24740957921293) (lf 864770297587662864) (lf 24740957921293) (lf 24740957921293)) (node (lf 134702859460787) (lf 1080969471201902636) (lf 134702859460787) (lf 134702859460787)) (node (lf 66526963769417) (lf 1004413780731969604) (lf 66526963769417) (lf 66526963769417)) (node (lf 16846266557) (lf 11946229810) (lf 16846266557) (lf 16846266557))) (node (node (lf 46731190509587) (lf 13825065004) (lf 46731190509587) (lf 46731190509587)) (node (lf 1581247) (lf 864790090139303988) (lf 1581247) (lf 1581247)) (node (lf 1827031) (lf 9932275720) (lf 1827031) (lf 1827031)) (node (lf 3211529) (lf 120959567364166) (lf 3211529) (lf 3211529))) (node (node (lf 121508719763613) (lf 131954818023496) (lf 121508719763613) (lf 121508719763613)) (node (lf 118760746303684) (lf 8855419045659984740416) (lf 118760746303684) (lf 118760746303684)) (node (lf 7181262891) (lf 7231925394598193938444) (lf 7181262891) (lf 7181262891)) (lf 3506497)) (node (node (lf 129204361715851) (lf 8264979100320919928860) (lf 129204361715851) (lf 129204361715851)) (node (lf 102158438020456222141603906) (lf 122604942049292) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 9224480056519836713138) (lf 111060607123476) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3195245)))) (node (node (node (node (lf 873778601320824964) (lf 3187075) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 16040452267) (lf 8265060165114212745244) (lf 16040452267) (lf 16040452267)) (node (lf 64327135158341) (lf 14966489108) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986896951) (lf 11945787430) (lf 7986896951) (lf 7986896951))) (node (node (lf 1140973579) (lf 7600923328666862616592) (lf 1140973579) (lf 1140973579)) (node (lf 171531867439156) (lf 136347495596076) (lf 171531867439156) (lf 171531867439156)) (node (lf 121510733439131) (lf 1062972121162809418) (lf 121510733439131) (lf 121510733439131)) (node (lf 1007727) (lf 7969903270327254335548) (lf 1007727) (lf 1007727))) (node (node (lf 12282159251) (lf 102266661453876) (lf 12282159251) (lf 12282159251)) (node (lf 97926681079912863791333380) (lf 8855301946572114755638) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843811) (lf 990895278289027080) (lf 843811) (lf 843811)) (node (lf 3490077) (lf 129756868477016) (lf 3490077) (lf 3490077))) (node (node (lf 1319055) (lf 119861129461846) (lf 1319055) (lf 1319055)) (node (lf 8634058124478159274122) (lf 8265105227498765598796) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175177933) (lf 8707754992490189996044) (lf 16175177933) (lf 16175177933)) (lf 3391821))) (node (node (node (lf 4764803079) (lf 85771570872336) (lf 4764803079) (lf 4764803079)) (node (lf 92487031319405306755432466) (lf 864786790262095916) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 48934106587207) (lf 1004411579963850794) (lf 48934106587207) (lf 48934106587207)) (node (lf 8658034793) (lf 1062968266563715110) (lf 8658034793) (lf 8658034793))) (node (node (lf 13892968591) (lf 8855401004873196158992) (lf 13892968591) (lf 13892968591)) (node (lf 9224227824150620029082) (lf 7600923345159537033262) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 51133398229021) (lf 15838576735) (lf 51133398229021) (lf 51133398229021)) (node (lf 1958111) (lf 7969885260326791331908) (lf 1958111) (lf 1958111))) (node (node (lf 14698127515) (lf 12214501430) (lf 14698127515) (lf 14698127515)) (node (lf 127007486189767) (lf 9150485882748046737466) (lf 127007486189767) (lf 127007486189767)) (node (lf 7047258181) (lf 14496235528) (lf 7047258181) (lf 7047258181)) (node (lf 3375405) (lf 1062968266563846232) (lf 3375405) (lf 3375405))) (node (node (lf 6509830173) (lf 85767544471580) (lf 6509830173) (lf 6509830173)) (node (lf 112713566560397) (lf 1117015860944044116) (lf 112713566560397) (lf 112713566560397)) (node (lf 8855513644349823500462) (lf 9002983962463372509196) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3211609))) (node (node (node (lf 10403029131) (lf 6862891436130552741904) (lf 10403029131) (lf 10403029131)) (node (lf 4094074931) (lf 102260219002924) (lf 4094074931) (lf 4094074931)) (node (lf 9076798002144061472918) (lf 11946156082) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056427) (lf 134151828045866) (lf 2056427) (lf 2056427))) (node (node (lf 10134659219) (lf 117658213859356) (lf 10134659219) (lf 10134659219)) (node (lf 103916399665309) (lf 7896026217641687826484) (lf 103916399665309) (lf 103916399665309)) (node (lf 15101305037) (lf 666609712007053320) (lf 15101305037) (lf 15101305037)) (node (lf 17248952545) (lf 8117540277710028996676) (lf 17248952545) (lf 17248952545))) (node (node (lf 85837127663780156267462668) (lf 113262583201856) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 57730333745223) (lf 9150503900445091135552) (lf 57730333745223) (lf 57730333745223)) (node (lf 135255904018630) (lf 7969660049559096819724) (lf 135255904018630) (lf 135255904018630)) (lf 3277113)) (node (node (lf 1876101) (lf 7896017197248293535772) (lf 1876101) (lf 1876101)) (node (lf 12322920488879339913230) (lf 122609103093768) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8255332435) (lf 8707709960891962720276) (lf 8255332435) (lf 8255332435)) (lf 3539297))) (node (node (node (lf 81000833945388945089052676) (lf 1116971880478507024) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12685058197) (lf 109956800512044) (lf 12685058197) (lf 12685058197)) (node (lf 136904298930391) (lf 1004418178778546244) (lf 136904298930391) (lf 136904298930391)) (node (lf 17248985277) (lf 8707836078174203740210) (lf 17248985277) (lf 17248985277))) (node (node (lf 10182981046450943836164) (lf 15033172012) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1581121) (lf 7600959377255090946100) (lf 1581121) (lf 1581121)) (node (lf 12986944728738600517664) (lf 1062930883167813640) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3326217) (lf 8707836089169320017990) (lf 3326217) (lf 3326217))) (node (node (lf 121508719730829) (lf 117661435084876) (lf 121508719730829) (lf 121508719730829)) (node (lf 50033081294923) (lf 9150666030031676768320) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906726059) (lf 7231970430594467725324) (lf 15906726059) (lf 15906726059)) (lf 3195205)) (node (node (lf 128655344099466) (lf 7527136358968959959068) (lf 128655344099466) (lf 128655344099466)) (node (lf 133605361377491) (lf 882810539720867852) (lf 133605361377491) (lf 133605361377491)) (node (lf 13724918087124272316468) (lf 9932963860) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3342701))))))
set_option maxRecDepth 524288 in
private def p30876 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cee239850087d713cc05a83ea8dc30bdc37081d1060d1c2637085108c3f1b5c34a411983861b2c27585ab05ea028c15287d30fb2209c40487230e96209438488071fe2086c06380c90b9617340f48557007a015c01185730a7607c439e873b0fa2206437687e30e62003c29181e70232187c0cc86a5025619541604ff18b560bd405182189fdf13ac36585029fdb15042c94feb9f861b443614fe9862613e427b83548a271b842894753903e1d4a289c4f303a2144a7f3c0b501a13f967f28ed10a8a3cb27f2c5410a863b4a7f1c0ef081d3f8637b877e9fbf009c0118d8c9fbb11944be4fdb804e0c7a7ecc313008602fc1aa4fd79d960ecc6d44fd580c60e627e9c13f02760e627e8c40117513f3e27b8f67003e04e40db4fcd904e1d2a7e5c1a1036603427e4c4eb0a0605647e3c7d51f8b208c38e4f9f9f3e1e827e1c65f0cba14da04dc5810b7d025e04b801301353f06031839a9f6b3efc7688fb51d853efe7df83a7074a36ba7dfcf09076636827decd271a8a0e9469c4fbb832a031a7dcc66109ba1a527dbc13309313ed61d683a51b191b9627c80bf0dc93ece031839c9f63349c6a283b319cd3ebe7d78ed1076236ba7d7c3af076a36327d6cdab1e4a0ecc7664fab8eee1f6e3ee87da9f5300bc024801e9f4f196c09b82aa9f4b17d407782568317179429b86250c2d06260c4819b03153e3e2918f8f0b253e8e134843701b204127d0c55900820cea37bc8210ded194e33186c28c9f194c354864e9f3b05fc04c4f9b8da61a3a7cac3b50b253e4e3c4877c9f1f1fd440f87e09f1b10d43024f818126058c0b681b69ef30c7c737c5931c571e043fcc8190ff11cde71587369c6718cc09382908f2b1e54715c81f0ef9387e2a2802d086e0c8a6e7c5350a5235f61e483309ae317cc33682589ad318cc093845c9ac706fc0cc85010e46209c3e9471590021c523d9c033065900762bf8537003a07fa08bc6610959044608b801502211d8e03080928e7313cc28946ef862a1bba397c04902191bbe2c4806d07351ba629e86f70dfa1ba437788130fe2180c28d85688093038406f81b6800f012405180070e5e009401087390aa239bc1e58e0103c23ca412e8279050639e479687631c751ce6013802500421ce46f18ed10a96078412e828304f23b4c73687631c511e763a9881f10211d8e31d8f788eab15a4396cd710e591ce60138f81004e00940108deb0eaa38aa397cd691ac615440118025004207846ad82831b6235ac29e8f94800f028c02480a50186001c7c946e58b7a0faa34cc17b02f21a5a1f7c4f90b7a0fba195c31106551a5e34b86a70d31002613e8f5c800f009400387630dca1cbc1d083bf1bee00247ce8dca8e5f008404a806100c6372c6fb85710e72373a372c55100423e340f083a1077e097413c82830dca14ec71e8e331c3e18ec00485db0f3a17fc37788168dcb14ec2ab8f8f0e5a1cbc37286e90fd61e5c2b480090c763c2a004c009000635f23b1c027004a1d8c6f147398a76002400185571f1e1cb439786e50dd21fac39c87970ace1ecc2c883848ec7009c010876303c20a0c7698f9b1c511d8e2a780271da61d8c7cdc53b1f293e6627c83ea9c5738ac0f082831ddd38ae2a78eee800f00946ff8f990aa239bc1d083bf0042078413c8009000e000c0008e391e0e38ac73b4e6f80423e323c7c7d10f1d1d560f082790ea938ae1448571070a3e6c0f147558042078412e8007000a000473787551c553e660138ece9f27028c0248f991f253e0e7c187369f3f209c4014f998aa2008c01280211ac607847cc8db10506356a7cecf8f1f371cbc41087969f33008c29d8f951ad53e5e40f87949f2b155c7c7872d0dca1fac31d85689f2701246b4c027004635a46b14f9186220cc23c4c6e50f113e3e00380010aae07927c6c3110aa20cc26bbc023004a356a6b8c81f0fd535a66bb8d689ac7358c6b84f7f86223dfa7c5c81f0e6d3e2600d81148f67001c001857303dd1d8e0138e288de71bcc3b1475d8eba0a7a375c6eb0f653e1e1e383309edf15a43f6c6e90fd935c60118d708f171ba43c54d7d8ae20e126bbc001000e155c0f2872d0dca1fac0138023004a00846ab8f6f03c209746bb82831afa3de27b7c5390a9e15a46bec63b1b310cbe188832e9ac7008c01380250042001c00280011afa3dbc12e8d63050637243aac2890bb6078c11e872f10421d527c2c5930f2a3e0e40f87f49aef355c13c8d769f0315442a58eec9eff15341984d7d9ede35f413c8d629efb038c08a4f7b8e5e208439c4f79800e0004144829f1eea078a7bbc81f0e593dd6396881f0eb91d5e3ab8f7390321cea7b8c5570ad13dbe0f085511b293db60658f6b8fb23da640487089ecf0484092801e9ecb048c08f801e9ec7198409f84ac86030bbc180494992923d8c14b89369ec725ac4a4c29b052a2522598c47308ca2692530cb3105a60b1c5308a63096a297a598cf6316620b3453984b514e92cc659984b516613d8e5378f61859a2cba7afc3af1a813d760718f5b8bd6095a7acc19d034a061a7abc13b027e0e727aac3b31d053d4e29e863b0bf93d467a8826d04be39ea7a8ce6b04c63ab27a7c19f034e061a699c35b06d20d946994f4780663d1a7a6c02f02293d2e20984251c0d3d267a48dbd07623cea7a4c3b3075e36e27a3c3bf0661) (ReplayFast.packedGroup 6 0x63e30c818e905311cc67d482786c6406a412c1bf1f91208e828903a8e771b1c39d48218a823e3240fc5411f2920767d78fac903313b4822481585fa40fa407c3ad1dd120261d98ffc900f009c6d24331862a0cc2400c2f520291c2627987088fbb0c247fb47d186123f6a3e3c4ed1f6d1dee0168fa284330bd410c41f183ae07c20f7c1d703dd0e2618683888a0713ac281433786160cda19dc30b0675079e0ea81e683cb07540f241e383aa078a10dc2f504350e161868384842f0bd410b423f83b208fa18fc309063d0c76184831c86470c24191433986160ce21fbc30f07ed0ff618783fc87f30c3c1fc449989da12621eec4f107b91c8e3bd87228ef31dec3bc476b8ef61daa3a4c77b0e911c363bd870c83331f740cc471f8fba1c7a3d4c7dd0f511db63ee87c68e171f74385400f8eda003a382c76d0e091bfe3b686fe8eb71db43ad46ed8fa21bb23e7c7d10f9d1c0e3e887028fd3202440347a790121e9a3a7c8090e9d1d1640487448f6f20743db47bb903a1eea3c9c81d0f251f1641187c48f6b208c3da479f90461e7a3b3c8230ecd1d0641187408fcb209c3f246f1904e1bc23e1c8270f851e8641387a08ecb209c3b247e7900220523e6c8010f991f0640087c08ebf20043af47cb90321f2a3ccc8190f311c0640c87008f7f20843df47e1903e1f82371c81f0dc51eb640f87ac8d4b20a435247e5904a1a922f1c80f0bc5148e3f285228fc31f84291472b8fd2148a394c7e70a45066639481988e4f1c9c0cc47238e560662378c7230331003e378800e8ddb1bb400746e78dce003a371c6e3001d41c601b8f9085530bc415442ab85e20aaa156c2f10559125e2768496888713bc221444589de1112223c4ef088d0f7e27883de87070c341c14387861a0e1a1c0c30d07010fee18783fa8a0313ac28044fd89d613f227fc4eb09fd3d2e2168f4a9f0f0c447c3505b89ea416a82ac1c520a9410e17c9042822f13d408b501f85ee407a6bec3111af940be188902ea0430be48105013811e404a816c317205941be0e18fee9ff315dc7fc4fd3862a3f4a7eac3151fa93f8e2fa8fe29f670c547d94e1f8612387a7d3c2f11f4d3f0618a8fc09f430c2c7d04dcf8066373a3d9c3110f653d8e26e8f62844b0bf41124f47862a3d1a196c311065912ae27a84aa86530c44194439f862a0e7a1ccc31507310e5e18a839687d313e41f443e789f20f9a1f6c4f907d90a3e17d828e85270bec1494407862e101a161c2f905850af617c82bc881f0c5c2074409862e10221a9c31306a5118627b846088bf13dc22f445d89ee1172146c2fb05190a4617d829086ab0c4c1aa435186260d421a6c31306990d3e189834e87370c541cd439d862a0e72206c3170819116e27b845a860f0bdc183450f89e6143a258c4f5096112b627a84ac895f13d42574f57862a3d5a286c4f30a19142e279850a8a2313cc2885027862e409a6b4c4f71ad138ce17d8e32a0db00dc7bf506b82fa0442392c725033141a60168320a0cf0c84832c785102d418e10e906180ca07f282fc717102d3e1e2a48f86a0bb16542cd8536a0b7051c08b50598cc6197412d5057817602dc00f432186120c8282ac4eb0d9e1402829cd1f0ba941468288415085e10ac6f25051a0a2108c20f8de6a0a3381421b8ed4a09f198426e869288170c5c205504d85ae130c818504b837a0b2c098815aa093108c76b5047886e108c76c418f8d8e13bc82283f30f861f1441388230fa61ee439d818f08891c860df87df02b61dec3905031838a40c2822c1370cb60fcc24b50438cc60af2820c0771f76056281fc1f5057914162758504a07b11cc23489a09e733b8470884331e71347e2d885af0a6d33ee27586c70e76190c3eb881b903a206a678c4eb037e130c2804cdf99e233ec0a9815519bd33ee67d814f19d533c66788ce102a2347a81dcdef1dca105c76e50399c323bac2108f36a06f1aa4358868e93f70c2401681031fe60c82205c5f5081527165338a0b13f60b244e2503589ee18bc1a1845e984b309466884211919102e077840aa06725ac4ac82c9120540c627586cf0a023eac1805025862a162429b4a67a04a29e41658a669afb00cc6be42bf85f20afa198c3bb066140be01c8330a05b0394206502b89ee13cc244502984b6007c0f981450581409e27a84f7080d08f60ec823ca04b0b4416b8b36a0470c5c072840aa043198c15f501f8dae0c1a80ec3170815406e2aa803f0ad2406602790178fe21bf63e886fca02b028c10d5013838e0b8c272900e85830be4160501185f2198c160500f827a061a806c58900da07fa805c54f04f60782804c53f0ad1401e2dd85b70a6d40160eb805703e1400e4538a0d00ee29ea77ecefd1dc20d8c75f4737840e1cda77ec36906ba3bf26d1c8c700ee28e26cbc8e710b601dc4814d8b9b16365c6c983a51b85365e6c58da30746365a6d2c3690a7e0c826d1c3a91b1736946d183af1b1540064a48933123a0a644904fff806a0432774c3ab074e3ba27fec02b1fed3fee17c85e70bd60af27fcc1d700b607c27fbc54306451cde1d985430ae60c240eb8057005607c439b83228f0b1f443c247178fa21c5a7fac03103c13fce3c387198eda1c623f1c3af076233ba38ec2cb037a04dc17887d30faa209c41187650e3a3e9c0ad823701e60a123a5c0fb02b5)) (q (ReplayFast.packedGroup 6 0x47e63208568a3631b0435791b0a3ef17a480e51f5804e0c847f0804ca3e7009c3c386ff009d47c62a7828303c147be308864aa3db149429585a2a3d715f47e051e98936101a8f3c6af0d7a192a8e1c63b1265316617c82fb1916470c62c51e58b1201b410051e3a03a00547c851e1935612dc4d751df8f161b9a8eec8470532212a8edc57d1f65476631b848e866f155419b51d78a9a35f28eac3cb1f21474e17c82fb23a303bc2fa825aa39f00cc7c8432d87960cb28e6c2f905fa0bdc4a5890b03d623c28e5c2f905fa46da8e4c2f905fa43428e3c10320be180a8e2c5511fe9470e2f58254a373470417c81a103520bdc8dc51c18a963fd28dfc54f03c146f602b8082a37705ec7a651b98d1a060c17651b780c207e28dac549078e0ca219dc3630aaa00fc19d51b386b6155480451b18baa46be17e82f7046946b62249022a357039408951a98bb6180a8d3c5e9205946962d585caa3471b34845c1c1211543ae20184608be717cc87551a18a9a1eca877c0ad21dd467e033805d07a545160e180a5228a14128cec08f038e061a8cdc1490cda12b28ccc0af0162007a88ac6d522291c260e88708a32f12dc1bf8f04a32b072c2875193839e1ce28c8c6cf2319463e0e1910aa31b070c282518b81d2007a8c4cf65003e090c14851878b52172a7d4c0611f5146160df81330972420e84185009e8b190431e8f44a2f726bc4ba846f134145de8bb899d08e225e2787cf0f22f5460e23b88e6a303054c0aa8d5ea2ff049c0db517d824e11828bdc97108da25e2787c47708d62692762cd8b101e3b141d98f0e81d303b407481b6a2f33c346de83a71dc53d267a48edea2ef11dc239896ea2eb23e426188caa2e70be409e81b6a2e304f4160516f827e0e3c257512783fa16d4893516d8b7a02fc1f6516ba0ca17f28b4c2c903d6429a8b3c27921c9459601b8112a2c70ab418087670ee14586030915ca2bf44c418f515d8afe07f28adc5ab059207ac107873f0e8a3f343ba82190322423a87ec2e321f9421e0e29086a19713648655159827a40828abc5eb0c2d455609984bd0e9542a61c8814921520b028a9c65b226d43fe3f290fea14b06ec385871f214945467b580c6a20f1b2c0e19106a29345240a18252a29f00f40f351499f4a452412a514d8a523fd28a5c2591ae217d425651498be612b28a3c11f051945161ee87a78f4e1f628a1c80b0b9545060718252a27f02940518ad2a26f07ac7f89137055944f60f58ff087230e440a384aea2730e2c89c47a580ee3eba223c4470f4944ee0a181b6a2731a9c35584af034e3e623b4c71f0ed144de3b3874c9f6f00f42ab8fb6a26b00bc0495133846e0a4224bc133092d1cf60d384ae826b04d4155412d83e200f4376873c81eb03d409651318ad244be3f6877ea25b3d3c068512b80da07f2876c2f921d944a616b910ca24f16247cc51258aba0d4a84dc6612135448e29385310c2d42a60fe81f90b1242a2890c54b03c1447e3dd87d6a23b197c0ff511b8392407a88cc1e90581373e7008f2d086e108c7688f170066373c195847d080d445e35985d4a22b137c288511383360c1a888cf6b21a9443e0e584e121a54436180815d0e3e1dda885c0a5018d44262a78616a20f16a40528faea20b17bc31a4fcf81163f3a881c1390276007a880c5e920451e8e3e287a2a1ff200c2e550fd827a404287dc3d721f3153430b50e78b56028c3e987d91f9a3da43f48ff121ce031a87bc6a90d621a5287ac5930e0a1ffa879c62b0d8543c61bf90ef8b5a0f72876c667057e43ae2f786c2a1d316b410c50e7840e172a872c03503c1438e3bb87db0a09438633582c0a1bf198426a8694a1bb028c2d58faea1b7069c80850d982620b2c0ae50d7a036031a86ac0a3018d434e36f8510a1a315fc0fd50cf8a9a0cba866c1eb0559111e3dd8446a1431b5485050cb8cc204fc84d50c9838a4202863c1c5058a4202822d0450b95431635c85d4a18716ac85550c180ee42e285fc033065542ae36690aaa17b1b5426f9098a1773dac28250b9814607ac0638ff1216f3f3438344998cb60dfc24c50b59eca0a4a859c0ad07bd42c633684b0825b04b40ad5085837e01dc83790850fb206547b480c6a0ff16a483f50af814a0f7c1b185cca15b14a412b508b8602422c06350aba12241d42e550a9829212ba853c1370cb60ab2126c24d051942967dd815ca147152419450a18396138c288509f827e12ba84ec1a701a1426e1c584aea133073c2885085837e421284bc38b0dc942561c59093829219b425745cf867a0fa22e4c5cf0d361722848c1bd211f1b34180508d83d60862845c70b0eed422618082110e8a1dd2843c6cf0601421683790839f8e0572840c6cf06023eac281507f814a0f7283ec7e90b9941ee098815ca0f3018c04c50778cc212ba83ac779101941ce03e85910421411681d8504a0830fcc24b503f8a0640ee3ed880aa0371e8438350158b5a086a7d6cfad0b993ff637587829fef41bc7b580c88e531e143944fdb8fca1f4a7e4c06500da3e627dbc6ed0e513db67b6906e8d4b06643524faf818e172c7d6c70d10193e8e2d983ec8a471f9c2914f958b6617527c6c33d08bd3e0605280c88ed71dac3ef4f7981de17d412c411985f20462774c1bb208136960178f808e3b12e438e4d6389d6358a67dc3091ef1) (ReplayFast.packedGroup 6 0x46e00e811b19811d661b491f28237082460f811b18de1c7613f855121c9046e60f926b003a0824038811a8d4b28bc03b88ba823713cc27a8c6f07a649da00ecc1f24d64a0408d857519764a0435292430d6a06ac35d871d006a48f42a5923f23e2459c12e8c9b0bee0afc3be87830efe3ddc3f387ed003a319c61d8bf30a370a2490a401d8d5a1aec3258cbb25021a94921801d205632ba00eccbb003a1d641b490090a36155c301841f18651d665ed820317a9007665d86bf09ee1aec27c857f003a07fc2a9855f002e15a41ab834e8e3b4a049218c77061a016463f854b22ce316c94e8c2917ba076406e8759007a1bb208dd26b183e4a0465d857502361a9629f853d0cb3495c64645758056008c5ee411ba4d6307c947928124864a8c3be8753253a046c1d38c96823749ac60f92a30f0e1c14343928f09661ad435684f309ee068c0d586bb09ea48f491f811b057e2a2c5478a8d14b6192c1838c41152229ac236871d20a9046e95187870d0e490c940928f0efa1d4c94e877f0fda1e0c3f380710d6a06d435681a3035648f42a5923f057e097418380d10e0a310435d86b50bee0c2465d86bf036a13dc27484f90b32167c11a822503fe007402a80170aa6157c040834f06ae40242b386c518ba15d408d863b18cd15d631d8cd0823707640dd875301ba1784007823d047e1f8405082f30236186c32c81310aea1a9262ecc99194231742f092049883020c8de805500b23104952c57f03fd4a7663f8c5b01ba178491f825d253a08f2951d281248631f43438c9aa5430c7c94fc36917c94a761448c2899374a7464d8c99083e328264dccbb0d5a13cc27b86bb074e326c18f864906ae121a94ed27d192d326e1d3929d063e4a4464d529d874e0d9418f4c9b9902326c66a8cc9083e49f28eac68b23a949ae9358c1e982f155c60b529b97762efc25c8a2ea4d7490c653928d196a49ac94ac41b198d49ae9468cb5192e124493586ad0d7613d43258bbaa4d732d49468c972486490427984f709ea49ac66a8cd108224a52935ccbb0c72332420d926a995f32bc3208cd4a53340ac64d4c2b8aae30aa94bc55718513dbe7b78812995f18e4657529589222edc2368bb2a527038c12c529189e613dc1ab848ca51f152c8b34c378aae30da946d257183d4a2e81d85caa4d7124427a84f7176649ac6574ccd89223332944c54f05020782943c5eb01c609f412c5245878248e28ead1d709e6068c0d584f520da4912813c0330a9247521c3c4f709ea102481380190a5a3fa2001c3a50ae21ec437587990f060e1c00187dca50b15c41d4849107014a0e1e5906ca5030f1c93fc54920e149f61d38322a4f700e40f0481f840e207a93cc531081d48469088786a4ef05f4273527589ea13e4939c06d0b120e7a938c5eb04b149be1dd80aaa4db005c049526b89e613d44d38465132d02ae27a84f907320e5c00985271f2102a605480ab0dc549a60d181ab247e47040c152678a9e3fd292cc4f309ea4962932c4f709ea3f8a931c4f709ea13e41a6834f0a56005c1cf5261855e0bb292fd2570d1d49761d88322a4b7004c1cf5259932e266425c88dca1d302b48745257806a47c292ac1bf249a140a929c47b24a31efc3bf524f8d9641bc926d03b0b9941f683e8774a4971f9c3f7524984da2ff2921c4f709ea490a7ffc0e31ffd491e2f49026a48b0604273524381ca10227f1c3171fc5490631b902aa47f152c872523d8a9648ee13f90e4a47313d427c92378afa0e5a8cac4e3232948d63368149058148ce1709020a4631b6432846538da6194a917d12f0acd48b61b2853f23f142760cd909c83cb01040f251fd80b20eac8fe43fb8a420fea915c6d9218a1922914c2af03fd489e33084aaa44b12445cd46058e2e205c30252238afe168a910c57d0735487e2c4839ca43b123c3138486a437155c01e81e4a4330abc12c438580b215c41c250058ae6081c80252178cc61a4290ac557229d484e2aa83630ad10e161d68384a4231c6408151d387660c7a8bec6150d214536319917ca2830dec1a64f8580b215c41d68f850709443624d902ca0bf1b3c2814cd9837a4432666c0dd0bc20fea006c00d047d322e1b4804e8eb708fc3ad872a990f0ebc3ee4c71805e3166072810e98470a9c49a4c198a3608f2533c2f905f6299c608c25304aa005429481e097ff20442ff4a6784e6299c5fd86af0b1a1adc3484a6797f6299c6614bfb85f20bec6454a67981e31648e982f90d5e1af417b85f917fe2fec6118c11199a00b421b80db0bb209bc60c827318ea192c5338cd898330be417d914d04a92fee6078c5918322fea607c2f905f609e48a04bfb97f609cc8dc4bfb834206a45fd81810bf20be435786bd05ee303c3258c698c76271260cc54b23a647048b38273238209746348c1918e210dc06d8c7317b232161b489fa94cf18ec533860320be0412634c5f90d5e1af43258cb705f20bdc9084bff8bf20be435786bd05ee2ffc64391c104e631a4642864b242318ec8194c5998b214f42a28c8498b30be417d8c590a7e336c645c5eb04f6095262cc23718b209ec645520f802a006c04a520d802e0252905c01500360262904c03d0095481e21191fea40b107c30252038532241a900c63b0c0547fe2ec8604a3b70f148ed481f8ae6207a8fec491070d47ee02690170acd))) (q (q (ReplayFast.packedGroup 6 0x320e24d839c98ef00d40be827f022914d629a8f67003e0d1422f4c6f838e44b262ec5030f4e0f7a62dc13f0959072e0e5850c989719946254c53808a0d3a626c1a5033a060a625c13f07fe136c2564c498b020e7a623c55b06a1310602181b6987f044c0c14c3d838e02c40db4c3b987630f461b83631d9d30f661a8d26987730e461a8d2498733af461bc36906ba3be261acd4306b634c2619c5f304b130ae27c80b5036d30a625c8500984f06f40e0883e982f0e8c2488ccd099e30563e587b0981b23544b080fb12412cc659889ae9817162403684e509ba0e72601c5a9014a1ddc3ba870b0f521fa485780c897fb16d429b4bf989a60e2c89c85110336067c25786b31f312fde051915120dd2fd60df86cf22512fbe05285a907bd2f7e03584a307392f6e03081fe97ab1aac359868e97a31b443244bcb89ea44ea5dac66304820b8415f81a505192c960e4830695c304cc56fc1bf02b92b760de90d895470a644d74aa18aa240ba54fc53d0c76209a4fdc5db047910fe079843e931316a48a2477f8d8e46121fdc49107f647f2382c3bd0155147e21a8cc68a3b154401c870481ff036c20b8102801f155c0078bd0815305e4088400f8152003c2318aa081531c0c2ab8a9f187630d44fd929706d2009c5e585150a3a147c27984f509f2491c8158c330c6e108406d8321133226244cb877d0f0e1dfc05487190dfe1fb407f804f0ada04cc25c803b0d96358a4fdc9fb04ba155c54f8c3b0a9a49ea54fc9fb04de1c0a007c557153e30ec923800f1866104c94b4a9f8aae10542178a9f1865003e2ab92471866105c208800f186e475c5fb4aa18c821aec356865113392a7e9218c1e93f727ec2ab8c350d761ab4328864109e626bc27b89a508ca26724fdc5570aaa145427984f713f649945e887031866121c54f80db084232124fdc11b182e27ec2aa8c9093f7155c28a855309ee13d427c834d1fd2309c1ab836f0032036494b89fb08421024619411b81e6046a54fd29706de3242546cf770de928be071802f022520f603081fc8f231bfc3c8475b88320e8c9124737925e11b4495432d8a9200cc196472b80660cba381cc1f023710fc08d84f309ea05ec38183cd09cd1c0e08d843f02f613cc27a84e724ae32ec21f811b0e061cac1d092430e6e329c2ec8cc68e6f4a7c6639243194e107c18e87830fce3d4a395c3c918f91c0e29d853f0a7a322466e83c923a910fe08d800f17ea32ec0d886ad0d760a4c5fb87030c96305421f863b18061c0c60a9243181600d43958b2505122fe40718279022a24cc0be92488e57107c20a8c01181a1544382c36f065d1c0e9218c0b09ee13d4141868b1eba2ff45fc825f05122b8456f83f315b910fe65d924318161ab435d864b182a18ec382843f0e051c169218c0b09ee2ed420a8703a056303232cc1c31ed9046e35a86ad0236497c32c46ed81c609e485691668cb3046c32c86b50d5a1a3a32cc11b001e2fd435a86ad24ce15d614086948237003c60f85750506046a2bad23d0d6a1ab4349411ba3823022041c0dd0bc21d6a007c00f24ea046c91c83bd183e15d462384f509f215f41cf805524720ef41d09245197632d463e923d151a31bc3c387050105175e00d8013021d020e10181550105046e60f800f0dda31f4007811b1976330429d802b0766003c37685d70e06490c93a86590e6e20f43958c48907b49d42ec92570e56314a39bd2430d6a06ac63f85d90bc2323462d868b05824a1a32ccc7d24ea1cac62592410cb11cae1d9802b0a764a842b98207076639ba32cc53b0cb2495c6294729a25e402232cd24318920c2420f916b1011175e3768cbb0a7649d439585d7189a30f418492431892106440487830efe1f9c3f686590bb217f232cd27519762a7c80491b306ae498c61f45d78dda32ec92187290cb232ec37692430e522a7c29d883d145e175c92b8cd10832178439b8c67054a038c13c8258953f32ec2ab9257187528be1d983090ae6081c0eb8f8e907b495c66b47298ae6075c29d883d061228bc61b8ccb083e17643948808907b15cc10381d70a7631fc94b8a9f19051cae3768cbb0a7649d4395924324ae20f461e8c7f252e320c64681d7040e15cc54fc30f076a17647c7483da4ea20f431d8c52907b0ecc01582070c6e4a4441e4a2f861210c440f8e2b10111cae93a8cbb0e56312c640820700560ecc41e835706b6498c649483d8ae614ec67d472b8c8232ea381c365040e15cc67d46eda4ae1ad4356926f0d1d0fd60118826823749d4623401d86d21f42007cc1f001e495c5ef8c1f003a046c376857124861c0c0078bdd076628bc65d853b1cde326a007cc1f003a046c3818035145e1bb49218cbb153e0c3402c857117aa31fc8f88cbb252e14ec35684f70d7613d464685d90c9618ec5508aa3107a0fd4395800f007a30a25eaccbb0236307c00e86ed075a15c4517853b06d233ea54fc53b185631dc1d983690fa21dfc3f690090c6e190494c4703945e1bb465d8c97006a15447c883a10a761ad435680590ae2164c3fe8703010605340888a8b850609fc3484a2f80462f92376c6ed00462fba376cbef193e28bc65d8059061a2a2c01a8c3903aa044c06980e30dda319439a851a951b14fc9504a8b807a30e2517c28319761ab435d8cdd0c9618ec66e9243199e40ac6698415153d) (ReplayFast.packedGroup 6 0x168a9a3c6cd0b954d16189831106e5489698481bd11c54866359814124320b0a763d2f302b92c9e5518b269d8b28e456e8b4a9b17156c9124769859e3e9c3b49154901f362c762880f076a0ec4763534388de34a29a0c4df07b14cfe02081e6a13f40d429b44d789ae427a38cc7190fe54cf61f98e04a6773c8431d8f1ca67307142825337898a4c7a99ac17303a54cce077840ca6631354347532f908a212c14d885aa523090494882bea3e747cc39c51dda3ba216a996c19b0a214cae05e8f6726530d2402353279d963c7c1d28f02a64b0d040235323833a0a4a990c8d50532234298fc13115bd24d64a582991269486636086bf01ce4862297c3130a5d4c762a48374a63726c44d6846d13454c662248374a62f156c1aa5315867a1222297c3150a5e4c4e05a83e8a62302c4023530f804600946af530d928e0a644b450a9874a42a2717c03f007a38ba985cd3f1dea0d8c78e5309838a06fc46a5307999646224d2c9a506ca0dac68b49a59d1a0d9c69049719d663a241b48d1c88d325bc4b8846912f111be237899d08ce2692982c4b909862e2a5bac4bd16e94c0e69f8ecb06d23c72980c01b04b14bfe2ad834ca5eb149497a52fd802e00447b28046a5f7052c615517b9bee38041d28de29e1f3c3c8bd52f98536248a97bc53f21011d6e7818ecb1e221d6c78d52f58a4e16fa979c13302622d228c5c54321010c5e36086bf0d72011c2308317231514ce0568c5c8a5f14bc29952f18b020e6a977c05f00ba06da976c03301254bae0218350a5d3160c0fe52e780d206da2e3c5910982171c81d9240a5cb108440352e38aea1a3a96cc46d023a4b624cac46d13294b8647180fb125d4b7e120923325230694148507ba52241ea96ec011002e026296dc36919d144e601780990036043a7edc59f227130a62758fdb18514b6625c81331ac544ae2c181fa8ed7160c89542a9837e04c4924876b05514b5e0188762a05f1acc3558691079a1a4a16fc2df049240ba96ac60d0bed4b4e16a9154a28345041b852d188e223ca967c7a1216546ee07191baa59b0ffc2fb52cba46a139a271c4e305d61a52964c52d0a6216fa54cca9315120dfc54c49b5833a14424d9c9b513660b2c52149b585aa0b1c4da52c7828a07f2962c6b30d72093c95fd2bf05214aa69548902a5871ae414945338a6616fa960c48323254afe0d282c288b70cf422d52bd8b0620f295dc6b30d560bac34852b98d821afc0b3810b233206da750c5790b452ff62dc8bfc9b0f3a846c38e8e9c17382c2098deca56f1b0435f8049021d4ad6017810ea567091414752b188ba116c0928350a55f0c5c2fa8536a5534aa447c52ad89c61a4a955c8eb11f203ec46552a988e623fa953c5e90c2d46ce03e8adc9d3703040db4e9189b212ba56fcadf09fd38961718690987f0ed46c84a8188be30fc22d47a3a03a12c224cc4990f46333a396ca7b14b229f424c8a80888f02b408e844683cb3a6c75d8e911c4a079439691b2888f0cd43108446a54723c414d88eaa5430c6c1dc529f89ba427a94ec2af03f54a663638504a52f01e44dc52919f8e13fa947ce5b06d2391a0e8c1d1222949f608e8444a4f71a3438447218e42140a56fcfc715bd1e4601f833b0f22013293bcdad0c7636c23d3c7a717dd49d66738dad06d23632937c6ab0d72192a936c2dd05ce09623c7c78f03c9111e22383dea4d7071c6154c3f8242103209dc01b027630fa932c2412465498e03e84c520f5497e37b86e6a0f706fc168907aa4bb12bc255814320392e9e2628ba6a4931b2c282524589762dd2920c6cb09f940ae2b2902a9dfb13542574d299dfa34a2815c477205548be0248128a0571b2c8158504a44b0cf42df521981d606da903c0b500be018c615916f07d148160a48141081948060938292a3fb11fc32841e58ab207928f9c19d08bd0d861b08ef8a2d703ac8b5416181d210320afc15f031a05828bec6b30d5645f28f8c93113620a5c4a351d584ee4862237c46f08ea2652878c05f21e146f626c868e9a6734cc4d8518582920b0a7f0cfe100a5352601e90808acf1cb42b34d33935a11cc4cd4d299a9234cc6944d379a6e354c1ad8d2ea2df01142288352a2d70ac412c513b8b2201f46b251398d661aac26f868ea25f1cb40f35129802249b288dc8ff08da23ea878c16901251e3e39a878f1f4143ae14c88eca1cb0ad40ff50d988ee23ca857c17f012d42b680b804ca15300fc8404f438c763d0a7edc65b1fb5426e00d8092881f03a42075081804e01347f087d0a05f04f415f502b8fb21fa42e34d819b020e946bf4d87874e361a7f4c06101293e3e1609171028a02627b6c02706d200f490d8f63951a01327aec1c703013d4e917831e9cdf03644fd4083861e020a642c53f190933ee2a18cfa8a6b18ac29a4e2b8a7a480260bc419182d34961389206986f19b4854418f88da063a61acc37186930a60df8c28966340f45984bf783862fda570c4b915c13376015927c8ca70be43294cd78aae48b2669c02b24b9333e05690f0893304dc24c4ccd8386420239dc4eb0e7507be10381ee9997048c1494cc785ae4242650c62b21d5136e26d916e85cb0b9488d4c9f89b2426a40ac66b102920261848808900f0c244034c9b89ea3d8a64cc5550aae38b200ec53f0039324601983bf20f107be02b857303dd)) (q (ReplayFast.packedGroup 6 0x2654117823302c22b7424792250966169435c8443065245f430a82c520622a8c99d8b22967b15942e6444382c22b742738995045e08cc24784b30d6634a41f0909d0962373c91285b90b6a1acc35585a50d721a440ee82c5255e40c455187730f7614dc1ff8b2307c2110c4d04b23974e2a945d2859117912b760e780d089c71acc35584e293cf34a475a8eb31a3a3a7c7448e950a7642a22bac6b90ab64ac497f4161846608a411789950d821acc35f86ab019e4af40b089e725ea1ecc24784750aea0bac045808521fa3ee434a84b302d606dc7b38f6525fe4d0c56e8b23167a40c25a9c1c512e92cf659190550fa61f0c39682c912992c8e591936f172915d659e8475091e4bd43d992bd00e24b746238c3b0aea2b765a68a6916a6164478f4575988e30ec35986ab0d7215d4259868b09ce48d456e916f91de235a59ed2f50f664af403886b30d561ae495d86910d1e4b7416282e10966311c61d8add12d62d444fe8b2922b64c2498f4add95461ddc38f90c9142a2b7459e49e782c2279c6e7c615163718345fe49e7819e08cc11789950d661aac95d86910d1e0b141708b1b08ea279c8964c2b92d64de49bd930916ba373c5a6859114d1279e23a848f0b721b0435c922515461ddc3ed871f09664b74038903113ce30ac1a983e9192234a44ba4c2b9ad2049c24f8c2a9637265458d515b92b611dc4b34e9996be2dfc2c88a789b9f4dec5ae85651e392c6e35586b30d1e4aec2734aa3a44a4d5c364830095332a8c4a249e7a0622c6c762416184524af40678233045e265406186ab0d7242848c985112272122c26a843d25ba2a6434586150c1a46840b08dcf188e30ec230914d034a40444ad897713ce25b447985911d1e348c6ef8e991d7200b43c849e7938a23cc14c82d713cd373e2da902b22dd2a6685092dd0d56144426a91930d661a44170916f25ea1ecc6238c3b1531058636086bf02c12a6689c8a99169a2d3c5348b530b22373a54cd139153225b4479859112ed3c260de88d695333f540388f091da235147948dcf06d22b2454c8b3b22b62e328b7c6c10b6a16e47d9920707d202648b7801525f54bde703841f1bd14b5601f92f6a2ef1acc35c92d488eb45dc4ba899908ea26ba99bd33712cd4d2e14c893aa077490481d85c8a0f7038c087503d86ba36725a8ca7516f62d445be4995a69e26540e382eb207926569a78229046614bc35c935f132940ae5fe8c2985c209249634995932a08bc9b2896b0af208a4119934f20564d9485e934b26e62654117907b18524cde239896098531b1c2bc90bd26ca4db41de934b0d660f2c84e84af0b4a242c46a89371296259417a861b185141ee9a790bd132a08bc4b3502ba6ca2654117896b269e42f41198995045e16342d2902a96bb2d7453b8a09266e2cd403e907aa6f729d45bd8b5195862d44599856503d6396a9bcc96b205723544b381bf20554dde3659044a6eb023c272909d23394d865988960a6b72ff4500534b8d1a4d82896c8d512ba259c478894b037e44b299bcb5d098a2822896c07d266d40ae4b4902b12b526564ca82eb038e4d3c81ec08f09ca44b27d5c1c50d9e14147d5908694c7298c4fb82c913812c9e1e680d0932b15e41148233207a26549a5936526b608bc114823326964d3c4ca86b90a5e4d7c59386cf26ca4d5c3bb87db244a14129b9c6b30d560b84349827b258d2c9e59393658d561ae48f7535b88c60de46c58b3113394d4e56c8aa5169607ac10653518c22193281ec6b9046640f42318995269608bc2c686ab0b4a19449ab87750fd245dc9a850e38d9e438a9a6d075211d299616b82cb14c9298e16b82cb14c540f635c8229046614bc9a7935f132a08bc9a5935b244a163435986ab0d724d34349864b05c24d5c3bb87db04fe40f29a6d2250d7218449ab87770fb64d4c5528a3905ae4d329adc6ab0d7212cc343864b26ae1ddc3ed9055164d4d3656c8bc9218628e281ec48f26a62b645528bc914722d2c8ad935b1e352656117934b244a4d3c11482330a5e1ae4364934d26be4dcc9ba82c505c21a34180876f0eca118c2bc86b306f60de41e583bd1b16427481e84af132a4d929bac6b9045208cc297934f269a4d7c9b9934b08c618dc2d085790d661aac9b083790d26156c3068536a6e708bc9a5937105324c84476904d127d4dc64a2936f8c6e2a8a9b6c37506f6362c24453618d0e0f1c9b0837aa6d740f49b4c99513314d9e48b88ff134e45a44aa536595362d145db916915ad4d8e4fb8a35138245a44e853618af21acc3558693078e12246c58374a69b08cc9a782290a5e1ae49a6935f852606740d680d126bb021c0468f64a69b16942c68233269608bc91282992699110e35986b917fa0fa42fb833307e2110a963d043258e40829adc1511bf54cae36086bf0d723d9c18b81b708ba156c07685bf2656007a9acc19d035a03429a9c6cf0a092e9e3ba87e926a64d4436785cb174e28ea9abd22526ae4b7c4e29087211e2f229abc8e7164e421c9aac2d712054d4e3bb87750fb61fa482f9351a68e2f224f7ca1313de27348b489b891df0b5c16588eea69f15e41199348a69b24e44a2902b128d186647088d3119645a446644438c32110a5d1cbbd098e2e8a58dc6c90a024d3456e829916354d3614c89eaa1b3436447f534b846615e485e934983ba) (q (ReplayFast.packedGroup 6 0x1364206933300360a3c9748ac39e522b0c6878d151a0633b41038289169a2952561cac3007e36b4011804d0dea1e247d08e389587393c6ce8ab3840e1afe5a688f08b8f4db42c083d2862f08a411980b1132a42f4247852f091208bc061808f010e0334067808d166612247b392bd00e20c5c36086bf09123d9c0db812b25ea4b2495b8b2b091e0d5c23183a10d720ccc2ad834506de112404d801f079e034c90c8bcb09662acc1628b510b4a171c0ae8adf0e362d949678ac296a32cac55190310eee1dbc38f876502ba4d8a559c25d0d724c1c5598b9316a2346c6ed8e8516be3a8a5c9cd231d72377c7478eaf16bf10846424ab3a5ea4b2459585a5138a2d7c4b484390d8a14043e987a112be42cc2e38a3f05a22aca5afcb4d05ae138a5a8cd211c463a3401e918a887310e4503408383ae0a9c0414b33816242f40668229046616d419e83e9077e4db2594c03f007a38b2237d16f13fa29a41688b2888d311bc2344b2ba44a2e4a58dc6b30d561a448be8b1a95231acc35592e281634d9405849cb8d9649324e0c1bf263d1cb6366907d2121171e505935b140e27b44e589b70d8e13f40f587d31f9a43a221ccb3305a229d20b0c4b9173502c611982290a5e05840d3819f035a033405882eb1e9e060408492b881631acc0b081a7045202bc97489ef046603341178995152202c421c8b5f14d627fc595933705a244b221cc9690b4a10e468e8a7514f2270436392a916a110e65c98a07141226dc7448ba6816305841148233016a4bd40d3819f035a02bc05880cd0e5a2a4435992e913de4b24978822f132a10e42e38c2b09ce4c5c25891e306e530ae5488161034e06b405786b304524ba44f78233045e265435c843908ba30ac2e3c6b30d56171c34a4c2b89ce10040ed919888732a440b081a7033e06b405780b1016a033439686b304524ba44f78233045e10e42e3c2c50b8d2a460b081a7033e06b405780b1016a033439686ab232611f45484ba395423ed25a6d0eb12052a4698b8a8395420dd24f7c2e105811cb6114823325ea4bc41178995188e1cb44f78a8312b6123c98549ef8d66123c23a83291a5225d461584b3095e203c9828a0c8e5b311c114823325ea4b24978822f132a1acc35586b92326144477e8329091612cc61d8461266648cc3968fb516991cb662392f5065230ec9788f0925862a444bb908f0eee1dbc3b8876d0eca1d0439689ef20e62e8a6e7cfd722f12e8e59c8ac522d22e0a548c4e305ae3ed49a58a9089c74c844734161846608bc2718161058a0b8417585c713830bac17082c51b9d171e2d286b915461dd43f48e5d0b8e270446c84c312f9270626284c111b9171e2e38a8f1382131c54d45c79746171c4c14ba3974628da72ed0c911fe1ae455187770e3e260c4aa91b311c5373e744912c974f1b2c5d345c78b224d1a0b0c4e302c2265435986ab0d221a548be860d0b8e071c06881c70d821afc8eb808b010a05ac0db8bfd1ece12241b98045262d171e35986ab132a1a4434a84e3046608bc2738dcf0b8e3974744d33712d539765c985a51cba2df45bf8e9926ed39764b486c512ba16945a8cb5117274c244b34b5196a223c42c88eab208a0b445994b51940e2e9c4db4b239b5e3aac1018e5c94b70b2c16b8a5a8b8f08cc27186b30d562654348822922fa171c5c9816126b2427458d8b2306f60de47c88011262d2c8e35586b30d2a1a448be84e71b9e44ac58d86b9206a117422f809b08020d1403789c383b6007a2e3cb9309c61acc35589950d2245f4306816117fa10e6117822904661aac4ca86b30d2a12cc34884e71b9e118c2e380c326b210e22e3c6b926ae27143b890310e822a945d28bc90b224d4a21cc6b30d561a44244843d08c648948be869509ce373c25985f906ae169435c89c316a20c641b78f9108c200841f885c711de40c455187730ede1edc7e6843917562d1456b8b231535171e36485c71d12238c4659045041240c2744cce70f22366a5a8c46309122d4474488ef20624dc2744c6b924012d465a8936d0b023ed26e7c14904f648ca5c9c6b30d562654348869509c6139c2598161046608a41178071019e4af48eb923506f6489435c846309122e4c9ab89c50eee40c438f8ec49727118c2d289c3172623bc36486c10d7e40c466c936f025645fc4a24b9388c62e4c5a8ca1f13e22d444dd4b938d92238c5d388ca8b8f1b2447188d911ba171c46549c3888640c44d644e382c208cc11489950d56073c8c9847d09c6034428892dd09aa29944e14b5385a22caa4e1c9c316a64bd498b8d7d06e92d4e0ee8bfd04e645da532c6c10d7e27e6074840893874b7435986ab0d2245f430691d717fa4c5c1ba444394ca270c16489f882c3058456e847508852a0e8ad896a8887058456e8233045e265435986ab0d72110c4ad8b53150612cc34a82c505d62a8c87189749507256c06881c7185628545c98b851506347603e85911b5d30ae81888f305ae235a5d3c59120892d4616490308887265435986ab25c6058456e82330452110c97a848f06524c0a591c1eb21d1110e259816115ba08cc114822f132a2c8c2218ba70b4a2c8c5a882e1225630aa5a8cb230b6a45f48158b50974f2b742474b51a25616945a8896a96bb2e9c9244b5181a22d440dc86c716ba14045d3c56524992c8e0e380d08887) (ReplayFast.packedGroup 6 0x416e27784eb082e11ec81f87ad0f79415602e80631f310e0627884ed0ae20e0219bc4f109de0cda1c1c059070541160a884caa07f13b427780db07f140ae1c190159f2e1f227ffc311064a427a7f0c6df0a153f2636f8f949f4300fc19c4f8d82f629aa7b0c02300991d6601e87589e1b00e42a881e09aef16a42618d769e0316cc7e4915c9dff13543844efd8c12183c5fe4ef985f618a43614ef180da487a725c2eb0d2d3916313864a9a0f391472583631a0d3b9e03d929688bf18bc22f4ee1856e447276cc5f10bda1b0a763c1bb109d179e2f385e50d853b1633182c29d7f042408590569d7302b480a4eaf8c4a188c29b4e9f8da23a6690e864a9d2b15fc5ed4e8f8db2417431186090c9539a619e8f8d035a0fb272ec2351beb02fc2de8df49503198432e86b109022f443078a8106863f0a729c6cb2319206e368868e8d430cf48b646438d8a46343eb87d910361fa432186a10b99014e0e38f5d0d1a060a028c60917a10006029800100a1394614092668ef715143bd85db0c09393636d84830a1539260858091031138fe2be839e9c630d3497f8e2f8aba1b0a563c5a90b562b1a716c3d507a2388e2a4832e9c3b15441974e0799361984880868e9beb1b9480682248087010c1a74c0383821b346018300967b1b1459e4ddf83d61d426cecee7083a3b62574cd9d07cd297e2f484069497377c5748a4b058e297a574c2d305922ba26efca6f1ec22bda6e8c4e10395371e2d48a909b4302948d14d9f869a36761a980431f31363e01b832a96bb0b9c37042ad8d8a2d720c6c2c903d61b342d5818d043206440ca9162831b1d347e687670ede0ab40c6908e8ea343a487787a90ea1041e36d87388203041c00281009aef1b2c92a4a05898612d45024d65804a4822692c5411a49063e25a818e98e305ec63849ef8cc627ba69dc2791ffd34d63308efc9a4718b49594d1d8c52480268ac5ad2165344636d92c085bf199c16f4d0d8cc24a7a682c633240132860908ca089b719a426d4d0385c645624e5c9cb249133e688d890296632cc49b4899c99df119447d4a6b878641e252dc581072d26ee5358a5b13750d661ac8ebd06be3b3a1acc36506b23be2642cecb076236a2623c82320a210b42098e0c95bf2b7c5de4c2b96da280c25c8b6a985340341e84bcb89921e063e5878097270e8c6d04b5f897e13145db4b5180d6129c0a54b338846363a58dc545005a10dc833860695c31b2c945924095bf266c4d1c46513452b0e365903f0b95298e1209042934b11cc826443994c610e24b8c9a512e12a46548908e956718442474aa399ca0d6c6764a9f86d20d747804a91a0ea4d1a545c41708523cda532c42f084e105470349bf888629da4caca6f137e0b2c52f476ba0b6488230cc1cd05ce407a2bac03d1ec514be2a48ea081a70f2434740b1837e2b7a04dc615013502be35986ab0d2245f404dc60d1a3d02369478d0a80ff346c75483691d0901064ca8a9101622654020808d045208cc069809b07760c9484e9359268a136427284b3045e14bc85e83a101861acc35c8619015e0de414992a91d12156c3b589ef00fe15d41048aa30ede1d9486493668aeb3a249548575138a0b2449a45759d122cac55187770ede1c7c3b2857480ff3a2495486b313de299403f8d511a2219044ac81eb123501fe1ab802300a61bd437c870100fe39a470e8e531ba2075401e864109c60c3402c86e301ee267203fcd331d124aa42d28057040642ac03f4a659b8e190427189af25e62fd249ec29912791866058899500820234114823301a6026c1dd832526b24d1426c822f0a5e0e8406186b9015e0de4149855b14ca1dac30c853b1b762acc73246198c324c3c6d48b5f1cad29966de8e3f1a963c34709802303aa00f4186805924121bd437180d901b639fc18b8f308ed7160c0fd8c290a6d026e1b9809b07a5034e0588233045202344ca80410a5e42f40ee81db015e0cbc23a83a101860f4c04d876b18762994069853b0a863b82069c0d30c3333a467c8bcb1a19034e9878a8b1b222d7c724409b8ab6034c04d4575a6ce18647638ae108e6265a046c041011a14be35586b926a102360618995016242f40208087011a08a411980cd019e14bc2ba49e787c2026a2e3c7d1004e3f822bad2bd0742077454880af09b20f241e1837b08ea171c9648575261623cc5328a9f0d16279c1028e56953f4c2c5328d3f1516379c75f8ee51dc2009454f4a8b9c5e462a532cee31dfe3cfc96a8d4a8b8f171c1398b1a8aeb311c2ba80190819171e2da932b17fa29948bb4041a6ca0102200c5d90bfd0c5e2fa933281a70f841e940af8d661aac54540418162265485e848f062e4d6411482330a5e122421e8357045e0e8406186b90b8e0c9c192836f08c22ccc05780b525d24664069840101ca03bc624930700822b0a599d09d045208cc4ca80b10742030c06881c718b22d441f483d516664b2426c9333081a48cc069912b0083010429d8b9319ce342c5af802919ed2f2e0148b5e97272e4c6bb8790972714ec6cd80231c9a2d7e2b9820700ae43d4040404196be34ec6888cff19de341469a830d00b2075c014804123be3e825afcb5f0f22008c0128d6496bf39446fa8ef11b3e38c40eb8057004a0c3401e925f24112d461988a90966708cc114822f01861ae41f483d52592))))) (q (q (q (ReplayFast.packedGroup 6 0x20629fbc2330b454fd62d493f3838a2a429f8c6610d254f8e2db8224a2271ac435482db22260afa829c311213a022c88150518b7a4bc270ac2e90c3d34a618886d920a5191e32286470d85311e1718184904741444118c471c290d661ac8d289daf009c67d4e8d8856105476b4411884e10942088edc9a43360c75381511bb5345e6908d1706c63a32690c35d06b634829a3d09d030149f62a28320a1bb070c86e48338c4249f2188c31110654c3e2d5930f268d1d263a487de90674f8c41951ef9c8a121c32743138da247ba188c313062230ea9f7c6b30d25393e1b48e4ea7db18a414953eb839a0c1a9f4c6b10d25497e92f804ea7bf36349ef8da6a7cf137c1e753e583864a6403d9110a4fb0fcc93e53e386220c4c1ba53e180f236329efc41f1b614bd60e192f4a7bb16ac15653dba4da407a9ecc4171dad4f5e2088de4847f178411f45cd8d9a17329eac7db26e14f4e03c8bf6a7a301dc66c4ff983561b0a3abc629051d08fe06e82a7047e1d5c7fc53cfa766394a1fec4ef09da0ff29e6c2f305de0a72995c241051e0a34358932a803b1d6400e53cb8c5248c29a8c6b10d4e193299fc6d126a115662ac933e9c2b38542108f32a793495c0c453c78c964f163588690a78712dc24c4c4788c6311a9e0c0a3277f070c06353bd8db2192a8a8c1c322a2140a9ddc5ab15854ee616c874aa76f070c56153b58b524dda9d9c7d91ed2463a156c47705594ec6241937ca75f06940ce81849e6b3cd42108e16a75b3cbc76f841f1e7942de0f5918f216e43a21f7c0bf07dd41962a29064a75749c47bc80eb022d4ea609c810903094e9e2f88406a74b151c2d153a38cc21032252c6c3094a4d3a9d0c6810cea1b0a9cfc1c512d1420e2619082a73b3b2c79084371bf54e6e70184211e314e6625b84c5098228a264ec3b3074e32729cbc6d1090e1942083c1cf020d4e562bc857b0d853a6e9778e9aa727239407d8930a7231b44328538989b2045a4a3d389128d4e3e2f4840ca71b1ae43558650872b02e41ca538b8c12183c29b4f439e863cfa9c4c931052a25a29c3c12108b9485e36b9216a70b37bc2138de88b0f07f40fc8587057d4e0e2ae862706a94b0e9618daca3d70f148f5440386260d0c0908402a70301747cc537f8bb608fa201c45d080614da7a9c53f0aae3d4a9bec6d509be142a9bcd3791e054dee2f48314a6f30e9c6d44961986e2582006c2a7001a07c21cac3951f314dce2d99316a6e306fc25c8502a6df16442628ac2a6db13941ec53698db611fc8c9529983864a629b3c5db04c608f2394c3690e5200729b2c49b062d4d8e19e916ea6bf09ec71951f98aae47e29adc03d009d3b9e7738878a6af405c2b444a18b0a12841ce535380da16240fe534f9db210329a2c5e91f07126c206449787e61a7c24b4593840a164c7c18ff8a6870f2483853378862334a879c4f721e54cce2f9825aa38f176406d91c6a40f11641aa42b18092044a0c8c2b104b5032e0e7806307d61aac36085b9240e464a062c0c50322032a995c1a5057d1ed6280843b0f6a1f5261bd32b11f208bc429931f11ba01dc1138913266626645fb90c1096612e42628953132e25f416e8c36a667089c489822f10a64c7c46e86e121820b744a952d98d8e4b62996c6630c3d47d629f836923e94cae118899aa6431b74592531f83920ba480f530f9f3e333a83ec13f1a1a13747dc8185030e0f1483e52e783f2019497353058c22193a97dc6290ca149362d586cb249a394a97ac6cb21ce394a860c1bb21814bce24e8406a59f4b3c6d852e3930e0a6c49252d58c66122a967ced307663cb2961cecf07663ca2960c57d073948be91781b6a5770f4471f83d8a573090c14652b7a206060276dc0390655382e705842d082e3b6a2d6c1c110ad111e2d68446a56715cc2c9423d8aae0a242b487eb1eee1d4c0f3800b047947fe0eb80570dc5387601c8e1ca0cb107c66e906523fd28be681813d201e28bc0c24497897a125a3dcc7c50f714ac617e85bb0d85420e0df9082a53f16ec11a52978b3e1752947c6d509aa142a945c4d5022d468626c8390828f051c8d052558da617523c0c7810995489613d82bea2f3123c244833d22f135a671983171ad114360e7850c9287259414c8942a2f345e41f65219829242c42059218a43f052490cc66d057d48260d08510a4030c1c11a51e38a9a0ca28d9c5b9068e0fb287ac167021d0c5618a854721e939a635586a91cd146860a1801e871f0e3c26c8599079d462e0e38fe6a2ff0cfc2dc83eca2fb0f9c1f486b922f306b423051778cc212c239ec3e707d21acc39e50b1829242c269ac2e7060d19a636a84d5265a34d2332c6650cd214da8b7c0b507d945a601b832e9ffb15147fe51638d720f84230515b84e607828acc4490936320c2988406812700c4049512d81ca1364204511b8f9a132a87ac57d0a6d43be3c58336a1d700ac1c18795063d15de2e886c280b713c4276805b0aee0e22871c6d5232538ae1378e2aa1671b5428550158702405483a50a98db21752324c6270c91427e00c810ea0fb018c0178094a0f30f140318094870713c42768382a0eb13b427584c8a0e7053462c4ffd883e0c847fe906789da13bc2ec83f6982b13b427785d90836419c60a83f6a0cf13b4275841b09911f7627684ef083e17643ee8ffd07ed) (ReplayFast.packedGroup 6 0x32ec08d8703092a029c5f29247194e30c43818c89004a013c37a8f77242a0a2437d8715088202ac65a80ff001e14ec3438c6504f606c2053c4f309ee0d5c70e84870369003e06d830f1862322401281d5001e11040558cb50d5a13cc0d1804f0dea1bec37f8f770dc61c543af87f3242a486c05380fd279a15a41458299025e18fc6b1868b060e259a24acc31001e491c27984f7005a14fc24a8be70d6a1084243848906ae13a224ac53f005a003c27984f719120da424a8705091218dc80c90088e0b33243ac92e48d6b00b42208be717d2335c38c80fe8a3f149c7fa44f980723e1a27ac52d0c2d13a631b91310641125665d836b1912003c27984f7183e4e2c9b59356888330c4381826104de046c65d825d09ee13d42208c671fc63c346128c8d09262fca220c70304c209ac12e844089271d644034441815632d40d8868b18ad06c62a786bb03620a4c2f5843f84ae0fee00a81e087b73e5c3d683fa833303640cc42f1a4f20e7a0dacc8106d62f720d5c2690ef5066670f802d242102ae05581ab24b102ae0559247194e02ac20e928c815712cc35a86ad09ee13d427c868f033238fc382801b081202ac0da8cd1083232320dac41b18fd02ae35686b509661a3c055819909f247ac1be858d0b3e06d427981a309ea0bc45db8ba9177210fc06888b685e306ac35686b509661a3c055859f03320df427c91eb05e213cc25c8a9b036a13cc0d18c0900ee034445c42f18b1a06d427981a309f228ac5108a2d087e0344433419983324a5465392430a3d06662c681ab015612cc35a86ad09e613d427c86930b3e0b1464b8199145628845148a2d092612542d493f318560b744fa82f109f228842d484f314561b2c27b8a27036213a435d85cb21fe200c310876513d244cc15541998d6a1ab425981ab0d260b14055859f0b1a13cc27b84e909ea13e456b84b9037e2ecc5d48bb90d9616a45488c2b05ba2d0c178813110160f6c8a187db03321104282480b89ea13e45d48b4510161ea45f78d15116e08b456a4b4589ea13e45d485a90d96172a56bc6b50d5a12cc34982c50156167c2c684f309ea13e45d58bb7177a124c24a85a915ae42ac5b64ad789e631f427986b50d5a12cc34982dd168a02ac54d859f177a0b1489b822715ad31f611788b8887f16a4365907f1f3e172a0d5c4b30356068c21f818318fa394491c84b30d6a1ab4934868e8a3f147c60f443f98fa05e421f41138026006c0894c7f886231fa91cc2eb18f948363ec8f69277d31f625981a30356061492180ab030e01c48ce86b50d5a1a542c683c50b3e0f2c90684f509f2325c63e8ca7092210645d48bb9220e22da906c0ab035612cc0d181870d6a1ab434a83cb078a061492184f309ea325c63e8ca7092210645db4fdd86de157a055c4f30156260c05584f5130212d44be4cc1a5c625725cdcfdd12fd2876248841d1735058650e84c302c1287650e84b514350ea629885290b4502ae0558c97074631f41d480ab192e0eac8138c08815748e40554c89807a30c2609c5f70a6d3006008920c875302ac66083a9192d02ae27a84f91faa02ac6098c89076a3002609c3af0762304a678c47319e150c617c84f30daa198c71753ff89aa4262889d11325220a4435393fea85f11c44c145778ba615daa16c5970b3a14daa15c4f50082184436886610d1e1b0ca14c5990b423aba912c2812449184e309860b0a6d509e48984731235262e4c9846d1315471e13791c6829305243369235057e4d4c7d290b0a84b086434f90cca8470d4c61d54218cc246f2a0fce0f1e9637a2a0ec07713813fde0518ff6a7a713149e94cef91f233bc47f4c41808a3102a0dc1490cda466c20582bea11701dc8454c47827a311aa0cc5a90b222a42a0bc0bd003d505616b90c8a40b48148104ff783863fdaa09d31f046950461df8fc10a4e3d1aa07c047003d4dbe3308690a35706fc9b7456d806e46aa2b5c56d0a2a15aa9c5c025009d38be2ad8e2e8f731ee4419431186224e2a332c3110cc9051e1888146a56f0c4495b4fcf86223f3a881c31122052a061888a809d1f0c447474eaf86223aba75fc3111d7d42d618890b49dfb0c4477e409b8622026a057c311015d4d76188935c93870c444e152fd86224bf2983c311260d2ff61888bfca3330c448cc5189862246227d4c3111f51401e1889006a0bb0c4482e4d1f8622347a814c31120513fae1888fea83170c440c54fc386223f0a7b2c3111ec93d9e1888f66803f0c4400f4537862214da39bc737126550362368faa97eb12e45fa540b895a4aea99cc627090248c27fcc1a91ff14cde24483789d1b109c74645cd8b561732875c3a721d54bce3679338a40f157490345f18be24bca0c8c0eb03213a463308e909a6b151499b45ad8dba34d20e2c1c50b594ae608f92b880a3188c0284a6385c2298a770c0611dc10e562da8394a0af0c4482b4721837e1c829a0c2ff09c51e461b1879096bf131c5af4a8b885e2a2a992c59f26814b4e05e9324a2a706f49694137826e454a836c3a10312061c7ab880f20da1a5aa04c0b51f31501e03d85911f5d437636590dca80b428424450df8daa437a7f7c1bf1fdd500e36d8510a8030a3c14686a927ff06741834fad8d9616a47d6918ea7fb3b1417652978da64a5a9fdc1c515854fe60d682249b8f07046e347b98f72)) (q (ReplayFast.packedGroup 6 0x515612092c6a8a71b4ca28d2970b3e513e35986949d1f3a3c718544d8212042c00f544b838e023c068519da33a023c84e48fb91e611ac47d54499d56360c1d98e84a88f3eac52250d9a1b2240a747ce8f0c4a0c4a915c5af0b62184c9374d29a456183c69451eb82d2329a88bc9f923d51a9e3539116a88b2cbc1688a02895f0d0c1a284aea887281461543db883a0f6aa20c1a500de3d9238cd1030e31414e8298184a87f0b444eb543d85920b5c46949f185920b5c4f851978816208a572caeb15ca2bb48cb8ae6a8770b2416b89d4a873166c2ca85d31d5e34643378576a86f006c9105435811e4e6684e91d4a4b30d349b386271016184a7f3d09d1f963f9c92c40498092043a5cec16117422e7425e8a1e82c34e640b0535da6ba4d62780cf0122ba005c1aa54339d1612229f9c34309114f36244837aa74318bc2af50ed8c5e43b2202c405022d40f617d85d30ba2165481e53958d5e1b042ea50c58d524312251c04925690e7e1cf84a307b14dbe0358147073d471e01291c6a6d711b48184f5580c60f0c25183989c83390410482051ae539066c182071c8136067aa8d80a6cf379472286529eab0eb47aa5357a6de139a9a7c27305214d2e7199000a66725e449c829912b54c362ca859b1f86362297bc62702514bbe7d5896aa5cf261c9a5895ca5cb4b94131826f1ba54b9670192e384c239ea96dcf6f0521439601b8e22994301a48724297920a0a5c48d445588aa0a2a29ac58b0a6d100e29a840319414b6646680fb120919ae2f3861685870b0c333866a9c33378470c52cd8afe1a2475786830c994ac631993068f3b1e7441052958d624a5215ac2b50e293f3e31d8ed2920f02147e74297852e241a94ac58b1edd46163369184a51b157c29b52798d6a0262934c5a10b323dba75dc0171d7549660078354a48f1ab480e524385d6167c04b523983f207ec009852703c148d69c9899aa45f113c24452119b7618ec6df51fb80ee279256ac6dd15a947ae0078352a3ab071c0c146858cf21a128b9d25d080d450e2ca86d3207b166c33b8d899ede0a2a551cd8915460da481e51379d1606da79fd13706e9352e6a58ee306d23cfa89bc37b09024c5a899c6d10c7d36266c48d9506c6338a5abcb6b16ae12dc5b6513188662d12892cb45086e40e2889c57b0cce14da87fd0f30c5e14da74cce99091d43b61a1855ea1572a34027506980623fa280cc2f3014a4b627fcc31124dd19ae33585369fd70bf44fc8fd89e8b3cb431d8f289e873d147a14ded8cca4b3267fce1b1bda0da467f4fd3884210dc6db4fa98d5a3dc6074901c9acf355c6b3841f1ab91a16342828a82ef05dc28481d29be745b49394de1885a10bc2148eea99fb27e41a84cf399e637ac67e835d1be533ce679836906b633d2679ccf306c637827b7c6310c5a14da257c665028e12ba7abc1ff0a62096a2c2c58505153be62bf85369d77006c09442b5856a06da75bc6770d060a2a61ec04518793ace50482d11669393e7278ebb0c7a3aca727c63b0c823ada687cc7917b20da46394d0994ce1c12302c6050209341e6838d0f1c9e3422687c35b06ba343a740c65d0a6d3466757864a90c701f403d88629a2f345c68c8e809db336ec96d8d909d3704248cc4e978c7614f49b34e8b86ea11441bd4e878c6a1cba741d01104b20a32737c6ef1f6938c671586b106253766224917709cd28767418e8b1bb228747434e2f806a3162715c6111c3f1b443484e0d834e37be0cf81849bcb1ac4353864a9b4b05d40b581b69a333a5c1b48d18870f3abc1c34d638cf6179a66ac5e70a6d334601e855723f5332635a809499774cac2374cb5a462193c2a38eae995f038c00f4ca7819e03340db4c9790a6211407d883e9927069c0d680f0991b3f0c3474c898cca315a640c1a90342060a63fd30d136131f63e0847898cf1af4357864c98cb13cc12b4c578b0a0e7a254c4a91ff1164e2b98592847f3c447398e571d4a08fc7814c418cca12ba1edc0db02a200a41ed870f020905160a281418282007a61ec459224930ce035839c8be717cc96e4c3185923eaa612d19901a1308691a8316983f090416d9112981311b44cf4bf3a00e2fa682b82248b6b069c7e98f570b6a0fb25f3c03f06c64e2a5f2c25d1e192f7629e8f70977b34142054bb78a8a41a25d9c2691cdd2d165a28bb31c1a10c46f24bb38832106c6f74b45a5ee38625a1c66305ba1a4a56bc069036d2b56314864a95370e6c1cc85850959289e57e82dd15d9003e0078c4093f3003c7174577801e15da323c00f0c8d27a60078e9a9017003c9ca44a5801e12923bdc00f269d1cbe00793a08e33003c91742b1801e0ac238ac00f25cd1c1600793328e07003c95846c3801e27e235dc00f18651ad600792ee8d5b003c76c45e7801e179a329c00f1c6118fe0078ef88c07003c39745f3801e30f227bc00f0ca513ce00785f289d3003c8b94495801e3ea2074c00f01d1110600790ec881f003c6d24387801e3faa024c00f00910a2e00786c2836f003c0db41b5801e3b6420741b19d5e19320d1c6e5224d04be29e8f6f0c05046e36d847f0c9103fe2f591d48157176c1448e6f0f3a38aa007c00f09e613dc055811b09122cc46108cd517d2009465d853d195e209c4ce8c9308460e1c66440ab801e1aec356864a814f24bc232892a801f) (ReplayFast.packedGroup 6 0x27a4800536d851e0a347b781ad0afa510299acf99035a0a3298ac1ad28810e561a08395138544de060837b04621224682859f25cd181e30384889e0313dc53193ff0aba18d2684c5950ba207ec780855d09ed181e1a19462830b019c0db41758062025402f859521fa0614303925702ea0f8a303c69327e63f0a1f1cd630cde27e482e418580e205ec3438675050a3624684417583420612060c17501820f8c40e44a1925e51744b343e3846203041f1846b06f643141ba822b09421afc3039464894308cc98a84a0a1e301ec03e886d1f562182857c66305d905de13f906a818308c41f18175218a42bc11580c10b664a5a060c37b04660f640bb86d3018142be660860725cd128625984a09437062492b8696894327a485743e382ea11ac119837b218a0dd4118822b0942286c98a83e3103a12cc4f486bf215f477403d93cc94374db4250c37506f64c5436984a093d3341424444a18466074c86293950baa16bc060839f103a3ed45ef84a12796019c89b439f99824b9c0ee828f048a347a060c5d50b5e0f4c060806b073d03061ba939504664f2c0078e8b018206da1f1d2e71982332c147829303b609e450d4175846600c40ba90f104624cd4115939506ea42bc9b9800f0d6a06dc4f4809507c60f3a9b9d43306f542be1199335006243c41ba800f215e05fca598e8b26e64a5aa2ec29b135d4f368ee8a9903862b4c7b584fe95a7070c86a918f157e480c569417582ea4f32881c6b10abd05d6118822b006208cc9ca86a706ea3a2c1a2833d2966440c4f4817528b952ce0e994b4a79717541ba800f26e54c860dd88569283070c0df883e88d7118c11894b308ea193c91893cb0c4e11ac308894088d7256c4b3846b12c5250649c9475264211ac14a8940a96b1ad404954b388c60dea68ac97b1a2a243aa58c97d130611cc4c3538784b647449c354af8d5a101aa56c3f31d454ade4998473125d286e0ce92b688834094220900c915b22b403e807b10cd22b650d807711593dc636a868d0a15115e22b8f70a95726fc12b5499879a025a5aac2d71c9d2cfe59f8b5518622e520fbc1f70449481ea4c81b698a734141a68c530aba0a4a6ddd2231d4208923accce91b7636446b6853f0eb11f46147920705191d663ac87d0a95316f4a544eb58c4e0d4a733c28f187a0a32721c2071cad35d66ba8e431cce080c75a4e438412081c7214d759aea36f41028d84a95302fc112549b83ea526aa53c45d166127be80f819b13dd529614589f90c69427e008909ea9473dbc1474bbd977a474289ad2b50bae038406f8ca7226952864df825aa93f018404c4c7d8f0618e463e460784e60a3a300c6070a3218027cfd1871f3e2fbaa49c47312c1435e5f780a521ad4ba610f92e8a83f2ff4a0453d985a640c29ebc62724614c86235892a9e9716ac9bb40b38166418276ec9bf04b10afe15f9321012d0afe0e686dd060d050615e82bf03e605026f3cf4b1bce10a49eb4de79e964f64a0f4de19bce37825c9cedd1726524aa4ed0070449526e82b93e29503189c02086d115020a2a5afcb5f145551ce21484271c05273e2d585a9139d37a607d88d89b27160429b833f1f052e6e5cd89829aaf37a46c981531aad37a60aa814f1bd1502e33d866f1b114bee2de931697270ec45c95295867e0e3429b4613834a502a0b9c58b0c2505a60b98169036d40e635c9294937f039ca39444388863acc4df4b45a1da3f0a57ed039168a10d457e4adf8db64bea4d1c9a315bd3e0e2c083969907320c2988f82a93312a407454978b020e7262bc6d10c95161696485e68b0316042c24c4998ae312431f549589361022a49cd8d07563b0aa44cecf29123c1aa48c67326a14e0e35c940927051bbe3779352a91f1b4468c548d8b562b82a45c6d10d25362617d8d889b573a9c6d5814f1bf952261d38daca90f36e40a78e0ea90b01043975483a03a208a250d2f109420a2a0ccc43703311bbe8b686ee9347268c4d64201827a0802a40c6110d2d51fe6fd8da9029e3a92a3ec4191e65516e368945aa8f72ff41f654798a8e19ec40585a2a8e33dbc85a543b80823adaa05c19d030102ae13780aa833309a40cc508b85ae422a8e3c423238d4e8e32e93a2936726cc169943a835710dc0d553ff8cce51c2126c11f04992d0e36b8b42a7f71b549ff4cf18d8e33c28dcd23d2371481e0229206a7a3126c1dd8527073a006c294840ca60309cc15785290a4e4c040ff4a2f85c628ba9c2c5a927f5467e16b93d09c0f13747034c8987823224a054fd79a3e157a060d19f018139be1d08e6e9c333f5c78f4de7884a38626f0cde71bc24e126f3cedf1dca10d46f34e19885638629e1cead1d0a10dc6ed439f873e0f4a782cf6505213b767828dab074e3b3257ec41d22623b7257acf6f05252a9e5538ae315f62bf49e18af495332a644b3547792ce51d64978295128924e6491829512711936188864ca8e703ac0db547184920af2a17d42f12f951be6428f1aa8db4d5c34b50499ece1172100c069040140e681c912520922d12074c0e90ef551ae6a08ecd06d23c8aa34c96d08d625faa33c627272151969518902a8c7166c369905d1f8643caa30c31b11f1517ea2c8f58a1ff43fc145545d8da61a52a2dceaf036219bc1455459810a022c00f5457824a241a47dc8fb11fd4b4647c92d111fd))) (q (q (ReplayFast.packedGroup 6 0x9a47354af3837e141227ed20d09f91c660858718954f258c87f45cb8d8a172a22ac6ad08a924de36d81b0898f131c2608a1489772a9c579416182c212ec49b4b2f95ee2cbc1678a0297531124205426584ca374c1388e7a84cb09941338e0296d7069c0cf8180916f2ea445b8b6b1b8e2ee276cd3031dab3b041b2836b1a4d3b0676783671a853ad61f08374817302e4a0b4e8d9e563b4c1b48d469c87070c9da4d958d564fba69cc6ab0abd34de35493e88ed71dac91b4b9d868e4e8222ec407203a50dc92e41719ace11720b3c17102ce06da2dfc6750e5e27e42df4455a05a127422a841296bf2dac5608b2f09322d825adc06f1ecd2d6678383691a712d167678f15083e3caa184c309061e3b22583cf1b1e4210c47654b059f861a4a45ec8bd098212d45ac4a2d945a280c4338dc714412c0e33093a692c71acc5a2434f890611fc1a744138d5a408a208c4110825252e58784b716051046208894b086234da4a5c41128fa3b924a2cd95160a12d4583493782c22d7c5ce44dba06a136a209d3ad1d1a3bac2098f36918324dc4a589650f72258a45ed24516b5226e4a289a712aa1ee44d048979136225c46087b9117912ee5ce84bb098e28d26e4cf131e4e107c7664bf3848e2fca6e0ce5316d9366635886b921fd365626084bb162d36461e883e125752d460768b509acf1ac435c86bd21fd30ce2be8c329a6f106c76a4c2198424742671c9f90a6d33260b68cc88fc71f8c69683b519c52a7e88f88328ccb09bc69b8a9f1d820d8c77744b18cca12c25a9c17d206d2cce6b38fd3166636624ffc1a70366445a4f8c9f116a627fa546c6d3015e175250fca8d242922be4578077143d34ae31e86411b91312e13f90ae89b7136c6258536990b3f0c3484ad786364f8236fc06515ad16c67a68175802a426a060c0c10b6205d436f85950b363464a1c8687241126d66bd90028eb3189c8fe45b1990a1d640ba85d10a96030411886df046642842ca8097136a4b9c99985b124e91d6606090a10eb133b631d853d238d2eee4ce8961053624a23accc8502ea0dd4060837b08fa0d5c2e8823119da40f433b8233012e1b7c973900109c616c414082730d1a14443ac819b0342131c25f94a50d5a045c4a18bba99db32140ba837501820dec23e85d10a9608c436f8ced0b2a26d66c48f6f0cea26d41494d09802a491a676c233012e174411592e7200216c46848f011b06138c35f89c505a224d2642c59f02e905760dd815d0266250c4d54a5b889e52920bac17501821b7c64245b1a3ba01ec35f439f9db20e7c676836519c50e7e1b3836b1b2905d62d880c1046205d436f85d51f2a43141cf881d1f6a135452d45b181824c940bac5b106ae030436f8233272a05d400880170126443c04a45b181821b7c11985d51f2a43142d88d2b074236441188097232a370491592670c9537062458d0526653646060823306f611f41ba8c0106a934ae06086df0baa16c48628f951b2225b469580c09b230304119837b090611f41ba83550022005c85a823125ce443c0494d7b90c63b9a695d10f0466024c03193e699fb137ca2945979e2e1084700456b933a258414c893e894b112c25242b3930e243c4ae88d90d92028c84540c18b2e15ac67e80c10db21d5c9f686291a0a048c08f86510c960acc9384cfd8ad6165c0608cfd1a55343e7d594748ad703042b586290db21d5c32585971a1d15ae2cb80c10c6e170469591c1247e08c4a1c81a903420be48f38bfb0ad606044d98c0d183534ae2cb80c1046234aa6b7c6251d6934ae36c85d51f2a4e54937854f03c2004479f8175127324e44ad42b3856618fc2d98f3f090d343e9f6811f24e213de62a84f699fb46e4a1c4c858baa31562d785b11ff1165e2cb80c10d7a0c4a2b5cc2d17b2343c6398c55007a15ac2ab8289225d1d666bd8d6f1b823a5c6e24597818250e40608125a45642a205ec1250179159e7428e9d074a3aaa2accd05090d11ae1d98d2a87bf256c97c8978817b02f499440c188d6030411883df226e23ca1efc2310eb2152c2e880c108d608cc1ef85590ace0bec682848d260625b4642884d00f636446dc93790e5e15f47b74567a3ba4ccc973807b24e915662cf875887bf03043ac82310456174423582330b8201c40188597012a41541ef9333050e3414629848d1dea3c747658e350aaa156429f856687bf0f7c61d459780621d648e080c10462152c23585971c8634147b79471091a0a3c981827b19f9390e999848f26051d66060848f0eb12b4e03b84e28eb32b4c7c180c108d608c49998d05091a1d6470c896c8eb303047c182312666341424688f3045611ac1d0875907a64d4c7218f1ea26f1afc682848d26053e0e060848f1f062b4e235930287bf0ccc62991dd15322b4c3838f690f421f648c8918d25321a6c89f83df16d13e0e060846b04624ccc682848d0062431414790b52016018c67e932712d933f60448d3b232e25ba303c067073905d63538c3b1f2a33f2060c0c10ba20dec1ba81751f0646e43034f8382ea44dc06085d104623e0c81e93cc9f0708cc921417586f64f2c89b83a101820dd41bd85d30ba2152c11881750b2a4f3417d930d1ede362419f872f0cc23e0c5c953cd86ea0dec11986bf23ba01ec602860682eb152c1d085d30ba208cc04b920f20d205d29e5c23126e7) (ReplayFast.packedGroup 6 0x3e643c74b5b80ba037c9be805d11760ef411a86e5064e16fc12580df0b1a2d6c62c878f166234dc7754b5b80ba22ec1e585bf04962d6c59892a91d12341427182d71a412d6e45d8f0d050a01741de82350dca152c125832701be16345ad833f062e1e3a5adc28516d22d6a2dfc5bf05ca2efa3c7d1131e0e1e3a5dfc0df00ba2efc1e5837a977f16fc11a854b0496365406f805d1ba216347a78f590312089413c85991a06403496d83791f320ccc5ad8d331d121b348ee910f1f3e264a5add33b13e340cc75248bb81be0dea2dfc24b238248fc0c443919686434219fd0930cc20e44952424b81be01741e3837a81bf01742d080df0daa137c3498fc31b2a4454588819f1a6e1c248508fdd046a0dd419f822524e64b5c1e84245848a3dbc149900727f1037e2a5824b01be1b5c6198692849701741e3824b0a96037c17b85990dae12246cc86d705ee089c2df83748497017412588bb079a0f140498d95270122ee2a580df00ba22ec6ca89f1077a1b5c3498fc3067e0dd24f8c3d106de0f9a45dc0df00ba0f044f88488916f407c0ce86d705ee2d0c6ca8d3705261c122d3c1a5035a2d6a1a1cf6f0b4d037e12581d301be0d0c049848908a2464435a434380ba037c1e5837481bf092c06f805d0912076c1a183c706de0ef445b8c5909120a1418b90931a0a474245bd14d117609e445b48bb8272138a1a1c489263222ec2a580df00ba0f442be8d371b2a076c244824b03a645e41ba8345068611449b78fc319121a4c03386af036d2eb66b08dc5084636d25b4c24917e5258e610857f255d22ee244824b046a1a8425984630b1a341459586bf09c6477454c8c7f00ee421416b93b524ee2da245bc5990b42365469b855f1f86304a3c7cbbf11762f047218bac8497092c17280de881f38dc3c78ef68497037c02e88b70912258c72480891ece0f2c11a840f050a152c1ba83450686007c12585990a6d103e17e8ebf081d258e24480df116e062413c8e330a96042402e8e49087a118c1ab858d046a084c4b185991b2a34dc68190ed17d214dc0f485f708921afc54c91dd18fe394c3ea87d90e821fa410685c9206618ec71e878f1df522de272805c81bf037c3708f0d01be11f402e858d09be44542d08d950daa2c44850819f03421a4ca5781110cc63f0c57e8a4b1b560f1480188b69b570f448068225046927b616c89b3059a27b26b9d3f9052530ce4b1848881bf48fc06f4ae380263e2206fcf0d00ba4dcc06f84890a962a9e17b85991b2a1b5c55341399bde36aa06fc13926e6118c11380df11d527c62e7833d033e0f9c35583068273152c0f0801509124dcc17b822706ea341419e813904ae2ee209cc65d25921a0487940df9262211449792f51209020e06f846080bb04e402e927f06f5017609c8c3323da0ea402e86d508fa1b842a591672692020c31a9191101526ee4f889ba8107152c3708ae30469017609c8c3323da152c9a481db1f8615f402e86d705ca020c349405da69215f42a5922303b6459c93f805d012e020c69b92070b4f4c54148408398b2139c84f814722ed01769a4857d0ade152c91181db22ce49fc231825d075216346868489205a38cc041805d240d020e259817b1532477497386bf18fe070c03d93772076360c6d88d791ae6369c2d3853d010521ee03c887aa1b715fc96390d0953b21ec5498a6f153a26546e34ef58d0219d452d872e830350f4a22413995420dec550813880bb025402e918c8273152c2d1813905ee1b5c370880b245e0dd209ccc330a9647b49118ea10272060423e90da8303025c0ed854b0b4615f49118ea123da44fc1ba8181068a112477a84e7240f2e4c973519185fa08d289fc54b24463a848f68d0521b70dd40c0d03d046904e68f6854b1f8644fc619854b244643f47508285075227a412d8139241e06040c4848903421cbc2278374830b061475d92c09d0715fc868906129564b1a075c25704aa03ac8084c3398661b5c17b919123da0ea42a581e11e1a168c9118fc3002a15f440586931d0618d42a5901f0dc2066c273837b089612c2741d01f033606747414c33a002152c0f0801524460ea411a8ae31b76436c12c4ae3851a06b46dd4a4593662b8ca1f8a4496231b5426a93f0949301dc524494b80f62172111c22320c106166198185258125164a2894b162147f65f48234a32347048c851c7852640028c8d23f232146e66829000a3232dac8c6c54b263e36ec11a5171a56e24a289fc6d5255944de31d8bdc9acf1aa46b3512fa5b6400288fc93322274cec887c63d0c823caa882c12325a542a67b7853717fa0cfc2af509b8a920dea160d11305813f3e7e78ece9b7f477403c84e29b67357c6df84231b65415620e8dda916f3a9c7568e9d1d46106c24888b6a07b3f6411249ff833e27fa801c33f07cd3f4e8b892ca9f073e641f485b906a53cbe7978435083637e27a6c85d098a224a79ecbfd1f31105e6ed84171d4537be6f78d209e6f3cbc78984231bf93cbe7018f19083a3c9a707ce0f1e7a108c7974f079e363c8420d8f109e031134225920684a70be41294ef5828e12c223bc98308ee261a775c5d718b24122567c55d22091ce60cf8738959b1b5484c4ab59bc637fc1b48cf695632ac455a8acf0f722b326f7c15302aa356a2dac3ed0b6a37ba773cebf16d52ee61328ddb1d5a)) (q (ReplayFast.packedGroup 6 0x42ec0634ded911201dc4ec4d3da01a3a4266dca8b1c1d330e1b591f9202e4d6a658c2891cf50cee01f91df0675328e76c8ef5187531a63158dec981f04e446549ed834e067c0c14043a952010c4f6459d8b3a3f5ca164beb859a04da34cc3691a79124e690849324ae05ec725816302f6124c13c827f24ae1a6475f8d95044a48cc74a4699a63e409c77d45b182460a32249d25723821a642d841af8d521ac435c818a82f305e492b8cc3092632c40d78c79083e31c465144939962124c0d78c7902f63fcc92b82f905ee479c8d780c3181e2fac6348bd8892706bc63c9257185a336c2498bf082f301c40d78a6704fe05e2658c1af18f23fcc92b91af018632c4661843117c2303e616803d23ea32da2c5c17b079244e20d7cff30d5e303c8e58551235e4d0c84c92570d6e1b0435e802f204e38748388f470b16023c62c81af0bee0dbc9464ff3a72a1d5681380c082f3472c0d482f702f24ff211dc755242904d632b823b02690416219802d020a3fcc191524591724324450422387ce088c1f44efb818208d26f8cdf108463bea15ac1a503520ad2086c0e10219490e36b93ea84eb3aa431d8eac81c709d40714fdd84663f7238cc719009148de9c6945a9e8315f47a0522b837a23c2179c2f305de295290bc145202148362608ae0a3e747cc0f982410d721acc95f52098a6e401c0fb4eef8d16315a66bc02719ae405c77752079d761b7a7bec6d128d915ee2a3857b0c8d3a061de90a29a1334247c8457b8af63a02071c0e3184a05bc7be51f38036004c0f98be8a3c315343954bb7886e2eda8e1c14f1195466e1e48aa09e8315241de85a29ddf0d9c9ad4ee58c52315a6a9caa1018135361df87b28ff31fe49594d2f9dca354c69783651a993b96772836706d23d02772ceef06d63b928c8d0ff1bcd39f62ec85db1cf9062e14586472246062a6b4c4631ad22cc27e0ced912713026482890b0536246a25bc4b718124782063c1c5018d16d62da8fc099ab1aa49e244f589ea153c66a43ef93da0fba8c6c44f222d46062958527224632328bcd49d046945368038234951337943474a85a8ae3d6253ec6b90d823654a3c90f294d329f453488791b8e2a1243dc87b1511319e80e8410835f1af40d78cab18ce529a8a4c1891b0a232a89fcfa523364522892c37906511ce68928738a08304cc82051318c7e4bda302c5db01b21812893c7091cd31a2c370473988fa0cf4734873907d9449619e86ab0d7211f48f9510f8afa4e92881c28f0bd614da0f8c57303e117369a685cc8c9b1b44a1485990c9943d611989ac9e9308cc4804c3f987e3d22879c6ab289d30fe8798c3f1dc543ce1d883af1b7901162288044a15b13940c440b9834e02e2829c6d509be16845824159837601e40ac503b89ca1a5a0c3c04d202e484a0b3c08f2269042e1a883748213071c0c381090216059a6eecd131cee0da47364d859b0a4604a434d859bba36140a88eb097a32f449a894291c3d27ce23192a913e633ba817c5ab1521400e25c8b0e9fbb168c2be941e9f3f50c41a84f6787960f2434b40d38796034a79bc061224d2d3e5a782d714213cbe0478b74936f0d144db4b75838e4d1a1a8c35108fa0d52502c6830cee166487f49e7940a2dd22adc55b13cd2cb66a38f2b06c63bea094cf2f1e6d01160228128948b006c12392a489d3184c38a861309d127ce3138bd0937b26f452289f305922802522c2d105ae2cb24dbcf67262126ce4d982f1136e29127c4c4892632123a7b1cf6324293d5e2ab81e69e0f1cbc273844b22ed34e67438d389def152c7504eeba15a15a2628c203041231420b3d19902cd3a1e35586b30d2139061d491ed1d0d37be36a86909bcf27e41a94d178c22168468b4de1878a40bc7cc4dd99d0a3aa468d801d1c4137162a691689b6b152c9114c4b8a96168a52ec68f18961a5a4deca6d137a0b2c52e44f58a4a13d268bcfc32915341e6838d169b5701a44df82b91ead341e683820315452dd65ba8a069b0f359c23049fd874a164a4dcc9fd13720b5453449fd85a60b644fe4d8184e603c252bc26f238526de52b82cf136d27b611294a925fd129e6c08d8680d703b403542f193da2912035c06b094e0bc26ccc5ab235513460a884d0817306b407880b898cb15741aa41c5838a31944b34b239c822c8a69cc69122063212699cdaf1c02053c755445d88ba1daa18ec53f0639338e5388a5514e61ee452b4c658386212a129c25318c9332604b802f199105964058ce2821b05940864d2182ea4ad252dc57b14b6202a649c6ad294932263188702984f309c46a493d927a257a188c3111d5e1c0a619c6a91a71308675793bc9827044457e4bf3844a324c5f4406780ce51ea2f9c5f3180127be16e89ee9783038487a48b788c6379a3c7c8b709661e3a202c14308092e762dc8b9c8eb31b6c3ac41f7816e07da2c1c2dd242d088e2c18222977f37849ce44038a52100a5adc47d1bb12d5e8f39366954f071c82948bd89b250aa45dc2e128a922de18c91248f1f0c6489845bf917a2d5a0a0c2490281092e02e854b0496037c5ad8513154e092c45b85bf00ba22ec19383bd18b22d6c06f85131b2a163480f819f0f1d22de1258b5b0a96037c02e8513116e2a9e5538b30916f22ec786828504962d6c06f805d0a2636541de858d203e22dc0cf80ef0f1f) (q (ReplayFast.packedGroup 6 0x313c1018a6714a52f36616863723ce2fec5298b87807a009c29f855706d23baa529cc2d05f20bec6398b87189d0a9e8e48c2d05f20bec17b82a714a631cc62786bf23ce2fec5c3cc610512308a529cc2d007a009c17d82f70a7e155c5c342a7985a0be417d82f717b22f4c35f91e717f62f5c14482a714a50bf665b80c1235e030c17e8be1018630b42ab8c790a7e0bec17b8027007a2e1e1b4804d0dfe1fcc2b486370d7d0bf663c8c2d18a2299c17e8bed18c6009c01e83691ec50bf629f8c2d05f20bf45c38bcd17b246dc1028bd298a314fc6168c5104122e1c5ec4c5185f20bf463a8cdb18a2479464e4cdb985a00745f64c63985a0a246314cd181b203f2664cb2b139532d62a38cb51a3e191a651c44923ed328613191a8990718ec9094c69807a320c31c8c6899070dac9c54c69a02e2f72435c44910d527f62a189fc951700c4a4f486ba92a006c8ac486986de323a42fc3691ea5063e433885f10d621c4436818f10d113f636584fc883b336c5458435083a3cca1b1cd8d029e3a12023c0471385061e1b1803f030d30a68069353243e37ca006c5410ae64acc3fa8f8b0ea600325e8c2a70b2500362ed800c975b00c45354b87807a009c1b48cd10b2242025c2c031013113a65b584e891f7436431388fa970702140b18f65194d2dce11782ec843716ac10d4b6f9a2e52025aac5371f86202c34a4b5180723dfa5a0d3d11f22004c00a8c829673137418b44038a62100a593c68916710ad60d382b4964312f482043ef817e0fba562c1791991115e0ce8456892b05e424a469f8daa1a7a54ec2dd265929160df932083ef16dc0fb40538466014a252c4a5248d165e1d985968cd715343354907838e241a19fc4d9067d20162968c6887c71b4c1f14457835a115a3e3c17922691f0e2a3940a859b0b34853471b8716502234fc66126610566052813306fe056438d87a10f860f7434f87c683f72d441eb40df9bda291a033c39d00ce0e5a059c0530afe16840fd86890cde037c37080b281bf1b5418886e1046902ce059937d00a608d410f848b0daa16848e4857f01be43fa38cc175257511060dd81bd109507ee2d0857f291e4df405985a10afe07ec6b3848a83f7014c26f87090daa02cc06f82352392087c14540df89be1c62059d37d00a6120c059866f0cee037a059d115033606e426f87090daa4df423e84830b42428423180530afe163405981fb201a34f43728805148a11040c08a9c948b1a24952801b081242842eb857f03f63a5438486d5148a04e446582f10c1a14dc64484e2888307ec0f48440948b3a9c82a8ea2900b168440248bb975a22ec701841d1b6d22ee20d84351ab9201634982c5201a15fc0fd86e500a607a42c68441843e362435f8c7f09c6477410680770e861d1c39f87450e821eec38f87650eea20140ae908f04a2250c36284bd214e461c5a0425196e62de45b78833164102ce36a85a1239202cc1de935306ea27e477c8251043e1ab2128c5a123921b5405983bd06ea27e41e2806d222a066c26f870926fa120c2bf928b1b22362422082e1200107ce03b90888167137c3848053046a4df426f805311760f441b78327222a067c0ce81f3281e137c9be833f222a06740cd86d508fa120c2d090a1239202cc088825101e2087ca57425180a60abc128861701bd22ee850916100c24bb489486e51f3e0dd238cc6630c9b3a548068b832549073633182e1244a1a4a059c01b148a48cc95240538166014c87140b39b6a16842bf81cd00a608a486d80b321a2092429b80411b6a4d4ca049013117607f48b0924323922b142c68bd10c9a0f1c651837b266519365e893592486004c3268b31206a38b2326cb2b0d7e2a6463f84e3276a257c5aa8992839b15fc65080b30452434494e9232816708a46da85a122c24d6405980530afe08bc94e92cd225d02ce114857f03fa006c05987191b6a014c56290db04ae19340e68b2707211936296864d20011c666da85a126ba15fc57a40538452014a36fc1cf06ea03441a8d2dd06a1080674a8c2880a7014c10090d1158a198ca45857f03fa004c38c42018402014c36f8db50afe07f4034935320ee434400991610b424d641e8836f0912361c38c831721b51c6617091208dbf123c100cacd00a745842bf9061040207f434690db00d22b74868824f0036004c9a982fb00a61b7c7c383750d0219d42bf89f90a6e16842738b5b0f451b7e8b0857f20c22b1456e86811d31080634680530afe47240fe90d126a6436c0098201240e073c244840b2162139c2d09429290a0782100d1c90afe07f400d868d21b64d4c259805308c62b142c682010e5e52142d282570a5a4b241d490532626011436f81cd28ee2b844a3420180d21a042bf86b90c5e114c77d86df039e3c1a029c57f038e47241149161040207f4868906100a606dc009801705c6340c8078113290a090422987189707004c7164b39a392358c2f5821f21b52b1656285472392358c2bf940b0d1208a486d81fd04f6006c12b4ac58a8e4ba4020801303c129ee93d86e0941b1b44188948e914f29ec11782310dae2e1c45386e1164a2e1411389b5141a2fdc5624a0d96724c7c5064b398dc22e142618b8094f708bc53d88a7058a163417482dd136a2ce41138231158a2e1c86e8137170a3bfc5c14efb8b423f0c87f4ebf8386) (ReplayFast.packedGroup 6 0x418c0d1803120f1064e35184f10326065c34e84eb116a3ebc5d844d7a2c2014c038858d0d4613c42768193032e1a743368651078a1b9426b88b31f5e2eba336c22b22c11946850865089af3a5433680532126135ca4c4cfd80560ce62a191d2807f13c4277803f06ba0ce2646c3a5070101be84e806e96832e6c99c94b096272fec62b4a5d9ede15da49fc6a71f3522ee8b682348e873b6c61d405180a234a21bbcb4106ed19a61148912870f07a41054251927e0a5449442119ff20e1a0ffcd050ad5073623e919282bb43648a441218242154426f86d500723c34944860d1c3a4454285819f19fa0dbc0ae90f721e6157c5aa415d83a242f405991788243154485e90a109be074436a8d931a12048470e93b1222a066c0ce819f1b56073452e815d0b320f2c57a8db71175057634b868f03fe3232090c6d502420ef4334815d09be142c204847d1c39057609084df1a121b542cf8d930aa2142c1de8669062e14440ce84630b1a42840e890bd002a03941978285276211f41628c510d724d3c6db86bf23ba138c63f82110e861d1c3a287bb0e3e1dd40ae8cc7097a250c12841218aa2137c36a94210d1e2f5432f865d16061dec00a8121065e11f47ff4a658d2e42bc347441d962610745328e029a1336ac8508d930222137c0e886d51aba198c349868f077a02cc2888669033634249fe42539b12094a6aed0a103a20bb46ae4db78d7e2b4e56991dc9b27137c7868d931b6e40dc1894db79b263c346d2d4290625297691d8a5d049638726c9cd930ad507fe32f8d6303fe3b8403683d49ac7358c11a47138f961c4a6c9c4df0daa14440ce8da50daa137c288819d0aa2364a6d5cfdb252d369681b82929b27166457a42ab82620aaa6b1c5bb0449357685e84df03a21b5434b8cfd1b2a08d4288819f01660892514cfa7055604c45144d179ae608d2684c317025111863bd8460962710747078e030836381257bc88f16262bdc6d08b0899b7113c24540ab81563bea5c1c0ab17052d560558b54996b02ac65a4cd7815652820d7c0ab035d32f6055926a809302ac0244cb7815648da658c0ab1a1113d605584f4831702ac0c54cab81564642653c0ab231915ee055857a82cf02ac0b34a8581562a12502c0ab140913a605584e8821302ac0844c9d8156379a251c0ab0945324e0558e40990302ac7834c79815636aa0b2c0ab02c9296e0558a5a98eb02ac6494c738156450a0c2c0ab030931ae0558ef498c702ac7414c6181563c02209c0ab082511560558454894b02ac2524c51815652ba1f1c0ab07c5313e0558da488af02ac22b466b815619aa621c0ab294930b60559246984f02ac76e4c238156525a4dfc0ab137d2a060558a80920f02ac4834c1b8156364a0b4c0ab02d116060558580980b02aca424585815616125fdc0ab28f103a605580e897eb02ac75b4bf1815650ea5f6c0ab24b12f8605590fe97b302ac88b4bd7815647aa342c0ab0d092f4e0559278870f02ac1c345f3815617ca5e7c0ab194d06d605581b4917b02ac45e400f8156003a4fcc0ab13f115de05585768c8f02ac323480b8156202a3bdc0ab0ef51cbe055872e856302ac158471581561c52382c0ab0e091b0e05586c28d7702ac35d46b581561ad2356c0ab0d59179e05585e68ca702ac32946038156180a279c0ab09e50a2e055828a836f02ac0db4bcd81563ea25c6c13317e90d861b58360915322a453f807714212e1e0558163289a05b40074b4186f21caa59dc0a51d7d2bc61b783ce959309fc1834ac1920615944804a6785b203ec6ed4a5391522e3459d8b8b026e2b22075c0eb2085276603b918e93731b7c0888dda927b06f44ae48ad8c1a185429b487b924a0a5449d46df829a25f46f4892488ef11dc4b6410581b2098408246c1a52a3cf235ec42b085a380a35bc2871f491abe1048fec8ca3014c04b460b86ae508a111d16d26a6088a2cec8d712da01f447942fb9372291c57882d713b10bbe17782f515810bde456887b119508ee2ab823a836743e41ba41738c76380a055c1731c3a02aa0d4c0590ae23eda0d0c8d72306238a0bcc151020105ce0d081b305f60bdc0b991cb0d7e2a640d48178888324f44c94179834205e46168be1197a32dc60d8c43004a14ec10291cd19863eaa0b9c4410156068436086af0d7a19448f3902706de15342af8f4723ce1adc36091cb02e511060d091c5015506a60d09027015506866028fcb235e3f2c8d891c9188602ac2a481a103520bec17b803903c211048ee86bf00f6080c03b92e718d6138c1e3923d0305110605585490d7a48c48f3836f1f22182c2ce41b381561abc0d081b309f214420d9c6af0d8217540d086af0a2202ac0d991af23362b7217ec441184d0be61dd8b40815702ac65b42a78a7e457a055c2fd054e31e417d82f70dbe2f3c055900105f239448f340ab985a0a041398bf117ae10dc05542f985f20bec35e82f705da40047778c8085fb030417e91af00e23f2a36fc2fb05ee09fc92b91e720010bf615380c1235e31e45338cb7018630b401e802705f60bdc1b48b87009a18dc37a8f77242a400461682810c7632c2153cbe118f20bf48e480c1235e030c5e68c2d007a0a9c2a5858d03660bec17b8c7f14a60da47b691f5003a335c99985ab0742483465591ed0b460ea454c857d283e428436f4a5398e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32fc1d980ed196610cc3ca8c8681db064c18e8cbf0a86000c1338ca50bd2301c27884ed19720c8c64780ed195a10b41b2869d192a4d148f4849b1fa20cf45c540ed863a32fc65c8323191e000c1338ca5180e064c1d985430bd20c6427784eb1946112407691e90be232541e990eb173e0d5c283850917b10c8e603819300560d6c19c431d9972064c18c8c0709da13ac29f831d0cda32cc21981510f02334a18ec6870005099e60381930006108481f86eb0f06202465f86870326108481f87b10f960c6460384ed09d619b48228cb28327064c1ab8e1d18f5072e1408f0c832706ac6038c7b183a064c0e58c07196605441338b510005099e001854d09e213b427784eb04ce0c9c0908a23146a28c41c584af0e79099e27884ed09d6283c50a8bf91425072e5508e1d0006307427884eb0396099c5118bab01f6053c586828118d9099e1dd80030a9a099c19e83e722fa17a45fe426789de13ac4d041cb89da13bc26981cb0e72267a0e5c4f109da26320c9c14d039632b41338cb315422f8c1d081930f921e24006851d191d099e2728aa083973074603800309da13ac0e58cb320b6329417c8687192a32fc68684e521420eb45d041cb88c612cc0e58c1d085213ac4cc41aba4ae000a0c9c4ed09d6133206ec5e101ba0ff20bdc3650a7e0c8202dc7990701003627884ef1f41000e0068cc5180e099c001805b194a05ec63d8437032505ee0068c072336099a02dc41f084631ec2c58c1c8007099c0068c070006466c63d400384ce0034603805b197e3314276803102f63294833831d000630747c68c9482f72f8c013854102f606ac191877d1f2e32345d68c94835700c41d2833682f705340bd8c1d03562ce462f433794d6325218ec02d006213b483387dd0f5a000c1d08811192a34940318f9d18d9099e662805b197e15046598267063a31ec1d790750f9a1e0c191802717c50c76659826700b632fc0068c0715420e841df90151929099e662800d180e106c2188435194a31ec60e803309262a84066944b18b10036662805b197e003465983b118f6099c60e871d0d2d099e1d88c7b17ca10d41c18c95076a13ac26887cd0ff6207c622806d0b121f3c40b81510052150441086050a42317c357922918d90036662805b197e0cdc652831d195a13c4006826718f60be470e851d192a0d5c6478385197243bc3cb4267866e329403884ed063210dc3aa849b132d0036662805b197e0cdc652831d195a15042788c1d01ca0e2463682091f0a325417c9365292a31ec62f84490766099c0068c2918890c761cb8c7b076610ac18e8cb8872f0cdc65284f109de13ac17c8c950ae20eb41c2879b1f2e1f043fa8e1d06ae1abc6368389183a10bc31e84788713039463b4337871231ec19b8c9507560e5c65943ab876a30521cbc3bb15410cde1c48c7b09e20e143cd87970dd61e2c8338415195a387465c835706de0cdc647438980560ecc3ee438380b213c427683ab2056201a19cc4d70671016e662805b08aa0e0c63d854506ae301c8758c95072e0f041c44397805632e41cb8cad085613221cbc35700563ff4652854521d632542be8cb9093a307421384311966126c886886b072e181c7d183a8893b0d5c0158ffd194a15148758c95086e32e4213c02b0ca2323c4358389876232ca1c1c45506ae016c1c4836f180e32e464783370f1a1e6455083a1077a0e0c64a438988aa016c66284ed09d6301c656838907420ef41e38327192a32cc1c184270f361bac3e69067100e132c652907318390e26656805b180e1154662849d192a0164351863d06ae13c427684ef09d611e43de87bf1f2e204c1c485170a4217f2351c42f24fe307224eccad00b6301c2a48455198a13b427784eb0afa3d0411986d3197206c431c849d0d464a3c1cb833d17851a8e5528ba500f6231a24ec5492249104e3568413205a112c24e828a88ab1a8c63d8bcb198a151463e869d086232cc4598c1d179631f466285450d3a107c8758c71194a115466e8449225916ce1ad8cb888ab33142a28bcb18fa1a7420f8ca521d60e9c63885b309e213ac22a83a90d1a1a0481691ad1622413c5cc8a8f262622ba22ac5d30ba2115466eccb906b6323a63ec05b180d31c65e586a300b631c4662431d89de13ac31c836508f2494418e4c71980e31ec656854508561a725e5c5b3192922ce35185b300b61d5466244c989de13ac264480789da13ac1d590448f2b1e0c0a8911a8eab301c64a8c7b0a8a10dc34e46a38b66016c6628549180e325435191b519651a8e27684eb07560e0c3cd87cd22d2307421a90448b67016c6628c070b663a0463d45b38afa32e41d88cb307821a04351841f0eaa32941d4849b0d5a16cc1cb46a3878200ac3288c8f0d461e0c4038be28eab10dc20f8c1d221a3292351c4ef09d61bac3e09067194a21ac656863906ca11e21d8c4ed09d634d41d8843117951a761d383830f2a3372336cc0719660ec463d465186b649f426bcf93066d13261b28c7d24f90e8e01f8be280b7016c138c3c50eaa068e2be8c4a80b7409c64a8c7b198a016c218841f086e32cc652819398e2307202dc193188a016c3cd87cd0dd61f9c6629067194a068c659868d18e231b460e82710c0218ec65c41a389da13ac1d184c8832f0d6c19b4193a2c208ac2c6807100a6135c0c980610afe) (ReplayFast.packedGroup 6 0x313c5354277894a30b43bd8c41089612a2116c22d0c2d06ce1108345036608b63149390844317ac13b910883671a2c33f8221213206cc24782210cfe1a2c84c81b3068a347424341b39ca2088433f868b213208cc1a285eb04ee45ac1c4928704b24eac8ea8015003600641b881b3045a1a2c33f8689091246043198d8b067108b611682ec86e31a2c33f86890ce618fc77e83711e7e0f547bf438984424d641a293ed0bd609dc34582dd0d1206cc1b783d9103a3302110c689071239441a282770d1619fc33985eb07b2153c0f0801524da09dc2a781e1002a03fc00985eb22d60304682823522f247dc7f58c8922da088454d8534868b09dc2f5834504ad0e5e47388d50536233a1c4c2771e190dce644920886e319fc339863f1dfa31221a2c01525110cde10e81f881d3153c07441c99f6a33020dacf6b1ca505b60518ebe81d317ac09e827b0c2d023e3448687279219bc33d8009051615dc2a38ea10d1204f40478089012203a498f8f05046a401c0b1c60d200103a62f59007164a08d2004c6890d0e00249e4402f92be30c44a84009871217943448687027a03a40b68163005e00240668bcf011e2e0c54291ed0c690026074928306e6469c8ed83450a8e1a1c09e90a1029a07242cc92691ace002424481b4839303a49418373234e476c1a283890a8e1a1c09e90a1029a488c56290fd250e06d42298488836b3c4478d8f031d96305c73940e986e606d40e4833703921a243438e0d06e61ae433d81c701d107260e4822f0d1207243438aa706e61ae4042808b0a8e0e240da922321fa4ebc1a285e5027a42841b8825d23810dc6114801923b650242a385a30cf61a1c8138371072e1c1495884890eb50e5e98885b114b61d6a1b8c4bb15ca23ac61884a083930e240da854724461a243438e0d0bca19ec5929178836b1a243438e0d06e60e242f286b90a8e19ec2cc9269011e02446b38537036a07246238cd717b62fcc90041c98b32151c6b385e5027a49a433781ab079642840e4848906b20dc499941b59fc606d468181c917b6358a1b9c5e50d721a243438d0d19360c542be855d0c5e44040c483c50b690d1609e83450a8e16646b390a116610d16344868706e64f242f286890a8e0e249118687027a4284598847508b20d141cb8ac5263e38348bc4397819a241a1b9c6870d120e14231813d21420dcc23a4393827a185a1c4c5e50d72151c2ca83e31ace1a242ca859f0466151c337867b0d0e04f41c2940506f20e4c23483888727343483e845d033e51ea1c4c06714be1d6a09ec13d0d121a1c308925724ce06221c2d02724fe062209ec13d0d720e149c8413d870a04f433986d10c2218fc17481cb06f63f021c2c13d0ce618243078647200e394409e860f247604f4339864718aa504c34593988277004c09d4383843e44aa09ec6090c1e184436883830cc643f409e8645031613dc80392e9257a504c08981c709d104f630892670706340c30890fd0cc604f4004811325d244ca09ec383027a3d7436890fd0c1e4e449c68eaf03ea1754a0943838da23ee4304860f0c22428498f838324ae06245b590ad09660e241c9946714be3c340609179201a0e146778dcf11e90e161cb8dcf07090e5e5cd89a3094e16447058a4a87270e0c92b8b7487131b44308860f0c124c7c1c19257031219c40c590071a3e2dd411a4385930625749ec892487071844933400380061c921c0c0030e4d0d7600186f086b7000c391434180061f9219cc67f0ce60a2a19bd20f271d0c8e306861517f90c766578f0484fb1b4454442678cc638920cbcb5319a9064e125848e83233794a45417b802a1aea08bc4630c9e11d2076c5d10b3608cc2be8bf51d5e19dc5f08c730d121a34118822b01da4d4c08b8c7518861dac0bd9185072610142568c5b0336025c17690d3247606448518f0f090a208ca378ed9170106461a089c282f715f41ce801302f5045e5fa868d0afa06442f6876b07da069c08b8606832315f42cd86770d1a2f84033845d07da069c08b8c2d002a05ee7c880c081db3abc5f084f3159e102c0c884ad00cd037692585fe80b7422c0ca919e801b003430485950cde32d2006cde50aee188c312905c800b0dbc8674003800600340028c7a8007000c076803117c6009c8058cb9185e317c1b4803d0512287c0274005800603b4018800510d2433a006ccad1972064c006842d005a13bc275836524a605ea006cc7b032603b400184ef09d6475c2a68033196610a402d835708f61ef47c890271e8e3e5c1d08cbf07023252002ccb9001a00142aa81970f121fac9164005800a32b2006c00d18f500fe173861e800b000c2a78be31972003463d803f0f121fac1ae80dd0006001465285e901da155480486370c2e122c2478e5126be1b8499940dd801a0ccc1ba400d801a016e001854d0e5603b2006c35701da00cc001854d17c600348138f7f1e8e1e3465f83a100b63252002c0ed000a00cc00190cf01ba2f8c1ab87970f160032002c00518f5037600180ed23ae32cc2a684f1204e3d1c65f9285192900160028419084209f413380dc84fb3074076800318be32cc13e91ba800b00143be87890745001627684ef04ce0fe41fb80050a3216cc19042678f5e1e2c1d141ab8a8e19ec2cc89f90a6d03b6076819383563072076cc07032600ac27684eb063a)) (q (ReplayFast.packedGroup 6 0x34347bc900d051e0a3435c93f88227031c16290a1263e0bac2508fab005e3414089868d091216fc78d4113818e0b14850931f008a0bac250802f05c63304a32932f00f6044c08a80c705d60b8c98f8045005e0a3c14981ad033a309c2948f79058a42842508fab19825194997807b022634145dd84890b7e047c20891cf1b71047e0bf817d1b65045606382eb005e42840cb818282274c7c11a8d0521420714074828f051a1ae40d6822503d2403468681051f5625a42c892490e92083a063c045005e4c7c85080c7022613746b48115046a341469192b90912047c0b586150ce219f407483730b62270a0b5d31f046a348c26e8d05080e33547438d731816097471a8f1f1e423c4478185410ae23c842ec830f03aa3c7488985570a46100208fc113018e011408a802f1a4613746828407214212246b4808f075e428c7658f2122263c4476c841f171d045608980c7005e1b4c05781150cea16542cd8d88822b2a340634113a63e00bc0638045022608d408a8385018104560048e4b01d20a3a057c5d1015d044e0048ccb045629f40894009a1ee002469b40c7818e4c7c8508045198212840178bbb0982045434b90f701d2448c148819d02d5045698f808f070a34dc6ca8ccb022608d42bb8d0516063722089c2931ae606740d68f59092a4eba063d31f19825194022932f00f6428425081c5005e12cc26e8d69177613fc3ea87d90f3e3da406390d5013a302411581130b1a0ebc95083de822742846828489022641a411292671d0d044e85084dd1ad2090c6058f0d1b9d0116017931f2142071c08a8cc128ca08a4022808f2246047c0b584dd011635a412181fd022613a2121c9e91ae905ae047926720d9047e04782c50d1606cc08f4045822a4c7c1148c09177642842508cc109825194017816b008a13740bf868d1ad227a47868e1883072eec319862d0912101c5508822808b0b8c1628233263e428402290370c6616340298b310912398c81881eb291a2cd2022c1c71996011409d8183273105ae08a81c7046600bc0b586971a6e28bc1d4923f1c1a4ebc613829082d704545dd802f21421374045816b19962dd40898183806a0c720b5c6a90d7218cc66a8c5109123c3491f8822822b045404782eb005e4ae40b58d37030505ae01792b9038e022c0ed8c24822b0bac01783b10486022c14792b9051a18b466a81150c25022e0b5808b010a3d945e74243805e0bac1d88243076e0ee414982790c250ee601781c705d6090466a9287268d0ede0b5808b010a51647b285f287630bac0e393a921ee060e149812328bd047e017931f0b6238cc85084a1038e0a3c14691470d520694a2c84892142060c7039165187e04169b084b7219101165eb811f28b100be98f83d520020bac2b5804509ca00bc8ce8234805f4c7c2b5804521422a641ea8c7f0d960ec480082eb0d7e08a48ee83b7096a04141d7903b01d2340c1dc90cb1a1a00bc1be89888773250c1fb4105a63e15ac8508a99076e12d41ea822918fe0ec40e291dd008a139480082eb1c921afc99983b9207617e40748d03020a0ff44e586430b520fdc865802e87fb428498f8a9907aa31fc36583b10d7e170c2b283f721963434017837d22890fde5bc8c311691041698f856b008a139480082eb1c920ec41ea8c7f21422a6411481c524921f643f483b726660ee481d8615065e03a4681860d091e0e8435f814d276a172473f8ee3005e158c08284192196384c8168f308773428424784e5011e388c58343b7a1424c7c1ea82290ad60114272900105d60ec41db808f03263c6a1dbd0a1263e0f5411491dd042615ac02284e520020bac7248c7f07621afc54c903b01d2185468183b72666123c1978f3b1d623b7c104865906d20a0c79c43b78d7e0d5c7928ea71e3608142448e59087a4034578840e808b428498f8a9907aa31fc1d8900105d61afc97385910982483492085ab0faa0f8c3cf822923ba01ec27e83b925420edc04e831926660df41d78f2506f63efc1ba8c4f241e01121eac3b1263e1afc80090a1153208cc11581c523ba0f8c2b583d525ce130403d911109fd0f5636982eb09ca51421d8d31f20020bac85083b118fe08ac1f183f729621394a2943b1a63e428474485c108c64c7c80082eb0d7e428454c8b310ad611d423983fd23ba0ebc20292e707aa0ec2202c5c105d60ebc11a84e50d4240ec4c980e90c2a340c8198ccd1b4212d403889ab1eb2136a1fec473214211d459882eb00824d8c4c983fd26ea52c21fec59109824e121fbd31f0d7e428454c8233038a477403d80a3018e3da43ec856b1d12130482f43e39236480c48543d5a63e137485084b308c60f8c9548d6908ea3a2454c856b08e626ac1fb83d52192335481983f981d2340a1fbd001046608a40208c7f12364d8c2c8930f13250f8e368813d0c910f56850931f038a118c26e84b3255235a423a8e89153247742b586cf219201ec239850320661f646818f691672463c22d899287630bfc34b80e91a060ec481990c8876313044ce43af811e092a155c13103d6509211bc237055501462418fe100a216542cd85d11d5e1cba1d5c40b1a0a3e921d2c6e103261b7474c43a381f6248a1c9c64f1339045601a854f05060e4c08a4389846623921b8c92511d61644498436786e20d9c1b28d5086e33bb41b58d2c868b) (ReplayFast.packedGroup 6 0x5ee08b80d102f606c42a58db503b63a8411a92b917d106c608b80d10d1a1a1c0d8824b0dc23b6c682848d1db20faa0bdc1170d1a1a041c2901f0336152c6da81e11d425004808817a870b034434686870362092c1ef811719824cbc0049499070a08d4a328d0500f636d40218aa2870b092c76d41b18d0e3b9208bc3b9070a16842cc86750d02045c6c49269078e137c34384870362332c64e8359074a089c8038d2307bd0e96346811724d2167c06882352646407a1c2cd05022f13941e383cd0782137c26c859f0b421664068868d0d021a1c1c283b9074a06c408b91131d963a947908f031b5209b449990651e220c5c717828487d7444c4bc43b98d1a167c2d0859901a21a043438d1904950e1627283cd09be167c2d0859901a21a34343948f0496064c6db81171b510346340868701560e1406884df1d31034605583850d0e1a0474c86870d0219d405583850d1a490c20a872f0a96106c0ed8427081e391411985a30afa46d40488053039e0fac1dc8b5701a2069c870874308de360c7428e9d074e3762207c72f236a08cc0488687081e1afc2718c9325ce073c03e844b08a615ac5e993de884f105439780ab070a08cc1db92d4883708cc8f691b500a64704890801108360edc31983df28ca3274683441ba00224e4722860a882b08cc77b43858d0e193c8718385046602ac340880b01221a3492180530d0e103c3198f0f046602447528f21222609b44e28a6312650e162a5823301221a3492185a309be0e147b7840f8452103a1c2c3c701561a349218c051db20f7a055c23301561a3492186870c9e426c1c286b91d4201041e69359238d0e1684d82330122083c59580530d1a19d42c6872f0452103c31992690c5a2cc47e98fdd08363a9422183850829106e21c8ea4882b2cc420a8f4b11d110565d393b512f5103e59582330966163463f8a9927760f8a1c2c5a90b5619a44e78a41157e4134568435198fe0e142d4844081570d4411986810cea1a1c20785990b420f1ca478375091227e405582291b15103e1a8823301221a0427391ed081e409c2a48f410a5e42742588c811961103e11991ed075219d41a8809109ce1a043438375081e427420a84890a9634647ee857d06aa00643d14415846602442278b5b0e5e08a42ad440f86ea08cc029867506a21a347e9809124861a043439139081e39142278c0528ca2eec17893c2881f08cc048920b25ba19d41a886810d0e12249378c57270644c42be8bdf179d0d462a58681039a137c119809127ee14ac298857d283e2a0c0e783511fcd025604a896e880b3f7419e931c88033d041ba43fd8b3e354a1fbc8d91296232a1ead0a10dc22d3c53f43b981323aec5e943b78c522fec77241198232394a1d8c26d04d6380a1d7c95d130a213c6d0897a874701e48d14385a5ce2a6435f8ba718fd0dce6fe8f131a823c8c6768f26863b0dbc76d430f8cde19ec2f381aa84cf0f8c35f84e318fe366454c420fa1360de41bd820f09f23f82121c029004a3382107c20f024214ba107d0e30a2608d41218f71041d090e36a86870a15083e871824b0db624dc08d935113f215fc81e41c58d0e1a3402e4197926a25620c2d039051d060e7008d451c7639e4081c02505120364081417d82ea1d8c5f44103820605b609f870e82d71bd409fcf770ea630648a7413b9ab6378c1d98e00823f19bc33d828a81db174c07640c78222380a04ac3a311ad00be14a88ec8013002409e802f18ae0034862402f805e002409e931f18ae379431286230122504c06382eb1c56152c0ed8115241202547734113930220cc4bf40c7818e0024048941321424c7c0e2813d18ae188c32784631bca1b447228ee5005e51dc4a386cb0226387ca45858d09664ed428087d70f76047c818825102760a5416988ec827724ac48e88331259047e4af80bf022b152c6da917882274c7c004813d1dca4284a3b80c70c9e118c3688e45005e0b141718fab0b7e23044b040c7801204f493786d11c8a137464d904f04fa30b4175801522410246004813d18ae188c6f286d11c8a00bc04884dd1936343409f827d08ae32f422e409180121b4409e8ee518ae188c0e38229018e044c327846324de3914017931f21420244a04918b0a3e3eca089c2e321fa318c1334091a8ee02444a285bf14c23eaa048c94728ee02442c68cd5058a40c44ae8b5f0b22338a063c229038e002409e864f08c649bc6f286d11c8a3b94017931f21420bac715904f291616340298185096643f4a0480911e9243d44cd939f09fe1f5c3dd80c7163e2dc44198b76818f30c44ab409181222b8444d8998812316ac2d48ab1122500be01785a10b32002409e948e808b118c7a5402f89ca002409e827c801300bc02284e5001202440448f65018e044c87b903703660a32089c091011242d2063d269216900260178045018e49a401780450012031c27290370d721aa433583d8820b3c3406040c7805e011400484e5018e0a4c0ce813a818f00bc02284e5052642d401a8c4c801313941758e490012332c8c480891eb20a4a022d31f214201140e280c7058a0b8c17584a119824cbca32807b020a08ac60490d51ed21dd48438e8900f6071486a87071f9a028c0b693e50d36423459b4105a63e031c17590a1008a330425082e3058a00bc11a8d05022a041408941159936))) (q (q (ReplayFast.packedGroup 6 0x12cc25e89810d3e1634566800d130a23d4062895d11b20b5c49e86cd03e6213a089c8f5018a2574006898521422364663877705ae044c42780772149044e85088d9022604cc9fd8980822723d4062895d001a261485088d9198e1ddc38f82d7127a1b544be93b902b62494079811308c6464a089c04111ea03144ae800d130a428446c8cc70ede1d9416b86d50566044c5669369130e0a6449d863305161a1432a8663050a08dc4a74113808225fc47a80c512ba00344c290a111b2331c3bb876d0ee61eec36a897d02ae464c9fd848b1302044c590893b0caa18fa0abc8f5001a2614062895d0d9a0cd485086d511b20b5c66387730eee1eec38f876d02ae073c87181cd27f61444231897f130225f42599153026620cc40c892519b224ec4a78071213a49920abc8f5018a25740068985066a428446c8cc70eee24f415986cd109e025c4be80770e3e0b5c84590a51b62065421a8156866b260c19a898711ea00344c280c512ba002446c8cc70eee1f6c678897c856723d4062895d079a18444be82b3130652c41d7d04d00122362159c97d11ea03144ae90a111b20b5c20a897f05664fec566898114be1a2ca5642b3879a184485088d9130e00344c280c512ba1b3447a829912760b5c30a860d109e109c84582b3075e02748038f99044a2ed48064415818a0f34308898712ba0a64682893a879b03144ae800d130a23d449282d3082a428446c90910eee1c7c49e897d02221b7c8aa8ddb13021a2c0d982ed212646149a98589079a330220ac0c512ba23d449282d31306421c3bb87db082a0cd44b6942f25e5105666080c5801a2614117884f263e236476388f5012e01dc113890f0b56430486a894f0e0e0b747e686e11b0603147f88983096608149db4335801223642238d1113060cd4308892512fa130c117895d05aa432219ac447045e25742238d111306236400688f505ae0cd42c683a9082a3f7484d8463209a25f219ac8d912ba23d416b84471a22260c19a894f0cc61b4434784b308b240c2223c335129e198c46c86d1001a2614427844708aa10c434f868f0b062604259895d11ea04cc366919e888f2364308892502221b7c2238ddb05b223d2223c8d90c221b7c088897d0d16116a19ac335088d116e42788d911ea025c03b8d61098639344c14455888e253c4c18455058a0b744ae8fab08b3118c3274455801a111c4a780090cc63df4a458db51fa5111e00488d9130625f426182a5001a261447a82d1210a213c2238453150218645cd903112b9114e4dc88d8888f23d446c8b7312fa260c1738a8112ba2e6c826433588620cd434f898111b23444763884f026200344c2897d097a111c4928b5d12ba1b348cf88f4888f25f446c825d1bd21da4088842b84c6380a19ac8d90c22249408886df059e376c3458e4c818b23d40068985045e089c4278ec70dc2243c03b898321ba42e42c68a9d129d014636b8583223a1a42006c23100a200345a0897d1306257400488d9209a23d2028c0c5001a260c028846327ae51a2028c0c5001a260c4ae8fab058a014427b8e8f0c520faa062c00d1306257423b8fab19824b9c162932b00a300244dd400d801a08cc427822b11ea4284159400d80a21d644bf896d085625ec0068629127625f423384470456243a006d2310eb225fc4b6842b12f60cd4119884f154208ac0068d150d4e1eac47a845318720312215c00d1f91031638680c500ee10aa229c6d908fe3f2432944318906083a215d0a111b110a623e820e884f236403b884e883708d41738f0c882b26144bd895d27ea260a037c01b002646640374061803601845f4434384660d0c54c91dd08820f8c6db90b7032d104e47c896105920b5c4a98d0311b9103e0688acc86870d0c61086be853725a4498829b13610fae43d895c87d315c476b43d58a4a14aca5143cd8da219cc188c60f06210f16368942905150ee608881c705610aae7e68765055503b62be80ed0b450e960aa88d8818f4aac06343858626487498243818d921b1453b400b8ea63ddc14489fb00163d5a111c36b18d107461b58bdc8353008c29d81a8830306044ca40dd8a7a18ec641826d01b9063e1c0874f043105768b682230d12023c34385991176074480f819b033a067c64f901107da0fa42dc8ff906463d041e2937b02220dd48b1848908d205741ac8d85142a27340c792f5142d06c60c48cdf11b105ee00480d1293205ec08b868d0d021a1c0d89281070a26d41d2926f0c9e104c74c8d8327be0f521d2d33304621b8411388a724ee28644558acb172a4f4c5cb4385a502002406894990d1a1a0433a8687187627e41c292751db236dc370848e870b391484f860a83631a34340868703621b848f780d10d1a045c00494990d0e3b6c1c289b524ee360c6d88d8d1ab60ec458d4385836208c4068868d022e0ea4004949902f61a1c93a8ed9156a3a3403f8c3b04de31ac0a7857926920fda0f2c07900f6232a0d8c00901a252640bd81170362003427192e7266647748da8ad70ad506c600480d1293205ec08b86810d0e47b41d48235036239149998db71db636d408a8aa329524baa0d8c0d1001252640bd81170d1a1a1c0d88637236a08d410983a9001236d408a8043034e30ec80889b5127211bc12e8ddb03ca2c6c6bf41b1822e3bdc649417b8cea05ec2cd859514b9) (ReplayFast.packedGroup 6 0x1adc76440ff81fa363407980ff0d12391c0f78ed0844303cc1398a5704423b4a0b6c0f30c6e08847e7404b807a00a437e804b009e1c5c13080d9027e33442b28077120103f60798e511da63f3c0b684931bc609bc11182731cda378c06c80fd1a4d088e0b684931bc603cc7288fcf1da63b3c01880c11fea295c693926f1c5233b42ab803d1d92079c736930101de3e9456a91fc82db03cc7288ed31d9e00c416280c10152378c137816d2242295c1178ed10c9e24841b884631dca42f4687416d9a4e03cc7288ed30152378c7e7826f04e639b406c80fd827e38a2054c27f015103ce74284db01fa363476780f31bc6495c7698fcf0a7a38a40b584e91cd905ae24980310dda2e0c69d40f39a4e03f46c680311d0a136c01280f31da2088c714816d1d9e14ec0128cc31d963b4c7e78ced09d2209c764816b1cd9088e07e8d8d029a00c474281531d9a29ac76180f31da200941118e8501fa3634018814d0ec6391c102809707423b3c29d84db17a24acc2c98e6d0ffe0b2c80586f31f9e0a8a111ce29007a03f46c68ecf00623a14061822f019a033c02586f51eee3d5c14382891cda402c4df90591f9e387c9aa896a81e703f46c68e8501e605340a98ecd01a25262079c0fd1b1a38a48e0802500623a1426d80f302db402c73680d9051205b466840f39d9e00940798ed31f9e0a1429e8ced0446209c7648ecb02d72ea475e40fd89d63b442a58e8509b63b3c07e8ed31f9e14f40b58de322ce39b42748e2882d73b3c07e8fcf1da613ac76880711d0a136c1b1816b1c8e080c20d416b818236d408b8ecd086a05ac30040fd80e213ac7688d271fbe152c74284db24ae378c1b184ed19a203f473680db04f60eac76444ed8cde1c4437b8be71d7a023c33d88cb13f2080c7238b271df113ae7428e2909d6378c004812489d73b3c29d84db24ae3b4c7e784e91cda1bb413c8ee5126513a62ed800b17fd136e136826b1da6495c6f144d78c761ba2211cf2b1e2a108c6ff44d186460c3c0ae44cd9be23bca265c6d726ad13269ce84051da610bc6f144c19a3633dc6a2812519cd12fe2c493e2852b233c46a829511a112ee828855a896f19848d044af88e2266a254cea51bf651fc0a991d71e35129e0318092817302e4a3d44a59652013a24ec5671faa512224dcf5f1a891046633841101ca2efa24acefd0671121e308866305c211e4715447b85ba407a01fc661007d11e60bd869288ef278c4ee84b513c10d0e19e834288d7023c04b41d18c720742202c6bd273910067678e292436349a1edcddb1b063a7475383db1d450fee2ab82a686e7083c241824a8313062460743118cde0c421b5c6d1278d0d4668d8ea906d63a9219bc27b075503fe13d854f07f603fa09fc289027e1d720f3c2610512079c7ba829e84b7208c5dd42119a0a0844149848709160674a0142118c52122a04dc3fd013502d617386e1156502ae7d28ec881331b74722406f813216842cc806f0da2523c1088da50cde27e41ba8327224101be055822f00dd02ae0558099286a48f48ce406f813216642d080ab159a014c2c68b2b016a0dec1de83cb26b201bc12d8b3115ea058480080412811096e19383371ffd02d60558acd0466122412d80b5067a10042e7425b81562b342448d0508c62cac2c681618466110454c93b518fd026604c823315420dec34383750a8e19bc5fd8ea10c8e2b3491740998132049e550837a813308cc1d481270132379405586d11c8a15f48b9925d0c9634dc566923d02c20bac8e09398824f08cc04c91ed0a96084204cc09904660ea40558acd091210140488111024e1dac913816182c20dca093c0ab159a2a847c44099845208bc0558acd091202641758bf10c66099a04cc23308b60ea40558acd0912101423191ed00a6152c0ed93491f8615f41a88f8f08d644e49058099050a096c02f8127179d11ae0e393a9010a1064a2c435183b608bc56682330b4e0a4c6378b2b06a1119e233835288d3315c90e864e88cf0044890445b9a6e034466a4447845e4002133c23304ce4b9a20dc00911950fde360947a82270fdc08981cc87cf0c0c11a43838742025c5c9434386ea3d0437283e7083649bc1254219a5b2244a096c801025a0862115c7e319d611ac6a741799e1a0dea0b5c8170e2e05e2092c2092385041606c828902d502be06c8289027d026e08281dd03b608ac060823108b61b4c6a984471f2a49542d780af01362f5417582e106620e0c8628273051e04941a1845b9aa6119c22d82eb0209116e2348e510466025c2cf845b018111a6119809708cf04142cf8a8c88b70f2449f445985aa0b4c465441d8822439420e43118da20c42005c2630015100e013885e879b1ac41e643378c56100a030c01300c101960328336812308cc04844578a9a4a9a15ac19b05690c560d3831488ab14a4402444782424c92219c5ed08ad0cee2c2853686170c2c19d4427840a1fe220cc011136d10562988a5a82b312fc0ac43cd8d52329a1d7c5a1140904260848f5c8283199c0a0433598c22f3218ac19b18f10ace120828c85330a6470b8deb0832382214ccd9d08663cd211bc5e706290736524888a8227044c1fb415783ca21fc03e88708227079403e8872818b498c7e38fee801b055c4b688f5018a25744be800d130650bc1d7400d92fa0acc85088d90226)) (q (ReplayFast.packedGroup 6 0x33c091935d1541048e95c86b505660a4c4e181f9220a504481c40cb84660a6c63f806b0072121c091406b846631fc14d83610452121c0ed8d0525724664065806b02474d64249828c80d708cc95c81db001601ac091935d1eca5164a4f8063030a456c12084430ace3762035c0cf06ea4ae4682822904662f3c35a828d15ea0a4c1e5827b05720e5481c8f5500d61e3c4cd40cb84660a6c0ed8c7f07f630ec76c8c53091a073c56e80cb1e6e0c247b286a920720d14288436180de08cc14d8c7f07f601041b0832d04e230eca048c5286c308cc14d81db18fe121c9ac836109270a4c8ad827b08b5121e11981dd053510be0c683de883715448b4432d80de0cb21c9c3fd24a90d7e1fe86a685730ae438a4291a736107c21b8df881ab00ec06a86e284db0d7c98541e780121f1a0e8c0b707bd03f689184f481bb36b4055831919ce49d46b580270aae00f464586f50dfe3ddc3f9914f226e40241448db10c6e35e42a7827b22ad02ae07e8db101ba36a431e80ab1ab610bc1c940fd81ba36a46d686410156356c6c68ce7007235ac2ab803d03ce402c6bc40aba4ae363407180ab01fa36bc6c180dd1b5236c42a0863d04da339c14885ff10261fb46d681d11ad50a462ed85d91af2369c13c856c81bb36342438551083636c4071836f1b36339c6d680ab1b0603748b38290890f495c20dcd8d1ab6106c28e8d9b0072339c6d68be70dea3ddc8058d6b0a3635e220dcd8d0836339c70e836f1b3636c46d6853d24ee209a20dc02519cd10060e1884c875701e4885418d816e026c48688f307f625e400484010756256c78485cd129a063446b86412182196c7d5884d12e64fec4ba418f85ea063a200cbb526650fee04d8976831b256c4bb818d12990eae004846e828b051491240b7a666348c1d581dd03b6401c05b94708797270c13c85b087574ccc0fb85b72572076c18489c306762fa4a4d85b1254a09ec66a438183ba09e4a51433b938609cc2d840b7a66647cc00992b917d240340fb80b7002e348c682833b03ba48242af8f8318a50cee0ee8f6e86430f7c004933306420b1465d4321a666341427d8f0f1f56256a05ac4c30ad500861908e1d0642055400685990d1219bc04786870cf60ff461d83ab02ba0e0401083cb0676154c11a8709016a123c0888095001618dc1538dfe87972834245848f17c21444803819d0bd2361a1c0c67b0d0e1a240478c3b07020eae56693eb1566044404a82fb1bb50e062cc829d0b320ff433786870cf6122c5f0848f0e1214440ce8d870bd24532193c01b0e310c86006815506ea1664193829d0cf619bc2cc806f064e1a241c0852d06420484231808f07562f8499b43ab87fa16948038235060e06e447183fd0b1a4ddc4724381915a4482190c6890d0e0f2c92b813882ab00341bc868721661664344808f0cf60ff42c68cb702aa0c8450b8381142a28645088a0f08e616a49bb81b9060e4c220aac6890d0e055461d832d1b8a04e20aac6890b3232dc343808f02aa0eac3e1933282ab42cc92184751e363a940aa81531b5234846fd43ab87fa0f7c020929f11590e06344859907fa19ec65b815d22de4fac02083de86c715542ab8e2686c34db42bf94a286bf0d84698835f1a850c961ab8321986a038a184c1db260d0b2e57e856a854722548fd8900854350a49cb429f805a0fea14ec54b1d5e0c4c89042918bb635e212bce8d086e2ad2125c5430a7e3ca211fc0951bb5088e9708998844308a448b41ef804e0c820c8cd051dca12320c3c6d1090d05b623190d911f64cfa087d34d0b9103fe119899b277619a2014c02919ea008c6ac4029804a00a467240e188e22372041c53b004a061a028c6cd070229e201bc00b0156038c07e8cd518ae014401b92430d2e33542a8916726864d6414886be806f08a45508697006e40ec1e485d720f62c8c84e858680a3002c05580e301fa1a5c01b808315420c9481d83c902422c8c8b3810f0bae0384028902103a6019402440838016020c079c1211541020e055800b01c603f407980ff19aa315c7868aa12076020c88989c525be1afa041c03706de043c62c8083091103fe34b80370dc24c7c11385830dae27cc08884cb0bae316483d81f904ba0c941dd823f06de34e207ec54924ae41c42cf92811a6e01bc62b824a81e7495c07980fd2502064207ec0f300de1524838859f049503ce7558ea90a76154492b91671d5a09d47a88e6b09d23882071ce1d0015036e8728dc50d2d030631d8d4281571c74005404b80de092a005c0f3001639b40258de324ae48ec7678ed31f9e14e4714826309d1012e0058e6d01fa36340608ecf1a4e38a42ab804b05121cd48a7400b81e609cc76780fd001602ac6f182211a4e3f7c9ac80c31b1a38a401e8d650dea4fb47d28c1106123b2415780db23fe391a055c03501c5002e07e8d8d01e602ac6f19257247609fc91e8ecf1a4e3b4c7e785291da238a40058e6d0dda4c0494982871c8e0a9490a8f7b2009002e144826300161d72055c0fd1b1a03047678d271c5203fc109823505fe02ac73682610512012c3b0829c81570bfc76780f304e605b411080ab251217ac00a8257050e48547ba82a081573b3c7698ad519da02aa07fcd271c523b3c07e8d8d01e6030420087350e661cc43af8f73009639b4139816d01fe3b4c1378ced053e) (q (ReplayFast.packedGroup 6 0x15401c803701863aa46ed8e210102009406582750512402c7354041845e020c02a8f0d26561afc70e8357004e00b41b7806f006e0104331916f00d2021413a808080d3198c01c8f0d20163dfc9128145057a42f424480690831021623186971bde466c595816104120372041ce1d00aa3c340378e308103030c7548ddb1d56020c74940559e1a021c55083a1039649bc6f2863704e600b412e8039006e01ac06188bd06260f1436890bd0c46189c042846901a61474203835726b2427406e931101e2009c00f802316523d8402a86fb0df21bfc3f387010fe602042c7808b1e56108c300408b993215a2043cf0d04e6072c162802d08c608bc114809100820b840438acd01160644147806f206d022e595806b15321afc1f1826709c6065c3658fab0a0a16ac0f587d305523f343b2821721d2429c14484410e362c72043cf0d0082024413981cb005a08bc01c8551006e01ac061919b1c3a0cc4550868501ba0d5c1b79409217a014c013933708822a64271856b004610f42258d770f221332042cd451c0238ec73c8f4501b204fa029d35d051900b6117802d0396444c327803712d60b1487189af1f564324598947303fd00b601b822f007202149ac909d1eba021c871802d00a6402c146856b0d7e2a6427184a9098650547444087a60a3c32042cf0d260a08bc196805323ae143411480390aa201ac0488aa121e643dc6488b2b010e502485a90cf06ee15ac22083e31532138c19985a9015a1b2c2618c5c80a7444c327896b1206024434b90e311ce12cca0a89ae806f0c6492b8036809b0dbc2a8806f1a721b5499b402b88de0bec0c3818c804f009c18c802b00de038a016c06f1c3900ae0138d43005600b46a380c1009a33dc1378d01226e1fbc3f38601086a466c6a0404d82d6340474b8d12805b009c1178229005635148eb8d411e1a0a0492b8d1b19ee054c0168f2f154100b668d806b1196164410288d91a16021c8db81fd265614ac5b784e28057009c9ac909d00563c34140925702121302015cd43004e351c7868d011d2e344c13c82730099009e1178027001600ac01688f30d7e01bc31b8d451a8634042ab90090fe21e1467e80dd010a33dc5db86111a8d00b6015800b11e64a8c0378d451a8634042ab90090fe21e1467e80dd019a00c493383b91a8e2edc67b402b804e01ac0168939088e01bc6a28591005500b6114802700d600b42c88d4500de014c9998d0b012203440c38d41159a25344ba81eb098a2732016c0270452002c035808b1a36076c6a1802b26660f8c973806f06ea16ac0b38d450666138c10482050b8a0b5c06e8d0b217a033404381fd1e6e2a64595838f0882510c299402b9a02350c2ab800b0c6e0a9c015802d01ba33dc06680cf0012128a013c0270016035406b806f11e5035e013800b01ae022c1d08fbd09363ec4031817f24160cea06bc00b004e035c117810682cf3cbc74d944a820f346c06a8091020e4d740ee8af50ade16646a28cfb005600b406e8cf7010e495c22d8308820f4cac4dd40d78016009c06a81db012223cc0378fbd093629ac7d840d581ae346c06a8d450412081406e8d0b265608a48db40d580de08bc06a818c81af01ac04585911a8a01bc30c8bf10c520632045c28104fe09cc6a38cf70332344a013c00b00d6009c06b806f1a8a041c2c8822f0452048c0458cc0824735149ae8293051a17bc8b58bcf01ba0f4c10393531a15041e005802701ae01bc11794650c52022c777849a81af23cc11780d701aa0f7a06bc22f00d635142c883df011718dc0838d431a020a7c67b4027845e009a026cb750981009e06b808b004e495c933812319ed009e06b808b00160a1c061802702ce38e401e804d0dea3ddc8a781e30aa614541098d4924ae153c933909d16ea52249619353058226ca0b3c027050e030c065925724ce372c091c0dd26b22dd40a793ed072d035e0058287018601fc68d8ea9004e3884065c5752429022e06580d71fea00c48e08527045220f4091808b0d2d048e4d9845b1996485a06bd35908b60a4a065c28700163ab42a28ea91a3601fc7108275047501ae119806b045e032c4a393ed26b2499c77240cb8246059c23180cb046608bc035896901ae25dc68889ad1f560b1471840d78466048c00580d700d6184412b899a82cf08cc1bd8ed912ed048e035930500d6184470e806b0902118c1198d1101ae08bc091840b21ea0a141628fab12d1048e0358233120238744cd81db03ba035c11781291afa4d6484e8123038e2dd46c08c248247344487a84630466266c1c4904d12d1035e119822f00d6041c06b8946810b1f1c0b38085170e2a0a083d3ed0eae05ac9ac40d780d6495c065827f06d5032e119806b00de152c0658035247e106c14e852b0a6215f44bb941f18761b445f640cb80de387406540d584660edc9ae93ec8197002c065806f0466266c12b89768197014c0378233045e01ac92b866f0196035432380410d0e08444a340d584662404117822900d6030c0838d3f1bf638d472b8ca9135a20ec41c8969123200946b2803d03da08549cf92f30dea1bdc37380d50fa6035c1ae40cb846601ac231810712ee12bc4d6406b845e121c119829b18fe01ac09183fb01961ecc0198d4d010e4c1c95886b90c62122c6cf826c824708cc14d8c7f00d60d8411484870196) (ReplayFast.packedGroup 6 0xe0c11a8b4305ce4484008801504b21aa41ba8415266a01321c1c22701770ff46da854b075201ec1a080bb017e01341ba436587fa2c4c5fd8bf500b90d361fe8ef680c30ff404b931f046a0aa413a83fd0a9647044e18ea100c1055e0ab8aa107fa152c6da814f247a495c8b3904302f60ff4625857d23da0ea46da854b17262c146ec86d713763d3c1a0414f87fa312c2be83a91b6a152c06e800b069a053c1b2931f13da0d021b2c59d11b22ad40a8946a829f1a34004859d11b22ad40a7807e869b0e9c5ac80090b39049e695921080f7055c55081270c9e0dec76c80dd22262e24543807b0211055e0048096824f049c1f190a3024e023c344868706ca03741a6859d02ae0bdc86c847105710d9606e946f1d4a0e9478d434d824e4e341fe91ed221e0f8c047946701ba428c574834d187616720abc09707fa03741c18157221e444a0cac825032a45421b1c36514fd0c7e1fe86090cde06ac0ae43118b420c44a4740298ffa1fdc3c287ed0ad215541b18029063d07ee0a5849f03f50a46148800a88472a845de8317077e424a1adc1731bfd0bd617a80a306b505a60b4829e88433ed48f4881c8837428404b4419981a2cbc6ed4081922e269c5f5895480030004040440f8002358a193c001064d1006000840085470004151440780021342202c00116750f9e00084a686e700041b9434380020d0a1f1c00108d5037e00080de87a70004454438380020e0a1dcc00107cd055e0008156839b00040e641138002044a1dbc0010d4905f6000817c82bb00040ae41c58002071208ac00102290e560008ad2871f00046db438980022bda1bbc0011a2d064e000819285ef000417b43658002294a17ec00105f90d86000924486bb0004a094345800229a21a0c00122f10cde0008a4480bb000402e433180023d32196c00114590c4e0008dbe8613000444b42e38002218a160c0011af505d60008174857b00044a042b9800222ba159c00121e10aa60008c00854f00046d1429f800244a2049c00101250a7600092d6850f000464b427980023fa213ac001241d099e0008e5c84a30004997424b80024772120c0011b2d08fe0008762812f000404b4235800208d20e9c00103a508ee00088528467000442c422f8002220a115c001111d08a600088848443000444342178002222210ac00111250846000884483fb000443e41f9800221020f7c00110ed07b6000887e83c7000443a41cf800221220e3c001110106c600088b48333000442841978002227a0c3c00110990616000887882ff0004458416d8002219a0b5c0011141059e000889882c3000445f41458002231209fc0011149048e000888c821f000444a4109800222aa083c001117103fe000884281e3000444540e980022172071c00110ad0386000884681af000442d40d580022182068c00110dd033e000883e819b000443640cb80022322061c0011095030600088a2815f000443240a980022272048c0011185022e00088908113000442a40878bb61e745d940858cde2c9c0d54083845606c2040c08903a61ad2037c111047d01ae68182e301d21a5a034ce9f091d018e95c89c2809b113c632404584a2258201bc9e7185500b62ee85df068100ae6ee8ab503323a32000c001005a024401580370c3200dc0058ed908c60114006831b12c101161ab806b217a01342b2838512d500de1178c0d02222ad2015c02b012200041ab802d001600dc022858d00c6238c0708fab18620b1422c88d3119e198c7158c3b1db24d0466d92de80c700ac000802d05ae018c76a8faa80c700ac0358cc70eea1fa416b80450b1a018c04882ff005a002c000803716560d5c11489171db201fc2d585cd08c62cf41b489af070a048c687404581220bfc016800b000200ac01b8b2b00d61b340228cc705ae1ddc08790c30fb60d945798220808b000401688e300d608a446680451db1018e04882ff005a002c000802b006e2cac035800d063616444cc80ff098a237201bc06b217a003418d85910cd2237416b90c280570004016800b045e23c401590bd28c20032015c02d0016000401b88ff00563eaa01bc3651d8100ae47f8091119600041ab82c505aa23bc475866302da00ac2c68e2b176a2d32015c06b119606fc7a5822911d10006016800b00d6000429f824b0a861724037880d11e61de404888d7198e08bc4ad4027827610dc9674001805a002c0618027000201a437f83a10f0e07bc048802b006e018c06e859d00de002c06e83b301022072031c091005a002c06680cf006202a47288bd305221014219844d18ae12249fd86c2806f02441d0802d006e159ca248063170900de048806f01a2103c2638ea680570244016800b00d20b149218037010601bc0154037874201ac1d9859101ba23c4465803125ba2a2c01b4083858a0244013802d0016030c00086ff0f0e07bc37d87e70dea020c700826b176e10847968f17066e38ec0578e788107495c01a8d3b1e8a3cb462c8f511cfa17fa040c1771c022edc3458f2c80d3030c2e3802680ab48ac465405380122caa026c22f045201ac48585ab217a33244b340418012324201bc2c5242e23ba016c0391e1a01540168167154100b601b8e1d01060154016822f007201044e280691a0a013480580531efd01a635f893505a2138a01bce1d06ae009c016836f00de))))) (q (q (q (ReplayFast.packedGroup 6 0x232c47f84b911f9030602e80210021024602e83fd120216642d0801101be011c060814f028a05c416b81650122032c0b084b926d505161fe814f008e2f1451b81450266467c25e899a81830ff44d683fd00ba16642d0801101be05c4060823282e30ff447240df8c22523a010c66f004103061fe931b00ba240403b8011008e030416880df12ae05be08b8b430cc6008206fc3fd120200440238eb3176a037a060c0c1178e04fe09984b9016103063bf929927662eba028c05d0022011c1fe82c505ce0b841758da51656014448080c116ee2dfc09f8b7b16e22cd450484b908da5072060c04707fa053c18087770fb603040b783fd1476503451940c186021ddc3ed804707fa05bc51b405180ba0b1400882e705d63694028804702e203040bd819714022d8c0c8c4b9210905ee023858d0b52510c56140c18b1a2df45038b6501821b142d480a50f4905c602e82c500220b9c1758da500a21634366908f0eea1fa40b8918700220bac162858d144607cc0d841718b1a4fd44c58faa80a3011c1fe858d1196015402881711522423c2d48777152a4f5454b41718b1a29d45388a6d14f211b49da416f82ca02449b8814482cb01dc84580a5175e2e345d8414f8d921b3c5e440df96ee2dfc09f8b6716f62dc458f9019141102de51293b51475011e0a7805d008e02dc33081650022037c1c58c9f0d26489c0a191f682cb198401083fd2916012a010c5a1074218340d58020816f011c02e83fd0d1219842cc85a10d06523c05b82e705d608d484b816506f227e41aa9141053e0c6405591130481059602e86890b3216840aad48f091102de24480e6808f053c02380b702ca01741d086610b421b5c6d28693091e18340d5815482cb017407382a1091902de023805d0d1216642d082e7291e1214073404782ca0ff411a805d0d1219842cc85a10d06523c02383bd0716004432980b682cb01740a783fd046a011c1de838b02ca506c806416587fa004402e82350b320c4402180b7987602da023c4b71d220cfc1f781a5034e050c02180470021055e61b8a6e829f136402e411580ee0372085c48f01cd037e1fe867b0d061b4402540b3860605bc0e9404d812e0cd2008c54b009a039c1fe912100260054008857d244238fc1e08d71227e341457a81a5033a06b48a584ad222a11ec12791f7032208d40598340802348fc89080111e1a470407383fd022a037c8f6810b029d037e78691c101bd04568e08f0d00ba037e08b83d08167152c1fe857f043e0aec50682af04a619ec025408587fa02ca026c04d1c3a48fc8e080dd009a02140738115224200441a78c3b01be04f41608148822b013404280e7091629ec9a540dfa3820374042804d21424b9406f408582ae01741d0804d23823874344800b1bb248fc0b28115010a30d20b2c26b04be374a0abc05d07420134786923f001600ac972811581ce118c1fe858d12ee085c5808e4315fd023e9378de507890136026811507423c348e092570d120dd46ec808587fa19bc04786870cf606ac04281891ff6161411382f08293151c01041158a8e039c1fe81af17f5013678680e706ea152c8e091210022004c02683fd18ae012c34686770d062fd40b28ea1262e11546c840e782f201ec327911f0a96045403d80e707fa3c34890923f00260054132915d029238cc14794a3051a18b4318857d034a30f480e948305860d642588362829304541fe823500f6144c786864f08ea3b641fe8977022a08d4289807b0c9e163414b897508023d2a08ac54b00f6193c0738f0d0292089ca54857f022905260bc807b0c9e089c0a4835907bd0526629900080f71a2403d851300ba151c1fe81790dae166480f819d044e052429685e90b0a05c4233815c8293151c073807b0a2601742cc901f033a4b6c0bc8227037232dc786866f07fa163429b81ab08be05741ac91f11e1e2b1c9bb897480f73c3403d4115a946400203dc37b0d12023c0738f0d00f604544d982fb208602141ac4115811e0bf434483fd0b1a04544ad88d711e6061c4bb86cd03e501ee33d86870a8e0ff403d92230752143c0cf8340822b3c344b840e787fa152c08a805d224200540a485eb1eb6039c11a90070b321f0a073c115224200540a48f5b0bd6039c02e4149822a193c91f8f0d00ba045c5df8bba822b083c12d8adf21421b5408a85eb0bea055c76d8148822b1b54107825b0a260ff40bd850f033a067c14992690229096e2a5843f0a960ff4298937d0b4509661fe83a884ab045c5a141a382f642ca073c5a10b322bd40ce80e727b5055e56f850b232a134c1e38111062e096a0a4c11104b503b6004839481770ff40cf80bf203e08d202ecaa102ae0174344834d07fa0d94076819f203e02ea076c15700ba0ff42a385a300f60d348f6857b221e0d9435483751f32105402687d10022402a02ec157069a0d9435886a907fa47b41d4807b154201742408ee501da08d41ae8c3704b209dc349901f09ce066c0a48255034645da12ac40b20460a120a4c4e700c20ff41d48111029209545dc83358226037213bc3fd046a1a341dc82e7066a304a12ccc37033e407c2d691210d1a04442a5801504ee2bf2076c07b02ae01742408aa107fa47b41d482270a9636d41a08fd906e902ee05d823480bb0ff40ab81c500ba01ec550834d06ca0ea42a58c4b01da) (ReplayFast.packedGroup 6 0x12cc014860914be00b403980a700ea02f458b92e1267a2c5205ec0bd125a0fcc49540bd85a204447988e05040a049414393931cc22fdc48f81f5043101d64e989df13c2278c54f84fe80e709ac12f82d900aa016e471846511bd00b6308813d0d16000c08886d10ce21b8414586270c8e18fc304860f005a09ac12f8cef00ab10fc6ea402d94be184409e80290222293c9558cef267a2932001c6710da2184431f8003027a0a5449082d711d5000e09e84590c1e19c4368828b1d5e189c31f868b00521824308813d136603ac0f4858903ea486400182d90529000e4658a3f05e607bc02a8a5514e229cc051811d0266000c0c787c5092d00a60b086d1005218fc30880448053258411d8c37027a00b4259805b05fa1844088860f0c122ff400881610da21a541628d1f1336401c48980a300e60e8c489899b0d9a0c043b78fcd1fe2028c2598637001a048481785cd2346422c29d807102a24acc1eb855b19e600a2039c05b0c22183c3048bfd00220584368802d09661a541628d1f133630dc09e8a21065a368460183b514224ec4006405b8c22183c3048bfd00220584368802d09661a5435c899912c20b147d58463272100b64b0816d02ae182430790071a3e266c4898bfd0c2204f40de90910eee1dbc38f8fcd005a05fc87481e902220a1c6ed815b209606cc0958ec502cd00b60b681570c12183c68f899b186e401c848877712260bbc5fe85a502ca17e401690a500ee2a4a016d0910ede3f347f881d71002028c0de87770e3e03d43d4870b0ef21b346e38da11f0241fc5f7872d00b615cc03a8073061a02f4185812d0c3a195c11c802d0bc505b60ab8c370c12183c68f899b17fa04f40b68a0314420cb40e08ccd0d9a0c046d08c0314561ddc50887a9276241fc1d6800c82af059461b813d02ae1164501415782ca0b5416c815682df347c1c941658c2224a20b0c611125205bc3b2876f0cc619cc61b8611027a0d7c17e816513360584847416f986e198433186730caa184409e811102ca05846ed895304c228a20b2c1110831058616382d513e905760658a1a82ab0ff46dd414f8b320c42043c269010d052e0dd83aa8293037c7184147a0a6005a0a2c2550b0505061fe8c4a81e703cc00b413986e6005a08cc3fd0389042e53d801681df0ff46da40e781963852072c0cb1f7101ae065806a81bf10c400b40db81960ba436b8fb88197428400b40c18852005a05ec1d5035102ee97a811880bb0174a3640b7848a528a055c2d1055502467b7910280bf15e420a4051a586002c1b48fb08097083c00b404780f202ac85f800a8037002c7468b45083e1a6200cc1bf037607f200bc00907fa005c359801900ba017c33185a100a208d47e190ed173a076c3308117065e19341938be8802f014402e8599003216846b383fd00be08d404880470da21a0c0258047002e014402e85990b420ff402f82350da200646b380911a0a045c247841d0ad5005e00d8017008d01a6004838e802f039402e85a122d21a0c35580190b32014402f8d0507fa08d408b81db03ce1bb45f4806907fe02dc00b80bd257502de02e83fd00be08d402881db0d06045c0a0864c80d314dc816920518660d2c0a38d3c8037011c341805100ba166400c85a11ace0ff402f82350122341414281db003601a44b185f518660d2c814406980a201742cc80190b42359c1fe805f046a024468286d11c3a045c165401b80a201742cc80190b42359c1fe805f046a024400d80ef00d24122023c05100ba166400c85a11ace0ff402f82350122045c5f0869300be014417583fd046a16f402e85a10b32017c02880191ace0ff411a8091291e006402f8d0507fa011c63f40918cf619bc38188ac80bf014402e802100a20b9c80f819f00ba0ff46d286d7263e168408b80190d262c1402586612366017c0f380db0bae4aea02fc05d0b42045c02882e7203e067c00c86d7160a46cc11383910b32067457a8da50d26198432e816f03724c7c6b3825d050a4e1c8e8905908c6006c0ba8e3f027203741ed818900be080c1ad8e5f1cb6342c6768e5480bf0ff42c680b71471014602e801900a20ff411a80110122039c2d083471f8616f41e2830f075e064a028c05d003216642d0801101220d1c29b805101ce017c304848e80bf017400c80110b3201442d08091068e3f0c1a486d71956039c224811707c2489c1f2931f0a6e11446b382550d2617dc18189bf036e052c009805f1c59024600c805d07fa00448b6823502ba1b5c722805d0032042c028c01107420ff419e8149068500de0da93be803301742d0803700321a242cc8154806f006401b80e705ce0b841fe8266803300dc02e83fd00a212240738407009600dc02e80bb07fa014424480e7080e378408b8d951a6e16841f681db012203042968b0506a61b5c00b8019199608d45f492a505be4ccc1c7839e8183017401b80bb022e0ff4028848901ce101c6ca80911bc210440048ed9171e0f4c0934091877a3e62028c05d0b42166418f948e808f16341258a99071e441c220403780a20ff402e81170b32168400880df0182012c787848d1e360024023803716061074889929a806f01441fe805d022e16642d0801101be03040258f0f091a3a9478d8d3700120244023858d0d261b5c595803701960b2416b88db09c64ed494889f68197)) (q (ReplayFast.packedGroup 6 0x26c14d4193813648d20c7c09b0711062604d837682ff026c560417b81360d720b8c09b068905be04d858482db026c2214167813631fa0b2c09b04cd058604d823282bf026c4f2415b81362bba0acc09b12ad055e04d8aae82a3026c48c414b813626c209fc09b146d04f604d89ac821f026c08740d18136034209ac09b126104b604d88e48257026c55d411f813626a208ec09b12d104667e1853481eb3d9414640eb8052153c075827b208503ae7fd861681a7037c08c40c99b8a47ba016c25d005a01e205fc02901f902f600180bc80af00f4027c57300ae008c027925f0dea1be47c587e1084e04d40f840bd81be00a4a48881a8177000c02d864e803f44142de80bf044a1b948bf8267097e01b4126801f03be14dc12794a2811f026c11a408380061b448de407b83ca0e84054404781362402022c0030c9e011412e802d011e002404b80830019011603d800d0012000c7728357008a011c14a407b80f6023e26f8003011e09f2058d0c7005102a604b80dc8107079406e407b86ae01d603a80798006193a03ac0031d3d011e18d804680df000c36894210019016e2318029058a0024016805b00de01d44eb8fab13c501d636880170006002453284b3165600a416280751dca51da03ac4ff282a1f641108f6900ee3eec058406f80b600b40048463002e00a4001823105ba09f4259822700de2ab44f1821515da430458c406f80520b1400186d100e606fc03784ff0452071c3e989c103d61d9408990a72842022a039c0e913ca4bd44e3406f80ee42144e08aee80b700b42318009002e00a41628a51288e232c01482c5000608c416e8901148609f4365813109664aac390402d805a0e1202cc077027d00b6231801700520b1401682e705d6016402d805509660d8404d899b13323eac8428a0280b700b402c802905c20bac173848108c6005c16280030da23b9402a926f1bca12cc02d942118a201cc03780030da2037406987c7052101ce03989eb13ee28d43dc8a3080e73eac460406f80ee0c24a0a80c280b7005c02a84b300b200a417582e708c60b1404b80dd05660ae446c941500ee02a202cc09b00520b9c2318017058a0154259890100a623fc27f86cb0fbe1de418088f080ab000c13e402d800600b400b827d096608c461b802905d20bfc231822700b201544f18215144e2c6452890c11559015623182bd09fe1f543ec8fc51ed2233c4758ee9042100b6240846300520b1400180091dca0154016804500a651dc27f8fab0fae1f541108af913ae2b6c3dd8fc50c420474222883302be056c1f88afb00f204ac9c483ea80ab005c01cc003096609f2016c2231f563032014c0030da20dac6f280df08f1000e308860f03c2000c0148015007200d4018802d0d120154313864523ee22dc61f83d9001901560168689006200e400183d900a90166955939325c20a1c97a92d880ab00b424a83390d1200c401c801300064bc4407800c805b00c401a8039002a18243078611005a191402a811f17fa004202ac6d10006183c3048013002a00e401a8031005a19145aa8553005204f431b86950cc2103414c80550106308c407872911b2355c50e4055800600e401883d8805b000c0148611027a1b4403d8695274622dc61f8d8507b22362001c6090c1e05bc001868b005218243078611027a01541ab81111bb64e4c0168463082e10b4116800b1f4a35f417c8e6b1a36090c06e8e9d03b20364186805924be00f4710402d827a1844014868b000604446ed82870ce218243078ea50c8e120c80392e1005a4b6202ac0030ce21a2c308813d00aa191c1a8806e80ab000c343868b005218243078611027a2ff4803811100de376c9c9805509be1354229832909390156014813d0c224b6414392e108e200b697a92aa8007016c01686090c1e000c68f900717fa169425980290c2204f42fc8055050e033c07f819904660b5416780ad018639a4071833709fe1b2c9bb87d30f6a3f343d090e913fa0f7202ac05b0c12183c0018bfd0d1600a403984df09aa003403a82d501f61b8402a40758c12183c8038bfd0d721a2c2598611027a233446d88e109320dfc469875103d203ac80881a5052501ce01686090c1e000c68f900717fa1694259813d0c6e01d447188e5119a236c0e186cb1fee2fdc92680a300e501d602d802d0c12183c0018d1f200e2ff434582cf00ea263c41a88371222254405d899080eb06ec02d82cf005203ec304860f0006347c0168611027a044480385a50d0e12cc2fc80a500ea24644d684ff0fae1f4c3ec87b71f9a1e847b4843b21d23ae41ee80c9029627f42018e1a80eb016c16c86090c1e000c80388e90966000c02d82d9005a169431b807511fd029e80f8ff10336446203ac0a5037601d202dc02d0c12183c0018d1f200e2ff42d284b30c2204f431b88cf042224c448289270376028c02d892f00eb1b2c9278ff717ee01ce9bb8c5d0a760fd202dc21109be1354006892d0296406c667405592be030c006815912c900b6231938d000719c434580030dc21b4414586270052184409e802d014e016c16c8cee805b00b426c8611027a1a2c00181110da219c4118860f0c8e18fc343860900e609ac12f805480e7191c15f811306e236f2016c68b0ce2000c80f81b90da2184409e811104621b84307828b1d5e189c323863f0d0e) (ReplayFast.packedGroup 6 0x44c85c8026807b1984010803d060a005c1c5942109b201342558457079d017e113802080bb008449781c30089012e11381c6807b008401e8045a63e03a201ec03d008a276c497815f0b52070c36580a5280e23640108305002e012c026c0032841012e010892f0096089c039404b926624bc23989dc808b4c7c010403d80424c7c01082dd058a057c4f089d5006704dc013c227138d0086162892f12421b3c84387770fb61c2c00482ed21920084013847726e2022c4ec8b0a804f24bc49090c90966421c3bb87a921260df401384c3045601dc0c7402781d2057c83f89da80430b1449789210012432425990870eee1f6c1768021212a0132010c92f12421b3c23b937109862c3a00acfcd0cc6029a009d21b007a42aa008c0130242137c008804a80272a84850801300220054010800d012e04442648bbb022213241bd80448043004c00a90b30a26004400180bf0836072200ac01321420444019800d00222a8400580150b2e02a200acaa1001a004401380151f6a01b440e4015802a008400990a124164e3c6518eff15060f7a013caa1002642840888033001a004404b802700150056019800d0636005400540338836428417b80dc8043003400880132142120c0198021012e011661b811100ba0114143813a80bb044404a813a804300cc00990a102220044001869f08fe003404b80208067120c76d4021903a3ed4284802108421b0c298860680432ccc2cb800a802b0c741924013803601740098033002a06b4850809700bd005602e90a1012e00546f782c505c20b9c006802101ba07940fc402185fa025c0b280dd00fa079406a80af2832034200ac0150cba197c358805d2142025c01986d5001a2a840ee8fb51836019a00ac0130cf21ac402e90a1012e00cc36a80150bae363c6118fb50019005614283170052198c0108edb031a01fc55a8e8d138a060431d904680271b54288819d2166017401990a1012e004c23e8015103a003200ad1e306560c7481b8bd5002a1182009d0b300aa122c38486d50a22067c030805500ba428404b819b216600cc009903717aa021c0c4831301b9021e0c492e68027025c306861514be003440e8f7f06de023c0d5801328f6401c54d811880c30174850809700663bc402fcba30019017609084df00970f3c1ec90a107cd00ce00d90df05021a7a012ce0302e618f470840218dae4c7c370805c8037005c008c01b0dc2009409c804b0a8e1a1c33d866f011e14440cf801100420552008c547002216f40c54025804a068c00b402581e6005c00d86e1004a00cc61d8029031900ce012801700361b84008916d011d009600b801b0dc2023c36a80250dca0f842be8033046e051c0a04033a8620592012c0170daa00a40088c5300be005c36a86e10a960504012911509be00840cf81ab1609006e085808f0036037c01986e5003e09c406e80cb071d00ce07980110036037c0478033001a021c08b8060810f0304047837503b6032c042c29f25f605f2030c3d10afa037400880cb05c2168410080b7071d00ce06083a100c2034c12c80b91725006e3448033004a023c00b80f300360214021811b085d02160478025006603cc065801b058a16348b68171010a0e8417180a8810b023c8b68011004a00cc079801b031a053c4b6401b802e30ec02184490236006c0ff40339ee2005a012c017010a03ba002c025154200cc0028f0d0a9a072c0198009047e069a012c1e7010e38f47018aa107923c9c1df8f0b07423c3412e8d47004a040c73d827308463ab478c81530922040438984ce804b021c7018d47004a3c3412e8e3d15420f24094851d08462cb425281051cf5021e55083c90066409c0f38f0d0aa209740d7915b1c3a14741ab812f030606c40438f288363176c29e81b1086a0d6c11e8dca83633a5c71b41839cea10d46e9412f8306021c0978dd31ce2344c26b8be6825f32642ed863b025d021e7918dff1cee021c71c41af9ece2a820d3c3bf0792409c7b390f721e618342af8118810f0a2404340e582ce2a642719085049502e633b845c80af084c047404f80ae086a01dc6cb26e21f643f48f690fa61d947e687df026612e40e185ab27a6028c17a821b1fe24f047fb91a5249e00ec2ab853b009d026e07280bf00da13941e184d901361a2c3438003050602e49398b2311964364247947e817302fc141827b0c1a185403686710cfa0e3419188ad17c227e48f481db0171039633e8671013601b405f83bb01ca27e41ba40e5915a16040018375245e0dea05fc68b0cfa01b426c80e50006448c2a780bf03c20f8492d40e580da0eec61d84e50786026c345868706ea000c2a786170bd6123c614847501d635d47528a5911960b3c523406d8cfa1a2c0d680e5012e06b400181af224619f434580e50d0e01b41cd8aa1017e069c75a8c3b0b3a0372036c06d15c62c8c0d841af8cfa1a2c0d680e5012e183430a867d0d1606b407286710d0e0a0c0d881af164506c606e81b11a66232a0d8caa100160ecc00641af8dde27e481241ad81360024273409b8006135426f809b22460e7400991be8137137c26a86710cfa1854306809b115a27e4033409b84f6449c26f84d51de21a2c821808f02ca07dc1cc4073813601ca00fc09b003d06ae04d840e8353026c15141a7813612ea09cc09b0271069604d899a832f))) (q (q (ReplayFast.packedGroup 6 0xac0428e8b044e0002020c00907cd00ae00e847d010a138413a827905524bec5f4402780563c340139305008201c4113824b02ce00741bc86e50666110486b805305fa3744006402780563c342a880311a46401c013402b86f60076005802b00da00747289112803b089c036804304e63c3403f801c8087089c036802b001618dc021806f03ba0a040288069024d01be005863700423c341ac8e67129101b6021802b1db2010c015806d23c23874037406d8056002c727801b1e86082409381e70062010c1d8802103ba01b41978d2e80db081431e863b00f63992028d2b9067607dca51401d803a010e113800b0c6e0742015c011002b4764005ce1d00da002c0218e51002a023c018926f004f00240be400b804e3b640138c3b005601b40478089043e01cc0218015004e006c0b28ab5054a0abc15b80511bba191c06c8fe51d1a4dfc3a988111942095c005402b811201cc0218027003639bc629807d00a20084140802b0015022600e802680e7010c00a827f003641ac02a406d8086005401386dd060601b40398ac924ae00d46f28099187627fc158407380da005436e8011019101b670e8015000601b2028cab504c2377200ec01b011a014400e820701b901b600a80430dba192c31180991bca193c1818027044e01cc010806d079a35bc4ff8c3d056a45ac0b4801b010e380c67f82631aaa081c6e6408784de4b8a039c01500860c0c2d6406f80360e7c4b8820906ce352a035cbb900dd010e014801580860054008806b091e11d44f8406b802200540358073094240046828f0f25dd01ce0048011176a01ca035c00900d600845da84e301070b5c4b5407b80120a72021c027008601ec136407d84e60abc6084043802a023c03e8d050086399c139807f8012498203ec2c5002a009c076824b02ce023c4b586cd0382300c18084410ee252a43a0838680f70044247406b88b20b645054015844e00cc008931f1236018403582a7147206ec86090d516961c1c16e801480d7009c98f891b00c24bd4238801b03861b2c873850309662a745a383b72171009e0088075172a04240e183fb0d96009c5c78e1d00d5009e83790e7004e2b2a035cb95096612d42618b9114321984073806b167e1094005401d803635140058f29003a38ea039c0e509c602d454c406f850a0082006c045001901b63328cf280cf004436b82dd0cc6005c34883f905ba407c0cd829d202101860d28011027a0184261806c80c3011c022800d0066004409e81c3034a019c0a5873b0fb23da4030806d801204b2030c033002204f40e18077282a4354030811c80cf00cc008813d0386005c0d2802900061b44162804d2192047c08e82e905ba0b9c0968159004204440c9842b0ed10186113815080bf0b94010405d802226ba022c00900f600ce0048033008a00442738060808b0044071805f008a030c02e80b080bf035c02280c30012033c00880e3047611cc82681f8808b01140fc405d8066022400480cf0972004407140458476058400880e30d960024067803301124dc43e98765026601140e7865b05a2433402e40458022038c0b08009019e1b2c019808926e21f547e284b902660cdc9dc802105ce00a406b86d70fa63f3400b8583183e17e4306861501c2186c414830713de1594113819f03d2061c07f83f700bd00ce00881f90012033c0b080e3008a00348d580330b56017406140458cc208ec02280e3002e07e400480cf09b2020c01f80d7134a030a030c0e3002e07e400480cf02c2003404b807d0b2213146e140458cc20084071801703f20024067816104760a1c088804501ae020c00680972275017e874819880bb089c07f404b808a11cc12e863700120e5c09680cf11964bd411388cc808b11cc36384fb0bf6097431b814d01f606fc26181111c061ed418c825d01f6053408880171bf637f4700848f0d16026c1ab8cf714ce37dc8bd83e880430044010403d80520ba44654021804223aa019c4c52829008609a8211004200a4497803d0e6e4bd4482822712423eac16b8032807b0084014892f007a4bd44828227237100f6010802922e100ce0048396804f089c1904021925e00cc3658027029a008418282c5002e0b7401e8045009608a4098805f01e20e2c0268c9f096e508426c805d244e050c22b81fb00e2420c115405f80420b7402582290066009c0a6892f0662031202ec92f002e013449984730455012e0108033004e0bfc162892f210a130c4b0404580420b7449780330d96009c162805d058a08a404581310cb64dc43e98765219a012a01ec02105ba00cc01382c5125e0114113803c80bb42142619002807b017401e812280bb1b2c02e8077210a02948c784b90e0e2bac0558aaa80bb08a404581c726e202b405587d2808b008416e8027060a005c022807100ee01f40e6812304520134a1084d900be071c0b78ddf06fa43ea022c02105ba009c1628045024608a402f81c7015a02ac0f5873f041501164978033004e0b1484284c3008a1f647b4918f161101164978027058a00cc84284c5002e01bc499802105ba394c113803d0c823eb201ecae721822aa2019c027125e00841138157021e028c0a681a9037e435438382dd0156056a013c02700424c7c0af402780420114010931f00420b1416e89d5004e00cc4f0402780420b744ea805d007a) (ReplayFast.packedGroup 6 0x7402b800f0d7e009c00784630666007a018c01d0056018200ec0110039009e021804f00b20114025806725fa018c02e806f00c9007600e802d008e015c02990d911fe10bc01392491a0a1f5c2468793004200c41ac8e6711f201248cb4031a1b20c64018833304d900c60bf836c803b004405d401b803a006a000c0010035008600d803100410036109800c806f084c01b40238046006a00fc01f0035018e031802080d309741cb4067a00e006a032d209003501860a4802080bb07dc00d405b84ba519202cd057003501469958020809f4ae4010404d84ba0942025cd230041012613d8020808b0774010404383b60082020c60d004100ae0208009005501060bc8079011e004417581dd04e6014435f803b8496001c2714039801e00b2013c02d0d7d001e01c808f0076003c03b802701b9000e01c80030076003c03b8029011e009c0038127010500e601d800f00720b9c0bc40398006005c2c1803b00820b444aa82270071010634b84b30052003c727806d00b9000e01d80030027089c00640038076003c92b835700ee023c10980270082072c6d68f0d000e09ec00184131ada357c67480f90025010601d800f06f5000e00182d71d1100fe113801a807701dc0dd801d003643547b487d901461c1c055800b0c6e00b408a806708ea4a644aa4037811e00360088017003600340308037007200ec04488e2807700cc00b82e501b613940108a9d010100e6007806100660bfc00d80350d964bd4873906f09662a7405e949300c200cc00d8959218242e4473807105d2057201bc0610066003436b801706ae23fc415882d006e240c01e804d007623f201bc03300c223fc416882b008a0d5c01b917505ca008402588f8806f16ac9db8bf7014616ac837924f1fee1f4c29d85611f9a1d940278ff08037004400d808f011a245c01b804315b1006e474803f02f6004400d803302a2245c466804305a200e4842403f80822af4008803f15710106095822f0022005c55c8029000601041628661103612cc26e89c9210a28f2020c04102f62722020c029058a004455c822f008228f2021c91b007f023c01bc03309f6005c01f802105ca003447488cd006e2454a13805905a2021c48440418256064455b403f8096244a01bc4d9007d00d60e18032805b0074047402b80560dd41998011002e003c231808f003e1204368805b00aa00a401680031bca031c7f5826304de05dc176926f044a0abc6e9401f808e1afc47f81f9003e394c3d388f68057003c008836f1e1a00b435f8d05266d003e0208009000a00440078ee5005200b416280690529003e0088041001200d4002808f08c6003c162804300560b846fa803700e6018201bc005011e00d40048041001e0044162802b03ba09cc0288a988057002400280430066023c0158463006e07a410587470fb6128401984631ca6018201bc08f044a02740cb80370941003e00881d3011e00ac00d800700d63354024800f00420b4c16c88d4801f198c0ed81dd176a09241238b692052526c18a800f25190126019808f08c60122020c005011e002401584630022000c019807b0912001c876804104f622b440a8049887205b403e86cb041237d420289bc80830014001801126e500d60048035000a495c04780011a760104002801b00221a5c0e98bc1009240840328b22808334ec01a808f04fe043400882ed00823b1203ecb2b011e118c6fa89bd08724ed40b6407b811e00ac33f828101f9001e011808e800b001c04584fb0912023404584fb000e002436b8091010a30dc014805b05ce001401482e7022200a4173807d1dca304403d40058222006c002809702ea013420482908123022c27d800700061222042c08b09f60212045c011010a022c01482dd12a9023616e80288117089c48b808b00664304030408b800e002404589f705ba00a4244408b801204fc066822713a244f43a6876703d61b5c00d808b0b222364042805b009a0b3451a408b827e033489e8fcd10061d343a081eb0b56022c2e58a38811700a4162820c810b1224003c00908c611f400382270109001e23e8463186e001c1138089922e01840198077001a0cdc86090d512aa1c1c0a282dd1f9a3fc40f480ea800f00cc03b806125ea1b2c2618037032a1964050809f000e03dc1ab8227105e20c492f408785b6006c3318583203e066c9124085919a01fe096803325ea238a03ec227247101ee00d80871c06098c6aa8dcd040e375a037cf6f0abd01b6037806080d300cc0218b2b00d2259c0308043165601a46d086cd06021dc43a0806d131d01a60348061098601be842803280d3118c0d2806900da01bc7d5816b279e2d82039c6cb00663eac202895e80df041c5b68da1175501b60478387295101a623187470e8a1f6c3ba908f1b8205aa021c04300ee00ca021c0430022238a021c4631f562352020c21d006a09fc059860280473aa40008d1b01ba008c00e83570426004c7104031a5720e040fb83ca805700ac25985b70b76006c0088ff90062153c0ee8e87058a12841288397210a065a018c5bb0b6e3fe410f900700624004355801b258a02441768c84806300442dd85b71ff200ac259821f0d56006c05b88ad190a0b14072402b80362f542db85bb0a9e0244803860902c500060188009012e024c00e80270082001400d8375079e)) (q (ReplayFast.packedGroup 3 0xa007c001007e0034000803f008e16ac00781fd030a02ec0f680350559003e000803f0176002602392d111fe49340bf88f2800b00040028014800700cc003807e80030004007801d0056007c02680110012000c034401f80b6000200ec001005a016a007c079000200e402d800f005600a2007c011007200042ac802f11e10006008803100ae0114021801f00020124004804100760f5403280f4800300c402b801f0002005c00e802b001e0024011803b00a200844e280251e860494093401f808a00c4029801d00ae011c0fc86bf11fe3414025802719f20ccc92487d30f422fbc47b910521520174031400f8062) (q (ReplayFast.packedGroup 2 0x44000800903fa011c01f800d00f2000401f800903fa011c001800d83da4c7c465801927ba00dc0c240038002118c023800903fa1b2c00b80030052015401e808d058a12cc00c81e30a0204c43ea8fc50e9630da004c0010026000403a8009007d000e0088001007e003405d84750002003c01f800100be) (ReplayFast.packedGroup 1 0x660004009800100060014289400380024c7c0018007001618dc00d81a100fd001600880050007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30876 : (runProg 6 (evenMask 217) (s30876,get4 s30876 0) p30876).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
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
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h28 h40 h76 h82 h84 h86 h88 h92 h104 h106 h126
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u82 Z997 82) 84) 88)
  have u68 := (R u88 (R u84 (R u82 Z1008 82) 84) 88)
  have u116 := (R u88 (R u84 (R u82 Z1009 82) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s30876 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3823,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1075 u81 81),Z5140,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2122,Z6064,Z2122,Z2122⟩,⟨(R Z2988 u62 62),(R (R Z7156 u40 40) u104 104),(R Z2988 u62 62),(R Z2988 u62 62)⟩⟩,⟨⟨Z270,Z4799,Z270,Z270⟩,⟨(R u82 Z1332 82),(R Z5377 u86 86),(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨Z2276,Z6552,Z2276,Z2276⟩,⟨(R u126 Z3217 126),Z7688,(R u126 Z3217 126),(R u126 Z3217 126)⟩⟩,⟨⟨(R Z482 u12 12),(R (R (R Z4949 u12 12) u76 76) u86 86),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R Z1630 u24 24),Z5547,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2477,(R (R (R (R Z6772 u40 40) u68 68) u83 83) u104 104),Z2477,Z2477⟩,⟨Z3375,(R Z7795 u116 116),Z3375,Z3375⟩⟩,⟨⟨Z718,(R (R Z5024 u12 12) u76 76),Z718,Z718⟩,⟨Z1892,(R Z5754 u106 106),Z1892,Z1892⟩,⟨(R u113 Z2738 113),Z6984,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3635⟩⟩,⟨⟨⟨Z35,Z3868,Z35,Z35⟩,⟨(R u88 Z1165 88),(R Z5165 u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2145,Z6152,Z2145,Z2145⟩,⟨(R u63 Z3037 63),(R (R (R Z7346 u40 40) u83 83) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4852 u106 106),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u28 (R (R Z1419 u12 12) u20 20) 28),(R Z5406 u86 86),(R u28 (R (R Z1419 u12 12) u20 20) 28),(R u28 (R (R Z1419 u12 12) u20 20) 28)⟩,⟨Z2329,Z6628,Z2329,Z2329⟩,⟨(R u63 Z3241 63),Z7710,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4968 u12 12) u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1736,Z5606,Z1736,Z1736⟩,⟨(R u49 Z2518 49),(R (R Z6836 u68 68) u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3458,(R (R Z7826 u40 40) u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5043 u12 12) u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1924,Z5807,Z1924,Z1924⟩,⟨(R u126 Z2796 126),(R (R Z7009 u40 40) u104 104),(R u126 Z2796 126),(R u126 Z2796 126)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4735 u12 12) u76 76) u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1262,(R Z5319 u86 86),Z1262,Z1262⟩,⟨Z2198,Z6320,Z2198,Z2198⟩,⟨(R u28 Z3091 28),(R (R Z7437 u40 40) u104 104),(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z349,Z4894,Z349,Z349⟩,⟨Z1497,(R Z5457 u106 106),Z1497,Z1497⟩,⟨Z2359,(R (R Z6648 u40 40) u104 104),Z2359,Z2359⟩,⟨(R u127 Z3261 127),Z7740,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4985 u12 12) u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1798,(R Z5680 u106 106),Z1798,Z1798⟩,⟨(R u49 Z2546 49),(R (R (R Z6865 u40 40) u68 68) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3528,(R Z7847 u116 116),Z3528,Z3528⟩⟩,⟨⟨(R u15 Z766 15),(R Z5084 u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1958,(R Z5850 u106 106),Z1958,Z1958⟩,⟨Z2859,(R Z7031 u116 116),Z2859,Z2859⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4757,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u28 Z1291 28),(R Z5358 u86 86),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2241,(R Z6438 u116 116),Z2241,Z2241⟩,⟨(R u127 (R u126 Z3153 126) 127),Z7474,(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4916 u12 12) u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u126 Z1533 126),Z5516,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2389,(R Z6720 u68 68),Z2389,Z2389⟩,⟨(R u127 Z3300 127),(R Z7760 u116 116),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z697,(R (R (R Z5005 u12 12) u76 76) u106 106),Z697,Z697⟩,⟨Z1827,(R Z5725 u106 106),Z1827,Z1827⟩,⟨Z2652,Z6897,Z2652,Z2652⟩,Z3586⟩,⟨⟨(R (R u82 (R Z915 u81 81) 82) u86 86),Z5110,(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86)⟩,⟨Z2015,(R (R (R Z6002 u40 40) u68 68) u104 104),Z2015,Z2015⟩,⟨(R u49 Z2932 49),Z7128,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3830,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1096,Z5145,Z1096,Z1096⟩,⟨(R Z2131 u106 106),(R (R Z6076 u40 40) u104 104),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u126 Z2992 126),(R Z7160 u116 116),(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨Z282,Z4816,Z282,Z282⟩,⟨(R u28 Z1343 28),(R (R Z5383 u86 86) u106 106),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R (R Z2291 u76 76) u106 106),Z6564,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R u126 Z3221 126),Z7692,(R u126 Z3221 126),(R u126 Z3221 126)⟩⟩,⟨⟨Z491,(R (R Z4954 u12 12) u76 76),Z491,Z491⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5559 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2493,(R Z6784 u68 68),Z2493,Z2493⟩,⟨Z3395,(R (R Z7801 u40 40) u104 104),Z3395,Z3395⟩⟩,⟨⟨Z722,(R (R (R Z5029 u12 12) u76 76) u106 106),Z722,Z722⟩,⟨Z1897,Z5759,Z1897,Z1897⟩,⟨(R u113 Z2745 113),Z6992,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3885,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5173 u106 106),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2149,(R Z6256 u83 83),Z2149,Z2149⟩,⟨(R u127 Z3051 127),(R (R (R Z7355 u40 40) u83 83) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4861 u106 106),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1468,Z5423,Z1468,Z1468⟩,⟨Z2340,(R (R Z6633 u40 40) u104 104),Z2340,Z2340⟩,⟨(R u127 Z3249 127),(R (R (R Z7715 u40 40) u104 104) u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R Z4972 u12 12) u76 76) u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1759 u106 106),Z5653,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2527 113),(R Z6843 u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3465,(R (R (R Z7830 u40 40) u104 104) u116 116),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5048 u12 12) u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1932,(R Z5818 u106 106),Z1932,Z1932⟩,⟨(R u63 Z2814 63),(R (R Z7017 u40 40) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3686⟩⟩,⟨⟨⟨Z154,(R (R Z4739 u12 12) u76 76),Z154,Z154⟩,⟨Z1268,(R Z5331 u86 86),Z1268,Z1268⟩,⟨Z2217,Z6328,Z2217,Z2217⟩,⟨(R Z3118 u116 116),Z7448,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4901,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1502,(R Z5466 u106 106),Z1502,Z1502⟩,⟨(R Z2369 u62 62),Z6656,(R Z2369 u62 62),(R Z2369 u62 62)⟩,⟨(R u63 Z3271 63),(R (R Z7748 u40 40) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4989 u12 12) u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1809,Z5700,Z1809,Z1809⟩,⟨(R u113 Z2573 113),(R (R Z6875 u68 68) u116 116),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3534⟩,⟨⟨(R u79 Z787 79),Z5090,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1968,Z5869,Z1968,Z1968⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z7035 u116 116),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3742⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4762,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1298,(R Z5363 u86 86),Z1298,Z1298⟩,⟨Z2245,Z6494,Z2245,Z2245⟩,⟨(R u127 Z3164 127),(R Z7486 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4937 u12 12) u76 76) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u126 Z1542 126),(R Z5525 u106 106),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2401,(R Z6726 u68 68),Z2401,Z2401⟩,⟨Z3320,Z7764,Z3320,Z3320⟩⟩,⟨⟨Z705,(R (R Z5009 u12 12) u76 76),Z705,Z705⟩,⟨Z1834,Z5730,Z1834,Z1834⟩,⟨(R Z2671 u20 20),(R Z6922 u83 83),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3595⟩,⟨⟨Z1023,(R Z5120 u106 106),Z1023,Z1023⟩,⟨(R Z2025 u104 104),(R Z6012 u68 68),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2946 113),Z7133,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3842,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1102 u18 18) u24 24),(R Z5150 u106 106),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z2137,Z6094,Z2137,Z2137⟩,⟨(R u126 Z3004 126),(R Z7164 u116 116),(R u126 Z3004 126),(R u126 Z3004 126)⟩⟩,⟨⟨Z291,Z4821,Z291,Z291⟩,⟨(R Z1390 u92 92),(R Z5388 u86 86),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2300,(R (R Z6576 u40 40) u104 104),Z2300,Z2300⟩,⟨(R u126 Z3225 126),Z7696,(R u126 Z3225 126),(R u126 Z3225 126)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z4958 u12 12) u76 76),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5568 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2504 u104 104),(R Z6791 u68 68),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3413,(R (R Z7818 u40 40) u104 104),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5033 u12 12) u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1906,Z5781,Z1906,Z1906⟩,⟨Z2769,Z6996,Z2769,Z2769⟩,Z3651⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z4063 u12 12) u76 76),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z5179,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2153,(R (R (R Z6268 u40 40) u83 83) u104 104),Z2153,Z2153⟩,⟨(R u127 Z3062 127),(R Z7368 u83 83),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4876 u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1479,Z5435,Z1479,Z1479⟩,⟨Z2347,(R (R Z6638 u40 40) u104 104),Z2347,Z2347⟩,⟨(R u127 Z3253 127),Z7723,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4976 u12 12) u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1763 u106 106),Z5658,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2534 113),(R (R (R Z6849 u40 40) u68 68) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3501,Z7835,Z3501,Z3501⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5054 u12 12) u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1942,Z5832,Z1942,Z1942⟩,⟨(R u127 Z2837 127),(R (R Z7021 u40 40) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3701⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z4743 u12 12) u76 76),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1280,(R Z5336 u86 86),Z1280,Z1280⟩,⟨Z2224,Z6342,Z2224,Z2224⟩,⟨(R (R Z3122 u92 92) u116 116),Z7459,(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R (R Z4908 u12 12) u76 76),(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1508,Z5484,Z1508,Z1508⟩,⟨(R Z2374 u62 62),Z6672,(R Z2374 u62 62),(R Z2374 u62 62)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R (R Z7752 u40 40) u104 104),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z689,(R (R Z4994 u12 12) u76 76),Z689,Z689⟩,⟨Z1814,Z5713,Z1814,Z1814⟩,⟨(R u113 (R u82 Z2577 82) 113),(R (R Z6881 u68 68) u116 116),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3542⟩,⟨⟨(R u79 Z794 79),Z5098,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1972 u104 104),(R (R Z5968 u68 68) u83 83),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u88 Z2889 88),Z7080,(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3756⟩⟩,⟨⟨⟨Z247,Z4766,Z247,Z247⟩,⟨Z1307,(R Z5367 u86 86),Z1307,Z1307⟩,⟨Z2253,Z6510,Z2253,Z2253⟩,⟨(R u126 Z3209 126),(R (R Z7598 u40 40) u104 104),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z455,(R (R (R Z4941 u12 12) u76 76) u86 86),Z455,Z455⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5532,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6737 u68 68),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3327,Z7774,Z3327,Z3327⟩⟩,⟨⟨Z710,(R (R Z5015 u12 12) u76 76),Z710,Z710⟩,⟨(R (R Z1865 u104 104) u116 116),Z5740,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u49 Z2706 49),(R (R Z6929 u83 83) u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3615⟩,⟨⟨Z1048,Z5129,Z1048,Z1048⟩,⟨Z2083,(R Z6026 u68 68),Z2083,Z2083⟩,⟨(R u113 Z2955 113),(R (R Z7138 u40 40) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1153 u24 24),Z5155,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2141,Z6126,Z2141,Z2141⟩,⟨(R u63 Z3024 63),Z7169,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z298 u86 86),(R Z4842 u106 106),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u28 Z1401 28),(R (R Z5398 u86 86) u106 106),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2319,Z6608,Z2319,Z2319⟩,⟨(R u126 Z3229 126),Z7703,(R u126 Z3229 126),(R u126 Z3229 126)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4963 u12 12) u76 76),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1712,Z5581,Z1712,Z1712⟩,⟨(R u49 Z2511 49),(R Z6830 u68 68),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3420,(R (R Z7822 u40 40) u104 104),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5038 u12 12) u76 76) u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1919,Z5792,Z1919,Z1919⟩,⟨(R u126 Z2787 126),Z7000,(R u126 Z2787 126),(R u126 Z2787 126)⟩,Z3665⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z4109 u12 12) u76 76),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1242,Z5188,Z1242,Z1242⟩,⟨Z2157,(R Z6288 u83 83),Z2157,Z2157⟩,⟨Z3085,(R (R (R (R Z7380 u40 40) u83 83) u104 104) u116 116),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z341 79),(R Z4885 u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1490,Z5450,Z1490,Z1490⟩,⟨Z2352,(R (R (R Z6643 u40 40) u104 104) u116 116),Z2352,Z2352⟩,⟨(R u127 Z3257 127),(R Z7730 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4981 u12 12) u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1787,Z5663,Z1787,Z1787⟩,⟨Z2541,(R (R (R Z6856 u40 40) u68 68) u104 104),Z2541,Z2541⟩,⟨Z3519,(R Z7843 u116 116),Z3519,Z3519⟩⟩,⟨⟨Z758,(R Z5078 u86 86),Z758,Z758⟩,⟨(R Z1950 u40 40),(R Z5844 u106 106),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u127 Z2849 127),Z7027,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4748 u12 12) u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1286 u81 81),(R Z5353 u86 86),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2235,Z6410,Z2235,Z2235⟩,⟨(R u63 Z3139 63),(R (R Z7470 u40 40) u104 104),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4912 u12 12) u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1517,Z5504,Z1517,Z1517⟩,⟨(R u126 Z2382 126),(R Z6702 u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R u127 Z3295 127),(R Z7756 u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z693,(R (R Z5000 u12 12) u76 76),Z693,Z693⟩,⟨Z1820,Z5720,Z1820,Z1820⟩,⟨(R u49 Z2610 49),Z6892,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3560⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5105,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1976 u104 104),(R Z5986 u68 68),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u49 Z2920 49),Z7118,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3761⟩⟩,⟨⟨⟨Z262,(R Z4789 u86 86),Z262,Z262⟩,⟨(R u82 Z1322 82),(R Z5371 u86 86),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2263,(R (R Z6542 u40 40) u104 104),Z2263,Z2263⟩,⟨(R u126 Z3213 126),(R (R Z7616 u40 40) u104 104),(R u126 Z3213 126),(R u126 Z3213 126)⟩⟩,⟨⟨Z477,(R (R (R (R Z4945 u12 12) u76 76) u86 86) u106 106),Z477,Z477⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5536,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6743 u68 68),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3353,(R (R (R Z7779 u40 40) u104 104) u116 116),Z3353,Z3353⟩⟩,⟨⟨Z714,(R (R Z5019 u12 12) u76 76),Z714,Z714⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),Z5745,(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R u113 Z2727 113),(R (R Z6964 u40 40) u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3619⟩,⟨⟨(R (R Z1070 u81 81) u86 86),Z5135,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2105,Z6052,Z2105,Z2105⟩,⟨Z2965,(R (R Z7152 u40 40) u104 104),Z2965,Z2965⟩,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3826,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1084,(R Z5141 u106 106),Z1084,Z1084⟩,⟨Z2125,Z6068,Z2125,Z2125⟩,⟨Z2989,(R (R Z7157 u40 40) u104 104),Z2989,Z2989⟩⟩,⟨⟨Z272,Z4801,Z272,Z272⟩,⟨(R u82 Z1334 82),(R Z5378 u86 86),(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨Z2285,Z6556,Z2285,Z2285⟩,⟨(R u126 Z3218 126),Z7689,(R u126 Z3218 126),(R u126 Z3218 126)⟩⟩,⟨⟨(R Z483 u12 12),(R (R (R Z4950 u12 12) u76 76) u86 86),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u88 Z1646 88),(R Z5552 u106 106),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R Z2478 u40 40),(R (R (R Z6776 u68 68) u83 83) u116 116),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3378,(R (R Z7798 u40 40) u104 104),Z3378,Z3378⟩⟩,⟨⟨Z719,(R (R Z5025 u12 12) u76 76),Z719,Z719⟩,⟨Z1893,Z5756,Z1893,Z1893⟩,⟨(R u113 Z2739 113),(R (R Z6985 u40 40) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3875,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1171,Z5168,Z1171,Z1171⟩,⟨Z2146,Z6162,Z2146,Z2146⟩,⟨(R u127 Z3045 127),(R (R Z7350 u83 83) u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4855,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u28 (R (R Z1420 u12 12) u20 20) 28),(R Z5410 u86 86),(R u28 (R (R Z1420 u12 12) u20 20) 28),(R u28 (R (R Z1420 u12 12) u20 20) 28)⟩,⟨Z2330,(R (R Z6630 u40 40) u104 104),Z2330,Z2330⟩,⟨(R u63 Z3244 63),(R (R Z7712 u40 40) u104 104),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4969 u12 12) u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1737,Z5613,Z1737,Z1737⟩,⟨(R u49 Z2524 49),(R Z6837 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3460,(R (R (R Z7827 u40 40) u104 104) u116 116),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5044 u12 12) u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1929,Z5811,Z1929,Z1929⟩,⟨(R Z2802 u86 86),Z7012,(R Z2802 u86 86),(R Z2802 u86 86)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4736 u12 12) u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1264,(R Z5328 u86 86),Z1264,Z1264⟩,⟨Z2210,(R (R Z6322 u40 40) u104 104),Z2210,Z2210⟩,⟨Z3092,Z7439,Z3092,Z3092⟩⟩,⟨⟨Z353,Z4895,Z353,Z353⟩,⟨Z1499,Z5460,Z1499,Z1499⟩,⟨Z2361,(R (R Z6650 u40 40) u104 104),Z2361,Z2361⟩,⟨(R u127 Z3263 127),(R (R Z7741 u40 40) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4986 u12 12) u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1799,(R Z5688 u106 106),Z1799,Z1799⟩,⟨(R u49 Z2547 49),(R (R (R (R Z6866 u40 40) u68 68) u104 104) u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3530,Z7848,Z3530,Z3530⟩⟩,⟨⟨(R u15 Z767 15),(R Z5085 u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1959,Z5855,Z1959,Z1959⟩,⟨Z2860,Z7032,Z2860,Z2860⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4758,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u28 Z1292 28),(R Z5359 u86 86),(R u28 Z1292 28),(R u28 Z1292 28)⟩,⟨Z2242,Z6442,Z2242,Z2242⟩,⟨(R u127 (R u126 Z3154 126) 127),Z7479,(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4917 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u126 Z1536 126),Z5521,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2390 126),(R Z6721 u68 68),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3317,Z7761,Z3317,Z3317⟩⟩,⟨⟨Z702,(R (R Z5006 u12 12) u76 76),Z702,Z702⟩,⟨Z1828,Z5727,Z1828,Z1828⟩,⟨Z2659,(R Z6898 u116 116),Z2659,Z2659⟩,Z3587⟩,⟨⟨(R Z938 u20 20),Z5111,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2016,(R (R (R Z6003 u40 40) u68 68) u104 104),Z2016,Z2016⟩,⟨Z2935,(R (R Z7130 u40 40) u104 104),Z2935,Z2935⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3831,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1097 u18 18) u24 24),Z5146,(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨(R Z2133 u106 106),Z6080,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2995,Z7161,Z2995,Z2995⟩⟩,⟨⟨Z284,Z4817,Z284,Z284⟩,⟨(R u28 Z1349 28),(R Z5384 u86 86),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R Z2292 u76 76) u106 106),Z6566,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u126 Z3222 126),Z7693,(R u126 Z3222 126),(R u126 Z3222 126)⟩⟩,⟨⟨Z502,(R (R Z4955 u12 12) u76 76),Z502,Z502⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5561,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2501 u104 104),(R (R (R Z6786 u40 40) u68 68) u104 104),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3397,(R (R Z7802 u40 40) u104 104),Z3397,Z3397⟩⟩,⟨⟨Z723,(R (R Z5030 u12 12) u76 76),Z723,Z723⟩,⟨Z1899,(R Z5769 u106 106),Z1899,Z1899⟩,⟨Z2750,Z6993,Z2750,Z2750⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4057 u12 12) u76 76) u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5174 u106 106),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2150,(R Z6264 u83 83),Z2150,Z2150⟩,⟨(R u127 Z3056 127),(R (R Z7359 u83 83) u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z318 15),Z4866,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1470,Z5426,Z1470,Z1470⟩,⟨Z2342,(R (R Z6634 u40 40) u104 104),Z2342,Z2342⟩,⟨(R u127 Z3250 127),(R (R Z7716 u40 40) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z618,(R (R Z4973 u12 12) u76 76),Z618,Z618⟩,⟨(R Z1760 u106 106),Z5654,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2530 113),(R Z6844 u68 68),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3467,(R (R (R Z7831 u40 40) u104 104) u116 116),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5049 u12 12) u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1933,(R Z5819 u106 106),Z1933,Z1933⟩,⟨(R u63 Z2815 63),(R (R Z7018 u40 40) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3688⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z4740 u12 12) u76 76),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1271,(R (R Z5333 u86 86) u106 106),Z1271,Z1271⟩,⟨Z2218,Z6332,Z2218,Z2218⟩,⟨(R (R Z3119 u92 92) u116 116),(R Z7450 u116 116),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R (R Z4905 u12 12) u76 76) u86 86),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1503,Z5471,Z1503,Z1503⟩,⟨Z2370,Z6660,Z2370,Z2370⟩,⟨(R u63 Z3272 63),(R (R Z7749 u40 40) u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z669,(R (R Z4991 u12 12) u76 76),Z669,Z669⟩,⟨Z1811,Z5703,Z1811,Z1811⟩,⟨(R u113 (R u82 Z2574 82) 113),(R Z6876 u68 68),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,Z3536⟩,⟨⟨(R u79 Z788 79),Z5091,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1969,(R Z5890 u83 83),Z1969,Z1969⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R (R Z7061 u40 40) u83 83) u104 104),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3745⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4763,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u28 Z1300 28),(R Z5364 u86 86),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2247,(R (R Z6506 u40 40) u104 104),Z2247,Z2247⟩,⟨(R u127 Z3165 127),(R (R Z7581 u40 40) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4938 u12 12) u76 76) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u126 Z1545 126),Z5527,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6727 u68 68),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3324,Z7765,Z3324,Z3324⟩⟩,⟨⟨Z706,(R (R Z5010 u12 12) u76 76),Z706,Z706⟩,⟨Z1838,(R Z5733 u106 106),Z1838,Z1838⟩,⟨(R Z2672 u20 20),(R (R (R Z6925 u40 40) u83 83) u104 104),(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3596⟩,⟨⟨Z1025,Z5123,Z1025,Z1025⟩,⟨(R Z2027 u104 104),(R (R Z6018 u68 68) u116 116),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2947 113),(R Z7134 u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3843,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1129,Z5152,Z1129,Z1129⟩,⟨Z2138,Z6096,Z2138,Z2138⟩,⟨Z3006,Z7165,Z3006,Z3006⟩⟩,⟨⟨(R Z294 u86 86),Z4822,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R (R Z1392 u83 83) u92 92),(R (R Z5390 u86 86) u106 106),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨Z2303,Z6584,Z2303,Z2303⟩,⟨(R u126 Z3226 126),(R (R Z7698 u40 40) u104 104),(R u126 Z3226 126),(R u126 Z3226 126)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R (R Z4959 u12 12) u76 76) u106 106),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5569 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2505 u104 104),(R (R (R Z6811 u40 40) u68 68) u104 104),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3415,(R (R Z7819 u40 40) u104 104),Z3415,Z3415⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5034 u12 12) u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1912,Z5783,Z1912,Z1912⟩,⟨(R Z2778 u62 62),Z6997,(R Z2778 u62 62),(R Z2778 u62 62)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4084 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z5180,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2154,(R Z6272 u83 83),Z2154,Z2154⟩,⟨(R u127 Z3063 127),(R (R (R Z7370 u40 40) u83 83) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4878,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1480,Z5443,Z1480,Z1480⟩,⟨Z2348,(R (R Z6639 u40 40) u104 104),Z2348,Z2348⟩,⟨(R u127 Z3254 127),(R Z7724 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4977 u12 12) u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1765,Z5659,Z1765,Z1765⟩,⟨(R u113 Z2535 113),(R Z6851 u68 68),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3503,Z7836,Z3503,Z3503⟩⟩,⟨⟨(R u79 Z754 79),(R Z5074 u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1943,(R Z5838 u106 106),Z1943,Z1943⟩,⟨(R u127 Z2840 127),Z7022,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3703⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),(R (R (R Z4744 u12 12) u76 76) u106 106),(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨(R Z1282 u81 81),(R Z5340 u86 86),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2225,Z6348,Z2225,Z2225⟩,⟨(R (R Z3123 u92 92) u116 116),Z7466,(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨Z406,(R (R Z4909 u12 12) u76 76),Z406,Z406⟩,⟨Z1511,Z5486,Z1511,Z1511⟩,⟨Z2376,Z6684,Z2376,Z2376⟩,⟨(R u127 (R u126 Z3292 126) 127),(R (R Z7753 u40 40) u104 104),(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨Z690,(R (R (R Z4995 u12 12) u76 76) u106 106),Z690,Z690⟩,⟨Z1815,Z5714,Z1815,Z1815⟩,⟨Z2594,(R (R Z6882 u68 68) u116 116),Z2594,Z2594⟩,Z3553⟩,⟨⟨(R Z810 u76 76),Z5102,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1973 u104 104),(R Z5970 u68 68),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u88 Z2900 88),(R (R Z7100 u40 40) u104 104),(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3758⟩⟩,⟨⟨⟨Z249,(R Z4785 u86 86),Z249,Z249⟩,⟨(R u82 Z1319 82),(R Z5368 u86 86),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨Z2254,(R Z6522 u116 116),Z2254,Z2254⟩,⟨(R u126 Z3210 126),(R (R Z7613 u40 40) u104 104),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z459,(R (R (R Z4942 u12 12) u76 76) u86 86),Z459,Z459⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5533,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6738 u68 68),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3328,(R (R Z7776 u40 40) u104 104),Z3328,Z3328⟩⟩,⟨⟨Z711,(R (R Z5016 u12 12) u76 76),Z711,Z711⟩,⟨(R (R Z1866 u68 68) u104 104),Z5741,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u49 Z2707 49),(R (R Z6939 u40 40) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3616⟩,⟨⟨Z1063,Z5130,Z1063,Z1063⟩,⟨Z2084,(R Z6028 u68 68),Z2084,Z2084⟩,⟨(R u113 Z2956 113),(R Z7142 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3860,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1154 u24 24),(R Z5158 u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2142,(R (R Z6142 u40 40) u104 104),Z2142,Z2142⟩,⟨(R u63 Z3025 63),(R Z7170 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z299 u86 86),Z4845,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R u28 Z1407 28),(R (R Z5399 u86 86) u106 106),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2326,Z6612,Z2326,Z2326⟩,⟨(R u63 Z3234 63),Z7704,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z529 15),(R (R Z4964 u12 12) u76 76),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1723,Z5594,Z1723,Z1723⟩,⟨(R u49 Z2515 49),(R (R (R Z6832 u40 40) u68 68) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3451,(R (R Z7823 u40 40) u104 104),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5039 u12 12) u76 76) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1920,(R Z5797 u106 106),Z1920,Z1920⟩,⟨(R u126 Z2790 126),(R (R Z7002 u40 40) u104 104),(R u126 Z2790 126),(R u126 Z2790 126)⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4111 u12 12) u76 76),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1254,Z5190,Z1254,Z1254⟩,⟨Z2162,(R Z6292 u83 83),Z2162,Z2162⟩,⟨(R u28 Z3086 28),(R (R (R Z7381 u40 40) u83 83) u104 104),(R u28 Z3086 28),(R u28 Z3086 28)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4887 u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1491,Z5451,Z1491,Z1491⟩,⟨Z2353,(R (R (R Z6644 u40 40) u104 104) u116 116),Z2353,Z2353⟩,⟨(R u127 Z3258 127),(R Z7731 u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4982 u12 12) u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1789,(R Z5665 u106 106),Z1789,Z1789⟩,⟨(R u49 Z2542 49),(R Z6861 u68 68),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3521,Z7844,Z3521,Z3521⟩⟩,⟨⟨(R u15 Z760 15),(R Z5079 u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1955,(R Z5845 u106 106),Z1955,Z1955⟩,⟨(R u127 Z2850 127),(R Z7028 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4749 u12 12) u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1287 u81 81),(R Z5354 u86 86),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2236,Z6412,Z2236,Z2236⟩,⟨(R u63 Z3140 63),(R (R (R Z7471 u40 40) u104 104) u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4913 u12 12) u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1527,Z5510,Z1527,Z1527⟩,⟨Z2383,(R Z6706 u116 116),Z2383,Z2383⟩,⟨(R u127 Z3296 127),Z7757,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z694,(R (R Z5002 u12 12) u76 76),Z694,Z694⟩,⟨Z1821,Z5721,Z1821,Z1821⟩,⟨(R u113 Z2632 113),(R (R Z6894 u40 40) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3561⟩,⟨⟨(R u84 (R u82 Z904 82) 84),Z5107,(R u84 (R u82 Z904 82) 84),(R u84 (R u82 Z904 82) 84)⟩,⟨Z1990,(R Z5988 u68 68),Z1990,Z1990⟩,⟨(R u49 Z2921 49),(R (R Z7121 u40 40) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3762⟩⟩,⟨⟨⟨Z263,(R (R Z4792 u86 86) u106 106),Z263,Z263⟩,⟨(R u82 Z1323 82),(R Z5373 u86 86),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R Z2264 u12 12),(R (R Z6543 u40 40) u104 104),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u126 Z3214 126),(R (R Z7617 u40 40) u104 104),(R u126 Z3214 126),(R u126 Z3214 126)⟩⟩,⟨⟨Z478,(R (R (R Z4946 u12 12) u76 76) u86 86),Z478,Z478⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5537,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2454,(R Z6744 u68 68),Z2454,Z2454⟩,⟨Z3355,(R (R Z7781 u40 40) u104 104),Z3355,Z3355⟩⟩,⟨⟨Z715,(R (R Z5021 u12 12) u76 76),Z715,Z715⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),Z5747,(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u113 Z2731 113),Z6967,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3620⟩,⟨⟨(R (R Z1071 u81 81) u86 86),Z5136,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2108,Z6058,Z2108,Z2108⟩,⟨Z2981,(R (R Z7153 u40 40) u104 104),Z2981,Z2981⟩,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3827,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1085,Z5143,Z1085,Z1085⟩,⟨Z2128,(R (R Z6074 u40 40) u104 104),Z2128,Z2128⟩,⟨(R Z2990 u62 62),Z7158,(R Z2990 u62 62),(R Z2990 u62 62)⟩⟩,⟨⟨Z275,Z4814,Z275,Z275⟩,⟨(R Z1337 u92 92),(R Z5379 u86 86),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R Z2289 u106 106),(R Z6558 u116 116),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u126 Z3219 126),(R (R Z7690 u40 40) u104 104),(R u126 Z3219 126),(R u126 Z3219 126)⟩⟩,⟨⟨Z484,(R (R Z4952 u12 12) u76 76),Z484,Z484⟩,⟨(R u88 Z1647 88),Z5554,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R Z2479 u40 40),(R (R Z6777 u68 68) u83 83),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3380,(R (R Z7799 u40 40) u104 104),Z3380,Z3380⟩⟩,⟨⟨Z720,(R (R Z5026 u12 12) u76 76),Z720,Z720⟩,⟨Z1894,Z5757,Z1894,Z1894⟩,⟨(R u113 Z2743 113),Z6987,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3880,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1181 u83 83),Z5170,(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2147,Z6168,Z2147,Z2147⟩,⟨(R u127 Z3049 127),(R Z7352 u83 83),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4856,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1447,(R Z5413 u86 86),Z1447,Z1447⟩,⟨Z2338,(R (R Z6631 u40 40) u104 104),Z2338,Z2338⟩,⟨(R u63 Z3247 63),(R (R Z7713 u40 40) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4970 u12 12) u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1750,(R Z5636 u106 106),Z1750,Z1750⟩,⟨(R u113 Z2525 113),(R Z6839 u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3462,(R (R Z7828 u40 40) u104 104),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5045 u12 12) u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1930,Z5812,Z1930,Z1930⟩,⟨Z2806,Z7014,Z2806,Z2806⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4737 u12 12) u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1265,(R Z5329 u86 86),Z1265,Z1265⟩,⟨Z2212,(R (R Z6323 u40 40) u104 104),Z2212,Z2212⟩,⟨Z3100,Z7444,Z3100,Z3100⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4898,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1500,Z5464,Z1500,Z1500⟩,⟨Z2363,(R (R Z6651 u40 40) u104 104),Z2363,Z2363⟩,⟨(R u63 Z3269 63),Z7744,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4987 u12 12) u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1800,(R Z5689 u106 106),Z1800,Z1800⟩,⟨(R u49 Z2549 49),(R (R (R Z6867 u40 40) u68 68) u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3531,(R Z7852 u116 116),Z3531,Z3531⟩⟩,⟨⟨(R u15 Z768 15),(R Z5086 u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1960,Z5863,Z1960,Z1960⟩,⟨Z2870,Z7033,Z2870,Z2870⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4760,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1294,(R Z5360 u86 86),Z1294,Z1294⟩,⟨Z2243,Z6444,Z2243,Z2243⟩,⟨(R u127 Z3162 127),(R Z7480 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4918 u12 12) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1538,Z5523,Z1538,Z1538⟩,⟨(R u126 Z2394 126),(R Z6722 u68 68),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3318,Z7762,Z3318,Z3318⟩⟩,⟨⟨Z703,(R (R Z5007 u12 12) u76 76),Z703,Z703⟩,⟨Z1832,Z5728,Z1832,Z1832⟩,⟨Z2664,Z6899,Z2664,Z2664⟩,Z3589⟩,⟨⟨(R Z940 u20 20),Z5112,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2022,(R (R (R Z6004 u40 40) u68 68) u104 104),Z2022,Z2022⟩,⟨(R u113 Z2940 113),Z7131,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3832,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1098 u18 18) u24 24),Z5148,(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨(R Z2134 u106 106),Z6084,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u126 Z2998 126),Z7162,(R u126 Z2998 126),(R u126 Z2998 126)⟩⟩,⟨⟨Z286,Z4818,Z286,Z286⟩,⟨(R (R Z1388 u83 83) u92 92),(R Z5385 u86 86),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨(R Z2293 u76 76),Z6568,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u126 Z3223 126),(R Z7694 u116 116),(R u126 Z3223 126),(R u126 Z3223 126)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4956 u12 12) u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5562,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2502 u104 104),(R Z6788 u68 68),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3399,Z7810,Z3399,Z3399⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z5031 u12 12) u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1900,(R Z5771 u106 106),Z1900,Z1900⟩,⟨Z2753,(R (R Z6994 u40 40) u104 104),Z2753,Z2753⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4059 u12 12) u76 76) u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1216 88),(R Z5175 u106 106),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2151,(R (R (R Z6266 u40 40) u83 83) u104 104),Z2151,Z2151⟩,⟨(R u127 Z3057 127),(R (R (R Z7363 u40 40) u83 83) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4869 u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1471,Z5427,Z1471,Z1471⟩,⟨Z2344,(R (R Z6635 u40 40) u104 104),Z2344,Z2344⟩,⟨(R u127 Z3251 127),(R (R Z7717 u40 40) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4974 u12 12) u76 76),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1761,Z5655,Z1761,Z1761⟩,⟨(R u113 Z2531 113),(R Z6846 u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3498,(R (R Z7832 u40 40) u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5051 u12 12) u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1934,(R Z5821 u106 106),Z1934,Z1934⟩,⟨(R u63 Z2826 63),(R (R (R Z7019 u40 40) u104 104) u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3697⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4741 u12 12) u76 76),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1273,(R Z5334 u86 86),Z1273,Z1273⟩,⟨Z2219,Z6336,Z2219,Z2219⟩,⟨(R Z3120 u92 92),(R (R Z7454 u40 40) u104 104),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4906 u12 12) u76 76),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1505,Z5482,Z1505,Z1505⟩,⟨(R Z2372 u62 62),Z6666,(R Z2372 u62 62),(R Z2372 u62 62)⟩,⟨(R u63 Z3273 63),(R (R Z7750 u40 40) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z671,(R (R Z4992 u12 12) u76 76),Z671,Z671⟩,⟨Z1812,Z5708,Z1812,Z1812⟩,⟨(R u113 Z2575 113),(R Z6877 u68 68),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3538⟩,⟨⟨(R u79 Z792 79),Z5092,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1970,(R Z5954 u68 68),Z1970,Z1970⟩,⟨(R (R Z2884 u24 24) u40 40),Z7069,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4764,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u28 Z1301 28),(R Z5365 u86 86),(R u28 Z1301 28),(R u28 Z1301 28)⟩,⟨Z2248,(R (R Z6507 u40 40) u104 104),Z2248,Z2248⟩,⟨(R u127 Z3166 127),(R (R Z7590 u40 40) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4939 u12 12) u76 76) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1547 u86 86),Z5528,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6728 u68 68) u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3325,(R Z7766 u116 116),Z3325,Z3325⟩⟩,⟨⟨Z708,(R (R Z5012 u12 12) u76 76),Z708,Z708⟩,⟨(R Z1839 u40 40),(R Z5734 u106 106),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R Z2673 u20 20),(R Z6927 u83 83),(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3613⟩,⟨⟨Z1026,Z5127,Z1026,Z1026⟩,⟨(R Z2028 u104 104),(R Z6022 u68 68),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2952 113),Z7135,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3847,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1141,Z5153,Z1141,Z1141⟩,⟨Z2139,Z6100,Z2139,Z2139⟩,⟨(R u126 Z3009 126),Z7166,(R u126 Z3009 126),(R u126 Z3009 126)⟩⟩,⟨⟨(R Z296 u86 86),Z4823,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u28 Z1395 28),(R Z5392 u86 86),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2304,(R (R Z6603 u40 40) u104 104),Z2304,Z2304⟩,⟨(R u126 Z3227 126),Z7700,(R u126 Z3227 126),(R u126 Z3227 126)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4961 u12 12) u76 76),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5573,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2509 49),(R (R Z6815 u68 68) u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3417,(R (R (R Z7820 u40 40) u104 104) u116 116),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z5036 u12 12) u76 76) u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1913,Z5784,Z1913,Z1913⟩,⟨(R u126 Z2781 126),(R Z6998 u116 116),(R u126 Z2781 126),(R u126 Z2781 126)⟩,Z3661⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z4089 u12 12) u76 76),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5183,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2155,(R Z6276 u83 83),Z2155,Z2155⟩,⟨Z3068,(R (R (R Z7378 u40 40) u83 83) u104 104),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z335 79),Z4879,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1481,Z5446,Z1481,Z1481⟩,⟨Z2349,(R (R Z6640 u40 40) u104 104),Z2349,Z2349⟩,⟨(R u127 Z3255 127),Z7725,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4979 u12 12) u76 76),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1770,Z5660,Z1770,Z1770⟩,⟨(R u113 Z2537 113),(R Z6854 u68 68),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3505,(R Z7837 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z755 79),(R Z5076 u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1944,(R Z5841 u106 106),Z1944,Z1944⟩,⟨(R u127 Z2846 127),Z7023,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3708⟩⟩,⟨⟨⟨Z194,(R (R Z4746 u12 12) u76 76),Z194,Z194⟩,⟨(R Z1283 u81 81),(R Z5341 u86 86),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2229,Z6406,Z2229,Z2229⟩,⟨Z3124,(R (R Z7468 u40 40) u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4910 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1512,(R Z5489 u106 106),Z1512,Z1512⟩,⟨(R u126 Z2377 126),Z6688,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u127 (R u126 Z3293 126) 127),Z7754,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨Z691,(R (R Z4998 u12 12) u76 76),Z691,Z691⟩,⟨Z1817,Z5715,Z1817,Z1817⟩,⟨(R u49 Z2597 49),Z6888,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3555⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5103,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1974 u104 104),(R Z5972 u68 68),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z2906 u104 104) u116 116),Z7102,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z3759⟩⟩,⟨⟨⟨Z258,(R Z4787 u86 86),Z258,Z258⟩,⟨Z1320,(R Z5369 u86 86),Z1320,Z1320⟩,⟨Z2256,Z6526,Z2256,Z2256⟩,⟨(R u126 Z3211 126),(R (R Z7614 u40 40) u104 104),(R u126 Z3211 126),(R u126 Z3211 126)⟩⟩,⟨⟨Z465,(R (R (R Z4943 u12 12) u76 76) u86 86),Z465,Z465⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5534,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6739 u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3351,(R (R Z7777 u40 40) u104 104),Z3351,Z3351⟩⟩,⟨⟨Z712,(R (R Z5017 u12 12) u76 76),Z712,Z712⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z5743,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u49 Z2712 49),Z6941,(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3617⟩,⟨⟨Z1064,(R Z5131 u106 106),Z1064,Z1064⟩,⟨Z2096,Z6032,Z2096,Z2096⟩,⟨(R u113 Z2958 113),Z7143,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3861,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 Z1158 88),Z5160,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2143,(R (R Z6143 u40 40) u104 104),Z2143,Z2143⟩,⟨(R u63 Z3030 63),(R Z7305 u83 83),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z300,Z4850,Z300,Z300⟩,⟨(R u28 (R (R Z1415 u12 12) u20 20) 28),(R (R Z5400 u86 86) u106 106),(R u28 (R (R Z1415 u12 12) u20 20) 28),(R u28 (R (R Z1415 u12 12) u20 20) 28)⟩,⟨Z2327,Z6622,Z2327,Z2327⟩,⟨(R u63 Z3235 63),(R (R Z7705 u40 40) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4966 u12 12) u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1733,Z5603,Z1733,Z1733⟩,⟨(R u49 Z2516 49),(R Z6834 u68 68),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3452,(R (R (R Z7824 u40 40) u104 104) u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5040 u12 12) u76 76) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1922,(R Z5798 u106 106),Z1922,Z1922⟩,⟨Z2791,(R Z7006 u116 116),Z2791,Z2791⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4305 u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1259,(R Z5315 u86 86),Z1259,Z1259⟩,⟨Z2189,Z6312,Z2189,Z2189⟩,⟨(R u28 Z3087 28),(R (R (R Z7382 u40 40) u83 83) u104 104),(R u28 Z3087 28),(R u28 Z3087 28)⟩⟩,⟨⟨(R u79 Z344 79),Z4890,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1495,Z5452,Z1495,Z1495⟩,⟨Z2355,(R (R Z6646 u40 40) u104 104),Z2355,Z2355⟩,⟨(R u127 Z3259 127),(R (R Z7734 u40 40) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4983 u12 12) u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1796,Z5668,Z1796,Z1796⟩,⟨(R u49 Z2543 49),(R (R (R Z6863 u40 40) u68 68) u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3524,Z7845,Z3524,Z3524⟩⟩,⟨⟨(R u15 Z761 15),(R Z5080 u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1956,(R Z5847 u106 106),Z1956,Z1956⟩,⟨(R u127 Z2852 127),Z7029,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4754,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1288,(R Z5355 u86 86),Z1288,Z1288⟩,⟨Z2238,Z6420,Z2238,Z2238⟩,⟨(R u127 (R u126 Z3151 126) 127),(R (R Z7472 u40 40) u104 104),(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4914 u12 12) u76 76) u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u126 Z1530 126),(R Z5514 u106 106),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 Z2384 126),Z6712,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u127 Z3297 127),Z7758,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z695,(R (R Z5003 u12 12) u76 76),Z695,Z695⟩,⟨Z1822,Z5722,Z1822,Z1822⟩,⟨(R u113 Z2634 113),Z6895,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3581⟩,⟨⟨(R u84 (R u82 Z905 82) 84),(R Z5108 u106 106),(R u84 (R u82 Z905 82) 84),(R u84 (R u82 Z905 82) 84)⟩,⟨(R Z2001 u40 40),(R Z5992 u68 68),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2926 49),Z7123,(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3763⟩⟩,⟨⟨⟨Z267,(R Z4795 u86 86),Z267,Z267⟩,⟨Z1324,(R Z5374 u86 86),Z1324,Z1324⟩,⟨Z2273,(R (R Z6544 u40 40) u104 104),Z2273,Z2273⟩,⟨(R u126 Z3215 126),Z7621,(R u126 Z3215 126),(R u126 Z3215 126)⟩⟩,⟨⟨(R Z480 u12 12),(R (R (R Z4947 u12 12) u76 76) u86 86),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5538,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2475 u40 40),(R (R Z6745 u68 68) u116 116),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3357,(R Z7788 u116 116),Z3357,Z3357⟩⟩,⟨⟨Z716,(R (R (R Z5022 u12 12) u76 76) u106 106),Z716,Z716⟩,⟨Z1871,Z5748,Z1871,Z1871⟩,⟨(R u113 Z2732 113),(R Z6968 u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3632⟩,⟨⟨(R (R Z1072 u81 81) u86 86),Z5138,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2109,Z6060,Z2109,Z2109⟩,⟨(R Z2986 u62 62),(R (R Z7154 u40 40) u104 104),(R Z2986 u62 62),(R Z2986 u62 62)⟩,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3829,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1086,Z5144,Z1086,Z1086⟩,⟨(R Z2130 u106 106),(R (R Z6075 u40 40) u104 104),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z2991 u62 62),Z7159,(R Z2991 u62 62),(R Z2991 u62 62)⟩⟩,⟨⟨Z277,Z4815,Z277,Z277⟩,⟨Z1341,(R Z5380 u86 86),Z1341,Z1341⟩,⟨(R (R Z2290 u76 76) u106 106),Z6562,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u126 Z3220 126),Z7691,(R u126 Z3220 126),(R u126 Z3220 126)⟩⟩,⟨⟨(R Z485 u12 12),(R (R Z4953 u12 12) u76 76),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R Z1655 u92 92),Z5555,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2492,(R Z6783 u68 68),Z2492,Z2492⟩,⟨Z3392,(R (R (R Z7800 u40 40) u104 104) u116 116),Z3392,Z3392⟩⟩,⟨⟨Z721,(R (R Z5027 u12 12) u76 76),Z721,Z721⟩,⟨Z1896,Z5758,Z1896,Z1896⟩,⟨(R u113 Z2744 113),Z6990,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3881,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5172 u106 106),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2148,(R Z6244 u83 83),Z2148,Z2148⟩,⟨(R u127 Z3050 127),(R Z7353 u83 83),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z314 15),Z4859,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1452,Z5420,Z1452,Z1452⟩,⟨Z2339,(R (R Z6632 u40 40) u104 104),Z2339,Z2339⟩,⟨(R u127 Z3248 127),(R (R Z7714 u40 40) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4971 u12 12) u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1751,Z5648,Z1751,Z1751⟩,⟨(R u113 Z2526 113),(R (R (R Z6841 u40 40) u68 68) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3464,(R (R Z7829 u40 40) u104 104),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5047 u12 12) u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1931,Z5814,Z1931,Z1931⟩,⟨(R u63 Z2811 63),(R (R Z7016 u40 40) u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3684⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),(R (R Z4738 u12 12) u76 76),(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨Z1267,(R Z5330 u86 86),Z1267,Z1267⟩,⟨Z2214,(R (R Z6324 u40 40) u104 104),Z2214,Z2214⟩,⟨Z3109,(R (R Z7446 u40 40) u104 104),Z3109,Z3109⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4899,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1501,Z5465,Z1501,Z1501⟩,⟨Z2366,(R (R Z6652 u40 40) u104 104),Z2366,Z2366⟩,⟨(R u63 Z3270 63),Z7746,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4988 u12 12) u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1808,(R Z5691 u106 106),Z1808,Z1808⟩,⟨(R u113 Z2572 113),(R (R (R Z6868 u40 40) u68 68) u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3533⟩,⟨⟨(R u79 Z786 79),Z5088,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1967,Z5866,Z1967,Z1967⟩,⟨(R Z2880 u40 40),(R Z7034 u116 116),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4761 u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1295,(R Z5361 u86 86),Z1295,Z1295⟩,⟨Z2244,Z6448,Z2244,Z2244⟩,⟨(R u127 Z3163 127),Z7481,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4919 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u126 Z1539 126),Z5524,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2396 u106 106),(R (R (R Z6724 u40 40) u68 68) u104 104),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3319,(R Z7763 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z704,(R (R Z5008 u12 12) u76 76),Z704,Z704⟩,⟨Z1833,Z5729,Z1833,Z1833⟩,⟨(R Z2670 u20 20),Z6900,(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3591⟩,⟨⟨(R Z941 u20 20),Z5117,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2024 u104 104),(R Z6008 u68 68),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2943 113),Z7132,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3841,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1100 u24 24),Z5149,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2135,(R Z6090 u116 116),Z2135,Z2135⟩,⟨(R u126 Z3002 126),Z7163,(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨Z288,(R Z4819 u106 106),Z288,Z288⟩,⟨(R (R Z1389 u83 83) u92 92),(R Z5386 u86 86),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨(R (R Z2294 u76 76) u106 106),(R (R Z6575 u40 40) u104 104),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u126 Z3224 126),Z7695,(R u126 Z3224 126),(R u126 Z3224 126)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4957 u12 12) u76 76),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5567 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2503,(R (R Z6790 u68 68) u116 116),Z2503,Z2503⟩,⟨Z3412,Z7813,Z3412,Z3412⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5032 u12 12) u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1905,(R Z5772 u106 106),Z1905,Z1905⟩,⟨Z2766,Z6995,Z2766,Z2766⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4061 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5176 u106 106),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2152,(R (R (R Z6267 u40 40) u83 83) u104 104),Z2152,Z2152⟩,⟨(R u127 Z3061 127),(R Z7365 u83 83),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4872,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1478,Z5428,Z1478,Z1478⟩,⟨Z2345,(R (R Z6636 u40 40) u104 104),Z2345,Z2345⟩,⟨(R u127 Z3252 127),Z7721,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4975 u12 12) u76 76),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1762 u106 106),(R Z5656 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2532 113),(R Z6847 u68 68),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3500,Z7833,Z3500,Z3500⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5052 u12 12) u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1941,Z5829,Z1941,Z1941⟩,⟨(R u127 Z2834 127),(R (R Z7020 u40 40) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3699⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z4742 u12 12) u76 76),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1274,(R Z5335 u86 86),Z1274,Z1274⟩,⟨Z2223,(R Z6338 u116 116),Z2223,Z2223⟩,⟨(R (R Z3121 u92 92) u116 116),(R Z7458 u116 116),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4907 u12 12) u76 76),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1506,Z5483,Z1506,Z1506⟩,⟨(R Z2373 u62 62),Z6668,(R Z2373 u62 62),(R Z2373 u62 62)⟩,⟨(R u63 Z3274 63),(R (R (R Z7751 u40 40) u104 104) u116 116),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z688,(R (R Z4993 u12 12) u76 76),Z688,Z688⟩,⟨Z1813,(R Z5710 u106 106),Z1813,Z1813⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z6879 u68 68),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3540⟩,⟨⟨(R u79 Z793 79),Z5094,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1971 u104 104),(R Z5958 u68 68),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z7075 u40 40) u104 104),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3747⟩⟩,⟨⟨⟨Z244,Z4765,Z244,Z244⟩,⟨(R u28 Z1304 28),(R (R Z5366 u86 86) u106 106),(R u28 Z1304 28),(R u28 Z1304 28)⟩,⟨Z2250,(R (R Z6508 u40 40) u104 104),Z2250,Z2250⟩,⟨(R u126 Z3208 126),(R Z7594 u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4940 u12 12) u76 76) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5529,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6729 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3326,(R Z7767 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z709,(R (R (R Z5014 u12 12) u76 76) u106 106),Z709,Z709⟩,⟨Z1846,(R Z5736 u106 106),Z1846,Z1846⟩,⟨Z2700,(R Z6928 u83 83),Z2700,Z2700⟩,Z3614⟩,⟨⟨Z1046,Z5128,Z1046,Z1046⟩,⟨Z2029,(R Z6024 u68 68),Z2029,Z2029⟩,⟨(R u113 Z2953 113),Z7136,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3848,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1151 u24 24),Z5154,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2140,(R Z6108 u83 83),Z2140,Z2140⟩,⟨(R Z3015 u106 106),(R Z7167 u116 116),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R Z297 u86 86),Z4834,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u28 Z1398 28),(R Z5393 u86 86),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2318,(R (R Z6604 u40 40) u104 104),Z2318,Z2318⟩,⟨(R u126 Z3228 126),(R Z7702 u116 116),(R u126 Z3228 126),(R u126 Z3228 126)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z4962 u12 12) u76 76),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5577,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2510 49),(R Z6829 u68 68),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3418,(R (R Z7821 u40 40) u104 104),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z739 15),(R (R (R Z5037 u12 12) u76 76) u106 106),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1918,Z5786,Z1918,Z1918⟩,⟨Z2782,Z6999,Z2782,Z2782⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4091 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1235,Z5187,Z1235,Z1235⟩,⟨Z2156,(R Z6280 u83 83),Z2156,Z2156⟩,⟨Z3071,(R (R (R Z7379 u40 40) u83 83) u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z340 79),(R Z4884 u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1482,Z5449,Z1482,Z1482⟩,⟨Z2350,(R (R (R Z6642 u40 40) u104 104) u116 116),Z2350,Z2350⟩,⟨(R u127 Z3256 127),Z7726,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4980 u12 12) u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1786,Z5661,Z1786,Z1786⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6855 u68 68),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3517,Z7839,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z757 79),(R Z5077 u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1948 u40 40),(R Z5843 u106 106),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u127 Z2847 127),Z7026,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4747 u12 12) u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1285 u81 81),(R Z5352 u86 86),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2231,Z6408,Z2231,Z2231⟩,⟨(R u63 Z3137 63),(R (R Z7469 u40 40) u104 104),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4911 u12 12) u76 76),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1514,(R Z5490 u106 106),Z1514,Z1514⟩,⟨Z2378,Z6700,Z2378,Z2378⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7755,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z692,(R (R Z4999 u12 12) u76 76),Z692,Z692⟩,⟨Z1818,(R Z5718 u106 106),Z1818,Z1818⟩,⟨(R u49 Z2598 49),Z6891,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3557⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5104,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1975,(R Z5978 u68 68),Z1975,Z1975⟩,⟨Z2912,Z7105,Z2912,Z2912⟩,Z3760⟩⟩,⟨⟨⟨Z261,(R Z4788 u86 86),Z261,Z261⟩,⟨Z1321,(R Z5370 u86 86),Z1321,Z1321⟩,⟨Z2259,Z6540,Z2259,Z2259⟩,⟨(R u126 Z3212 126),(R (R (R Z7615 u40 40) u104 104) u116 116),(R u126 Z3212 126),(R u126 Z3212 126)⟩⟩,⟨⟨Z466,(R (R (R Z4944 u12 12) u76 76) u86 86),Z466,Z466⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5535 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z6741 u40 40) u68 68) u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3352,(R (R Z7778 u40 40) u104 104),Z3352,Z3352⟩⟩,⟨⟨Z713,(R (R Z5018 u12 12) u76 76),Z713,Z713⟩,⟨(R (R Z1868 u68 68) u116 116),Z5744,(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u49 Z2719 49),Z6961,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3618⟩,⟨⟨Z1065,Z5134,Z1065,Z1065⟩,⟨Z2104,(R Z6040 u83 83),Z2104,Z2104⟩,⟨Z2961,(R (R Z7145 u40 40) u104 104),Z2961,Z2961⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3866,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u88 Z1159 88),Z5161,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2144,(R (R Z6144 u40 40) u104 104),Z2144,Z2144⟩,⟨(R u63 Z3031 63),(R (R (R Z7325 u40 40) u83 83) u104 104),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z302 15),Z4851,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u28 (R (R Z1418 u12 12) u20 20) 28),(R (R Z5401 u86 86) u106 106),(R u28 (R (R Z1418 u12 12) u20 20) 28),(R u28 (R (R Z1418 u12 12) u20 20) 28)⟩,⟨Z2328,Z6624,Z2328,Z2328⟩,⟨(R u63 Z3238 63),Z7707,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4967 u12 12) u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1735,Z5605,Z1735,Z1735⟩,⟨(R u49 Z2517 49),(R Z6835 u68 68),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3456,(R (R Z7825 u40 40) u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5042 u12 12) u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1923,Z5803,Z1923,Z1923⟩,⟨(R u126 Z2793 126),Z7007,(R u126 Z2793 126),(R u126 Z2793 126)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4733 u12 12) u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1260,(R Z5316 u86 86),Z1260,Z1260⟩,⟨Z2191,Z6316,Z2191,Z2191⟩,⟨(R u28 Z3089 28),(R Z7390 u83 83),(R u28 Z3089 28),(R u28 Z3089 28)⟩⟩,⟨⟨(R u79 Z346 79),Z4891,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1496,Z5456,Z1496,Z1496⟩,⟨Z2357,(R (R Z6647 u40 40) u104 104),Z2357,Z2357⟩,⟨(R u127 Z3260 127),Z7736,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4984 u12 12) u76 76) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1797,Z5670,Z1797,Z1797⟩,⟨(R u49 Z2544 49),(R (R (R Z6864 u40 40) u68 68) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3527,(R Z7846 u116 116),Z3527,Z3527⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5081 u86 86) u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1957,(R Z5848 u106 106),Z1957,Z1957⟩,⟨Z2855,Z7030,Z2855,Z2855⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4756,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u28 Z1289 28),(R (R Z5356 u86 86) u106 106),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2240,(R (R Z6423 u40 40) u104 104),Z2240,Z2240⟩,⟨(R u127 (R u126 Z3152 126) 127),(R (R Z7473 u40 40) u104 104),(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4915 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1532,Z5515,Z1532,Z1532⟩,⟨(R u126 Z2388 126),(R Z6713 u68 68),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R u127 Z3298 127),Z7759,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z696,(R (R Z5004 u12 12) u76 76),Z696,Z696⟩,⟨Z1826,Z5723,Z1826,Z1826⟩,⟨(R (R Z2645 u83 83) u116 116),Z6896,(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,Z3585⟩,⟨⟨(R u84 (R u82 Z906 82) 84),Z5109,(R u84 (R u82 Z906 82) 84),(R u84 (R u82 Z906 82) 84)⟩,⟨(R Z2002 u40 40),(R Z6000 u68 68),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2929 49),Z7126,(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3764⟩⟩,⟨⟨⟨Z269,(R Z4797 u86 86),Z269,Z269⟩,⟨(R u82 Z1331 82),(R (R Z5375 u86 86) u106 106),(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨Z2274,Z6548,Z2274,Z2274⟩,⟨(R u126 Z3216 126),Z7625,(R u126 Z3216 126),(R u126 Z3216 126)⟩⟩,⟨⟨(R Z481 u12 12),(R (R (R Z4948 u12 12) u76 76) u86 86),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1606,Z5543,Z1606,Z1606⟩,⟨(R Z2476 u40 40),(R Z6746 u68 68),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3359,Z7789,Z3359,Z3359⟩⟩,⟨⟨Z717,(R (R Z5023 u12 12) u76 76),Z717,Z717⟩,⟨Z1873,Z5750,Z1873,Z1873⟩,⟨(R u113 Z2733 113),Z6982,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3633⟩,⟨⟨(R (R Z1074 u81 81) u86 86),Z5139,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2121,Z6062,Z2121,Z2121⟩,⟨(R Z2987 u62 62),(R (R (R Z7155 u40 40) u104 104) u116 116),(R Z2987 u62 62),(R Z2987 u62 62)⟩,Z3817⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30876 ok30876)
