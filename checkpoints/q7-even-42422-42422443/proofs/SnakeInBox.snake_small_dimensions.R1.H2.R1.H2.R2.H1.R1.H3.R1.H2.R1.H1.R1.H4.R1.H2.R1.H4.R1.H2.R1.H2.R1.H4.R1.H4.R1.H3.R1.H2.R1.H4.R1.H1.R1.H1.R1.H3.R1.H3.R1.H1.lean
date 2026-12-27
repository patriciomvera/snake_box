import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s37626 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375389) (lf 107764085456946) (lf 57349)) (node (lf 1319067) (lf 1135006070465912884) (lf 1319067) (lf 1319067)) (node (lf 13758931077) (lf 7527172387765978988572) (lf 13758931077) (lf 13758931077)) (node (lf 16577781927) (lf 7453151213295266594824) (lf 16577781927) (lf 16577781927))) (node (node (lf 40133852209159) (lf 3162439) (lf 127557442535506) (lf 40133852209159)) (node (lf 57727112241161) (lf 1080987068958376032) (lf 57727112241161) (lf 57727112241161)) (node (lf 51132458639373) (lf 963875879145439272) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040911055) (lf 9003056017858387312648) (lf 16040911055) (lf 16040911055))) (node (node (lf 5301739535) (lf 3375481) (lf 5301739535) (lf 5301739535)) (node (lf 8929043885775664726162) (lf 7527172381168909221904) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16577650839) (lf 8043681235024925491252) (lf 16577650839) (lf 16577650839)) (node (lf 16577880279) (lf 111060607123476) (lf 16577880279) (lf 16577880279))) (node (node (lf 1677910035) (lf 136352529055768) (lf 1677910035) (lf 1677910035)) (node (lf 35737953542169) (lf 918836583665713176) (lf 35737953542169) (lf 35737953542169)) (node (lf 139103322218653) (lf 7600977402648716738632) (lf 139103322218653) (lf 139103322218653)) (node (lf 974959) (lf 120957285662756) (lf 974959) (lf 974959)))) (node (node (node (lf 1335431) (lf 3326245) (lf 8117477220718175928376) (lf 1335431)) (node (lf 6509830161) (lf 981891933633462330) (lf 6509830161) (lf 6509830161)) (node (lf 8486466157489772093634) (lf 8855419025868775440412) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 108807751456828358694338600) (lf 6567788562548890320904) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 110510650499205) (lf 3457359) (lf 110510650499205) (lf 110510650499205)) (node (lf 837765199679471754) (lf 1008885487810838544) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 61028197523471) (lf 981896874993221672) (lf 61028197523471) (lf 61028197523471)) (node (lf 16846332147) (lf 91268860657676) (lf 16846332147) (lf 16846332147))) (node (node (lf 1187857) (lf 107212047671312) (lf 1187857) (lf 1187857)) (node (lf 101716973740197) (lf 9298275985030361579536) (lf 101716973740197) (lf 101716973740197)) (node (lf 67626072694859) (lf 9150566944242804670516) (lf 67626072694859) (lf 67626072694859)) (node (lf 16712130793) (lf 127553281785876) (lf 16712130793) (lf 16712130793))) (node (node (lf 10330428900450345582600) (lf 1008913529384468508) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 105565532897460) (lf 963882476215304216) (lf 105565532897460) (lf 105565532897460)) (node (lf 942181) (lf 9150666034429723279432) (lf 942181) (lf 942181)) (node (lf 8658034753) (lf 101166210285606) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4630814725) (lf 3162419) (lf 120959835799626) (lf 4630814725)) (node (lf 1466531) (lf 918844288233209928) (lf 1466531) (lf 1466531)) (node (lf 13490512009) (lf 1135002771930857512) (lf 13490512009) (lf 13490512009)) (node (lf 876619) (lf 97865662087176) (lf 876619) (lf 876619))) (node (node (lf 11476787339) (lf 3318163) (lf 11476787339) (lf 11476787339)) (node (lf 1360147563759845390) (lf 864770297587630096) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 14698602707) (lf 1117012562409111592) (lf 14698602707) (lf 14698602707)) (node (lf 13724918087124272316468) (lf 7453367388276404027404) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 3422724115) (lf 810727102260609040) (lf 3422724115) (lf 3422724115)) (node (lf 1499191) (lf 109955994943512) (lf 1499191) (lf 1499191)) (node (lf 1126020867820241098) (lf 7896125297933001785398) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 8389615675) (lf 8560054952304818077732) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698111115) (lf 131954482479144) (lf 14698111115) (lf 14698111115)) (node (lf 1126002723126591642) (lf 1135030259721961496) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1990851) (lf 9150666036628746534988) (lf 1990851) (lf 1990851)) (node (lf 3187075) (lf 127554489745446) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617368583) (lf 3506491) (lf 134153572876356) (lf 2617368583)) (node (lf 88858040197222780681601030) (lf 1135019269370642508) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 129207314784459) (lf 963870381587218472) (lf 129207314784459) (lf 129207314784459)) (node (lf 1024101) (lf 7453376393276635529224) (lf 1024101) (lf 1024101))) (node (node (lf 112709673787531) (lf 3260777) (lf 112709673787531) (lf 112709673787531)) (node (lf 131954281660560) (lf 7600869285471334072336) (lf 131954281660560) (lf 131954281660560)) (node (lf 1613973) (lf 9298077843139431333934) (lf 1613973) (lf 1613973)) (node (lf 139104664461493) (lf 90169885884436) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 29139004497941) (lf 107214061027352) (lf 29139004497941) (lf 29139004497941)) (node (lf 1107986675685277862) (lf 918833285130780696) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 12839492372788972978204) (lf 9298059838636526469184) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 8658067573) (lf 115459727441956) (lf 8658067573) (lf 8658067573))) (node (node (lf 121506840682645) (lf 1116999921649516590) (lf 121506840682645) (lf 121506840682645)) (node (lf 1614019) (lf 7527055294175667142684) (lf 1614019) (lf 1614019)) (node (lf 16443547813) (lf 5460866824533992112136) (lf 16443547813) (lf 16443547813)) (node (lf 3408145) (lf 8117459198623085019178) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 548869) (lf 3490077) (lf 8560235103986494619698) (lf 548869)) (node (lf 1269903) (lf 900827140072210486) (lf 1269903) (lf 1269903)) (node (lf 56630151028807) (lf 9150485866255372320796) (lf 56630151028807) (lf 56630151028807)) (node (lf 66528037642343) (lf 6125057697579801018376) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 40133852209157) (lf 3375433) (lf 40133852209157) (lf 40133852209157)) (node (lf 57728185999369) (lf 1135039060579942512) (lf 57728185999369) (lf 57728185999369)) (node (lf 112713566560397) (lf 1116998268757737512) (lf 112713566560397) (lf 112713566560397)) (node (lf 1974385) (lf 8559955859918876213260) (lf 1974385) (lf 1974385))) (node (node (lf 5301723143) (lf 3506553) (lf 5301723143) (lf 5301723143)) (node (lf 31339638579237) (lf 8265060158517142978576) (lf 31339638579237) (lf 31339638579237)) (node (lf 2040023) (lf 7600977391653600460852) (lf 2040023) (lf 2040023)) (node (lf 16577650871) (lf 127553281785876) (lf 16577650871) (lf 16577650871))) (node (node (lf 12282159251) (lf 878300893853155356) (lf 12282159251) (lf 12282159251)) (node (lf 66524279119897) (lf 918839882200645656) (lf 66524279119897) (lf 66524279119897)) (node (lf 139103053652125) (lf 8855355999663247949896) (lf 139103053652125) (lf 139103053652125)) (node (lf 2105583) (lf 8560235096289913225252) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1597579) (lf 3326247) (lf 134152767569976) (lf 1597579)) (node (lf 15100813469) (lf 1135014320964337722) (lf 15100813469) (lf 15100813469)) (node (lf 8486466157489704943750) (lf 9298167905236374257692) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136905372803301) (lf 7305658325498614562824) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 109960357789828) (lf 3227987) (lf 109960357789828) (lf 109960357789828)) (node (lf 8633913991695749628042) (lf 702640709391581200) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1504262753983447054) (lf 1135019264605519912) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 16846315731) (lf 8560054939110678544396) (lf 16846315731) (lf 16846315731))) (node (node (lf 1224988445433233416) (lf 107214597963811) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 134702322573477) (lf 864776894657298456) (lf 134702322573477) (lf 134702322573477)) (node (lf 12765696388745191374922) (lf 9298167918430513791028) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 16712114409) (lf 91270471270436) (lf 16712114409) (lf 16712114409))) (node (node (lf 6107127827) (lf 107214061027368) (lf 6107127827) (lf 6107127827)) (node (lf 136352328261812) (lf 1117004865827602456) (lf 136352328261812) (lf 136352328261812)) (node (lf 106994141370981130044981282) (lf 8855365009061525962828) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050873) (lf 115459861659686) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13221568645) (lf 3424565) (lf 1998964) (lf 13221568645)) (node (lf 6778429477) (lf 1008916280780783688) (lf 6778429477) (lf 6778429477)) (node (lf 128106595131529) (lf 900818886352863272) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943787) (lf 7305739390291907379208) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624500363) (lf 3473761) (lf 13624500363) (lf 13624500363)) (node (lf 11745419407) (lf 963849490866176016) (lf 11745419407) (lf 11745419407)) (node (lf 1810643) (lf 1135030259721961512) (lf 1810643) (lf 1810643)) (node (lf 16712114419) (lf 108861046964236) (lf 16712114419) (lf 16712114419))) (node (node (lf 10134659219) (lf 878307490117713936) (lf 10134659219) (lf 10134659219)) (node (lf 11437512781245968597014) (lf 123151745089560) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1126020317460381850) (lf 9150666024534118629430) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 16980599027) (lf 7231952429390097743908) (lf 16980599027) (lf 16980599027))) (node (node (lf 51129237069845) (lf 138551552344104) (lf 51129237069845) (lf 51129237069845)) (node (lf 1441222253865271328) (lf 810733698323644444) (lf 1441222253865271328) (lf 1441222253865271328)) (node (lf 7852597349) (lf 9150666037728258162766) (lf 7852597349) (lf 7852597349)) (node (lf 3285391) (lf 97867943788586) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10134560903) (lf 3408193) (lf 8117477228414757322822) (lf 10134560903)) (node (lf 100617059360903) (lf 1080977173353726030) (lf 100617059360903) (lf 100617059360903)) (node (lf 8043708269824413548682) (lf 1135007169977434152) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584211023) (lf 9002902895471056437256) (lf 7584211023) (lf 7584211023))) (node (node (lf 112710479126669) (lf 3211631) (lf 112710479126669) (lf 112710479126669)) (node (lf 30240126951443) (lf 9150395787665754980368) (lf 30240126951443) (lf 30240126951443)) (node (lf 16443482261) (lf 7084369478396991160372) (lf 16443482261) (lf 16443482261)) (node (lf 2023543) (lf 8117306064141126238228) (lf 2023543) (lf 2023543))) (node (node (lf 10182836929063844724740) (lf 107215269134360) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1515577) (lf 1080962874132037656) (lf 1515577) (lf 1515577)) (node (lf 123709890977949) (lf 9150503900445091135552) (lf 123709890977949) (lf 123709890977949)) (node (lf 141304224719069) (lf 7305793448880598712356) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8117288054694580748428) (lf 900827139937992756) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1613893) (lf 8043591149838238384156) (lf 1613893) (lf 1613893)) (node (lf 7449944167) (lf 6789032397843495747592) (lf 7449944167) (lf 7449944167)) (node (lf 3522833) (lf 127554758180906) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440927) (lf 120958627840056) (lf 77978150488493595035746308)) (node (lf 2214830105) (lf 981891933365026870) (lf 2214830105) (lf 2214830105)) (node (lf 56630687948871) (lf 8043699236229295472668) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500738633) (lf 7231862342004387381256) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 40134926082057) (lf 3244363) (lf 40134926082057) (lf 40134926082057)) (node (lf 10920940896786378424328) (lf 810727101253746704) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 990904631520952460) (lf 963880277192015912) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17248952553) (lf 7305649320498383061004) (lf 17248952553) (lf 17248952553))) (node (node (lf 11745239183) (lf 3391869) (lf 11745239183) (lf 11745239183)) (node (lf 64324987412517) (lf 9298086833846011674640) (lf 64324987412517) (lf 64324987412517)) (node (lf 1843401) (lf 8855355988668131672116) (lf 1843401) (lf 1843401)) (node (lf 13872528070710259515496) (lf 7748515297854340235284) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14429905047) (lf 900827138327379996) (lf 14429905047) (lf 14429905047)) (node (lf 66524279021593) (lf 1135012667535654936) (lf 66524279021593) (lf 66524279021593)) (node (lf 193520556802080) (lf 9150512912042392404040) (lf 193520556802080) (lf 193520556802080)) (node (lf 140754267586798) (lf 6789167522324991524902) (lf 140754267586798) (lf 140754267586798)))) (node (node (node (lf 872488965) (lf 3522857) (lf 120959433146436) (lf 872488965)) (node (lf 1008911880453062800) (lf 918841539252813888) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 57729259986953) (lf 810743593928343592) (lf 57729259986953) (lf 57729259986953)) (node (lf 9150666052579048063176) (lf 9002758780282980319240) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 2885787659) (lf 3424599) (lf 2885787659) (lf 2885787659)) (node (lf 303117) (lf 7526974222785304559632) (lf 303117) (lf 303117)) (node (lf 130855776895118) (lf 1135020364117164072) (lf 130855776895118) (lf 130855776895118)) (node (lf 2007157) (lf 101164465455116) (lf 2007157) (lf 2007157))) (node (node (lf 9731956877) (lf 119859854393379) (lf 9731956877) (lf 9731956877)) (node (lf 134702591025301) (lf 1008892084880637976) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510733439179) (lf 7379562420672666271798) (lf 121510733439179) (lf 121510733439179)) (node (lf 141303956185273) (lf 8117315080136474017828) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 85232590957988797898440714) (lf 107215269134376) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 102816351084699) (lf 1135020364117164056) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876163) (lf 9150548943038434689100) (lf 1876163) (lf 1876163)) (node (lf 17249018097) (lf 7305793449980110340134) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 11074183301) (lf 3522871) (lf 134155988795496) (lf 11074183301)) (node (lf 125356406513826) (lf 1117002671837872200) (lf 125356406513826) (lf 125356406513826)) (node (lf 50033081294923) (lf 981883680853491752) (lf 50033081294923) (lf 50033081294923)) (node (lf 1126030764498567338) (lf 1114120) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 15944059559941) (lf 3162467) (lf 15944059559941) (lf 15944059559941)) (node (lf 1071952929991475342) (lf 1116971880478474256) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14832787653) (lf 7379508373079091216430) (lf 14832787653) (lf 14832787653)) (node (lf 16443662517) (lf 8117477196528920117260) (lf 16443662517) (lf 16443662517))) (node (node (lf 14161207443) (lf 963877532305375248) (lf 14161207443) (lf 14161207443)) (node (lf 101717107859607) (lf 810743593928343576) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555816989) (lf 8043699252721969889338) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846315739) (lf 7748461263454904713252) (lf 16846315739) (lf 16846315739))) (node (node (lf 10478164982626875818004) (lf 878307492130979886) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 17248559289) (lf 918820090991149084) (lf 17248559289) (lf 17248559289)) (node (lf 827461) (lf 8855446081551400173658) (lf 827461) (lf 827461)) (node (lf 3350935) (lf 107763548586026) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355835527) (lf 3522881) (lf 127556637229126) (lf 13355835527)) (node (lf 1035927981531652258) (lf 1008923977362178134) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1679437) (lf 981886979388424232) (lf 1679437) (lf 1679437)) (node (lf 7449731119) (lf 115457848393736) (lf 7449731119) (lf 7449731119))) (node (node (lf 918813498284261508) (lf 3457393) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 92487031319406406267060242) (lf 9297978747454954586128) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 65426781003847) (lf 9150422829054728552500) (lf 65426781003847) (lf 65426781003847)) (node (lf 8121147447) (lf 93468420816916) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537312403) (lf 113262784528408) (lf 10537312403) (lf 10537312403)) (node (lf 66524279136309) (lf 900819985864507416) (lf 66524279136309) (lf 66524279136309)) (node (lf 139103053766861) (lf 9298122889031309770816) (lf 139103053766861) (lf 139103053766861)) (node (lf 140754468946140) (lf 9002893903664964468772) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 990879889489035404) (lf 981891933230809140) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 97926681079912863791333380) (lf 9297969746852769595420) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6912794663) (lf 76974940848136) (lf 6912794663) (lf 6912794663)) (node (lf 3326229) (lf 9003056036550084984874) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1335429) (lf 3195173) (lf 107764488110136) (lf 1335429)) (node (lf 2214797329) (lf 1135014320695902262) (lf 2214797329) (lf 2214797329)) (node (lf 127007486189767) (lf 9298077833243826683932) (lf 127007486189767) (lf 127007486189767)) (node (lf 62129453998121) (lf 8117306057544056471560) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 79791760605869319544422404) (lf 3391821) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7181033515) (lf 900799095143333904) (lf 7181033515) (lf 7181033515)) (node (lf 120960037978252) (lf 1117002666804314152) (lf 120960037978252) (lf 120960037978252)) (node (lf 7986896979) (lf 6272640659568023879692) (lf 7986896979) (lf 7986896979))) (node (node (lf 11745222791) (lf 3408255) (lf 11745222791) (lf 11745222791)) (node (lf 64325255864341) (lf 8855446040869469945872) (lf 64325255864341) (lf 64325255864341)) (node (lf 136354475983048) (lf 9150512901047276126260) (lf 136354475983048) (lf 136354475983048)) (node (lf 13872528070710259417144) (lf 111060607123476) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10330320810210796666888) (lf 918841536836894748) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 106115288719541) (lf 1080973869248479256) (lf 106115288719541) (lf 106115288719541)) (node (lf 17248821469) (lf 9298140907827865796680) (lf 17248821469) (lf 17248821469)) (node (lf 8658067553) (lf 97867675353126) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1409392645) (lf 3440943) (lf 115462009143366) (lf 1409392645)) (node (lf 417827) (lf 1008913531800387648) (lf 417827) (lf 417827)) (node (lf 13490512069) (lf 963865983540641832) (lf 13490512069) (lf 13490512069)) (node (lf 1117024664621465800) (lf 93467615510536) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 9597722763) (lf 3391835) (lf 9597722763) (lf 9597722763)) (node (lf 61026049777679) (lf 9297861653864642740240) (lf 61026049777679) (lf 61026049777679)) (node (lf 63228026216531) (lf 1117010363385823272) (lf 63228026216531) (lf 63228026216531)) (node (lf 68727597867061) (lf 120955675049996) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10805715081) (lf 878287698908119056) (lf 10805715081) (lf 10805715081)) (node (lf 1098979476296319124) (lf 95660598951960) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 138003407855819) (lf 9298023804341949300790) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056315) (lf 7305676355290286866468) (lf 2056315) (lf 2056315))) (node (node (lf 14698127515) (lf 117660831105064) (lf 14698127515) (lf 14698127515)) (node (lf 102816283967642) (lf 1080983764853276696) (lf 102816283967642) (lf 102816283967642)) (node (lf 1892547) (lf 9298140910026889052236) (lf 1892547) (lf 1892547)) (node (lf 17248952513) (lf 8560172046994641551398) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1105927) (lf 3359035) (lf 111063828348996) (lf 1105927)) (node (lf 1368103) (lf 981896882039767116) (lf 1368103) (lf 1368103)) (node (lf 99740291233316286277107722) (lf 1135006070465789992) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 925797) (lf 7305793433487435923464) (lf 925797) (lf 925797))) (node (node (lf 5167521805) (lf 3309923) (lf 5167521805) (lf 5167521805)) (node (lf 16174817425) (lf 9297942718657935556624) (lf 16174817425) (lf 16174817425)) (node (lf 1810629) (lf 7527172397661583638574) (lf 1810629) (lf 1810629)) (node (lf 16712114405) (lf 134149814779916) (lf 16712114405) (lf 16712114405))) (node (node (lf 7748434236364146507923) (lf 1116999919636250640) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968418983) (lf 1135002771930857496) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057741) (lf 9298276008120105762874) (lf 68725987057741) (lf 68725987057741)) (node (lf 16846119099) (lf 107763145932836) (lf 16846119099) (lf 16846119099))) (node (node (lf 86322065875085) (lf 963877534318641198) (lf 86322065875085) (lf 86322065875085)) (node (lf 565315) (lf 1008892084880736284) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 9150666047623862812768) (lf 6778560549) (lf 6778560549)) (node (lf 3293449) (lf 134151828045866) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7305658333200028598407) (lf 3227973) (lf 120959835799626) (lf 7305658333200028598407)) (node (lf 22542605918217) (lf 1008926176385433690) (lf 22542605918217) (lf 22542605918217)) (node (lf 6241755211) (lf 1135009369000722472) (lf 6241755211) (lf 6241755211)) (node (lf 16175194319) (lf 8117513223126915891208) (lf 16175194319) (lf 16175194319))) (node (node (lf 1171471) (lf 3178869) (lf 1171471) (lf 1171471)) (node (lf 102816485367955) (lf 7527136352371890192400) (lf 102816485367955) (lf 102816485367955)) (node (lf 1540295949585793046) (lf 9150449850652492824628) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 16712130803) (lf 101165002326036) (lf 16712130803) (lf 16712130803))) (node (node (lf 12147990677) (lf 123158389325848) (lf 12147990677) (lf 12147990677)) (node (lf 31339772715033) (lf 1080963973643681816) (lf 31339772715033) (lf 31339772715033)) (node (lf 16980386013) (lf 9298167925027583557696) (lf 16980386013) (lf 16980386013)) (node (lf 1056887) (lf 111061680865316) (lf 1056887) (lf 1056887))) (node (node (lf 221207) (lf 1116991674574110772) (lf 221207) (lf 221207)) (node (lf 112713432342661) (lf 7379562406379015110684) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638257831) (lf 6272559592575707807752) (lf 15638257831) (lf 15638257831)) (node (lf 3473689) (lf 120958225186866) (lf 3473689) (lf 3473689)))))) (node (node (node (node (node (lf 90117) (lf 3391773) (lf 120958225186866) (lf 90117)) (node (lf 1319063) (lf 1135014320561684532) (lf 1319063) (lf 1319063)) (node (lf 8412634141899923931268) (lf 8043681221830785957916) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15503777959) (lf 81372987424776) (lf 15503777959) (lf 15503777959))) (node (node (lf 13745036271621) (lf 3260743) (lf 127558113624156) (lf 13745036271621)) (node (lf 31338833158153) (lf 1117015865977405536) (lf 31338833158153) (lf 31338833158153)) (node (lf 5167947789) (lf 981890277923356712) (lf 5167947789) (lf 5167947789)) (node (lf 16040911023) (lf 6124985642184786214924) (lf 16040911023) (lf 16040911023))) (node (node (lf 3154239499) (lf 3424633) (lf 3154239499) (lf 3154239499)) (node (lf 8929061900174174208146) (lf 8855337954478412857360) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1108003719927611542) (lf 8265042163909842763828) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16577880247) (lf 1212436) (lf 16577880247) (lf 16577880247))) (node (node (lf 3691192343) (lf 138551552344088) (lf 3691192343) (lf 3691192343)) (node (lf 66524816023605) (lf 1080966172666970136) (lf 66524816023605) (lf 66524816023605)) (node (lf 16980353229) (lf 7896125307828606435400) (lf 16980353229) (lf 16980353229)) (node (lf 1720445434587955310) (lf 127554355527716) (lf 1720445434587955310) (lf 1720445434587955310)))) (node (node (node (lf 1597575) (lf 3162407) (lf 115461069619256) (lf 1597575)) (node (lf 6510092321) (lf 1008913531397734458) (lf 6510092321) (lf 6510092321)) (node (lf 7896134315035445444742) (lf 9298140883638609985564) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136905372803303) (lf 6789149491433807593480) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 79174032212100) (lf 3490127) (lf 79174032212100) (lf 79174032212100)) (node (lf 1053944579064422562) (lf 1080943082922508304) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1504262753983479878) (lf 1008918473160097832) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 16443662515) (lf 8560036924712169029644) (lf 16443662515) (lf 16443662515))) (node (node (lf 9346855575561) (lf 13086515224) (lf 9346855575561) (lf 9346855575561)) (node (lf 101716973740181) (lf 85764591550488) (lf 101716973740181) (lf 101716973740181)) (node (lf 50033349713947) (lf 9298140896832749518900) (lf 50033349713947) (lf 50033349713947)) (node (lf 136905775456441) (lf 134150351650836) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1269787) (lf 1080971123422527516) (lf 1269787) (lf 1269787)) (node (lf 1116998273120780468) (lf 981896874993221656) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 876647) (lf 9298239987019668127816) (lf 876647) (lf 876647)) (node (lf 8657969249) (lf 8560118003799113007142) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 9463472261) (lf 3277107) (lf 1720402) (lf 9463472261)) (node (lf 1351717) (lf 927851487487967304) (lf 1351717) (lf 1351717)) (node (lf 128106595147913) (lf 819754091852234792) (lf 128106595147913) (lf 128106595147913)) (node (lf 876587) (lf 7748434226463977652232) (lf 876587) (lf 876587))) (node (node (lf 13624270987) (lf 3375457) (lf 13624270987) (lf 13624270987)) (node (lf 11745452199) (lf 900799095143464976) (lf 11745452199) (lf 11745452199)) (node (lf 16309248211) (lf 1135026961187029032) (lf 16309248211) (lf 16309248211)) (node (lf 13724936101522781798452) (lf 107761535320076) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 5570207763) (lf 878300893047848976) (lf 5570207763) (lf 5570207763)) (node (lf 31339772796967) (lf 112155286634520) (lf 31339772796967) (lf 31339772796967)) (node (lf 990912328639266970) (lf 8855355989767643299894) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 8255332443) (lf 97867541135396) (lf 8255332443) (lf 8255332443))) (node (node (lf 14698373275) (lf 136350381572136) (lf 14698373275) (lf 14698373275)) (node (lf 1581121) (lf 1117024657037197336) (lf 1581121) (lf 1581121)) (node (lf 8929278100447367282850) (lf 9298239989218691383372) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195139) (lf 134151559610406) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4764852231) (lf 3522875) (lf 8560280149878373056580) (lf 4764852231)) (node (lf 88859811084653856798556166) (lf 963883583041880142) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120410282221707) (lf 1008906378532012072) (lf 120410282221707) (lf 120410282221707)) (node (lf 1024077) (lf 108860778528776) (lf 1024077) (lf 1024077))) (node (node (lf 112710479093899) (lf 3309929) (lf 112710479093899) (lf 112710479093899)) (node (lf 16107700368) (lf 7896017190651223769104) (lf 16107700368) (lf 16107700368)) (node (lf 2007189) (lf 9298140893534214635566) (lf 2007189) (lf 2007189)) (node (lf 16980549813) (lf 7453223277486374420500) (lf 16980549813) (lf 16980549813))) (node (node (lf 29138736029701) (lf 107214463729688) (lf 29138736029701) (lf 29138736029701)) (node (lf 1107986675685277846) (lf 927840484519739416) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 15101305051) (lf 7600977398250670227520) (lf 15101305051) (lf 15101305051)) (node (lf 8389566557) (lf 120957285662756) (lf 8389566557) (lf 8389566557))) (node (node (lf 121506840682637) (lf 1135014320159031342) (lf 121506840682637) (lf 121506840682637)) (node (lf 1630403) (lf 9297942725255005323292) (lf 1630403) (lf 1630403)) (node (lf 15369543845) (lf 6051162634893771505672) (lf 15369543845) (lf 15369543845)) (node (lf 3440913) (lf 111062083518506) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 155655) (lf 3522845) (lf 9002956961756329164850) (lf 155655)) (node (lf 1237135) (lf 918841538581725238) (lf 1237135) (lf 1237135)) (node (lf 43435608825863) (lf 9298059818845317169180) (lf 43435608825863) (lf 43435608825863)) (node (lf 66527500755017) (lf 6272631650169745866760) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 22541666230281) (lf 3424585) (lf 22541666230281) (lf 22541666230281)) (node (lf 10920724715757726105608) (lf 1135043458626453624) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 121509793849485) (lf 1135012667535654952) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584211049) (lf 6125057699778824273932) (lf 7584211049) (lf 7584211049))) (node (node (lf 5301985295) (lf 3539321) (lf 5301985295) (lf 5301985295)) (node (lf 31339638579221) (lf 8855355968876922372112) (lf 31339638579221) (lf 31339638579221)) (node (lf 15101255881) (lf 7896125296833490157620) (lf 15101255881) (lf 15101255881)) (node (lf 9150697582724241866934) (lf 134150351650836) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429642899) (lf 878301993364799516) (lf 14429642899) (lf 14429642899)) (node (lf 35737953443865) (lf 1008911876090232856) (lf 35737953443865) (lf 35737953443865)) (node (lf 9298167940976811278492) (lf 9150503904843137646664) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 2056439) (lf 8560280132286187012132) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1597587) (lf 3375401) (lf 108864805060676) (lf 1597587)) (node (lf 12953329809) (lf 900827140743299136) (lf 12953329809) (lf 12953329809)) (node (lf 1646665) (lf 9150666010240467468316) (lf 1646665) (lf 1646665)) (node (lf 132506789388489) (lf 91268592222216) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 109960827576454) (lf 3277139) (lf 109960827576454) (lf 109960827576454)) (node (lf 2885984269) (lf 6641530507245635469328) (lf 2885984269) (lf 2885984269)) (node (lf 131405532717255) (lf 1008919572671741992) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846315699) (lf 97865930522636) (lf 16846315699) (lf 16846315699))) (node (node (lf 1224996691971784716) (lf 112163272884259) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 134702322573461) (lf 900805692213133336) (lf 134702322573461) (lf 134702322573461)) (node (lf 12765561280206010400794) (lf 9150666023434607001652) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 136905641238713) (lf 7231871364596804927524) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 3959644171) (lf 107214463729704) (lf 3959644171) (lf 3959644171)) (node (lf 1531963) (lf 1135019264605519896) (lf 1531963) (lf 1531963)) (node (lf 1892581) (lf 9150512914241415659596) (lf 1892581) (lf 1892581)) (node (lf 17249050865) (lf 120957419880486) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 10000375941) (lf 3359031) (lf 120960372670546) (lf 10000375941)) (node (lf 88255274414891845003001860) (lf 1080973869248479267) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15638012041) (lf 918833285130780712) (lf 15638012041) (lf 15638012041)) (node (lf 16846250187) (lf 101164197019656) (lf 16846250187) (lf 16846250187))) (node (node (lf 7453250302387237781643) (lf 3490145) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16040452263) (lf 981863889644093456) (lf 16040452263) (lf 16040452263)) (node (lf 1728709) (lf 1117024657037197352) (lf 1728709) (lf 1728709)) (node (lf 136905641320629) (lf 8117459182130410602508) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10403094675) (lf 900827137522073616) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957927) (lf 131948911853592) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810525) (lf 9298276005921082507318) (lf 1810525) (lf 1810525)) (node (lf 16980599019) (lf 7305739405685070168100) (lf 16980599019) (lf 16980599019))) (node (node (lf 51129237020685) (lf 878300895061114926) (lf 51129237020685) (lf 51129237020685)) (node (lf 175930450911264) (lf 819740897712603164) (lf 175930450911264) (lf 175930450911264)) (node (lf 7047258181) (lf 9298239990318203011150) (lf 7047258181) (lf 7047258181)) (node (lf 3293443) (lf 101166478721066) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208302727) (lf 3440961) (lf 8560199086184591867974) (lf 11208302727)) (node (lf 127005875364007) (lf 1117005970372755534) (lf 127005875364007) (lf 127005875364007)) (node (lf 8634004080183119200394) (lf 900822184887795752) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584210991) (lf 111059801817096) (lf 7584210991) (lf 7584210991))) (node (node (lf 112710479093893) (lf 3285391) (lf 112710479093893) (lf 112710479093893)) (node (lf 63225610018867) (lf 9297969740255699828752) (lf 63225610018867) (lf 63225610018867)) (node (lf 16443285653) (lf 7379517383576880857140) (lf 16443285653) (lf 16443285653)) (node (lf 8121147507) (lf 91269397528596) (lf 8121147507) (lf 8121147507))) (node (node (lf 10182836931262867980292) (lf 109964249595928) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 35737953558581) (lf 1116991671687872536) (lf 35737953558581) (lf 35737953558581)) (node (lf 14832853197) (lf 9298077853035035983936) (lf 14832853197) (lf 14832853197)) (node (lf 1153060609606975708) (lf 7453367401470543560740) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 990879889489084564) (lf 918841538447507508) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 55530505183301) (lf 8264952078723155656732) (lf 55530505183301) (lf 55530505183301)) (node (lf 7047274567) (lf 76974940848136) (lf 7047274567) (lf 7047274567)) (node (lf 3178773) (lf 134151828045866) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1106053) (lf 3490079) (lf 127555697705016) (lf 1106053)) (node (lf 2214830097) (lf 1008913531129298998) (lf 2214830097) (lf 2214830097)) (node (lf 98531217785703672605851654) (lf 8265060165114212745244) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500738601) (lf 7305649318299359805448) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 79790579942186610048679940) (lf 3260747) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1400875) (lf 819734300642705424) (lf 1400875) (lf 1400875)) (node (lf 112713499443340) (lf 981894675969933352) (lf 112713499443340) (lf 112713499443340)) (node (lf 140753663541480) (lf 7453223273088327909388) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 13892722831) (lf 3416479) (lf 13892722831) (lf 13892722831)) (node (lf 64324987412501) (lf 8265105194513416765456) (lf 64324987412501) (lf 64324987412501)) (node (lf 2040033) (lf 9150503893848021368884) (lf 2040033) (lf 2040033)) (node (lf 113643749955258445950943288) (lf 8117450179329202356244) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 963870385950048390) (lf 918820090991108124) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 94298575369917379513745432) (lf 918844280247222296) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1585337444088905760) (lf 8855401035659521736776) (lf 1585337444088905760) (lf 1585337444088905760)) (node (lf 2105473) (lf 93469628776486) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1409359877) (lf 3391789) (lf 127556503011396) (lf 1409359877)) (node (lf 303139) (lf 927848738507571264) (lf 303139) (lf 303139)) (node (lf 57729259970569) (lf 900815587817930792) (lf 57729259970569) (lf 57729259970569)) (node (lf 1117024664621465828) (lf 6789167505832317108232) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 5033271307) (lf 3473751) (lf 5033271307) (lf 5033271307)) (node (lf 164929563033612) (lf 8264843985735028801552) (lf 164929563033612) (lf 164929563033612)) (node (lf 130855776862350) (lf 981902372551442472) (lf 130855776862350) (lf 130855776862350)) (node (lf 68727597867123) (lf 107761535320076) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9731956873) (lf 136352529055779) (lf 9731956873) (lf 9731956873)) (node (lf 134702322458773) (lf 1080949679992307736) (lf 134702322458773) (lf 134702322458773)) (node (lf 138003542139083) (lf 7527136373262611120182) (lf 138003542139083) (lf 138003542139083)) (node (lf 17249018041) (lf 8560036937906308562980) (lf 17249018041) (lf 17249018041))) (node (node (lf 10537361555) (lf 109964249595944) (lf 10537361555) (lf 10537361555)) (node (lf 138001260109995) (lf 1008923970718318616) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876131) (lf 9298122895628379537484) (lf 1876131) (lf 1876131)) (node (lf 17249018081) (lf 7453367402570055188518) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13221666949) (lf 3178809) (lf 7453376426261984362564) (lf 13221666949)) (node (lf 125355399856260) (lf 1135017070347386952) (lf 125355399856260) (lf 125355399856260)) (node (lf 58829979623499) (lf 1008905279020367912) (lf 58829979623499) (lf 58829979623499)) (node (lf 925803) (lf 120955406614536) (lf 925803) (lf 925803))) (node (node (lf 1140957189) (lf 3195235) (lf 1140957189) (lf 1140957189)) (node (lf 12953444497) (lf 1134986279256391696) (lf 12953444497) (lf 12953444497)) (node (lf 16443400389) (lf 9150395804158429397038) (lf 16443400389) (lf 16443400389)) (node (lf 139104933028069) (lf 115458116829196) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12013756563) (lf 981891930814890000) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669479) (lf 900815587817930776) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718605901) (lf 9298077849736501100602) (lf 68725718605901) (lf 68725718605901)) (node (lf 16846315707) (lf 8117396144929766834212) (lf 16846315707) (lf 16846315707))) (node (node (lf 10478164982626875817996) (lf 900827139535339566) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 17248559265) (lf 927827290380107804) (lf 17248559265) (lf 17248559265)) (node (lf 827429) (lf 9298167939321234718810) (lf 827429) (lf 827429)) (node (lf 3178761) (lf 1392682) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208417415) (lf 3547567) (lf 134153707094086) (lf 11208417415)) (node (lf 1035923583015338118) (lf 1080981571400237142) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 51132458688581) (lf 1008908577555300392) (lf 51132458688581) (lf 51132458688581)) (node (lf 110620845065368920025317422) (lf 120955406614536) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 918820095555379338) (lf 3482023) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 102816619602099) (lf 8264979093723850162192) (lf 102816619602099) (lf 102816619602099)) (node (lf 47834326425623) (lf 9297996781644673400884) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986896983) (lf 8117333085738890510356) (lf 7986896983) (lf 7986896983))) (node (node (lf 12147925139) (lf 117658683621400) (lf 12147925139) (lf 12147925139)) (node (lf 35737953558569) (lf 918834384642424856) (lf 35737953558569) (lf 35737953558569)) (node (lf 121510733389981) (lf 9298140903429819285568) (lf 121510733389981) (lf 121510733389981)) (node (lf 139105000128732) (lf 108862657576996) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 270363) (lf 1008913530995081268) (lf 270363) (lf 270363)) (node (lf 11953940559313576148996) (lf 7527091322972686172188) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040927463) (lf 8117197971152999383048) (lf 16040927463) (lf 16040927463)) (node (lf 3375385) (lf 101167015591986) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1597573) (lf 3227941) (lf 108863999754296) (lf 1597573)) (node (lf 4362346521) (lf 878307492936286266) (lf 4362346521) (lf 4362346521)) (node (lf 113812943986823) (lf 9298086840443081441308) (lf 113812943986823) (lf 113812943986823)) (node (lf 66527500509225) (lf 8560027915313891016712) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 79791760605869320014209030) (lf 3359055) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 102816082649227) (lf 918813493921251344) (lf 102816082649227) (lf 102816082649227)) (node (lf 1695823) (lf 1135017065582231592) (lf 1695823) (lf 1695823)) (node (lf 8255332435) (lf 6567788564747913576460) (lf 8255332435) (lf 8255332435))) (node (node (lf 13892706439) (lf 3441023) (lf 13892706439) (lf 13892706439)) (node (lf 64324987297813) (lf 9150593946049359642640) (lf 64324987297813) (lf 64324987297813)) (node (lf 1794139) (lf 9298086853637220974644) (lf 1794139) (lf 1794139)) (node (lf 13872528070710125199416) (lf 8117477200926966628372) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10330428900450345598996) (lf 927848736091652124) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 136901614297269) (lf 1117002666804314136) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101304993) (lf 8855446071655795523656) (lf 15101304993) (lf 15101304993)) (node (lf 8658067521) (lf 101166210285606) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 4630618117) (lf 3457327) (lf 120959567364166) (lf 4630618117)) (node (lf 1351843) (lf 1080971125838446656) (lf 1351843) (lf 1351843)) (node (lf 128106595147973) (lf 1008901980485435432) (lf 128106595147973) (lf 128106595147973)) (node (lf 1117024664621449416) (lf 8117333079141820743688) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 10403029131) (lf 3473755) (lf 10403029131) (lf 10403029131)) (node (lf 1360112928808026126) (lf 810727101253877776) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 50033618214931) (lf 1135024762163740712) (lf 50033618214931) (lf 50033618214931)) (node (lf 66528306044981) (lf 127552744914956) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 720655664502898824) (lf 107212047712272) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 9002839869819446395028) (lf 98959536488472) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 120410684874907) (lf 7527172402059630149686) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615731) (lf 7453250307880231714852) (lf 8389615731) (lf 8389615731))) (node (node (lf 12550627475) (lf 119859854393384) (lf 12550627475) (lf 12550627475)) (node (lf 137451504287914) (lf 1135026961187029016) (lf 137451504287914) (lf 137451504287914)) (node (lf 1892515) (lf 8855446073854818779212) (lf 1892515) (lf 1892515)) (node (lf 17248821441) (lf 108862791794726) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1006706695) (lf 3391803) (lf 8117477227315245695044) (lf 1006706695)) (node (lf 30239724216359) (lf 1008918479804039244) (lf 30239724216359) (lf 30239724216359)) (node (lf 120410416455883) (lf 864791188308672552) (lf 120410416455883) (lf 120410416455883)) (node (lf 8389533773) (lf 107761266884616) (lf 8389533773) (lf 8389533773))) (node (node (lf 5167620109) (lf 3342691) (lf 5167620109) (lf 5167620109)) (node (lf 12886327440) (lf 6862999522521609830416) (lf 12886327440) (lf 12886327440)) (node (lf 2007261) (lf 8855337970971087274030) (lf 2007261) (lf 2007261)) (node (lf 136905641205941) (lf 8560280119092047478796) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1220629) (lf 1135014318145765392) (lf 1220629) (lf 1220629)) (node (lf 135801968418967) (lf 819754091852234776) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332555702301) (lf 7527172407557188288576) (lf 53332555702301) (lf 53332555702301)) (node (lf 9298289549712696230074) (lf 108862657576996) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 121506572230805) (lf 981891932828155950) (lf 121506572230805) (lf 121506572230805)) (node (lf 581699) (lf 1080949679992406044) (lf 581699) (lf 581699)) (node (lf 16443580645) (lf 9298240000213807661152) (lf 16443580645) (lf 16443580645)) (node (lf 3326217) (lf 7453367404769078444074) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1122313) (lf 3260741) (lf 127556905664586) (lf 1122313)) (node (lf 57727112241189) (lf 1080983770423492698) (lf 57727112241189) (lf 57727112241189)) (node (lf 51132458688525) (lf 900825483422728232) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175194287) (lf 8560235080896750436360) (lf 16175194287) (lf 16175194287))) (node (node (lf 1140973579) (lf 3277173) (lf 1140973579) (lf 1140973579)) (node (lf 133603213615283) (lf 8265006115321614434320) (lf 133603213615283) (lf 133603213615283)) (node (lf 14430134471) (lf 9298023803242437673012) (lf 14430134471) (lf 14430134471)) (node (lf 16712130791) (lf 101165002326036) (lf 16712130791) (lf 16712130791))) (node (node (lf 12147925125) (lf 131948911812632) (lf 12147925125) (lf 12147925125)) (node (lf 66524279136297) (lf 1116992771199516696) (lf 66524279136297) (lf 66524279136297)) (node (lf 15101304989) (lf 9150666030031676768320) (lf 15101304989) (lf 15101304989)) (node (lf 1056879) (lf 8117477209723059650596) (lf 1056879) (lf 1056879))) (node (node (lf 221199) (lf 1116991671687995444) (lf 221199) (lf 221199)) (node (lf 15369576645) (lf 7527136358968959959068) (lf 15369576645) (lf 15369576645)) (node (lf 16040911047) (lf 6789068426640514777096) (lf 16040911047) (lf 16040911047)) (node (lf 3490073) (lf 127555295051826) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 155653) (lf 3440925) (lf 127555295051826) (lf 155653)) (node (lf 1319055) (lf 878304194132918326) (lf 1319055) (lf 1319055)) (node (lf 1630279) (lf 8265042150715703230492) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 8117233999950018412552) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 22541129293829) (lf 3293511) (lf 134155183489116) (lf 22541129293829)) (node (lf 57728185999397) (lf 1135030264486920288) (lf 57728185999397) (lf 57728185999397)) (node (lf 6241755149) (lf 1008911876090232872) (lf 6241755149) (lf 6241755149)) (node (lf 16040714415) (lf 81373255860236) (lf 16040714415) (lf 16040714415))) (node (node (lf 5301723147) (lf 3449251) (lf 5301723147) (lf 5301723147)) (node (lf 8929061901273685835922) (lf 9150485859658302554128) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1843415) (lf 8855337974269622157364) (lf 1843415) (lf 1843415)) (node (lf 16577781975) (lf 115458653700116) (lf 16577781975) (lf 16577781975))) (node (node (lf 5838675991) (lf 107212853018652) (lf 5838675991) (lf 5838675991)) (node (lf 31339638497305) (lf 1135009369000722456) (lf 31339638497305) (lf 31339638497305)) (node (lf 14832738461) (lf 8043699260418551283784) (lf 14832738461) (lf 14832738461)) (node (lf 2105595) (lf 134151425392676) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1204363) (lf 3211559) (lf 120958627840056) (lf 1204363)) (node (lf 10805813393) (lf 1080971125435793466) (lf 10805813393) (lf 10805813393)) (node (lf 8486430125394151096454) (lf 8855446047466539712540) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506789404873) (lf 91268592222216) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 900799099506311300) (lf 3539279) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1053937981793255562) (lf 1116971880478343184) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1504245711217672206) (lf 1080976068271767592) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 16577880275) (lf 7305676342096147333132) (lf 16577880275) (lf 16577880275))) (node (node (lf 10035172900632860393480) (lf 107212852977692) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 134702591025331) (lf 810733698323546136) (lf 134702591025331) (lf 134702591025331)) (node (lf 67626072694811) (lf 8855446060660679245876) (lf 67626072694811) (lf 67626072694811)) (node (lf 16712130745) (lf 6272640672762163413028) (lf 16712130745) (lf 16712130745))) (node (node (lf 3959660571) (lf 1116999920441557020) (lf 3959660571) (lf 3959660571)) (node (lf 136351858475188) (lf 1008918473160097816) (lf 136351858475188) (lf 136351858475188)) (node (lf 942183) (lf 9298276015816687157320) (lf 942183) (lf 942183)) (node (lf 8657969217) (lf 107763280150566) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 10000343173) (lf 3326259) (lf 1802332) (lf 10000343173)) (node (lf 3557105701) (lf 963880284506996808) (lf 3557105701) (lf 3557105701)) (node (lf 15638012101) (lf 837768490630152232) (lf 15638012101) (lf 15638012101)) (node (lf 7181262891) (lf 101164197019656) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476885643) (lf 3408225) (lf 11476885643) (lf 11476885643)) (node (lf 11745452175) (lf 918813493921382416) (lf 11745452175) (lf 11745452175)) (node (lf 14698569875) (lf 1080987063388209192) (lf 14698569875) (lf 14698569875)) (node (lf 13724936103172250566708) (lf 8117450174931155845132) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 5570256915) (lf 878301992559493136) (lf 5570256915) (lf 5570256915)) (node (lf 11437512781245968695334) (lf 113254932480024) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1126020867820241050) (lf 9150503894947532996662) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 8255266907) (lf 97867541135396) (lf 8255266907) (lf 8255266907))) (node (node (lf 8043618171440365453450) (lf 136352529055784) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 175926222979104) (lf 1135039055815114776) (lf 175926222979104) (lf 175926222979104)) (node (lf 1876069) (lf 9298276018015710412876) (lf 1876069) (lf 1876069)) (node (lf 3219847) (lf 8560280133385698639910) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4765048839) (lf 3350935) (lf 9003056050843736145988) (lf 4765048839)) (node (lf 88859811120682653817520134) (lf 981897981551394894) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 129207314800843) (lf 1080963973643681832) (lf 129207314800843) (lf 129207314800843)) (node (lf 13429788193594113032268) (lf 7748524298456525225992) (lf 13429788193594113032268) (lf 13429788193594113032268))) (node (node (lf 86321394720901) (lf 3342697) (lf 86321394720901) (lf 86321394720901)) (node (lf 1466419) (lf 8264952072126085890064) (lf 1466419) (lf 1466419)) (node (lf 16443482309) (lf 9150666020136072118318) (lf 16443482309) (lf 16443482309)) (node (lf 16443547829) (lf 90169885884436) (lf 16443547829) (lf 16443547829))) (node (node (lf 29139004465157) (lf 107214597963800) (lf 29139004465157) (lf 29139004465157)) (node (lf 1107986675685179542) (lf 963869282075574296) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 123709890977997) (lf 8265060184905422045248) (lf 123709890977997) (lf 123709890977997)) (node (lf 14020102025499227619420) (lf 127554355527716) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 121506572181645) (lf 878301994975412276) (lf 121506572181645) (lf 121506572181645)) (node (lf 1663171) (lf 7527082315773431414812) (lf 1663171) (lf 1663171)) (node (lf 1099005867796758692) (lf 6124949611188743929864) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3457297) (lf 115460130095146) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 155659) (lf 3359007) (lf 107764488110136) (lf 155659)) (node (lf 87971266216078) (lf 927848737836482614) (lf 87971266216078) (lf 87971266216078)) (node (lf 56630687899719) (lf 7600977378459460927516) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500754985) (lf 6789140484234552836104) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 40133852274697) (lf 3457353) (lf 40133852274697) (lf 40133852274697)) (node (lf 10920940896786378440740) (lf 702640708586242064) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 121509793800333) (lf 918844280247222312) (lf 121509793800333) (lf 121509793800333)) (node (lf 1657395039200723048) (lf 90169349013516) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 9731956875) (lf 3187075) (lf 9731956875) (lf 9731956875)) (node (lf 64325255864371) (lf 9150503874056812068880) (lf 64325255864371) (lf 64325255864371)) (node (lf 16711950551) (lf 8043699249423435006004) (lf 16711950551) (lf 16711950551)) (node (lf 2039929) (lf 7453367392674450538516) (lf 2039929) (lf 2039929))) (node (node (lf 12282159239) (lf 878304192388087836) (lf 12282159239) (lf 12282159239)) (node (lf 66524816023593) (lf 1080969471201902616) (lf 66524816023593) (lf 66524816023593)) (node (lf 1843297) (lf 9298077857433082495048) (lf 1843297) (lf 1843297)) (node (lf 2056431) (lf 9003001990056021557284) (lf 2056431) (lf 2056431)))) (node (node (node (lf 7158066364012550996100) (lf 3424553) (lf 111063828348996) (lf 7158066364012550996100)) (node (lf 15100813457) (lf 918839882200645667) (lf 15100813457) (lf 15100813457)) (node (lf 57729259987013) (lf 9298239962830412316700) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835899593) (lf 8117315064743311228936) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 109960827576452) (lf 3342675) (lf 109960827576452) (lf 109960827576452)) (node (lf 352293) (lf 7084252365015470014480) (lf 352293) (lf 352293)) (node (lf 130855776895174) (lf 1080977167783411752) (lf 130855776895174) (lf 130855776895174)) (node (lf 16309182643) (lf 97865930522636) (lf 16309182643) (lf 16309182643))) (node (node (lf 1224996691971784712) (lf 113262784528419) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 101716973625493) (lf 918820090991050776) (lf 101716973625493) (lf 101716973625493)) (node (lf 12765696388745191374874) (lf 9298239976024551850036) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 16712114361) (lf 7305658340891777351716) (lf 16712114361) (lf 16712114361))) (node (node (lf 6107127819) (lf 107214597963816) (lf 6107127819) (lf 6107127819)) (node (lf 1414197357163462682) (lf 1008919572671741976) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 1925349) (lf 8265105227498765598796) (lf 1925349) (lf 1925349)) (node (lf 17249050849) (lf 127554489745446) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 11074117765) (lf 3424567) (lf 127558113624156) (lf 11074117765)) (node (lf 125906229436549) (lf 1080973869248479299) (lf 125906229436549) (lf 125906229436549)) (node (lf 1044945627757707400) (lf 927840484519739432) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16846250155) (lf 8560117987306438590472) (lf 16846250155) (lf 16846250155))) (node (node (lf 1155085) (lf 3514795) (lf 1155085) (lf 1155085)) (node (lf 131403384971431) (lf 1008885487810969616) (lf 131403384971431) (lf 131403384971431)) (node (lf 2007251) (lf 1135039055815114792) (lf 2007251) (lf 2007251)) (node (lf 16980549875) (lf 8560181039900245147660) (lf 16980549875) (lf 16980549875))) (node (node (lf 12013707411) (lf 918841536031588368) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957911) (lf 136347495235608) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332555817037) (lf 7527172404258653405242) (lf 53332555817037) (lf 53332555817037)) (node (lf 16980599003) (lf 7453313358275015016484) (lf 16980599003) (lf 16980599003))) (node (node (lf 10477894764999764770828) (lf 878301994572759086) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1441222253865271328) (lf 864776894657396764) (lf 1441222253865271328) (lf 1441222253865271328)) (node (lf 7047258149) (lf 9298276019115222040654) (lf 7047258149) (lf 7047258149)) (node (lf 3318163) (lf 101166478721066) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355786375) (lf 3473729) (lf 115462009143366) (lf 13355786375)) (node (lf 127005338427527) (lf 1135020368882270286) (lf 127005338427527) (lf 127005338427527)) (node (lf 8634058123378647646346) (lf 918836583665713192) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7449960527) (lf 8117477194329896861704) (lf 7449960527) (lf 7449960527))) (node (node (lf 702640716170477700) (lf 3375473) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 92487031301390908245950482) (lf 7527091316375616405520) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1098999269451923604) (lf 8855256909476329340980) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 8121147495) (lf 91269397528596) (lf 8121147495) (lf 8121147495))) (node (node (lf 10182836931263069331460) (lf 112161125400600) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 31339772813353) (lf 1135006070465789976) (lf 31339772813353) (lf 31339772813353)) (node (lf 16980353243) (lf 9298086860234290741312) (lf 16980353243) (lf 16980353243)) (node (lf 140754468946164) (lf 107763145932836) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 990879889489084556) (lf 927848737702264884) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11953940561512800755778) (lf 8855247889082935050268) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7047274535) (lf 7231754255613330292744) (lf 7047274535) (lf 7047274535)) (node (lf 3277077) (lf 8117513241818613563434) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1138821) (lf 3522847) (lf 134152767569976) (lf 1138821)) (node (lf 4362346525) (lf 1080971125167358006) (lf 4362346525) (lf 4362346525)) (node (lf 98531217821732469624815622) (lf 8855355975473992138780) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642313) (lf 7453223270889304653832) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 79791760533807327459983364) (lf 3293515) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3959808043) (lf 837748699420622864) (lf 3959808043) (lf 3959808043)) (node (lf 120960038027404) (lf 1008916274136809512) (lf 120960038027404) (lf 120960038027404)) (node (lf 7852679251) (lf 90169349013516) (lf 7852679251) (lf 7852679251))) (node (node (lf 11745222795) (lf 3359103) (lf 11745222795) (lf 11745222795)) (node (lf 31339638464533) (lf 9298122862643030704144) (lf 31339638464533) (lf 31339638464533)) (node (lf 2040009) (lf 9298077846437966217268) (lf 2040009) (lf 2040009)) (node (lf 13872528070710259515448) (lf 108861583835156) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 13745439023113) (lf 918823944650850332) (lf 13745439023113) (lf 13745439023113)) (node (lf 94300641436780481776877608) (lf 927851479636181016) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 1585337444088905760) (lf 9298122893429356281928) (lf 1585337444088905760) (lf 1585337444088905760)) (node (lf 8658067577) (lf 93469628776486) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 2483101701) (lf 3359023) (lf 134153572876356) (lf 2483101701)) (node (lf 319523) (lf 963877535526600768) (lf 319523) (lf 319523)) (node (lf 1477220814650114056) (lf 918829986595848232) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1080992019110461640) (lf 93467615510536) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 2885804043) (lf 3490135) (lf 2885804043) (lf 2885804043)) (node (lf 1433647) (lf 8855139796094808195088) (lf 1433647) (lf 1433647)) (node (lf 1071970524325265550) (lf 1008923970718318632) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 66528306159669) (lf 111060070252556) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 9731940489) (lf 138551552344099) (lf 9731940489) (lf 9731940489)) (node (lf 828761849185206420) (lf 1116978477548142616) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 121510733373595) (lf 8855301946572114755638) (lf 121510733373595) (lf 121510733373595)) (node (lf 16712016057) (lf 6789167521225479897124) (lf 16712016057) (lf 16712016057))) (node (node (lf 10537361547) (lf 112163272884264) (lf 10537361547) (lf 10537361547)) (node (lf 138001260109979) (lf 1080981565829988376) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925351) (lf 8265123241897275113548) (lf 1925351) (lf 1925351)) (node (lf 17249018049) (lf 107763280150566) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 13221798021) (lf 3277113) (lf 108864805060676) (lf 13221798021)) (node (lf 1026919682161262724) (lf 927853686511222860) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 50032947060747) (lf 1080962874132037672) (lf 50032947060747) (lf 50032947060747)) (node (lf 8389484621) (lf 127552476479496) (lf 8389484621) (lf 8389484621))) (node (node (lf 1946296333) (lf 3228003) (lf 1946296333) (lf 1946296333)) (node (lf 16174817455) (lf 6641611572038928285712) (lf 16174817455) (lf 16174817455)) (node (lf 14161584277) (lf 9297969756748374245422) (lf 14161584277) (lf 14161584277)) (node (lf 16980582645) (lf 120955675049996) (lf 16980582645) (lf 16980582645))) (node (node (lf 14161240211) (lf 1008913528579162128) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669463) (lf 918829986595848216) (lf 135802102669463) (lf 135802102669463)) (node (lf 51133398229021) (lf 9150666026733141884986) (lf 51133398229021) (lf 51133398229021)) (node (lf 16846250203) (lf 8560118002699601379364) (lf 16846250203) (lf 16846250203))) (node (node (lf 10478164980977407000588) (lf 918841538044854318) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 140750441873568) (lf 963856087935942684) (lf 140750441873568) (lf 140750441873568)) (node (lf 7852564549) (lf 9298239996915272777818) (lf 7852564549) (lf 7852564549)) (node (lf 3211529) (lf 120957688315946) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355901063) (lf 3178821) (lf 8560235114981610897478) (lf 13355901063)) (node (lf 1035927981061849222) (lf 1117010368419266646) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5167996997) (lf 1080966172666970152) (lf 5167996997) (lf 5167996997)) (node (lf 16175194347) (lf 127552476479496) (lf 16175194347) (lf 16175194347))) (node (node (lf 918820095354028164) (lf 3506545) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 100617462112403) (lf 8855274904083629555728) (lf 100617462112403) (lf 100617462112403)) (node (lf 1540278906820018198) (lf 7379562419573154644020) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 7986798647) (lf 97866467393556) (lf 7986798647) (lf 7986798647))) (node (node (lf 99516339626117) (lf 117660831105048) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737953558553) (lf 927841584031383576) (lf 35737953558553) (lf 35737953558553)) (node (lf 139103053766813) (lf 8855446067257749012544) (lf 139103053766813) (lf 139103053766813)) (node (lf 140754468896988) (lf 8117459195324550135844) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 270359) (lf 1080971125033140276) (lf 270359) (lf 270359)) (node (lf 11953940561512599404548) (lf 9150404801462079504412) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16577798375) (lf 8559919828922833928200) (lf 16577798375) (lf 16577798375)) (node (lf 3408153) (lf 107764085456946) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1138823) (lf 3260709) (lf 8560181064089500958776) (lf 1138823)) (node (lf 6509830169) (lf 900827140340645946) (lf 6509830169) (lf 6509830169)) (node (lf 127008023109831) (lf 8855401011470265925660) (lf 127008023109831) (lf 127008023109831)) (node (lf 108807751488355205487820872) (lf 9002749773083725561864) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 79791760605869320014209028) (lf 3408207) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 129205167055019) (lf 927820693310210064) (lf 129205167055019) (lf 129205167055019)) (node (lf 61028197556295) (lf 927853678659469352) (lf 61028197556295) (lf 61028197556295)) (node (lf 7718199347) (lf 91268860657676) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892968591) (lf 3506559) (lf 13892968591) (lf 13892968591)) (node (lf 11363716797751741530132) (lf 9298167898639304491024) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 51133398278219) (lf 8855401024664405458996) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712130805) (lf 115458653700116) (lf 16712130805) (lf 16712130805))) (node (node (lf 10330428896601853558792) (lf 963877533110681628) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 136902151184567) (lf 1135017065582231576) (lf 136902151184567) (lf 136902151184567)) (node (lf 140752589652128) (lf 9150593976835685220424) (lf 140752589652128) (lf 140752589652128)) (node (lf 8658034801) (lf 7231952430489609371686) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 2483200005) (lf 3506479) (lf 127556637229126) (lf 2483200005)) (node (lf 1368227) (lf 1116999922857476160) (lf 1368227) (lf 1368227)) (node (lf 110514274869385) (lf 1080959575597105192) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925227) (lf 8560054936911655288840) (lf 1925227) (lf 1925227))) (node (node (lf 11476770955) (lf 3490139) (lf 11476770955) (lf 11476770955)) (node (lf 1360147563759878182) (lf 819734300642836496) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 12470512451469747699730) (lf 1008926169741606952) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 13724936103172250681444) (lf 134149814779916) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1204243) (lf 878297594512916496) (lf 1204243) (lf 1204243)) (node (lf 1098977826827436180) (lf 100059182333976) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 138003407855771) (lf 8855337975369133785142) (lf 138003407855771) (lf 138003407855771)) (node (lf 8389615723) (lf 93469494558756) (lf 8389615723) (lf 8389615723))) (node (node (lf 14698111123) (lf 123156241842216) (lf 14698111123) (lf 14698111123)) (node (lf 137451504287898) (lf 1080987063388209176) (lf 137451504287898) (lf 137451504287898)) (node (lf 1990891) (lf 9150593979034708475980) (lf 1990891) (lf 1990891)) (node (lf 9482761497348356702400) (lf 8560181054193896308774) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 2617319431) (lf 3440955) (lf 120959433146436) (lf 2617319431)) (node (lf 25841275035655) (lf 1080976073842098252) (lf 25841275035655) (lf 25841275035655)) (node (lf 129206509478091) (lf 900819985864507432) (lf 129206509478091) (lf 129206509478091)) (node (lf 1024113) (lf 8117450172732132589576) (lf 1024113) (lf 1024113))) (node (node (lf 81000833945388945089052676) (lf 3178857) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16107700398) (lf 7379508356586416799760) (lf 16107700398) (lf 16107700398)) (node (lf 1810581) (lf 9150485876150976970798) (lf 1810581) (lf 1810581)) (node (lf 16712114357) (lf 6125057704176870785044) (lf 16712114357) (lf 16712114357))) (node (node (lf 15944596496403) (lf 107212852920344) (lf 15944596496403) (lf 15944596496403)) (node (lf 135801968320663) (lf 864790088797028376) (lf 135801968320663) (lf 135801968320663)) (node (lf 68725987057693) (lf 8855337980866691924032) (lf 68725987057693) (lf 68725987057693)) (node (lf 2072701) (lf 111061680865316) (lf 2072701) (lf 2072701))) (node (node (lf 121506572230797) (lf 1008913530592428078) (lf 121506572230797) (lf 121506572230797)) (node (lf 614467) (lf 1116978477548240924) (lf 614467) (lf 614467)) (node (lf 15638241477) (lf 9298276029010826690656) (lf 15638241477) (lf 15638241477)) (node (lf 3326221) (lf 107763548586026) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13745036271623) (lf 3293509) (lf 134153975529546) (lf 13745036271623)) (node (lf 31338833174537) (lf 1117012567442522202) (lf 31338833174537) (lf 31338833174537)) (node (lf 5167996941) (lf 918839882200645672) (lf 5167996941) (lf 5167996941)) (node (lf 16040943823) (lf 8560280116893024223240) (lf 16040943823) (lf 16040943823))) (node (node (lf 1140973575) (lf 3309941) (lf 1140973575) (lf 1140973575)) (node (lf 6863008549520194945170) (lf 9150449830861283524624) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16577650887) (lf 7527172400960118521908) (lf 16577650887) (lf 16577650887)) (node (lf 16712130775) (lf 107762072190996) (lf 16712130775) (lf 16712130775))) (node (node (lf 810733704834072708) (lf 131948912074776) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 66524279136281) (lf 1135007169977434136) (lf 66524279136281) (lf 66524279136281)) (node (lf 139103322218701) (lf 9298239982621621616704) (lf 139103322218701) (lf 139103322218701)) (node (lf 1007735) (lf 8560199067492894195748) (lf 1007735) (lf 1007735))) (node (node (lf 188431) (lf 1116999922052169780) (lf 188431) (lf 188431)) (node (lf 13490495621) (lf 8265006121918684200988) (lf 13490495621) (lf 13490495621)) (node (lf 16040911015) (lf 81372987424776) (lf 16040911015) (lf 16040911015)) (node (lf 3522841) (lf 134152364916786) (lf 3522841) (lf 3522841)))))) (node (node (node (node (node (lf 286725) (lf 3473693) (lf 134152364916786) (lf 286725)) (node (lf 1269911) (lf 878307492667850806) (lf 1269911) (lf 1269911)) (node (lf 47834058006599) (lf 8855337961075482624028) (lf 47834058006599) (lf 47834058006599)) (node (lf 1908841) (lf 8559955857719852957704) (lf 1908841) (lf 1908841))) (node (node (lf 40133315338245) (lf 3342663) (lf 134155988795496) (lf 40133315338245)) (node (lf 57727112224777) (lf 1117024662070427760) (lf 57727112224777) (lf 57727112224777)) (node (lf 12249052438445024641036) (lf 1080969471201902632) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 8855513644349823500462) (lf 81373255860236) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3154239495) (lf 3473785) (lf 3154239495) (lf 3154239495)) (node (lf 1482805) (lf 9298059812248247402512) (lf 1482805) (lf 1482805)) (node (lf 1761481) (lf 9298059832039456702516) (lf 1761481) (lf 1761481)) (node (lf 16577781943) (lf 120956211920916) (lf 16577781943) (lf 16577781943))) (node (node (lf 5838921751) (lf 878297595318222876) (lf 5838921751) (lf 5838921751)) (node (lf 66524279119913) (lf 900825483422728216) (lf 66524279119913) (lf 66524279119913)) (node (lf 16980353181) (lf 8265060189303468556360) (lf 16980353181) (lf 16980353181)) (node (lf 2105591) (lf 8117513238520078680100) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1335435) (lf 3309863) (lf 127555697705016) (lf 1335435)) (node (lf 12953329821) (lf 1116999922454822970) (lf 12953329821) (lf 12953329821)) (node (lf 8486466154191170060422) (lf 9150593952646429409308) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835915977) (lf 7231871349203642138632) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 900799099506311300) (lf 3162451) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1053944578863022218) (lf 1134986279256260624) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1504262753983479822) (lf 1117004865827602472) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 16577880243) (lf 93467883945996) (lf 16577880243) (lf 16577880243))) (node (node (lf 10035172900632860393480) (lf 107214463729699) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 99517816152213) (lf 819740897712504856) (lf 99517816152213) (lf 99517816152213)) (node (lf 67626072629275) (lf 9150593965840568942644) (lf 67626072629275) (lf 67626072629275)) (node (lf 141303956283577) (lf 6789149506826970382372) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 6107144219) (lf 1135014318951071772) (lf 6107144219) (lf 6107144219)) (node (lf 136352328261814) (lf 1080976068271767576) (lf 136352328261814) (lf 136352328261814)) (node (lf 942187) (lf 8265069198701746569292) (lf 942187) (lf 942187)) (node (lf 8657838145) (lf 1359910) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 11074084997) (lf 3391797) (lf 1900648) (lf 11074084997)) (node (lf 3557072901) (lf 981894683016511560) (lf 3557072901) (lf 3557072901)) (node (lf 13490495625) (lf 864790088797028392) (lf 13490495625) (lf 13490495625)) (node (lf 16040943819) (lf 7231952413996934955016) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624369291) (lf 3440993) (lf 13624369291) (lf 13624369291)) (node (lf 16040452267) (lf 927820693310341136) (lf 16040452267) (lf 16040452267)) (node (lf 8929206034056095482002) (lf 1117015860944044072) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104933028083) (lf 8560172032700990390284) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5570453523) (lf 878304191582781456) (lf 5570453523) (lf 5570453523)) (node (lf 11437512781245968695318) (lf 119852807553048) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1126020867820175514) (lf 8265105215404137693238) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 8255135803) (lf 101166076067876) (lf 8255135803) (lf 8255135803))) (node (node (lf 1286173) (lf 138549404860456) (lf 1286173) (lf 1286173)) (node (lf 175930450911288) (lf 1135043453861691416) (lf 175930450911288) (lf 175930450911288)) (node (lf 860261) (lf 9298167932724164952142) (lf 860261) (lf 860261)) (node (lf 3227907) (lf 97867943788586) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9597689991) (lf 3375425) (lf 111063962566726) (lf 9597689991)) (node (lf 88859811120685952352403462) (lf 1008919579315667022) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8634058124478226456770) (lf 1116992771199516712) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1957999) (lf 8117459179931387346952) (lf 1957999) (lf 1957999))) (node (node (lf 112709673787525) (lf 3244397) (lf 112709673787525) (lf 112709673787525)) (node (lf 32439284441139) (lf 8855247882485865283600) (lf 32439284441139) (lf 32439284441139)) (node (lf 14832672917) (lf 9298276001523035996206) (lf 14832672917) (lf 14832672917)) (node (lf 9298276040563618513076) (lf 7748371182666264117268) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10182836931263069331474) (lf 107214866432024) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 1107986125593821334) (lf 1008905279020367896) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 139103322218715) (lf 8855355995265201438784) (lf 139103322218715) (lf 139103322218715)) (node (lf 139105067245789) (lf 134151425392676) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 720662262378037388) (lf 878307492533633076) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1728707) (lf 7896017197248293535772) (lf 1728707) (lf 1728707)) (node (lf 1892455) (lf 6272523563778688778248) (lf 1892455) (lf 1892455)) (node (lf 3490065) (lf 120957688315946) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 286739) (lf 3408159) (lf 1507384) (lf 286739)) (node (lf 1318945) (lf 963877534855512118) (lf 1318945) (lf 1318945)) (node (lf 47833655336967) (lf 7896125283639350624284) (lf 47833655336967) (lf 47833655336967)) (node (lf 62129454227497) (lf 90169080578056) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 40134926016521) (lf 3162443) (lf 40134926016521) (lf 40134926016521)) (node (lf 10920940896786378440712) (lf 79167521751056) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 120960038027460) (lf 927851479636181032) (lf 120960038027460) (lf 120960038027460)) (node (lf 16175194345) (lf 7231862344203410636812) (lf 16175194345) (lf 16175194345))) (node (node (lf 9731956871) (lf 3219847) (lf 9731956871) (lf 9731956871)) (node (lf 29140480991253) (lf 9298077826646756917264) (lf 29140480991253) (lf 29140480991253)) (node (lf 16711868617) (lf 8265060178308352278580) (lf 16711868617) (lf 16711868617)) (node (lf 66528306077753) (lf 107762072190996) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14429642887) (lf 878307490923020316) (lf 14429642887) (lf 14429642887)) (node (lf 66524816023577) (lf 1116998268757737496) (lf 66524816023577) (lf 66524816023577)) (node (lf 193522637217884) (lf 8855365006862502707272) (lf 193522637217884) (lf 193522637217884)) (node (lf 2023663) (lf 9003056033251550101540) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1089541) (lf 3457321) (lf 1605700) (lf 1089541)) (node (lf 15101075617) (lf 918839888039215168) (lf 15101075617) (lf 15101075617)) (node (lf 40136939708425) (lf 9298275991627431346204) (lf 40136939708425) (lf 40136939708425)) (node (lf 136905372803273) (lf 8560036922513145774088) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1138699) (lf 3359063) (lf 1138699) (lf 1138699)) (node (lf 352269) (lf 7379400270195359711248) (lf 352269) (lf 352269)) (node (lf 113813011087502) (lf 1117005965339246632) (lf 113813011087502) (lf 113813011087502)) (node (lf 9224480056519836713138) (lf 101164465455116) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1224996691971768328) (lf 117660831105059) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 134702591025317) (lf 981870486713761816) (lf 134702591025317) (lf 134702591025317)) (node (lf 12765696388745191309338) (lf 9298276004821570879540) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 17249018089) (lf 91270471270436) (lf 17249018089) (lf 17249018089))) (node (node (lf 6107389979) (lf 107214866432040) (lf 6107389979) (lf 6107389979)) (node (lf 1414197357163397146) (lf 1080977167783411736) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 1990885) (lf 8855401037858544992332) (lf 1990885) (lf 1990885)) (node (lf 17249050817) (lf 134151559610406) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13221601413) (lf 3506487) (lf 134155183489116) (lf 13221601413)) (node (lf 98967120789636) (lf 1080973874818842696) (lf 98967120789636) (lf 98967120789636)) (node (lf 1663051) (lf 963869282075574312) (lf 1663051) (lf 1663051)) (node (lf 15772246187) (lf 107761266884616) (lf 15772246187) (lf 15772246187))) (node (node (lf 1140957195) (lf 3539297) (lf 1140957195) (lf 1140957195)) (node (lf 131403384971407) (lf 1080943082922639376) (lf 131403384971407) (lf 131403384971407)) (node (lf 1728661) (lf 1135043453861691432) (lf 1728661) (lf 1728661)) (node (lf 139104664576181) (lf 111060070252556) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12013723795) (lf 927848735286345744) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669491) (lf 138546786926616) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725987057755) (lf 8855337977568157040698) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980598971) (lf 101166076067876) (lf 16980598971) (lf 16980598971))) (node (node (lf 85837127537679366701088780) (lf 878304193596047406) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12953526433) (lf 900805692213231644) (lf 12953526433) (lf 12953526433)) (node (lf 958565) (lf 9298239994716249522262) (lf 958565) (lf 958565)) (node (lf 3326211) (lf 8560118005998136262698) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208351879) (lf 3506497) (lf 120959567364166) (lf 11208351879)) (node (lf 819750800901554310) (lf 981902379597906006) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8634058124478159274122) (lf 927843783054671912) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449960495) (lf 8560199052099731406856) (lf 7449960495) (lf 7449960495))) (node (node (lf 7526974222789667537028) (lf 3441009) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 92487031319405306755432466) (lf 7896026197850478526480) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1761367) (lf 9150404814656219037748) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 93468420816916) (lf 8121147479) (lf 8121147479))) (node (node (lf 99516339626131) (lf 112163272884248) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339772813337) (lf 864791188308672536) (lf 31339772813337) (lf 31339772813337)) (node (lf 14832853149) (lf 8265105220901695832128) (lf 14832853149) (lf 14832853149)) (node (lf 1153060609606975708) (lf 8560172045895129923620) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 990878240020267148) (lf 963877534721294388) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11953832472922519257092) (lf 9150395794262824747036) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7449927719) (lf 7305541231908302716936) (lf 7449927719) (lf 7449927719)) (node (lf 3293461) (lf 8560280135584721895466) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1204357) (lf 3178789) (lf 7453367412465659838520) (lf 1204357)) (node (lf 6509830173) (lf 1116999922186387510) (lf 6509830173) (lf 6509830173)) (node (lf 118211393167559) (lf 9150503880653881835548) (lf 118211393167559) (lf 118211393167559)) (node (lf 66528037642281) (lf 90169080578056) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 79791760605864921497911300) (lf 3342667) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3154468875) (lf 864770297587499024) (lf 3154468875) (lf 3154468875)) (node (lf 990904631520952460) (lf 1080973869248479272) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7852679219) (lf 8560027917512914272268) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892706443) (lf 3383707) (lf 13892706443) (lf 13892706443)) (node (lf 64325255864357) (lf 9298140877041540218896) (lf 64325255864357) (lf 64325255864357)) (node (lf 16711950537) (lf 8855364995867386429492) (lf 16711950537) (lf 16711950537)) (node (lf 13872496543863466164280) (lf 7748524305053594992660) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 31337759285257) (lf 918820090991370268) (lf 31337759285257) (lf 31337759285257)) (node (lf 94300641405253634983526424) (lf 1008916274136809496) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 193522637217824) (lf 8855419050058031251528) (lf 193522637217824) (lf 193522637217824)) (node (lf 8658067569) (lf 8560054953404329705510) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 4630585349) (lf 3408175) (lf 1622086) (lf 4630585349)) (node (lf 352291) (lf 981891934036115520) (lf 352291) (lf 352291)) (node (lf 1477237857281687560) (lf 927837185984806952) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 1117020816129425608) (lf 7453250292487068925960) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 5033517067) (lf 3359067) (lf 5033517067) (lf 5033517067)) (node (lf 25841409253391) (lf 9150287701274697891856) (lf 25841409253391) (lf 25841409253391)) (node (lf 1728595) (lf 1080981565829988392) (lf 1728595) (lf 1728595)) (node (lf 68727597867109) (lf 1146892) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10805715085) (lf 107212047581200) (lf 10805715085) (lf 10805715085)) (node (lf 1098979476296319140) (lf 1134992876326060056) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 138003542139035) (lf 9150449851752004452406) (lf 138003542139035) (lf 138003542139035)) (node (lf 9445854497302812360888) (lf 93469494558756) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12550643867) (lf 113262784528424) (lf 12550643867) (lf 12550643867)) (node (lf 138001260044443) (lf 1008926169741606936) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990887) (lf 8855419052257054507084) (lf 1990887) (lf 1990887)) (node (lf 17248952545) (lf 8117450189224807006246) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 7231862348606289805445) (lf 3326265) (lf 7748524331441874059332) (lf 7231862348606289805445)) (node (lf 1026919682161262724) (lf 963882483530252364) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 99740291179273090748661770) (lf 1116991671687872552) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1024107) (lf 134149546344456) (lf 1024107) (lf 1024107))) (node (node (lf 42333143965709) (lf 3260771) (lf 42333143965709) (lf 42333143965709)) (node (lf 16174669969) (lf 7527055287578597376016) (lf 16174669969) (lf 16174669969)) (node (lf 16443400341) (lf 9297996778346138517550) (lf 16443400341) (lf 16443400341)) (node (lf 139104933028021) (lf 127552744914956) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14161436819) (lf 1080971122617221136) (lf 14161436819) (lf 14161436819)) (node (lf 100617327796375) (lf 1080959575597105176) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718605853) (lf 9298239979323086733370) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846250171) (lf 9002839860469435924516) (lf 16846250171) (lf 16846250171))) (node (node (lf 10478164982626875768844) (lf 927848737299611694) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1597507) (lf 981870486713860124) (lf 1597507) (lf 1597507)) (node (lf 7852564517) (lf 9298276025712291807322) (lf 7852564517) (lf 7852564517)) (node (lf 3260681) (lf 127554758180906) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13356032135) (lf 3195205) (lf 8560280150977884684358) (lf 13356032135)) (node (lf 31338833174565) (lf 1135024766928781398) (lf 31338833174565) (lf 31338833174565)) (node (lf 42336231399437) (lf 1116994970222805032) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194343) (lf 134149546344456) (lf 16175194343) (lf 16175194343))) (node (node (lf 918820095555379332) (lf 3539313) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 133602945179827) (lf 9297996761853464100880) (lf 133602945179827) (lf 133602945179827)) (node (lf 1540295949585891350) (lf 7527136372163099492404) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 7986667575) (lf 97866467393556) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537312389) (lf 119859854393368) (lf 10537312389) (lf 10537312389)) (node (lf 66524816023607) (lf 1008906378532012056) (lf 66524816023607) (lf 66524816023607)) (node (lf 15101305037) (lf 9150593972437638709312) (lf 15101305037) (lf 15101305037)) (node (lf 1056891) (lf 8560181053094384680996) (lf 1056891) (lf 1056891))) (node (node (lf 270351) (lf 1116991671687872547) (lf 270351) (lf 270351)) (node (lf 13758963909) (lf 7527109337371195686940) (lf 13758963909) (lf 13758963909)) (node (lf 15638257863) (lf 6051198663690790535176) (lf 15638257863) (lf 15638257863)) (node (lf 3424537) (lf 1458226) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1204359) (lf 3309861) (lf 111063023042616) (lf 1204359)) (node (lf 4362346513) (lf 918841538850160698) (lf 4362346513) (lf 4362346513)) (node (lf 118211393151111) (lf 8265123215508996046876) (lf 118211393151111) (lf 118211393151111)) (node (lf 108807456308923179341512744) (lf 6272640657369000624136) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 110510650499207) (lf 3440975) (lf 110510650499207) (lf 110510650499207)) (node (lf 129204361715851) (lf 981863889643962384) (lf 129204361715851) (lf 129204361715851)) (node (lf 43435743043599) (lf 963882476215304232) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577896691) (lf 7305658327697637818380) (lf 16577896691) (lf 16577896691))) (node (node (lf 7600842263877932630150) (lf 3539327) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11363716797751741415444) (lf 9298239956233342550032) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 51133398278171) (lf 8265123228703135580212) (lf 51133398278171) (lf 51133398278171)) (node (lf 136905775554745) (lf 120956211920916) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10330428900450345598984) (lf 981891931620196380) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 136902151184565) (lf 927853678659469336) (lf 136902151184565) (lf 136902151184565)) (node (lf 843877) (lf 9298167929425630068808) (lf 843877) (lf 843877)) (node (lf 8658034785) (lf 7305739406784581795878) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4630683653) (lf 3522863) (lf 1654858) (lf 4630683653)) (node (lf 1400995) (lf 1135014321366990912) (lf 1400995) (lf 1400995)) (node (lf 15638012103) (lf 1116988373152940072) (lf 15638012103) (lf 15638012103)) (node (lf 909419) (lf 9002776794681489833992) (lf 909419) (lf 909419))) (node (node (lf 13624254603) (lf 3244381) (lf 13624254603) (lf 13624254603)) (node (lf 1360147563759878158) (lf 837748699420753936) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 12470512453668770955282) (lf 1080983764853276712) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 13724936103172250681396) (lf 7305793435686459179020) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 1812111379) (lf 810727101253836816) (lf 1812111379) (lf 1812111379)) (node (lf 1098979476296204436) (lf 105557411561496) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 138003407790235) (lf 9150485880549023481910) (lf 138003407790235) (lf 138003407790235)) (node (lf 8389615707) (lf 8117333094534983532580) (lf 8389615707) (lf 8389615707))) (node (node (lf 12550627467) (lf 123158389325864) (lf 12550627467) (lf 12550627467)) (node (lf 137451504222362) (lf 1117015860944044056) (lf 137451504222362) (lf 137451504222362)) (node (lf 1925315) (lf 9298167931624653324364) (lf 1925315) (lf 1925315)) (node (lf 3162371) (lf 111061815083046) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764803079) (lf 3473723) (lf 127556503011396) (lf 4764803079)) (node (lf 56628003282983) (lf 1117004870861127756) (lf 56628003282983) (lf 56628003282983)) (node (lf 113813212455051) (lf 918834384642424872) (lf 113813212455051) (lf 113813212455051)) (node (lf 925773) (lf 9002893888271801679880) (lf 925773) (lf 925773))) (node (node (lf 86321394720907) (lf 3211625) (lf 86321394720907) (lf 86321394720907)) (node (lf 16107552912) (lf 7527082309176361648144) (lf 16107552912) (lf 16107552912)) (node (lf 2007237) (lf 8855355985369596788782) (lf 2007237) (lf 2007237)) (node (lf 16980549861) (lf 6789140490831622602772) (lf 16980549861) (lf 16980549861))) (node (node (lf 15944596496389) (lf 13086556184) (lf 15944596496389) (lf 15944596496389)) (node (lf 828762948696850582) (lf 900818886352863256) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 68725718491165) (lf 9150485886046581620800) (lf 68725718491165) (lf 68725718491165)) (node (lf 8389615733) (lf 1343524) (lf 8389615733) (lf 8389615733))) (node (node (lf 88521223348365) (lf 1080971124630487086) (lf 88521223348365) (lf 88521223348365)) (node (lf 680003) (lf 1134992876326158364) (lf 680003) (lf 680003)) (node (lf 15638241445) (lf 9298276037806919712880) (lf 15638241445) (lf 15638241445)) (node (lf 3375377) (lf 108863060230186) (lf 3375377) (lf 3375377)))) (node (node (node (lf 22541666164743) (lf 3342661) (lf 120960372670546) (lf 22541666164743)) (node (lf 57728185999399) (lf 1135026965952036954) (lf 57728185999399) (lf 57728185999399)) (node (lf 6241755205) (lf 927847081589604392) (lf 6241755205) (lf 6241755205)) (node (lf 16040943791) (lf 9003001974662858768392) (lf 16040943791) (lf 16040943791))) (node (node (lf 3154255887) (lf 3252619) (lf 3154255887) (lf 3154255887)) (node (lf 8929061901273753084066) (lf 9298023783451228373008) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 14430036119) (lf 7896107282434980642868) (lf 14430036119) (lf 14430036119)) (node (lf 16712130743) (lf 108861583835156) (lf 16712130743) (lf 16712130743))) (node (node (lf 1237015) (lf 131954482479128) (lf 1237015) (lf 1237015)) (node (lf 35737953542185) (lf 900822184887795736) (lf 35737953542185) (lf 35737953542185)) (node (lf 123709890863261) (lf 9298276011418640646208) (lf 123709890863261) (lf 123709890863261)) (node (lf 1007727) (lf 115459727441956) (lf 1007727) (lf 1007727))) (node (node (lf 1288047087359016974) (lf 1135006070465789987) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 15369609413) (lf 8855301932278463594524) (lf 15369609413) (lf 15369609413)) (node (lf 16577781959) (lf 7305577260705321746440) (lf 16577781959) (lf 16577781959)) (node (lf 3326235) (lf 7453367409167124955186) (lf 3326235) (lf 3326235)))))))
set_option maxRecDepth 524288 in
private def p37626 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe3c4d851c387220e344b451c18bf218ca8dfcdfd1bd6072c72951bd80d6011405151bb85860a8a8b8c5e322e146e68a98874a36f1e1c3c5876aa34b0f6401f816922e60fca69bcd37234946d64e28981011625628d9cb9b01162c128d8c9c5147a0e2c4c051198f4e164c88c83caa35f0f9432785c2a35b012c05651ab977e331c0458b1aa353011c03580a29a6f34dc1c5837518cd34de64483791a6d469e1bc8bf4a34b2dec5a68373171d468e00d80230145468600f80a2a33f0c14016829b037e0efa8cec7890ee1466e30085fd0f210bb611c82eca3331d3c1de51098f5644228cbc7af07a946565b88373170d464e04c87d991c623043ec5191936e25c41c58a32a31f0114054518d86ca0634054518b87c610fc2fb8424a31308f42fc8270a30f03fc16051858e9e0efa8c1c1b703d9460632780c9054d45fe3ca86b90ec918862e58620a2fb1a0c33f85c29da32c0406a8c009d8b2cd406a8aa49d833b0476884751d8945ee21985cb07e53b4623c8ec19da211fc7604db79b6e370c2a78dbaa2f300ec1fa42578476095a1fac5d107e921f6460887c84ab178c02a8254a2ef178437347ef91821fba8bac6910d1e1e42127c04d049d095e0268256a2e721fc3f8c8650fe145c602a90b6a2df16d42db875aa2db16b42d7875aa143180c850516b8f1a1e2c135836722d3082c1685167822612c28b2c7bb045e0f528b1c7bb0b3945863d78770a2bf19ac07f82bea2bb1e6411183caa29f1e6c1e445958f461652199c23b0666453a8add1530fd5456689b87a90f21455e39187310f21455616880c3023a11aa8a9c90d1081454632e865f1b7d453e02882549e93044c09d4f2b9e920a0c13e8f2a9e933e7413c8f48a29b174c2e78f70a297173c2e89060a293055c26351478faa21da8a2c03707e1450e1f18071023a10a27e4c23704723f228a0c0bf08d144fe0dc81b508d144f64338835922e20d289dc595039e44e646288039226200a888c6f12221432e865889aa26f1d2c3a485c281ef191c34340f381e6005407b4273847a09ca89ac0bf08d5428611e90a0a25344d48949058a26b11d42418ecea267396c23a8e6aa263176c3958632a25f07ec095512d8e9a15d43b8512b834e14ba894c47d08ea3b0a893c66b0d1920a608e8828a24b02fc23651238ea2130c2a2512188fe1214761511f9daa120c82e511d8446446e8448595223321bc465c8cd1195445e2ef9115809a42da889c3732111444612d866b058207f41a4510f8096021c016510d8e8e06bc1d6510b8eae442633a8790a20f1d643c8510580a6100a881c6d50edd07c63568157060107be0f7820103e14406189814102d543fe1c583791a6543f62f88065082943ee06285bb0b7216d415481bb005943e604b90f790321f5648787d4a1eb1d3c3c850f38f561daa878c8af122e1fca1f6c3d907d943be3b186c2a1db010c09a80f0a1d70f641fa50e981da439e0ec81df0419439643c88e791fe239a871c5b30b5a0a923e4c7c911f61b0a870c70903220d8a86fc5d5007e0fd286ec6ab0eb20c0a86dc14302d5436610b81ff0b26203448b88c2a1af0f7c34a8143097d43560b590d3903a1fb647587eca1a3013c20150cf830a1bbc0cf90cd8e3243163fd88cd121142ee22580aa9f6f1d342a24f3b8bbe0942056c0bd01d902ae056801301552256390872f0f21208e1f2882290af17e41a8807304e9208e32780c908d5094e003800504a5052e05e82c3054905260be8025010e04dc076408782960524106408590ae208a004c0ff010e02140418101024203e4004889490531a1425847758d0a12d2004c009006a3d7a3b9c7730f0a1dd23e0c0750059002685d90c5006e00cc0048f0e84a71a5c1764009847600bc12985e1006e418401790c10b6216ac303823b006e01ec41487c1001207640ef80e316823ed4226820d21524282414c02f218216ac11d80f701e2079400e80bf0f822d0c4148273168a0b2c25848299f6e11e47d947c18b8e17b479d88230f822374310870f20191f463e88828910b230444250c985860b7a44ad0c91129432e48b88ec911f24344474fdb8bc242ca440c7c111013cee00380010bda098a42bc90d11b9214e32186411e75002601b8033005e03dc076801d017a02fc787823b005e002412943978fa2215a004c3970bc2002481a43978c8619047ed40098b5600bc860847104760024001824f060e40b47d2900d08ae09d4387888f06821f04429839691571f2445550c9a18a430a863c5eb0825431601785e3216d237e31087c58f8a237a861c031006e3aca421c7c91085430611d832d049d42fe2ef90b6904b243c41250bd8476093a85dc037005e42ea44ac03500623a523e6c7cd112942ee85b85df0bc640ca85cc4e11dc942de11d8252a16b243441150b38476095a858c5ed0c4142be37784f8a15b04bc855c8c90fcb23cc3f2418b8316063c01650a9831a062401650a78e9a42960dc8544a14703fc09650a180ee09d284fc45b09614276191814d0601426e06a8124a133080c10381eca12f06d40dc846ca12b3fdc807830d20914246102820903d9423e848908e8613403c7fb83091ebd42468488f6706123ff2849c785036e0ef2848c30d062e3d0a847cf471fe60c4480a508d87020e0c4c0508b80de01cc10643ef87b20fba844c2230791) (ReplayFast.packedGroup 6 0x49ac09552b98386151a753c2b11d4d4ade0d78747075d488e0e9922302554ad6366876aa56706bc29752b18b0a49c2957c45b1a414ab61fb8492a557116c24752a980d609ca953c2a12302038c24a52a588b6150a924c7b724914a8e33d8692a54317e4139529f830a067a94ec79b07954a6e2bd859ca53306e42a352978cd2129a94ac08f02594a4e3018426a523082409d528f834e155c946c73f0a5d4a2e43788cb19f2088c69587a50b2d4a2622d8546a4b7085c92d528782024a16920812aa45b15f4916528388b620a2940c2290afe167293fc22d24fb15dc2ce527b88b649e60e187590a8d49de10b8592a4eb0854939c7a5079549c61fb8498a4df199c15f526d852a0afa935c7e710dd49a611192678f4e49961e5926390de49864658596a47b160491e525f8f4e0f2a92ec0472165496e905913903a549663f2812ca4af176c31b5255834a074a929c0bf01e949460e9924fa272164a926c7bf10e9492e116859ca49308b4923c5790b39491640187f4a48704bc920c7e51192165a91fd22f0b2d48f6114859ca4771fec437523988a2101c8335237880e10da91ad1f3014d48ce07c812ca46319a4346522f919623d2916c22f0b3948ae44d87dea45319c416052278fe2204a8bdc12d22f61a32912c1d3025e488e3f28806a44322ac43d521f8e7e14b290ec68905c5486e47588c4a43342ac096521781d207a290ac87d1021484e46a88c2a42306e4690520f8f9e230a856c22101b242b42c951f380ce01a410651c58f962042897d12f03a5470e16c91bb8cba34aa8d8d0ad2415467e0ff88d8a2f71fa447b51798cf212ca8aac04301da451600e80a2a23f17548f951138cf21a4a888c73f22554426080812ca207011c85e51018f3243be2ae8592a1d3061486c486390c6233a863c1570d5a0c0a69bc241233d05260258148923f012c874491d842e44ea48dc3e522a924661bd9110922f173c8774915a242447a489c48322f1244601b917a921f1d2c884490da38646c2482c23d237523fe8e28d3687eb0f641fa48fb87b24512479c3db218d23363d39112918300fc88048bd8f52440a0a5c23f029521ce10f90a2882b0f6c20a4265846a0992131c23504c5098611a826084cf08d4133445787ba115a125c23304950bc611c82f085df08e417743f187b20fc225ec3df0979104e1ed8412901b21cc406487190e621c2431c87310c521464398850907f21cc41f483190e620c23fec8730ff91fa643987e883ff23340ff4809919a2022451c8cd1145219646688bc8fcf23343f347fb919a1fea0d8c8650361004643280109043219441047dd90ca1f723edc8650fb5211643288448f9723043e548f191e623c2450c8f311412236479888c907723cc41d482f91e620ba424c905109122c648288b09117241444548eb9226244245cc91311712266489889890b7244c42d48479226211a419c9131065235648b88d48f9f245c3e748b7922e22da457c917115d226e48b889a90b3245c42c484b922e212a474c8eb11f521564758854917f23fc45f489191fe2242339c90f0ce5205648688148f7f24343df48a7921a229a3c1c91f0f05236e48c878291b324743c148d792361e0a46ac9150f0519ce47486728b53235c2d448d391aa16a2468c8d30b51205646885a89027236c2d4481191b216a20ffc81303fd203640a81fe8fff20440ff47cf901a07fa0d8c7ff036100463e780108f971f2c00847c78f8e00423e1c7c300211efe3df8010a41b1264236445987ba116225fc3df097d47a611f91e8a3af088c8eb519d8f1a46728d7c23f235d093e11d824ea41708842ca52098f4e422289fc3e5227d45061f29140a2931ab48a4512587ca449286fc3d921bd437612090dc9e7708ec79d513587ca44d287ec3db21f944161f09104a1a30f8486850a78aea429a860c0512181094611d8250854308fc15042a5847e0a92151c23f0545100e1f0840288df0f94237446987ca11a2233c3e508cd4276120909c84eb08f413a4271847a09c2153c23f054d0bf612082fc8603090418044c787ce131a137c23d04dd109e1f18426860b090418242ff84820bfa181c24106050aa611f82a888530f8c214442587c61092210c3e30841108e1f1842288d70f94235446d87ca11b2903c679213d425e1f29096a3c30f8c8f05181847e4602199c5e10665095611d825483e309040f84857847a215a902c045234205f28adc14105da456c0b552038336480646387f7920a1fda84dc21301aa426c0fd81cc901f203c0ff51ff807e0fca8fec16b22e60fca8fdc143234947e62ed863323ef16dc37348419082243447c86c0905b241441648b5919a22d2426c905109947d60db81e6a3e71b048f8c3f323df21f447e51ed828246928f5c5771a4d47a616280c10549479e41a882aa3cb1fbc47e51e383823eda8f0c0770c0610a28efc119022a00b21f9c3d907e5477600d85b1216d476e2dc802304e5475e3d38592a32b475c8ca8b4106ea31728cac38b232947663a685750edd475e5c38d3106f231ea8eac23b0bf242fc0098274a3a708540d281d09017085c46781d110e6202a8e8c2232231473e3a783baa39b17e431b51cb8cee19d42e151c9836600b28e3c8c71207241448151c5a38a471c59f83771679471e1c7837d18b547161c8837b071a2dba8e1d1c312be)) (q (ReplayFast.packedGroup 6 0x15a40f649fb93f62fbc4fb8d211a264ae409b8b6b248e349a5b5c9f7042e4cb467c82d916d54ae66908d1317de4a6e06d8eb6a4cb08b4923c7ad248d47ae3d7874f0b061dc288cc5e104a134865f789f713f64b6c693821723d633e488c854b0aa234843a693390ee6039c07081350dbe42cc7288f5f055a3f4c91682c318ae09e47d3522d854a0a8432792b8a3d72fbc4fb89fb25b6349c10b87af05b20b4c6958c5719a61e8c8e18135049e39447af8287224e23d44659342a38727dc1698eb705620abc7af8fd315d342f4128801521c527ee69789fb15d146ee07c87ce95d3344c3318d2e93f727ec5f789f7208a157469391bb249527ee5f789fb042e47aa4fdcbef13f644048f549fb93ee233c438929d238633e24fcc65f1a2513d60c2859709ea22c446349f793ee27ec91e8d2713f233e43d38ae91a33088493249f99a3227dc4fd923d1a4e089c3d7904513f24bd24fec41b096527e64fb89f9036e48b407189fb049e346498b8f5e93f327dc1138d1903d627e44fe89f7044e27ec8cb929b245a03ac071931d049e3d7c48f82c5266b0ab47e9531da1520e9298bc2ad22c23f4c988c74b054d4a6e4fd87af13ee089c68c922d019a48f46938ae919a64c7494d92f59a264b062a693111a414a6e9168cd31a3227ec4fb80e322c21d2c3a782a5249a33c268cd22d019a2ba44fb89fb247a349c2a5858925364c746898d1919f148b69168eb6a55f1eac3b8522d95d2036468989f7245a33e494d81ef269e27ea94dc9f713f648f46938ae90442152c88c522d93ee089c916918303da06d49578d2b05aa4a6a957c9f713f648f469387a3245a27ec4fb8227232e411491e8d27262e2ba294dccf119a64a16150924d852a3f4a916cae913ee27ec91e8d270a96162468980d9263a346666982d516d7197c69549fb93ee2ba469789fb19f2087c3cd922d019a4b0495e8cd302023464414924d1a4e08a45b5859d23771edc8dd4b6b9a5e27ec67c8ae9043e1e6c91680cd257a040468c92c119a620a49268d2716d627da926d1190ab2153c9578d12a45b34bc4fd8cf915d2087c4fb93011d6e349c06c93351a2527ee4fb822713f6349c3dd929aa42339d470b827b1c5527ee4fd80cd1a5e2ba4110879919de34ac16a8cd301fe4a12677c65d1a5d27ee4fb82271a5e27ec69387bb0b3a2dae2bf86631a2527ee4fb822715d208843cc92110b2623243f2865d1a560b546698c5701fe04b40458b6a93ef2ba45f7821301aa4cdc69789f71a561eac4fd8cf91d6e03cc6778d270afa1dc43b9878d0e9e1a4c88b8f5f055a137c7e99181091d33be97a911893f74cdc69789f71a561eac9ab80f3245a4cdc697935701e627ec3c6858322c127ee99b8d2f13ee34ac3d58ae917de035497a8cee93ef2ba45f780d5042627ec4fb868926b233e417087a524ea3adc95e886f01e607ec07e80fb02021f9c4048471039a34640978033105212248178b6b07ea05749265359a66e34bc3d7935701e64d64916d22d1a4d4d6e2be859ca6b34cdc69787af15d22fbc97a925aa6af2fbc574935581aa3ada99bcae917de0354109933719f23adc079865d1a561ee416a8cd301fe04ac3f288c92202349c117927ca6a742ac97d535185063e029a7c77309d612629a6c8b911894d2e11493498f6e4a6a9a3c2290afe4bc299ac57f266a07ba9a2c219011604b29a1d2f50b254d061e581d3267f2024437533d820204aa99dc58309314ce675b91190a96072c3b9849909d63c0a99bcae904264a7443788090fce4bec095912f19a604042af85571a32344c9418d20a66b41143b1849909d64122999d2d507e54cc62278828a65f22bc4618596a65b156c88c532b8bbe18da994c1b3036a00b2993c183033d4c960dc81eca64708341ab82d0a197432c25353219172227298fc619011e45ea96bd2d702594c7611080ff02561f7c3f288351192164c3bd8799057e34bc149829519e24c6e0db9184a63306cc0b881eaa62f0da462b854b044207bc0ad8b6b0116165c90081a0a62b1e8c110859701fe230c46488350fca457c157812aa6271e1c3c58770a62306e485391d9a3b2135c0f552eb8f364baa987c74f0ee14c063d39300a61b1c043c8530b88a24c2633884a6a60f1d4c1de86a78d4e1e42982c671057d4c0e1139182a603498c8ae52ff8c9a0aa2915c757077d48462a5854f242207b28c3d22b025533be10982d519a6315c07f812b0fbe1f9441a88c92202164c697877b057e461c149829504b633c4677874f230a0eec1009197069e1e4297ec88b086d4bee07f812aa5f31e642c952f7919223c43f288c3106a03fc3359127230e0a0409652f58a9615443b8874d1a414bce0d28741075d4bc63db859ca5df0fdc24752ed91d621a2975c21f01b24af2446c88d11914ba614a83aea40f481c22d811b022e150c262802ca5cf22c427c523d8f5a48f2972c08d02594b8e3a6928983724a22970c221011a4b7e2cb9201033d4b76075817703d14b4e06a92d2a5b71eb42be924aa5b308247db52d78fee1f8a96ac82110fd490e0469242a5a703fc14a812b22be4b4641a87dea59f1d1c228852ea59b0f2491d819ea59742a41b252c9821612a2963c55d24b54b163ac8548a4b7085c06a920b24b623240fd87e502554b0e2278494a58303fc95e52bf809603ba95ec3cb2577) (q (ReplayFast.packedGroup 6 0x52463d1920b245f48bc34652eda5da1d92470c8e911c145261f39148a91f0c6c125548d8dde06143d0838f079a21ac3fb88b11206067ca45c4f908621c62a44c75903860efa129c5d511f223f48a9887d04a60fca949c07725254e768e38714965f2cbc9ce8b30a1eb1eac87a548787da34be697861ea5230804948548580ca098aa41c7350c6d5206024805528ff0ac470b5435858609ca23dc0b308f650d2a3ec5f7084951ee2de82a6a8f31e3c34954778e9a1502a3ac2a528e716d413954718c9e11b2a37c1b90a91115e059864108ad51b62f5843100be104aa35c34b04e951a63a7876ca8cf17b49b14825904a1f0a22bc47d08ad05a63f88168a8cb120c1f854638f161e1ca30c6e10ed9517e384939ea8bb514438a545ba53a1f3c4335459842a4d02a2bc903100951560a3869d097d514ea0588d8a8a321c4485484585de2114409544f84360f32a26c7a10e2a512e4858871079951263d083cc80c308d405a80610021511e28e84be8fa31f4443f544584fa5082a21c5af2165510685a8262a87f005c01280f0a87b0074078543b802e009407a543980ba065c049543789f2101425954358a3a1162a19c09728631f6430f542f8bc64452a16c5eb0c3d50ae0a18168a853092c96a83f0a84f16f415454258e5218c2a11d14707e5508601b83f3228e025aa0fc4c90a8d5076442881091071f244414621851200dc43f88770fb61f1404c837d0c41506e00990b6a83322844595417829a0c12a0ac1852732504e862819aa7b74f6c621481980822064125541180be02629e3c03d032e0a0c9e353e58b7a1b9a40cc8190f8a4f92a07c65510294cce02093330495498632780c9055119163228456909f4984427540d82861a5425e540b821607faa04c7cb103d501e26c859ca67f4cfc0e8540580da109aa01c0b70c8a1162a00c4450c714ffe2f5881482af055c3568304a7fb11249fdc04908054fe62ee844521a14fde6bd837d1a690af633582bd27eb20fc3c153f38bc242da9f8c2a305424fbe2d68015216d4fb60b491e50d814fae35182fea7d302f415053e7886217ac02f8414a1a700f40b490d304954f9621685eb0c414f8e2fb8426a7c323a440e53df8d2e1b029eed0ab27694f6e9ed837306f22d729edcb3b06ea311a7edc0471fb54f66035826ea7af1d0446a52bd843e4af2353c6ab0d4d4f5677d902906363d3a9e9c0d70426074a9e8c7b724954f3e3778710a613042c98453cd915616a29e5c0c30172124a9abc22102024d5c2cb53c981d208940f653c7813243de87b824a8f8308340a887c0a78b1bbc0c2879f043a066c3f987fb115e242427c8719080a4f0e303844ca783070c3ac8544a4371e6490d53bf821a043c016535b8f5a4d6a935d26b07990eb60d2874107594ef61179162a7771c1c1b353b98f32153c2c953b78a9a114483c533d84424cf29dac2210b2d4ece37b818706914ec614a92f2a75f15740e953ad830a1bbc27b53ab909a21729d4c2e50d620cf29d3d0a9005a0bd41b1510f817a08fc88753a5842e069c2a89250a573085c95c539786fa4e5a8a8c37d03061bc41a44dbba2a2376c3318dbaa74718546625375920206943a09374a743185466752318c2e48c29cfc1910a054e762a78b36a73708740cf53998dde1c529cbc18327154e56760847d0906416a0a8c15502a208329c9c619086d308e2ac855b0a9a308a9c8c65f17894e3e9c785590aba2cb29c7cbab0ab62cda9c6c17903cd35060c181851a814e2e3cf92df843a4b7a9c4c21b0f360e041e45387836e08329c2c5690b3927f608d867913f94e0e0db83bea70306e42308546a6ff1614075840109314df60469326a69f161496e934f00592fbe152867d17dd4dee342811d09654de61839349211d21a642d8868a6ef44f415f525f8446497a9bac859075d4ace3a392b2a5c715c49715373836e4662916d31d038648b41df5371841247a41df52b9834a1d1c2a883af2572074a31dc3f70b064aaa31cc6390b5618ea897c2130fce2024897536d81ae4db29b7c10126db084c9b5d10126d342ac095536784424906920812ca6cb010c076520f830a483c2cb536380ba09929b0c08d033d4d7e0fc83aea6bb1fec4275359808a02929abc4a726a32284464534f836605c40f45349829a0bf290dc59324361d929a1c4c709d94ce617e82e71ff14cde1f383e50a85457e14a915ea65b06dc0f5531d88c607042a35317803e05f297ac45b25e9491692281cca5cf4b9c44f5301837a083297ac7850f124b062a3820909614ae64048860a5171fdc3ff527d80ba17b48e25219809603b28e1c08b243144761048546a1231f7443f4d2f8f8a21da689c1ef212207b4689813a9a57153c8eb4d2784524bc2689c045013e4ca267cc04523e600b2678c04519df47cc0514cd39ca63eac13c8f6298af1fdc43583cc97df193c25849fb87ee12424fcc22f0f7649f24fbc9f713f608944fc8cf919a603a409a8d1319de48f46938d2f1a561eac62b824f17de4b043d38e7326a24472669c9f713f608946978d2b05ae334c5f7918303da33c40da92849a5f27e467c89fb19de48f469382230d124a2c92f4bef97de33be4fb89fb044a34bc8e18d2719de4d2469551c393f233e4690c223260127e64fb89fb05b234ac8e180e913f12fbe2c389fa89d713ac3b94b6b8372) (ReplayFast.packedGroup 6 0xfee1fd86e50bc94a2e945819aabb31e9c96f55d78dca0ffc2f255d582a60832ae7c1132b9d574e862819eaba31e8c96f55cf817602fca8c95a3095d57362608518ab971e7c0cf90c50e2957260c88364ab8f010412555c5803e0292a42c5f12909566680c8e4b085e406aa30cfdd1fbe10bc71c41f38e6a56620ebc7350c7107560ea81f303ad06863c6878928c106760d081f50339570e0fc81d0ab831c3431c55bf8a32132428155bd8f4256daaddc391171956e65da8407175d56de10d92ccab6b123c07855b380d2140aad8cb4102c22f3aad7c79f2aed56b632e8d6aab57197432f8d8cab5301dc13955a78e5a0ea2ac8c0732b21569632e865f1951433637890cd26f902162f694bf010a187a9cec21b1d033a041e452379c2e48dc7b64e81a8a21c62734c6b9273a165a72fce691d0210b472f55a380ea13fc213556180665582a6ac5f129aa025aad0c7950d721c52acfc2a52b3b005400e80a8ab371bc40c1919eab331cb42f2559780d601a41b355958f3e08742cb549b8026526aac9c47511f543f639f88d4910b209c44290fcab230d4413a558f844655eaab4c84d27654bf600a9568913f4bf444f5237885e3dca444c407246e13e44578888911b22342cb558d80663842ac5d49911f1562610d957aa407480c2cb55878dee561620384f8ab07066c0fc81ccab030534180557f810e05f2abec5830b0e03caabdc7a724c7498c90447d98fb2025a909c747242555e602e942082a305442635577a952165aabac6f10e3155ce19181e6a28f00dc8a35571a42a437a8a3c097228e23ea8e3d1c70b2d55be2459134a96352c438c4f6b920623ba749c87d29810b3616686869d1f3a4c7b5847d1d1d3a4e24184751d2555b67b684831d2955ae05e80f0aad300740525567829e0c02ab2c3bf270606fc07a5563806e10ccab0c05d297e534c04b555f844a079aaaecca50cc63332aadc18525bd556615a94beaaaf01b421255558d2e05041774d2f9a5e0fc2a7dc14129f5554e00e82a4aaa30314152520f843a483a921c21924851af62e786bca87309f4a1c48198b9620629e3c315278d4ebe10b93aea6fb08649be522d8eb248b24bac21712e9540e2a89502a9bf1734a6f54ef807a53baa7cc5cb29f14c2e085930aa59f06bc96752dd8b0a4b729cfc709273d519e1409466a70b08a49c253818ae64e02aa7c21525392dae1148b6aaa9b085c88052898ae64a22489c3d9122524461ec8910a2c708ac8b1554b808e42faaa4c11322f1551e2f585ed1f7553062e594c0aa8b013c24492529a270894689554388be045c257518f80da11048c755418be617d43c854358bf250d29fec5dd27f954fe2ee90d0aa7315bca9c43478de20d1aa9ec5691a4d54ee2c99351095154e626090a4aa6f02441bc939aaa6b1e3c3c686af239554ce237848eaa6316e42d88630aa5f01d4211552d840e080c0f4552b8c8e11baa94c5fb0849547e038820ca0e30894087820c9cb33964a8f90710862417aa8fd51f1cb53966a94951f1cb154a68389054aa4f0e6c1385525885a3dcaa91d47f1be154862f682629def3bdc187831b200d3bde79183111ded41c6219842f20e1547e73a842d1cc55476219842f1f79546e3538302aa33044c10655178436066a9cfc4cd273d25d62a8859292e725cc4ba85c2aa27544ca8ac47f08ea4102a89d03108f240b2a88cf1f1f020c6c84252f58cfa170a2b2c56508b64bd42ce8201040a151c3c684b0a683085c3d39340aa1f040433484a8aa1b031c29a846caa1702f415355098f121e343b55507844e0f52a82c6692921540e0d39500a77308849dc5501842e074aa7fc79f273153f601e831b295953ee34b82eca65f1e7c10e932f275953e621691fea9ef153c5d554478286511aa7ac325060153ce35186e6a1ab00f486a824aa9e317841978250a9df0c5412554ed8f3e4e92a70c04329c153ae05e82c3054111ee320847aa9d3009400b80eca9cf0fdc07854e58bc2538e02390b69fb70cbc7ed54e180d6533aa6fc2870495537600f8274a34b00fc1f9887522a60504176915123494f869f0824aa9b721e4a6cc8e70cc9535e02180a8a9ab098ca69d0b50fa5534605e82a4a99f04d405148878fb6221a8d8c221236153361c094cb98ae066a6eacdd518594fce02693f2a993014485b46bd8ec61af2a63c6950d81531626e8498a98700940be4dd59baa15446ed54c1886623eaa5fc5ed00ba0a04131462188661882a5ec3650601446e11187a72235224e249858a8f9b04049b3447b8a3a0f7423d88930f9a22ac408800f097d52ee202844ca97301ac05454b7829a0c0aa5ac0512179515628e945486571a8c0a6832b0605468600b91a0a9671c44a58c90311ad52be03285f1082552b634a8bb721b51f1e3e3889108ad52ae10e879f0b2652a68e38718a94f061410e87992406164aa52c391219d000e23a8641115222ac448887b08b2000c1fa54a380ba1efa3e4c7c910f552866878be50aa23432a4fc5bd098d05a60b4887ea93b13a43b644f38192193c23744f18d460c0a24ec4f309e2127c24e919ea93700740765499820a04243df42578bc2095a8f2c36707492ede8f286c2965f2cbca4c8bb70aba2eeaa4cc5510aae2f02982c10b2609525e371876aa92b452427650898f4e42249bbc10b0ce24ddaa49c1e501e5)))) (q (q (ReplayFast.packedGroup 6 0x9e47e05621ac4238e2b8dce51208e10cc8174de79bce0ab46f15719855e3cf274cc2ad1d315c5e02e84aaae2b017487cc5d3095700d487c824a81ef12ac07b5713807e447ab7ec5d3049545362e8914c9c6738cc1568e0c9f77017c02e8fbaaceb1b8cb3a4b29adfa2ca2b88d461055a48dab1bd6370a312ff642f883b26092ca65948bfcae1f3aec1588f64804f006401380f4ae1b0a54982568f8f125a3a917d5e90c2a48bab6bc6150d195a46b4896d6ae17175c0e594fcadb71e941e65691adb60e3cb4843458de20d12044c089033d5c262178eccae0f05e419f570591622012b81c6d70e6d5c0607080e721515bfe101820b02755bf6594821b042a2cc2979d54d10c64bcab6bd6d7130139a63cf8e68a38f1e7c8e394feadf715b43b5539584425bea760cec1090a4e52b7dc0d70ab64942b7cc4511d9d5bde0d3920e84cb019413256f5811a0672b79c17903dd5bc60bc9666a1df1e548774889811a1854377818511115bbe377919eaddb056c0cd56eb8fe22392b6cc7a12db1453e35c8795043e0e0c8a7945127313fce77c8ff3061e3d1ab74c2230b2d55de3cf86ef2aed5b9e8309073085e39dab54c2f32d520ef2b72c04301495b8e11095aeadc308042ce56df883e01e2ac1c21102c2560a577c6ef15dd4ad63c6878925695b760f684dd03cd5b6eb48837712c95b663ca8d78adaf28f41ba8a16aae706dcab983bc911b053caea4437911a10daae5c21d2b955b567af8ff706224122b69c78d0f1215b4a4b56d1abfe2f12a0fc5fb08511526a0f8548ad9f1db426d8770ad9b1a8c18056cb822612bab64c7a11d015b1e0878078ac0b2de41bb8b8ca7ef58149fb539d8f424e72b2fc3892cbd2ca61118217043a2ca2680cd071a06153c68056c58c920aa2b61c5fb08415b06087818d00f11a1e2d58686a11b405477c83131fe5279e4f3908d13ee0e3c4b149e793ce28f41c4896897fb2e2c1088bfca9970614a6556bf8f421e946d046878b5a1a1a6dac55f0aae36d2a84c6df2a115af62e89146a0ef191c23550638c2a39f483b842f20c55aee3519176ad7302ec05c820cad6f013c07656b58026005408f55e380e2109227cc6ef080e578c27c56b38c920a92b58c0c504195abe0ec80f4ad5b0b9488656ab85e64664b54c20706c55a9e009801d01e95a9600a82a4ad4708241e056a18ab2164ab4fc57b27a1522e1c7948aad3b00742125213a42625d2686c5590a9e34328bfc6b90f3e45fab4dc551034e43629d7c3e7278229fa927c55d249e4ebab4cc64905455a5e45a886ea8271bbc0c294130e315a5632e865f1a295a4e02680acaac3111c247484f843a58a446389030f3e060c4279561272d593e2b7964ead2325a41be8a06ad1f1b8c3b6568d928a0df449b568b8a9613b2b43d68727655a2612d93b2ad0f4d749cd56858be618d2b41c5b70b7a1a1aae1c1612b85522e0c286ef04361e848a795b710d622c4481948aab8708441e4886b10de1fdc40495c2ad03060c378962aacff0e044fb567d86c60d840c68272acf712dc45893acacf30eecaa8d551077959de3c687892ce9104620891c4acc31e640b0855d2cc159d62c1876aace70e3c9c486b928b959c608587feacbf1e54b2f566f82b6073ab2fc2172cbd130e261845b0a8159b6025817cacd706dcb34c2f30779599e2c281eeaccb08f41208360acc71924a6856618422164c46388c50fee200cae1d5c30335597e2ae86b922ff45fc2c9565d8f1a1e243b6565b8be618ca97ac68125e959660cb8ee48a4f149c253562d843258b2b2bc2fb0779595600d802901e9594e2bf924aaca30e04a65564f898642928b1c57722c5532e10d816129955586ab095748d5b09041f386ad0b8559360ee80f4ac970bdc1b1477986ee55d238dcf77085e3dba38bc71b0ef21c5a835ce6120d610cc82956478f32591ab24c11f0419591e2ac858ea2ff231c462890311d61c543be917eac1358242c8564581b64e92b21c0c105494c869679321261554de0c19536a1e343c49cd52e78216061c9735641830a56dab1fc85b101d58f61c7914ea97701eca5d5589871e56220eac0db03a94b9e20386f725cd58ceb1985189f7354747dc563b830658e63cc92deac6f132c28156358422433ab19c4c128bd58c62c48770ac5f15d494c562d811a580ab15d4130e2958a63cf8596ac4f10c476b5625804a007c08f562385e64382b10cfe908663f72b0fc19106cd5876117935aac37156cb0cc0d71da9585e89c95f0ac2b022c9cb5561aac2480a405c80b0b25584e0c1818518c158461ce8736ac1f087410c8accac1b1e7c665560b9dee3e1477283131e89582689c9500910f017c9f38887012d581e4429484a5cf4b9c2545605871e0dd46a45603830a57d4b00d0f1033d57fe2ae911aabfb1c3c9c555d383060df4ae99574abf722d43fd84f7033a12dcafcc15b09d95496a928f6cabef060c96f55f5830a57b2af9c2f323311f560c183468f87025c3ea87c2abe3085c92a55ef8f3e57aaaf6c407215d57ae10e884eabd31e8c2cb55e78f46163a922c211248a066a8e4c0bb0b6616c407291c8abcb159c2a355e383fa12a2427c84f22a13da621984311ed143de70b8f6d08663e0a0eac16103a9024e87b8092abc3010487547d980be1f64a1655df810e064aaeec3b10419576e378837d0e31) (q (ReplayFast.packedGroup 6 0x8d4ba25807888a47329f0c5d727c25cd2c02c695097d600e5a58bdb02c23152c00c55d042e486abffc1b9045215a40f546d9873e0f52364c6d90d92170a341c6830f21494610b9250affb17dc21057f383825fcabeac0432fa95b86b7084b2aff70e74a8357f9819a1242bfbc1c30eb20ef2bfac5f728095146a288712afe706f401657f18cf25a12866c37d21995fbe25684af0f1e5b861058502a23b12b4257878d22394b160e192c4abcb1eb42b396e12bc91d463a887550b855fb633c84b0afd7044c25957e980da5f5abf3c5f50e02170abf2c2c32b515f8e02680ecafc31ec434957df817e43b221ec06d087a02a2beec06d088202a2bedc12101e55f6605f80f0afaf011c05457d5817e00b2be9c0b9017e12c2be8c28529dd55e613c957885db1a7417657cf8c8211629b1c031012d18862f6805d10ea188485a9362af9b49742d592a8a4c35a6493084b0af97159c9de57c984b655d4146883112155f1e36386d325e95f1637f8790a94b086404594a4a8e30324a3857bd80ee5ef2be1c6290c46170a7b4c7b70cf21674708c20509651c6e7088f690e355f0655d808d16755efe5af808b15b95ef630184249c23386c708842d1c255eee048808f15215ee62da85ad0c6d1aa635382fe8d4b1aa43528790af6f0c6c86a57b58bf209d2580c21104262a6a350cb931602022c646469f8d421a7c3c857b3842603540e944c38ea2130abd8c74f07814a5610f9294af5f05c40bb91dea453042c91457ad90de232c9da52638f021c6237dc7a524c51be637d86f90b855eae1e681fd10d61fdc31657a9880a4deabd3c7b5073e541abd1c21f2f455e963778718af4749ac09656ebadd605aa857c185215d5b5e08e86852dae20a29b0d23f224d18b610c93608c4f189c31655d181225742bd0c7af073e5c0abcfc7a3276918b63169136af3b1ea43b5579b882e4dea292c7810d1902761c79208813719c4435886f10ce22c4a0588d50a4a13da000c09d0002026abccc5d511821a5c5db57978cd603fc98f579588425b0cbc9c5ff0f215e4630a8c54af1f08f416856d7a3020b428a7d14f193501c60388422a79f087c1e54f6b8c2a19ac7b593ce91df1e74b6b44f98cd21e7430a868d11de23d445884f89ba3374479044f9914613e2bc6c3e507c2123abc5c6150e310f1ea2883c6a29f453c6245789814e019c03684b2a29f324464c8ac3229e31ea7b5cf6b0d195e1e213807109615e1603680a6a5db1e6c9769388af07192c23357818daa1cdabbfc6d52efb161c3b9577b8f1a1e1434957798c4a18ac89b522f8f3a48babbbc5872eeb1b8c3b952638446498abb9c15b23a54dde3148623226d05b69829309114620f20b3d37724bd00160b6800502cd5dc60fd84a69ba33c3c2168f14984b37446ed855718495d56664855717b153f62eb94fca87300cca1c42cd8c920b32b6cc79f2db15aee19496baabcb1d34af2564b8e06592a3eac37d0fa94b2633892c8a9bf00d4a6f564f8ea2593ab17c74d2c5d572638495c8ab53180cad453818eaa4e023e0c3e30f81211611c8844a40f4cdc90355b380da56ca699c6e3067d34c6baa8d331a6235a2699c373071a3512698c37b1a650dde1bb977106f60e3469857719a7e0dcc6af576f9b36365c2a88c06aecf44a4b9fd73f2ede5d9c6b4576f871a0e445c4576d9d62120c80c576b8f3e164a872c66521ca0fb2bb4ceb11f9a0aac7a7448189023ac2bb3c38b17515d9600b801f01515d8e147882d10d5006600c8021015120be41787f8aec33e9c7af827b208d48ee0cf923b07895d7e035973aac6b031c29d81c4a8531764020942884cf185cb1a406580ca099a8f8c5d5007e47c4362506da10241b42188e709f8b0e345df4f3186420d9a638c1a7034a31c2716ce2d1e620a1c13c8fc48bfb17f41384d359a6a0de45c6437798f632641bb8c5caebb31ec64c838f16815d6e1b28304859b17f416657598be65d462ef86349d4f5d441568ea6aea35c6474a4e999bce3a64ba88f9689571734218805f09555d5e5a18c7d06ea317abaacca718fa0ddc62f57538bbe596a74cc2b11d315d4615797409bcf5d446f34e9984f23a6279ec2af05623cf2ba8c2af0562382a0acc4fb02b15d3e048819e9beb37bc2168df4ae9b186c30c8bc2a91b086ca46574b8a121082322c0b70c8938b67168e1904f639f2751ce9704f23a8aba4c3a71ea95d1e1159196ae8b01948e257439bca09ec6fa57419d2e0a047454f319f160a047985739ae720e9a7c7c5d51f1d5cfe5a18ca7071e31f2b9ec33f2e730d2c19e4f559e663d5470d8e0904fe38327aacf55050a09dc7174f55ae723932799cf55051209f41418f329eab5cf479382811ea95cf614382791f455cee2fe8272ae7309ec7115737806e447aab1c2812ac53e461568f90ae2f09e4b8b57358d2a1b0ab8ac2792e29582610b960883431e343c4876d03421b3c8e55733991a197c64b572bae4a5caab47c78d2d1d5cbeb9782892e6309f47e0572fa04e0a047d0572d9ab60e2c5c95725ae5a5c9470b572d84fa0a0c797572b9f423d3c13c8e4aae53409c7d082811c955c9e33e91252d954846b8e9210ae4b09dc71557239eaa3e8c13c8e4cae4340647258433204d5c7e63d958f19293e5e7cb8281050e3c927cbcf4104f23e5ab8ed71d05020a1c797571d9f06) (ReplayFast.packedGroup 6 0x1e7c2c7562f87ca0f9c39c874728de254a450c2d50a9652a4bd385c100560c04c44894f07ca255c33487a3315216249b9962f129a251c4508952a95352a49d58958a953089ca5489430732465c16a98a992b619744ab54a987c60f9ca2f89510dde1e7c49d838705aa255c30b94a90b1d26d62b389b505aa62a428a895912ae62e430b893ab1732564c54851112aa141c49b8951043a55dc1c8893ab16f252c01183e100360f8cc5ac0a51cb162a64a580230b620f842dc801b07c6029cc53c6351cb126d62b389b50052006cc5498a6b16747741f083e3138227d4c558a4eb163606c1f083e30899629ec5398ad03dd62bec578a830f462a1ac57c79d0f3e2a02c56c4e30ee562ae122871ab14f00a400d82d5314e62a6bc680f0b14f0f841f284971d82298432e8a5cb14b089c8cb49b58ace00a400d80ed13696276c4e8a84b1472a0454391c714e562864c5945f1339627e06a936eb13b154453f589b873e4592c4cc79d312f185ca52589587ca0f9ca3b49b587c20f9424b8ec1136a266416a8a5d23ba035432e8a612eea27ac75ac2451d2928ae51585570aba29e2515c9a10a9e267a2b3ceb5147262245198a2b0ace23d451f4567b12a3ad451c8949145628c42b380290036349c4c780ef01ae157c76a58959d6a28e45158a310af2198c51f589381ae4952b0dc3e307ce1bc43778a0728be28d275aceb5146e586cc4987990ada28fac49c949311228ccb0d854b0442624cc428592b127252451580d914613ad6c448a33145628c422889490052006c1f280f101b23ad2b0dd889146628ac4a48a310052006c1f293b7146e61ec4c780ef2c3528ae1f283e11456123ac42c8c90fca4cf2b7cc17909d95796c3d8a369457161401483e100360f94076849293634d1c01483e100360f94076849091eb28c44a4802900360f9491e95e5131e03bc51b80d72df122962b4987a8acf26c4c448a33147619a44a4810107c20f8c8d18567147e1e5cc429893025a4c7c3f38a2b11ea4f0c3464567947625244528a37310a159a452d1a3129262144524e7d8c2e5412452ca3b311228cc0809891147239f494b88a50fd204b4c49c21912d139f651d802b004616c401485b900360f9c2288a2f0afa144451586350c3239f473dc51d1cf56246110812d311f1f94464979e8acf0f941f3962f0e9a263c2a0854b0ae2159c5188a3901ae46c2c44c6853111623650d873f31174b1451b588987c60f9408e84b4b10f081c10181eab10b25244b4808b1361620e10282d0b1030f8c1f28679096961fe7ea82ad1ec561f633c84acb0f706e499b52d1a67a4b449824775823a1dd2c3cc2f3302961de0d282170f3e25d446388c3118a240c42c8803221a07441858313273161d611381eab0db61b4651587387220e345c85871985e0e4459b586fa80a0d92c36cbd12bfe32a2c35c2f3075150162ff87092809227e44f92c8b0d306942ad80db24a1619e2a68c50886f186c21b57818f525e02c32c0c708dd618e29c84ec98b70e041b78c5ab0c3060c1be939ab0bf5ae4b24585d8712311ac2dc3572bb9616619883a8a7cb16b49f2585788ea407a369c5d30ba2171c7b746c78d8e1b4c2e1585599960e2462a5853818e0832a34c7af28d1609e15282a10c9a0ef2bf6d8271dad580621485b508dd14c6298858a85df1a5c1775333807643c62e585ed1a5d14ae2ec933289470614b0090ae890f0e440c290f1215d104633c941e8213044cbf6410588a2069c89580db0a561dfc3a18745090e073c25d84a70946174401f810502121042c28cf5f05063942c27c58909316136220937aa72757a4463888b27254d8630c87a326c158a61109628ac3f1c24b0f584b882e5faac22c015217d4006241984520016126325853308d9611e064864f05495e0e2999782a81f173c34a940f2e69611624284d920055e2e377978aac631ebcb1852618542045c930584389ca07aac20c5b70b5e18da45dc6a7060922862288747035e4b3c29788bb03ee228425353ed8d2a050c9f641bd837a13142a155cf859209caa39c22d017e459c34095ce90db08940f5414ba7ee2f0a097c2c328e6052a094c12903ee04ba292c79d10d621b448188f10a4a1c62c1fc183101960f610383bca8b31e6c0d3855728b160ee2a684510a5d4d36381836506ce0bdc1d4452f8b264d34297583984fa0a0438c56578ea6595ac1bc74f22c160d6138826f0b6a554abfdc2af1fb14eae3da97fa85771d0414a82bb03f607f41d793ab069160ce2c48772ad630a8441bc0c12d610aee14a8741057620e441b884d10b64d7e9af8348b0630e34904582f87325722969c21325a560b6c1689f70722312ac16c3850712329ac15c57b277928be5188a2f005925be4b7896d005960a6c14967f175160a61c1838f16c1315e10d8c5685db051c17658278906417ac12c78f2ebe0d92aefd5df0419424684880dc9f1f172c7c755bb871a56eac11cbc3071635eac10c38b178d607e32f86631bbd60762da85ad0c65606e2dc85b10c6560662dd85b30c6518c62da85ad0c615e3e11f978eb02f1edc33d8790abab0624aea98158dfe0d8ac09c2f506bd60462ee85f7087618dac07d32903cd178e02a85e3080520964128262a4af1ca492b580d8436087c550580b8f3e5eb2973c67125cd602602890be816308dc05887beae8b))) (q (ReplayFast.packedGroup 6 0x28c251ac3e511264edc5194a0781fe25a6110880da6d2164a2bfc60f131e20342bf978c901b183c4c7857b0c1e263c5188d270cb628ea307d53b01a627448748a3d2c361e54905860f11b6216c9d8460f8c1e08444b4460faa760f9c1f28a1b258a28dc0d390e9147a1e54b0d920b0f06183c4068a07238628d2503c3e307ce517c503818312d154ee1f283e70e826232905c0d313a20f8c1f286670ce212b451950e98c1e144c51c879921d228dc2848a352d36470e0c289688c1f034c4e883e307ca03fc085860f129143a62848a350a2628e42ae87992386034c4e883e307ca0f9c962856b1436150499b81a50f1a082425a8a33021643a44b451c39462071c8bdc3e107ca3ad6b2a912891270f8c1f2987c8c1f5b2c51940d38c1e034c1698a3f11260b5c0694e8f945662744d34e7d951227d45408a8712fe597c4d149c5870a0e244e2460f81a60b4c307802907c2006c1f289b5146203d489449b587c20f94450c583091d183e06982d701a60b4c3078a3f1127197451d460f81a60b4c16b8a3b0ace197c51845818ade61ea2b3c3e107ca03a42c4849685d70f841f284971d8228c2069c5c1005616c400d8567136a224c2c0834122f60c0416a91c301a642cc4fa80290b7e006c32e82eb1405034e06985c1068200ac18085b1003642cc01485bf05d20bae9b98589054e03c475342e99d6a2702069c57b048a39f401183410b7209d42d8801b2166170401583011142152cc4483d707c20f8c1f285851d1e295452e8a5b020219a411087a32a76524474a95471e8a3de4797860f01a602cc17582e90c825d128e1c2d522f622842a585b10052006c4c489a3216603b44c28245238615dc4d0920b11921f94c5c895ca3870f841f28e8f133145ee16a91c31142152cc449603043263044cd89a713461e5c4c2808b314645ec1cf89a4b1832284c4497a731823ad410c808b0cba29b4c5d8a8ab1832a24331858514b9580e8e1897f0cba260a8e1c2d52c06257445082190f5e152cc4496031336268c8e189850db2022c4d298bb8f3a45eac5cd8891336040410c9897825a5d060458984ac0700a41f0801b07c60f942c497a701e2468cc0d9129089a396452045819126159c4da88a10a9600a41f0801b07ca1604b0197410f5e62e4c44839905aa470c1ea574187c60f9cba0945f07320b54c4b89a3138229ccbd395070116061454391650f260e4496f8a80b12f6224c5d98c11336298c4db97a7312e29aac60d8bb1d6a628e0808219011604b4c5187e51192164ac5dc7930f2e541c4d358a3820219a498f917b31465e9c8b28a82b14726844c885171349470e10c8227045e266c4c289a12386268aba0c2193112262c5068a192f4e285c3ca89ad011645ec16a8a14a2f70404334861722f5580e2b389b511261604b0189650ace224cc5d8567073226d401485bf2a0e1e1c3c291dd2d520a9c7538e7d8052006c2c280f08b031604ba098bb314639f2c5fc35304e9628e2e085b1003642cc4b2839d1306258c4af89810dce628ac5ec6b91ecd628e35c82451ecd39f6450854b31120b54a8391650f6a39f41f183e7151227d45408a871382285411086b9070e517cc514e7d8cba29b45428a8b1cfa2722c5dc2d5134619744d357418b02580e4ae802b004600a41f0801b07ca1624078912912dd4b5e9d589648b03228401483e100360f9496b960323461604ba0839d3173262c2c480f12252282aba0d8a51312261404583851c891606450854b134a46d42c082d50b122a0cc5790ad14bd580e96b88a10432152c1f183e70e1a580ca2f8587131226744c28389030a022c0cf87f7118e5dac2bc89a0ac07262c1d298a4a5af22842e085b12c065d0438686e725ae468c1c482190a9662e4045898522fe15ec4df58b98d72395a96bc389043262241f183e714da2864080945f14ee27240c2808b25ae067aba0d6031142468cba0808b236a62e44c25741ae8226144e298b9a75626b2ba0c5b1003642cc1228e0eac072284c4483e307ce262450189ed13ca517c4f791a31356580c9d589f6ac07022c10c83e107c61e541c890cf2c06181c22689e89127159c4da974105aa224a512c977258a259a50ec3e507ce28749628a469127228406a81c70052006c07682130a9662241f283e723ba224c534810102561f8440197b324aa069c51292c514f5224e45080d50426152cc448eb5112619745368a29020206949114eb58cba2722449c3e707ca4b144508eb51142035475388931d1a0b0c8b28e9d073e09e48d1981b2e853ad606a8eb50cba280a449c1c707c20f9444957418ace62e44da4ea3ae820a1c75158b9838e0b54014801b01da15e4450854b234662e44bc89bf01aa022c6f558b981aa496c6f5897f011627028e1c1012386482ac54c3e307ce060c0c2962f942655cea2f8a70aa03295cc1f945f14152286450895505aa255ca80857d0cbe2532a80c95712b615dc32d894c9143228416a89569143228449c82170a961e8c2c988c5100658bc4a383e707ca4b144a981a70a9655cca80562f8a9657c4ab9c0db129a19742c1895aa9532514a2f8950a8df08041ea48a1b112253c2a585c1005600a400d83e507ce089ca548945114225643cf86f105aa255c33498a91186235439c962f28de251c4a981b70e7e0ef44ad83010b1262940789572b153) (q (ReplayFast.packedGroup 6 0x4f320d5c15b02f2066c0c1898a820f08743cc830707ae0f841f3884d020e12fc0d581830de21f54aed915103361c5411c81410b920a042f6805d02b600cc86d84ed0fd6152c85a9153102a164ca9082ef1186182e33793d683571e6408384bf11620c1c1eb83e107ce262c494817909da152c2c2856f141628440d58143006605ac3f587ef114e23f425e90af29fe5e942f5940e897f1a643598714835708743cc8593118622dc1f183e507ce066ca53817f03f2283c94685070a061144504878f141a023425a81131289041e42688b1043a0c1c1f083e307ce4eb4083819b0306262c50781790a0e3c4478b842f1411041e10e879907ae0f841f3815b006613b42a585931186233c25f813f02d61fac8a981ab020e06bc0d682ef1252283c3df850701022822177c6f10faa0bbc38a41ab87ae0f941f392c50ade2634492898b0356528c8a844bf916e152c01983e507ce487c08392c50ade2634434898b27ae1c643ea983f22a20ae42f4814100b60a04131816b0fde209a083c3e107c60f9c5378a110a0e576c52384310866415a081c00313062a2c10e879f0206152c2c988c71186233c3fb88b1109a240c43884bf134e564c2b78a7f020e269c0bc8307035e28a43058a77275a184450c82f306720e64b40461191421e7c10e837d30c2576c3b2819b00661724a56460b835e06a43cf83d707c20f8c1f283e728be141c50c8a5306fa1f54c3095db0c22182c3b28697108a10c4219845320a512fe1f283e7097e069c0d28a7f258a28a225fc983043a2a2c3cf81030a96164c46788711186041e4c188a11516087408389e3013a034a083c7cf01fe042cc46410393062284545879f043a24d4001858d07ae0f841f183e709da056c0bc89a72b2a231c46287f71162200c7808eff223a073c25f819b03320e3c1c8837d0062034c50c89e328be29dc28c969b275a10ac08180ff020e12ec3e148a187c60f9c0c28183114112fe78083e307ca0f9c53f93af266e1504514820704121e2c39c878d23a6140c25a80d314ee29b425f89e2a23b269c1f083e50ab612445304eff934e3c0410e80cd1dfe073a782c101241d3c060d181a7266e29fa77fc0cd134e1634747933703460732001c6b10006260c545821d0f3e3bfc26d987b14fe3c042c9854d2f1a298277fc00315161e7c4c1821d0d62269c77f854b0b263c0646389031e093bfe77f80d313c63c044848f058eca0e444e44f018f3e08741f183e507ce232c4ba8a7f266e150488e81a3040e1e2c536940b0a06061453b47658f3e0f8c1f387649dff1e7c10e83e307ce0e3ca2587658e2a53fc37888a080073bfc3b284db000527661f183e7139a517c4ec4a2b87c60f9c4dc945f135921a61f183e70dde1bc4c5044bf830a1bbc25f40038d6221a400148eb8f0a0f52434c7990b1a0f8c1f283e70aba28ac4ae89a5266e150410e81a3040e08243c587390f1a12d4281899b133a061437784bf130e034cb1e838f28b912fe338945280070f841f283e71e021ce439f873b0a82267c4bb815d206241048258003097d1d9677f86b109b60f841f2987b0eca123c782476582b61e642c7987b0f32231446788eb10e262e410e886905c261d40db97450ec921a6b1e886914f962e6c3d89770e7e1d92c51c1b730e95a0604e82e09dff136c77f817930f61e6435880290b7e3c1c2a78a7d12ee0874b40838f01a60b844ed9875036e288414a82a51ddd5a061f183e7282a5a04c00ca6f28be2842782c54f0ab2296277fc4e31dfd3c06c00921b043a257277fc7990b1a0f8c1f283e71e023bfc7828f070aba28ac4ae93370a8208740d1820704121e2c39c878d0a0612d44ce849d1335627616c8954b11b256c45c8a6cb117160c07a58858cce12b2c1ec11309695d163a0873f14415956334866b2c37299cc4489dc9437040407f8a1aac0715ec4cd55e58af62692ae3c57b1321564eac985850b0e2982ac9c9990b06269a99fd33f279d551e3358a68a223114488851c386d2470aa9dc215034e0742434c73f0f361d921d6c86907594da61b492d112194c862ec95c69083175434b884105d94b4637f8360a4176214bcf51c387aa5a4251fc101147e27b4c4489caa1d31e64b4d4a3f81fe042c4a188b913d928f644982de94771e649274a399372101c4db4a3785e60d841af878b307928d61f083e5092528ce2e8959294631754a104a2f8cd619a450dc9d531122952503d88913c127462a585590a9a2a2cc4a8a7c84cb17c4132498f8f161db24a4d45f14e9228650c945f14ed183e2a6932085d700a42df82a526350b8617082eb147e00ac011802907c2006c1f288b90c1e228451748f58ae2625245cc3e307ca5b2a307c2eb147e183c51b889d8ada6252307c60f146628e41758a3f01a627442a6845126164c8444e889b143622e44618777131e4c6c149816c8eef44ac3bb89748c1f0bac51f926505c3034c17082eb147e008c00d802b0052183c4da8a2e8c1f281c3078a391292088406989d107ca0f9c06c92fb25a21f7c14a889b14364c2cc45460f8c1e0bac2bc8a3e8c1f11c41758a3f312a28dc4498a35146623d451c457f844204aa175c2eb0afe28e4307898f0a96153caf24a07912628ca175c60f131e0bac2c28a3085d715fc51c879901a6274417580cd1476281c4a44a3b8c1e263c0748a318cc6) (ReplayFast.packedGroup 6 0x103e2e085b10b7e0f842dc83e307ce25cc53a895114e629bc04686151cf6418a1f5c5c10b6216fc2dc83e507d6101c4b98a7512a229cc206c08d0c2a39ba1f5c3e107c60f9483541d187c60f94449851103a2103449c894b129e22942bd93470a0a254c4a683eb12a1103628887b711260f8c1f2969f27a249fc4cd89911332158c282899f247226720e8c5111126170401580230b6200a42df85b900360f8c1f281d112ba25ac4b88505114a15ec9a3897312ee25bc1f5c40708a2154c83441d18242224c01183d707c2006c1f183e507ce029428281d12c06266c531892d148626c44528179011a295453285531cda39e47338e051cba115422984bb09721034207803f07d647120e8c30707c20f941f381d11322571c4528179268e291c2768a4108a2154c82d8f1b1cda065c04590210a560cbc7bd41d187c602340e884071cc5074628283e5133a22942bd934714de295c22885531cd906b6046810104320614af692591165040e044802307c2006c1f183e507ce260c54589a7114a05e42bd8a7f09da1ac4288850514a629dc0818a8911265a7c9a38a6d12b602945308407011a114473041038dde1e7430a87111212241c45a88f12bea29b4c44912713c5022600181c702062a140e8808914c1040e0018103035a25e45418a5b0cde25543b289dd1172299c08586710a511d96337895505ae1974540466fb1520f841f1840b0a521e04b2a8a811126299c33889dd01a60e3c9ce95bd0c0e01ec046844d149114a63ca821131520f8c1f283e70a5229e42b593370a82068c103878b0e72140cb778a708a531e5410898a907c60f9c39f81a703fe566c46c8a130dde55ca205c10101fe586a0d6c1c70052006c0d680f503a315dcbc641ad8206141428883e107ca06b42bb8496835b00ac01180290b7e006c52f896f1482295ca4580d3054a477475341ab87ca0f9c5124103838e0226238917a8007000c3318102800f0f0c06989cf073228144d7825b22a1000e0448103000e15743cc82170b26230c42c800307ca0f9c0d581ad01a60b840e889d514b24b149d88a1e83a315743cc82170b26230c42c81d114fa276c205815b0a524ec4510461181fe254a294c55d0f32085c2c988c7120621343fb84bf14224544c3095db050226ea25fc39905e60ce2205c55d0f32085c2c988c70fee0f8c1f384090336529c0c1980088130e444dd41d18aba1e6410b8593118a200c1f083e70ad613b499b815b034607420d6c55d0f32085c2c988c510060f841f283e72bfe0e3c52f8a7d258a15ac513977309d906ae2ae8799042e164c46788710356553c17041ab8786034c0d38799042e00a42df82a5249e477479e41a987c60f9c506945f14c504fe1f183e72951041e10b8593119e0f8c1f390d9307e06144a48a168113040c003855d0f32085c2c988c51006000c01580230052006c044896f027e25dc0d38799042e041c927413f87c20f941f392c50ad6259c27681a502b60742083c0cd0046006c0158029146a25ba044c55d0f32085c2c988c51006071c2c683e107ca0f9c2388089126e624c06b8967258a25dc2c581a72cde13b2044c3e307ca0224b658970811315743cc82170b26231440188c3116e226c1f283e7222225dc962896724aa196c23e897f26120b5c4b040078206000c015802300520f8400d83e7000e25740bc84ed0b0a198c4b7400782061e6400183e107c60f9c10e8007134a05e4276854b0b0a15bc2c98a5f14fa231c461873f0fee213444d810714ea517c2838a1714a20224535813f3102196c543413f87c60f9ca2f8a17040a082c089850312b21e1c8e1937c811354dc0c18933043a0f5cc1d930b08a207ec0d481ad13c2129425380d30812102c3c08375069202244124107843a1e642c988c31136231c3fb873f030a041c3c086f7142e04fc535983b08a25dc209fc21d311222e44f0895901fe1f3c0d78a2705e60ce41b491b52735041e2c684ef0a321e642c988c711621cfc46183e307ca13dc25c810714d6621446a410788560c1c22883e107ca41f478c971320b1001e003800f8fee231caca40078206000c18383e107c60f9c083945f035612fc0bc84ed0a9616142b7800707c60f9ca2f86ef0cc6295a003c21d0f32164c463890311620f8c1f3945f07c20f9438c813f000e003c11a8239126224bc4958185294e42bc9cd816b0fd61fb4440887b28da24442288fff1f660d2c80b413f8f3208742c988c712061c5435b86b30e32230c45b88b107ae18443bf85e90cde4e6c0cd80330eca4eb452b8a6f243e14a409f8453244e05aa3b2c0330bd2050c86d87eb1102229c40a84bd0cda51b4857466f87ae07e40c2818114ae29bc90f928d097a114c9e646118f3208742c988c712061c5446188b111961844422866f033e06143b24845843a1e642c988c3294e1d9687e8a6e8c234eb43088a6e8cdf00cc465814321b61fac45398050c231cfc46c44bf843a1e642c683e107c60f9c434899d030a4e6c0cd807b02b613b428c82ef8a96164c463890327861c620d5c00306d20e444c2817923ba0cfa083c10707220df44d64107843a1e641eb83e107c60f9c0d584ed0a96164c46388c31206041c45b9861033e262c494817f03f206140c085850ade283c5058a110a061cfc946921f0dd2235422984bf0e2a1c642f484bd0d6e))))) (q (q (q (ReplayFast.packedGroup 6 0x25bc4bb879f2c8906060c283890dde000c0c082e10f42532c123425d8f564c3a123c21b0f420e241f083e707925334435886f02b6240c46587150d6213b42a585870af2475c4d04181860e000c2e0802b0302089c2c3825d03d6621c0db8303314a0f0c0699313048d097600181810b0e62b2123d1db23c907563ce8f6a830306141c483070dde000c01585b1003605f4859818104be0754108825d134107563778389030a0c1c00d802b02fa097c1f083e703361fcc3fa87fb115e200c4238909275a42bc0ea84ed0d62505438b879d052e0c7c30383e107c609241228247063a37441f083e5285a237447188a710fa51541f98f0c852f17ac2d8801b060e42cc1f08f131dd210b42e5804107e621dc3e282450c3d07562a585790b0626840ea8a5a84bf0f841f3879f043a58ac0cd86b10fee13b4463854b2ed506062d8801b060e42cc001816104ba26840b0825f030224e212fc75d04be0b644d1425f87c20f9432f89992b26123a12ec02907c2006c1f2851104ba4b6c07a9129133109764c883c301a600a42df82a50046006c0768939014a02346f341818f3e05840c283892e824b7a0b1c211043224e2001c0030302280c5458983071222842e085b10dce0f841f3816305c21e8432b821b134e0f24a66886f02b6232c276854b0af6475c542416382c600a42df83c301a60a940c085b10036000c8598a031516260c1c485c10dce27241d282451e6e280c01485bf0786034c15289e30b62006c859898300560a54514825d02fa089c0db83b9069a199c106425d87ce0f941e180d313c60a5451492c514fe272412291db11420f84276825d04be05844d38227036e079c3bf83c301a60c4c7a1834d0a52083212fc3e507ce3b8c76e8ee70a460adc945425d843a0844542857b134d058e01485bf0786034c152818113c616c400d80032166280c5458983071224d42e086e707ae0f8c1f283e723b627241228f571e9a3cd47a88f270d761ad414a8299052e097412f825b1452204c50c92c528be29fc53b851d09763d4c00884dd02c63b7a1f5ca090c2a28521e3c0a91cb1060600183eb05c2279c0c089f712c6086cb1e886f11960f1c4f985110a0a27a4a4589ee878f475c2a795ff13e216044c4418180060fac170879b13ce16c400d90b30b821b9c0c08981271221ac43787f71196195c4d283c70b022a0c6958a7c8caf00ac1f0801b07ce071cae1817d2d150f1e1f083e72bca13b4282815b14ea0614a8b41818f36060417883c72b410bc62e085b10b7e16e41f183e70dde1bc44b9945f12c9060635c879b07ae0f841f393892ce621ac433877d0dd61bb437887f71092216432b914d25da152c276815b2a2e0c7c18e81f9030208cc15685a9075e210c17843eb87d600a400d85b1000642cc2df83c301a60a9475380ed05b20f842e085b100061b9c1f3801b005605f4276865d0cc629742bb8e7c908b20944e289aa904b1c444c0838712c51c461c2839113ed0fae01485bf0786034c15280030b62006c85985c10dce00ac11383eb07aa1e143dc93830606423c32e89f487d70da4001871107d6198c4f547118e2216c400d8003216600a42e086e70efe1ae441280f114be0b64c0f48258b0229f44c083e107ce03a42c2895909da056c41289f9150520961e180d313c203fc10c83e507ce1e642a785931ec6412c82094a7119e0914291983f14551dfe01485bf0786034c15287659fb20ab47b347118b62006c00190b3005216fc1e180d30cdf0a947534667adba14a60118131147a617a207c7991a3110368ee8f5482070f841f18e5881130b6417040038006040c0448a5b0cc62a12044c003020602244d083eb8b0a5e320e8c7b92a0d06ae1f183e70dde1bc4b1741038112040c0e881ab0a0a0fac4d1840f0aee1032207c9a32f1a103632d899887d7144411683eb07c20f9c45281790af613b4bc6932d0d625d14206840f0cb62902207c65b14be295c51786150dde52ca206d78d0cc629720d5c5110112040c0e8802307c2006c1f19531014a06ac72c899083571034011801b014a1414044810303a254c41f583e107c60f9c45281790af613b40d5840f0436086417089571296254c4fc90630aa62532207c3e107c639644b5440d8a0a040c04481d107d60f841f395e5130226944ac8179043206ac27643eb8f2e1e5454341ab914a0fac1f183e50a5208240d58667096a29a44b8894f14c6290c535866b0c2a02344eb90cf071e034a0d5c8a503560fac358840f08a61034a59866f12ae18544a5466f81fe19bcc4480d312e2298ca468a428cdf277c30a89d288a7256453580ff140d103e45281ab0a52068c22981ef019a10344c08a5114ea25640c2808d0f9e049e3ef8126881b008c00d80a52a6217042d885bf0b720f94377897312a229cc522840f081914a6114802907c2006c1f295b503d106ae39c87410e7e5d14b3581ab148e254c53d8a7d1422129e30a90cc88a722941f5822907c60f940f581a30412467c2578971030a298a1f5c02300360294a9883eb12d629445278a451296291c0c287950dde19a408082190e7e23648cf88b511464eb429184a687d70f841f183e707d6103c203845308aa19bc04689570a522562337c3e107c60f9c4c0897f0a531854831851d20e911561f183e71cce1474732445392a629ec4bb888914f9) (ReplayFast.packedGroup 6 0x18c2df85b9000e16c42e08973043a000c44e8a6f0f3e1464082854b0b0e160c2c9899d14ae231c0d38903043a1e7c1f083e31126113453186073076576c515877d07221c62082c89d14de0f944da889314ae4edc5314089800e000c44e85c1004616c42df85b900360f942bc850514de14445228973011249244498951014a26c4531808d14ae11447354089800e000c2828511148a54c4923802307c2006c1f1822d3169018e003800307c60f9c0d58a7128be284c4bc837d00c60224c578a812caa04144d081810ff6242438c8617137d06064bc821107c60f9ca2f8a1303060f840cf807b0a0e0adc52441059426227453c81ab0b8200ac12389f306024dcc511874705ce1e0c42887d48113041410d8088820b0f940848a6706fa060c44e8a79020a0b5c4ee810b0f9e069c0d789a105d6288a082c86705b25124170409b8b0e0972031c97907c60f9ca2f8a1306fa060c44e8a7912aa086403187f326fa141c524406392aa102c42587cf05de0d1c0d782e526e6288a007c55130ed001e001889d0056008c014801b07c60f940c0831f000e258c4bb895d0dc6069c031889b116e026c4bc879f0aa2085c00788c5100622640d6968f04be25bc082983d12e1041649183d70209097e00183e107ca0f9c2c184ed02b65fe448e41ad92ba24dc06a889d12ee53b44ae409b800e0c7c4ae8003113a25dc01580230052006c2bc8511063a25bc2aa9265126e03bcb0c4063800622744bb81a70dc600ac011802907c2006c1f388c31002003c4bc857909da056c288831d12de1554031820f248d018e14c81ce801f1e7c4ba4007863e000c44e83e107ce06140d686e3000e267c108800f0fe6230c03184ed02b610240cd4063913a152c2bc976b14f1003e001889d063e001c4cf8211035a061442588af001e1f3c0d181a5144257cc8cc8a1105ca0df41a3400fa15e4eb4001889d000e24c418f899f030a060437784ef0eba0f8407c800f14f21e7c28c842b2b2a231c46587f701362994250810111b2254c34d83c904be4f140ad815d00c5026ec4488b90c22276a007c89d07c60f942888a472bea12bc5324007800606b40c2831f001e026c133800702c70e3cade400782c61b8c0c283e107ce0b8400387f30fbe06640cf815b06d213b48b285831342255452d840b01ae0492003c2e10f5e058c371818509de2274015802300520f841f3884b000e0bbe4d08955034e102c3e742678136003c18f800307920bbc17082d90456491c4d089bf150262bc13342ef830a56f204dc00f035a0c7c277800300f6026c3f987f710d612741e482ef0f42513a24ec163093a12ee3d0838f079912760b1884b0dc60614277889d0056008c01483e107ce0b843d784bb000f15e4117916509da1dbc1cc874f038a001caef81af2375026e03d800f000606b43718185063e0f841f3809b02c6127417084bb0af2459427683692dd912ee4aa808b137d12760b186e307c20f9c1c7951702b613b42a585790b0626844aa8a5b034e102c407880327a5026e0078003035a1b8c0c286ef09de0f841f383c905de1e8410d951702b613b42bc858314b622e4533809b05ae197c540409b93ba026c1e642ef80061b8c17082d931621464091c5790ee5003e00181ad0dc6061437784ef07c20f8c1f3858d0f3e08740918519001e097c1e4819b02b60bbc27643c986d20e3cba382e084bf01ec9cd83692e8e24320afd2012ed5048e2c681ad063e06042778003024610ac28c4123843a1e7c371818507c60f940af815b2b2a4cbc90188c71186097c1b4838f0fee22c445b81a70aa224741708199215e1ebc8cb820509ba1dbc39c878d225612d4b4d849d0246253a0afc21d0dc606141f083e709da152cbb5815f04bf231c42688c31272097c3e78297820203fc4cd9889130d097e0d181af131a4664af982e50faa262a0afc21d07c21b8c1f384ed0a965dac46388b1275a12ec25c879f030a069cb4d821d07c21b8c1f384ed0a965dac46388b1215e160c3cf875d052e24844a680632d1a0e3c17084bf30d2251a031c063043a061437783d704be471cabb815f0b920754ac586c2852f0874bb588c7116242bc03188c90fca1e7c3ae8a1b0202035c48e8297238e0754abb4297832e04a20eac5c9110623ca0d6c185063e0604001889d0056006c0be898903aa27c44a181ad13e61e7c51f969a83ab060418f801b005605f44c486ef030a08440d689f3265e1e7c49380030eba0f5c45c89ed108a097c14b91c72aee057c0ae856d0d2a17244f886c32b165a6a0d6c00307c20f9c3d6857909da144435889e9035a492c4a141ad835a27b4c448893139607544fa431f8302000c12389630792000c1238587052e48f44f94297830a0f841f3879f043a471c90186b12bf1091e2c383e107ce1b8cb7c4181800626d40018307052e060418f8979048e62544bb8023003600ac014896f0a9a0f243cf858f118e240ca7f86b10ee50f261b498a513cd0c7e14b923d00050a5e0c08003048e0c1c015802300520f8400d83e507ce05f44ae84ed0d620a5c4bc8511063a3ad44b7431d92d6008c1f0801b07c64b6c4d880a5056f54c472c42998056008c014801b01b603544b792db126d0a5ec4a8977060e1e7c4ba88c7120653fc412895e848f0604001802b004600a400d85870af2160c2b6895d12f2)) (q (ReplayFast.packedGroup 6 0xf8c253886b0fee12840cf819d030a291438d831b1cbd1286250894b011626ca253c2e1043602941e244a18122023449d44538816000c00d8023056e02a439a85b1073642cc1f083e312be25acc5589628817000c205851507af27044bf80a5004616c41f085b900360f8c52780a90c6a02441eb8e4688171284001840b05e2476cc4491a307c60f9ca2f82b708a6129c22a8091097f023c49b44a7894e25aa205d1a307c60f9ca2f80a50b8216c42df85b90416620415b8453094e25cc49b897112d6023c20544a788aa0244045894a88a7468c05283e312be24ec4d98a3908a51286001851507c60f9ca2f801b004602a48ee9549014a00a42df82d7054a476c71984a12e5626ca250c3e1093a10bc7958a38893b02941f1901a88ab02947254453811a3922206c0a52bb1102e2038e4887af39242168e4c814b0f5c05280030813144c4bc43d7a4d2102406983d7085602941b480230b6216e400d91db0c6a02a4206895e8813034c17091db00360b6401183d70856029c052895f23ba5c921f5c94b043e1e9c2cb82971192290c3f2988910e6274a1ebc0a5056e25aa052c31d014a0da41eb82e104360e2c93389be87af0f0c00182e107931ed41e3c22b07a90d1e2878002814b0adc052431f8f525c0a14bc1012481029601482970b7e0c7c1548023003602941f083e3068e26bc4d989a9052a51821a3c31f23ba476c011801b014a5c9218fc023003602941f1988901a60f0c1ba838b232228ac49d89b3080e0234731431d8a26000a177c30d10810a662898a48852f0a5c1ba838b135a0a5c1c0838b13560bbc14b838b0436000c1b482f325a21bfcb5583e707860f9496283ab053226ec49d89c90e7e0c744df854f23ba0cdc358921a863b000c2d883e10b72006c1f1851705ae52e4c5389b285df000c37f829707020e2c1b489ab2d5627242078513137d0bae0d3945a856f1454001429786d2000c06982e10f6a0f5411582eb056e0a5c49d80ff13510ade00187b507aa080c8ed82f0852f0bac1b482e1056e000c3da950707ce0f9496291651d1e0a5c1778183137e0f9c1f292c5139243a44dd42eb86d2034c17082b700061ed4a8383e707ca4b148b28e8f052e0f541158203070a0de48ed82eb05e2251407f82ef85de284a178c6ff06c90bbe0018a19142243a42848185141d0bae4e68a3713950a5e00187b507aa08ac1079165134e268449c92f9052e23243f29896856f000c17087b501a600a42df874f07aa080415283be8533476c4d782f326d1099e39e873b11a1097e35b86b32ae1001e003954713ad091e1f183e7241e60fcc5041af87c60f9c9079500835b1e7425341ab84365b6a0d4c2212c5203649a941058cd219ac0d4988913b1001e334867113bd000e001800703560b840828a83020f15e49de4105800e000c0838007020a25640d68a6b0356034c4f089810432000c44e8a7d13a24c2c9a88590835b001c0d580d313c204144ac9315035d06ae0038981020a256410c81ad14d662244f081ab1506224c2888a8714a249cc046886f0fce21ca0d5c105000e06b422981aa835f224c54341ad800e04144ac8101035a06ac54141ad800e04144ac89810006227453e802300360f8c1f285790a0a144453a8a51014a023420384551cc106ae1e180071302000c44e8a7d07c60f9c3d3958f2d22279ca2f824714ea5bdc4d24105800e06ac541810513c2034c3d396e9119e21c44c0821d079506ae9328002820b001c4c0821d020a499c1704107936a297a082c2b5005216fc152800713021634001889d14fa22e4535810b020e091c0824107800e26042c68003113a29f41f183e7020e0b64c52931b315e0e94513945f035e483c53a4107800e16344c08003113a29f4082c9a5034e154408382d9315d02262c184ec80c7186c1bd96e2800f041428385b10b7218dc04483e3020a0f941f397ef000606ac4da868928be018c3cf8007113a008c1f0801b035a029412f8e59118e230c4b5894b148e28245218a411206226c1be86f12c2a57acaed939726161c542e48084835b008c1f0801b07c604841e3896b053256520d5c3e307ce0414a2f808900c6001c001889d07ca06b4a9897ef04ce04843cf889d0056008c014801b035656542c789770aa215344ae856712dd06ae3cf889d07c20f8c1f283e7118e230c3fb82991cb201ec0d5897705e225fc4b886150cd2420483d852111a906ae44e83e507ce61845088a1507d62834840907b03561474505858321050a66461889b118e240c3cf896b1412290c0c1837d0de257acaed939704ba60e4019884f110e4b22133c79f00460f8400d83e3014a097cc5b8e59118608844b58a4f148e2824521889b03061bc433481010f9e149c46a425fab2a58a449b425d843a480a0d6c507020b02241f083e3020a06b428c981b089906b60038089000626d452b8519089601ec003810514e6022403185bf0b7216c42e08973043a000c44e8a6f07c60f94aca939711921f940d581a92d9612bc919895083575654461889b276e114494b84db20f607f4afe907c820b022403185bf0b72001c2d885c112e60874001889d14de24bc3cf83d707c20f8c1f28105136a224c52b8a630a9a4edc22885930b0e419c82c88c3133a146422584dd116e44ac83d8f190e8a1d0c0c0c5cb29f217ac90a41058112) (q (ReplayFast.packedGroup 6 0x12ae14384aa8d77084487746b786fa4df235ac7a10ef119fe3c583668ccf12642b9846e8caf1744332461188e207bc0f6909709d63b022e0c45102d916feaca85b986fa091c46342c1a4be44f416045b18b064c4a2d1c6d50751163e2a8912a8b0304d475345679f260ab47944529844e4c92293ce35055a383a291d0ab0a431e642cb450d8442022c14b44bf8f561a4a253c1012f45128630b9046893b08ec11f84559fa60ab47af44538ae21dc220ac58924e11036222849288173a8cba18de288131cd431943eb823a1a14bc7419d82c2022c0ce43e7a09e3d8c1888ff887cb080c1ea43e38fea1fe440187e521350f8630b8f6487af035474643499f5e3d9c13c8e56868f116c960431d8cfe0b42174c3992a0d0b8610b90ee856f1e2c3c3946f07790a66203889b115e12a43c0958484a7000c94880e52651091e37881830fee2134481819b0faa1c540ad93a883f31a1483b41af8d2e094c360413f877a0ee4082c64d29a1034e16182dc814f168ca6d40a58092029a03fc0030ea61d5cbe1402b9d6e008e82281cb1e05006e0c887092b7d001e16c83a68007000c28a801b068e00ac003800308160b84011839f135602444f4402380560d1c03f840b01a6476c170801b094216c42dc86890c6a4774799974705d1006e8ee800700fe1a2405280030e1a008c2d883e10b72006c1f1810501a6476c09f82b70c6a02a47238e491c1a3d5440c8e4c827f0414170802b068e01fc3d18007014a000c1cf839d2bee2792082c40b068d00ae001840923ba001c03f8689014a000c01185b10b72006c4af8963056e18d4054840b12d6034c170861923b60e7cb9140298baa0fca003c07f014a000c2e085b10b7e16e418e800712f2563c06982e112c24c5449b8029042e2574284851511724b5c4b9896b25ce25c2014c00700fe0c744bc80a52b1e034c4b09315126e00ac0118029003657a432f88c3118a19744b788351006260c45c856711ea25c44ae8977260a0abca814007863a01fc052834901a60d1c10e95e9118e230c46288cf0fee20d440187a3000e07f40fc8183030a04144ec93150cba0afc32f813f11420abc0d795830ace091a003c0a525be000c00385150941001e8ed807b00fe0874af488c911e216c400d830721661a241f083e307ca5b2c14c80070d1a181c226971d13650d1e18e80030a2a0d1c524434980fe029400183e107ce1e94ac7821b31525334b28815b0cba197c54295930daa13b214cc29908a50d1e21580230036103414cc0a500060f841f1807b1cb21cd424e842f2031061e3d1825c82070894b6e407f8532105403f8103014a0d241eb834707d6034c170845505b225144a8893d126e061c12d968688ab1444c4e43eb868e000c1f183eb2a920b5c28b84551426277412d84a688ab0294111920910d61fdc4268455141e4a7c4b24455814a17042d885bf0b7211544b9968912c11156052932687d7000c31783e107c6468c22643d786920a6420a807f02060f5c22a83ea894f029400183e307ce299c91488390fee21349d98a710dfa140c4bc817f0436067a22ac02300361036054845287d7029400183e31412252caa482d71486274c085867104b60b0441c8835109a219c9d988cd148a143452443d785c20f5c16c894a87af0b8406980230b7209d400183e100360f8c16c8945014e24f422a825b0e6a38a4717842d1c4d0d261a48a4f0532255c0818a1500fe02940018023003602a44bf83d703060fac170840d04362a040cf850d11721fcc5398a69115e561a1f5c5b10b7218d4001839f31650d260818a15082a01fc0528003068e145c539897f15021bdc0c3939b0fe61fdc425886b0692096c4ef88cd01a50a6615b812100fe008c081801b014e0a642298a088533006c0118121014e105403f81030b7209d405284a707d6388c12d89d30532034a1f5c01b0046048405385b904ea000c2e0802b0b621cb414c80d305c2274c1cf825b060242cc4f48e311c120c4471042998242000c1f58298894f01fc00d80230242029c229c0a500060f841f18e590e6a392a20ac07f000614541f1800300460f8400d89b30152396439a845488170294ac7407f80061454081840b00fe0f5c20a849d004616e413a82d708a614841f19549097d114e05283e107c63e7c2178f9c882b008c2dc827505ae029401485bf136628244e9825b23ba0a947c88f2680ff102c01181030b7209d400183e30e6a114c52789b312d6282416b807f13a6096c20a8fbd050e477479644158206282452782d713a6096c1f195491486129c7e085cb0829129e1f08fb4882b096c05280030e1a17ac30e88dd2452220441c95690829114e00187350046040c2dc827507c20f8c229954905ae129c29089b7135a26a4973850913711486048896104b6259225fc0030a1228e2253cfb92a3a10c47d8445392fe02444e0440b8942257c25f896a8207000c205839b073a0b841f183e728be029415b872d0e6a114c10d810314e627045278185012248ea081c01b004602a41f083e3020639644f441038b62006c85982e107c20f8c253954905ae040c72c80290b7e0a948ed821b014a0f941f389b3148a274c5218f97030a091414a83c5143a21bc433940b106a48a41408f890a463df2081c21b014a040c52281852475129e170821b0b62006c85980a507c2) (ReplayFast.packedGroup 6 0x5ae26dcc64b0f2134de14e85c29a5f1ecc2ce47278b5a542a38fc71f0e4e1e42695c02503253466353909c9a2714040c941598412082c39d815922851c9639287330f213436a6885ad222933e645d83389847572428c4bfd89b21252216d02f208e10b481b4bb7976e05aa557c0370b961f62543ce51150e411a545c6f90e6d2a2606d80d9155d2a1e2189036950b12c4bde8e5894e738947d28f991dd629cc7d74a8389fe1132540c823225129c6538878b063d29fe05e813f054129f605d80ec83031a5c0c04a7b9d0a3acc75e8eab29f646e40144a79803a5aca53bc601317d29d605d964c94e700dc4f54a718dae29be3d4876c94db09d44908849041929ae284929294d30824533c20503d529963c587850e6d298e0f181dd0419298628393428b3f00dc02e859e94bf28ec7724931817a193c8c0893108dd2976b9c83a88b3f025c8a387d30b3e510252dc193041929660a197b694af0c6c2954a27944e412252ad0371ca210bc8174a538b9634ba528cf650866383a527d3872d4d292602e85ed2865291eb5c80f0948b05340164a43826e04c41064a418ba6171c74b4a3f8ea228aa51ec67126ad053e0a7819294770c5418c8f8482974fdcb02814a94731edc28c4a358bae00f4a474a29a24611ba513c31b1e0528563538300889313645138139142a11248f94a198a7e28aa505ca19055a0ac475244498bba11245178a290f1617d444a8a0a945f1a3cb424a29889228a43c28691112a18e2514ca27026a285400e93fd0f2228a424a8a2b8c9611ba514c7910a7e1252513c4490155289629e879094470edc1544a218e9a071203fc07f0f21287e34a9446943b00e4a5646bd8d2a173c3b188d3102a239c47c86650d7a1a24ae0400d8b9e19041ee851d0d2a234c2d488911156003250dc92708c6032a50cce91055e3ce20dfc1bf037706ec0164a17a17e0cfa50ac049089202a2507c5dd08925fc40248a0e942741c4b534a11913204ea21bc79f0442023c21b4a0fafd65e2215bc2f3056d28368d7849294171774224863694131cec1684a078586611a502c209227e425c33e84b29407172485849f580d2027c4f9c067123d27c609c820c93df17548ff49ed862653ea4f5c8c122e600a24f4c0452afd279e3a7876e93cb062c0bb952c93c704748bc49e18f3e576c862986093bf1bfcb0849dd820219a498f49db844e47d24ecd5ab1b12275e3318da293ab11ac234864b0a89274e352815093a3010ca6749cf83b255fa4e6c82917dd26164ac84248de7308c4c244b989721bcc27b49cb8b6e16bc31a49c98be220524e2c5af0c652706246953e936b17544da49bf8642093a4ddc025054d26e60099316936f004c13949b5862647b24d9c03505064f824d8c37d06f650424d2c283285117662ec8315134926be4d7838506fe2e1a4d7cb41070231ea4d6c04502f926ae2fc86349353527c23749a78a9e2f5a006d7cf001a60124d2d5e125aa4c824d1c3132f31268628a83a6933f185430c8bdc933b131c00b90be82d3437c01f816893374c842ec92d52bc1188631094c09333042cb1f92e8932360a46b48b89071233da4c6c17930e9262e654854f194126260c2825c930f53dc5d14985930630642a78c10930715442ae8db89303258c68a497f802650f2093c219024d25e6299986292ef1e6497046f7a59e22dc46196468d8f06e437b84010d8d0ade1cc82b72d520d8c3c283e492e70e7cba34971802a451236dc04319dd1b2e36d86cb0b8525be3dc86a492d70b6447f49678632065c9f643f58baa11fc3b187c907e92596a4483048e57176c39594f292c7343468785531a3d258606a936a92bf109c72c488583060614442495d90065eca4adc29517fa4ec23ddc7bb250125262b981b91291256603a951e92af1e8c93b495581ae44ba4a9c6d50f521dfa4a8c0d52579253e3d79496929b21f40f4494b8f0a1e3403f86928cff59ac17988490cfd25261129216928f11b43258770928b017c8e249439f8e0ab47a14575844e1ebc0dc90a70aea476249ec11b005924ee2c1877292730394aaf4937ab5220a4bde4935834e085c2974413a83a104a499c0bb2d5d24c69e0956f258924be3c787890e6d049e0808185011a0a640934885910a0992496c5fb2f251b1e2c281b90dee116c07584908007000c36346c980061b22495c0032fa91d4600187509253000cbf3492780065fca492c003301d248e00197ae9243000c99446278006189a486c00326ed1be600186f891eb000c96548e380065f1a468c0032ef122e600197c28343000c0d048b380065c02452c00325e922860019534913b000c689489980064efa449c003274d2226001934e910f000c8874883800645f243ec00319f121ce00191ca90d3000c69b485180064562427c003226d212600190a88317000c0c5402d800600b22e1c0030b85211e0c295d8908b116c8b34843887e18d2420ce8b055e3c92412c5512681206610d923a8ccf199c249481380760fba407c2171475018e378806290171e74bc547f5843a4d82310c27d0c411dfe3a696fa8efb040494a46eb8f421baa3bcc39b30f11d5e3d396e88e8b17647c747438b9a5f4236cc7b50db1088e111980c8e7b0624c0944c38ad6130a39dc003093a477a38bc1852bf51bf610b880a8def15ac90346edae4e5faa375c38f2995)))) (q (q (ReplayFast.packedGroup 6 0x44a482994e502420a9405780c5041a05fc81f902f007617ac2e383f110ea21fc43b8879111e1f743e288e701ba18740e38b29038e0f6c32084572f9e199424f851b034e0bac2ab858b145a3594842825f0df9418e74a8f6d1ef200ec1f88641016621d443f8879111e1f74473845901ba199428d81c70aae162c7c05059850e1f627f1c46f0a6a12625fec2b11d6d0c265fe83089fbb031c493846e86130c2472c8e1fa2e241a470b8e0988623e0a184c42d22e23a9cc23830897fb090c753840d308e0c24216440d84860ac4206496797fa100a206d0692c4e37c2184c42b2b3a0a942d68bfd27f505b6206816d06111af6019896682db0b5c0b6984726690bb623f91d082db05b417686230c5e0424ba5416d85da0b5c3148623081a552435e816d017e08f48c48a3f0dfe45d20b6c40d05da18bc35e8c6d20d6552488b812105ae611cb8885d3055a3f7c2938f951fba017c13c816c98db1224a9f46bd855a0bb43d8840d05ae1a3c35e823d23121bfc03f93e91fa51af634782ed0c5e10346369021055a3f747ef8f952a7e27042f884710d7931b6347906b05da103488b812107d21ca439a90212e220ab47f58fcd1fbe149c02f8fe4949f0a5463642ed85da1034184d1171ebd0bb617682ad06123f4c238840d02620b5c09b943527d201cc5274309a66a0bb4831840d017a0c24027813105ae04dca1a93e900e626969c38e0886130bb42069063085641ac16b918920b20b5c8c4813702624fa4c2d91171ca20c2480789a5205d0bb6831844505d938261fb80f48a0314044248f6a946704d470449d3826a387a176d0630856103488b812105da04d42938f5f055a174c7f18fdc85db0b5c831842b081a445c09094d127d2598cc23864d05b204d48548f6d1e5e385c7bc805d02621a4409b917508ea28ccb5e88752e56454c1d383a9069e0d04b0f830714fe3d1417681c313a63dfa854c40d20c60b5cc238135085604842e990a9226642c413c805d284240ba858cfb508ea3efa854c43f085604847288fbb1f4e09e4b5e902ea1370ab413c8166a12f0e441c58d5e9fcf17443b190e49fcb0a0c18b90f89fc755e47ca416d991e30cc8a3847502d91af611982ad1fbe3f9c7f183db0c82137c2658feb0d7a3f92844cf4f055a3f32831c40d222e418c22a507d9fba0ab47b6506b826a1032831d7b9081a0b5ca68440da0d65bfc20686290c461a4434782d720c608ec79d90bf0026005c02892a10e521c8439a8e6106ca33e283ac64b0eb5418e8318ea6a0d7418c206862929c63a9a831c2d70d1e1a44831840ca0d33dcc1588ec8a0cf19341515063847e18a431187211cc20a8c3268894881b103482950579c6a0abc6f550539d6e0abc7e950419f9a0abc7584f7d8b861c0c353967c881b0b5c20693f10d2242fc00a82a5221616f479d954b25221934b3497b90a0e3daa206d04125225bfc82982d7308e042411f86910d1e0b647be86250c56103422291292e7e415c116813b2d6247a4730864d20960d3c1de5057b08e103422291292e7e0a4c82d904b20b2415c7af505b98fa328c64e9089186941663158625047e1a44347943506a6007473082a0a0af0ac46f882791d413f1632687909f833f145c54f7daf720a8c1529643003a04eca1a822d1f823df428c504185ae112c820505385b2413e4b583a720973d3c1588eb0a0835ee4acf50218e421ec411f807f112a1934a85416798f6325464781671865406e062802c9e83313c6218c3125ce313274bce97055e3d0280bc2a11a565ac27ffccc924d2322a7eccc5f193a30d49738c9e9f830ea46114fbd8e1206441b283212c3d3ee66cf8fb3a4d235827d8c42108463ebe2d5941a9f3b0abc7e54f9988ce4fbc2344f9796762cfc1c18b4c9f2331645a78389199d37d6270833e8e371c6c1588df49f1f2d0c6518ca72b1231f27c4c01325413df60c8870905e60d9a7b5c5f50e153d5e03c89209ea70a8c15085b52d393d463d5876c9e9b1a7c353833c9e7b1aac19b4f39a862000279ac9f716c24e2c6874a5f9ab6563c6c34a3b94be28ec18b8f229e6708645594abd87220df455e496f92de1a7c2764f2b95a2023464c4f278e060d9a718c69f1c613c9606282a69e3755048984f198bf2422c5364f178f3a1c62789c79f0f2a376a6eac5db0d3e1b9a499c04b126522260868888984337542ae854f184139863c8910b1cc13c460b9802c8ca31e2c3284d759df6408c814901921be4884a064bff9aea2ca40cf87f7118e44045ff46518ca21c0a0abc15709d93c36b5c80f49a5700746954f0192b210a277fc45f09613bae10e917e93bf1ed44ef4ee787ee1132771c959084d3b7e845826e9dbb141c2144ec7a65e2b9275fc7030f213ad61cd86cb0e6d3a965a18bd102c2312a735cc970cba326a6face6b1bea10ccb844ea381ca29b2747d6a703253a2e2c584c925890c7e37f839b063d39f65e892f318d939ee1ba8c689cdf466c13a4e6d8f22466c38182749cd73afc76384311bd9399e1a987909ccb08c41d38351041939863a985c28e0b4c3438285c29cbf15745f24099a9a60262726c04d2ad51bde2ac86f69c8f2be43318afe9c631a942764e2f892615cc2794e298b06125a713c6632721388e9bd84f29c4324b421247038e0e1c0c2e14e0d809e539a6f1c2a70b7a0c126e8c0f10326) (q (ReplayFast.packedGroup 6 0x13c54149b781ba05b416b94d1129616d409880bd17de04dc01895a905b2109403a8967074e25ac80740dd81ba414a4a5c78728f1115e1b2836706420ea206ec0dd00620b5cc238109093e1f7422b84288fbb004c00e90e3216d127e2d585b52d4a42da22bc50701ba45c40b682d7308e44a4249810915d24fc41498457047600c4ad482d9093e3ec41168fbd0fba1ec44a5869314f238823eed73f074e5ca482d445781ba00c4184c0472fb9037675383090cf200c416b96b3003a54a4a0f850f01ba0b5c18480312d325bfc3c795a905b21f72184cea701ba0c240b686930f6e1ec43d5878705ae00c416c98470212115c21c984705265bfcad48493225226dc1b4921120b5274e2da8428936f3d541b28d3120b5115e14996ff2b523d4c22b87d92e9103767538031088203724b3c7d92d610c261848ea72dfe10ac0b686930f621e1c16b80312b520b64c2381091ea61f7682787d986ca61ac1b3449fa52204ec4c285b523d10c262158ea701bb00c416b98470212555c2da959e806340dc344816d05ae03743498031026a0c2482391150bc2093c8b88e592cc604847289171205e2abc144900f218237e2206c2811f250c260b680dd0d260b5c01896631d921a240b68031026a037434982d72cc6382409089b6858328cc15689d280630c240b680dd0d2619dc33a954905b20b5c3448121081a0b048b8849f14165acc00e973b0fb2171c0188e911d3e3e8c6f740318b8e0ac470980311e591f6676682b11eed127e344816d05ae0b64aa480dd0d2619d433b8309058245c424f973b003a5acc753449f8d1205b416b82d92a92037434986750cee0c241609171081a048424f8a411dae3a547248df0893f0ac49088eac858310342268967093e1f74206844d12ce1274948878d0f1e1f642fe973b111e3ad4845968f045a0b023ecc49f02421f6476b8ec31be238cc75047d982420abc3ec4031806229223ecce3921863fa47ca82810fb1127e14998472c862ba4249912902765a3c116849e92cf3a9c226840d308e5acc2499129003a3234b9d9210881b39642068e1e8c3b01042f6896686130c2406e905302da1a4c33a82d70a22567a184c16d05ae0374349830922e2187475346659d2e0ab41588ea88c3b04cc09c96b3018a3534106430982da0b5c16c954901ba1a4c3c6861d0cea2a1c8818309064219948294309861204cc09c905322065d7c3c68293308e5acc9f8849322520074062820d093e199451b8507029d127e6c3849f1b012a1e344816d05ae18741848bfd0da60f04ab681210926418a30ec16d05ae037434986752d1e19dc16c861d22063a9c3c6823f00061db24b3c27b14a51876b4791032ebe1e3c1d4861d0092259cc23976911fe111c8c6461d97fa55b430e98472ed24cecb9f461d89265cfc82540dd81ba40da0b3c03714910376344816d05ae0b64aa487870f561ec43db80dd026a059c54381210c3a45c44dbc5271ebe0ab42e989b691cb3fa41568f828c3b1a240b682d705b255243c387ab0f621edc06e813511ca059c30e824f21820cbc6fcc32103030f6c8178fd3208e3c0c8248fc903023fda30ec68902da0b5c16c95490f561ec43db80dd026a1e1c543816711ca187409086d31ebe0ab44dbce491fd118761ed8527049e430419783211c9e38d46fe8e551cae187472048e582ce2a1c09088e51ca226dc8b88f831e9e171c2f582891e72065c85c49b7950e059c0908e511bf226da719c281155d37e602f900f222a17148179047051250824dbca87024223947c18f4f136e3db24d2c8b32e7d239615685d311ca017c7248fcf05063f9422b8ff109be1132472c5d3055a090c7198e3d050a115ca16844d11ca20843a184e11bf1059e5438137026234340b38ecf1eb64fa405e8293047e04dc0988e63207a0a1c4d284569d9f3b3c7a549a5889a013c1bb89a49e9734347af4ecf8242174c72890471c9300d482c437790920e9a0b3d4d10b6a34349f480bd052604847678f5508ae1134027837711fe059c7cf8f4b203a39247efc5d31f4700d452441679a1a059c7a74457991e30cc63d8c9508ae326a767c27130b659f20b3d4d10b6a34349f480bd0242059c027837704e23d548238e51006a1f621bbc23f2cfa616c47a4167889a0ddc0b38035050e1f620b3c2931c960a140b343779cea426c1bb967d30b63eb21bbc37704e23e8a704ce091d933f7c1568f729c133b241568e090a4d3b2629384311fd129261408a489d5b385c7c180310fb1037674c80dc8fb3171c3ec4e99a2e228b65168eb69a9b01240348cd9888e02a24b3d17112ce412a516c2b11ebd259e47f8049088e463495485ab12cd03760b682d705b255243c287ab0f621edc18480dd05834a4412f82c0936f0a24557488f84a242f42d589b68783611c75342c1889a124c8948d8b19b2356c6c38d8d191a36040858671093e0a4c15782950582353412c825b07823a6469d82f32d7633f435c8ed881bb037481b47dd9d920abc7ef4665aaa24fc206ec16d0d120b5c16c87ab0f621edc1848bfd0f26037230ec2370303190c0c0449f99b2356c6c68457a60a44f48ae40dda08e037412fd84720a503762e383db026604e409084932252418ca72910329c616ac2d692a91f1e03747618ecf1db23a84320823504fe3ac486083211d0e060475640dd8926) (ReplayFast.packedGroup 6 0x43fe3ca90fe938b16dc4e2506ba0d65d5a4cfc99f1856186c5ed5131914a12ca895d7d70a321c24acb5123871e332a5c3cb872eb9447630c8615191135a630b8d68a223305430b8c16a21f45bc8cd4bff90322ffc6be510b8c2e2c32784cffb061e3c2279acf351a1606145b0484799ee342c687884716c1440610181e698431634610407f8f6201fa4fac01d13e926ce18b89b2926b154449a50ff871e5902175c21505d5249624e892493d700fc4f549838ab6260a4b2c6a312c9425e0289096a0e31d4c8384f138f3a3c4a507ca0f089143f635194f493cf1ebc4f3472b864a1caa520c6ab148143e622197f48c0318043c850ef84264cfa874c37b2f9143963ce92308eef15443bb50e38e226152042c2810109227624e889c9127599444941a1893a068286cc8292b510b860f181dd0db50a5e14b96d91b8a1e646de4297965236b41708d63052e2be2862c3a712e2127402391a906ee115a57ec39115f9430e9e5811e950311c454050b994764f527f1cfe3092542c6249846f215315ac24c4e7d9cfa328a835d0ff20d5426e1c58b5e9f831e646bf4db19f8236c284bc327288652da084d73f021142462da801d04e53f067e0838b072235da6d8cc85198e0e3c5a442e1a2360b849c74dad9b5a3594b208ba485c34824adb886f030a232c6d98db105c2303a83cc9af189123d6b3288f4a0e30bec1dd4e7d9cfa32a2835cb8906e62dca834c49d1131418e3d887369ad336f4ac78d6892d725ac5c84e7b9cf62d3a0abc157067914de29b858aa0b70ecc19e4477a0f23e0482e8ed508ee266a82cc5bd0c9a3dac3c8504fab9a13b281ec77f03893d464868f5099bb337412d8d3ea03b03141544ff1831613ec03c4fe59ce6417421990829fbf1eac3b884db1ea13f3e73981971e3d1c1638287909f93122c2764fb1911a0bf27d7cfa71ebe09e47284fad80a20c9c85e4fa384e23ebc1374f9f818e11a27c9ce6106093dde009908b14ea1dca7a9d08b04e53d2e31585c2945328a42e14f3985ea0ea2798c0df01ca00b2796c519099e517a780c1d925213b3ead4844c9d9b1d343c84ec381d25bc275ac16f02ea00b2756c18525993aa611280e902753a7e1b4958e9d2f10443494e919d6e120c81742839d223a5c7b282831ca93a5e14282891c1d3a468098f47050e3912712ce252e623952712c28904fe389213dc27b1e8e395e794827f1ec909ee13d8e49850a09dc7d64181830240da364c6930cea19dc3644e41840e053caef833c9c7b59dc25f4e33925e1a4a70fd5a930dd382628c87092c6d37f626d84988d971ec434986750cee1b2c4974defaa1237ba6fcd19b04e137be95a88729b03587cad4945e9a9b16d42de870b221534e64968ee29a631a4c889952a98a31ec4347872300fd2e1e84b8b87071a2e6a622ce4f201a065c77e4b8f8862385a557cc9b192a15745e74a87845a04ea13dcf9b04f6404a541c9270a85032e10380cb1091204e01d9091102529e62a6855b17ad282e06f80e51415296ebe98428887b156421e4a41876a054c1824a399faa3ae41558f6294671d642a44a0b909200b4106815306cd26de695820c934b05e4492496b99160de469c488981d20894b7f9291027641c44444967a5223d2478048b3a3e6296a3ecccbd0aaa2f62307c8b32dfd1206208844c887b157c5ec42d99686329c65193c5193d0b5e6258c45189a314c618860f18a105b6388816d06fe0e1c5c7416d82da27da129c049087905b61c8838d16b9059e240902482c706140b14109b0da31f2018c6f900fd001e0b680070f621a4c33b911300621454ba540dd89b61db2049c0350125001e06e816d12960b5c01895a905b204241d383a90fb208ec88a804d000e3ef42d5807506ee10a420897d28213094c215816d01ba04d44a582d7006256a4344812112ce08ec8b89115009a16ac2e2810912d6059a084d5c906ca23d403a80bf021210a24b3c16d01ba04d416b80312b523d544a582d912ce127447f95c906ca269403a866308221a4c3d58c8b199e0e3c5a7496792ce4222129c16d01ba252c16b80312b52094c03a87d9049e26dc003cf31000d26de090868902da0b5c01895a90fb245c406e91150b8a094c01080131296007447a896b026a5c840b3ce45204e40640b38fa08fb3259c22a425381ba04dc09882d7006256a416c82530476093c88a804d0b561784212842702123ef405f83a7031600b4521808702a60ce2129c16d01ba04dc09a894b05ae00c4ad482d9136e0e9c1d48a0b2d72290c3ec8367269a127417a832504a600b4073804f0bca21cc34987930f6e4844b8d8c6b192a3234c348bce941705b416c89b7074e00c40c8841114721a4a4dbc16d01ba04d44a582d7006256a416c8f55136e444c08487b71416290c1b2896b14665c84b8f4a33891255148e490d0941705b44db91130f6e146427f8030936f0b5c01895a912ce108cae4896b2111259e0b680dd026e04d44a582d7006256a416c8689024234344db842b141601d44b383a712d63d1c8098f9b1fbe3912505c9b701ba05b416b94d10b6a04c405e8bef047e04dc09a894b006256a416c8429141628cc4b383a6946705b416b80dd27d204d411f80bd136e53442da813117de00c42148a0b14860ec409b888708563434ad481212b9225ac7f98f471f365c547224a0b8316))) (q (ReplayFast.packedGroup 6 0x526c2fb947d0c6e5f4c2ed9219067d4246ae4820b22861c1c1b24ec5a456170a6a2cb711d892a4e5498391172f0de46a24a9395262ea25bbca9916562e5c5ca936f17392dd6161925f05b60adc151909105412dc61bd8b70964f16f419c83d5060a08049154a93a4fe0dec5bb8a9316ea2df49138b26a4ff2d245478b23169e627c5a252779d8a3ada939c48f2e7d49c605f8a2aa4cf1afc90c525f858660d25cdcb7106f62e6a92cc791125a1c2a927c01d038a422a924c56704fa149a1b0c70306c1491ea1a82c32aa548ee16d82e302220b42919d67d231148c69bd82de812b00dc04a5227820225826fdc037007e37ea8e5c3c905bd461e5cc8617173544ae5d3865d1755436611382e29acf56b46b350c5911a0c127edc0bd01e91b16045821931750fe61fc80e700ad1afe05f848e8b431b142d086be9f7b43648f04f118bbe47026adc17b1e2133a6098814896df0fdc99d4b3daa1e04048c3437196de2d341b88b3c96df0e245b74c5b852a31ca1b5cc5b06d52d7605e8b5b858e5aca1bfc37f19d22d741b98b5a99d30e2c1bc8ce899d7422c950436d99d6356c1b6838516e12d7e7de871117360e1c5af4fbda39632626d7c5f70c69356e5a0836f18b933ae6758b5f06f231225bdc88d060527a63da9506902702446254733ab4a557216ec711070e2dea0b3c16720310a6e45284ac83770eec1de829b03750a5e14b91030642538c2d682db008e42fc8b8807b06124dec39983a705ba04d486288130a225674beb94b908d6565c7de912928c610b46ad4813a18a0b7439983a7052e0c2416d937b22060c84a7185af0b5a011c85f917121823f6c11d8369225627a43b98507026a001c03d856d08ce44a44098dae93d304e409a809f124a04cc003807b0a0e0544493820d02fe06044f48a811027204c82341518b16054427650c585ba04d414b917124420a5c8b882dd026a124c09c81330e660e9c18482db26f6440c19094e30b5a011c85f90c11fb608ec895809f1fba083442480c903010b76399829705c60b748624733852e0c24a7185ad008e42fc8b883690e66489c289920f026a0b6c9bd85152b3a11ac894842d14bd489e14b8047217e1ccc90781350e660a5c18482db29c616b402390bf22e2483c9bd81390a2a5674beb91ff9fc647ca16ed0bb12950b6e16e82daa28b460441450ff858e3a9a14bc29720ee02aa6c1c499092614cc5154d5b9b1a362c5c98d5b21fe360a6afcd5f0c2e357287dc4dd24950b869d18cc6852f110417090fb0e5a0e9c1b4985907520c9400382db26f642ec223894b2ef64a8cacb98170f56028c021939f00f6136c0f78499122a0a5a87dc2e320ef04d4516501b9fee0c3c7814e4198fa563c65142e185c248ca6b4c7990f99289e5138f5e89cf010ca708a08853b0bcc730878b0e060a74b51831c85c3139c17082da8cff1a4c889907685c314541d384e71ad246844b8849d0cf628b402194e123fe4d9439d82d10cfe0b848c08e0d091d35a627382e297ff01140f081db19dd27a65ff91451779211e3778ba0902735a47c744e78142027c09c8133093a160472083a907421bfc80d89e9041a21240648e410742028424e81390266027c2c083a90dfe406c4f4820d109202bc09a8121088210ac2578847038e249444e84e715023adc409902e93d3081c1b382c321f64aa2423c09f0b0204cc09c80a1093a39041d0901b13d2582c1d48517026a0da403d820d03224ab44238447225139062c0849d0142027c09c8133026a489c01680c5271a04e409985810142027c24e9227005a0314106844101920a4c09a8e41074e406c1a8833d255a0b7414d84470896137428891af0ee648c2720c49d244e00b4062820d0736143c720523982f22492919c5150751483e90782e2a4635d8473e42dd800e0b72913c087111a0cf2784cf091ec948862bb8498a43f1a14a0f5217a8e220a280dc34d111a406c10649d39052274a90acd310925483e95182daa40f106422e85c2a203081c880520390524782900c7b3280d19f625797eb0cfa54328ffc04312e203c28fec0f51a563c328fbc78f0ca145462d591f6988727dc8a889f718860df459d51ed86065a0ca8d51e5807e47f26d7cdc11ace2e9c0b18daea3bf0de46a551dd891e12ccc3251b9b05a2d0a1b5cb3d06d62cfa8a8c39122a1447688e91b8a39731241c48b4098b70e1462d4cf7a39633da8edcdb908cd311e623958f18a533de5b0838b19ed476644696cca3af27dc8eb8c490c2e34128ebc61b2f21319e6dc846c96f70db45bd4b6f8e220dbc633437f870a0dfc1b68b6e8c8f191c32591573039474e3d48736a3970e141bf8b889d9b1ebc76651c9ad061a7a6dcc6471b71426ebaf97eaa0f32294bf54cf5a2da170a507c253141d26be83c89af213633d20b6c16d1f2f3e5c8e2d1c5071e59fa8e2d85d1911470ebe28e6ea3771934324871ea2a30dec5ad5001a2a2611a74dd0011d35447630d911d1af546e688e8c8695171ea454551b587160dcc5be51afa6f62a0273dce7b12d5468e1d894270609464637f8892a2ff16d42d685bd1419448e8bf8b4b2246321a8bfd5bb304545f62da85ad0c6945eeace94b911e94576b968c8ca2b360846bf5151a6f6208a82dc64d20b60a9a8a2cb332da22e3289fc78f0f1a1abc452513db03a42c289bd8470925) (q (ReplayFast.packedGroup 6 0xbc00385192b9223fc3dc950729362bf2330cabd222e033417c802f000e093c5c385190f72541cae48b0501e6001c8898e3d16ed19463b18fb885f3278432889e12e42252cbbd8c31157a0b6c33d91150b5e16b42d593f3049e00bc28c95c913c2001c330817906720be494a82d10412081410595e32b7e07aa17cc179009a127405e8e4d054e47a42c282f909da3fc44344c31957a4fcc017851909de001c3dc95072fc603cc05f8471091e13742648d7493c32af401785192b9227825e5c0c308d92786bdc85df000e1274c2085c30bee146449491172eda1a3c30390bf002a2c9cacc86a11a76362c5c989e11b0d2c9e24c90b109925b8255ec02f201e2af47aa85192b9223fc3dc9507160a2c9c6a24a0d811a2832593c69315fa00745ad8ea6960b001ca4d88ff0f72351457ed77b1cb2444c7104abd945a5cac348900f005e001cbdc85192b920a7447f8d452a0e0b54a4d94d1157a462cb884abd8d221a3c003950707aa489c7084aad955a022c5b891b2955b2c1455e8a988ca31a24b90976d0ca12a4e26e8ed4835327dc6298abb035230c2065c20b0195299e5ee837d179528f6664958f1915274e62d8c3a8d7f036406d8ab324d22ab2328d729204e40647d093331d610dc6c1691b916c20e1c5d4435fa5ae2d0a0f8c79f0f99042610196dc805f274c017844d03e2001c90782db0f120424168909111fe4102084c9d305b60ad4003802f241e1eac4a5977b03e210ac162810906be20a48c0864f01924ac40db909308da5b742b7964f04065bcc1b894bc86bf1a2454086512e7e0d7a328ce2f09310d7e80685d106bd042615a977b0856001c3448109147a05b4bb686510d7e094251ec231089a12745338a2c82132a0451e973f0211299e20d84171052460432780c9146e294c0dd97f700a2483426d833894a7053caee4109aeda28f4b948108947b4c9c24949d3805e07c451689d320a5283655e8ad093a71ee416a844d0fba141c74b42578b0e1dccbba8256898b05c40ec895900590dc626290a483e300bc1b8844d0f720b6c3c4878703e223fc0b695c9212228dc1b282d123020634410c9d32a1507c6344842b005e0dc43dc82db056a07c488a86bf8b8a0d7e8098e45010a3e6a0f8c42b005e0dc43c487b905b619843c380071eaa1afc1af956b009646d4414947123025fdc2b793c1310e0d940f846bf88561a24238865083e3133c266833f03e11986003868901e611c432896932fc6045416846519e8e404c806861d1f350dc6017850706e2001c298c1d1241d0dc600380f329363a5c77340a787e2029c529435fa87e0b4439d804d21110b761098aa0841f088410b8a8c805f10fc807802f222e18ac128842b0d1e1a4431298090a0e464c16e835f0d7e0dc4003820f0cc10dc68bc89e3040a0f5416d435f83a25bcc16d973f0ade278c7cc9128841f10ac34786910c4a18ac807802f222e0944c04919305ba001c107973f15fa036475b420f887e403c017862b04a2141c215868f0d22189488b980923260b7435f8307217e005c00a8007093a0b541ea8203040a45e410783650ca2113c1af8531122a0dc45968bab15362e94c4f8b9e841f0f541078a93122a44a426d8b2708d51afe85f8015222e1a4480091292e7e0b5499442dd860e127424c84932de2152c26484db089e0ce435385c3141a117435f82d51b6247441b88b3f05ba2e4235fc00706bf0d7c330c37124fd0d7e1af83719956065c82b435fa4ee0b745538bc116b228f45d842dd8cc232ac82b827d1f5247ec7d2429d86e20b74621402fa01e1a44347802f05b610fc4f1816d11fe1cf4003849d0c4a18ac14e842b23261afc1af973f2a262454800914101e60b440dc817914cd0d7e1838471091e4604168873b02f64dfc410402f85aa141c807843f0c561894348868f0856464c1ea9507040a45e4017835f1d4d1afe26e84db067d0d7e101800701e61afc24e9249188a0cfc1b88f7d06ca0d7c328846122923f2235fc2050406137435f891e988b11c42718dd5060e2086b92927f188a50a4b2c8e0e805f1a448c9900f085628b4c238007235a02b4079802f08e2123c26d972524fe31141f7887f1042452c85c824b1ebd4ca69f882a5056e35328dace41104646d2993d0a909e54c964fb8c4d1862314c55d8a3d8f3e28f24d3c55d134d464e24e88d12d9d38f63718e3c8c3f464c30f53218d9a1b7c2e1531f8b2242ac2bf933d01fe30da98bc5792ee94c36b5c80eea6174b441b54afda6160e2c57e530b952e0e3455252f5866e505c19f437186e2310a976c07711e90dae1bf836b27b5493ebc397fc8707331c642838318a546d6c2b901894b74284135819114b62122768c01f249d39ee23e901e9bd33b446f4496b92d646d473d52e7958603545e752d797524b561bd8b728eb719343ad52cf8cb6326a2ffd7bd0bfd3bbe44683009d0b1edc9514de98d4237a2655ceef055e3a122e0cc3b194632ac2e08cbc98e303546389608a59b09a416d52cb9ed636e2771c5f71dc50a7e14f82d0a56b12cc08d92a0a52f55042e1528b8cba2d3a2ffd5c9084254bc2ff83649d27036c06c8aa8904f52fcab1882701b23a4a6c8c685252935169458b409a7f3514604c379072234fa5bbcc0907222dda604cd911b4a3674582936f18114a5608e82d0a51731741be8c98a44f) (ReplayFast.packedGroup 6 0x284c4bf400d88f20032775c3891dd536d69bc90b8940709fc5014983930636d28d1c0c52345464638891c4927b0e6c8c846c7893a1b1a14fc58d1279045608a829e859f19241674a19818e2862911c54b1d8129161208a449d4708947514f19847a3c62536c23d14d9091e1be8246941708945054a8588562a1290bc2132445104e1ed8412a0b3192482c40318f6200c24b7c7b912dd273e10089ce928f02fc4a341af8baa06ba7f3c47f1fcd48366608551198d480e5ad90a0a3f71a148dad1b51dfd46e647485a0904f209c759470385ee1c0c1b2888322d146d620d901294cf299c59151b381c603ac24e81d9098a33bc7735193a05e50a47af514b924207b28a4c015298505de0bb817100594506a74966ca21f07ac0d981b9098d3be677c901103963aba86ec14d21b904261038108a1bb560473e82fc904f14ac7468e0f1e52209c7b24f719ee21132850c3b30f210bfe90b8d90841f0874107415386020bfc0a99184859f0b3cb214775882e1dd2501c70f140535ee6ec958f1af52eee2a68bba8e0b1e1c382508da01e412418b8f5e988f05b4623430d861a42326dfc08b25bd36d66da8dbea123450c8f082d0a0c335ac1d34be9a94215342ad8be8a06312c42578681084d03be53480ee9ee342849084f6f80d60292452c117114a12c23a2c0172b8917362e687451ee217247b75021a062266c7b15013822e12ca77fc02d022e3bfa768ced104e5374e7878f210866380a002c7f1000913160ef84c49b7f36fc2aa8dd29ffb136c26e8a269e73268479c93ba890f022c24349e193c22a3a763cae31d8e2a42613cf0320920c4c7fb4bf58832113259acbf5156e2cd46178c27011658ea7f8cccf198e15745ee45bf843a16fa7e4c79f0e293f16766856d236d3ee619197f69f6b480c2264fa99ab63d327d0ccc91916333cac48b4e9f330824100850702a13e5e84583512c911f463e894669efb082410281e69e830d341a78e5d0f21107e28c84cf083e140a46cc66b11b13cf65a78b470a9e2d2249ecf130f321e8c6ef4117822e24f2752cea505b13c2e8439061086639da77aca27296e5b523ecca790fb13bc626783230d5d3b86a4a833c83c319ac3348c3683b707840ed820c9d8b3db47da82791cb50c467ac8ff5062240d2749d349213a39f635593829cbb08341da8b7a9c9b21241b345258a4a06aa2e6c7450bae17348324e3da21e09ca719d697215d38be1438e509c234e846664deda1ba42926f4c617224d37964b18d288a8706e42a146a98e9e1aa2520c2711dbe29048cd4dd782aa58d26c5c0d702511c163c5878f0e09361e9bd90a11b2135ae1cc82969ac73d8c77081cb1d192be66b18af9171235ac6b4c08b1ad135d632591349ae715642a68d73071e375a69fc1df148d28860f181dd30bd26ee138919b0e9e09c41378edf2336007400f8a20890b11fc2428dec876719341d989bb117506a60d48c4a9467522441181c31465187e02e85ed0c3d33e65e680d71581337658480d5182525861108960881f31ec64d8c95081e2b0a186ccdd06320c3477a4cdd9e160c2c7fe4c9f909e1db2494d219017e24a262dc2ad1de131169838ec49037536440d4c43ad724862618c14d2a351af638785c90d790dbe27e9258805f0dbc0178e8522ca0b6a5bbc2f706c10dbe1b78513005d1b2637190f286df00bc1b78b770d924d2c2888505000e03ccbdc868f05b630c489489152a1a246c2cd8ee3235d30c66538c7d16863234a468c9e8d930dbc3648b771f2e403a364c02f06de1edc2bb9221091e4d1c003868f0aee167410286c896ef2ddc611cf3b2e552dde017934b18462ddc01785112f720dbc00382db2e56177c85f8637002a17dc9bd846b22525cfcacc8de898472ddc00380f296ef00bc2bb87b70b3a0814247922106de001c34786c9a22e02fc288921905b6489c19f82d126f6133449841c1838215221b7d165005d05266318c5306de2d22017c02f02921ec4719802f02921ec424e86c896e3136c0f74b058d2a0752527cc35149e39f23adc3b30eb51b2e24e86ca957b3a4c5e880d5158928363d8849d00fe546a4f0cabb15a62b34b308aa886bf063c1af43e5a05e11d481f4149805e1c8434787b1093a1e440a482db07ca4b4417886a7040e080c10588b90c9a4c8a1f2c149005e1a3c55e836b1e7628348254149805e1ec41f281d1005e1ec4347849d0e4201fc55e8f3b0f220b548338ea7005e1ec43478007093a1c8403f8abd07aa081439486a91e76423c317900f06da0b54079814913c203cc24584b10a125cac7a04abd805e1a3c24e872100fe1ec43c88729155a42fcc04801719f12ab679e92f487cb0f941784a0da04242224f0c48f1b7238c445c492989ba123a434c4831cb91986540973e893f2b3488d8ac086bf046cb6f42f99f8a542a017c35f05f200bc61188fe86bf00bc55e82f90cc221a416a85192b922784b8d8519093a1a3cbdc98410bbe42fc49485c3002a17dc24f835f08da11acae696e086bf001c894835f28c20abc7508df104fa28324f0c02f0a321ee44348661157a27845564afd893e1092556cafd09261a4c88990a9003a54aa4f0c49d0d1e5ee4c2085df217e24a42e180150bee2c9a434c02f05f219845c3800705aa1ee428c95072b9235145568d3f1bca33741c88b708cc3198455e911705f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6ee16d897f019a478421485ab0b6a4454a85833d264603e46a89211093e28f497589691909055e0a8808502f21ee41cc822703761614071815703d6123c88b81b91a6106ee042822707321ee416a815102f21454283849d0d7e50fc4bf8015009a010c0c9833d02ae288488986830cf218ac7d486751175054604285110a2a0da495881bb02a210fc4d086910d1e0b6c4f181c50ee6245425341c586d2161c2b781c52252129a0e2d1db08d2119c1a9811482a306ec04292b10a22141c16d92a30f261eacb7983690a9615bc0a8947120a5054689488291c8205445848dad174906ee042817913b60b54113910103035ac4829408583021a440424159990a35dc6b78afb294a2e2a0a8d11b15f102160a880f31252141c0c087890f721454830844d02a2056419e808505e62682042c151293606043dc851520c211342838085230220849f440858a2a141c0c087890f724184226815102b25ce42e6868908560b6c15a85270ace02144724159a22a5f8cb4982db0b565f4c848415183021ee428a9061089a1eac3c28511060e054426e832d099e0c8c24c891502b25fdc1dd89832fca38b481041599d4e4604bf2854124221bda0a8c1810f7214540a890a9255a056483085e5089a127419e81bb05f6481c2798ea683774604753415982a2126426492ad215206043dc851520c211343c287870a0e127419086af05b6056412681c1077606ec4fe84f2838346048294159a16e481c00980152c0105460c087b90a2a4184226851104621eac3c487850a0e07142d585ad0b5e0fec126832105b605640a897f70b8246040e082a68b83127484882d113fa249c73241c583021ee428a9061089a1eac3c48785060e10ac0e2973905b60ad441341c58a2214542838321216e268416d8013002a005c0e297f707760ef47cc8b75040e4d320e2c5370852450c41491811b2239946eb81c50a6a13b229bc5b504d64eec1539168830312740c084dd065a133c191817302f614dc21f862b1142404c2e0867fa4ce03ca2e0c62b0c4a5dd428885150a0e0da424c8915094e127416a8399079e17046a68e610f1659e22e0cea720b2407229bc32d12965dec34985e51de221ca0c0c5150a0e10ac0c090bb0c4a18ac29b85c1222e19fc4d08471060e5cf4417cfaf232519fe88b839929d2127419e868f11763d3433acd4d0b85170629b8181087e42a495685c105b6278c279905285ef21cc17b88a08b8314dc16a825f255914de0c085070a2a1444312862b0a6e10fc1b4849d193e170416d89e3094d170624e81810c56189464f85070a2a144429b89a101e610fc48a91290b1640044bc82db22ea278c1a785c08a6f03cc3038369093a0b541cc868f193e14dc3a891750dd23dac4b78f4d0a96090c748867f0cea2d0c5b98b5517562e945d4879921d119d66a08675105e329ca558ca2905f022c148882f033d19d658694ab161114de2c58ee109da38c44ce4181a546060416d86930cea444c2838399079e14dc8aa949b1d2e113229bc50721624ab49e58d2b30a5060695182db0d2619d495191132ef6144428383cf03420604519967926e20bec0a841818d260f3c1cc80f30a0e19d4951901d0a6e11047538321030119fe580820f182514de9518399079e141c3498675203a03cc889844d0822007433f8ea70a2214da413d211157a209a253ce411c862c246de8d65174a369c04596d9094d1bde4c190208d7f25fca1f8399079e37422e0c9a106820c1c1b4842b1956170455e86bf1c8633722e0ca7b007e3aca29bc39906420cb428a842b0a6e5dd4a3485870efe26ec2a591290b822f445628c711945170656b86f701aa2bb229bc39906420cb42158515060e14dc0e389db2de6489c9c6854b099217f40d185c10dee317c5a18c9d195230d46538ac51946060c378960f020219c43cc8981233d1bde5768a73055e3f5c1408e348b8337842e089d3157e2b2c56386f715a5274e06c853c8b83274c2e0453d84424c7a29bc321065a14541b4853d225214da29eca33077241c47cc4537949e2b5c59a853709da3ae457689831bf214f476f4537949e2b5c59a853715d92cd606a8b35165a2fccb0a8cdc95db2fd475d4ad7a4fe2bb412d8ad68a6f37e429b8ede9d07127405f92951e9a0cf42e1834f1b7136b60458dac9c87563c57c4de19bc240cc727828114e537862e88de11d1247947218e829d13120c7444e43a3ca27ac0a190089bc337848f28e431d07050c0a0900a9bc33a0c14084831bc13a0e2418e829c8727ac8f28e9b02860a047214ed19f2e3b442b584ed1bae123a5c8d58f0ab22e4294ac179257d35c607981e3148d2e466bf8d71265e2e42935c663163949264f5902ea0073c7c801905d13d6421269fc0f3009634fa6f2c78f2c3e0d9c0c684109aa348447204bf59bd60a0474e41b3836607aa4b1d10f09d9055e0bc932d02ad0c2e1858f448df3258c6f246838c4a2fd2001c0030df21a0a60fc439095d2fae5f48bea93031d0439f8d5092c726044b1854d1a4510f621e924917bd260e4c186f3182630a42a98c1e8c03087c93581248bfb09c42fe916f0c014076154901d018226da93fcb0915362c34af78aeca4ef15642af8beaa493156c66452278ade5bca8e2c4192261030e06191309ff31134ad4802e9e0f3c1c7b1830f1ff100c631480309427) (ReplayFast.packedGroup 6 0x35746038d9728b2368a4fecf8505623b620c9c0750325278676a82b11f01274e32f8d7c93774404b589101270d1ab61a686ac9353587c0c886ad8d5a08324d0d81f1b8a19746e0499d800e389c003912a801b08cc2f5800c925b3e2c2188f748eb71a9c3ad87908f870f6c02f87c285c308dc00641dba0d2076a16cc2d905c25c7a213c92d084d26068238fa7050239421a1d20d17b90bbe1a182ee8eab031c3aa8790818b03143c8864d14450b8688e82d905c1210633592128ccb5da4332827f050a21024b7d1451b0d12ae8418e7320de12ac7c048bb91761e42494c0bd16b60b4c1e881050f2122ee1db82f891433e2c1568fee904f551460f4621a05e411c7288fa70c42403a410d2691b351f26063846a8ed71ca431c47558a7e11b2382cc0524d22fe237bc0c5111a0ec46f146bfa8d240f2357c2cb1ccd1ab606283b128f62dea352c7050a0514f6446853c812b017c04a468386264142166c2cd0f2119f68238e2f1ebd19d63c3878b01ba4c4a2e6c5d10b8e173c83245c1885e3c522a4c6d5127510462a492770821152668a8e5f1a1d025604a8541806e508a29eceef2d06285229dc5351f3d129e3c3878b293a4c4a24fd29305a23644b61440d881a38d2240c5d50f911186574905282ab0554063853b135110465f8855b1a510f9eb538a8285af2fa416b94a087774f048c082a70eaa150216cc2d92b1e0eea1bbc37702750eee88e8d5e85b30eec16c8d7a8777186c30b8d9a86ef044416d42e1ab1e0b821a4cea724be4842188c20d111a468a17dcc97259e323217bc1130cf90b7680d8f5e85b318646ce42d797d6155468f424d8fee22c494f94bb215d088e3788aee8377084416e41a99cc230c20abcbff240902160ab849d09ba02143d581590ed502160ab8515010a12741d483a50f720f3c0d486250c561a3c0dd8c31069e39820ddc0850a2a0ea40ab851109ba0f3c0d4862b0c4a10fc85d849d074a52d416a83410d1210ac0dd84710932123c025844f308e02fc076817703b227f47a98a290c7a149c11183e7062200dc1f78875216a09342b382651d9109367f3834884473ebc99241bb810a055c28a851107520f3c0d4868f0c56189421f90bb093a0e94a5a87b905aa06ec69f8933027e50fc025885706aa404c3c887512daa0b5a0ddc08502ae141c28a851109ba0ea41e781a90d1e18ac31290bb093a0e94a5a87b902b60da448a82d90376460c0a88e6113060d4c66941bb82ae1374042851507520f3ca5a82d5044642640dd4223a2920a8475341a982ae021424e84cf0a2a0ea41d294b505aa1ee426e85070d26179412688a1069a06a424c91b3243106a634996b31a7e3a9a0abc1570f5612743b6815991a25dea0abc5150a0e02141d482d50f720f3c0ac86250c561a3c79d81570352088c276896f0932443ca7484c6844706a404285150a220ea416a87b9079e056485d8f3b087e0e941b4854b0b0a088c066949b09164a84c3e90c305ee582c7d789e10a7a314a17bc68f0d4e0d3c1a68e5d22e9088e1e092ac8353021428385150a220ea416a87b9079e056485d86250c561a3c79d8157087e088c079897f254206a4276896f221d06a61d487b905aa0e9417b97d330fa319c1a7960b1f5e06a217bc0f303ba25fc24e985f06aa0d34730960b05af3ebc16b4223810a141c28a851107520b543dc83cf02b242ec312862b0d1e3cec0ab83690446162c4c1896f122a3e647528f5319a5088e16a89db220206eeb588ea682af0e9424e81570ea205443c88ebf06aa5ac48fb846101e63a9a0acc0850a2a0ea41e787b90a22141c3498223049a34c40dd848f02b225fc876848082b31a4c1268d31091e2d6c0f781591306440c51c41bb8f721a4c12681bb0b0a4854a4d91550901093600e8971090106ee3dc86930b1606ec0ee897f0db612020ddc7b90d260b544ed81ba8447021428a83a90f721a4c33b91132ef60f3c16a83a50a0e055c111856b263a42a4276922d26ca3b448638de50899088e8898693146603cc0ddd69902b2440c75341598d2619dc889844d0852004c85e8ea682af15bcb27896282a3441c1a797f6823b40d47fa83131df902160428507023a16140a881570c4a18ac88b815882af055c16d867b02a2021408e85852ef6123c4d0966b2302038c24e937f0a2a0ddc0bc85070376575c0ac973d1e7228220ddc179038e10ac19081ba838b07f409241bb9fee3c0c924904882b305e4276833d1dc24e04356411d82ae05440428179038e144428a850706d210ac24e943f023a1dcc27684b702b242ec21f86250c56445c4d086910d1e0b6c35289e3098e06e43a8854922ea40041a7835305a203e42539003172206ec5668a3d25d632120ddc47f1d890566283815112fe055c28a9061089a1044bbd894b010a04744d082db2cd605e4276988702b25cf4770934d2532443c8c0988282b3013422b80f1017e3ef208ec15702a2033404281790a2214542838369093a152c2648587023a181c85d86250c56445c4d0973d067a0bdc1a68a6301f21a4474181591f5e39020acd13302b25b648d587a71f8105660dd815904460f3495d926a8377446c4b48e46823b02140a8897f02ae1454283977b20c2113474b84110f261454830844d0ade161c0f181dd0a9605e4288850706d2268416d966b0376047417f835114c5)) (q (ReplayFast.packedGroup 6 0x23fc1b481150b7a16bc5bb41158a2a05b4b47800724760b6c28a816d2d1e02841b488ff0e7a027c01680c922ce04d41e081151a9a0d6c1fd836086b704d428a80a106d223fc0b6873d013e00b4064968f22ce04e46a6883707820d6c33083fb04a618144414d4da2e21982441c5c311060452330c4930cc134ae695883684e31e2c3c3919b04e128563c3834f14293506b5c80bd069a3a4a1c6c7a1071a3a024dcc6d7137229c2198c09104361e9430c9763066134e607f879f011e490268fd0df063246e443d4cf1a2e200ba66cc06b00923362674c06b19b1334e2ed9424995710ac0eb46358c724734017443b8bee10ec31a47458e8a404a631c735280130d602f842f26c52fae1e090ba976f33a48a04ac78dfe474a557c5df1b5d28c62ef85f7087e520a514d875052d09be1378d6b2f9927c609989f093cf0894050809f1249263e3c3898e9373127461a47698ed21d9c34f929693333e5c76f4977800e473446bc0ab005d22760468ac48edf2c2c0468ba689fb13f469c471b8bba26aa337c1ed036a2b1a292cf411ddd11de02397848887001c0424103840e089c08181e7069304d436d410380d2082c10382272bbe040c67842fb8f320d244bb4083830a107c3cc821d0b2e231c45890af12061fdc99786ef05f6556cabb898929fe39a404185c9285a050cb75441f81160e44b1c43cd8d2e05045db43b7a7160d260fe936686630e2c1e642fb830a18b214cc21b0dde0e3ca26425d830a5d3a123c38f0a49063e10c808d0f420e3cbd597a282f7040488482990fbd05c63d1923f21c90276c05809c820705e40c78135093a01440b88921020505c60b8818f07a20b4c11591f300d206dc284817a831f014424e81710456063c06f8a10831f014424e8171113208ac0c58f01041905ee00383a50a0a1c242678507083e47b46c040c7818e05ce8608a2c818f091c0bd8173093a031c02883690262001c64b87a31682056c11580872afe273c7988a43031e26246484173893a031c26e80510456097404381732afd0976028810d021e291408882090262430412e424780a20b4c8608247041204340878131148a0976c138ea6848f031c028822b010e55fc0bd84dd277a325424e81738a2a0e9444e8f3117d6273c0c68a1282bf1d1c4cc40c782f20cb41698331073e0e6426e817b02b60da400383d1018e2d0464b8c33179e317464c866b0422060c378879d048e4ef464a815f11ae2abc39c876e818f05e41968331073e0e6426e817b00a2056c1158369277a031c0668131026a021c28384e102e608340d1825d18c62d245ec81832489097600393bd033609745918217227615442ae8b47169e5b4c8db8ecc84bb001c9de819b2c2609720b9c49d045647f4070802d024201cc17d40c7893a0e6426e80510692141c115817309c2226450884911166027c0638d5a869313741cc832d02f2141c27082d3060e08ac1a483b7202e3a9a1dbc33113ce3ee44c143499472611c23b419b83361e8cb06419b998a1e74663415f843a057c0cd42fb860e0bec7078f671e523d6402e8a3085f714ac81a85d71451061e00385110aee15e417d40c5ad620edc06286492cf105ee0bd842b000e061c31c84e12e35061e0bd842b00a208ac1cf839d0e6a13842848e59030e008400f89b91422007426241878456108c0898f492afe0764aef417ba31e0f04270842c80a708ac24e8a1080a30f4487d815b0026012c029804500a20f441a48443000e075c0c382d3002a08ac0bd8f49195638820c3c369073a14242898cd308461c6c0038b41192e317464a8183030d110e221804500960b4c0288015002608ac7a4866f1db9345655f87908cdf16d43374cab957e3a9a4b3c22b09fa259a1a4c04505a60d24ad4805119560d24028804505a656a40038cf783ae4842669c22b1e9132ae21f92108693001c22181d70886011402580511956334c1a4851899a70f4487d4cab88861414022804b00a205ec1a4c39d069105ee0bd8c9f9e5a0e92221c04500a6113402582d3002a001c39a981d054a014475343c18782110c87c80070a1218e2638c39d052d301633591270216432a1e0d54b000e112c8be83c10c721ca40eb959d141e04d460282db26f611ac894904b20d6317c753833705e60a9a62fccf718fa2d0c1c08c4a8783001c225917d2b3a0f045078135216130d63138a6e983f4c2c0b64c05800e112c31c81d707910f0622583c0980708740cc87f7118e164c97c87a319992fe61c2939a875b0eb4aa743c1826612cc09a80072eb24dec1e096ca97eb1b8c3bf4beb809603a40be4be9a15604a223fc47f13352e46189955489ff0b0c5ba8ae8832713fc0c94b8b8b1207ba3eac6b726ba1f5259acc0b03b63002584d4811be509c61a982708b7f1e7c2df49d39ace198c4e94afd8fba2bf224bd181092d2bb61fe8056881b2bb4157840d1fad2bee27f8518859b0d4c1664af9a91a32da218cdf31db610c47654aefa08a5b5437c4ad789c21262563c49d02ed2afe32682a483b7157c2a98c0282eb42648c196b082df08940f6816f02ea076a53dc4e10899162e8cc97f70b151e063c095ae94e7177420146a98f5259743548a6e949f12343b94a2994523d62519c0bd17dd17ee07485fa94533e94b8b8e4e8bf7089494881e681ef17ec07b4a239cee421c21890729443) (q (ReplayFast.packedGroup 6 0x123c64f87b10e6a444c1af86928237077c0ec849d081e038c0bb908b0096131426e931910fa11c40bc84e309c2133c4c3848f03e610ac28a844d023612bcc0e846e895f12749e08ded0a8a1e2c72683a51b6a20ba1afc78d214a54aa08dc1df03b212740718177211605e402591b523f6046cb3189a510c507ce20784e109ba123c0ef81d9093a038c0bb908b0096131498c887d08e205e427184cf130e0d7c257937b2026046cc23878d123e4e0c0c68fb1227e07cc4f4836b211112be49884af2782593c77a907d1f5e266c7af44afaa5628ac44a87250c410d7e20784e109ba123c21181df03b2127407181772116012c262931910fa05e427184cf130e1464796835f031624c428184af0f161c0477a9045214a5c44680442383be076424e840f01c605dc845804b098a137498c887d09c2133c4c385130a0a14449de9281247a349c3c28789214a404c21186312a65108e0bc8e592422453a207c04b01e2286c97e80bf09ba1274267897f150634fcab5817903be138c27089872efa103c6938aef21ba35041ab802e881f138cbbe804b01e202fc26e849d099e25fc541956b1a7e05e44c3840f0a0a064486e8aee881f286c02580f1017e34fc105956b12fe13740ef817903b213844c395df16ae103c28983a91321103e271977d009603c450d92fd017e137424e84cf12fe2a0c0bc84e1130e103c84686f91ce64174a8a96950ede2762207ca1b0a3213744bf81df03b234fc10595df16ae012c07880bf2062108c271977d25fa13844c3873506a23964908840e96af4eac9de85189437012c07880bf09ba1274267897f150605e427185112efa012cab5898714364234529c6f930fd286e02580f103be261c6a08aee93cf308461249c7851223920c9c1932d71264684495131321269624e804b074a212416f873b123d046e24e8205041602e408d81771885261e4c3921909ba138405f848f01e5262ea71802e930f05e412749258b5609ca476c9870ab22eea1bdc37b169e31a41be8cce86f70dec8ef8bc686f70e441bd8b7c90c7217ca8381d10f12282416f485f85c60b6c33d82d0907740543b190108e8300fc0b5917321d51986a858f2503cd162e2c58cc90aa6328a2c5c54d1315030606082cf157e455a257c1b721ba0ee222fc4ad059e12ba12fd00f208e1c3c82440cb8baa1b0a050d68f1e99027e09a80cb052e0b4c12f80cb052e04d483b9103073e35ac86089e70642090c223849d05a604e4099809f0142001c24991290cc2414c01593f108be06fc285858a8517337c6d48d4304b60a2c8f392288cc330545e88c1722222f845f9879d21d1149635385248a8f0ac474e445f893a405c69581bf14a6609a065c0cb201d0fee28388b286c313c485c435b9cf63ac208ad56d050a5fb2065c515022a0da409c919706b6001c0658bc30cba2f1a065c54706b604541698369027204cc003838706f6032c5e28b7d16da0adc5ac8b85052a0f543c4836117624c1441a88ed21c9032e2a3837b06b6001c065865d16f1032e2a3849d06b604541b481390266027c05083c108be19841fd80ca88bf0f543c281bf077e0adc1de985b220609ea065c37b093a04d408a82d306d204e4099809f0142001c32e8b5716662e0c5bc895b08be2ebc0658663174d19861c380070cba2da22a3c35b169e001c32e8b4a86b704541b4813906b60e441be8547232e1984003874118ea197463c4741800e0adc634865d18c9151e08a83692e8e151c1ad8391026a045409c8133013e028403d80070e8220ec32e90e290770e44003883b0cba2f6a41dc1350272027c05092388e830da400389c717be24841069165229624940bf8cc90a96056c6014547800e0d6c1c88369022a1984ba38511033604d416981390266027c050850707560df41c883690e82271c6668c69199232ec620845f30d21bbc335802d1952484c66189271436118c2b590670a8d1d063a081a5072219746628c3d0d76218c9744661826a0d6c1c8800721c6197c32e837116de3e421adc135000e198438890e30cba3e4432f835a8cc304541b480072e8e198439ec883199519861b481152e8e198439e83ab042204d416981390266027c0508007093a0de441d885f1a96339c22f82950a22377432f8dc501963734982883d119657a242fc0070142027c0998139026a0da408a82d30cc21cf4ba3849d06f2197441dc3ab19ca377c6a493b1052a117c42f883b0cc64c146e080cb1b911cf608a80070e7a438c665837916ed1cf6330811506d204e4099809f01421cf44fb8711138631dc0df820d02fe26948cb8f90934b0584108807b03321fdc463954d0a22331a39ec11506d25d1c39e837911051cf608a83691349032e93080ca88bf009439e81892602224c3c38e3c819700b477f845f019660925bbcd55056e35224d2d7470cba356415b8d4a8cc304541b480070cc2332c5ee98a5110719746674661822a027c05083690e225d1c24e8135027226940038c2b0cba61c21fdc0a1013e04d409c89a4822b045400380d3026a414a1b0c44109650d6e5b78ca6822b0d6c28a8115000e448c1b0865d30e50d861ad81150a2a456428a836086b7145408a835b06c2333a1adc515022a0d6c6458361800e1974891435b800e14548918115071e4a2a08ac51502da001cb478115047e48ea08ac51502da) (ReplayFast.packedGroup 6 0x127e0818309008e42dc2d68321065e02ac14b83cf19de25c42e08671093e414a338c2df26f611ac82982a7036e51a428897f71d16260c82245c1a1da04d44b843119616442c56241bf813e028a081c311026a02ac1888d6b008e455414b80a30206019c0df8a632ac10c46188809f008e42dc2d6917104760a5c1e78971234233bc8298b5b236a3f8a2dfc14123c90c468b8829701560b4c1884481890200a2254c3cf1e920372201c727222901562ef8055088a100a217c5c11c0510962e786c323de244a210d181308e5fdc71141bf92e2013419682972352028c1e79117222a01a4033820d2fc616b40db8661037d0b361ed89c884df0cb4781424d813e02a20dfcd6b21da04d42458a691452217c0dc83d108de34c44b782de8327017414080370866292432f914681bb014400380dd032633dc83b819385a606fc09a8192837f001c12681e1037d093631c839f1e7507868b8971a81bb06fc16980072b5203748b884af04de396206ec22b05a60f4424e80dd2b5206fc02880071d4e04d4293903703c210bc38d907c81bb001c06e925f157e0b320dfc00703ae06fc02881e1145906fe169824d073e0b4c0df9171062204d412683991f460144003863913010c4689b9052849b093c23041bf80a20b4c00381bf145a04d40f08639073a46247d741e1826a19f20dfc00713b20f4416994f10eda51a4833905305a6014409a824f222e0e647d1898082fb47ccbeb415f86a23b7a029c04d01e90146003817d03c2325c028865f19190146003817d03c2057c02881bf222a16ac212801f0456261409897e900a653c41e88ea90d7e39aa0f0c15f02fa01440df97e922e2445cb8d41bf80a205f40af82d315fa414a0afc17d00a20b4c115815f0842064ebeb87dd20a5057e029817d00a245c424e83d105a608ac0038131026a26fc1279117222a013472c839f073216ac2d786871866323c64b8c9918ba2d047d1879d0306064c03c820d0346248449381bf179e324c635821102bd064e64c8c5d0de230cc338849d040e062c09f870b18d61e4414a873927ea4c12029c17d00a245c41158015004a567485f90b700a616ac07080bb017e261472c83e5191905f602891710456027c2df824f222e0e64226817d004a064a0bec0510b7e0134a78817d0ee65df4c45417d8b7e001c0be818781d21cca0bec51104560b4c028809f062220e41e89171000e16fc88a8687049e0e7c2d791170732013407a817d089a10142d580cd06d2141c21489591432123c2a584a903c207dc0858c3f167230e412681868953001c5a58c3d1996226465b41e183c212a444d88c32bce11422dfc22b013e0b4c0288421a0a60c466868ae902764a44190810d304d0146028851120ee1154115849d01ba0b4c02882a50b6a001c0eb85050e4a458c21080071cb25cca06ec015004a567405e8a1080a303741888455018e0f44169822b000e11442df883d00a20b748e4883f23d246ec9f2483f8d5a3bba41ec65d18b116fe1cf83990cba2d3c66785bf18d113067be89ba88a3197466440dd85a611541e88b95145a041406e431188aa0a4c1e882d30456001c6568c3d198a4c1441e88cb10ca0c446668b950ada161c2c18cbf17b6329422887768623001c6568293187a4c1441f8671198a1e645168007308e04c4b31810527d21e4437487830e7e32fcbfb8151258a49e42b7888d062213042b58e8e972b0f441698771306e419c22a4b538cba32c241cc007195a1974658865f193a0b4c61b91eb249a31ba0c3c839030a0b4c0038187187a2f6c085930504221ffc14a81a716a5061e463818509f256540c38bd90a222f3a0c3c3d105a608446128b95291230ec0c393bc987732f461d81a72ce1309640281a503a61ffc2a5810b249630ea5cacc730a2231aa5bfcc5b1dc922669649419215d14f62a28ee50066385a0bec79106de1132028d6d5144e12741e882d30456001c0a68051113205f46108bbb0a792d4e65f948918e92cae41a884b1231256e5a98b95173a2cac4ad8b7e984305cc1e34c03834646125ddc0df03b221264248a42971f441419f4b85909e1dc25bec34b21f911e6869800b012511d683d8479210641ec23a84d920bd0ece3c283b296ef08b490049cf8412273a50ac78f142901be03795ce84df01ac13741bb842e06ea5acc3c10155296e11e8a5a96af08248ee4703847a3a8a2e3c2410e05029e2e380a6908b1274622419d870a0672355c6ab1cb91b1e2fb924e87671e341d944f5837215bc24e92e32512116c2b286c71b461e342a181bd1b361e6442284b70982045c5818d93096a088420284f51731045e10292dd022d165610b855b01b6585c2ca4aef889e4a3a545c22d0ac634ba50dc1fb2729119e41b82a4818711b40618466934b39341d249919f062e3c7b942d985b2409a43ed74705b50c7e62f973f063e41aa001c7a900062a2a3b7c29525711c9626c93bc8e031e2c3c396748cff08ac04f94e32fae56748b885ad23fd18c62a584951305151601a803d1c05140e9ee857e898b161453444af8bbe26aa24fc00712e20a94211c2d5052d103e2b1851883e715dc28c4177841208140f4411b8e523752038d2931b2201c424f408589c2137433f84e32efa108c0ef81d9093a103c07181772116012c26284dd263221f40bc84e309c2133c08d802f010a)))) (q (q (ReplayFast.packedGroup 6 0x1afc106852506aa31c4287c50f11650d5654083d106d20e941aa86731b061e4235fc2c52d6919ceb0f851109b6309c79a459d816a02ac28880ab088e25c43398fe3092616b4327859d1d4d19ce14b83cf07a225c4055844703e2468429d91290a2a1c2c104836900f6141c26d8f350d7e3ff46138e8b0ce51c2e104836900f647d428384db1e6a289c61386738b3a16bc5bd41f180f64ef40f78499122a00ac5588c0d1826055c3e686730f3230620abcab1182e30340f88c12816b0a5c1b4807b008a1c2c38c8727015602d40ab8515088e14442718507139e06dc95889151e6a1cb405896d48e5b425c516472787a204d4610470b97d6015438597608e3326b4902809f2ec91c2e02294b9013e46f237ac1a710491b863d5874d2a811b3e21c848e8d8752d402a83d4892f542c24b469789e2589429242a9906e0aa2345c0d5180d19ce1ea872d0ee50e8e10c92e4864709ac16d42cf8cf64c1c31586251a6e2112060c2cf06460b3c32482c729a20302191c7310646455c618874f0646053450a8d19186205443ad42cf8646053450a8687059e0c8c33983d107450b3e1a686ad106e47a416282cf0d226072343c3cf075108fe3478a0c81831cc4191823f05b603041ce83cf18423ec462882de8ce7427468c868f138919c610e82111825195691786150f01191e06a95828c7f1ac419e4631a6421dca2f7c6cf0dc2170a2f4c921308516fe215895e867b0cf402a83388b3b015492e445fa6f6611c22f45358cf24dec95a44d189125f6224fd435058600741388d14890343d417c443b8bba10ea212c50723c1100e43e82de87bb0b2c95043db8dba5c1a0e2c08d0ff61f9c0e2862c87b319e4363987c879b03545ed43b980aa093a167c2cf1a290cbe3a1881d11d20c5438787630b410ae63878f2284df315ca8b40b387ba02cc3e342398de23f220e0c19708f105ae2fc923282d356a484d41418f624a8a081c59d0c6102d614b83cf19dd02c602a9102811f015479d40618d42023c0488a9a80b7001c5a54055865e41248b8830704de070415c80550b9e40bc34b80330282120c489842502d21d0443a887b0ec2454c47489ed17224f7c02d83d908660204aed80b126e9015605a82b903820184081826f060e0154518902f14aa016a05ad17102d6071c2e781c10d2e0ae4030826f060e0f34215805b1d6640cc02683b924a6018405a86431d66013413782b9006607040a08239205a127c7d286032b2203cc09b8f0c879b070413782b902060c1c1e6971b00b50f36183826f020601840e082b902d6071c1e685cf0d2e3acc81980b5009a494c321826f057200cc0e08141047240b424f89371f490f3672c83b8816b3acc05a8fd08773173c34b8033028208e402d8eb320660ee405a86431fa1016e2e78697006612044f797130ec21d7c43a805b10ed0ee6759902b009a0f6c02f85eb10221f2c05780f482d701841dc8643080605ac2f1902e82d70c1c137810303820ae401983b90c8614d40b58403087240ba0b5c5cf0d2e050411c844d09b20f340b58763209a1fac26893ff207514d68b8853489a30f6c1ef903b09a240e229ac3b90c86100c88b8eb2893f0f7405b927c8807173c0e0869704de0ae411c830707b223044f587eb0fde10ac219881511fa179c9ef870d2656411a1dcc1c104de0ae418383690772173c13782b9006607040a08307079a05ac3b187eb22a62e441d5849f0a6a100c26c8eb88a6b13647ea449f9d66100c7e843b98b9e1a5c019814104720f644d188c113d6456c3a087610ebe1fac3f687ef086619548a985a911fa2e4437a93df29621c642f78901109621649af42b98206394205ac04d1fb5016e4f589b50422454c5c881a513da1a5c0a08239007e0f6415c83af0c86205402d849f0bd2566a02dc05b016a1efa15cc6f10306050411c803f07b22174430885b109a240c0ff88db234a576ca4c85e90d1618fc15c867286434e1c33040cb87ee40ba030d171205e09bc065806108e2437c43f87f1118207061908ff681970ee419785d104de0fa4030810306420c1c8038f0b0b7d01861dc832f00c241440308369060e0cbc190826f02060ee48b8902f038203342e68471200a437c43d88e910ea454c0a0869713da2e449ef816901961e5410887632aea515c92a406182063944197832104de040c1dc9171205e07042e6847100c214d2140c4330501018613794c110f623a443a915310fe10cc066803f07b20c841838ff7028226d45c8869727be08440ca83ab034a0fd488a81d30b5a2014400950b109a1f3c7e98061234914d6197904885030a0487841c188e2124c8238e51298221d48a98ff720922e441d581c08a67384464d43b99462177c88a83b888870fdc22143b9a2e20ee491085df04760cbc39a84430c6e17d4c2088732f721464c228b2687731cd41dc4409844e079a1dcc6390926126420483b90bbe18cc1e895410a662dbc8b7449fb07e242caed44098c72177c8e08633138a6074190823b074e3c9c10591c5308a42c21dcc40906420ee421084928813611410485df093e16dc2de8fe3096619e4204449f8bbe12642498535041208ec898952b1b06455c7f185b50c6e191c1978442865b0854a244103808e0cbc1969171216e16b40818309052e0e7c1e7849f013e03740be959d2d960bdc23693bd209d) (q (ReplayFast.packedGroup 6 0x2ac441f8521182a2cb40bf8bf303061e8c5e883791b7d05fe60b885b0dfe20941b2820302fe20fc2908c150b1a2cb433895e9118e1fdc5e8885d17c20b4c558808b17f21b645f2485d907e148460a8c170feb1fd440f4825907e148460a858d165a19c4af488c911e2230c41a885b0f46305c4ca8259104a2ac41698be12b52449c914865d0c0e303460c89df11c65faa412c83f0a4230542c68b2d0ce257a446487e5118e1fdc42d8bd1182e1bfc3d1899501164bdc9a2910902522f840fe8c0d019a1a141358bf917ca209460c97a110a20b0c5f585df1bcd148642d8bd110e620fc0038ab1044221742cb85210b221dec60c854b05aa2f8407f90a30fbe60dc41a926d17ed21764398007156223243f2885d025921ce0038ab101162cb242ec0ff05aa2f8242dcbfb24d220fa422c90d112920fe60b8513182520e62bc8c18904b197460a481f8a2a3002402c8051037304c338865490232cb41c88bd0900b202c2828c0e8fe3088416a8bd11a722f822f8c83d18a901962f880648fdf007497647eb9896197c62a47cb96c2197c5b447c79a0e19746824781843e51323b0cbe92c511d7e2ac8cbc8e8709a449e47418f3e140a396c49d10e63e4a235d2fd08d627cc9ac47278bae024a38cc5d3146a1d8c40d470ba6961462383d0452092410c7af8667807a199a355c7631ced199e51a881f0fde205c453831b27c2435c2ab90da8b471754875432b8cce546c012832b11190ede05e9364869b1e7c0458391076d0aa619286ad23b1054e2d183cf05a6054c1a683252232136c8b098370e961aac15481311d4d054e19286a32ace054c1d291bb08cd168e19285a286570b14150432389be00ba181c6df04831c1c3d58587261e0904bba93ea8483161c38387ab261e0cacc43824126262e1418186d50e160ea4191470b864a0c8e19183648e0f161c17183038d46089c3d783d5306e0c9498c83028db733446818add262a3412333c2c72d31199698782f88ad30fdc714446b80d24d62204d08b04e90dde53291c285d31494b0542ab8bb61a7c2e141818bee495a0b5c569037208a40f4415580d2019c87340298baa00a488f88770b4a237a09dc03b0ba2519208ac36b302a05b2087c10f07224b52087cb97175104361b4810d021e0b4c08a8133013e04d4112813b015201a49c381808277027cace83c1008a011c4ed82a10cc9045604f959d026a01aca3a97d71d4d043e09d810d013e0f0408a810f0bc60552087c1150276043c086809f026a08941b4816b2fae0c240be8069140a0bc4bb3416b822a04341e08154822b04ec086809f026a0f041b4806b29725f5c024811522ba5c3c14295251d2a5f94b8c413b821e043404f836902d60aacae48519013e594c3c3813a8557043404f937f297105be7f482ab1f0505ae087810d013e0da437f813ba6fe45ea087c10d06e6027c8ca86190782411a086c10f1c4a04340b5822506ee0b4c9488ede821f05ac112837706d204340b582d323125bfc9488c2302de1022086c16b044a001c1b486db05a604ec7a496ff252204340878ceb05e20d94a00981d0f0e199c174846b22520dc2087c16b0db60da41698283044a04ec08796ff06d245c438595c905e20d943c3870712ce0ba42df844d16bd1c2e9488225271a223a381cdbb24d2274a36dc16b044a0dda35fd1230b03197cb9f416b82d6160488b8e248b0305acb92436dad2a34443318d2c82d70da406f80e501d204c4112800706da42fc2fc8f190e0606dc499816b067e0dfe2ed87290c6505ae003836906fe0f1c1e482d30f0e27145bd816a86ff4b341bf436d86d21afc0748225093a1b6c385836d00ee001c72c8f7713b10db606f80e501d204c438189211e6216ac3018a430b02434472c818906d91c2e1b493f305051b6e098849d0db6037c07282250e0624847988603010e113426c886c8db70da403b844d0d7f50bc1414373800e34d4003838b06e62de2339c333209518163c698490961167602181dd2469067e0468219118e23243fb87e5033e07f41d143f9813e0fe22c0c2251d6a24e419e888d005915f63d094510659143e989860517090fee26f857d0ee50ef60b08f02868f19e41a343559912563c66341f1816a09ea0aace491cad045608a976c823f081c67740b5823e0a5c05a839902aa02ac4b8829707a20f3c5f5804329c21b6c0789155041206e40db81dd2ac234c48c082df1b0e54ac1684155816a0154516411f816a015483b40b5852e02d4169809f01ba56740898bef2206160205ac0b5052e02ac2208beb07a2444c91840b5852e0f3c08f80430db6028c103820903e20a5c1e883cf023e1b6c10483550a4a02ac2238beb040e538402180b50a0e145471883a506ce4c4c1de84ed12c605541fd43bda2ee5d821aac11f016a0d541de43fbaac24c321dec78f052e0f3c36d820729c202ac22389712342141c28a83a506ce0ef4ab090ec877b54ac0aa93c109e213b21aac297079e047c36d8209040e010c05181f194c6526a08fc297079e1674677804703e243fc0f8878d052e0f3c2ce8cef008e47cc4b8811f041a0d541a683bd2d8a3a9a1aad1a101560a5c1e7850f074907c614b83cf0b3a25c405591a103e22664164820d06a20fea0f8c297079e167467780471d4e0a5c1e7859d19de0f4405a89710156111c0f891a100f6) (ReplayFast.packedGroup 6 0x346ff40819fb603cc07a80af1322288c5bf803504660f7c0a1831b133a024404094092df911ee270988683b7076c59a85570aaa36320edcd8503b636620e9c25303a610e42f18f5e83a710e423d852109b2138426584df0bc6074c78e8e7121020a1c38341d3a09210142f180cd21a217140e985450ec616847018f21050e289c9f045a18cce53f490881c72a8a24da0e9c5452106544473990851e3e0a1c12586950286435440b881d21a6084445388e921ae12f4a6381a7215e5c140e9447b8a42136427084cb0872178c26f85a913c211ec2d08ed688f727f42e7869505623e0c75397e50bfa3cbc7bc85ed08f517f606483bb28e116a621c85e309963b4c1588f7e8b433a1c76c8e950cce0a1c6f84521887217742fb8a730c6e004c28493e2807300e40198dea8a3f45c46fa44d19de60ab4774439b809e13421bac445073631b42ee97f106ea1b1c28498108893173c2d086c10ec61a5483f439b9382112488b839b20920c1c8228f5f1ca21d8c01a93e10996410a27cc051078d12de3b19044895b0efcbad439ba22e0e6c6fa44a3a9d202b4504439b941e0e6c0bc833d1f5e17742fc871b239a549c1a5946b0e621c8c33d801f1e9a1cb21cdc4a3141e1774a4d8faf239a0e6cbda44a3941e177400391150e36075cb9543db855a38da1bad7f109590ce676f81b90bf90cde5b4865b16d90cc62499129019d028e02387dd01450c9e2fb884280ef180c03b8a6c85eb10fc669425d9df2033a084c10906d2074403f825d22060954017835902da4464831425d82120c9c12e910100fe0da417a894b06c90bd612e829189fe414a12ec10905ea0ca41b481d100fe01348b8911505b616b433d873b2a160b441ac835704d2224c8318a6301c602fca89973e82130da40848115800e261c12793f306710426084836903a204540bc8b71067106c6c398b4f071e322a03fc3690d2201fca8388ff036257245f5802f088a1c2a0fbc0070c56177446b41b18bf201fc34883690362541c47f868f01ca07dc31b85db0bba1c2c38496230f2245b49c2963302f225e449b41f78c5601fc34881b10a220da4222950716ea17e447f849d02f20974101964b0b860a440bc81f685230da4a8388ff09b607bc88b833506b236e4a89927284bb0da40bc95071b6223fc16d826916ea127412e84db01ca07bc0f5911703722484c3f80eb11da35ccb9f425d82f20da4a838b7511fe07deb9e911720a506c603f869106d2541c0b641a9888a00ba03fc6910d1e188c0d8849d00fe18a40fb862f06d23cec39481a92a0e0b6a0d4c369000e12743c88751052202ac07282d506d626bc12e85271d4e01bc19883570d4e06a45bd8a6321723c0c114987f2f76065c79e4331935e0dac1b48115211e4384ad197bb189e4dec6268b3b024a2aea148c79101ca0da43ad864d20ce241416a8c1e83ef0da407280070d221a3c31481b1093a188c3c887512f4e07dc12e872905220d5c19c9809066d0a463178369000e188c07286910d1e18a40d8849d0f221d44bd381f704ba02acb2588b90c9624dc1ed911722e2124c8948a5522b9097696882f10eb6082c42f41f783620da436e868f093a01fc34887910c522ab48b891d5131506c6347878b112906ae2f18b8e8307060c0d1c98f23a5060e24e8f5081cb5dfc0c140df83ba039406f88488307161cbba8369314a05b20bfc09f142105ee009801d259a23d20abc22526321274798866f03dd05163d5912c824b061410c808d02f5033e067817f034606ac0038ab1165a08640c18c0f17a2022c2518405030a3004290962d0c36304c60694a51ed21e5441c40cf965a05fc0c18c0f0356001c5588bd10116068c10c929f0fe622bc9d684b70fee231c3fc87e5094610140c286ef0e1a264c4cb85111826055cbb5917913c6152c07c820917c2049406787ff0f3e572c0a294a50a3e1a54c02860d0c26304445688ab1f6e06c42d4860b183106b6203889e835705fc5e88c150306303c0d58ab131322cb20d5cc15034605fc0c18c0f0dde1c345e891111e2e24244658b2d03561444aca8c12835730540d1817f0306303c377870d17a2444478b8909116a2cb48578405121621c40d58bfb1062240441a87fb180213e412e8091181a07dc14882d32fd62f84156926e8357068c0d58b2c834720440bf418382fe068c5fd850718022cb40c18007031e2ac20c1c17f0a0e300460a861503462fec596838f03062fcc3868bd10c72024419882592b920a5c72a41a383062fcc2838c0102fe068c5588007182a20445968615100a242c4188bd101220a441478259305e09145f241a382fe20442838c0102fe141460982210caa1fc460a41838a0e2cb40bf86f118020df40c18c150c2a06b478b8ab1121621c40d58bfb06ea30040bf837d0306305437886151e2e2404425883512322f420c1c17f0306001c55886b704321f543f982e5106a19c43bd87a10f2a2fec60c82d517c203fc15f87cf05260a540d197b117ed19c60bf80071562433430d8bd08a4305fc2c6879f25c2206c5588007182905fe596817f06d220fc2908c150ce21bec5fd46718a42305441f817f182e0e745f9818306d22f44ae8881e86eb0b4c5f0417f907e14843388bfb165a05fc5f98375182a06ac43788cb0ead19c6596883f0a42305460b867105a62f443fa8be08ce3))) (q (ReplayFast.packedGroup 6 0x144c0f3425997122e94347828f0e420962147cb89174a1e9c5a1800715362ea4bd6983084b3188c31487b112da21443c8875111da47420f3cb430c0e001c54d8b89043e2ea40f3850b108e0e320f3cb892e7e09640038a9b043e2ea4a24860703ce0b6a12cc0071536087c5d4944910de1f9c4358903105a2d0c30387b70a222e4c030877d051e2e7c12c86792a7a033c1c686b50dd21bbc5b98791220e2e84b0f874d17020b941d68baa83cf21bc3f3886b105a2d0c0038a9b172601843be828f173e096417f41ab9726001c0558e5900c202945d487b12ef6444c2849794814b2d0c30d8e748103029428881ab03ce02946468007158a1c9404041e783ce283c05287b70d264a8cbaf840683cf06ac8b881e6814b001c052841122e210d450784471ede09ea21ad171014a10440d581e783ce0a0a208c1ab1f1d029626f84e1014a06ac208843522e214e221ac7b922e21a4c0f3c1e72e5510463dc80a508d9101e8b8827a814b1a3c33d86790cee1e343c7849d000e132c26c84e109be074c8b884070092111c95480a52b66463413d8fd91919101e1148283194632a4013855d214a033a0e9cdef097d06ae28a85e3001a138426f81d327fa29cc26c84cb217206ac5b08cfd10262c247388e171cee380c6f886ab2e1506ae0e985dd09be06aa0e9c4e10bc6137c19f8545082214249fd85b3009201ec26f892f09c2074c2f183e92fc242e46858b6119fa344410e95e9118e222c21a84071a125fac3a245458a26137c27085e30a8a42e468745458bc610c626f8df48823178c00681d309c2137c28984d914ca5e7485c833f03de0b5c67e8411125a0ac42184539a1720cfc625439d83de0e7229ac0bd2d6d148601280bd1411147e17187af262646740f78a690cca0b420aac6e302f20cf2043c043076e055404344d18c9219348ab44ab8c4a3d2a254c68f055511ee06e829688db283c349441d89b624ba1f3c6e91296181c2be43df813e3d221edd50d18ce2f2c4db439d8056033a1aec6ff11e90d4e3e9887526c603641f84351833e4ed202bc0eb00ad0d1637892f9118e2134481834505ca18fc38a40dd81ba0154881824f0951037622a82d301ba611c0898a33139a567425442338466582a19ccc492b623c0a18dc2d5079e0e741cc87b9000e1464990939f099a107434b8d80818b20dc062982686330cf41d441df826a132c26c84e109be3c0c8248eb70056403c82190450ec6173c18c8a1c810f12748d680bd03b2077c522802d14fe0b14043430ba08e3d7c142900e8603117414d42fd9e063fcc18a830a85d31cd40f3403f8bee00fa014c70f005106fe3e88910815306fc054424d808e46a4035824c8043004c010801f2d4e2842170c2db03a2526a16bc1ef237e033a11ec2ff0586361a0f3c5dd300d040e170807310ae080c10385f9047a0b5c13a835d06ae00fc17485df1e7642fc88b80150d2245d429a8751109e28fc19e84db03ce040c80842d785ae0ba6039943510ae4222170c07310ae6024a1a908885af12bc2ef8515238100fe21f95a2807b00fc01e958c80c31a84030889d168508de3868711042202448674143aa8218da07ac46d309214e41dd891a81df5eecbe04081994e2d0c0c78c7c804f162c650875f1985003607a8081004e136423d800c804f111c055400d89b2013c040956b093a03d40e9800d09c203bc03c892103d6089c42f400d801a0204013917101ea013c26f84e10a2a29741138a468103009c8b880f509be074c0038135026e003426c877309c2144428a815710da621c04081b72d8e2974169833907320d2c0a1402789be009c22381350155009e28f84e122e242349fc800d004e136428884cb04521dcc37c423385fa39f418042299e3e409483f8e7321061af484240f5a2e203cc11484e1026a137c07a422981e604d41148511001908a618384d9004e4fe40e981210956260c0edc4df0ee503d6513800d0a22136401393f903a603d20a1c143001a074c9fc8a7b0a2a582c12f89f68287009c00681d309b24fe428a85110d0e013c53d80ef028629741d2835306a25ae41068f0d2c16127402789211c1a24a47bb8a528287013c53d80ef093a050cc438f5703d5050e53d960b01eb0b5c0798121095503be09880b901dd02de18382e92171009e26c802681030f443de402783a6009c26590a50a861e340408d74804f013c01396a72a8a132c5414081afd60e6a006c4df09c21364265800d27f202040e390d10b8a178c739907f1e3e420c7c09085050e2962040d0d10b5a074c26f84e109b2132c0068773038e178c9fc804f14d2621c05b8007026e27649c3950b010102de0e3956b148e020411482270ca21d92040d06d1322288c3b194fd16fd003626c84df0ee6551486885b30996136402783e7009e3f6c86885c50996136427084df0bc64fe40e9808103b602dc73c800d1cfe0c6c70c40b79fb6076c45084d103b63f6c05b80f5055a3fb207ac1430066076c7ed80f5055a3f8207ac287046603d405797db0f8502de0198f871f1a3e2c7bd8f3f10a63dd41ef81430d2a17ac05b82371289020626584d909c2137c2f193f9009e074c8368fdb010200341ed8e191c36387470a8e0b1c2617ac17043db86360ab471f431b86360ab471d431b86361a5448b88f9114e511c1ed400d9e4637dc7028e011c0e) (q (ReplayFast.packedGroup 6 0x62940c580e9018e2e2a0c5c65d199e162498998a50f5e1e8c344822705be062c0da81b7033e2e2c3618ea703570b1c153874b0f21067e16f85892626270c07581d91242147c165826d0f22213c36f98328317270c0f681eb01d6038c491815b06d2270c106818b169a262465c4175a4d2322209fc0e506a903062c6836906aa001c56880c1194e08843dc82d5187e036407f92fb0fbe1f9441a88c9027e333c8968cc10a9a164c3bd82bf05260a5498d8c76827f1e64b5040c18182270c16d813f036e05d41d483a708860c94b359093059e5dea09fc0c105b619ec1b48c89241221bc3f3800715a2270c0ba83a9074e0fdc22196f1064a1b443728585019a038c29b848f267a170c22e8cae81830b5461f80c118ee1614953924c818305d40cf8585036e0b543dc98a3260604fcb3180c10d25067e0db87b913864e0c915878d0ea612ac349417586d22d340ba8b4d000e3cac0558c9906d22b4410c94f103564d1c663958f1912067c17d8591199e152c16a91612a46041429341ab969a32640d58c89000e2b445ee80d51e5627e466382fb0252333c3f187e10dc61fdc401864713ed06aeac78125824a331a0bacc99000e2b4410c817517ba03540e2886f03560f1464441ab82ea001c7958c9915a208643dc89f9198e067c17d8591199e1dfc1a14175800e3cac64c8ad1268e331c17d9833199d049600385110aee14145a680ab197206140038f2b19324d1c5ee8ad1024a206465783690aca3da4660929302ea00bc1fd8cce82eb553c4378865251e516422780cd0aee1252077cb4b169a18545a040a5ae9a461a040cb4b159e023464b406381de5efc624400f801e2eac040865d174d003e0078b8901022e9c031923d019e49d44358903014a2e4c289850517522e84b9f880a814b1444031cba5001e0292030d6ad0679003e5a18081174e003c30b861903562ea2007c061079e018c5d486d9001d018e0078081174e1e7403083690f5e0e645b986f100c60b4c5aa8b2b04b620ac480828d0e260ab435882bd0e721db2031c063262e2e92031ca9b00c20e645b9806317261b8c0d6406182ea4594c5280cf174a085c0408ba70f465d1c54d8259175214545c980612f2e27749c98b552f522e7a12cc0812e8e2a6c3d798a5019e2e9410b8ba70f46185c3bf876d0ee62e8c39c854b12ea24d4a8292f7089e2e7c4148b54835b02045d3851517522a6c30b87af2efa033c580879d06d21dfc3b6877317461ce42a58579174a524449a95052aee19ac2278b9f17421dd45aa41758dc6003e5b08b43048a05d43d78259001e0aec15181ad019e3a3406a8c21153506b611381ac857744643b941ad8f5e07bc3618a2c801f05d42a582bb035a44642c380cf0246003c5d241ad82ea2d842a582bb079e09640d687af1686091417282e70e9e3a9c0f3832b2c16161c8a442e78f5e1db4172cb4301022e9c3b3871f1e360f845d442bb8f5e02045d391652a0e5d1c5d280cf24b62a6a12cc1ad02ea1ebc5b08b4301022e9c127825905760b9427487670f221c7c78d8ba9074a185c1a78f0885cb0aec12781ad02ea1ebc5b08b43048a263ca348b8105f23cdc14a8b5505a650fca49951b2c150aee3b9824f035a05d43d78b61168609144b69313306e1dc415d8b8105f21d2c00b951b1e6e3d0c14a82e716aa2dcc8b59320857705d412c83cf049e06b43d78b611686091498998371d9a2e0417c8ba3128e3cdcc3f8f5d052a14745aa8f6105a6135c0799887148d0a8e0f78d63019d079e3d7946926221db20d6d19d035a1394b2e41ad835a28b40ba8259035a1ebc5b08b43048a079cb2e42598f5e541cba380f283cf3d643c68b430102170478d921114a20b2cad4844d172506b688c965c801f2d840408ba70a96496c54d80dd09b615b4283851528d22e8c5d08ba9001e2e020bac08105c60b6c62f8111201e0a5c1d481750a2e2a1c0068b9303ae5c6a0bacba5014b49a45c4409b85425ac400a801d01525bfa040c0a501020b545a181ad0136093c88181e6813702945b080811686091416a8b5502ea001c54d825901362e0414a8f37044e4fa415184c1094e243a12cc0cf01e60f5a0d6c0a516c22d0c1228f3b1ebd05d60528b6101021ee45d581ad02ea2d0c12282590c5e1a3c79d8dd5317a2ea212cc2d51ebe01ec12781e7911e2ba42064175814a2d84040800715362d0c0f3897105aa440c87682451d1a035406782271d4e13045ff817483cf2d0c0528b6101020b541228e0f049e2ba482b41ad800e01840558e50814b02945d28081000e2a6c0d68ba90f3e079cbbb86e3019e068406a8fc5274a2e8a0f3c007014a079c0d68ba915362e940408b4307322dcc378836917561e7c11082d5079e2d5412d82bb170209640bc932d0a960d1212ccbab0f3e2a6c11080cf271e03cc06a8a930689079e0d68ba9014a2e9404087b9000e2a6ca8380cf05aa03545aa80ff0e8106b60528ba50102001c54d97a7073e1b74067818305aa2eac06a8b550f3203fc28141ab8a2a2e4a052c5110102626c5c98b431752186c00380610156020416a8b55045e14145d081ad173e19e497880a5081e5ee41ec950d17963b8c2594081810206ac28a973e835709645d2958f171102060f3808103550a3e37f86dd20c5020612c8ba517123a7c0404259800e1edc90781e784b2) (ReplayFast.packedGroup 6 0x9c9de8c8b0a26008c5a7818f0a22326a0ffc227037214a40c681ea804f07d42a5812708e2009c0ff81b9044e14a404281ea83ff2b4c6648c8b243a33340ff8b4f19160da41c7807f070225ac011828f18b107fe110957a83eb11c400387328393056cbff41278a96049c21e81c9000e4ef428881f50aa6157c5eb8bdb16462f345e78a8b133e091c01141f58a96049c21e81c90a224ef40038bdf169e322c2aa821119860f5c54580230dde06c429996c88393049c21e854b03924ef41c141c9824e10f42af8ad307ae035c2898ad30a96008c9de8c8b169e06c43d0818503ea09bc0e481fe83eb084c37581f487072f34591851307b2008c288948d179d07d607e8101071e0a8c377816310d621bc3c096c9011a22c40fa8b05215d07fe0c2821303fe21bc15185130045049e1dd83e107be049c2a587d907d60b8c3d58c850e9a26f44a986c91bde43cc01183830f221ac41f343bb8a960f7c09387d9077611c41f580f30f5e1dfc2699120877711c41f5815923c603cc1dd83f522323a9a1fac7af0efd0fae003865f1989049e3d6854b2496049a09fc00700b62be4643412787c214442aa854b07d65f2c2a583e10aaa144417183eb07ea2b0463d8cf90a0a2cfc6408127027e31fa1fac3eb07ea2a3c28980230f4204fc5a2810112a10fd61f585050a26008c1fa8ac9291a2b0a1fac5050e9a144c011818f19221bac3648c4887d7324c5658b47011a4ef428985051906008c0b18cb287c30f7c5ec854b07c249949de80230a222f3c5548b23031e2f321f0c3df0a262f621efc54b0ab629e43a692af0cbe2f6a1ecc50517a90f5e2828cba878b0f4414b43ad87ee0e362b592aa86ab1e6450d936c869f5d1c1a3c22b01ba0f7c0284345801a11321a1cc27137e289a0fac8b50fce13dc0fe81f502550c4e654865d19490796242831283b312dc824418d810a05e40f281d92792055c509818d07420e9428a80dc84f3159c83e827928510c4e4348df285eb0c4c78141158d464312084cf030d063fea076c5bd25950276003804d013a03c405c80bf2ad625fc88b824f00aa1b2c07681d1060e261c344977b270604543c487b7285e4fcc88a82db10be16ac13a8971150a06840c88d710212403480890151bf60bd20d0cfb50a310456003824f01da445c02a8530813b445c12780550d9602741279117022902760d091150b5e16ac0038987049e4fcc19e91710cf603b4071934700aa074488b804d1296483cbbd8793013a00bc5ba938304465374182422382f6224a04ec055009a047c04e411983722d5a04ec07b22e24fcc02680cd0152468418484e726f604640bd8a6311fe123c41d84f32a72027458e8aff16422a9c569822315e22c54466871710dd02761a187cd013a2ec21a1cd791b8e0404300409d8f9a35b404e8dcc834303b4127805503a20b6a076c24f00aa001ca4d80ed05aa44548b8892505ca00ba08ac1a1097d03b6026800701da02e4a4d8a7d015a093c02a9117022a445416d885f0b5619ec13a93231d0a08c2195d047201e0a2472842ff8f56120217acfe70b4e0fd208fc203023d0b363ce8de8850300dc140415f840e057a11ac235059909663c5825885cf36e43aa42e5826a455210bc5ab042d07160e28296859f005429042bf8c5e2d6215ec5f705e90aee00987ee8547086c25d42018412080203ac07514b50a362e5948684db25dc31c425b8bb61da212cc78709f9085e2db91c48403080437b41d387d647ea0e2c0dd015506b6862833c833f12c43c69298827f1d3433c92c121e6119424e93210dc2074a092c0d51616197458740c181b2036c55b4023827e329c0cf802317ba001c09f81248047008c663982b018104fe0118cc713f203060118cc70a2206b4060813f194d03060118cc7035a030431c8c9925b60fec055971a835b030439e413f991203046658023198e48f45ee927510de1f9c5a6926515a23cac6c540c18046331c0608bdd247a333c9a38663194d03066448007038e0304092c0f315a203540118cc7169a14440558f2b1be103060928023818216340118ff1199e2f7409f8ccb000e2b440bac9612a9a07ec4ae88c4827f220c011c0230b1a04fc0cd8ccb01822f7410b81750a96165c467983710e249d46444175827e332c0608bdd02ea496c56841758046163409f819b199603045ee821702ea233c2c9417590e249d464487af04560f1c06e805105a6027c0898f491466473c0a99468804731dc09f8ccb01822f740118595194d008e0ba858301822f7463b813f1996163401183430e9a4c740e28ad125a630fc0d6813f199603045ee80d52415071663b82d3250a30fa011c0c117ba06942c6813f0336332c4ab86fd118a056c40180232be106b69418cae8317069c9ca41598e9a15b44a7413f800e2b4409f80c117ba03cc9aa413f800e2b440608bdd01aa085c2c6813f195e4cf43f288c902b20d0c2c841598f561d34229413f800e2b443d58679222604fc16a8c3f02b25ee40d68cc10e9a062a0d6c0c117ba035410b92fb0fca23243ef88b70ede1ddc63b844f0e9e4dc425841598f5619e44e181590b621e420c5c571068d04fe56880c117ba035464482db0dea4a0c66040c18182322409f8d21199d04fe060858d027d03060c58ca70182067e32f8cca8317062c66580c1818207420c5c65d199e))))) (q (q (q (ReplayFast.packedGroup 6 0x90688b833309b60e7208dd00f0e52112c222842b0bb6127427182ab2382136c1ce9117205e0df4ad383d10e52127415585db0856112c27191c109b60e7488b8445205e0df41bf965b2a82046c3a78f5f06360b740a982412876546a1bec3071ebe0c6e7d7942885571114344868f0d221894155863d29e240bc2e8869f09c6112c21587290bb614f41f8887911ce195c3ae86e7060e3d7ca14845516ea3eba12dc3cf093a4d6c7ef85832eea24ec3a7831b0749050e24e88452f721eac2ed81cd04b606040a186e1091e4dec51541db89b2076a0d6c39903590c8e5f583228463166c118436789be138c894839c86a33a4489283e4869f022c5fc42ff8fee22c44818267842e4a7c02f8266852b1e642ac880c851f033496142678f365e9485782990dde1724a1685eb0d6623743e28881102a099c479866d0f0509aea4d96e4848f06345db4231879e08c20e7cb6906f233b20a4c14915762f2409f8c58820b0da48b884e1112a0cfc85c81cf00c604120e7c36922e2138485c833f00c60dac4f485270a6a548a082d1712a46149c05e804f020a0b0c1ae41cd8d2212a20c3c1bb041e3cca0bad7fb1d790566495956082af0f3c29240a1976e3c0a04dc0bd05425acc62897e0810306348d6405b8136331402d8acf0142333409f805b159e055c04d8cc5014233343cc8b4b06a2325c04080230a0e020c65b41579696016c0ab8bdb02b205e40408023013633145678f03032e1d820acc15717b6016c56780cd01b25bc465241578102008c62a815707122d2a0abc0a1199a315404080230d72026c662879900b62b3c1108b4b06a2325c8e3815881030284399815703f602020abc157010314540508ccd00b62b3c04d8cc504420204291812c8103016c04041578142016c567809b198a333407c80ff020230f4656868504d6016c5678101195a03fc61e868501f2055c84f8cbe82af026c66280a1199a1e6402d8acf0442164c46188b7020232b407f8c3d26624a3209fc55d02e902860508549194a009c02d813f0142145405580811ce504fe02d85870b0603cc0508bdb159e329406b851500b602ac0408df081432d2c011809b198a016c56780a1194a009cb1488c70fee04fc8718157192e02ac04096f51ce6161cc01415782ae05662838cb682af04fc871805b159e026c6628023033608844c491c730061ac4bbe413f8136008c050875d060e04fc1b4815700b62b3c6628ca5004e066c04090ac827f0c1c02d80230eba04fc0ab80ab0102392a0abc05b159e026c6629629118e22c4110842b0a0e32dc8e3932f2aee42bc2e4973511c250b209fc05b159e026c6628023014258a44628803194a009c11080e522462f6c0ac80d7197e1d840d38197039d02862c180a12eea438a050c0a1018f160cbba40a1893a016c05080c7159e0f3404d8cc5300604fc77d9205051d04fe04d8cc5093a016c05080c717b6600c0cd8acf04420ea48f58c75034a073489c93b4818f0fdc2c182e305be089c3d79777314a0e948f59319233a5df48b0951b0dbe1d2c427849722d5028604d8cc50336325c02d8acf06a2490c07283cc8137026c02d82e28137041c4fc873280b7026c5ed80a1199a04fc643805b030e331406383c900460b4cb2f86bb187a31544618859276231d415b8c6506fa403a063c09b17b6055c02d8211027e321c0638f0330060e7c1238022830f04fc64391650a2203720abc09b17b60284666813f190e152c2ae93bd1989026e09f8c870456016c0ab83c905a630f40c382ff069e31d404d82951f963b0c871434f8b0a4c0a17fc0a10e65061e050818682af04fc64380dd013e031c05085fb0e65028609f8c870f5e02845ed8575314a161c1a780dd02ae13e4074841b0dd9028609f8c870142315402d81612e8e031c781428f8a2a141c01190e3196e3bec27093c4827f0f0c14785130a2204fa147d269198909ae84f854f197d04fe0118c970a0a04fa134c795042216e435d42478732319402a80a101ba14446668f13198a16e497c4217843638cca2440a1ad1e1274ba389730f5e0d3c028824701ba01541cc81312fd6612c050821724b21d2c427843f087217bc2f24247818e5d1a0cec08b033a05841f1423d8cd21e8c9ab4225922a14ec89441b5afd61e241e3417f9b420e3c6ae41458abe2552012c025002a08ac0bf4127a2e200bc7fc8f89217d009e2a58471024e009c0a298a50f5e089c98981ff044a06340f681b518ce13ac91142258a96049c0138145314a07fc3d7847103de251c006951282ab344c1064145824e009c16d815502220894003849d0a964c4c0ab919d002600740a2823d04d248ec72697750d5908f6bbf83a6828b152c0aa812702ae0074013931301ca0b6c238814502f6091c11e800d08d24064239901e848f152c0aa812702ae009c989817b044a03940a281ef2de6460ca5a826b0ce636d20aac127004e0b6c2a582e30f5619ec0728155262607bcb79909921ea52d461882470742412a123c24706cd09ae0938027247a619c629415588e20214a1f82db05c619ec989809d05fe05540728a6910be091c1d09088848f243c24e826b0c61055616d82e30cf61eac98987910e9243d40aa81791a660c14534834b10bd05168538247028a0b8a123c1b9099e21b20fac1ff22c9063e1c48022804f198c0fa854b15a6) (ReplayFast.packedGroup 6 0x67e2b98543099612420b5d38502d61e1426790a482ef15cc22d8543033e124426a817687af1d741eb8b0322c627621ebc557034e071c10997b30d16200440388b70fca4a3422792fb0256336c08088291b1d0f5622a809d20a50f3621297bc877714146ca43b3a2ba297a1ced54d118a200c2ae95f1055e4bca1c1c56b24f10dfe32e8a3c86fb016c32e8ffe86b7146cbaa89a70aa22f7a19bc00f02c2033a192c6150c32008a174c9e50a310af6859908d18b1021e09a8086855b11540408a2c854b1154ab58a2c847f0af46f8401d803a07c6270902e806311545168b75048d007e05e8030803b40bc8b8902f003a0124674902f003a283c0f8401d803a007c11f42878912003211fc0c52e55007e00f8f5e82bf4844062c2c308a9007e00e80c524220b0c156801e818b40bc1748fae80e70f441e790a1058a0e64356401f9fd20a1c71c401da05e0c941ad9171003a007c2229210804b0b7c15294d10049007e00f827105b60f3c1e8833702be0312018cb5d05b62afc1e88790803b45c433e801f22e212747d785dd145e50d413891cd0e3600748ba84d100624bfa00fd1712e560a0ca1a9189007a177400f8073067e111438d91cd302a1bfc11f435b86b640ba1b3ce510512411a1add17108a909feb9797291c5609fc73a4359b0a2403a19bc34b079e0f445204325a05e02d4507917119b209ea191c2db0f722d6c349431d820a034a15ec2bd0162394215ec29728fd09ce23a835b04fe3a8423e8fbe840b001c6d0865d1b49080e7c18f851efe3d3c35e8ee482933cecaa5808f020a3c442ef9117301242fc19e981d138a5d4c31980170bea052410182df078e4a44b7f87850959080e2e382d1060a081447593708293177c082808f217e00541939171303a602488b9165054a0a9c22f89db28d246bc0a490011d160e720a4d13d020b1ed401e82790e6a0f5410182050a2a041416a81491e7612bcba89759067a0bc416883b32a81052639a81050a2a0f245ac87b507aa080c4f4916504f200f419f90b900c609cc29382c305e25cac0a48e4a84e71cd41e487b50a2a2d6408282d5007a09e419f90b900c645f43b6874f0a4e542ca9141058f6a1cd41ea820304f200f408282f1302a1bfc2fc82730026007c15e8a17047d0af639a91ca820b1cd428a8b59079204148c4802f05bd0aaebda920305a10a6e0c6966c84f3602413c839f145a0f2404242798e6a27a45db8a2c820b1cd48b885dd079200f45078445145e138408290b9067e018c722425b866e003a0fcc64f063903de0fc80f684831154a688a2c846b007400a80a88417013c07841cd800e25c4247849313a201a40338a6326c9060602a83a882a703cca914143893a013c2f4411b817e5f8a076c8f1018719a4120403d899a03b421f84df007a030c26d848f0932117c49840ed97d6176c39484df0c6a495c061803d2f7218e426d80ed0e560604210848e81db17cc2fa90f5092d00f624e8729007a16dc2de81cd138900f60a185db0e521b9c01e850709b6030c26f848f17d6046c1928153303a00bc325869122ea0d64076415389b6030c26f84990236176c39481430dce0c9401e843f091e02fc2718153093a170c25585f90be60b7c9bd85c705a211bc26294e912c9046e0a185db0e521b9c26d80c309be1264271811b222e0cd208dc1430bb61ca408d86e6807b0c1c26684e309be2fac06187290bb6060431a91cd0e5601542388a550079050e26d80c309be126424780bf04162fac06187290bb65ee431c8a2f0c6a096c0a182da8417136c06184df0932123c05f81530e52176c21f8675093a082c46891748417596cc0e82df05c64dec766846e82a7030c39485db000e0af40a984db09be1334366981906fe596c8e0981d046a41e42fa848f01c211bc4988ecd2475054e0a9800704f1054e0a98007057a0f0406187290bb65004c0c84db06fe27148e0981d046a41e424785f5222a039c07088f508de13349e084e30536080c10590c506690a6eb638fdd148508d600380c30e5250046fe415382a6001c26f823501861ca42ed849d09b6126407380e105364c4c8e089a48537001c11a82798e5247e20a9c1530e5508d600382bd01860c9414d844509b6123c210811a807b3c0c01e852720fa159c4a1827907de174479b8f611eb621d4321869d0469046e02a84548187046c061829b800e1daa12ec16704b9030e061811b0bb6495c2dd81810e525ee426d84e3310e13343528519269618e2061c11b24ae17cc39484db0bea0604266829b01863da4b70851881871ca408d92570186454414d82ab00aa5ee41918823226a3a9a191c4db06450a6e394811b0c71030e08d92570b761ca4bdc85b709b6060426f85db09c613341b3829b22624b640614367af720d9c3e48fb701850d9ea8980f307390c8e07983668557046c92b85f90645046e26d82ab02361114266891506fa111408d8915055610fca8980f3017e2814078804b30e90df621f844505b603cc9bd9513017e28144ea42ab800e046c21f84450e52176cb2d981d09b65fac48a91352a25099633582418f3a1a3208dc729089610fc08d82410556138c29e8455085617441f8887f0fb621d485a8371060e2dd4b92831b1e5e008c70b8f7313620992155c2410236112c21f84450856415472d8f6d00be174c9e384e31e1d)) (q (ReplayFast.packedGroup 6 0x5f41ae85ad013642c40078d3b06f23e72043d4e520ed01261e081df085a04d400c809f000e01245328499117a2762024c3c103be10b404f81350032001c36a849913b1006600c8087078201240bb8135033e029a043c09f000e021c4ec4019826a00640249220810f499400cc0190266027c1e0808680335d1c00c41338032012404f83c1026a04cc216815f861228b2099d747170d02a66a28c091735006609980a9013e01241e080070032057c0b4940502da0b4c41486850f7a36e43c8816f04f6180c949819121c227c435383b50a7e33d20b7c0a70cba3e820b6c09f15f6387a0b4c3c100f610b49bd817b02d209ea0afc09f008e0c248bd878f2fd504ce0548133046a05b416993d917de057c18481b482bf04d475b80a700920f0403d827b0046057c30a816e82db027c1e08007035102a60548007013e0f040b681a991fe0b620b6c135014e01241e082d327b205b40bb819f864a5c3a0b6c09f026a0f0403d800702f609ec33f89d88153027c0538049078201ec2ff842d02f6081430b9027170e04341c88b5f05a60adc4ad40498092067c8b8843102d90126392819f009245c404f8253015201a426f8e0909c20cfc14e419f87d20f0403d80a7204e0c9400e817b82be394409a8e9882bf057c0bd80a7033e06a472581bf06d623fc32e89b912d506fe0af817b0352392c053865d2e8e0f241bd41a982be05ec0d4822b05a601440898f4914660ee429341a982be05ec81783a1060e01542958e16833f057c0bd902f014e067c06e823f07720e8470b83070cbe50a20cfc15f02f6392c6a283c9232905ee04f813508f628b4beb9053201e1f74169919482bf057c7288d6b013e04e409a8a2d29c609340be90530b5a28dc792415f9ca204d48818a2c821f0b4c0e64031a05e0d04003815f0cfa3d7cb8d9049021e295c7818031211a097c8c989f708e22b1c1b640d3800e034c22a415fa05e0d04b8d9049021e057c386817b21820d2c61381af1fed05ee0af86ff000e2b1c19587370f660df20afc3a902da403a087d02f208e39440df8fa6814f043c22a815f021e001c02d817b026a029c00f9210814f057c39a80a682f7043c516415f821e28b4087800700b6029c09a82832e560c7422a410f82be001c02d810f026a445c195410f82be001c08782d300b6029c82982c3201e0dcc37f82f102f65bfc02380a882bf001c08782d300b60a5c04783b920a60b0c4c0410f814e0b6c087839f02bd043e05380c987920b6a053c007014e016c0d480c9021e04d4195410f814e001c02d80c9078e1e2416981a903a2067c121801d07d2414cc2393f116ea09cc8b38493146e5cbc087828a819306a40e882d30192057a0e8c01d07d20b4c5168135050648440e6cecf01b906a61698007007a60740a48240833f223c881827e82bf0ee423041279e760902064c0dd013e00741f482d3000e01541cc8241303a3dc2053c0a7000e016c89180c9024e060422a4127a1123e7488a8eb68193403c16d82c30222001c14b83a9074e0604908803d303a18cc2fb96c1145a04dca85888705e60c62053c0072246029c5168181201d029e003805b2246029c1dc900e814f04d416d85ad02be11549238fae808b011409a819e803f0b0c138801e81473d941468f58813b0d8417e409b84020cf2043c2d900ff028c82380c900fe0274003803d08aa0ab405e8343010e0fa41058375003a123452781d918b1021e03f8007013a0ab404380c9007a0d0c22a86910d1e127c04d82c51ebe40bc01e90491f5e3c0c52b847f133629548228471007e298c079409b810e032401e807f000e027415683430d221a3c22a849f093a0904c23809b2f7210ac1f2882e810f027422a80c900fe283c2e08423308e073203fc09d145a01fc04e8007024e00f422a908d014e021c1db82bf067e07449a58c46814f029c09381f7007a01fc01781a91382013c0068a4f06ea076415e41278146411a053c0c9013a028c22a90470586001c170943480ff0274185809d06b2027422a8a2d000e0edc03f900e8147049c04e80c5013a049c5168007014e40bc1cd801d01460a0433d8689059e082c238848d1e0640fc82286410e32137c82440a78c0e0274516800707d2029c0f4971a814f028c0208607024e19ec25f8e8505aa027434483d505863e9cbb0861d0cc6029a148c45505863e9a140c007013a021451640a7814e33241768c8a83d3010c21597850859067e23589f50151049e1ea8607019202f419140a39ebe027604e80a2819328b4051c0c9000e049c0519052824f07a40cf80c91d6e001c8b8812705b600bc0e895a9085a0cac97341e980aa1184064ca2d05223adc5169171205e07a406480b109060b543448fa7050208fa064ca2d22e240bc75b8483019205061488a2c819328b40cf9171005e262c2f0902f0ba23adc01d81e905d210ac1f888770f8a05044a582d5055e403cb9f849301923fac5018f948193440c02380c9044623fa174d17102820b5400382e9170e0abc7e684ff11ad0ba68b88007085a11dc67884ff055e58820f4ca2d208e067e04785df22e20a444c5417788565fa4216416b8ae605ac0bb964f2702067c23183d9214a0d7c3c58785256207a424e8693215222e4c0882e92c6d07a60dc857307be126427090d903d10f7e2b98ad712910f662b984cb0931) (q (ReplayFast.packedGroup 6 0x2c16d8087205e00f47c285d5000600040038121284210ac13c86388017014c01e8f8500060004043902f201e001c15a802d1e5e012421f803f0c72133c386872f0e420bc47bf800b05de0b1c8508f448093014c00c8e1700ba021c8178037024248dca6a8f72805b0b0c005c087205e014c00c803d1f0a175470b803700060004003812109ba133c7c08f7f004e168c43a88a70016451c2159237009218e2005c03d1f0a1a54005805f097a3dcc277843f00e1000e029802c8003014c0168065000611c400c8053010e40bc80780011ba63b9401e8a3b133500060298001010e40bc8078019032e176470b40658002403c0bd8021832e3c0a001c00305a6001c01084030e65008600c82d30456014c807810d05065cac01092a08007021c80780a700ca024432f915d000641aa048c515013e019603280530002403c04983f90192464447f809101c21c0411140c98a2a024e0328001010e403c04980c9007a1c74bc040c992760192049d2db000e464431c8b870a321b8c21684fb01110196000900f000e03dc16d900f0002014c05380070122197407080e7036225ac0328c8b0e7a0e041ae874318b101960298001201e00641c2838b2e5633ec3a18d7e80a70004807800700ca032407b8093201e03240328053063d032600382d308060194000900f000e1ccc1c880c9134103de399838b13a5027e8078581014d024e032823b000e42fc0098093095e3c4495083dd112a0b4c28b86270e05024e00c803d000e177c1939809010e40bc80781210126380c7918eed085e3eec2ea9444812700648078001032e3942032c001010e40bc80780a70032001c049809f01ee181c79d85df060e602488b90bf064e00f4b7f8eb70926004c09d844f10ea21fc44090b50fb6040c099819702f6398c73b8e2b07220de48f894af00ca1e5c6024133810e40bc80780190242380c78a8eed04fa30d2081c5df1e7608ec00385f923aa3c441ee88952c961de43a8907481ef000480780df032e3c0c06f809306663eb48249095010e40bc01b8001201e03dc8238087205e00a480740f7a05e0e441448379035e401206fc0191ca1027e06f809f201d037eba3900f0476000400c80df232223fc30780f7065224ea07bc67506c5024e04380f70856001c85f91170bbe09b4bac8895002a0c9cbf58d828003021c00c80070126000421580f7155e295207bc0192e3503d632e8bc0812b197c0074001810e40bc2e880190126021c8178007024200042ef83271ca2025481b4001a01e000400c836681bf068c36b9118813f001c20181112e8e08ec00c803d217e602488b8f3b0bbe263c00980152dfe5a3c19e809f0f52214415585f905e1027e00c91172dfe177c00388ff2382115a000c087205e04840bd85410001024e04f802d014e024c32f865d001e4b6c5a7409f805a029cba3928a81272cfc9348b48810f037c04385dd09c20fa400e900f0032001c0908445007a26ac8b8853d147603d40498e171e5e50e43eb87ed099650ac7bf409387d2007401e8445000e17744d59171147603d400c80931cee136404f8e728127111400385dd135600f41f4801d024203dc7e1805d0ba6024a07bc1210bae11e207ac0190242380c7728eed1e46017439340dfa2e2403c270808701be3b9401e8f230032380c26c8fcf09961d8c4d98f1c81bf00f41f4801d0032065c70b8e7709b23f3c04fc4cb0cce39c2048c0191d6e548c1589658810f45c400c84d909c2403c26f84cb0452021c73a8e031cee0cbc70b408789c2403c8b88a3b003214f41f4801d0242080c2e996fd103a23a40e08f211e461c3c224402d80320d62001c0070856000c31c802d026e00b409880190a12000c37f9665005a445c215808700962eec4998fdb1dc65c42043c01900a6142400186ff2cca00b401e842b0e1a021c27680df2d4e4f8cb7380910eba40bcacc8d1f085d0246001842b0032014c284802d0dfe599401e808709da037cb5393e3222e024495082d3013e5662048c019000600f421580530a1200b437f9665010e13b406f96a727c6445c91b800722fa0242043d5d50032014c28480030dfe00b4397803d222e10ac00389cb22fa131c4a9808705e200fc91b8091ab32003c003809f05a65344189809104ee0b0204fc33f18bd021e01e91170bf2021c5218f5302060d5c169833b18bd021e0dc8a252d4e0f72029c65f014d00b600180192dfe0bc4003842b095e0c747534003885610b40438a6b010e001c2158019085a1bfc15d96650e1a17fc08997210682572417885bf20625bfc0c485ab0b6a1a0405f8a0b005a014c02590f71eaa1b4c6e994ef062a207442a839507860b6c91d80f52302000c51b836c810f10ac21680192e42021c28c95c9000e56a416986be810f10ac21685ff022600641168a87010e1e1c3c5870904b2492c21381dd0041021e215842d0bfe044c00c8a8728e65c84043810d00a600641414087885a10ac2ff811300322a1ca399721000e016c1928087004e3f942cc86050f2203dc23a4087a2ca5cfa00cc09f08f60062024c50900e1006609a815f03be04e409a809f078201ec216804900325db4bf6808702fa55b4142817a810f11c417b82248033012400c83c1083a01241e081df085a04e411a81350032027c03d97eb02f63adc04384dd20ee440c12694e3008e) (ReplayFast.packedGroup 6 0x5dbc01480251b2e4e94066868b056227641578b031ec63f5400c82d304565bfc8b8917f08cd00d60168c07005200940038d9b073e01541cc97751b422e6469e82691b4500c600080aa805b00940038d9b0016365c0168d890a9a4112016c029044e009424e8031160600b46d197772efe6294c1b8d050c7258c4c19874b06064c842f38b990156138c23896671e0619841dc89430a4e0c3c04584df014500b624e802d00630064444402d800e366c5cc821d0016365c2a7873f0052089c0128b03005a34140bc932d1a9e4ee4461921b10b21ac4030402d9732001c6cd800b1b2e153c0148227004a0c1c7758da10f6a00b46a793033146541c98c829a805b001c6cd8b990016365c2a78eeb1b420eac1838029044e009498c93ab267234f2014c00105c50096000800b1b2e00946d1873f000e366c3cc854b160608840148d89006260ec2978d8f089e20a466d80ff005900c60038d9b044207ec016c0d9052900a60058d970b0a301c0d380071b362c0c0128da30d16203a012c5831b12161c603854b000e366c0128b0301ae03cc75b4025a3a2357406e9746800f00946d18579004a368c3d6924b1606144c6d08007180e00a46ae8025170e0cb4435890311621fdc4338b99042a002c6cb81a72d7e14146c9818505321bac10b929f09725e943e7807d02020752012c0291aba001c0058d97004a2e62003c49d000e2c0c00c888900623622003c5131b4200a46ae8b99170e48f46d18a4b149a00b40034031a47a275a016c21b00825122014d82b0016365c60383d7020e368a012c02d0052363a005c03f0a2600946ae803f0016368c91e8c070f5a2e642828d931b421bac5fa8d04804b00fc00597cb1b45002e01f85051b26158c0058513004a07d46ae4025973236843ca8185071e0724137400b9732002c6c48035180e00c406b80251ab9002e024800b1b45012601f85051b26158cb0e874d07f622f45cc81851aba36845c396bf05320a8c13786b110d6056cb3d8088801700d40058031007e14146c98513009100c6018803e801700d401f85630a26002a024cda10f2a2e6410c8a4b149a35745c393cf0083058c435887101160bfa005d23d1b4636843ca8b990aca363c0808b6b03ea03346ae8b870016180201fc0411b3601246d180351b120d5401f8c068083366c0248da30f3200d411080411b1e4a1c01a8d9b0092368c09f8c07019a05aa020c0491b4600d46cd84f5008101264108d5d0e9a15b48b04041827e301a01fc8211aba00d46cd81c7037215bc0ff9507131a2e644f487851a0a3684a9c83890106364a01ac001160500c660383d71b2e158c9de402d980e08442ab81a70f36553c053886f16061f9c08090ef221206541754029814e2c0c10d879b079621bc3f38c0710ca232caa68d9b028a3624014812d00fa009406888091496126c2b28d97251e155ca9d815d016500a608080ff1b1e336c2b2882915de365a012cc0704361e6c1e5886f014e2c0c0a28d89257a00940808d8e804b086c3cd875d07860f2c4378809180e28842b28d9b0aba49542b5927b1a9d002e045821b253a21ac48188b10fee21c41e18a4b149a14146c985131b4205fc13340078a0a364a001c3f72161000600c8001001600741f4800300aa023ca7880290006000402a82510b5a0ee424e800705a6037401290528007000c7af400b800200c40168003003200c470b800b006e07c429e400b8016000439a803105b60ad4001803f1e5e00d4000801900160da405390f716ee076c1bf403f8062031201ac0030032385c005870d0002001c090805d012e1f4c85a94bf290a098c1308f831ee616941a0803d08760e847c2902f060e5cda018c00100320ee402a808f22e253c41a3802980620e82005c0010032002c1dc80292dfe4a44115951900a1002e000800b005b08ac169805100323d240898a3308a9002e05380230002002c1b4801905b6197c32e811118fa322c75492db1652321432a8c7b0196002c01180a70002000c32f8c7d0cba322c96d8c8506d2006416d81111d522ca432a82b51c2e04842cf80c51e5d00a60c08000804f1a6434d88d480170f0c001800103023d7a001c0270032000c12180a7005a002c90886190051002e1218003004e037c01a800b060e174c1258817216a0ad414894bf208d00b606f802700160c1c12181212e2a0a42014c2c311c9009e000802701ba0b6a013c00b060e000c1218019024210ac01395a9242205ecb8a8fa6804f2ff4098800300020064226834507d203a400e882700a20b6a005cbfd001600640008003004e0b4c06e810f2b520fdc1a240278016090c069400b97fa002c00080270686006401380030486484405380070fd624ec41e4027804e000c8234027803239447d385d30242064c26f902e8017091c00040038002001c63180a70cbe2ff4000902f0006002c1238307004d002e81780030016009e121800108aa007c12180190635002e000803d0685000e000800719550006043902f001601040018001201e029c26e84cf09c600a4013908520fe0c5c32d93e08053002c0018053010e40bc846899a80170064000805300163e0c04390f7205e385c01b8003201e138c7c2908d0051002e02980191c2e000c043902f024200f47c285d5001600b495095a900b248dca10402d80a6006470b8f2f00ba)))) (q (q (ReplayFast.packedGroup 6 0x105414380eb031a00640d981c0815f4c4c8ce85750f5e089c4a382e703d902b60c9921f03ed01ae01e842c803b007402d404f80d65384753400d89be4124a1784e107d20074006848d009e02bcc3f8f811e3e02b40e3823b099641fa057cf0307d2007405784cb0cce410a057c00d091211c47bc87630c82132c7bf8a1f0a3a22a444888bf08b2158405781c880f301e40b242c1858209c2161d25b17bd0b060998d292416346a10dc0930cba01c210cc1fd01aa085e59b865d04e507f607381cb8cba04da06fc0df0cba001a0ccc12101aa2c9206fcb9d01be326c1c88da50332144c6cf40df81be08640cc8d9f000e085c0e581fd033245946cf41fd842e071472841cb9ac21e9475683ba8333086c5ce800701be0884af49891118e07f43fb81991a0e0d3c64d419981be001c11095e911921f94094989103fa2e7446387f703323ecc16197a71816072c16042c381be369464d834d17390b0606f925b000d08e69cc823918c10896192805a80ff01fc112400780fe001a0a4c07f0291096e03f825a839f01fc0e7405b80fe016a102c07f0409029603f80a481b701fc06d42bf80fe268215ec07f0be10aee03f87c6857301fc3e541db80fe076a156c07f13cd066e03f819a855701fc399429f80fe0a7a152c07f23ad0a8e03f89c4829701fc0a5416f80fe05ba0ebc07f03ad0a8603f981c853b01fcadc429b80fe36da14cc07f0c7104de03f8136852b01fc5f6410f80fe043a148c07f17050a3603f8d16851701fc5d7428980fe2f0a142c07f1779034e03f80d2819301fc064409380fe024a141c07f16d10a0603f8d1c84f301fc692427780fe2ed2139c07f1665021e03f808684e301fc696426f80fe2ee2136c07f12f509ae03f897c84d301fc6ec426780fe2e32131c07f1839098603f8c2c84bf01fc615425d80fe2f1212cc07f1b9d094e03f8dc2849701fc6ed424980fe372a115c07f1aad000e11a8002842b138c5b841ad9e9a06b2105c21505a105765b681330116316209dc71f27c901ae03582c3046a51d2017d00d1ca210cc757813b10ea42d41588f472082394427f802f1f3655640ae41fb869a1b146d341838c2a1e740c188f71216498c47741838fd21ff41d181fd0c59048e0798eb6805b035411540298daa00b40918183005229c2091c02d073e08c2016c515005a048c014c1050051048e36a877309b21b5409189df0d525dfc3b98a6f14ca082c01684dd00621ea43bf874b131e24ec28483db184e018c8998e75189633f430c8d108247152436a8a6f0ee600c43d4877f02461d2c26c971b06a20eca016c6d52cba00b2091c6d5024500b601684be82b312640d4819302b103be06a87a303f5029605280ee848f05b4ab242458baa5cd2121c07f02b907a62d681e8847f00dc1a942378c3608da092c36f0f2101d603a95a881b7036c092423b8bae2962101c08d05f507a62de820283c7078c0f441178412045a118c07f0051047608e904708663942116d88f0afd08ae0d385512c1108a632e8c2e844b277c01440c18182033c06a80d0833f036c0cf41fb923a07ec4b44025804a326a0d5c1ab054107260e381c884473c8415c8efa829b5b54513814d0535086e5ce82179936022c06f41f1a33a07c210ac6af1cdd0006000957c8103000404041538002054a108c0010559083e00082a48237000408d40638002018a0c3c001030d056624e815884170004118420580021b6a060c0010181049600081248407127418041f78002128a0fac00108d507c624e850e823f000408f41e9800216720f2c49d1cd9045e24e811683bf12745c241db80020c420eac001123d0216000808483a300044c341cd8002218a0e4c0012d6d06ee00081ba838312748da41bf80023b1a0dac49d114906c60008abc835f000454441a9800253a20d1c001041d067e0008cdc832b00044bf41938002526a0c4c001234105fe24e850082fb0004bf1417b80025a4a0bbc00114f905be00090c882db0004ab5416b893a25320b4c49d1255059624e892082c70004a1f415f893a1f02056c001015903c600080f081e70004079415d80020b7a0a2c001128104e6000893e826f0004551413580022b6a099c00115d504c60008ae2825b0004572412180022a42089c001158904460008aba821f000457a410d80022bca083c00115ed040e0008a9481ff000456a40f980022b6207bc001162103a60008a9c81cf000455340e180022c6a06fc001160d03760008a9881af000458940d380022c62068c0011619032e0008ae08193000457340c580022b32059c001151d02ae0008ade814f000455540a380022a82050c0011549027e0008ad2812f0004590409380022ad2048c001151902260008ab2810f000458f408380022a5a038c001157101960008b1c80c3000458a405980022c3a029c001162d01460008a9e8093126412e4041aa16192417c403f86b6330c4d38cbc806b079416b402d893a2112012c00115862f3c09f8c948033123c9388498801703e40fe9436800f002c0038025005200b4603976f0032037401a8b031a0a1a2c75c8247077253a41358f031e0e3d8ca888e5302c205941248245007a2df4823861f1f55006601280192eea00b401480192e8e2c0c3458b990016001cbb78c07004a34140b080a11d7100660168c071b46001c6cd87990016) (q (ReplayFast.packedGroup 6 0x18e0668027050a08840718575044e097404c8799250e0a2a00ec051001e15ac24c83e900390176028800f00ba014400780630aca1414013821f0076097494e886f11461e6c14581010aee1444003829d094a0a3c95e406380a2003c137806304e61eec11840638076097401380d528b201764fc826680a3197c331825d00a20a1402e855b0a9a09cc137857500bf49a4133405d8cbe198c12e8051050a11c402e80e50b0e446c1338227314a4584057977d0e961844a898195031a050a02ec65f0cc609740138051050a0364238827301e600a475c82890ada1e7c0c5826e80a3197c01d866304b900de5e3803b177d009e01b8091004e003c079929a804f072c073803b0146017404191d1004e014401b80910aa2155c051803b01cd017601b8091004e01440d3813713f2028c0dd87a30aa225d432e88c3118a039c42c88b71006160cc1b81030e8e4acc92a83af089e03341498e2922e228e2013c027007607f2013c137014600dc04881bb0396039c4a980a1004e03a40b880b2804f072c073856d004e254c31d845b2b9a51da01bc05d0a2a00da02ec1fd014204dc02e861701650176bbe803d208d00de09b80dd0396039cbbf8299014218548234027812a04da005c23100164ef42bd80270462002c9de803b0aee096a013c00b0a2627dc0138037052a14145f3989900b900de005851313ee00ec01b850500be09c400382810f2a08dc02e405f8016144c4fb802700ba1c44c4c818319fd0176005803b0579009e0058231019200ec09980270cb602aa01bc5110015009e4fc800b8462090c005805b004e0a3400580c900d200dc01482711ad20a0a01bc0c913ee1e7c3e6808b0505009e005805b019201a401389f7005209c41418799027e022c14a93ab039e080caad80072f360a02013c00b00b6032403480272f364dec1408405090e0a0a013c00b00b6032403480072f5210da005c069006e00a44fb808f00160484aca88c911e2009c02e80ff022202c4031405d804e00dc01489f700d2002c0909595119223c4461889b106a087432f80ab0cd60b3447780d101964b24982922902165c3414988850f9e300c09a4027806e00a44fb806900160484aca88c911e2230c44d8835118e22c446582310cbe02ac0a28139011e194c32c87a3026206fc0c286ef215e101402f805d01fe19ac13288d911de009c304873911a6104cb188891260a042c98480a72d36500a02ec11121ca4dec065400b811e00dc01489f700d2088403e979f262a231c46488b10fca01ec15c8b51016a2d945b1868513ee1bbc031805d00160664095407b80d200dc014807d2f3e231c458808f13ee197c046834d189603046268c4f215e10149bd808f00f6081477381e9024d030601b802913ee01a432f834d18965e7c46488f10fca08f499e80c3089e03342b482a480fb023c01b802913ee197c32c806909de5e7c98a88c31192226c3f288f1018202341a6807d18960344626950f267a030cb0382b1055e4f9c440823f1ebe09547e884ff1f490346068979b1891034601b8205082e01740f4845f0482550c0be905281834c544fb8b51016a2d8cbcd8062816b08840b88b3a81635e6c87280ca811f011472840378cba00dc15d813316da02340188e50806f197409996950162197c32c8069085616141fb808f09324dfc81780cd07da21d450089ff02665e7c98a822d1192335407d80fd0fca074c094813d006e1efa047d6950cba04cc058858500d2346c05a80cd011e27ea05ac65d026604041168068816302c432e8bf0816301a406a92c70162348c2a8815d236102c60588069258e116c05a838319e502d60588069258e4b4c9418cd4816301a496380d505810266944878d0ae606e4952845b25ba06f408b815f0969023e227823c80d309e40588c5300d200a43888b6680d301a413c8c530132023c05a84a113ed02d613c802901631974694409984f2314c022823108aa28b40b780bd2422197401e81e71a5101a60228e4b025a314c0458b6680cf000c725405d8b1203ac977404fa97e017404c4047820a0a62022c0030061010e30d8224807715e49de8230800700ec220824326f6010ca7185ad0006010c126804329c616b4023811f088e00ec02280b10462090c0c482e50e76089c19081cc8087010c22580b1009e09ea022c0452989010e0608447007601ec28880430b06152c02d84510cba02d404f4043831208d422380b10076558424c816900865384034806703aa08c41218159314607e424b81cc816b016c3d191b1019a03543e68bd3309e32c2058c0b1052e0f3c0c483c5016a00ec2388447085640bc516845504223d7c1a48b5d285222ec1838a1505b90306c268242807700ec2e080b1145900ee11880d1314a1d74223902f0b823adc01d844b085614542e883f310f623a4748800f0226137426d84c9018206c41118391066e40a412290228227403cbba837081a3170422384410896090c9bd819b122a145475b81b300f64ef4089800f031208d4113816b03720344813902503b60afc0fd829a83371104121937b046a1704223807b0a2a14440e0856f08d244a40e481138336328c08987cd1939072603d900f01a3003c1c895071b7a03446d587930f99070675b902f090606ce06d80ce82cb04f48f240ebaefa08c42ba98a5044e136c8b0919d015e) (ReplayFast.packedGroup 6 0x14b6b4039a08e3c0c0228e510062001c21582b5000a00e40cb804f04323a72018c04d0076001c0069117008a11342838030807700341dc9117009a011400282312a0e1e2416780f108e21882018c0050159001e018800700861c3414c9046800f00c438682310532001c03180df314a00fc646803b12761154063911880c708c4018870d0532012c01d8454809701541dc94f1218242f40059053184e005c1638a1500e5001e018870d0532128400340438e1a010a01dc2c500621c34002803b00c61464035804b2b9201b4054900e80db00ec8b8806c809701541e7804a80d700ec031806b00621c3428c800503025724018870d0302411c30a814b201d01ae018870d0302037c5c3806b00ea00fc52f893b0b060ccc77c870480eb0854bbe406b84ae05ea031c045007608c416382c5006245941e883cf00aa45c4a7890c1217a002c1288525023a00542d68109000e0a9c30b8051067100ee01d8a2c809700144d483a480830104a5f90b5102e537c7af4041800a151c794403b801a02f416280450096020416380310e1a001411883d1079e00440108041054e0aa43c580630732587c9f2803b0a31018e11883d10d3e00c438683a5024a01ac37180de809700c438680051eaa08c48b285192b92018c04280112a16012c03481150b7a089c0d4830480c700c4386904b2e1e0894054403580b6197422882c3013d00c60319171006a08c4082803100db0114b8d4047861a011a031c031145a018c0fa81c500d200f4006842d00da535a031ca2d006a00c4118800d020a5c6a01ac063038a018c0eb803103c200d202ec01b00b9018e0118299000a011413f40518022276a018c0310052037a01fc471035e048a01ac0050532484401140318062037c14c8045000a08c4011827f07720154a789053217a00540f340318532001401180312421007e17a801f055e3f1a00fc2f51d55006e1de8063001100160a080050036007c22a400584620044a7580350462021400d804b0d46538401e800d0da600441e1907d21122dfc01f84710a4e5c6c0cb88fb10fe0e5c0288307000a071c0d483050682271c1c94051802213c400e81a880970cd417e800a807f006ca70808516fe42240288526806b006c1188243010a004416582c9004301a41e883cf00f5006e010804522e244541dc911727e608c412185ab05960b2401a8227045e0f4c0c9837704ea00fc25881a10a0e0f3400d403f846200d411380f322e200842474035808a44542d5824304624fcc88b804d03a245c40108035007e012c0ee817680970b24165820d081201d40c889df089a07ca01fc24305920b2c88a85ab27e6093c02681d109fe065453a827526460cf201ac48f01e203cc05d98748043008401a91710462090c16582c9009602fc24581d1009a445408d803f0b5a089c03b811880ff00f40a4407b816e06b40054047867a002a01aca0708a900860238a070462090c16582c9004253c41e88ea7017e03cc0ca8a77041601ec6334021808e281c03f804506664fcc8b8904109b600d4010800e80ff3a9c84497df010a149c5bf8051832e003a023c04700a2012a037c00b0e22063a028c0bf009a03c2025ca0720a5011e02380bf01e60654143805100de1794025823107a229dc1218db918ce0b2c0f2807bb09207fa025c047017e03c4025806880df06542fc83dd05420a640379135087e12ca028c051020a08c2028c047017e03c402580f302c6281c03f80510466002a028c04701e65e9c1184047940e3a9a01fc11b30ea08c2007c051001d007611380850022093c0058069013a136c98c4011810a004488a804d049e16ac15b801d032605ec0be817704ea0efc05c878d004b0b44121401d80220ee402698a32a0e1e142c282468023009400e80113146089c2c284db032a00fc15b833d029e4e1c03e8454807f053400540258a0e009200ec01100f6628a008c0250a22090c0c981a901e600740418069079e0f44008401d804a000c046801d032611540979211008e00fc26d9044811b00f4023c06907a20f3c121819303520d0c22a800b017a01f4163905b056e1e4404d8154804b090c00e8025314616140f18047032a115409792110555009601282e5008e19f2012c0f3011a4a0c1728047003a0034414848b277a009401f8fe4811b0234202801d019a023c02d80910cba2f7a048c05b0122197404f409180b6084c59e8b52811f02340c997bd23160b94908408d85ca007400680df00d701ac0eb8e5880d701ac0344083899a4b1424593c080fb0b141214063965e018a03dc4db00d342e419f800a80c7009c92d80f480bf2f8c614931504c10176114825e803b1d3c0009160802352243ac81c316ba0b143c8815102a90026028800f00ba0074137800904e61614142801104ba153c822401180ba0144007801d04de002413980e5004e0a14110983300521ac401e8289238e411c13b850701490026142802701aa069c2a880090516040490b4009850a126c01380d50dea099c2a881a7044209b4135800f027e09742c198372a06485c89792250522200407d80fd001221843a3910d256e22dc2c786450a5a225c0a38010803b0174142805f00ba0144007801d00c606a403484c3071a116c1ff8401036901a6028800f00ba00740318273019a15ac142802705164dbc12e874d22c1))) (q (ReplayFast.packedGroup 5 0x72000c0130006000412180c7000e007c0d880208003006400987af000e002c121803b12760004007401980261b8c88c80130dbe137c26d803d0f5e001c002916103be07c43a68419145a006407940018ee61db449d800109ba1364bc183bd0661007e0029775000228b47d3804b1ca209f48074013801a141c00385150026007c0048023027e0e74087402384be024c1318185083e016a00fc65d0027003428a829f000e068c2838023003e004c04b80610dde009407b8171013d009628a829f020e61a402c803b075a03e442080528027003428a80070a0e0a7c011801f2f3e4c5406a88c3045a20d408080250076335c01d829f30d200b400983ad19c500966e68bb1069a32c2011c58d04c2021c12c8009045603540d2986924a2094c15683ad1e0a092200fc58d000e01c46178015044200ec5ef8171183500765ef8071166e143460d401580be01c2009cd5319c201648af8252801b1444009800d0a2a09a2006c0150cba004c0068515006d0036009851100060034070802900c900560098511004619740148cc880270054009865d001100560098009002614441218507002a185c5d9800f17821bbc0638583001660dc1c3803b1e2e2eb40768906802b004c2888b4880271c3400985110a0e001c0018187002a00743ce801f018a32d466480d50dde06143d7802100160584037962b248a1ac40d3877f1979008600380c70245007e3ce81870c2e0e4400f80d700ca504cbd281611212002c40480c70dc65dd40cf94690a964954086401f8722185c3ce819d0116626400580672ba60e646a3401d8496034c02d819d01160e440058067018e01540a940158cba034c006805a802714440038b31000e02245ec8003001b022c7284007800e089c00a96dd001a004c02a95070f0e001c0028207036e3c941b285ad040253240f784db008d005600a800d00260154a838789000a009200ac007044e0052009c007044e004c00ac2092db9004e0038215000e3a9c12182c7002605e4006401380a20082006c007145a001c005822722320944a5a85ad0b5e01447be866116f6007c0ba4007800e01140058243006200440428227007e007402682c5058e02f415380b70c9a04ea003c243000e10ac0188011010a00340e383072f4e004c01e82a105460cf4034914d2a160e6483e8b7f02ca0c12009c013009a090c0038003002202141138005058a46040b6858503d6621c36780788027090c0038003002200ec0188085001a004c00a8057009a0a9c2da850708520d12026c24300621152022c3d10039010e0038242807f08c412187af314a012c22a8a2d017a004433a81aa8077) (q (ReplayFast.packedGroup 4 0x2a001c005001a14540008011000e51a4001815b09c2137426793c1001e0024009806f002b0adc1bd40138aba3ae424c80da801316340138009165e03ba007c21700de0adc5338391234d000e0008005000e000c1b4806900fe0d9ca34803904850016006858d00020044003800507ee13841fe84df09b20764807820f009600aca348014800b141c006851500020044003800300261ac401e84e309b61334024800529e23a9a002c01127820124c1b829f0346001424c800f0de617f42c98ec1118e033c48183bd00160afc06d82b700aa102c11c40138a0e003428a8001002251a414f801302b6137400b8167107612646d98989001d005e0008013002205ca009c515001a0004a34829f0b1a001c0d1801100260a4c00c97f7067a002c77b960b0036017412890bd0b5e005c530854b0b262314419858d0566086401a834d04350066003800d0002004428a94690026141c001842b0762006400582b72cae00748258efb00fe1734008904b00fe392c019800504860ad480683f310ea42d482394bf1f35007600583d1079e0154695824300fa548c5769203056a08340bf80412e1d0066008946900260044183824300fa0b1c00c904b1e7600bc823401987a2055a009c29f0b1a0014a44904102ea3a9c02a82430016364400d805d0d72) (ReplayFast.packedGroup 1 0x8c40218001002200342c680070a2a001400184e309b6133426f98372782003c00d8013002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37626 : (runProg 6 (evenMask 217) (s37626,get4 s37626 0) p37626).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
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
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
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
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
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
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  intro h22 h30 h40 h76 h84 h86 h88 h94 h104 h106 h108 h118
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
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
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6505 u30 30) u40 40) u94 94) u104 104)
  have u95 := (R (R (R (R Z6506 u30 30) u40 40) u94 94) u104 104)
  have u47 := (R (R (R (R Z6507 u30 30) u40 40) u94 94) u104 104)
  have u111 := (R (R (R (R Z6508 u30 30) u40 40) u94 94) u104 104)
  have u54 := (R (R (R (R (R Z7716 u30 30) u40 40) u94 94) u104 104) u118 118)
  have good : Claims4 f s37626 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3451,(R (R Z7590 u40 40) u104 104),(R u1 Z3 1)⟩,⟨(R u79 Z742 79),Z4419,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u106 Z1756 106),Z5148,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2635 113),Z6740,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z150,Z3642,(R (R Z7820 u40 40) u104 104),Z150⟩,⟨Z980,Z4712,Z980,Z980⟩,⟨Z1942,(R Z5262 u84 84),Z1942,Z1942⟩,⟨(R u127 Z2849 127),Z6882,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3858,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1285,Z4859,Z1285,Z1285⟩,⟨(R u108 Z2225 108),Z5546,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3056 127),(R (R Z7120 u30 30) u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4116 u76 76),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1406,(R Z4993 u76 76),Z1406,Z1406⟩,⟨Z2390,Z5753,Z2390,Z2390⟩,⟨(R u63 Z3241 63),(R (R Z7274 u40 40) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3496,Z7663,(R u65 Z26 65)⟩,⟨(R u15 Z767 15),Z4496,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1812,Z5184,Z1812,Z1812⟩,⟨Z2671,Z6766,Z2671,Z2671⟩⟩,⟨⟨Z180,Z3684,Z180,Z180⟩,⟨(R Z1070 u86 86),(R Z4747 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1996,(R Z5280 u84 84),Z1996,Z1996⟩,⟨(R u113 Z2943 113),(R (R Z6925 u40 40) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z353,Z3894,Z353,Z353⟩,⟨Z1316,Z4903,Z1316,Z1316⟩,⟨Z2312,Z5579,Z2312,Z2312⟩,⟨(R u108 Z3105 108),(R (R Z7155 u40 40) u104 104),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R Z591 u44 44),Z4176,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5023 u76 76),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u49 Z2511 49),Z5786,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3271 63),(R (R Z7336 u40 40) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3553,(R (R Z7708 u30 30) u94 94),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4556,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u108 Z1853 108),(R Z5221 u84 84),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u54 (R u49 Z2706 49) 54),(R (R Z6807 u30 30) u94 94),(R u54 (R u49 Z2706 49) 54),(R u54 (R u49 Z2706 49) 54)⟩⟩,⟨⟨(R u65 Z232 65),Z3756,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1154 u24 24) u31 31),(R Z4773 u84 84),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨(R u106 Z2110 106),(R Z5305 u84 84),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z2989 u42 42),Z6993,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u1 Z414 1),Z3995,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1341,(R (R Z4927 u76 76) u84 84),Z1341,Z1341⟩,⟨(R Z2342 u111 111),Z5619,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u63 Z3128 63),Z7199,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4244 u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1499 u95 95),(R Z5053 u76 76),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2537 113),Z5814,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3318,(R (R Z7380 u40 40) u104 104),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3595,(R (R Z7753 u40 40) u104 104),(R u1 Z100 1)⟩,⟨Z938,Z4620,Z938,Z938⟩,⟨Z1905,(R Z5241 u84 84),Z1905,Z1905⟩,⟨(R u54 (R u22 Z2771 22) 54),Z6848,(R u54 (R u22 Z2771 22) 54),(R u54 (R u22 Z2771 22) 54)⟩⟩,⟨⟨Z277,Z3797,Z277,Z277⟩,⟨(R u88 (R Z1232 u86 86) 88),Z4818,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z5480,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3009,(R (R Z7042 u30 30) u94 94),Z3009,Z3009⟩⟩,⟨⟨Z471,(R Z4064 u76 76),Z471,Z471⟩,⟨(R Z1389 u95 95),(R Z4970 u76 76),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R Z2373 u42 42),Z5716,(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R u54 Z3188 54),(R (R Z7242 u30 30) u94 94),(R u54 Z3188 54),(R u54 Z3188 54)⟩⟩,⟨⟨Z710,Z4364,Z710,Z710⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5093,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2576 113),Z6713,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3393,Z7457,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3456,Z7620,(R u1 Z7 1)⟩,⟨(R u79 Z748 79),Z4432,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1771,Z5155,Z1771,Z1771⟩,⟨Z2652,Z6748,Z2652,Z2652⟩⟩,⟨⟨Z156,Z3652,Z156,Z156⟩,⟨Z990,Z4728,Z990,Z990⟩,⟨Z1957,(R Z5266 u84 84),Z1957,Z1957⟩,⟨Z2859,Z6898,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z318 15),Z3863,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1290,Z4872,Z1290,Z1290⟩,⟨(R u108 (R u106 Z2271 106) 108),Z5551,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u127 Z3063 127),(R (R Z7125 u30 30) u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4136,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1410,(R Z5003 u76 76),Z1410,Z1410⟩,⟨Z2394,Z5758,Z2394,Z2394⟩,⟨(R u127 Z3250 127),Z7280,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3506,(R (R Z7672 u40 40) u104 104),(R u65 Z30 65)⟩,⟨(R u79 Z788 79),Z4512,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1817,Z5189,Z1817,Z1817⟩,⟨Z2684,Z6770,Z2684,Z2684⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3701,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1075,(R Z4751 u84 84),Z1075,Z1075⟩,⟨(R (R Z2002 u40 40) u47 47),(R Z5284 u84 84),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R u113 Z2955 113),Z6943,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3922,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1323,(R Z4910 u76 76),Z1323,Z1323⟩,⟨(R Z2316 u47 47),Z5583,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u108 Z3111 108),(R (R Z7177 u30 30) u94 94),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4196 u84 84),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5027 u76 76),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u49 Z2524 49),Z5793,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3291 127),(R (R Z7347 u30 30) u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3566,(R (R (R (R Z7717 u30 30) u40 40) u94 94) u104 104),(R u65 Z65 65)⟩,⟨(R u22 Z882 22),Z4576,(R u22 Z882 22),(R u22 Z882 22)⟩,⟨Z1860,(R Z5225 u84 84),Z1860,Z1860⟩,⟨(R u113 Z2739 113),Z6820,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3761,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 Z1161 88),(R Z4778 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u108 (R u106 Z2163 106) 108),(R Z5309 u84 84),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u106 Z2994 106),(R (R Z7002 u40 40) u104 104),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u65 Z434 65),Z4008,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1366 u31 31),(R (R Z4933 u76 76) u84 84),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R Z2347 u111 111),Z5650,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u127 Z3151 127),Z7228,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z678,(R Z4252 u84 84),Z678,Z678⟩,⟨(R (R Z1629 u30 30) u31 31),(R Z5059 u84 84),(R (R Z1629 u30 30) u31 31),(R (R Z1629 u30 30) u31 31)⟩,⟨(R u49 Z2543 49),Z5835,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3324,(R (R Z7416 u40 40) u104 104),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3615,Z7772,(R u65 Z116 65)⟩,⟨Z960,Z4640,Z960,Z960⟩,⟨Z1919,(R Z5246 u84 84),Z1919,Z1919⟩,⟨(R u63 Z2814 63),Z6855,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z288,Z3820,Z288,Z288⟩,⟨Z1238,Z4824,Z1238,Z1238⟩,⟨(R u106 Z2181 106),Z5510,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3018,Z7049,Z3018,Z3018⟩⟩,⟨⟨(R Z483 u42 42),(R Z4080 u76 76),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1394,(R Z4976 u76 76),Z1394,Z1394⟩,⟨Z2378,Z5723,Z2378,Z2378⟩,⟨Z3215,Z7248,Z3215,Z3215⟩⟩,⟨⟨Z719,Z4384,Z719,Z719⟩,⟨Z1712,Z5110,Z1712,Z1712⟩,⟨(R u49 Z2595 49),Z6719,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3399,(R (R Z7471 u40 40) u104 104),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3463,(R (R Z7639 u30 30) u94 94),(R u1 Z18 1)⟩,⟨(R u15 Z759 15),Z4452,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1782,Z5160,Z1782,Z1782⟩,⟨Z2661,Z6754,Z2661,Z2661⟩⟩,⟨⟨Z161,Z3665,Z161,Z161⟩,⟨(R Z996 u24 24),(R Z4737 u76 76),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R Z1972 u104 104),(R Z5271 u84 84),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u88 Z2903 88),Z6908,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u79 Z334 79),Z3874,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1297,Z4882,Z1297,Z1297⟩,⟨(R u108 (R u106 Z2279 106) 108),Z5556,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R Z3092 u44 44),Z7131,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z557 79),Z4152,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1414,(R Z5011 u76 76),Z1414,Z1414⟩,⟨(R (R (R Z2476 u40 40) u44 44) u47 47),Z5766,(R (R (R Z2476 u40 40) u44 44) u47 47),(R (R (R Z2476 u40 40) u44 44) u47 47)⟩,⟨(R u127 (R (R Z3263 u95 95) u111 111) 127),Z7295,(R u127 (R (R Z3263 u95 95) u111 111) 127),(R u127 (R (R Z3263 u95 95) u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3515,(R (R Z7693 u30 30) u94 94),(R u1 Z36 1)⟩,⟨(R Z810 u76 76),Z4520,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1828,(R Z5208 u84 84),Z1828,Z1828⟩,⟨Z2694,Z6778,Z2694,Z2694⟩⟩,⟨⟨(R u1 Z200 1),Z3719,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u54 (R u22 Z1095 22) 54),Z4759,(R u54 (R u22 Z1095 22) 54),(R u54 (R u22 Z1095 22) 54)⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z5291 u84 84),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨Z2965,(R (R Z6975 u40 40) u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u88 Z382 88),Z3954,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1330,(R Z4917 u76 76),Z1330,Z1330⟩,⟨Z2326,Z5598,Z2326,Z2326⟩,⟨Z3115,Z7184,Z3115,Z3115⟩⟩,⟨⟨Z643,(R Z4212 u84 84),Z643,Z643⟩,⟨Z1490,(R Z5035 u76 76),Z1490,Z1490⟩,⟨(R u113 Z2528 113),Z5805,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3295 127),Z7353,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3579,(R (R Z7731 u30 30) u94 94),(R u65 Z69 65)⟩,⟨(R (R Z912 u84 84) u86 86),Z4584,(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z1873,(R Z5230 u84 84),Z1873,Z1873⟩,⟨(R Z2750 u118 118),(R (R (R (R Z6832 u30 30) u40 40) u94 94) u104 104),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z258,Z3765,Z258,Z258⟩,⟨(R Z1181 u95 95),(R Z4782 u84 84),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u106 Z2167 106),Z5421,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u106 Z3001 106),Z7012,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u65 Z447 65),Z4028,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1375,(R Z4952 u76 76),Z1375,Z1375⟩,⟨Z2352,Z5675,Z2352,Z2352⟩,⟨(R u127 Z3162 127),Z7232,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z694 u30 30),Z4328,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u88 Z1650 88),(R Z5064 u84 84),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u54 (R u49 Z2547 49) 54),Z5863,(R u54 (R u49 Z2547 49) 54),(R u54 (R u49 Z2547 49) 54)⟩,⟨Z3328,(R (R Z7434 u30 30) u94 94),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3619,(R (R Z7779 u40 40) u104 104),(R u65 Z127 65)⟩,⟨(R Z965 u84 84),Z4680,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1924,(R Z5253 u84 84),Z1924,Z1924⟩,⟨(R u63 Z2826 63),(R (R Z6863 u40 40) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z296 u86 86),Z3829,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1261,Z4837,Z1261,Z1261⟩,⟨Z2203,Z5530,Z2203,Z2203⟩,⟨(R u63 Z3025 63),(R (R Z7075 u40 40) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4092 u76 76),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1398,(R Z4981 u76 76),Z1398,Z1398⟩,⟨Z2382,Z5742,Z2382,Z2382⟩,⟨(R (R Z3227 u94 94) u118 118),Z7256,(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R Z723 u94 94),Z4404,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1735,Z5114,Z1735,Z1735⟩,⟨(R u49 Z2610 49),(R (R Z6724 u40 40) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3420,Z7487,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3489,(R (R Z7645 u40 40) u104 104),(R u65 Z22 65)⟩,⟨(R u15 Z763 15),Z4468,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1797,Z5164,Z1797,Z1797⟩,⟨Z2666,Z6760,Z2666,Z2666⟩⟩,⟨⟨Z165,Z3672,Z165,Z165⟩,⟨(R u22 Z1027 22),(R Z4741 u76 76),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z5275 u84 84),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u49 Z2926 49),Z6917,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3882,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1304,Z4898,Z1304,Z1304⟩,⟨(R u108 (R Z2293 u76 76) 108),Z5564,(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,⟨(R Z3096 u44 44),(R (R Z7145 u40 40) u104 104),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z587 u44 44),Z4156,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1421,(R Z5018 u76 76),Z1421,Z1421⟩,⟨(R u108 Z2492 108),Z5782,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u63 Z3267 63),(R (R Z7321 u30 30) u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3539,(R (R Z7699 u30 30) u94 94),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4540,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u108 Z1846 108),(R Z5216 u84 84),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2698 u84 84),(R (R Z6786 u40 40) u104 104),(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨(R u65 Z221 65),Z3735,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1148,Z4767,Z1148,Z1148⟩,⟨Z2095,(R Z5301 u84 84),Z2095,Z2095⟩,⟨Z2978,(R (R Z6988 u30 30) u94 94),Z2978,Z2978⟩⟩,⟨⟨(R u88 Z396 88),Z3980,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R Z1337 u94 94),(R (R Z4922 u76 76) u84 84),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2338,Z5607,Z2338,Z2338⟩,⟨Z3124,Z7193,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z648 79),(R Z4232 u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1494 u94 94) u95 95),(R Z5048 u76 76),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u113 Z2532 113),Z5810,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3299 127),Z7359,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨Z88,Z3589,(R (R Z7741 u40 40) u104 104),Z88⟩,⟨Z917,Z4604,Z917,Z917⟩,⟨Z1896,(R Z5234 u84 84),Z1896,Z1896⟩,⟨(R u54 (R u22 Z2766 22) 54),Z6839,(R u54 (R u22 Z2766 22) 54),(R u54 (R u22 Z2766 22) 54)⟩⟩,⟨⟨(R u22 Z263 22),Z3773,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u88 Z1228 88),Z4812,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u108 (R u106 Z2173 106) 108),Z5464,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u106 Z3005 106),(R (R Z7021 u40 40) u104 104),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z455,Z4044,Z455,Z455⟩,⟨Z1382,(R Z4965 u76 76),Z1382,Z1382⟩,⟨Z2362,Z5707,Z2362,Z2362⟩,⟨(R u127 Z3166 127),(R (R Z7238 u30 30) u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z702,Z4348,Z702,Z702⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5069 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2551 49),Z5869,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3357,(R (R Z7443 u30 30) u94 94),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z139,Z3635,(R (R Z7799 u40 40) u104 104),Z139⟩,⟨Z973,Z4696,Z973,Z973⟩,⟨(R u54 Z1932 54),(R Z5257 u84 84),(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨(R u127 Z2840 127),Z6870,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z300,Z3842,Z300,Z300⟩,⟨Z1267,Z4850,Z1267,Z1267⟩,⟨(R (R Z2214 u44 44) u47 47),Z5540,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨(R u127 Z3045 127),(R (R Z7107 u30 30) u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u106 Z504 106),(R Z4108 u76 76),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1402,(R Z4988 u76 76),Z1402,Z1402⟩,⟨(R u106 Z2386 106),Z5749,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u63 Z3233 63),(R (R Z7265 u40 40) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4414,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1751,Z5138,Z1751,Z1751⟩,⟨(R u113 Z2624 113),Z6733,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3436,(R (R Z7584 u30 30) u94 94),Z3436,Z3436⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3452,(R (R Z7614 u40 40) u104 104),(R u1 Z4 1)⟩,⟨(R u79 Z743 79),Z4420,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1761,Z5152,Z1761,Z1761⟩,⟨(R u113 Z2636 113),(R (R Z6741 u40 40) u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z152,Z3647,(R (R Z7827 u40 40) u104 104),Z152⟩,⟨Z984,Z4716,Z984,Z984⟩,⟨(R u54 Z1943 54),(R Z5263 u84 84),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u127 Z2850 127),Z6885,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z314 15),Z3860,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1286,Z4865,Z1286,Z1286⟩,⟨(R Z2241 u111 111),Z5547,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u127 Z3057 127),(R (R (R (R Z7121 u30 30) u40 40) u94 94) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4120 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1407,(R Z4999 u76 76),Z1407,Z1407⟩,⟨(R u106 Z2391 106),Z5755,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u63 (R (R Z3247 u31 31) u47 47) 63),(R (R Z7275 u40 40) u104 104),(R u63 (R (R Z3247 u31 31) u47 47) 63),(R u63 (R (R Z3247 u31 31) u47 47) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3498,(R (R Z7667 u40 40) u104 104),(R u65 Z27 65)⟩,⟨(R u15 Z768 15),Z4500,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1813,Z5186,Z1813,Z1813⟩,⟨Z2678,Z6767,Z2678,Z2678⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3686,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1071 u86 86),(R Z4748 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R (R Z1998 u40 40) u47 47),(R Z5281 u84 84),(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨(R u113 Z2947 113),Z6929,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z354,(R Z3898 u76 76),Z354,Z354⟩,⟨Z1317,(R (R Z4904 u76 76) u84 84),Z1317,Z1317⟩,⟨Z2313,Z5580,Z2313,Z2313⟩,⟨Z3106,(R (R Z7157 u40 40) u104 104),Z3106,Z3106⟩⟩,⟨⟨Z618,Z4180,Z618,Z618⟩,⟨(R Z1442 u84 84),(R Z5024 u76 76),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u49 Z2514 49),Z5787,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3272 63),Z7340,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3559,(R (R (R (R Z7712 u30 30) u40 40) u94 94) u104 104),(R u65 Z62 65)⟩,⟨Z864,Z4560,Z864,Z864⟩,⟨Z1854,(R Z5222 u84 84),Z1854,Z1854⟩,⟨(R u54 (R u49 Z2707 49) 54),Z6812,(R u54 (R u49 Z2707 49) 54),(R u54 (R u49 Z2707 49) 54)⟩⟩,⟨⟨(R u65 Z233 65),Z3758,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1156 88),(R Z4774 u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u106 Z2115 106),(R Z5306 u84 84),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R Z2990 u42 42),(R (R Z6994 u40 40) u104 104),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u1 Z415 1),Z3996,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1343,(R (R Z4928 u76 76) u84 84),Z1343,Z1343⟩,⟨(R Z2343 u111 111),Z5622,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u63 Z3136 63),(R (R Z7216 u30 30) u94 94),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4246 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1606,(R Z5054 u76 76),Z1606,Z1606⟩,⟨(R u113 Z2540 113),Z5815,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3319,(R (R Z7382 u40 40) u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3596,Z7763,(R u1 Z101 1)⟩,⟨Z940,Z4628,Z940,Z940⟩,⟨Z1906,(R Z5243 u84 84),Z1906,Z1906⟩,⟨(R u54 (R u22 Z2773 22) 54),(R (R Z6849 u40 40) u104 104),(R u54 (R u22 Z2773 22) 54),(R u54 (R u22 Z2773 22) 54)⟩⟩,⟨⟨Z282,Z3799,Z282,Z282⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),Z4820,(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R u108 (R u106 Z2178 106) 108),Z5502,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u106 Z3010 106),Z7045,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z473,(R Z4068 u76 76),Z473,Z473⟩,⟨(R Z1390 u95 95),(R Z4971 u76 76),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u106 Z2375 106),Z5717,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u54 Z3194 54),(R (R Z7244 u30 30) u94 94),(R u54 Z3194 54),(R u54 Z3194 54)⟩⟩,⟨⟨Z712,Z4368,Z712,Z712⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5101,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2577 113),Z6714,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3394,(R (R Z7461 u40 40) u104 104),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3458,Z7622,(R u1 Z9 1)⟩,⟨(R u79 Z751 79),Z4436,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1772,Z5156,Z1772,Z1772⟩,⟨Z2655,Z6749,Z2655,Z2655⟩⟩,⟨⟨Z158,Z3654,Z158,Z158⟩,⟨(R Z991 u24 24),Z4732,(R Z991 u24 24),(R Z991 u24 24)⟩,⟨Z1959,(R Z5267 u84 84),Z1959,Z1959⟩,⟨(R u54 Z2860 54),Z6901,(R u54 Z2860 54),(R u54 Z2860 54)⟩⟩,⟨⟨(R u15 Z320 15),Z3864,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1291,Z4873,Z1291,Z1291⟩,⟨(R u108 Z2273 108),Z5553,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3068,(R (R Z7127 u30 30) u94 94),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z551 79),Z4140,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1411,(R Z5008 u76 76),Z1411,Z1411⟩,⟨Z2398,Z5759,Z2398,Z2398⟩,⟨(R u127 Z3253 127),Z7287,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3508,(R (R Z7688 u30 30) u94 94),(R u65 Z32 65)⟩,⟨(R u79 Z792 79),Z4516,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1818,Z5190,Z1818,Z1818⟩,⟨Z2685,(R (R Z6772 u40 40) u104 104),Z2685,Z2685⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3703,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u22 Z1082 22),Z4754,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2015,(R Z5288 u84 84),Z2015,Z2015⟩,⟨(R u113 Z2956 113),(R (R Z6960 u30 30) u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3938,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1324,(R Z4911 u76 76),Z1324,Z1324⟩,⟨(R Z2317 u47 47),Z5584,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨Z3112,Z7178,Z3112,Z3112⟩⟩,⟨⟨(R u15 Z632 15),(R Z4200 u84 84),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1447,(R Z5028 u76 76),Z1447,Z1447⟩,⟨(R u113 Z2525 113),Z5794,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3292 127),(R (R Z7349 u30 30) u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3572,(R (R Z7719 u30 30) u94 94),(R u65 Z66 65)⟩,⟨Z888,Z4577,Z888,Z888⟩,⟨(R u108 Z1864 108),(R Z5226 u84 84),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u113 Z2743 113),(R (R Z6822 u40 40) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z244,Z3762,Z244,Z244⟩,⟨(R u88 Z1162 88),(R Z4779 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5310 u84 84),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z2995,Z7005,Z2995,Z2995⟩⟩,⟨⟨(R u65 Z437 65),Z4012,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1369,(R (R Z4934 u76 76) u84 84),Z1369,Z1369⟩,⟨Z2348,Z5652,Z2348,Z2348⟩,⟨(R u127 Z3152 127),Z7229,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z689,Z4316,Z689,Z689⟩,⟨(R (R (R Z1630 u24 24) u30 30) u31 31),(R Z5060 u84 84),(R (R (R Z1630 u24 24) u30 30) u31 31),(R (R (R Z1630 u24 24) u30 30) u31 31)⟩,⟨(R u49 Z2544 49),Z5836,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3325,(R (R Z7423 u30 30) u94 94),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3616,Z7773,(R u65 Z117 65)⟩,⟨Z961,Z4644,Z961,Z961⟩,⟨Z1920,(R Z5248 u84 84),Z1920,Z1920⟩,⟨(R u63 Z2815 63),(R (R Z6856 u40 40) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z291,Z3823,Z291,Z291⟩,⟨Z1239,Z4825,Z1239,Z1239⟩,⟨(R u106 Z2182 106),Z5511,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u63 Z3019 63),(R (R Z7057 u30 30) u94 94),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4084 u76 76),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1395,(R Z4977 u76 76),Z1395,Z1395⟩,⟨(R u106 Z2379 106),Z5724,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R Z3224 u118 118),Z7249,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R Z720 u94 94),Z4388,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1724,Z5111,Z1724,Z1724⟩,⟨(R u49 Z2597 49),(R (R Z6720 u30 30) u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3412,(R (R Z7473 u40 40) u104 104),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3465,(R (R Z7640 u30 30) u94 94),(R u65 Z19 65)⟩,⟨(R u15 Z760 15),Z4456,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1788,Z5161,Z1788,Z1788⟩,⟨Z2662,Z6755,Z2662,Z2662⟩⟩,⟨⟨Z162,Z3666,Z162,Z162⟩,⟨Z1023,(R Z4738 u76 76),Z1023,Z1023⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5272 u84 84),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R (R Z2906 u104 104) u118 118),Z6909,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u79 Z335 79),Z3875,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1298,Z4890,Z1298,Z1298⟩,⟨(R u108 (R u106 Z2280 106) 108),Z5557,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3093,Z7133,Z3093,Z3093⟩⟩,⟨⟨(R Z562 u76 76),Z4153,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1415,(R Z5012 u76 76),Z1415,Z1415⟩,⟨(R (R Z2477 u44 44) u47 47),Z5776,(R (R Z2477 u44 44) u47 47),(R (R Z2477 u44 44) u47 47)⟩,⟨Z3264,(R (R Z7296 u30 30) u94 94),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3528,(R (R Z7694 u30 30) u94 94),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4524,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1834,(R Z5212 u84 84),Z1834,Z1834⟩,⟨(R Z2695 u84 84),Z6781,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u1 Z201 1),Z3721,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R (R u22 Z1097 22) u24 24) u30 30),Z4764,(R (R (R u22 Z1097 22) u24 24) u30 30),(R (R (R u22 Z1097 22) u24 24) u30 30)⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z5298 u84 84),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨Z2966,(R (R Z6982 u30 30) u94 94),Z2966,Z2966⟩⟩,⟨⟨(R u88 Z385 88),Z3966,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1334,(R Z4918 u76 76),Z1334,Z1334⟩,⟨Z2329,Z5599,Z2329,Z2329⟩,⟨(R u108 Z3116 108),Z7185,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4216 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1491,(R Z5043 u76 76),Z1491,Z1491⟩,⟨(R u113 Z2529 113),Z5806,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3296 127),Z7354,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3581,Z7733,(R u65 Z70 65)⟩,⟨(R (R Z913 u84 84) u86 86),Z4588,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1879,(R Z5231 u84 84),Z1879,Z1879⟩,⟨(R u54 (R u22 Z2757 22) 54),(R (R Z6835 u30 30) u94 94),(R u54 (R u22 Z2757 22) 54),(R u54 (R u22 Z2757 22) 54)⟩⟩,⟨⟨(R u22 Z259 22),Z3767,(R u22 Z259 22),(R u22 Z259 22)⟩,⟨(R u88 Z1216 88),(R Z4783 u84 84),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u106 Z2170 106),Z5429,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3002,(R (R Z7016 u40 40) u104 104),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z449 65),Z4032,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1376,(R Z4956 u76 76),Z1376,Z1376⟩,⟨Z2356,Z5679,Z2356,Z2356⟩,⟨(R u127 Z3163 127),Z7234,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z695 u30 30),Z4332,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u88 Z1652 88),(R Z5065 u84 84),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u54 (R u49 Z2548 49) 54),Z5865,(R u54 (R u49 Z2548 49) 54),(R u54 (R u49 Z2548 49) 54)⟩,⟨Z3351,(R (R (R (R Z7437 u30 30) u40 40) u94 94) u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3620,(R (R Z7781 u40 40) u104 104),(R u65 Z128 65)⟩,⟨(R Z966 u84 84),Z4684,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1929,(R Z5254 u84 84),Z1929,Z1929⟩,⟨Z2829,(R (R Z6865 u40 40) u104 104),Z2829,Z2829⟩⟩,⟨⟨(R Z297 u86 86),Z3830,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1262,Z4845,Z1262,Z1262⟩,⟨Z2204,Z5531,Z2204,Z2204⟩,⟨(R u63 Z3030 63),Z7078,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4098 u76 76),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1399,(R Z4982 u76 76),Z1399,Z1399⟩,⟨Z2383,Z5746,Z2383,Z2383⟩,⟨(R (R Z3228 u94 94) u118 118),(R (R Z7258 u40 40) u104 104),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z726 15),Z4408,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1736 u42 42),Z5118,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2621 113),Z6727,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3432,(R (R Z7567 u30 30) u94 94),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3491,(R (R Z7653 u40 40) u104 104),(R u65 Z23 65)⟩,⟨(R u15 Z764 15),Z4472,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1798,Z5171,Z1798,Z1798⟩,⟨Z2667,Z6761,Z2667,Z2667⟩⟩,⟨⟨Z166,Z3680,Z166,Z166⟩,⟨Z1063,(R Z4742 u76 76),Z1063,Z1063⟩,⟨Z1977,(R Z5276 u84 84),Z1977,Z1977⟩,⟨(R u49 Z2929 49),Z6919,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3883,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1308,Z4899,Z1308,Z1308⟩,⟨Z2295,Z5565,Z2295,Z2295⟩,⟨(R Z3097 u44 44),Z7148,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z588 u44 44),Z4160,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1424,(R Z5019 u76 76),Z1424,Z1424⟩,⟨(R u108 Z2493 108),Z5783,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u63 Z3268 63),(R (R Z7332 u30 30) u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3540,(R (R Z7701 u30 30) u94 94),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4544,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1847,(R Z5218 u84 84),Z1847,Z1847⟩,⟨(R Z2699 u84 84),Z6789,(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨(R u65 Z225 65),Z3738,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1150 u24 24) u31 31),(R Z4770 u84 84),(R (R Z1150 u24 24) u31 31),(R (R Z1150 u24 24) u31 31)⟩,⟨Z2096,(R Z5302 u84 84),Z2096,Z2096⟩,⟨Z2980,(R (R Z6989 u30 30) u94 94),Z2980,Z2980⟩⟩,⟨⟨(R Z401 u104 104),(R Z3984 u84 84),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1338,(R (R Z4923 u76 76) u84 84),Z1338,Z1338⟩,⟨Z2339,Z5608,Z2339,Z2339⟩,⟨(R u63 Z3125 63),Z7194,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4236 u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z5050 u76 76),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u113 Z2533 113),Z5811,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3300 127),(R (R Z7363 u40 40) u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3591,Z7744,(R u1 Z89 1)⟩,⟨Z922,Z4608,Z922,Z922⟩,⟨Z1899,(R Z5236 u84 84),Z1899,Z1899⟩,⟨(R u54 Z2767 54),(R (R Z6841 u40 40) u104 104),(R u54 Z2767 54),(R u54 Z2767 54)⟩⟩,⟨⟨(R u22 Z267 22),Z3774,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z4814,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R u108 (R u106 Z2174 106) 108),Z5470,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨Z3006,Z7031,Z3006,Z3006⟩⟩,⟨⟨Z459,Z4048,Z459,Z459⟩,⟨Z1383,(R Z4966 u76 76),Z1383,Z1383⟩,⟨Z2363,Z5708,Z2363,Z2363⟩,⟨Z3175,(R (R Z7239 u30 30) u94 94),Z3175,Z3175⟩⟩,⟨⟨Z704,Z4352,Z704,Z704⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5070 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2569 113),Z5870,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3359,Z7445,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z141,Z3637,(R (R Z7800 u40 40) u104 104),Z141⟩,⟨Z974,Z4700,Z974,Z974⟩,⟨Z1933,(R Z5258 u84 84),Z1933,Z1933⟩,⟨(R u127 Z2841 127),Z6871,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z302 15),Z3847,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1268,Z4855,Z1268,Z1268⟩,⟨(R u108 Z2217 108),Z5541,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3049 127),(R (R Z7111 u40 40) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u106 Z505 106),(R Z4109 u76 76),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1403,(R Z4989 u76 76),Z1403,Z1403⟩,⟨(R u106 Z2387 106),Z5750,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u63 Z3234 63),Z7268,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4415,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u106 Z1752 106),Z5139,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2632 113),Z6736,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3437,(R (R Z7585 u30 30) u94 94),Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3454,(R (R Z7615 u40 40) u104 104),(R u1 Z5 1)⟩,⟨(R u79 Z744 79),Z4424,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1765,Z5153,Z1765,Z1765⟩,⟨Z2645,Z6744,Z2645,Z2645⟩⟩,⟨⟨Z153,Z3649,(R (R Z7829 u40 40) u104 104),Z153⟩,⟨Z985,Z4720,Z985,Z985⟩,⟨(R u54 Z1944 54),(R Z5264 u84 84),(R u54 Z1944 54),(R u54 Z1944 54)⟩,⟨(R u127 Z2852 127),(R (R Z6890 u30 30) u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z315 15),Z3861,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1287,Z4866,Z1287,Z1287⟩,⟨(R u108 (R u106 Z2269 106) 108),Z5548,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u127 Z3061 127),(R (R Z7122 u30 30) u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4124 u84 84),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1408,(R Z5001 u76 76),Z1408,Z1408⟩,⟨(R u106 Z2392 106),Z5756,(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R u127 Z3248 127),(R (R Z7277 u40 40) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3500,(R (R Z7669 u40 40) u104 104),(R u65 Z28 65)⟩,⟨(R u79 Z786 79),Z4504,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1814,Z5187,Z1814,Z1814⟩,⟨Z2679,(R (R Z6768 u30 30) u94 94),Z2679,Z2679⟩⟩,⟨⟨(R Z189 u76 76),Z3688,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1072 u86 86),(R Z4749 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R Z1999 u40 40) u47 47),(R Z5282 u84 84),(R (R Z1999 u40 40) u47 47),(R (R Z1999 u40 40) u47 47)⟩,⟨(R u113 Z2952 113),Z6937,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z374 u24 24),Z3902,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1318,(R Z4907 u76 76),Z1318,Z1318⟩,⟨Z2314,Z5581,Z2314,Z2314⟩,⟨(R u108 Z3107 108),Z7173,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u15 Z621 15),Z4184,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5025 u76 76),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u49 Z2515 49),Z5788,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3273 63),(R (R Z7343 u30 30) u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3561,(R (R (R (R Z7714 u30 30) u40 40) u94 94) u104 104),(R u65 Z63 65)⟩,⟨(R u22 Z875 22),Z4568,(R u22 Z875 22),(R u22 Z875 22)⟩,⟨(R u108 Z1858 108),(R Z5223 u84 84),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u49 Z2719 49),(R (R Z6818 u30 30) u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3759,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 Z1158 88),(R Z4775 u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u106 Z2116 106),(R Z5307 u84 84),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R Z2991 u42 42),Z6997,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u1 Z424 1),Z4000,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1363 u31 31),(R (R Z4929 u76 76) u84 84),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R Z2344 u111 111),Z5623,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u63 Z3138 63),(R (R Z7220 u40 40) u104 104),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z669,(R Z4248 u84 84),Z669,Z669⟩,⟨(R (R (R Z1627 u24 24) u30 30) u31 31),(R Z5055 u76 76),(R (R (R Z1627 u24 24) u30 30) u31 31),(R (R (R Z1627 u24 24) u30 30) u31 31)⟩,⟨Z2541,Z5816,Z2541,Z2541⟩,⟨Z3320,Z7392,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3613,Z7767,(R u1 Z104 1)⟩,⟨Z941,Z4632,Z941,Z941⟩,⟨Z1911,(R Z5244 u84 84),Z1911,Z1911⟩,⟨(R u54 Z2774 54),Z6850,(R u54 Z2774 54),(R u54 Z2774 54)⟩⟩,⟨⟨Z284,Z3800,Z284,Z284⟩,⟨Z1235,Z4822,Z1235,Z1235⟩,⟨(R u106 Z2179 106),Z5506,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u106 Z3011 106),(R (R Z7046 u40 40) u104 104),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨Z476,(R Z4072 u76 76),Z476,Z476⟩,⟨(R Z1392 u95 95),(R Z4973 u76 76),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2376,Z5721,Z2376,Z2376⟩,⟨(R Z3200 u30 30),(R (R Z7245 u30 30) u94 94),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z715,Z4372,Z715,Z715⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5106,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2593 u118 118),Z6715,(R Z2593 u118 118),(R Z2593 u118 118)⟩,⟨Z3395,(R (R Z7468 u40 40) u104 104),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3460,(R (R Z7633 u30 30) u94 94),(R u1 Z12 1)⟩,⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z4440,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨Z1773,Z5157,Z1773,Z1773⟩,⟨Z2656,Z6752,Z2656,Z2656⟩⟩,⟨⟨Z159,Z3656,Z159,Z159⟩,⟨(R Z992 u24 24),(R Z4733 u76 76),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z1968,(R Z5268 u84 84),Z1968,Z1968⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6906 u30 30) u94 94),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z328 79),Z3866,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1292,Z4874,Z1292,Z1292⟩,⟨(R u108 Z2274 108),Z5554,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3071,Z7129,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z555 79),Z4144,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1412,(R Z5009 u76 76),Z1412,Z1412⟩,⟨Z2454,Z5760,Z2454,Z2454⟩,⟨(R u127 Z3254 127),Z7289,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3510,(R (R Z7689 u30 30) u94 94),(R u65 Z34 65)⟩,⟨(R u79 Z793 79),Z4517,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1821,Z5191,Z1821,Z1821⟩,⟨Z2687,Z6775,Z2687,Z2687⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3706,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u54 (R u22 Z1083 22) 54),Z4757,(R u54 (R u22 Z1083 22) 54),(R u54 (R u22 Z1083 22) 54)⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z5289 u84 84),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u113 Z2958 113),(R (R Z6964 u40 40) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3942,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1328,(R Z4912 u76 76),Z1328,Z1328⟩,⟨(R Z2318 u47 47),Z5585,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u108 Z3113 108),Z7179,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4204 u84 84),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R (R Z1470 u30 30) u31 31),(R Z5032 u76 76),(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨(R u113 Z2526 113),Z5803,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3293 127),(R (R Z7350 u30 30) u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3575,(R (R Z7727 u30 30) u94 94),(R u65 Z67 65)⟩,⟨Z910,Z4579,Z910,Z910⟩,⟨(R Z1867 u104 104),(R Z5227 u84 84),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2744 113),Z6826,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z247,Z3763,Z247,Z247⟩,⟨Z1168,(R Z4780 u84 84),Z1168,Z1168⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z5311 u84 84),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u106 Z2997 106),Z7006,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u65 Z440 65),Z4016,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1370,(R (R Z4935 u76 76) u84 84),Z1370,Z1370⟩,⟨Z2350,Z5663,Z2350,Z2350⟩,⟨(R u127 Z3153 127),Z7230,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z692 u30 30),Z4320,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R (R Z1631 u24 24) u31 31),(R Z5062 u84 84),(R (R Z1631 u24 24) u31 31),(R (R Z1631 u24 24) u31 31)⟩,⟨(R u49 Z2545 49),Z5837,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3326,(R (R Z7427 u40 40) u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3617,(R (R Z7776 u40 40) u104 104),(R u65 Z118 65)⟩,⟨Z962,Z4648,Z962,Z962⟩,⟨Z1922,(R Z5249 u84 84),Z1922,Z1922⟩,⟨(R u63 Z2820 63),Z6859,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R Z294 u86 86),Z3826,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1259,Z4829,Z1259,Z1259⟩,⟨(R u106 Z2187 106),Z5518,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u63 Z3023 63),(R (R Z7061 u40 40) u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4086 u76 76),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1396,(R Z4978 u76 76),Z1396,Z1396⟩,⟨(R u106 Z2380 106),Z5731,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R (R Z3225 u94 94) u118 118),(R (R Z7250 u40 40) u104 104),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R Z721 u94 94),Z4392,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1733 u42 42),Z5112,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2598 49),Z6721,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3417,Z7475,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3467,(R (R Z7642 u30 30) u94 94),(R u65 Z20 65)⟩,⟨(R u15 Z761 15),Z4460,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1789,Z5162,Z1789,Z1789⟩,⟨Z2664,Z6756,Z2664,Z2664⟩⟩,⟨⟨Z163,Z3668,Z163,Z163⟩,⟨(R u22 Z1025 22),(R Z4739 u76 76),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z5273 u84 84),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u49 Z2920 49),(R (R Z6910 u40 40) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3880,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1302,Z4893,Z1302,Z1302⟩,⟨(R u108 (R u106 Z2282 106) 108),Z5558,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R Z3094 u44 44),(R (R Z7138 u40 40) u104 104),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z567,Z4154,Z567,Z567⟩,⟨Z1416,(R Z5013 u76 76),Z1416,Z1416⟩,⟨(R (R Z2478 u40 40) u47 47),Z5778,(R (R Z2478 u40 40) u47 47),(R (R Z2478 u40 40) u47 47)⟩,⟨(R u63 Z3265 63),(R (R Z7300 u40 40) u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3536,(R (R Z7696 u30 30) u94 94),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4532,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z5213 u84 84),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R Z2696 u84 84),(R (R Z6782 u30 30) u94 94),(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R u1 Z206 1),Z3722,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1129,Z4765,Z1129,Z1129⟩,⟨(R Z2029 u111 111),(R Z5299 u84 84),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2969,(R (R Z6984 u30 30) u94 94),Z2969,Z2969⟩⟩,⟨⟨(R u88 Z391 88),Z3970,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R Z1335 u94 94),(R Z4919 u76 76),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2330,Z5605,Z2330,Z2330⟩,⟨(R u108 Z3117 108),Z7190,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4220 u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1492,(R Z5044 u76 76),Z1492,Z1492⟩,⟨(R u113 Z2530 113),Z5807,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3297 127),(R (R Z7355 u40 40) u104 104),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3585,(R (R Z7734 u40 40) u104 104),(R u65 Z71 65)⟩,⟨(R Z914 u84 84),Z4592,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1880,(R Z5232 u84 84),Z1880,Z1880⟩,⟨(R u54 Z2761 54),(R (R Z6836 u30 30) u94 94),(R u54 Z2761 54),(R u54 Z2761 54)⟩⟩,⟨⟨(R u22 Z261 22),Z3769,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u88 Z1217 88),Z4799,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u106 Z2171 106),Z5430,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u106 Z3003 106),(R (R Z7018 u40 40) u104 104),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u65 Z450 65),Z4036,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1377,(R Z4957 u76 76),Z1377,Z1377⟩,⟨Z2357,Z5705,Z2357,Z2357⟩,⟨(R u127 Z3164 127),Z7235,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z696 u30 30),Z4336,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R (R Z1655 u94 94) u95 95),(R Z5067 u84 84),(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,⟨(R u49 Z2549 49),Z5867,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3352,(R (R Z7440 u30 30) u94 94),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3632,Z7784,(R u65 Z129 65)⟩,⟨(R Z967 u84 84),Z4688,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u54 Z1930 54),(R Z5255 u84 84),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u127 Z2834 127),(R (R Z6866 u40 40) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z298 u86 86),Z3831,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1264,Z4846,Z1264,Z1264⟩,⟨(R (R Z2211 u44 44) u47 47),Z5532,(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨(R u63 Z3036 63),(R (R Z7096 u30 30) u94 94),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z502,(R Z4100 u76 76),Z502,Z502⟩,⟨Z1400,(R Z4983 u76 76),Z1400,Z1400⟩,⟨Z2384,Z5747,Z2384,Z2384⟩,⟨(R (R Z3229 u94 94) u118 118),Z7261,(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z727 15),Z4412,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1737 u42 42),Z5125,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2622 113),Z6728,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3433,(R (R Z7578 u30 30) u94 94),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3493,Z7657,(R u65 Z24 65)⟩,⟨(R u15 Z765 15),Z4476,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1808,Z5180,Z1808,Z1808⟩,⟨Z2668,Z6763,Z2668,Z2668⟩⟩,⟨⟨Z167,Z3682,Z167,Z167⟩,⟨Z1064,(R Z4743 u76 76),Z1064,Z1064⟩,⟨Z1989,(R Z5277 u84 84),Z1989,Z1989⟩,⟨(R u49 Z2932 49),(R (R Z6921 u30 30) u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3885,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1311 u30 30),Z4900,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2300,Z5574,Z2300,Z2300⟩,⟨(R u108 Z3100 108),(R (R Z7152 u40 40) u104 104),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R Z589 u44 44),Z4168,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1427,(R Z5020 u76 76),Z1427,Z1427⟩,⟨(R (R Z2504 u104 104) u111 111),Z5784,(R (R Z2504 u104 104) u111 111),(R (R Z2504 u104 104) u111 111)⟩,⟨(R u63 Z3269 63),Z7333,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3542,(R (R Z7702 u30 30) u94 94),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4548,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1848,(R Z5219 u84 84),Z1848,Z1848⟩,⟨Z2700,Z6790,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z226 65),Z3739,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1151 u24 24) u31 31),(R Z4771 u84 84),(R (R Z1151 u24 24) u31 31),(R (R Z1151 u24 24) u31 31)⟩,⟨(R Z2107 u42 42),(R Z5303 u84 84),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z2986 u42 42),(R (R Z6991 u30 30) u94 94),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z406,Z3992,Z406,Z406⟩,⟨(R Z1339 u94 94),(R (R Z4924 u76 76) u84 84),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2340,Z5614,Z2340,Z2340⟩,⟨(R u63 Z3126 63),(R (R Z7195 u40 40) u104 104),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4238 u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z5051 u76 76),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u113 Z2534 113),Z5812,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3316,Z7367,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3593,(R (R Z7750 u40 40) u104 104),(R u1 Z91 1)⟩,⟨Z923,Z4612,Z923,Z923⟩,⟨Z1900,(R Z5237 u84 84),Z1900,Z1900⟩,⟨(R u54 (R u22 Z2768 22) 54),Z6844,(R u54 (R u22 Z2768 22) 54),(R u54 (R u22 Z2768 22) 54)⟩⟩,⟨⟨Z269,Z3793,Z269,Z269⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z4816,(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R u108 (R u106 Z2175 106) 108),Z5471,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u106 Z3007 106),Z7037,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z460,(R Z4052 u76 76),Z460,Z460⟩,⟨Z1387,(R Z4968 u76 76),Z1387,Z1387⟩,⟨Z2364,Z5714,Z2364,Z2364⟩,⟨Z3177,(R (R Z7240 u30 30) u94 94),Z3177,Z3177⟩⟩,⟨⟨Z706,Z4356,Z706,Z706⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5071 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2570 113),Z5871,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3380,(R (R Z7446 u40 40) u104 104),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z146,Z3639,(R (R Z7802 u40 40) u104 104),Z146⟩,⟨Z978,Z4704,Z978,Z978⟩,⟨(R u54 Z1934 54),(R Z5259 u84 84),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u127 Z2846 127),Z6878,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z305 15),Z3848,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1282,Z4857,Z1282,Z1282⟩,⟨(R u108 Z2223 108),Z5542,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3050 127),(R (R Z7118 u30 30) u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4111 u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1404,(R Z4990 u76 76),Z1404,Z1404⟩,⟨Z2388,Z5751,Z2388,Z2388⟩,⟨(R u63 Z3237 63),Z7269,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4416,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u106 Z1753 106),Z5144,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2633 113),(R (R Z6737 u30 30) u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3439,(R (R Z7587 u30 30) u94 94),Z3439,Z3439⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3455,(R (R Z7617 u40 40) u104 104),(R u1 Z6 1)⟩,⟨(R u79 Z747 79),Z4428,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1770,Z5154,Z1770,Z1770⟩,⟨Z2647,Z6745,Z2647,Z2647⟩⟩,⟨⟨Z154,Z3651,(R (R Z7831 u40 40) u104 104),Z154⟩,⟨Z986,Z4724,Z986,Z986⟩,⟨(R Z1946 u40 40),(R Z5265 u84 84),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2855,(R (R Z6894 u40 40) u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u15 Z317 15),Z3862,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1288,Z4867,Z1288,Z1288⟩,⟨(R u108 (R u106 Z2270 106) 108),Z5550,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u127 Z3062 127),(R (R Z7124 u30 30) u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4132,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1409,(R Z5002 u76 76),Z1409,Z1409⟩,⟨(R u106 Z2393 106),Z5757,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3249 127),Z7279,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3505,(R (R Z7670 u40 40) u104 104),(R u65 Z29 65)⟩,⟨(R u79 Z787 79),Z4508,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1815,Z5188,Z1815,Z1815⟩,⟨Z2681,Z6769,Z2681,Z2681⟩⟩,⟨⟨(R Z190 u84 84),Z3697,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1074 u86 86),(R Z4750 u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R Z2001 u40 40) u47 47),(R Z5283 u84 84),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u113 Z2953 113),(R (R Z6939 u40 40) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z375 u40 40),Z3918,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1322,(R Z4908 u76 76),Z1322,Z1322⟩,⟨Z2315,Z5582,Z2315,Z2315⟩,⟨Z3110,Z7176,Z3110,Z3110⟩⟩,⟨⟨(R u15 Z622 15),Z4188,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5026 u76 76),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u49 Z2518 49),Z5792,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3274 63),(R (R (R (R Z7346 u30 30) u40 40) u94 94) u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3564,(R (R (R (R Z7715 u30 30) u40 40) u94 94) u104 104),(R u65 Z64 65)⟩,⟨(R u22 Z881 22),Z4572,(R u22 Z881 22),(R u22 Z881 22)⟩,⟨(R u108 Z1859 108),(R Z5224 u84 84),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u113 Z2738 113),Z6819,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3760,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u88 Z1159 88),(R Z4776 u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2135,(R Z5308 u84 84),Z2135,Z2135⟩,⟨Z2992,Z6998,Z2992,Z2992⟩⟩,⟨⟨(R u1 Z426 1),Z4004,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1364 u31 31),(R (R Z4932 u76 76) u84 84),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R Z2345 u111 111),Z5639,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u63 Z3140 63),(R (R Z7227 u30 30) u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z671,(R Z4250 u84 84),Z671,Z671⟩,⟨(R (R (R Z1628 u24 24) u30 30) u31 31),(R Z5056 u76 76),(R (R (R Z1628 u24 24) u30 30) u31 31),(R (R (R Z1628 u24 24) u30 30) u31 31)⟩,⟨(R u54 (R u49 Z2542 49) 54),Z5834,(R u54 (R u49 Z2542 49) 54),(R u54 (R u49 Z2542 49) 54)⟩,⟨Z3321,(R (R Z7412 u30 30) u94 94),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3614,(R (R Z7769 u40 40) u104 104),(R u65 Z115 65)⟩,⟨Z943,Z4636,Z943,Z943⟩,⟨Z1918,(R Z5245 u84 84),Z1918,Z1918⟩,⟨Z2806,Z6852,Z2806,Z2806⟩⟩,⟨⟨Z286,Z3813,Z286,Z286⟩,⟨Z1236,Z4823,Z1236,Z1236⟩,⟨(R u106 Z2180 106),Z5508,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3013,Z7047,Z3013,Z3013⟩⟩,⟨⟨(R Z482 u42 42),(R Z4076 u76 76),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R Z1393 u95 95),(R Z4975 u76 76),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2377,Z5722,Z2377,Z2377⟩,⟨Z3209,(R (R Z7247 u30 30) u94 94),Z3209,Z3209⟩⟩,⟨⟨(R Z718 u94 94),Z4380,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5109,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2594,Z6716,Z2594,Z2594⟩,⟨Z3397,(R (R Z7470 u40 40) u104 104),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3462,(R (R (R (R Z7636 u30 30) u40 40) u94 94) u104 104),(R u1 Z15 1)⟩,⟨Z758,Z4448,Z758,Z758⟩,⟨Z1774,Z5159,Z1774,Z1774⟩,⟨Z2660,(R (R Z6753 u30 30) u94 94),Z2660,Z2660⟩⟩,⟨⟨Z160,Z3661,Z160,Z160⟩,⟨(R Z995 u24 24),(R (R Z4734 u76 76) u84 84),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5269 u84 84),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u88 Z2892 88),Z6907,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u79 Z331 79),Z3868,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1296,Z4875,Z1296,Z1296⟩,⟨(R u108 Z2276 108),Z5555,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3086,(R (R Z7130 u40 40) u104 104),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z556 79),Z4148,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1413,(R Z5010 u76 76),Z1413,Z1413⟩,⟨(R (R (R Z2475 u40 40) u44 44) u47 47),Z5765,(R (R (R Z2475 u40 40) u44 44) u47 47),(R (R (R Z2475 u40 40) u44 44) u47 47)⟩,⟨(R u127 Z3257 127),Z7291,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨Z35,Z3512,(R (R (R (R Z7690 u30 30) u40 40) u94 94) u104 104),Z35⟩,⟨(R u79 Z794 79),Z4518,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1822,Z5192,Z1822,Z1822⟩,⟨Z2690,Z6776,Z2690,Z2690⟩⟩,⟨⟨Z194,Z3716,Z194,Z194⟩,⟨(R u54 (R u22 Z1086 22) 54),Z4758,(R u54 (R u22 Z1086 22) 54),(R u54 (R u22 Z1086 22) 54)⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z5290 u84 84),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨Z2961,(R (R Z6971 u30 30) u94 94),Z2961,Z2961⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3950,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1329,(R Z4916 u76 76),Z1329,Z1329⟩,⟨(R Z2319 u47 47),Z5586,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u108 Z3114 108),(R (R Z7181 u40 40) u104 104),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4208 u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1471 u30 30) u31 31),(R Z5033 u76 76),(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨(R u113 Z2527 113),Z5804,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3294 127),(R (R Z7352 u30 30) u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3578,(R (R Z7729 u30 30) u94 94),(R u65 Z68 65)⟩,⟨(R (R Z911 u84 84) u86 86),Z4580,(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1871,(R Z5229 u84 84),Z1871,Z1871⟩,⟨(R u113 Z2745 113),(R (R Z6829 u30 30) u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u22 Z250 22),Z3764,(R u22 Z250 22),(R u22 Z250 22)⟩,⟨Z1171,(R Z4781 u84 84),Z1171,Z1171⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z5312 u84 84),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z2998,(R (R Z7009 u40 40) u104 104),Z2998,Z2998⟩⟩,⟨⟨(R u65 Z446 65),Z4020,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1371,(R (R Z4936 u76 76) u84 84),Z1371,Z1371⟩,⟨Z2351,Z5669,Z2351,Z2351⟩,⟨(R u127 Z3154 127),(R (R Z7231 u40 40) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z693,Z4324,Z693,Z693⟩,⟨(R u88 Z1649 88),(R Z5063 u84 84),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u54 (R u49 Z2546 49) 54),Z5861,(R u54 (R u49 Z2546 49) 54),(R u54 (R u49 Z2546 49) 54)⟩,⟨Z3327,Z7431,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3618,(R (R Z7778 u40 40) u104 104),(R u65 Z126 65)⟩,⟨(R Z964 u84 84),Z4676,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1923,(R Z5250 u84 84),Z1923,Z1923⟩,⟨(R u63 Z2821 63),Z6860,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z295,Z3828,Z295,Z295⟩,⟨Z1260,Z4832,Z1260,Z1260⟩,⟨Z2189,Z5519,Z2189,Z2189⟩,⟨(R u63 Z3024 63),(R (R Z7071 u30 30) u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z491,(R Z4088 u76 76),Z491,Z491⟩,⟨Z1397,(R Z4980 u76 76),Z1397,Z1397⟩,⟨(R u106 Z2381 106),Z5739,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R Z3226 u94 94),Z7254,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R Z722 u94 94),Z4400,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R Z1734 u42 42),Z5113,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2607 49),Z6722,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3418,Z7483,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3488,Z7644,(R u65 Z21 65)⟩,⟨(R u15 Z762 15),Z4464,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1796,Z5163,Z1796,Z1796⟩,⟨Z2665,(R (R Z6757 u40 40) u104 104),Z2665,Z2665⟩⟩,⟨⟨Z164,Z3670,Z164,Z164⟩,⟨(R u22 Z1026 22),(R Z4740 u76 76),(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨(R Z1975 u118 118),(R Z5274 u84 84),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u49 Z2921 49),Z6914,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3881,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1303,Z4897,Z1303,Z1303⟩,⟨(R u108 Z2285 108),Z5563,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R Z3095 u44 44),Z7139,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z579,Z4155,Z579,Z579⟩,⟨Z1418,(R Z5017 u76 76),Z1418,Z1418⟩,⟨(R (R (R Z2479 u40 40) u44 44) u47 47),Z5780,(R (R (R Z2479 u40 40) u44 44) u47 47),(R (R (R Z2479 u40 40) u44 44) u47 47)⟩,⟨(R u63 Z3266 63),Z7304,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3538,(R (R (R (R Z7698 u30 30) u40 40) u94 94) u104 104),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4536,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z5214 u84 84),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R Z2697 u84 84),Z6785,(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨(R u1 Z213 1),Z3733,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1141,Z4766,Z1141,Z1141⟩,⟨Z2083,(R Z5300 u84 84),Z2083,Z2083⟩,⟨Z2976,(R (R (R (R Z6985 u30 30) u40 40) u94 94) u104 104),Z2976,Z2976⟩⟩,⟨⟨(R u88 Z393 88),(R Z3976 u76 76),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R Z1336 u94 94),(R Z4920 u76 76),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2331,Z5606,Z2331,Z2331⟩,⟨Z3119,(R (R Z7191 u30 30) u94 94),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z647 79),(R Z4224 u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1493,(R Z5047 u76 76),Z1493,Z1493⟩,⟨(R u113 Z2531 113),Z5808,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3298 127),Z7358,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨Z87,Z3587,Z7735,Z87⟩,⟨(R Z915 u86 86),Z4600,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1894,(R Z5233 u84 84),Z1894,Z1894⟩,⟨(R u54 (R u22 Z2762 22) 54),(R (R Z6838 u30 30) u94 94),(R u54 (R u22 Z2762 22) 54),(R u54 (R u22 Z2762 22) 54)⟩⟩,⟨⟨Z262,Z3771,Z262,Z262⟩,⟨(R u88 Z1218 88),Z4804,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u106 Z2172 106),Z5453,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3004,(R (R Z7019 u40 40) u104 104),Z3004,Z3004⟩⟩,⟨⟨(R u65 Z452 65),Z4040,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1381,(R Z4963 u76 76),Z1381,Z1381⟩,⟨Z2358,Z5706,Z2358,Z2358⟩,⟨(R u127 Z3165 127),Z7237,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z697 u30 30),Z4340,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1659,(R Z5068 u84 84),Z1659,Z1659⟩,⟨(R u49 Z2550 49),Z5868,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3355,(R (R Z7441 u30 30) u94 94),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3633,Z7791,(R u65 Z130 65)⟩,⟨Z972,Z4692,Z972,Z972⟩,⟨Z1931,(R Z5256 u84 84),Z1931,Z1931⟩,⟨(R u127 Z2837 127),(R (R Z6868 u40 40) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z299 u86 86),Z3832,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1265,Z4848,Z1265,Z1265⟩,⟨(R (R Z2212 u44 44) u47 47),Z5533,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R u63 Z3037 63),(R (R Z7100 u40 40) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4104 u76 76),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1401,(R Z4987 u76 76),Z1401,Z1401⟩,⟨(R u106 Z2385 106),Z5748,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u63 Z3232 63),Z7262,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4413,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u106 Z1749 106),Z5129,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2623 113),Z6731,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3434,(R (R (R (R Z7581 u30 30) u40 40) u94 94) u104 104),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3495,(R (R Z7660 u40 40) u104 104),(R u65 Z25 65)⟩,⟨(R u15 Z766 15),Z4480,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1809,Z5183,Z1809,Z1809⟩,⟨Z2670,Z6764,Z2670,Z2670⟩⟩,⟨⟨Z174,Z3683,Z174,Z174⟩,⟨Z1065,(R Z4746 u76 76),Z1065,Z1065⟩,⟨Z1990,(R Z5279 u84 84),Z1990,Z1990⟩,⟨(R u113 Z2940 113),Z6923,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z349,Z3886,Z349,Z349⟩,⟨(R Z1314 u30 30),Z4902,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2302,Z5577,Z2302,Z2302⟩,⟨Z3101,(R (R Z7154 u40 40) u104 104),Z3101,Z3101⟩⟩,⟨⟨(R Z590 u44 44),Z4172,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1433,(R Z5021 u76 76),Z1433,Z1433⟩,⟨(R u49 Z2509 49),Z5785,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3270 63),Z7334,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3543,(R (R (R (R Z7705 u30 30) u40 40) u94 94) u104 104),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4552,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u108 Z1852 108),(R Z5220 u84 84),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u54 (R u49 Z2701 49) 54),Z6792,(R u54 (R u49 Z2701 49) 54),(R u54 (R u49 Z2701 49) 54)⟩⟩,⟨⟨(R u65 Z227 65),Z3745,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1153 u24 24) u31 31),(R Z4772 u84 84),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨(R Z2108 u42 42),(R Z5304 u84 84),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z2988 u42 42),Z6992,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u1 Z411 1),Z3993,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1340 u94 94),(R (R Z4926 u76 76) u84 84),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2341,Z5615,Z2341,Z2341⟩,⟨(R u63 Z3127 63),Z7198,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4240 u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z5052 u76 76),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u113 Z2535 113),Z5813,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3317,(R (R Z7370 u40 40) u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3594,(R (R Z7751 u40 40) u104 104),(R u1 Z92 1)⟩,⟨Z924,Z4616,Z924,Z924⟩,⟨Z1901,(R Z5238 u84 84),Z1901,Z1901⟩,⟨(R u54 (R u22 Z2769 22) 54),Z6847,(R u54 (R u22 Z2769 22) 54),(R u54 (R u22 Z2769 22) 54)⟩⟩,⟨⟨Z275,Z3794,Z275,Z275⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z4817,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u108 (R u106 Z2176 106) 108),Z5478,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u106 Z3008 106),Z7041,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z470,(R (R Z4056 u76 76) u84 84),Z470,Z470⟩,⟨(R Z1388 u95 95),(R Z4969 u76 76),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2368,Z5715,Z2368,Z2368⟩,⟨(R u54 Z3182 54),(R (R (R (R Z7241 u30 30) u40 40) u94 94) u104 104),(R u54 Z3182 54),(R u54 Z3182 54)⟩⟩,⟨⟨Z708,Z4360,Z708,Z708⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5072 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2571 113),Z5872,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3392,(R (R Z7454 u40 40) u104 104),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z149,Z3641,(R (R Z7819 u40 40) u104 104),Z149⟩,⟨Z979,Z4708,Z979,Z979⟩,⟨(R u54 Z1941 54),(R Z5260 u84 84),(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨(R u127 Z2847 127),Z6880,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3854,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1283,Z4858,Z1283,Z1283⟩,⟨(R u108 Z2224 108),Z5545,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3051 127),(R (R Z7119 u30 30) u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z512,(R Z4112 u76 76),Z512,Z512⟩,⟨Z1405,(R Z4992 u76 76),Z1405,Z1405⟩,⟨Z2389,Z5752,Z2389,Z2389⟩,⟨(R u63 Z3238 63),(R (R Z7272 u40 40) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R (R u15 Z741 15) u31 31) u47 47),Z4417,(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,⟨(R u106 Z1755 106),Z5145,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2634 113),Z6739,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3449,Z7589,Z3449,Z3449⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37626 ok37626)
