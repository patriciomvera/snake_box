import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s36873 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3424553) (lf 891820483057057804) (lf 90119)) (node (lf 57727112224777) (lf 864770297587630096) (lf 8117540285406610391122) (lf 57727112224777)) (node (lf 1071978770998018190) (lf 9298239976024551850036) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1117020816129425608) (lf 7248535588) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 5033271307) (lf 3490145) (lf 1098979474081218580) (lf 5033271307)) (node (lf 134702591025301) (lf 8265105194513416765456) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038939215151126) (lf 1080973869248577608) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 112434676543674628493180980) (lf 1044942872669577284) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 810733704834072708) (lf 85766403588124) (lf 990902974870536228) (lf 810733704834072708)) (node (lf 1564847) (lf 9150548916650155622428) (lf 1564847) (lf 1564847)) (node (lf 53332555817045) (lf 8855446081551400173658) (lf 53332555817045) (lf 53332555817045)) (node (lf 2056315) (lf 1098953083653816328) (lf 2056315) (lf 2056315))) (node (node (lf 188431) (lf 105564055699520) (lf 8560235103986494619698) (lf 188431)) (node (lf 5973286921) (lf 1117015860944044072) (lf 5973286921) (lf 5973286921)) (node (lf 1990891) (lf 14966784012) (lf 1990891) (lf 1990891)) (node (lf 8658034785) (lf 8560199052099731406856) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 872488965) (lf 3440955) (lf 111057922768908) (lf 872488965)) (node (lf 16040452263) (lf 9297942718657935556624) (lf 9003056064037875679324) (lf 16040452263)) (node (lf 794641) (lf 8265042167208377647162) (lf 794641) (lf 794641)) (node (lf 7449960527) (lf 122606687453222) (lf 7449960527) (lf 7449960527))) (node (node (lf 5301985295) (lf 3457393) (lf 8560235087493820203028) (lf 5301985295)) (node (lf 9076653869361651925158) (lf 927827290380107804) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777753) (lf 9298239987019668127816) (lf 1777753) (lf 1777753)) (node (lf 8121147447) (lf 1099000917913403462) (lf 8121147447) (lf 8121147447))) (node (node (lf 5972860937) (lf 105564055535656) (lf 127550597431332) (lf 5972860937)) (node (lf 1630403) (lf 1080962874132037672) (lf 1630403) (lf 1630403)) (node (lf 8389369941) (lf 107764958093380) (lf 8389369941) (lf 8389369941)) (node (lf 2072701) (lf 101164196855816) (lf 2072701) (lf 2072701))) (node (node (lf 1564815) (lf 1080973872671359048) (lf 1044943977549987910) (lf 1564815)) (node (lf 8560262138234951729288) (lf 1008901980485746734) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 6778560549) (lf 122610311200780) (lf 6778560549) (lf 6778560549)) (node (lf 3162371) (lf 81366276538380) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617368583) (lf 3211591) (lf 747678904554389524) (lf 2617368583)) (node (lf 63225878454323) (lf 8264979093723850162192) (lf 63225878454323) (lf 63225878454323)) (node (lf 1089990970954113218) (lf 8043708263219759530048) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7584194665) (lf 1004423675128807474) (lf 7584194665) (lf 7584194665))) (node (node (lf 87970662170760) (lf 3187075) (lf 972868784883023908) (lf 87970662170760)) (node (lf 11585104751532957909018) (lf 9150395794262824747036) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 103972048137830297584173128) (lf 9298140911126400680014) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 66528440393817) (lf 122609640243282) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 14698127515) (lf 927837191689322542) (lf 9002893904764476096550) (lf 14698127515)) (node (lf 98531217785703672605851654) (lf 1135012667535654952) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 778331) (lf 882810539452432392) (lf 778331) (lf 778331)) (node (lf 1153060609606975708) (lf 801715503818424328) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 15101075617) (lf 1008923977362178134) (lf 891820485607211076) (lf 15101075617)) (node (lf 1053962173196812426) (lf 864790090139303988) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040911015) (lf 882810540257738772) (lf 16040911015) (lf 16040911015)) (node (lf 3490065) (lf 97859890610188) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1140924421) (lf 3359063) (lf 8560036929110215540756) (lf 1140924421)) (node (lf 1482805) (lf 9150485859658302554128) (lf 1482805) (lf 1482805)) (node (lf 64327672078421) (lf 8855419045659984740416) (lf 64327672078421) (lf 64327672078421)) (node (lf 16577880275) (lf 127555697705055) (lf 16577880275) (lf 16577880275))) (node (node (lf 1220629) (lf 734172510832263184) (lf 127555697704996) (lf 1220629)) (node (lf 16980123829) (lf 9298059818845317169180) (lf 16980123829) (lf 16980123829)) (node (lf 121510733439179) (lf 1080987063388209236) (lf 121510733439179) (lf 121510733439179)) (node (lf 141303956283625) (lf 134148204101727) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10478164982626875768844) (lf 864791194952532022) (lf 972885277557686314) (lf 10478164982626875768844)) (node (lf 48933166964805) (lf 117653516222504) (lf 48933166964805) (lf 48933166964805)) (node (lf 9445746397716005191840) (lf 105012488142856) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 2105535) (lf 101164197445640) (lf 2105535) (lf 2105535))) (node (node (lf 30239724216359) (lf 6641530507245635469328) (lf 9003002007648207601732) (lf 30239724216359)) (node (lf 761869) (lf 1008905279020630068) (lf 761869) (lf 761869)) (node (lf 66527500509225) (lf 122606686879780) (lf 66527500509225) (lf 66527500509225)) (node (lf 3490077) (lf 91266713174028) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1138821) (lf 3359023) (lf 990899676335603724) (lf 1138821)) (node (lf 1333122667058069512) (lf 963849490866176016) (lf 990907373990936658) (lf 1333122667058069512)) (node (lf 925775) (lf 8855337975369133785142) (lf 925775) (lf 925775)) (node (lf 7315742795) (lf 101166210605094) (lf 7315742795) (lf 7315742795))) (node (node (lf 13624270987) (lf 3195235) (lf 8117450179329202356244) (lf 13624270987)) (node (lf 65424633258023) (lf 8265123208911926280208) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804250415315) (lf 8265105225299742343240) (lf 135804250415315) (lf 135804250415315)) (node (lf 139104933028069) (lf 122608700719172) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 188423) (lf 864780749122306076) (lf 972892974139195428) (lf 188423)) (node (lf 1441222253865320480) (lf 9298140883638609985564) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 6241869909) (lf 9298239996915272777818) (lf 6241869909) (lf 6241869909)) (node (lf 8389615675) (lf 6567707497755597504520) (lf 8389615675) (lf 8389615675))) (node (node (lf 1319067) (lf 1080969474624847936) (lf 1044932977333436466) (lf 1319067)) (node (lf 128106595147973) (lf 1135043453861691432) (lf 128106595147973) (lf 128106595147973)) (node (lf 1597603) (lf 108858027065356) (lf 1597603) (lf 1597603)) (node (lf 8657838145) (lf 945830695786921992) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1409392645) (lf 3408193) (lf 1044950569250865164) (lf 1409392645)) (node (lf 1581231) (lf 810727103401459728) (lf 1581231) (lf 1581231)) (node (lf 7583899665) (lf 9298086856935755857978) (lf 7583899665) (lf 7583899665)) (node (lf 16175194319) (lf 122608700391466) (lf 16175194319) (lf 16175194319))) (node (node (lf 13892722831) (lf 3195253) (lf 8560262109091584475156) (lf 13892722831)) (node (lf 106115288719541) (lf 1008892084880736284) (lf 106115288719541) (lf 106115288719541)) (node (lf 66526963769431) (lf 1008919572671791182) (lf 66526963769431) (lf 66526963769431)) (node (lf 113038991888536552793096246) (lf 1004423676739420234) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1261056275651919880) (lf 10939433000) (lf 1044926379994726438) (lf 1261056275651919880)) (node (lf 5704851525) (lf 1080963973643681832) (lf 5704851525) (lf 5704851525)) (node (lf 139103322218715) (lf 120959097626716) (lf 139103322218715) (lf 139103322218715)) (node (lf 114852675792889672658419804) (lf 972852292208590856) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 2214830097) (lf 113260637093966) (lf 1098993770148298834) (lf 2214830097)) (node (lf 6107553867) (lf 9150548926545760272430) (lf 6107553867) (lf 6107553867)) (node (lf 134155989721284) (lf 12818677772) (lf 134155989721284) (lf 134155989721284)) (node (lf 3260675) (lf 101165002031116) (lf 3260675) (lf 3260675)))) (node (node (node (lf 10134560903) (lf 3342663) (lf 891794094777729044) (lf 10134560903)) (node (lf 92487031319405306755432466) (lf 7896071233846752313360) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8929206034056095482002) (lf 9298086860234290741312) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 17248952553) (lf 1099000916571226162) (lf 17248952553) (lf 17248952553))) (node (node (lf 5570207763) (lf 3416479) (lf 97859890659364) (lf 5570207763)) (node (lf 16845856923) (lf 864776895999770652) (lf 16845856923) (lf 16845856923)) (node (lf 136904298930377) (lf 9150666037728258162766) (lf 136904298930377) (lf 136904298930377)) (node (lf 113643749955258445950943320) (lf 1044953867785855064) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14698111115) (lf 1008901984982138926) (lf 945847188461338662) (lf 14698111115)) (node (lf 113812943986823) (lf 981894675969933352) (lf 113812943986823) (lf 113812943986823)) (node (lf 1827035) (lf 891787499385962504) (lf 1827035) (lf 1827035)) (node (lf 1007735) (lf 1098953083654062088) (lf 1007735) (lf 1007735))) (node (node (lf 319523) (lf 1008926174237950042) (lf 9002920942854914785348) (lf 319523)) (node (lf 893003) (lf 7600959377255090946100) (lf 893003) (lf 893003)) (node (lf 9076870068535266164902) (lf 1004411578487455764) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3277077) (lf 111055640756236) (lf 3277077) (lf 3277077)))) (node (node (node (lf 79791760605864921497911300) (lf 3539287) (lf 1098959680723828756) (lf 79791760605864921497911300)) (node (lf 64324987297813) (lf 8043708236831480463376) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327403610133) (lf 9298239982621621616704) (lf 64327403610133) (lf 64327403610133)) (node (lf 16309182643) (lf 891820491177246788) (lf 16309182643) (lf 16309182643))) (node (node (lf 3557007381) (lf 810737552788455440) (lf 945863679390810148) (lf 3557007381)) (node (lf 2072757) (lf 8265069172313467502620) (lf 2072757) (lf 2072757)) (node (lf 121510733373595) (lf 1135039055815114836) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905641238713) (lf 747672307484426248) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10805813397) (lf 1080963977066709046) (lf 134148204101674) (lf 10805813397)) (node (lf 7047028807) (lf 136347495596072) (lf 7047028807) (lf 7047028807)) (node (lf 876647) (lf 105013292728332) (lf 876647) (lf 876647)) (node (lf 2023663) (lf 7748515291257270468616) (lf 2023663) (lf 2023663))) (node (node (lf 56628003266567) (lf 7379400270195359711248) (lf 8560235114981610897478) (lf 56628003266567)) (node (lf 7315431437) (lf 8043744285419708792884) (lf 7315431437) (lf 7315431437)) (node (lf 108807751456828358694338600) (lf 107764957872164) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3440927) (lf 882803388063301644) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204359) (lf 3326259) (lf 990900775847247884) (lf 1204359)) (node (lf 10994736881380117200906) (lf 1134986279256391696) (lf 1098993765584830546) (lf 10994736881380117200906)) (node (lf 5302198289) (lf 8265105215404137693238) (lf 5302198289) (lf 5302198289)) (node (lf 16040943819) (lf 1004411579695415334) (lf 16040943819) (lf 16040943819))) (node (node (lf 1946296333) (lf 3178857) (lf 7969885233938512265236) (lf 1946296333)) (node (lf 101717107957927) (lf 8855446040869469945872) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116164807) (lf 8265123239698251857992) (lf 135804116164807) (lf 135804116164807)) (node (lf 1135043461982863588) (lf 1004418178912763974) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5838921751) (lf 963859940924637212) (lf 1098993765584617508) (lf 5838921751)) (node (lf 2105537) (lf 9298239962830412316700) (lf 2105537) (lf 2105537)) (node (lf 6241869853) (lf 9298276037806919712880) (lf 6241869853) (lf 6241869853)) (node (lf 16980599003) (lf 7748299118475156291592) (lf 16980599003) (lf 16980599003))) (node (node (lf 1826977) (lf 109956800512035) (lf 909834889216999492) (lf 1826977)) (node (lf 128106595147913) (lf 8855301942174068244526) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852597349) (lf 115461539381260) (lf 7852597349) (lf 7852597349)) (node (lf 17249050817) (lf 972852293551194120) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 4630814725) (lf 3522881) (lf 1044953867785797644) (lf 4630814725)) (node (lf 1581201) (lf 8855247882485865283600) (lf 1581201) (lf 1581201)) (node (lf 50033618231379) (lf 8855446063959214129210) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040911055) (lf 122607895986226) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892706439) (lf 3252619) (lf 9003001981259928535060) (lf 13892706439)) (node (lf 105565532897460) (lf 783712102706954268) (lf 105565532897460) (lf 105565532897460)) (node (lf 66526963769429) (lf 8043744299713359953998) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712130743) (lf 122609103372362) (lf 16712130743) (lf 16712130743))) (node (node (lf 1946378259) (lf 131952334995496) (lf 1044936279760633894) (lf 1946378259)) (node (lf 109964384813188) (lf 1080966172666970152) (lf 109964384813188) (lf 109964384813188)) (node (lf 138553499295962) (lf 122604673400840) (lf 138553499295962) (lf 138553499295962)) (node (lf 14020102025498824900700) (lf 1098953083654012936) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 532513) (lf 1080977171206242382) (lf 120958627971164) (lf 532513)) (node (lf 58829979607051) (lf 9150593962542034059310) (lf 58829979607051) (lf 58829979607051)) (node (lf 7047274567) (lf 134148203995148) (lf 7047274567) (lf 7047274567)) (node (lf 3350935) (lf 945837291111350284) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355835527) (lf 3162451) (lf 1044916484390027284) (lf 13355835527)) (node (lf 133603213615283) (lf 9150449830861283524624) (lf 133603213615283) (lf 133603213615283)) (node (lf 48933972369429) (lf 1116998268757901376) (lf 48933972369429) (lf 48933972369429)) (node (lf 7852679251) (lf 108863999959110) (lf 7852679251) (lf 7852679251))) (node (node (lf 12013707411) (lf 3359103) (lf 882803388063301668) (lf 12013707411)) (node (lf 12953542813) (lf 9298023790048298139676) (lf 12953542813) (lf 12953542813)) (node (lf 136354006221000) (lf 1008923970718318676) (lf 136354006221000) (lf 136354006221000)) (node (lf 13872528070710259417176) (lf 1099000919121363032) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 15944730714125) (lf 819754099167117364) (lf 9002983976757023670310) (lf 15944730714125)) (node (lf 118211393151111) (lf 1135017065582231592) (lf 118211393151111) (lf 118211393151111)) (node (lf 6510321753) (lf 945860934235734024) (lf 6510321753) (lf 6510321753)) (node (lf 974943) (lf 801715507710803976) (lf 974943) (lf 974943))) (node (node (lf 1466531) (lf 1117012562409111619) (lf 945863681135755332) (lf 1466531)) (node (lf 5033730061) (lf 8855337974269622157364) (lf 5033730061) (lf 5033730061)) (node (lf 66527500755017) (lf 1004418175557320724) (lf 66527500755017) (lf 66527500755017)) (node (lf 3408153) (lf 127550328438796) (lf 3408153) (lf 3408153)))) (node (node (node (lf 900799099506311300) (lf 3293529) (lf 7969795161945964691476) (lf 900799099506311300)) (node (lf 12416622771) (lf 9298086833846011674640) (lf 12416622771) (lf 12416622771)) (node (lf 64327135043605) (lf 8043708267617806041160) (lf 64327135043605) (lf 64327135043605)) (node (lf 64329148440629) (lf 1004413780731969604) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 46732801187861) (lf 927831143100301328) (lf 107759387836452) (lf 46732801187861)) (node (lf 1564735) (lf 963856087936303132) (lf 1564735) (lf 1564735)) (node (lf 138003407855771) (lf 9150566962934502342742) (lf 138003407855771) (lf 138003407855771)) (node (lf 141303956054201) (lf 882780298318807048) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 990879889489084564) (lf 900822190994817082) (lf 101167016017970) (lf 990879889489084564)) (node (lf 57729259986953) (lf 1080981565829988392) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925349) (lf 6375637004) (lf 1925349) (lf 1925349)) (node (lf 1958079) (lf 882780301003620360) (lf 1958079) (lf 1958079))) (node (node (lf 819750800901554310) (lf 8043483056850111528976) (lf 9003056051943247773766) (lf 819750800901554310)) (node (lf 100949364644899552838074382) (lf 9298122882434240004148) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 136904835915977) (lf 122609103093796) (lf 136904835915977) (lf 136904835915977)) (node (lf 3227941) (lf 1098976173398310924) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1335435) (lf 3506487) (lf 945866977925742604) (lf 1335435)) (node (lf 61026049810447) (lf 783705505637187600) (lf 1044953868054364248) (lf 61026049810447)) (node (lf 794697) (lf 9150566945342316298294) (lf 794697) (lf 794697)) (node (lf 13429788193594314408036) (lf 1004421475300212774) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1140973575) (lf 3342697) (lf 909808495837659156) (lf 1140973575)) (node (lf 135802102669479) (lf 9298239956233342550032) (lf 135802102669479) (lf 135802102669479)) (node (lf 8191327264458147414166) (lf 8855446071655795523656) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1135041812513980596) (lf 1044943972181205062) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 14429642887) (lf 95668450738216) (lf 1098997064119549988) (lf 14429642887)) (node (lf 581699) (lf 900818886352863272) (lf 581699) (lf 581699)) (node (lf 53332555767837) (lf 122606687084582) (lf 53332555767837) (lf 53332555767837)) (node (lf 16846250203) (lf 9002677715489687502856) (lf 16846250203) (lf 16846250203))) (node (node (lf 1826971) (lf 1008916274136809507) (lf 1044942878038360132) (lf 1826971)) (node (lf 128107668906121) (lf 8855337970971087274030) (lf 128107668906121) (lf 128107668906121)) (node (lf 7315693637) (lf 118753631862796) (lf 7315693637) (lf 7315693637)) (node (lf 17248952545) (lf 9003001974662858768392) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 107762072748165) (lf 3260741) (lf 120953527566348) (lf 107762072748165)) (node (lf 131954281660560) (lf 819734302656217104) (lf 131954281660560) (lf 131954281660560)) (node (lf 102158438020455122562727954) (lf 8043681241621995257920) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1974385) (lf 1004411580500721714) (lf 1974385) (lf 1974385))) (node (node (lf 1140957193) (lf 3424633) (lf 91262283989028) (lf 1140957193)) (node (lf 136352328261814) (lf 7379508363183486566428) (lf 136352328261814) (lf 136352328261814)) (node (lf 8120901717) (lf 9298122896727891165262) (lf 8120901717) (lf 8120901717)) (node (lf 16577781943) (lf 990907373118521426) (lf 16577781943) (lf 16577781943))) (node (node (lf 6107389979) (lf 810743601377476654) (lf 7748515307749944885286) (lf 6107389979)) (node (lf 1630279) (lf 963875879145439272) (lf 1630279) (lf 1630279)) (node (lf 138553297944732) (lf 1004393985495842824) (lf 138553297944732) (lf 138553297944732)) (node (lf 141304224719069) (lf 7969741112153366380552) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10805813393) (lf 123156241842260) (lf 134152767570028) (lf 10805813393)) (node (lf 129207314768011) (lf 8855274923874838855732) (lf 129207314768011) (lf 129207314768011)) (node (lf 16577798375) (lf 122605478952980) (lf 16577798375) (lf 16577798375)) (node (lf 3326217) (lf 81371108376588) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1122313) (lf 3342675) (lf 6567788569145960087572) (lf 1122313)) (node (lf 8929061901273753084066) (lf 7896107262643771342864) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 64327135158341) (lf 8855401031261475225664) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577896691) (lf 118760075100248) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013756563) (lf 3506559) (lf 97863783039012) (lf 12013756563)) (node (lf 1532061) (lf 8043681221830785957916) (lf 1532061) (lf 1532061)) (node (lf 51133398278219) (lf 1008926169741606996) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905775554745) (lf 1099000919389798492) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 85837127537679366701088780) (lf 1008905283517022260) (lf 9003056034351061729318) (lf 85837127537679366701088780)) (node (lf 8486466154191170060422) (lf 1008919572671741992) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 141302345474209) (lf 1004421473286946824) (lf 141302345474209) (lf 141302345474209)) (node (lf 2105595) (lf 945857085945036808) (lf 2105595) (lf 2105595))) (node (node (lf 10773348921001831055364) (lf 1135039058432458864) (lf 972885278900027460) (lf 10773348921001831055364)) (node (lf 761925) (lf 8265069185507607035956) (lf 761925) (lf 761925)) (node (lf 66527500738601) (lf 1044916484390510612) (lf 66527500738601) (lf 66527500738601)) (node (lf 3375389) (lf 101166210138124) (lf 3375389) (lf 3375389)))) (node (node (node (lf 109960827576452) (lf 3490139) (lf 945857086750343188) (lf 109960827576452)) (node (lf 16443154611) (lf 1080943082922999824) (lf 16443154611) (lf 16443154611)) (node (lf 1761367) (lf 9298086864632337252424) (lf 1761367) (lf 1761367)) (node (lf 68727329169461) (lf 972885278027612228) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 810733704834072708) (lf 1008895936393117712) (lf 1044943972181000228) (lf 810733704834072708)) (node (lf 516143) (lf 1134992876326518812) (lf 516143) (lf 516143)) (node (lf 9224371956933029675162) (lf 9298167937122211463254) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445854497302812229816) (lf 972852292208394248) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 221207) (lf 1135009371618508858) (lf 882803390747803698) (lf 221207)) (node (lf 57730333745221) (lf 1080983764853276712) (lf 57730333745221) (lf 57730333745221)) (node (lf 1925351) (lf 12818137100) (lf 1925351) (lf 1925351)) (node (lf 8658067569) (lf 8560181037701221892104) (lf 8658067569) (lf 8658067569))) (node (node (lf 8486322024707295297670) (lf 9297861653864642740240) (lf 972888577434910794) (lf 8486322024707295297670)) (node (lf 131405532684431) (lf 8855446060660679245876) (lf 131405532684431) (lf 131405532684431)) (node (lf 136905372803273) (lf 122610311200804) (lf 136905372803273) (lf 136905372803273)) (node (lf 3162407) (lf 120958627840012) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 155655) (lf 3162411) (lf 909834881834975244) (lf 155655)) (node (lf 1333088032240467976) (lf 900799095143464976) (lf 972892975481421906) (lf 1333088032240467976)) (node (lf 8781650092016033906830) (lf 9298276004821570879540) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1117024664621465800) (lf 14966161444) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 2885804043) (lf 3514795) (lf 7453367392674450538516) (lf 2885804043)) (node (lf 16443154581) (lf 8855401004873196158992) (lf 16443154581) (lf 16443154581)) (node (lf 103367511432038939215052822) (lf 1117002666804412488) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139104933028083) (lf 1044957722250641476) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 98966516703364) (lf 783715955829489692) (lf 1044946171204288548) (lf 98966516703364)) (node (lf 1581121) (lf 9298122869240100470812) (lf 1581121) (lf 1581121)) (node (lf 6510321755) (lf 9150593986731289870426) (lf 6510321755) (lf 6510321755)) (node (lf 8389615731) (lf 666607514057605128) (lf 8389615731) (lf 8389615731))) (node (node (lf 778263) (lf 963875884313002048) (lf 972875383295377458) (lf 778263)) (node (lf 7047028745) (lf 1135030259721961512) (lf 7047028745) (lf 7047028745)) (node (lf 1925283) (lf 107764957872140) (lf 1925283) (lf 1925283)) (node (lf 8658034753) (lf 909801898767892488) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1409359877) (lf 3506491) (lf 1098989367538040844) (lf 1409359877)) (node (lf 16040452239) (lf 7084360451406527102992) (lf 1098999263142969436) (lf 16040452239)) (node (lf 925713) (lf 8855337977568157040698) (lf 925713) (lf 925713)) (node (lf 7449731119) (lf 1099000915765919782) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731956875) (lf 3482023) (lf 945837292856688660) (lf 9731956875)) (node (lf 9076653869361651925142) (lf 85767544438812) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287348821) (lf 9298276015816687157320) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986896983) (lf 1004418179181199434) (lf 7986896983) (lf 7986896983))) (node (node (lf 1261025489326342152) (lf 105557613084712) (lf 1099005860212703268) (lf 1261025489326342152)) (node (lf 1663171) (lf 1116991671687872552) (lf 1663171) (lf 1663171)) (node (lf 6241820701) (lf 122608834625599) (lf 6241820701) (lf 6241820701)) (node (lf 68727732084845) (lf 882780298319003656) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1826959) (lf 1080973869248479299) (lf 108864000065606) (lf 1826959)) (node (lf 1044953874296258696) (lf 1080959575597416494) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16443580645) (lf 127556167467020) (lf 16443580645) (lf 16443580645)) (node (lf 3187075) (lf 747678904554258444) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4765048839) (lf 3227975) (lf 81366679322644) (lf 4765048839)) (node (lf 32439284424723) (lf 7379562399781945344016) (lf 32439284424723) (lf 32439284424723)) (node (lf 981902380672499858) (lf 8265069192104676802624) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8657969261) (lf 105015306715186) (lf 8657969261) (lf 8657969261))) (node (node (lf 1204243) (lf 3219847) (lf 990883183660941348) (lf 1204243)) (node (lf 11585104751532957843482) (lf 7896044218846057807900) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 123709622509769) (lf 8855446074954330406990) (lf 123709622509769) (lf 123709622509769)) (node (lf 66528440295513) (lf 1099000918718709842) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12550627475) (lf 95668451049518) (lf 7748542329347709157414) (lf 12550627475)) (node (lf 98531217821732469624815622) (lf 927851479636181032) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 778327) (lf 882780300131205128) (lf 778327) (lf 778327)) (node (lf 1056891) (lf 882780298319052808) (lf 1056891) (lf 1056891))) (node (node (lf 1008911880453062800) (lf 1080981569252753494) (lf 7969903274725300846660) (lf 1008911880453062800)) (node (lf 8634058124478159274122) (lf 8855301945472603127860) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577781959) (lf 882786897200971796) (lf 16577781959) (lf 16577781959)) (node (lf 3522833) (lf 12348325900) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2751602697) (lf 3408215) (lf 747678909252026388) (lf 2751602697)) (node (lf 29140480991253) (lf 9298059812248247402512) (lf 29140480991253) (lf 29140480991253)) (node (lf 51133264076821) (lf 8855446067257749012544) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577880243) (lf 12348915807) (lf 16577880243) (lf 16577880243))) (node (node (lf 5704425491) (lf 89619861667856) (lf 12348915748) (lf 5704425491)) (node (lf 1581213) (lf 927827290783072284) (lf 1581213) (lf 1581213)) (node (lf 138003542139091) (lf 1117015860944044116) (lf 138003542139091) (lf 138003542139091)) (node (lf 141303956283609) (lf 134155384815724) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10537361557) (lf 100066497560630) (lf 1044942872669356074) (lf 10537361557)) (node (lf 57729259987013) (lf 119852807913512) (lf 57729259987013) (lf 57729259987013)) (node (lf 1153045214564941984) (lf 74774039224328) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2056439) (lf 1098979473275912200) (lf 2056439) (lf 2056439))) (node (node (lf 25841275035655) (lf 6715317483540607893520) (lf 1044942872938086468) (lf 25841275035655)) (node (lf 892941) (lf 1080962874132299828) (lf 892941) (lf 892941)) (node (lf 108807751488355205487820872) (lf 14965620772) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3522845) (lf 1098969576328445964) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204357) (lf 3162419) (lf 1044942872669356044) (lf 1204357)) (node (lf 32438747488267) (lf 1008885487810969616) (lf 9003002015344788996178) (lf 32438747488267)) (node (lf 647185) (lf 927841584434233398) (lf 647185) (lf 647185)) (node (lf 7315742763) (lf 122607895887910) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624369291) (lf 3260771) (lf 8560172037099036901396) (lf 13624369291)) (node (lf 65424633159703) (lf 8855419019271705673744) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441748119) (lf 8855401035659521736776) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104933028021) (lf 1098986074036666436) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 450583) (lf 927827290380066844) (lf 990907372917112868) (lf 450583)) (node (lf 1441222253865320480) (lf 8855446047466539712540) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 68725718605909) (lf 9150666047623862812768) (lf 68725718605909) (lf 68725718605909)) (node (lf 8255135803) (lf 828743704423596040) (lf 8255135803) (lf 8255135803))) (node (node (lf 1319063) (lf 1116998271643877440) (lf 9003056040948131495986) (lf 1319063)) (node (lf 110514274869385) (lf 810743596075876398) (lf 110514274869385) (lf 110514274869385)) (node (lf 8929278100447367282850) (lf 122608834625548) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249050873) (lf 9002956938666584981512) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 2483134469) (lf 3440961) (lf 115455969345548) (lf 2483134469)) (node (lf 1433745) (lf 7896017190651223769104) (lf 1433745) (lf 1433745)) (node (lf 7584096273) (lf 1080966172667183162) (lf 7584096273) (lf 7584096273)) (node (lf 16175194287) (lf 122608834625578) (lf 16175194287) (lf 16175194287))) (node (node (lf 11745222795) (lf 3277173) (lf 972858890620960788) (lf 11745222795)) (node (lf 136901614297269) (lf 1080949679992406044) (lf 136901614297269) (lf 136901614297269)) (node (lf 6510288983) (lf 1080977167783460942) (lf 6510288983) (lf 6510288983)) (node (lf 16712130803) (lf 1044946171204460618) (lf 16712130803) (lf 16712130803))) (node (node (lf 1261056276323024904) (lf 117658683621416) (lf 801732000385220646) (lf 1261056276323024904)) (node (lf 97926681115941660810297348) (lf 900822184887795752) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123709890977949) (lf 127556167467103) (lf 123709890977949) (lf 123709890977949)) (node (lf 14020102025499227619436) (lf 990866690986508296) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 4362346525) (lf 963883580894396494) (lf 1044953873154637912) (lf 4362346525)) (node (lf 7181295691) (lf 8265123225404600696878) (lf 7181295691) (lf 7181295691)) (node (lf 1892455) (lf 7248535564) (lf 1892455) (lf 1892455)) (node (lf 3285391) (lf 882786895388639244) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208302727) (lf 3244363) (lf 945837291111481364) (lf 11208302727)) (node (lf 102816619602099) (lf 8043645186436697161744) (lf 102816619602099) (lf 102816619602099)) (node (lf 51133264076883) (lf 963875879145603136) (lf 51133264076883) (lf 51133264076883)) (node (lf 140753663541480) (lf 107764958822468) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 5570453523) (lf 3441021) (lf 127550328487972) (lf 5570453523)) (node (lf 138001260109979) (lf 8043645193033766928412) (lf 138001260109979) (lf 138001260109979)) (node (lf 1117015867454570696) (lf 9298239990318203011150) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 13872528070710259515496) (lf 118760074477656) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14698373275) (lf 1080959579020197934) (lf 9002956955159259398182) (lf 14698373275)) (node (lf 127008023060679) (lf 1008916274136809512) (lf 127008023060679) (lf 127008023060679)) (node (lf 1827031) (lf 1004411577682149384) (lf 1827031) (lf 1827031)) (node (lf 1007727) (lf 828760197098258440) (lf 1007727) (lf 1007727))) (node (node (lf 352291) (lf 1008926176385433690) (lf 7969939303522319876164) (lf 352291)) (node (lf 614413) (lf 900818887158333492) (lf 614413) (lf 614413)) (node (lf 1908841) (lf 909808494965243924) (lf 1908841) (lf 1908841)) (node (lf 3293461) (lf 115454224138252) (lf 3293461) (lf 3293461)))) (node (node (node (lf 110510650499207) (lf 3178841) (lf 828760197903564820) (lf 110510650499207)) (node (lf 1387137825643986964) (lf 8265069165716397735952) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 64327672045637) (lf 9298276011418640646208) (lf 64327672045637) (lf 64327672045637)) (node (lf 9224480056519836713138) (lf 891820484734795844) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5704491029) (lf 819744752043212816) (lf 972885277557686308) (lf 5704491029)) (node (lf 16980025501) (lf 8855364982673246896156) (lf 16980025501) (lf 16980025501)) (node (lf 138003542139035) (lf 1135043453861691476) (lf 138003542139035) (lf 138003542139035)) (node (lf 136905641107641) (lf 74769609359368) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 121506840682645) (lf 1116992774085738550) (lf 882806693980307506) (lf 121506840682645)) (node (lf 4899528713) (lf 138546787287080) (lf 4899528713) (lf 4899528713)) (node (lf 942183) (lf 81370235961356) (lf 942183) (lf 942183)) (node (lf 2023647) (lf 7969876220142187741192) (lf 2023647) (lf 2023647))) (node (node (lf 88859811120682653817520134) (lf 7600761199080276983824) (lf 8560262136579375169606) (lf 88859811120682653817520134)) (node (lf 7315628045) (lf 8265105214304626065460) (lf 7315628045) (lf 7315628045)) (node (lf 108807751488355205353373736) (lf 107758515421220) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3490079) (lf 990889780730806284) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335431) (lf 3424565) (lf 1044943972181000204) (lf 1335431)) (node (lf 1433647) (lf 6862972500923845558288) (lf 8560280160873489334360) (lf 1433647)) (node (lf 7584096335) (lf 8855401025763917086774) (lf 7584096335) (lf 7584096335)) (node (lf 16846250187) (lf 1004413778718703654) (lf 16846250187) (lf 16846250187))) (node (node (lf 1946263557) (lf 3211625) (lf 891794097328144404) (lf 1946263557)) (node (lf 101717107957911) (lf 9150593946049359642640) (lf 101717107957911) (lf 101717107957911)) (node (lf 118211661586583) (lf 8855419050058031251528) (lf 118211661586583) (lf 118211661586583)) (node (lf 9298276040563618513076) (lf 972886377539240006) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12282159251) (lf 1008895937198424092) (lf 990910671452045348) (lf 12282159251)) (node (lf 12953526433) (lf 95663149137960) (lf 12953526433) (lf 12953526433)) (node (lf 68725718605853) (lf 12818571276) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980598971) (lf 7969660047360073564168) (lf 16980598971) (lf 16980598971))) (node (node (lf 1269911) (lf 109962102210632) (lf 945863686236028996) (lf 1269911)) (node (lf 128107668906181) (lf 7600959373956556062766) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047258181) (lf 115455096930316) (lf 7047258181) (lf 7047258181)) (node (lf 17249018097) (lf 9002983960264349253640) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 10000343173) (lf 3547567) (lf 118754504278028) (lf 10000343173)) (node (lf 1974465) (lf 9150395787665754980368) (lf 1974465) (lf 1974465)) (node (lf 63228026216531) (lf 9150666026733141884986) (lf 63228026216531) (lf 63228026216531)) (node (lf 16040911023) (lf 882810542271004722) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892968591) (lf 3277175) (lf 1044916484659019796) (lf 13892968591)) (node (lf 1116998273120780468) (lf 8264925057125391384604) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 6510288981) (lf 8265105228598277226574) (lf 6510288981) (lf 6510288981)) (node (lf 16577880279) (lf 1099000918181838922) (lf 16577880279) (lf 16577880279))) (node (node (lf 1946378251) (lf 136350381572136) (lf 101166210711590) (lf 1946378251)) (node (lf 1026930679425286276) (lf 900825483422728232) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 123160135155868) (lf 666607518017028104) (lf 123160135155868) (lf 123160135155868)) (node (lf 139105067245789) (lf 747672307753074696) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 794657) (lf 1117005968225271886) (lf 1098999267706437724) (lf 794657)) (node (lf 99740291233317385788735498) (lf 9298167915131978907694) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7047274535) (lf 134155384815628) (lf 7047274535) (lf 7047274535)) (node (lf 3408135) (lf 972858889278226444) (lf 3408135) (lf 3408135)))) (node (node (node (lf 11208417415) (lf 3195219) (lf 81371108507668) (lf 11208417415)) (node (lf 102816619585683) (lf 9298023783451228373008) (lf 102816619585683) (lf 102816619585683)) (node (lf 51132995625029) (lf 1135012667535818816) (lf 51132995625029) (lf 51132995625029)) (node (lf 7852679219) (lf 122608835559494) (lf 7852679219) (lf 7852679219))) (node (node (lf 14161191059) (lf 3383707) (lf 891810587452260388) (lf 14161191059)) (node (lf 1532085) (lf 7600959364060951412764) (lf 1532085) (lf 1532085)) (node (lf 1117015867454570696) (lf 1080981565829988436) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 13872528070710125199448) (lf 1044956066809110620) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 18143888187405) (lf 864790095440904244) (lf 8560280133385698639910) (lf 18143888187405)) (node (lf 8486466157489772093634) (lf 113255335444520) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 106390194929471084095537184) (lf 945830694914506760) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 974911) (lf 9002812823478508863496) (lf 974911) (lf 974911))) (node (node (lf 29139809902597) (lf 1080987066810892384) (lf 9002956971651933814852) (lf 29139809902597)) (node (lf 7315628107) (lf 9150485879449511854132) (lf 7315628107) (lf 7315628107)) (node (lf 66527500754985) (lf 972858889748545556) (lf 66527500754985) (lf 66527500754985)) (node (lf 3424537) (lf 7248052236) (lf 3424537) (lf 3424537)))) (node (node (node (lf 900799099506311300) (lf 3342681) (lf 8560090972305744085012) (lf 900799099506311300)) (node (lf 101716973740181) (lf 963849490866536464) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762974726248130400632900) (lf 8265069196502723313736) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 68727597867093) (lf 945863686705791044) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 83418980840616371454885892) (lf 89619862028304) (lf 1098986069003108388) (lf 83418980840616371454885892)) (node (lf 532543) (lf 981870486714220572) (lf 532543) (lf 532543)) (node (lf 138003407790235) (lf 9298140915524447191126) (lf 138003407790235) (lf 138003407790235)) (node (lf 136904835801273) (lf 891787497707765768) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 270363) (lf 963872585778118714) (lf 1098979476094484530) (lf 270363)) (node (lf 5973286981) (lf 1117010363385823272) (lf 5973286981) (lf 5973286981)) (node (lf 1990885) (lf 14965571596) (lf 1990885) (lf 1990885)) (node (lf 9445859000902036996286) (lf 9002893888271801679880) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1035927981531652258) (lf 8264843985735028801552) (lf 1098987168515063878) (lf 1035927981531652258)) (node (lf 131405532717255) (lf 8265123228703135580212) (lf 131405532717255) (lf 131405532717255)) (node (lf 136905372803301) (lf 115455096930340) (lf 136905372803301) (lf 136905372803301)) (node (lf 3260709) (lf 107764488110092) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1335443) (lf 3522871) (lf 972888576092618764) (lf 1335443)) (node (lf 11142328850567594852366) (lf 7895990169053459496976) (lf 9003056061838852423768) (lf 11142328850567594852366)) (node (lf 925769) (lf 864793388674187322) (lf 925769) (lf 925769)) (node (lf 1957999) (lf 1044926379995160614) (lf 1957999) (lf 1957999))) (node (node (lf 3154255887) (lf 3244397) (lf 9002920916466635718676) (lf 3154255887)) (node (lf 100617327796375) (lf 810733698323644444) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571222) (lf 9150593976835685220424) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1135043461982748852) (lf 108864469827654) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 14429905047) (lf 98966985670696) (lf 1044956066809085988) (lf 14429905047)) (node (lf 614467) (lf 98961684070440) (lf 614467) (lf 614467)) (node (lf 8389402717) (lf 12818571306) (lf 8389402717) (lf 8389402717)) (node (lf 16846250171) (lf 747672307484622856) (lf 16846250171) (lf 16846250171))) (node (node (lf 1237135) (lf 1008916278633300040) (lf 107764488437828) (lf 1237135)) (node (lf 1044953874296258756) (lf 927837186387722286) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7315693605) (lf 122610042732556) (lf 7315693605) (lf 7315693605)) (node (lf 17248952513) (lf 1044909887589253128) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1105927) (lf 3293509) (lf 127550597431308) (lf 1105927)) (node (lf 1466419) (lf 7084387473004291375120) (lf 1466419) (lf 1466419)) (node (lf 102158438020456222074355730) (lf 8265042170506912530496) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 62129856946281) (lf 1004418177570586674) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10035172900632860393480) (lf 3449251) (lf 801731996492808228) (lf 10035172900632860393480)) (node (lf 136352328261812) (lf 810733700471226396) (lf 136352328261812) (lf 136352328261812)) (node (lf 6510288969) (lf 8265123242996786741326) (lf 6510288969) (lf 6510288969)) (node (lf 16577650871) (lf 1004423677276291154) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537361555) (lf 819750800632234030) (lf 7969876236634862157862) (lf 10537361555)) (node (lf 56630687883271) (lf 1008911876090232872) (lf 56630687883271) (lf 56630687883271)) (node (lf 138553499295900) (lf 105012487602184) (lf 138553499295900) (lf 138553499295900)) (node (lf 17249050869) (lf 8117315064743311228936) (lf 17249050869) (lf 17249050869))) (node (node (lf 12953329821) (lf 131952334995540) (lf 7969885260326791331908) (lf 12953329821)) (node (lf 1053962173398212802) (lf 9150422829054728552500) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 15638257863) (lf 1004400583371014164) (lf 15638257863) (lf 15638257863)) (node (lf 3178765) (lf 1098959680723648524) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1140924423) (lf 3375445) (lf 7231871355800711905300) (lf 1140924423)) (node (lf 8929043885775664726162) (lf 8043681215233716191248) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 46734814781461) (lf 9150548936441364922432) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846332147) (lf 118759604609112) (lf 16846332147) (lf 16846332147))) (node (node (lf 14161240211) (lf 3539327) (lf 107764488110116) (lf 14161240211)) (node (lf 2072763) (lf 8265042150715703230492) (lf 2072763) (lf 2072763)) (node (lf 104576584825608357357961290) (lf 1080983764853276756) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 136905775456473) (lf 127556167499880) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10478164982626875818004) (lf 1116991671687872547) (lf 1098969576329019430) (lf 10478164982626875818004)) (node (lf 8486466157489704943750) (lf 1080977167783411752) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 141302345441441) (lf 990896930509520904) (lf 141302345441441) (lf 141302345441441)) (node (lf 2105591) (lf 972878683709308936) (lf 2105591) (lf 2105591))) (node (node (lf 88255274414891845003001860) (lf 1135043456478969976) (lf 9002983993249698086980) (lf 88255274414891845003001860)) (node (lf 892997) (lf 8855364995867386429492) (lf 892997) (lf 892997)) (node (lf 66528037642313) (lf 81371108990996) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391773) (lf 882796790993436684) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1138699) (lf 3318163) (lf 972878684514615316) (lf 1138699)) (node (lf 134702322573461) (lf 1116971880478834704) (lf 134702322573461) (lf 134702322573461)) (node (lf 48934106587207) (lf 963880277192114248) (lf 48934106587207) (lf 48934106587207)) (node (lf 112434676557187077582389332) (lf 1004421477313478724) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 85771907383428) (lf 1116982327450206224) (lf 108858899480612) (lf 85771907383428)) (node (lf 1581247) (lf 8043744272225569259548) (lf 1581247) (lf 1581247)) (node (lf 9224371956933029609626) (lf 9150666042126304673878) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9187586568371679461560) (lf 990866690986311688) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 221199) (lf 900825489529700416) (lf 9002893911361545863218) (lf 221199)) (node (lf 48933166948361) (lf 1117012562409111592) (lf 48933166948361) (lf 48933166948361)) (node (lf 1990887) (lf 105015306240012) (lf 1990887) (lf 1990887)) (node (lf 8658067553) (lf 891787500258377736) (lf 8658067553) (lf 8658067553))) (node (node (lf 22542605918217) (lf 783705503087001616) (lf 990902975944425546) (lf 22542605918217)) (node (lf 1071978770998051014) (lf 9150593965840568942644) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 9150666052579048063176) (lf 127556167467044) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3211559) (lf 127555697704972) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3309867) (lf 945863679390810124) (lf 77978150488493595035746308)) (node (lf 1333122667058085924) (lf 927820693310341136) (lf 9002984000946279481426) (lf 1333122667058085924)) (node (lf 647241) (lf 900819986669961270) (lf 647241) (lf 647241)) (node (lf 1117024664621449416) (lf 134155384815652) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 5033287691) (lf 3539297) (lf 7748515297854340235284) (lf 5033287691)) (node (lf 1098979476296319124) (lf 9150548910053085855760) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 103367511432038389123694614) (lf 1135017065582329928) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 136905641320629) (lf 107764958199876) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1237015) (lf 810737553593761820) (lf 111057922768932) (lf 1237015)) (node (lf 175926223028256) (lf 8265123215508996046876) (lf 175926223028256) (lf 175926223028256)) (node (lf 68725987057755) (lf 9298167939321234718810) (lf 68725987057755) (lf 68725987057755)) (node (lf 8389615723) (lf 6124985639985762959368) (lf 8389615723) (lf 8389615723))) (node (node (lf 516111) (lf 963877535526600768) (lf 9002983983354093436978) (lf 516111)) (node (lf 57730333745161) (lf 1117024657037197352) (lf 57730333745161) (lf 57730333745161)) (node (lf 1990851) (lf 107758515421196) (lf 1990851) (lf 1990851)) (node (lf 8657969249) (lf 8117513223126915891208) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 2483101701) (lf 3350935) (lf 972892974139195404) (lf 2483101701)) (node (lf 131403384938639) (lf 7379508356586416799760) (lf 1099005860212736104) (lf 131403384938639)) (node (lf 7584096329) (lf 8265069188806141919290) (lf 7584096329) (lf 7584096329)) (node (lf 16175194347) (lf 107764957872170) (lf 16175194347) (lf 16175194347))) (node (node (lf 9731956871) (lf 3539313) (lf 9002956945263654748180) (lf 9731956871)) (node (lf 9076653869361651826838) (lf 963856087935942684) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426882133) (lf 963883575726997582) (lf 66526426882133) (lf 66526426882133)) (node (lf 7986798679) (lf 972888576562495562) (lf 7986798679) (lf 7986798679))) (node (node (lf 10330573015638220111880) (lf 109962102112296) (lf 134148204101668) (lf 10330573015638220111880)) (node (lf 1728707) (lf 1135006070465789992) (lf 1728707) (lf 1728707)) (node (lf 68725718556701) (lf 115461539487826) (lf 68725718556701) (lf 68725718556701)) (node (lf 70926889558125) (lf 891787497707962376) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 8191210140627507527822) (lf 1135017068199903304) (lf 111063023321162) (lf 8191210140627507527822)) (node (lf 1044953874296242312) (lf 1116988373153251374) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 15638241477) (lf 127550328922124) (lf 15638241477) (lf 15638241477)) (node (lf 3195139) (lf 81366679191564) (lf 3195139) (lf 3195139)))) (node (node (node (lf 79187223900077411688054791) (lf 3260743) (lf 101165002162196) (lf 79187223900077411688054791)) (node (lf 92487031319406406334308386) (lf 7600923328666862616592) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1089988771729391762) (lf 8855365002464456196160) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 13577380161132323242088) (lf 97863783407666) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1812111379) (lf 3375485) (lf 91266713174052) (lf 1812111379)) (node (lf 12550824091) (lf 8855274910680699322396) (lf 12550824091) (lf 12550824091)) (node (lf 136904298930391) (lf 9150593980134220103758) (lf 136904298930391) (lf 136904298930391)) (node (lf 70926621122665) (lf 990910671653404760) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14698111123) (lf 963865988708352046) (lf 8560199068592405823526) (lf 14698111123)) (node (lf 118211393167559) (lf 109956800512040) (lf 118211393167559) (lf 118211393167559)) (node (lf 778319) (lf 1004410478170505224) (lf 778319) (lf 778319)) (node (lf 1056887) (lf 972852292208640008) (lf 1056887) (lf 1056887))) (node (node (lf 1335331) (lf 1117010366271782998) (lf 8117477227315245695044) (lf 1335331)) (node (lf 614469) (lf 9150449850652492824628) (lf 614469) (lf 614469)) (node (lf 16577781927) (lf 1004410478975811604) (lf 16577781927) (lf 16577781927)) (node (lf 3178773) (lf 107756703219724) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4899086345) (lf 3424599) (lf 9002758786880050085908) (lf 4899086345)) (node (lf 64324987412517) (lf 927820693713305616) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327403610181) (lf 9298167925027583557696) (lf 64327403610181) (lf 64327403610181)) (node (lf 16846315731) (lf 14966784108) (lf 16846315731) (lf 16846315731))) (node (node (lf 29139004465171) (lf 783715955024183312) (lf 134152767569956) (lf 29139004465171)) (node (lf 2072769) (lf 7896134290838605381660) (lf 2072769) (lf 2072769)) (node (lf 121510733439131) (lf 1135030259721961556) (lf 121510733439131) (lf 121510733439131)) (node (lf 141303956283577) (lf 666607512983797768) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 121506572230805) (lf 963870386754863158) (lf 115455969345578) (lf 121506572230805)) (node (lf 40136939708425) (lf 123151745450024) (lf 40136939708425) (lf 40136939708425)) (node (lf 1153045214564909216) (lf 122604674187272) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 2056431) (lf 7305793433487435923464) (lf 2056431) (lf 2056431))) (node (node (lf 56628003282983) (lf 6862891436130552741904) (lf 9003056050843736145988) (lf 56628003282983)) (node (lf 7315628101) (lf 1116991671688134708) (lf 7315628101) (lf 7315628101)) (node (lf 108807751488355205487820840) (lf 122607492284452) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3359007) (lf 118753161723916) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335429) (lf 3277107) (lf 107759387836428) (lf 1335429)) (node (lf 58827831894059) (lf 1080943082922639376) (lf 1044950569519480914) (lf 58827831894059)) (node (lf 6510207049) (lf 1008906378532257846) (lf 6510207049) (lf 6510207049)) (node (lf 7449960491) (lf 882796792805621798) (lf 7449960491) (lf 7449960491))) (node (node (lf 111061010333835) (lf 3309923) (lf 882786898073387028) (lf 111061010333835)) (node (lf 11437512784544503578646) (lf 9150566924451595370512) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135804250415303) (lf 9150548940839411433544) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905641205941) (lf 1099000917779185732) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 712727) (lf 927827290380328988) (lf 1044950569250865188) (lf 712727)) (node (lf 1581241) (lf 9298167905236374257692) (lf 1581241) (lf 1581241)) (node (lf 51133398294557) (lf 9298240000213807661152) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980599027) (lf 7231790284410349322248) (lf 16980599027) (lf 16980599027))) (node (node (lf 1319055) (lf 1135012670153392192) (lf 1098976173398786098) (lf 1319055)) (node (lf 128107668906183) (lf 819750795330633774) (lf 128107668906183) (lf 128107668906183)) (node (lf 1876069) (lf 111057050353676) (lf 1876069) (lf 1876069)) (node (lf 17249050865) (lf 8117540244724680163336) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 2483200005) (lf 3473729) (lf 1098993765584617484) (lf 2483200005)) (node (lf 1974447) (lf 8043591143241168617488) (lf 1974447) (lf 1974447)) (node (lf 12396716473472877395984) (lf 8265105217603160948794) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 16040943823) (lf 118753631862826) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892706443) (lf 3309941) (lf 9002983966861419020308) (lf 13892706443)) (node (lf 136902151184567) (lf 1116978477548240924) (lf 136902151184567) (lf 136902151184567)) (node (lf 5973401673) (lf 1117005965339295822) (lf 5973401673) (lf 5973401673)) (node (lf 16712130791) (lf 1044957722653294666) (lf 16712130791) (lf 16712130791))) (node (node (lf 1261056276323008520) (lf 119857706909736) (lf 882806693175001126) (lf 1261056276323008520)) (node (lf 125907571875973) (lf 963872580610506792) (lf 125907571875973) (lf 125907571875973)) (node (lf 139103053766813) (lf 12818677855) (lf 139103053766813) (lf 139103053766813)) (node (lf 14020102025499227619420) (lf 1044909887320260616) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 6509830173) (lf 1008919577168183374) (lf 118759604715608) (lf 6509830173)) (node (lf 6107521035) (lf 9150566940944269787182) (lf 6107521035) (lf 6107521035)) (node (lf 7449944167) (lf 14966161420) (lf 7449944167) (lf 7449944167)) (node (lf 3293443) (lf 891794094777597964) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355786375) (lf 3490127) (lf 972858889278357524) (lf 13355786375)) (node (lf 100617462112403) (lf 8265006115321614434320) (lf 100617462112403) (lf 100617462112403)) (node (lf 48933972369477) (lf 1008911876090396736) (lf 48933972369477) (lf 48933972369477)) (node (lf 1990771) (lf 107764488331332) (lf 1990771) (lf 1990771))) (node (node (lf 10134659219) (lf 3506557) (lf 134148203560996) (lf 10134659219)) (node (lf 1126004372998078618) (lf 8265006121918684200988) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123159866687688) (lf 9298276019115222040654) (lf 123159866687688) (lf 123159866687688)) (node (lf 13872528070710259515480) (lf 118754504335448) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 8043618171440365453450) (lf 1116988376039227438) (lf 8560262118987189125158) (lf 8043618171440365453450)) (node (lf 118210990497927) (lf 1080973869248479272) (lf 118210990497927) (lf 118210990497927)) (node (lf 1827023) (lf 909832137216704520) (lf 1827023) (lf 1827023)) (node (lf 1007711) (lf 7231925392399170682888) (lf 1007711) (lf 1007711))) (node (node (lf 417827) (lf 1080983768276009050) (lf 8117513256112264724548) (lf 417827)) (node (lf 6241738821) (lf 8043681235024925491252) (lf 6241738821) (lf 6241738821)) (node (lf 66528037642343) (lf 1004413777510744084) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326229) (lf 118753161674764) (lf 3326229) (lf 3326229)))) (node (node (node (lf 110510650499205) (lf 3211609) (lf 7231925398996240449556) (lf 110510650499205)) (node (lf 1387172460461703188) (lf 8855364976076177129488) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 51132995510293) (lf 927851480038883400) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007157) (lf 1004411581708681284) (lf 2007157) (lf 2007157))) (node (node (lf 5704425477) (lf 864780748316999696) (lf 990899676335603748) (lf 5704425477)) (node (lf 2072733) (lf 9150512887853136592924) (lf 2072733) (lf 2072733)) (node (lf 138003407855819) (lf 8265123247394833252438) (lf 138003407855819) (lf 138003407855819)) (node (lf 141303956185305) (lf 801715503818178568) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14832378013) (lf 1135007172595253302) (lf 990893085037396018) (lf 14832378013)) (node (lf 57730333745223) (lf 981902372551442472) (lf 57730333745223) (lf 57730333745223)) (node (lf 106994141370981130044981282) (lf 122605478772748) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2023615) (lf 8117450172732132589576) (lf 2023615) (lf 2023615))) (node (node (lf 100617059360903) (lf 702640712344371216) (lf 990900776921169990) (lf 100617059360903)) (node (lf 1695823) (lf 8855401024664405458996) (lf 1695823) (lf 1695823)) (node (lf 136905372803303) (lf 122608700391460) (lf 136905372803303) (lf 136905372803303)) (node (lf 3178789) (lf 1044932977064558604) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597575) (lf 3359031) (lf 108858899480588) (lf 1597575)) (node (lf 25841409253391) (lf 7084333429808762830864) (lf 990910672525819992) (lf 25841409253391)) (node (lf 6510206993) (lf 8265123229802647207990) (lf 6510206993) (lf 6510206993)) (node (lf 68727060930661) (lf 1004418176765280294) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9887580933094851559428) (lf 3260777) (lf 9002902902068126203924) (lf 9887580933094851559428)) (node (lf 135802102669491) (lf 9298167898639304491024) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116066455) (lf 9150566955237920948296) (lf 135804116066455) (lf 135804116066455)) (node (lf 1135043461982863540) (lf 1004421477447696454) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 14429642899) (lf 1116982328255512604) (lf 1044953867785797668) (lf 14429642899)) (node (lf 17248559289) (lf 1008901980485435432) (lf 17248559289) (lf 17248559289)) (node (lf 6510321749) (lf 105013293342740) (lf 6510321749) (lf 6510321749)) (node (lf 16846315739) (lf 8559955857719852957704) (lf 16846315739) (lf 16846315739))) (node (node (lf 1269903) (lf 963880282359513160) (lf 972885284000301124) (lf 1269903)) (node (lf 119310502109321) (lf 900815588623450158) (lf 119310502109321) (lf 119310502109321)) (node (lf 7047258149) (lf 122609640030220) (lf 7047258149) (lf 7047258149)) (node (lf 17249018081) (lf 8560280116893024223240) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13221568645) (lf 3178821) (lf 1098997064119549964) (lf 13221568645)) (node (lf 1974417) (lf 9297969740255699828752) (lf 1974417) (lf 1974417)) (node (lf 102158438020456222141603906) (lf 7600959383852160712768) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16040714415) (lf 882803389875388466) (lf 16040714415) (lf 16040714415))) (node (node (lf 7600842263877932630150) (lf 3375481) (lf 9003056024455457079316) (lf 7600842263877932630150)) (node (lf 1116998273120780468) (lf 8855220867485170778140) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 66526426865737) (lf 8855401038958056620110) (lf 66526426865737) (lf 66526426865737)) (node (lf 16577880247) (lf 972892974609006674) (lf 16577880247) (lf 16577880247))) (node (node (lf 3959660571) (lf 138549404860456) (lf 1098979475289178150) (lf 3959660571)) (node (lf 1026930679425286276) (lf 927847081589604392) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1135030266232520860) (lf 1004384089891045384) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16980599029) (lf 828753600028393480) (lf 16980599029) (lf 16980599029))) (node (node (lf 4362346513) (lf 1135020366734786638) (lf 127555697737832) (lf 4362346513)) (node (lf 129207314800843) (lf 819754093865517108) (lf 129207314800843) (lf 129207314800843)) (node (lf 6912794663) (lf 122605478903828) (lf 6912794663) (lf 6912794663)) (node (lf 3211529) (lf 990873288056143884) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355901063) (lf 3277139) (lf 1098959680723779604) (lf 13355901063)) (node (lf 133603213631667) (lf 7600959357463881646096) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327672045651) (lf 8043744292016778559552) (lf 64327672045651) (lf 64327672045651)) (node (lf 7986896947) (lf 122609103994954) (lf 7986896947) (lf 7986896947))) (node (node (lf 12013723795) (lf 3408255) (lf 972875381952888868) (lf 12013723795)) (node (lf 12550840477) (lf 900805693018800156) (lf 12550840477) (lf 12550840477)) (node (lf 136354476007624) (lf 1117010363385823316) (lf 136354476007624) (lf 136354476007624)) (node (lf 136905775554793) (lf 120953527591004) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 51129237020685) (lf 927840490224205876) (lf 9003001991155533185062) (lf 51129237020685)) (node (lf 7896134315035445444742) (lf 963883575726948392) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 141302345474265) (lf 1004418174752014344) (lf 141302345474265) (lf 141302345474265)) (node (lf 909407) (lf 882806691161735176) (lf 909407) (lf 909407))) (node (node (lf 55528894308389) (lf 1117015863829921888) (lf 8117540277710028996676) (lf 55528894308389)) (node (lf 6241738765) (lf 9298059832039456702516) (lf 6241738765) (lf 6241738765)) (node (lf 57731273269289) (lf 1004421474092253204) (lf 57731273269289) (lf 57731273269289)) (node (lf 3490073) (lf 134148203511820) (lf 3490073) (lf 3490073)))) (node (node (node (lf 109960357789828) (lf 3359067) (lf 801722104780570644) (lf 109960357789828)) (node (lf 134702591025331) (lf 981863889644453904) (lf 134702591025331) (lf 134702591025331)) (node (lf 102762974726248130400632852) (lf 8855365006862502707272) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727597867061) (lf 945863680263340100) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 99516339626131) (lf 107212048072720) (lf 972886377069330468) (lf 99516339626131)) (node (lf 516155) (lf 1008892084881096732) (lf 516155) (lf 516155)) (node (lf 9224371956933029675210) (lf 8855446079352376918102) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445854497302812360920) (lf 909801896485683208) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 270359) (lf 1008908582051905594) (lf 7748515314347014651954) (lf 270359)) (node (lf 7047028805) (lf 1135024762163740712) (lf 7047028805) (lf 7047028805)) (node (lf 1876163) (lf 105014500835340) (lf 1876163) (lf 1876163)) (node (lf 2105473) (lf 7748524298456525225992) (lf 2105473) (lf 2105473))) (node (node (lf 1035923583015338118) (lf 8855139796094808195088) (lf 945866979670638666) (lf 1035923583015338118)) (node (lf 113813078204559) (lf 8855419039062914973748) (lf 113813078204559) (lf 113813078204559)) (node (lf 132506789388489) (lf 122609640030244) (lf 132506789388489) (lf 132506789388489)) (node (lf 3309861) (lf 111063023042572) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 7158066364012550996100) (lf 3359035) (lf 990902974870536204) (lf 7158066364012550996100)) (node (lf 11142328850567594819598) (lf 8264925050528321617936) (lf 1098997064119713880) (lf 11142328850567594819598)) (node (lf 598033) (lf 8855301948771138011194) (lf 598033) (lf 598033)) (node (lf 7584211023) (lf 1044957720237375526) (lf 7584211023) (lf 7584211023))) (node (node (lf 5301739535) (lf 3285391) (lf 7969939277134040809492) (lf 5301739535)) (node (lf 135801968418983) (lf 864776894657396764) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798002144061472918) (lf 9298167929425630068808) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023543) (lf 108858899685446) (lf 2023543) (lf 2023543))) (node (node (lf 963870385950048390) (lf 100066497314856) (lf 120953527566372) (lf 963870385950048390)) (node (lf 680003) (lf 963869282075574312) (lf 680003) (lf 680003)) (node (lf 6510321693) (lf 105015306608690) (lf 6510321693) (lf 6510321693)) (node (lf 16846119099) (lf 74769609555976) (lf 16846119099) (lf 16846119099))) (node (node (lf 1564823) (lf 1008916274136809539) (lf 1098986073566904388) (lf 1564823)) (node (lf 972888033719779464) (lf 8265069182209072152622) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7852564549) (lf 120959097602060) (lf 7852564549) (lf 7852564549)) (node (lf 17248821441) (lf 9003056017858387312648) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 2617319431) (lf 3342661) (lf 1099005860212703244) (lf 2617319431)) (node (lf 32439284441139) (lf 837748701165731856) (lf 32439284441139) (lf 32439284441139)) (node (lf 133605361377491) (lf 8855337980866691924032) (lf 133605361377491) (lf 133605361377491)) (node (lf 7584211053) (lf 972875382422962226) (lf 7584211053) (lf 7584211053))) (node (node (lf 9731956873) (lf 3506553) (lf 101166210138148) (lf 9731956873)) (node (lf 1531963) (lf 8264952078723155656732) (lf 1531963) (lf 1531963)) (node (lf 8120967257) (lf 8855419053356566134862) (lf 8120967257) (lf 8120967257)) (node (lf 2039929) (lf 1044950569250971730) (lf 2039929) (lf 2039929))) (node (node (lf 10537361547) (lf 837765199141748782) (lf 8117450189224807006246) (lf 10537361547)) (node (lf 98531217821735768226848834) (lf 1080969471201902632) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1826911) (lf 1004400582565707784) (lf 1826911) (lf 1826911)) (node (lf 17249050845) (lf 747672312182259720) (lf 17249050845) (lf 17249050845))) (node (node (lf 15100813469) (lf 131948912214083) (lf 8117459212916736180292) (lf 15100813469)) (node (lf 981897982089117834) (lf 7379562419573154644020) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15638257831) (lf 101165002645524) (lf 15638257831) (lf 15638257831)) (node (lf 3293453) (lf 91262015537164) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2751537159) (lf 3391829) (lf 7748380189865518874644) (lf 2751537159)) (node (lf 8929061900174174208146) (lf 8265042144118633463824) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 64327135158293) (lf 9298122889031309770816) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443662547) (lf 122610043519064) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161436819) (lf 100066497421366) (lf 118759604551716) (lf 14161436819)) (node (lf 1581237) (lf 8855337961075482624028) (lf 1581237) (lf 1581237)) (node (lf 104576584825608357357961242) (lf 1117012562409111636) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905775456441) (lf 127550597431391) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10478164982626875817996) (lf 1116991671687995444) (lf 1098976173398310954) (lf 10478164982626875817996)) (node (lf 1646665) (lf 1117005965339246632) (lf 1646665) (lf 1646665)) (node (lf 1153045214564942040) (lf 1004423672310235144) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 2105583) (lf 990893082218823688) (lf 2105583) (lf 2105583))) (node (node (lf 10773348927598900822020) (lf 702640709391581200) (lf 8560280149878373056580) (lf 10773348927598900822020)) (node (lf 565261) (lf 9150512901047276126260) (lf 565261) (lf 565261)) (node (lf 66528037642281) (lf 122605479493652) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440925) (lf 972868784883023884) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1812045835) (lf 3408225) (lf 1044936278552674324) (lf 1812045835)) (node (lf 12416622741) (lf 1134986279256752144) (lf 12416622741) (lf 12416622741)) (node (lf 65426781003847) (lf 981894675970031688) (lf 65426781003847) (lf 65426781003847)) (node (lf 112434676557187077582389300) (lf 990899676537126980) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 98966516703378) (lf 1134996725959720976) (lf 1098987168514752548) (lf 98966516703378)) (node (lf 1564859) (lf 8265105201110486532124) (lf 1564859) (lf 1564859)) (node (lf 9224371956382669815962) (lf 9298239994716249522262) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445854497302006923448) (lf 1044909887320064008) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 516123) (lf 927847087293972544) (lf 9002902918560800620594) (lf 516123)) (node (lf 57729259970569) (lf 1135026961187029032) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892547) (lf 97862910623756) (lf 1892547) (lf 1892547)) (node (lf 8658067521) (lf 9002902895471056437256) (lf 8658067521) (lf 8658067521))) (node (node (lf 57727112241189) (lf 810727101253877776) (lf 1044946171472969802) (lf 57727112241189)) (node (lf 999912930287337614) (lf 9298167918430513791028) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1117024664621465828) (lf 7248273444) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3309863) (lf 12348915724) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 1106053) (lf 3326251) (lf 972885277557686284) (lf 1106053)) (node (lf 1333122667058085896) (lf 79170474672144) (lf 8560280157574954451026) (lf 1333122667058085896)) (node (lf 794703) (lf 8265042165009354391606) (lf 794703) (lf 794703)) (node (lf 1925227) (lf 1004400584578973734) (lf 1925227) (lf 1925227))) (node (node (lf 5033517067) (lf 3162467) (lf 7969876226739257507860) (lf 5033517067)) (node (lf 1499191) (lf 9298122862643030704144) (lf 1499191) (lf 1499191)) (node (lf 119311441748167) (lf 8043744296414825070664) (lf 119311441748167) (lf 119311441748167)) (node (lf 139104664576181) (lf 107759388057668) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 188435) (lf 819744752848519196) (lf 1098989367538040868) (lf 188435)) (node (lf 175930450911294) (lf 8855419025868775440412) (lf 175930450911294) (lf 175930450911294)) (node (lf 53332555816989) (lf 9150666044325327929434) (lf 53332555816989) (lf 53332555816989)) (node (lf 8389615707) (lf 666607514460258312) (lf 8389615707) (lf 8389615707))) (node (node (lf 86441664369572614215221262) (lf 1008911880586788928) (lf 990889781804892210) (lf 86441664369572614215221262)) (node (lf 119310502125765) (lf 1135039055815114792) (lf 119310502125765) (lf 119310502125765)) (node (lf 1990819) (lf 122608700391436) (lf 1990819) (lf 1990819)) (node (lf 8657969217) (lf 8560235080896750436360) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4630585349) (lf 3375425) (lf 990907372917112844) (lf 4630585349)) (node (lf 1071961176664227982) (lf 7600869285471334072336) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6510157841) (lf 8855364999165921312826) (lf 6510157841) (lf 6510157841)) (node (lf 16175194343) (lf 107758515421226) (lf 16175194343) (lf 16175194343))) (node (node (lf 11745239183) (lf 3178869) (lf 8117540251321749930004) (lf 11745239183)) (node (lf 9076653868811560468630) (lf 981870486713860124) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973401685) (lf 981897974504915022) (lf 5973401685) (lf 5973401685)) (node (lf 7986667575) (lf 1004421477716131914) (lf 7986667575) (lf 7986667575))) (node (node (lf 1261056276323024916) (lf 113260637044776) (lf 882796790993469478) (lf 1261056276323024916)) (node (lf 1613893) (lf 963870381587218472) (lf 1613893) (lf 1613893)) (node (lf 8389369885) (lf 118760074371160) (lf 8389369885) (lf 8389369885)) (node (lf 68727329366109) (lf 909801896485879816) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 270365) (lf 113255335444515) (lf 972892980581695570) (lf 270365)) (node (lf 1663051) (lf 8265105211006091182126) (lf 1663051) (lf 1663051)) (node (lf 16443547845) (lf 127558314950668) (lf 16443547845) (lf 16443547845)) (node (lf 3219847) (lf 801722100888010764) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9597689991) (lf 3293511) (lf 882786895388770324) (lf 9597689991)) (node (lf 92487031301390908245950482) (lf 864770298930003984) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1089990970752647314) (lf 9150512907644345892928) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16175194345) (lf 122607492759602) (lf 16175194345) (lf 16175194345))) (node (node (lf 3422724115) (lf 3391869) (lf 1098969576328445988) (lf 3422724115)) (node (lf 16845856947) (lf 7600923335263932383260) (lf 16845856947) (lf 16845856947)) (node (lf 136903762043081) (lf 9298167932724164952142) (lf 136903762043081) (lf 136903762043081)) (node (lf 66528306077785) (lf 1004423677678944344) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12550627467) (lf 981880387217866798) (lf 909818391442309158) (lf 12550627467)) (node (lf 127007486189767) (lf 963880277192015912) (lf 127007486189767) (lf 127007486189767)) (node (lf 1843423) (lf 891817738707189768) (lf 1843423) (lf 1843423)) (node (lf 1056863) (lf 1044909887320309768) (lf 1056863) (lf 1056863))) (node (node (lf 303139) (lf 1135024764781297750) (lf 909834884116725828) (lf 303139)) (node (lf 761931) (lf 9298023803242437673012) (lf 761931) (lf 761931)) (node (lf 15503777959) (lf 891794096455729172) (lf 15503777959) (lf 15503777959)) (node (lf 3195157) (lf 108856349065228) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4899282953) (lf 3490135) (lf 801722100888190996) (lf 4899282953)) (node (lf 64324987412501) (lf 7896134284241535614992) (lf 64324987412501) (lf 64324987412501)) (node (lf 48933972254741) (lf 9150666030031676768320) (lf 48933972254741) (lf 48933972254741)) (node (lf 16846315699) (lf 134155385372788) (lf 16846315699) (lf 16846315699))) (node (node (lf 1946329093) (lf 783705504496336912) (lf 909834881834975268) (lf 1946329093)) (node (lf 1482909) (lf 8043708243428550230044) (lf 1482909) (lf 1482909)) (node (lf 138003542139083) (lf 1117024657037197396) (lf 138003542139083) (lf 138003542139083)) (node (lf 136905641238745) (lf 74769206706184) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14832345243) (lf 1008906383028650038) (lf 1099005860212703274) (lf 14832345243)) (node (lf 5973286983) (lf 131948912214056) (lf 5973286983) (lf 5973286983)) (node (lf 843877) (lf 1099000913752653832) (lf 843877) (lf 843877)) (node (lf 2056383) (lf 7453367386077380771848) (lf 2056383) (lf 2056383))) (node (node (lf 30239724199943) (lf 7084252365015470014480) (lf 1098986069003436100) (lf 30239724199943)) (node (lf 6241689613) (lf 1135006070466052148) (lf 6241689613) (lf 6241689613)) (node (lf 108807456308923179341512744) (lf 14966784036) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3408159) (lf 101167015542796) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1138823) (lf 3309875) (lf 1098986069003108364) (lf 1138823)) (node (lf 10994736874783047434250) (lf 1116971880478474256) (lf 9003056058540317540434) (lf 10994736874783047434250)) (node (lf 7583948873) (lf 1080963973643927606) (lf 7583948873) (lf 7583948873)) (node (lf 7181262891) (lf 1004410480183771174) (lf 7181262891) (lf 7181262891))) (node (node (lf 1946263563) (lf 3342691) (lf 9002893894868871446548) (lf 1946263563)) (node (lf 11437512784544503480342) (lf 9298140877041540218896) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 119311441649815) (lf 9298122893429356281928) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104664461493) (lf 909835982755938374) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5838659591) (lf 89620667334684) (lf 115455969345572) (lf 5838659591)) (node (lf 17248559289) (lf 9150666010240467468316) (lf 17248559289) (lf 17248559289)) (node (lf 8389369947) (lf 9298276029010826690656) (lf 8389369947) (lf 8389369947)) (node (lf 16980599019) (lf 7453151213295266594824) (lf 16980599019) (lf 16980599019))) (node (node (lf 1564833) (lf 927851485340483656) (lf 891820490707484740) (lf 1564833)) (node (lf 119310502125705) (lf 864786791604420654) (lf 119310502125705) (lf 119310502125705)) (node (lf 7315726437) (lf 122609103093772) (lf 7315726437) (lf 7315726437)) (node (lf 17249050849) (lf 8560262102494514708488) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4630683653) (lf 3506497) (lf 990910671452045324) (lf 4630683653)) (node (lf 16174817455) (lf 8264952072126085890064) (lf 16174817455) (lf 16174817455)) (node (lf 1728595) (lf 9150566947541339553850) (lf 1728595) (lf 1728595)) (node (lf 16040943791) (lf 14966161450) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745222791) (lf 3342709) (lf 990873289130475540) (lf 11745222791)) (node (lf 136902151184565) (lf 1134992876326158364) (lf 136902151184565) (lf 136902151184565)) (node (lf 8120901719) (lf 1135020364117213262) (lf 8120901719) (lf 8120901719)) (node (lf 16712130775) (lf 111057922941002) (lf 16712130775) (lf 16712130775))) (node (node (lf 1269787) (lf 123156241842216) (lf 972878685722574886) (lf 1269787)) (node (lf 125357748953282) (lf 1008908577555300392) (lf 125357748953282) (lf 125357748953282)) (node (lf 139103322218653) (lf 74773166129160) (lf 139103322218653) (lf 139103322218653)) (node (lf 14020102025499227553884) (lf 74774038741000) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 270353) (lf 1008919579315667022) (lf 1044956072177893468) (lf 270353)) (node (lf 58829174300683) (lf 8855446057362144362542) (lf 58829174300683) (lf 58829174300683)) (node (lf 7986815079) (lf 134153237331980) (lf 7986815079) (lf 7986815079)) (node (lf 3326211) (lf 909808493555515404) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208351879) (lf 3293521) (lf 990873288056274964) (lf 11208351879)) (node (lf 133602945179827) (lf 8855301925681393827856) (lf 133602945179827) (lf 133602945179827)) (node (lf 64327403610195) (lf 1080969471202066496) (lf 64327403610195) (lf 64327403610195)) (node (lf 7986913395) (lf 122608701341764) (lf 7986913395) (lf 7986913395))) (node (node (lf 10403094675) (lf 3539325) (lf 101167015542820) (lf 10403094675)) (node (lf 1581243) (lf 8855301932278463594524) (lf 1581243) (lf 1581243)) (node (lf 136354476007638) (lf 981902372551442516) (lf 136354476007638) (lf 136354476007638)) (node (lf 13872496543863466164312) (lf 122610042896472) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1286173) (lf 1135002774548742190) (lf 972868786225610790) (lf 1286173)) (node (lf 127008023109831) (lf 1117002666804314152) (lf 127008023109831) (lf 127008023109831)) (node (lf 1843297) (lf 1004413776705437704) (lf 1843297) (lf 1843297)) (node (lf 974959) (lf 8560090965708674318344) (lf 974959) (lf 974959))) (node (node (lf 1368227) (lf 1117012562409111587) (lf 8560235113882099269700) (lf 1368227)) (node (lf 7315480645) (lf 8265042163909842763828) (lf 7315480645) (lf 7315480645)) (node (lf 62129454243881) (lf 945837291984273428) (lf 62129454243881) (lf 62129454243881)) (node (lf 3375385) (lf 120952453365772) (lf 3375385) (lf 3375385)))) (node (node (node (lf 79174032212100) (lf 3277145) (lf 7305712375291212873748) (lf 79174032212100)) (node (lf 1387172460461588500) (lf 9150512881256066826256) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 64327672045589) (lf 7896134315027861192776) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727597867123) (lf 909834883244310596) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5704687637) (lf 900809545336029200) (lf 1044942872669356068) (lf 5704687637)) (node (lf 1135012671697354908) (lf 9298086840443081441308) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 120410684874907) (lf 8855419057754612645974) (lf 120410684874907) (lf 120410684874907)) (node (lf 141303956185273) (lf 101164196659208) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14832345237) (lf 864793393975787578) (lf 1044936280565940274) (lf 14832345237)) (node (lf 48933166964745) (lf 1008923970718318632) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892581) (lf 12818087948) (lf 1892581) (lf 1892581)) (node (lf 1958111) (lf 8560172030501967134728) (lf 1958111) (lf 1958111))) (node (node (lf 127005875364007) (lf 7895909104260166680592) (lf 1044943972449714246) (lf 127005875364007)) (node (lf 5302214727) (lf 9150548929844295155764) (lf 5302214727) (lf 5302214727)) (node (lf 132506789404873) (lf 122608834625572) (lf 132506789404873) (lf 132506789404873)) (node (lf 3195173) (lf 97863783038988) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204363) (lf 3424567) (lf 1098987168514752524) (lf 1204363)) (node (lf 61026049810471) (lf 7600842263873569800208) (lf 9003002018643323879512) (lf 61026049810471)) (node (lf 7583948817) (lf 8855419040162426601526) (lf 7583948817) (lf 7583948817)) (node (lf 8389533805) (lf 972868785353195558) (lf 8389533805) (lf 8389533805))) (node (node (lf 1171471) (lf 3309929) (lf 8560199058696801173524) (lf 1171471)) (node (lf 101717107859607) (lf 9150666003643397701648) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061571270) (lf 9298140907827865796680) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1117027414004498612) (lf 1004423676470984774) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 12282159239) (lf 1134996726765027356) (lf 118754504278052) (lf 12282159239)) (node (lf 565315) (lf 864790088797028392) (lf 565315) (lf 565315)) (node (lf 68725987057749) (lf 14965792804) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846315707) (lf 666607518889443336) (lf 16846315707) (lf 16846315707))) (node (node (lf 1564827) (lf 981894680869027912) (lf 990899682509815876) (lf 1564827)) (node (lf 128106595131529) (lf 8265042160611307880494) (lf 128106595131529) (lf 128106595131529)) (node (lf 7852630117) (lf 118760074313740) (lf 7852630117) (lf 7852630117)) (node (lf 17249018049) (lf 990866692060708872) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 13221666949) (lf 3195205) (lf 1044956066809085964) (lf 13221666949)) (node (lf 16174817425) (lf 7084369458605781860368) (lf 16174817425) (lf 16174817425)) (node (lf 102158438002440724053245970) (lf 900825484228100160) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8855513644349823500462) (lf 1004410480989077554) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1187857) (lf 3408249) (lf 1098959680724369428) (lf 1187857)) (node (lf 136351858475188) (lf 7084360458003596869660) (lf 136351858475188) (lf 136351858475188)) (node (lf 5973385289) (lf 9150548944137946316878) (lf 5973385289) (lf 5973385289)) (node (lf 16577781975) (lf 1004421478253002834) (lf 16577781975) (lf 16577781975))) (node (node (lf 6107144219) (lf 138546787147816) (lf 7453367402570055188518) (lf 6107144219)) (node (lf 125357547602052) (lf 105558753935400) (lf 125357547602052) (lf 125357547602052)) (node (lf 1135030266232520860) (lf 122604673597448) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16980599005) (lf 7231871349203642138632) (lf 16980599005) (lf 16980599005))) (node (node (lf 6510092321) (lf 117658683621460) (lf 1099005864776204392) (lf 6510092321)) (node (lf 120410416439435) (lf 837768492375031860) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040927463) (lf 1004393986301149204) (lf 16040927463) (lf 16040927463)) (node (lf 3293449) (lf 1044916484389896204) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13356032135) (lf 3293523) (lf 747678904822841364) (lf 13356032135)) (node (lf 6863008549520194945170) (lf 900799095949033488) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 51132995624981) (lf 8265105220901695832128) (lf 51132995624981) (lf 51132995624981)) (node (lf 7718199347) (lf 122609640865874) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161207443) (lf 3441023) (lf 1044932977064558628) (lf 14161207443)) (node (lf 16980074677) (lf 7896107269240841109532) (lf 16980074677) (lf 16980074677)) (node (lf 1794139) (lf 1135024762163740756) (lf 1794139) (lf 1794139)) (node (lf 136905775554777) (lf 122610311331932) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10477894764999764770828) (lf 963869287243235380) (lf 1044926380263669798) (lf 10477894764999764770828)) (node (lf 8486430125394151096454) (lf 981897974504865832) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 123709890961569) (lf 972852292678778888) (lf 123709890961569) (lf 123709890961569)) (node (lf 115457138689183988937637950) (lf 891813890416492552) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10773132748219717271556) (lf 1117024659922944112) (lf 8560262135479863541828) (lf 10773132748219717271556)) (node (lf 7315480589) (lf 927840484922605620) (lf 7315480589) (lf 7315480589)) (node (lf 62129454227497) (lf 990873288258060308) (lf 62129454227497) (lf 62129454227497)) (node (lf 3522841) (lf 801731996492808204) (lf 3522841) (lf 3522841)))) (node (node (node (lf 109960827576454) (lf 3391835) (lf 882806691967041556) (lf 109960827576454)) (node (lf 12148170901) (lf 1008885487811330064) (lf 12148170901) (lf 12148170901)) (node (lf 102762974726248130400518164) (lf 9150512912042392404040) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 66528305913909) (lf 1004418178778546244) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 99516339626117) (lf 963859940119330832) (lf 990900775847247908) (lf 99516339626117)) (node (lf 516151) (lf 1080949679992766492) (lf 516151) (lf 516151)) (node (lf 8191345281055680184474) (lf 9150593984532266614870) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445854497302812360888) (lf 945830694041518088) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 778273) (lf 1116994973108994106) (lf 7969876243231931924530) (lf 778273)) (node (lf 4899512329) (lf 1008926169741606952) (lf 4899512329) (lf 4899512329)) (node (lf 1876131) (lf 122606686879756) (lf 1876131) (lf 1876131)) (node (lf 8658067577) (lf 7969885227341442498568) (lf 8658067577) (lf 8658067577))) (node (node (lf 1035927981061849222) (lf 9150287701274697891856) (lf 8117540281008563880010) (lf 1035927981061849222)) (node (lf 131405532717199) (lf 9150566944242804670516) (lf 131405532717199) (lf 131405532717199)) (node (lf 136904835899593) (lf 122610042732580) (lf 136904835899593) (lf 136904835899593)) (node (lf 3326245) (lf 118759604551692) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1089541) (lf 3391803) (lf 1044946171204288524) (lf 1089541)) (node (lf 11745419407) (lf 9150368766067990708240) (lf 1044956067077619804) (lf 11745419407)) (node (lf 925793) (lf 7600959380553625829434) (lf 925793) (lf 925793)) (node (lf 7584210991) (lf 105014501408806) (lf 7584210991) (lf 7584210991))) (node (node (lf 3154239495) (lf 3408241) (lf 8117513229723985657876) (lf 3154239495)) (node (lf 7010591510958326464662) (lf 900805692213231644) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798001593970114710) (lf 9150666034429723279432) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147479) (lf 122608834936902) (lf 8121147479) (lf 8121147479))) (node (node (lf 1543675913) (lf 102265520603176) (lf 1098999263142838308) (lf 1543675913)) (node (lf 1614019) (lf 1008905279020367912) (lf 1614019) (lf 1614019)) (node (lf 68725987057693) (lf 12819300447) (lf 68725987057693) (lf 68725987057693)) (node (lf 9298289549712696230074) (lf 801715503818375176) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1826967) (lf 1080973869248479267) (lf 972886383511928902) (lf 1826967)) (node (lf 1044945627757707400) (lf 963865983540953134) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7852564517) (lf 120952655151116) (lf 7852564517) (lf 7852564517)) (node (lf 9482761497348356702400) (lf 1098953083654602760) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 4764803079) (lf 3162439) (lf 134148204101644) (lf 4764803079)) (node (lf 32439150206995) (lf 7896044212248988041232) (lf 32439150206995) (lf 32439150206995)) (node (lf 120410953375891) (lf 927847081992372288) (lf 120410953375891) (lf 120410953375891)) (node (lf 7584211049) (lf 1004421476105519154) (lf 7584211049) (lf 7584211049))) (node (node (lf 10805715081) (lf 3539321) (lf 909818389160312868) (lf 10805715081)) (node (lf 32439015923739) (lf 8855247889082935050268) (lf 32439015923739) (lf 32439015923739)) (node (lf 8120901705) (lf 9150566958536455831630) (lf 8120901705) (lf 8120901705)) (node (lf 66528440393833) (lf 115455969452114) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12550643867) (lf 864786796906020910) (lf 882796793678037030) (lf 12550643867)) (node (lf 98530627489893313900199942) (lf 1116998268757737512) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 794719) (lf 122607895642120) (lf 794719) (lf 794719)) (node (lf 16980549853) (lf 9002758780282980319240) (lf 16980549853) (lf 16980549853))) (node (node (lf 15100813457) (lf 1008923975214694486) (lf 8560181070686570725444) (lf 15100813457)) (node (lf 1053955576127045770) (lf 7600923348458071916596) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040911047) (lf 122607895740436) (lf 16040911047) (lf 16040911047)) (node (lf 3457297) (lf 2818867212) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4899020807) (lf 3539285) (lf 7969741118750436147220) (lf 4899020807)) (node (lf 8929061901273685835922) (lf 8855337954478412857360) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133264076869) (lf 8265123235300205346880) (lf 51133264076869) (lf 51133264076869)) (node (lf 16443662515) (lf 122610311954524) (lf 16443662515) (lf 16443662515))) (node (node (lf 7748434236364146507923) (lf 105564055560256) (lf 120958627840036) (lf 7748434236364146507923)) (node (lf 12953493661) (lf 9150485866255372320796) (lf 12953493661) (lf 12953493661)) (node (lf 104576584825608357357895706) (lf 1135026961187029076) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905775325369) (lf 127558314983528) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10478164980977407000588) (lf 837769597188259894) (lf 127555697705002) (lf 10478164980977407000588)) (node (lf 4899528773) (lf 1135020364117164072) (lf 4899528773) (lf 4899528773)) (node (lf 1013431976714764448) (lf 1044909887320743944) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 2105567) (lf 1044936277747367944) (lf 2105567) (lf 2105567))) (node (node (lf 1368103) (lf 6420169578360718196752) (lf 990899677409542212) (lf 1368103)) (node (lf 893021) (lf 963869282075836468) (lf 893021) (lf 893021)) (node (lf 62129453998121) (lf 1099000914557960212) (lf 62129453998121) (lf 62129453998121)) (node (lf 3473693) (lf 1044926379994693644) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2885787659) (lf 3440993) (lf 101165002752020) (lf 2885787659)) (node (lf 16443187381) (lf 8043744265628499492880) (lf 16443187381) (lf 16443187381)) (node (lf 103366625961301253300994070) (lf 1008916274136907848) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 112434528969722038816768052) (lf 1044942878508122180) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 98966046916740) (lf 89620666974236) (lf 972888576092618788) (lf 98966046916740)) (node (lf 1564855) (lf 8855401011470265925660) (lf 1564855) (lf 1564855)) (node (lf 1810525) (lf 9298276023513268551766) (lf 1810525) (lf 1810525)) (node (lf 9445854496202495295672) (lf 74774038544392) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 778267) (lf 105558753935395) (lf 9002920932959310135346) (lf 778267)) (node (lf 7047159881) (lf 1080987063388209192) (lf 7047159881) (lf 7047159881)) (node (lf 1892515) (lf 12819300364) (lf 1892515) (lf 1892515)) (node (lf 8658034801) (lf 7748542312855034740744) (lf 8658034801) (lf 8658034801))) (node (node (lf 57727112241161) (lf 837748699420753936) (lf 1098989367538319434) (lf 57727112241161)) (node (lf 1071978770998050958) (lf 9150666023434607001652) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1080992019110461640) (lf 12818677796) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3326247) (lf 134152767569932) (lf 3326247) (lf 3326247)))))))
set_option maxRecDepth 524288 in
private def p36873 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x152c24f449d8a96127224dc54b09350a7e17f829e85470bfc151425f83a2097a12cc1d104b109760e8825c86b70c841ad435786420d5a1a9c32106a50d561908354877f0c8c1df43c186460f02223c325088d125e2a584968933152c24c45618a8e158227ec54909f913e62a484f889ef152427b44fb8a9213ea91cc3232471157e2a3855e8abb151c2ae45638a8e158a97bc3212669162619292f6802b162400a526b8a9649aa947c1d1251d49de17f9276a69300dc92453478b461a4a9a2c16f00f14d0e093934190fe1f4e45d87d283eb171c0fa47e78fce061a8a8d32f20ca45442339140a67f00bc19548019176200240cc81910cf220c43348179176205a92bd257048d4cf633f832b107622b2985d13926154cee11b8a32a67317142de86f6a66f012c02b83a0844b1dcc11281a4a66b015c2e3835a815f02bc055801c86570c5c19553338a7e1e242a953318f1212cc28c80eb263a4a9c99451cba396113c23484652109472e8e5845d08b2421a8e5d09d08e2472a222c32508894cbe996913b08e2417a996c46908ca416a89cd32d20ba11c489c532d88ba116482d532b8a324c1a994c1ab264f04d40ad532588ba4732991c149014606923f1c8330fc54c1e0db9306827304e4385843109b94c8625884a516dd0cd601a8334a63f189c312858a917322ec45c531d8a7e06b428c8552a63716f42fe531980964c5e019806ea62b0f3c1f49022a627423c8ed845123a54c4685891e108b6482a987c75b0ec61d02222c66908894c362a586b706961272985d0652296116c8a053099bbe3b0c22d8e8c888b037422253078a7e1e242a9929b061515f65c08063152500562be801503ed4c16305807f0ada083c4478807904a201a981c0d3088d4c0697a92f8a5ff00cc07d92fd802201ba97dc54b0a8e133a97cc04b03ed4bde2a4854b08814bd62e285c10ee5091e0e68246a5e70c940698444a5271e3494952f1864a1112977c8970f6f21ec3db52ed86420e342dd8356a5d7073c2de81f2a5d3026c10e52e78ada07ac3d8888ea5cb1ddc33a872ca5c7164c2f452e18c6618bc2c552df839601fc10845658f32159296ed2dd23ae0dc48dd52dd86fa0d948f552db897e322296bc4af095612b464d43d39fee04847d443cda5ae0f3480483cf20710f3696b83d3079a403296cc37d0b260caa1e9c3d325af408480e83e520054b563b187590df94b4e17e865b0cbe0b321eac3d507a2477a41dc87b10751f2e43d87caa5a3192432387729f331cfc34a47cd904a1f327c2cf851f3211647b652cf87ca0f9c77f52cd8af215ec38f52cb8ae215cc38f523d8b8e48f2964c0f102b54b1e3b387650ec607bc153819b044d0ffe2a380a907fd4b163ce8562913f231c464889e86131df418452c38b36182c0e5807f03ba083c960c8030fd94afe952878b0ee54af6190854d0a960d6a95cc79d25714aee36e86ef0ee5202e460880aa573151c0e08564a56f02a406052b5a25a07ec86d52b3a566167c2cd91e6a56743c42cb90f2a5630374224428d85ee0a32913c2f3244d4abe190805101660d6a0fac1cf00ae08840fa52ad852248f2955c8271013234c40452a9831e068406052a790fa1f6e46487daa54b1c3c386858aa547184431b52a1839e07d291ec1cf24794a7e30983bf0776006438a858aa53b168c37485fca4ab15340599254a53720bc440c88311014a6617b81e10c3e08740c0828ea52f1c2c09c82c0a52b0bf438d92938c4a1dca948c54905fa1c743b94333806e0cca947c66901ba096a946c26708e2031c079528b8b2a076a944c5b500860d0a943c1fb250b07643dac0690fde230c3da5283829e135c37fc7210a711bee37f875b0df54a063c68740a4ff049c93ec86111a61f3a93dc20103b149ce7fb83e3235915d62ba857324e549e6393846f0d0107760e3802b03b9226e458889aa4ef1aec08d82a2a4eb071c0ee527389c2111a938c6670e3a0972937c45d019203ca936c59f04d20772935c6bb0236126a3e4c89d0f9149a636a86e10ee5499e086869f24cb04ac36892638faa220c45e5261873201da081c2f702161a8414786d1102a234c45a40fd8e2213e203cc103001603f203bc079000e01da92fc5470ac91bb636d86ed0ee5497692c80f8a4b70c7c1c98334a4b3033c06681a4a4af202c46088a6a4ab18d41ff4331863e0cc2929c055003948ee0e8827b24751ffe2a683fe8f631ec43ff484790f6211a41fc31f066d1e8e3d1883ea4a320fc4608890a4930c7c92448039182200a927c27d10a9493600b810090ab0c3415d47ab8f562152449c5b106811e9e3d38892901b1eac40648418f4e2102925c31f06691fee46187faa493169c19b524781a20402922cfc50b4a3f423fcc8c10ff11efe45187bea487045408c801ca483045c089801ca47f1c440a084f8a47b015c0fb4185830a05ec38482c30e5e207446988c486170bcc185469b84e6034412d46958d3615cc34a523b81a2197c12d5239827a05041e05191a47246941f49190a4730f5c1e8919aa46f0d8c1be83791eed48d614882b483b3071c0ec52339932108452f5231883210742028a6aa45f106c20f840918e548b6226845f213d48ae915922d004200947d0522da4563c0c0158ee4a457008c014802d1dcd48a6914903307ce4852914c3e907ca40ba913c1b70611) (ReplayFast.packedGroup 6 0x2b063538a338222120a3f1c7dd0fa6049a3ecc8750fb10ea63f188ce85a32eec17683a917f62b0428e82d1083210842038bd314662f7411b8629015210045e2834525164c1a5ddcc0307522fec9338bbb178a0ea45fd92c5260d2fde2de8be497df0d1c2c54be580964a825ddc23305a12c8e315864a92bb16f4950495b821a04aa1d4c2d10f320ea4297895b178a0ea4168879916462fbc56081ab177628cc0488305260a018c41787c10fc225721d4c2d10f322c8c4ad8bc517ca0ea45e9841d26a628ca5f2c95b17ca0b425f7cbd3083a4d425f2cbc518061df456081ab061620bc3f087c10a4e2c8c11a8a330122018c4aed2790175256e168895d05c6256a4aecbd3083a4cea4adcac105a21e640e0856309fe4ae42508b2309862f945f781a7021a03ac11b8a330122018c0b088a1a6b604923a5c14109f51cc62e383588baf065406045cf8e0e137a168cbff26b22ffc168936689b720c4242c1b125250b465918bff05a21dd43ae875f0ec21e3c3ce8485037a300c30b840908362f745e980a90ffe10041d3834517de136c2af838f256d136e27f852b17ee2f9438384310e5e136c41288cc890b2f14601861712ba256c56082ef0a4e4d944158829105a219444e88a10e621cbc3a4874b0e0a1c1c381864517ee108c204841b0b9e175c0a58a3317ba2f4c3f581bf0152100445381a506720d1433f810517de120c2278484a6e70ce41ce53718302048a9b7c0eb02b54db61a2840126d71da424e42d197fe0b4420d8bd2a6cb06ac94942d197fe0b449acc41f17f50b465ff82d126b214bc560535997764d9a949c78706152eee0df929326b10b465ff8b2318061de430b9365037a497c9498be509860ea45f78bc505a22eec384872f119a209409c8bf726d314ac2b1536597fe4d949b3c42314654d966018ac117fe185c03c8be501d608c415d907ea6c7196434b53578f8220ba297c52f26ad4d862d18600a6bf04d40ae48a590622292982c06309fe069c94981c1178a0c1441587d30aba12842619304a6bb06fc2b1535b8fb61f429acc1a7037e497c2b184a1098614a45f28bef17ee03ac08681370862056c3ee87d910ca21d4240874909b94d5e0de8562a6ab1f544175353846a106c5ff5351846a28ca9a7c43109b94d361188076a697188c10e53238b761802989c70709b94c16095810d17dd223e44e888ea603227443e43a998061df40d8830b105e209441587d3037a4a4c97484a109862f945f7810d025601640318a330ac614ac95b8bf717ba1c1c21883a909b54ba60de925e900f182c96f88070fd14a2e9458beea5b3043409352c589662f9294fc04700920692949c4ff0ac54a363d687e4a517128c5f2488d830e2232943c629080149e60bd815ca4db167499e52678a2e2f9246dc6290c9523661a2849c91af0374334825c91ab001c008810091a71cb42cb872e844b0c0411248d183964c12464c1cf2601231e0129286918712bc93348c1a3964c4a45dc59724f122ce2a493228273150409c43d587ae0f52458c02725b11c3e3879292866f0c8c19b48a385f24ba2449c54725890c26179830891070c64449487b805a49b243cc1c7251520ce191929e876700bc94641d7838e075a10dc2f9043508460e58210841f072c107431b86360eca19ec31906790d0e18c8342851f0bdc14741eb839207aa10ec2f90439076e0e381da849307341244245839a0912183c2f3060d0c161798304886f0c7421b433f86320cfa1a0c319068110d618e843488770c7421d44df8a82137a26dc54109b520c64198830903720cc40d47d790661f5a3e1c8330f85061e44181868fc3220c3f0484d91062132412c88310f11f0644187c08fab220c3ea4005904a00123fbc8250fed1ee641287b89023209440847ad90f61eb2438c87b10e1213e43d884e8f7b21ec3de485790f6215a450c8a31141204e45d881290cb22ec432489d9192231a43bc8c910ed2176464885c903f232440f488991a622223d7c8d30f5d21d6469887490c3234c430481d91a6207240ac8d310291aa644e86a891572274455486f913a21ba425c8b1109521b6461886c8fd723043f547a191821e82428c8c110a11d5e46d8756911f23543ab488d91b21d5a445c8d70ead222646887568d5322cc354456d911615b2443c8890ad91fae443856c8fd3223c2b647e5911a15b20c3c7eb030d1ece3f481868f5f1f940c340458f660112002c7af00091eb63d680048f531ea400247a58f4a00123d0c7a100094cce01b883e85830bd416042c385ea0b0a26ec54109b912062a18480890b150c242447f8a8611fa241c54309050fc62a283f088730c7421c45538a7e154a916c467245906de0db9332866b0c7c19a40fd8a9203f22b2c5470ac94be60e792f8a6070c9498152ad8b8e4ab2913c789244d4ac633492b0a66b166c0ee527183a249c294bc2f5252d4a2618c928886670c7c199525b8b4a496a91fc52d247d089e18082268807153420144f58a9213d2197c31f065d0f0e19183c2877b0c8c1de43bb86460eea34dc1d10d350ff62a683fc87f715341fd44018a9a1002150c2ff05410a9617f82a4854f0bfc1534441864a1102166c2fd059907de0e781f683e7073c0f941f9839e07e212bc1d104ad096e0e8825a88930c942244443864a110a0f8c1cf03e10d661908358893f)) (q (ReplayFast.packedGroup 6 0x9d412c40858ca21174064831d1a76072417887ed0fea1fcc42887cb115610dc21c926f0cfe1a04257869f021a1c1c2898137034e1ddc36888c3117a00f441281870f42021426f547385fa0bfca39547185fa0bfca38947384ee4e72a38cd691b0651c40188d3b03fa21e43fa883b2862364422d8375065551c617e82ff04c209a412c865f1b5d51be18082fb0471514e3f687f50fde1e8c3db87a728a30e0c2d8803f28dd3a6e01f8e9aa55316c432083690bcd3b6e03492ef0bcd3a6e1f783409cff16c42f34e6986020bec954864b0471390e0f9856f28d207c26ffc30105f64aa411c4d758cba4bc269dcd75289e34ea6fdc6e70bf5368e03f8e248fcb211c3f24d3ba8a634ec6d185950b2637a26d1ce7f0b4237ea69dd4531a7635d26b0c10d27a6356e93181269aa313842204d4d80fe4eba6a3c007002203fa2f2d33b0bc934ee17e82ff060234ec6a38d4d0022097c2bd81f29a9b0bfc18081f09a8f38cc1ed8e429a7734ec73f8edb07d2368a6a0c10105da1a6269dcdff1a76502c6a04d3b9a76502c6b04d3b9a8e182c69d4d47879e35346a386571aa13536a058d4c9aa30bfc18081f103e6502c00785791aa20f0427083e51ab5351e1e783171cd20734443884128a20bfc18081f103e6502c01d800f0af2351c6a683bf06c60fb44414e69a8a20bfc18085ab0b6207e40258d469a77502c69d4dff9cd208046ff4e69a8a251c473483db1d3551c6a388dff9bd237fc1f48d6ea8e316c41b8803f004a07643f687f50fde1e8c3db87a728df220c03484170bcd514e6ba82ff0602514c2b781f2a8db00941328878a8d74cec2f35469800e492aa33c00b107d51963d087ed03b5518e003883ea8a7514c6ba54598b22099ca2c54618f5621129a8c59526a221e2a2fc4af097a2a02a2eca8509562a4aa2dc5450142061aa2cc6532879515e3f687f50f421f2c04780f2a8ab215c3fa545385fe0c0441f800703e14ebe3d687f4a4634ebc9188c7308162972a28c2ff0602171c02b81f8a89f0bfc18092eaa89b17e437a544b87160cd2a24c5a52665511e2d8833ca88b01341ac54438726180aa20c5a7287f00d441f543d8d8e11a433f543b8fe622ac33e54398cba1a42a1bc393065d50d61c994338b4a0cbaa18c2fd05fe496e06e866904bd226e01b925a8c33226c30c542f8c164b7aa16c2ff05f61bac15a5417a82e076a40cc81927d550ae35e82b4a853055455d542786e216c401f8342a84b169c19a5423890e0e34a10c5bb06b1507e32b80cb086d507606980fea837169ca0cc3950669505e33f8e1f91561fca6bacd7507c6387aa08c3972821505633f88af0fee49d2a09c819090550462d28334a81f1974981540d85fe0bec158540b85fe0c04a04c04b03e14fa625793e8a80f0bd43848888a80b5014a038c73082e2972a03c42b08262952a02ca5f18ea105464c483d907a07629a9c66726a5500e384872ea80302440d4815ca7ff06fc2b253fd832613f29fdc7ff08022fbe1da8beea4a706949e89252a7f31e5437c53f78f2a4fba9abd357061504ce047813302b94fd609a93f38e120b02449c1c111254fc635c82a6a7df06f42b053ed837e497a9f5c6a702220a3a9f4c10d0d3e12029f3c51f16d54f962d0832aa7c712f42558cfea7c3490400e824d05454f7e7b0812120fd4f768da86c723714b6e25784b919a14b5e96b92db19ed4f5625d93d4a7b7176c5c453d98236127a9ebc1b302554f5625584bd19194f4e34f86cca38b0f341ea91c507d247ea9e8c0db01ae06929e7d1f920660f448ec53cd8a3614742818b08a45348a48ea53cb897612cc64153c98a36147428a8af8a6831e149a053c783620c229e2d3c51526101c53753c58842102c6624c038efa1c1c2878c02a7870bf409f81a4a7834f049e18c9f082e31da9e1c411085233229e0ca9714de103c53053bf8a2e4ef62599306a7774eec6858a97082a33229ddd3bb0856105c66253bb9526104c53753b98c6a02cc200539782224e5a9dbc16924b14ed601b80fea7670b0c9d8c81f10514ebe2038421083229529d6d3ad1526107c54b53ad8842108c6854605826e143496446038c0615bc30253ab807a07aa9d4c06502554e9e07481a702b54e96383872e8fc71f8c0b048239046056a938c25d24e219a427c53a382260a7a9d0c10d030d4e7e11e82c0a603145c0d99300a73b034412b539b82361272980c4b30aa64c04396481b90361d5a9ccc325064613da9cbc6a705191ece3d9812aa72b06543ff48238fc2208a3d9c7d30f654e4e1d4872c8263065427d40e581ca04c29c8c1bd25154e3e314834508014e36019929f00394e2e94f806ea7134c042a95387806a0cc29c2c7d310560c2a9a0c1ad096603ac9a0931ca7071f6c0ae5381a5d648f41d1537fa4b203fa9bec34507354dee2d1869682b303ac0ac537986160574297c7e1105d04f641e832a82131e3c29741078212041c123880d0f5104ee09d813d00394dde085812aa6eb19749795341a68204b29b3c5a70d2d4d663598772a6a7198c3b9421b8c46086a9a8c5e926771e9c3f753058ed2089a962c1350e120b0a945c7990ac549e62d3924a8d531aa42b652678efa300e185872f17ff22744144bfb911621942414bdd83b620f63fb883c97a70c2c9aa812a978b1c7427e4bbb81d6049a098c13102b5) (q (ReplayFast.packedGroup 6 0x1e9422a8fb30fda1fd43f78fb50f461edc3d3824928a23eb2124c2011ada35a41ab8359091e0f247d783c109d20fd40d28557070619042f586bd09a901062b8856f003e002c0048007075a010412483ab1f723e847dd86510f4a1fb43d188510fd20f247d747e987820efc26b83ed086a061423c83591f591e96100858d03b10eae2b8858d0ade0c741f190b720a619440e382010f4a424c1d587ed03b10eae2d887a30fd606141d583ed077e42623d2c2010ca20d6423c81d907961fb484c88510782135c21a42498ae615c418e8f171e063c64772865104924cd43f6880310a23c2c3d28f092902135c1e083d71e1d1e96138825d057a50bc7834249838e15cc2c6826104ca3c24785825b04ba0a4415e8f051e0e16cc40340418ae216342b7801f0016002400387a5008209243e6cee70f630f8c79742498ca2032418e81c704d2092477f9489086e10e423c84d706b20f047798ef50b62182426c856d1df622ac3e4868124de1afe390814f0a7109260e3899104921944064843909ae0f041e58f82849309a432880c9290a4cd43f687f50fe621443e588ab087249bc340943d1176135c0a7872100bf14e47c640418ca203242b985710b1a15bc3d8805f008209a410081db0fda1fd43f988510f9622ac21b8439024249bc340867f08f2135c0a781550e421af426883c10a7248541eb91f6808315c42c6856f07c601020c2c5b106e200fc1a040418ca2032418e8e011bfa436413387fb048e092440888ad0d0250f433f87770e121af435f87e910b21f34937815302a2055408f872f1196233440b8187030a010414748118ca203244238857086e10e423c84d706b20f0487d91050b620dc474d47fb8ca2203c4058857114e048433f86bd0fd1017e2c6856f00be1fec0ff83e321c645a486247e98ca2032421b843908f2135c1e084d1222e0f5c87f405f81920c740e382690402017a3d8c65101920c743f488110f6208040ed87ed0fea1fcc42887cb115610dc21c812124de1a0433f847909ae053c39085130d7a14e4268902e8f630c7432888111f8e1ec40ff8fc31f7a45a614881f69f8f19440648859086e11e41ac8fc304e23f1c1b88bca8f631ec47e1916904e2096a8b4c28705223ef47dfc5b327552046130826904b63f4c7e1828705223ef47df81c90b6607fc01e860b25cd1fa63f4826704d23f023f4c65101920c743fd81ff04023ef47e08fd303ee073414382471f7e202c408860b114e1fa42e9867e8f4b1e948b48f00a8ab16c41b885e8a48b0e0c32085e6a2d33f5410087fb87062d123d2c0c90ae616342b7801f00160c741f191251f3e071c10091b9248a4634a2a826104b60a1c148915b22d216cc01e807f03d61fec3d25455a24a071c7cf805f80be076a922c2010192007c003865704c6076c3f687f50fde1e8c42887b70f4e10dc23c835928a247ca84bc26104c63d4c922825d1e7e0af40fe90971e914916130825b05223d8a909c29104b5100e30b8c8080bf515c02f8b44875b15c42b78009000e4b0420183ad244a0f8c81e4d4d838e007c005826328aa462c8db829122b207ec01e91671a9a07621d6c0c90b1a007c32883ad243244540e38269291221ec21c87f50fe6135c3e588ab24de1a0445d814f0e4214e490943ad8ae216342b7801f0012001c1d691211f3640ec0e389910ca2032400f8009000e10dc21c847909ae0d641e091ef23fa00fc0409464875b194406485710b1a15bc1f192451dfa09a4a439465291210e426b83c1075a407aa44c1c71321521e064803f20260d6423c843710b21fdc02e81daa8cb09a40e3865101920c743d08005114e2164a3254858ca203240e3826910f61fb43f988511156519621b867f08f21af426852c1a1660f8c7db50978c16076496092de8807100c1ac84790192048484b545584c2098c12d918a8807100c0908f788807032423d840306de425e7ce8f2d0ca2071c7c0c4371323515443d440388f61284217899118f604847cd8f9d1e5a3bf41eb84030fea21ea201c47b092e12643b4819b08060efc84b81211f01100e42b884707da100c19f833d0782000c2b584d708754f6635d93d89b5f003c1df4d9d86a60d6c02683a49aff00ac0128ef09af7168401892749af351f43664085810a360a6b7c59f0ca6076c5dbc247176b202c3f640859ade02146b443b38dd60afe13f8694810b02146bd8d79018e098c2d08031062e34ec0e4830105f636745da8d7f04fe36bc32983b303fa16cc0ed87ed0fea1fcc40587eb0f9622ac12480f30d0208340d38527057e2e3a5dacd3b05fa0bfc1808bb5176e51945c54d9d88da119c2388d9d1b2e36bc6bf948384fe1bac7cc537983564de215fc249057e05760ae852f06110ece2d080311a76072443d8653018e1fb43fa87f310161f2c41d88ab048e09241d9832b0d0219fc14482bf034e12fc293877702ba1b4445c87dca8cb082c2d08031062e07240f081e728c952060658657087151fe3758694a8fb20c445f547b849220443f454798f0651de36688bf28eb20c418540838f060c2a020c1c90106010400254738ae216043485471890e0d62042c0851add50c63d087c4810b02142d0859b1d0936462bd85730c010bc61ae8076810b360ca3994711ad234ec01894310392344c6c88d7f05e236bc134808510f50bc617e82ff0cbe) (ReplayFast.packedGroup 6 0x505c70894b117ba16bc2d685670ad6152c29e85490046523c2ea87ed0fe6202c42888ab1a321b147488e3908851b16064845d086e10e433f8681021a1b143838bfaa9730aac26754178a9615341c38352a67b16c42d994b51a475144a4f94b08bab08040ed45d18b6216cc2ea85d108e2116ca5e92e68ba352c42d885b3296a51442e892e70dd6348a71cc01103ed348e97d94509a330a1c1488e39018e091a2e8c5d5005e1744a474bdd8a96153469192f71a3117462b3856b0ba117562d885b3296a5144a5885670ad6172c6b6948f10f6527c0188e9125ce11642e8c5d1267a0cac2e98bdc8ba3159c2b585d10baa505aa5ac76b0942172c3af94b90dea52d494154bf809645a2a5ec8a71d2152e6a5a85470a9652e4a5dcbe109562f7aa5cc27f296152de3b7875f0c9552d62d885b3296a52dc97354b58b6216cc2e5844f08d252d474854b78b6216cc2e588a71d221144a5554b590f635b2a59ce3925ee381aa58c5b30b62528a748c54b0a9a385497b8e90a95b172ca568d6ca95f152c2a68d4b25ee34e2a56c5b30b62172c07094ab9b72215aa54c75f0a8e152c3b586f7099d529e14894a5861a0ac2a51c54b0a9a394c97b8e0a90af152c2a68856a94307f41008d38a91f152c2a6948ea93f1bac97d47b98f722122a4cd3491adb36e46b654919ba221646dd54879122178a96fc36d06c639ea960c44f19a94a5e9c281269b730f8c6dc4e478cee33a26dcce03258235a46dc83e31bba4a5c723887b1d814a5e2a5854d0b6616c4a484e478a9215340e38595252e391c30383baa52f01fc01585950a9215343dd87ed03b24a5c93d81fd04c235947108033263202dc04a814f249a0ef2723c31d10061fac96f86570ca20af4723827b1dc5231e01e88c69c5f0c3411c4db9a58236e4a438e2ea927098403c54878a9215341dd857126660fa471452c1a582521ca4983d72931527676f8deea93700cc97e80fea9333954a4bc16f292b09f403c527b8b2a49eaa49c3cb1d61524674f92f71c41523e2d985b1291b378497b8deea2cf151c2a49166a91751a41aa54879b9a0f5c6ee54858a8e152c266501787de02e480b52c187c24b02a40c7cf0255362e2a5854d1b1551962c9837d040217a2a2fc54b0a9a16cc2d8945d9c1e4bdc736545790f639daa28c54b0a9a386497b8e94a87b00cc9d5c04b00e94b9e2a5854d1c464bdc75052db81a20972960cea907ae3b5a94bc59503b909ee32f80d104f60972941d2450a8e152c87dd0fb19a949162a3854b1f8d47de05c83ef202e29928b3c73f0a6143fe25e8cb6a1f712ac67147a98f561ea280bc54b0a921534533843114d13f1e25e92da9f1b4d0c2a94f81809a4af276fc54b0a9a01341c5835489b306440cc854901c205540b884d908ae2bca756c00b08853a0e32f825c9b4f1cfc29a4d699dbe35a47418f0f1d5a0f5c6d34f0f8a9215341de83bb001215c441f4f098a96152442c4ef585da01e274dc65f0d31086e050821a9bfb0a9412c4d8b871e207a6b4cda707d23b7a6a6cbff0e592646186923491770a44158487b8a96152443d48ad8d7a4bea453c65d0b1121ee069844290b30c9495848579b164bdc6bb481f809a0d52398caf90a0a2bca2ebc0570e610cee3c986fc83d306242eb410fa8be517204fc5bd22d101163f5807f0396200c96f820f063a21443d08439086e043c04f81e906764a5c40f80449023204413282671e05204678482691e3d203e2dd83568f930fbc53247c590a21f1237fc857101d016e01a803700b61bfa3dbc7930dea1ec63b4864a8dff0f8c78b44df8992159202fc6c70981016e000832f006a007c26f83930712016c064865108ba1ec40e3805f1f223dec23d8f8080bf167c134845d0ca2032499a87ed0fea1fcc42887cb115610dc21c926f11761a0433f84d7029e1c84257805e89bf00d400f87b709be00d43d844df88ba194406482690b3e137c7cd93350fda1fd43f988510f9622ac21c926f11761a0426b814f0dfe3e5226fc59f04d2117432880c909be1f247cb88070fda1fd43f988510f9622ac21c926f25061a02403c1c710f51f2613481c702aa49bc3e487f310f5137e2cf826908ba1944064933529121fd43f9843708721f2c455810d24de50f445d868102a60544391812b0f9e21d41eb84de8f6f00d402dc3e31f3d01062c792a900074cec0ec4001806a00dc00f8009000e0c9c2d3832d0b4a0104001845d00023e7c1f18f008003001c004801f000611744038001207e11742c68fd5040215c40ec87ef0f4e15bc02d856b2489016e10081d90fda1e8c3fa87b70fde1e9ca28901706b211e442880c90876135c1e083c9204500060038009003e000c22e800107c64492000c0070012007c001845d100e163410081d90fea1edc3de8383017201a400080eb00b60252403c0c90ae616342b7831d244a448c81e8f9d1a9a4cd43f681c70192007c18e880722b200f43d0807f22cd201e00392a104264b0c8b3400380064b023fdc4d507561e4c3b9400380063c5c124c3e31dc9000e2b8858d0ade09241e583e300051fa629881410a751e96298853b075b050427e43ab89aa1abc2664003a16e414c84c8651040249ec1e083bf0fda1fd426b83ed0f4621443db818521260d6423c843b070602e40018068849315c42c6856f1f723e847dd8201089e)))) (q (q (ReplayFast.packedGroup 6 0x229c2a381910332172c6ca8db902aa038404081711c2122b613a825a907b098c6fb480d96c212a45b244d9914e39da088c83d09b23a2441e84d90b9604446dc8d86822320f426c8ded0b2a005440692a911321fdc002802d10f2393c13186eb022238da26ccd5d09b2506c4068081002a068c0c880c11ade0fbc78788ad1b1d35be1b885670a8e15340c28ca914ca1e8c05c842b112235cc2ca85e69abb172ca4c44d9a836172c26c8db91a611366453941b1aaa34c48b38f0f1aba13646a74c0b8a8e15344d3cb5316ca104c5b348ad8172281a398c73115e9203641e8005034606440cc89a701c20204406941b0182302c6f388ad1ae634dc375827f01723e640b889ec981703840c88199040234c469f830d0dd609fc91a8f991a7a05c46ae82632851269e2e58db9293e3602456c5470a92053c6d38d7302aa37e241ed49f103336041f48e648b1320f419544339542104c55443b190c222d21d7c6eb00f5044613a899080f709fc42a40239956338420a8a78800b172c6bb80051c460ebc70c92fb0dd6382a002c081002a001470783631c56164c19588391156044470a83af1c32194445682691bc100160888e151c0e02041d78e19002a01eca0d8d3900463c3c70980050b1e3882002c03f0632159c2a585490a9a0fbc4d38ca5194e06142198849108200141d8888680f7044470a8081075e386400a83190ace153471185910ca20da47878e1307de269c63683951a7201ec0c286070fc901ee0118015007e044470a86510b22381c04083190ace15242a689a7030a329c4248841000a221c03d83b10786384a088c081075e00540cf854b0ed615242a68325085e4ac415385890886160400b83c31c260fbc6528c0b0d4e044440c8480875f172c1d78e291c1e35dc6b781211a7138a62e58e291aef36e46bb4e299c56164c1d7801506da152c040832b107222ac7148e1508f631ea714c54b0a9238a2703c54b0a9203240638e1510b2381a715c0311bc138a619292b1114e381ca2c8e22875f35dc71085cb1b7202047148e13002a152c1d788a71c2a52dc23d864119a50ebe00a84a10ebe1dac2a685cb0dea0ebc1f78cac9c53005425083390b963c3c1cd4e118aa22bd26b7c035010200541b684a10ebe1dac2e592790dea0ebc6414d23818e194c92b9458875f388c3638e1881030ebc453808108ce116c7088eb697f710245ac4081875e229c0408e7708a239ec406d49f1c9d0ebe5fd802d0b2a071c04080150632159c2a585490a9a348c7078e8d04d2117473b83252562110c2c48e370186005c2bd864d0b020f0c73883af1a8a4be41438247101a15b43078e289a472fec2ca81c70102038400a83190ace152c2a4854d08e24c2471183252562110c2c48e490186005c008857b0c9a160413183c31d66348c123828703ed0ebe2ca81c7063200fc2ea87ed0f461e843f583af0309348e406856d0c123b8a5fdc08117f637b42388e0497f72fec4538df497f7020422d8dec810302042b985890b4e3c3c42b845d01c5020604094191e1e2fec234845110ae229c0714bfb9d4e0f2476748579d460f2476040e39d660f247714081802a152c2a488570102519c22140818102355422e91671acd0206070922b1e1e068c0c880811ae637c46fa80c1202d020601f8371063208042ca81c70ace048407780e303b61fb43f787a10f4e17a435e92fb1d4e02046cd485790ae2fec6918d6f08ae3846a4f8e569adf215c691949f1cbd348e6918ed908ba3aea691c46f08ae3b0a5fdc31f0a9615242a692b1114e110c2c480170b020f0c691846f1c0a359c7248eb30b2a0804012826307de2fec0ed4d239bf23b646ae8ea91c8208041f7946d17f706145eec8470fe9215e42b88a717ba3b642348ec697bb11bc2318ed090af215c23184571d6d215e75d84511d8d1b1605c83ef0c8229b200ac0150b5f152c2a6948c802b172c00a94aa88ff152c2a6945c88930e1ca42401597ba52bc01282010a9615345fd9451002a1124748845d08b6115c973847f25ee383c1c385a7291511fe8b38e96889311242a58549064a4ac445384430b121b1497380110af609946b792bd050e38440fc885704263a7c9618e2a802b11245fd945117ba52bc01282010b2a348c0ed87ed0fe6202c42888ab1c72528c08f80150d8a16bc7488edf08fe35bc45392e69dbf152c5b0447f903211fa2d7c657048e10dc9f586a7282500561488015293e4b9c2d788ad915a19fa224c0c9018e112474886690d8938e6708832117ba52bc10080250b2a076c3f787a70fe622ac3fa883b0a8e152ca518e3906ba134c35e86eb25ce16bc33f4e398ace151c2a5832b0bd2383c35e838709a5348e5fd945104d24b9ca4f94a29a33009493d4bfb97ba0484a574bdd90ae2f741f18e9e8893152c2a480c3019211247484bdd8a9a152c97b8edf1c1e0f6c71045af8a96152432886531d224ac436245678b9616ac2d985b10b5e52bc7c094ab0b6616c42d794af0ace16ac708948f04c61b14a5f94a28b5f16bc09094ac8ba30a4412d801122d116be2d885b30b9652ac2d885b30ba216bc97346c58a961534a5945d18b6216cc69145af8ace09a4a4745678b6216cc2d585cb296a51442e8945f282e38442d794af0ace52aa2d7c3950b5b00d49d545678b6216cc99e92e70b5652d4a2885d128be) (q (ReplayFast.packedGroup 6 0xc2aaa1c517260d548e3bb86730a42548a972c57b0b0218da6bcc1b10f0612e418485211af220a43a4889d25c9550607494b5834e52d4185553f81d606c42928309296b20ac41787d30fc252d2a9ec10b0d4253caa9dc18b093554e609a923eaa6f501c413553585460a8408b92a0aa671d943b482552a5754ac1534d79a78e19d46bc54fd8a4a53f2a98c4c520e554be09a92c8aa5b13249f64f8d836612cc07785171f1954ae0c982ccaa530d1424b552781d653caa92c1cf03a20a8243ec1a70aa621fc43e87d30fb652d6a5a8126aa47501c38488c50e5954862db85fcaa3f1494411d3f5026a208aa8ec5b70bf5383e3188e0eaa371ddc33986ccaa33428c226908caa2f1dc43b7925901f5544e0d89512aa2b03bc33b94f2aa2703a494b55118936125c08c8356aa1f0c941908496a687074419286690b15435613390d4a63b12cc0d980eb26864c72a86c055054d542e921849c8da7197434b46cf8da61d1436755098e12541e339872caa0b19dc33a8b6aa9bf1274a6f8496aa074bc427e4bd59946321433b8bd4aa0313f40c9849ea9ff03bc55154fd8e5a0ea61d4815aa9f704345e954f98cf20b429d2c6750ce62c6a447c88f27494e269c49402a9eb148419480ef0cf253d409354f7902e0a32a7ac47710ba1f4250ec0eb02bd1d2e296874a942f285c2038a1ca6b74d6c09154f39ab61b325cec42108162e72a78c4c30ac953be08d82a6a9cb206c738837121ad4126a729049157d539607480eb17c5516e07586731ac141260778af69cbf1d743b494e4964f042c0868b269037397c824881b22451ee601f942700d31ee403450d782e6516a40dc26704d2435a17bc2f70d4e206c9f554ed8ef6145c2a954eb88621202a74d4e7193e12dc67354e7897e12e46404e2183723882a72c4c90de949f693e812aa9c7147c98354e1898641caa6fc115088d405e0859016a9bb03ac6ca54db89f613d40a292f0a9b333242038d0aa9af4d546ca44838d3e120a824ce5f20a139c67389048a5bb14a427d5237a5ba48daa6ac4ab19a54bbe01f92ef1cfd534e3be8bd2a9a303640d25263a4c604aa8c8d1911ffa3fcc1e78ff4a99f052c0a18446a99b009468c8371007e1ed2a65c12b24c61b32a64c11b0549531e26286fca98b004403854c3804a00ac77f47f19f36478c1b291ee8c3318643f854c183161272081c4bf020552fe8fe903b07a2478aa5ed05904ca4192a5bc0d928154f2e43b88289ea71bcc9e548118de6180a0bac0e9024505ce4088f1904c63d4a0afc15f02e60582096c02d03b104a60968175025152d60bc815a9d6f519c02b86351d6d52ce68584ab19f552c65ed8a31082a2fe2a57c78317a552b65068a052957104c50550fd80a607da5e9c1b117a5434e1339042a09343f4824826721a5528e46b82a6a93f43c47e983d1220952665c284af16e1523e5b384b316fd4af695e90f107ba3f4aa46cc63080e3112a36c14b0599519e02b92a0a8bf09fca2ec6eb05754da60299368a8b72044798545194da101c548542d836250a6185947d0da1304e086810b1825391e33a8e46a46f3e3c91b8f6aa82701542478358a8170b1412e54058012003c03a53cb8dd616a29cdc04b00920a9a85dd04104ce42ea3fec7fd108e4a229b4c29703ed4cfe257895aa67b20d43d18342a4ff49fc241530181a2096a8e0c37106fa4702977d2ef00d11f8e0d387e2a5cf1a84368480f8722013440750e7a5ce439c1eb8fc4a5cf0fa41e78fc8a57b0f6c958c3e31f894aae8f391ff07a240fa954c04d06ad49ee0638d769ac312bc6b04ea3836a3a8a020c02b008149e63bd93009193502c464516788ca459a715c0d91c55384e25c8e128bab16542ea525780560762088c5930221348e1338d22a47f0be4a2d51e9897a4f2a8c5c1af06093efe0ff8fbe9aff00c46bf517d850250b28b4c1bd26d122c60d58308862f0c5c4584e1d8a9248fa002c0051c39083e03f860b041d459e2ce837b0655425627083c0a0e71aec9cd506f8b6e16e43b950178d420a327c3c52b27213aee75d94049f03050427c4f75837a157a76fcedf07060da47ba4edfa3d20dac7c34ed980aa0d5276bced706ee0dac8dd4ed79eee0d7c7b54ec78326062c0b84ebb9d763b1c208842919853b1e75d8a6b081e2a42760c61107853aee2138425081a29b275bc5bf06ad014602881a49d53106420e841b15213a9e7538c9d096e3392753c4bb096632121f8c0a10c460fc2751c3052556228a74fc0ff02e139060dc80a5034938e67208e9f1c720da47b74e9f9d3e39061bb8e409d3f38e47b24e97855607ca748c36b21f139c6738826504c64252738d06f04d245f272fce5f231609a48394e5f84ca098c85a4e4187060dac8df4e3986ea0d7c7bc4e2b8332065c714d35304b938862a680a9034936560d88126895312a46ca4e19938a12ac4ea4e158a7e150c67b4ab7956e03ac0748bc0956f2adc0778ac89c2712cc2538cf69c2308f41364e0f8c5a162a705c7650ffd381e04584e9078137e63ae87650e81369e3c586f489b31144234846709b23a326d0c1ab26bd36563c093d29b1f110c2b994669aef194c1234d6f84d2099c6f2411186c64cfa00ac111002a366c8b38ec707d63b3a00ac0151abb459c040cda107c63b5a00ac0150102112c23d85470a961544668408189fe) (ReplayFast.packedGroup 6 0x7ec01e93af03ad37ee2db8dfaac530c84b144acb8a32140456555c79a0234342898b0aab5b11c409e5599ab5a46641af91a08b3316842cc52dd835e56628b3c71125b9009e01391668bab00942ea552d8f2a54b23a5c7110e95532635d94c8a8cf171ca3350978056425a929c32124a551ee0e6947a9a830a0c6a041078216041a75bd56920051a3e34795c68b83170475b4ff587c60f247fa56298b7e162ab12d62507b6589e1f18ff2ac4b466c1ee8ffca26b44d40fe90e4ac47002c0088074a1f7384c7e390fa9c33386425e84af137d588624b84e129bd587e2db85a50bfd58761039021900220aa801d0032041471e30883baa04340841e583dd238d408680683c52041586e5a6841f1695557eaaf926aac3300340098074ac2f06c44525615868a41cab09c4af1989584646091cb08ce113485254d5a9aa3382a8bc0332a2d583e20d8419080a330ab06c12b2c174d5418256098096575ab03c7650ed2127c0c984f8ac0b144428e8cd8ac07022cad8c4ef02992b4ead88ad2a00b11748025601876e14caae6d6012b9a4152b00c45908e2412aafad04720b607f48454fc59fb63f140fe900aa2ab488488f81fd22a9454e89e90ed03fa47725fdd5f5083e2fea60fcc1f0812308a569cad308122b72861c1bf256d3cee79d90c3040207ec8a955ff8b8207caa6ac4b329a957f620d8b7eabf7129c5b755f99c262da425e8b648f6b16541b8803f0f6952d607594b4abef438c7b081fb22653ce67c78f3903fa3ca27a2d2c31e89453e7c8914f03f6445aafacb5b080e2dfaaf9c4691dc9400e1e483e307b6400aaf0c3e30792406a8abc40919893d1e7a392c31df91f8e1f187e29e7b3cf48ab912103f63e6a79ed5e11e5e07f479e55e184025782af8c0a7018157be033812aabdb3bcc1b18efcabd717842ef8ce6a4171144231920aa13f11a4230844f213d3e562348f0c9f1711ac2298f8a9e773cec79581fd1f293f7e7e881fb1fbd57a60fd9134a51b010c94655e79dd207f477e55e59fa207fc7de50c3a23607fc8614d7ba216413c22e911e827b35ec2d08031027907b60f682b8abc712ac65a5103925612ac49750bfa20607fc85f55e1a18a07fc890526d88b249b2aefc5952449577685e8f211e6b3cd47af50bda26242f40ff90e0a26308040fd9130abb70f141ed8f828b3316642c99120abb316542cd85a123c5451e1e29146abaf170495055d58b8208849504f3583fa3cd2ae9c5b32ba307f49a855cf804e49b278cd5cf1e1a3c4422c8f18ab9f573c238845b1f15573e7b9845d1ed1573622d9110ab7307ecadc46818ca61a02799cf4703fa3ccaae5c6510d015726874904708ba43caae3c68b0c0157162ee95a0ab872d342048b42ab83129c64455bf8832106c4e955bd925224bc490932b11fd56ee15c827129dd44a62038c74a197422c1bb8f14a173432c0ff82012171432e86581fb225156e601e87b5804a1ed40ed55b787e64a8aa68c1d129a156d6017847124d956463349590ab67166c0ed55758b324acaa73d4e7193d301eaba8c06aadf06c4ab755b18836101457555af826a4de28d2cffd07964692ad6c37506d2463aab7c1b32add56ae25c8ca8ab431e0cad0830aab534f4422155778d3e55e2646c59b118d301eabb8c83094e3232350cc070d42326aad3d22f1931569684f84592111552e3b287692a9555661b29012a9b3384caac8c50a5374a6c91346458f0e1912452c7870c8a229494946a18f061a84a3b51c58316066c06043a987521cba1eac41f29b10f361e691c507aa0fac1f391c6ab47289c2068a24ab4351f436753d391ae4f620f5c04303d5498e086926327a54dbe292936eaadb12bcab6559f8c2e500a0b0c0e902c1567629385110a46337aacdc40b198556660d881a713cd565e0d380e92b15565644e8728ab27107c52754d1a9a20072ac8c0dd088d563e2948740a983530492f551f835208f4a8f51e98312158a671d1e919c612fc25c8c7e975312ac5d4558d897a12bc5d355018eca1da4a80558b847a208aac4c7710ede1da415381a529a2502a9c4c51f271153463b8876f01aa5342ac3c4bd097e266aac2c0d301f552cea5984bd095e33d2ac1c487073d56062df835a87a30f44846557fa0a6099c86c557d81520ff283ac26520e955ee2048ae8aaf31e0ca14542d807e4a160129284a3d71e0ca1641f980a607e27bbd1eb07060da47bb51eb9f1e0dac8f55577897212bc63d5575895a12fc25b8cd4aae741cc96b55718b465472ab5c5bf06a54f562b7956aa5af4f5496b550baa1e542aab7c1a7159955b60869512aa8b1e0c3c38c9e82c355142978160a91b523420f8409188555ae2b8863683f31dc43b2876f0eba07e2ab4c611077d559e2108407140955960038009016907e697a81f8aac70d6c1d155618b0e111a671d1e919c612dc64d555f82364d0c153555d86fa3be2aadc01701f5556625e84b91899555e28e930690fb03ac292877b096621f2aaac4b92a7d219e433882e8fc703ac29187e2aaa7043434f95149ab7356c36855518eee5542a8ac4b92a2955460d384b901d619cca9e554f81d62c6aaa6c6952439552e343866aaa93146443e46338ed2046c31993d906424b840e781d1054d18ce31786330ed20c949a192e1039e0a9a6cecd9d07353e363bd8f8caa8f16dc2ff55458356))) (q (ReplayFast.packedGroup 6 0x127aa1bcc7d192e19cc64a4e9d891e0fd40d24e8f86ee357a6f9c83510a211c421a8ebe9afb003400d80fa9ae30024aad4cc1ab7e266a454c5b90d66162a44ac89503ba017c76e94370635225602f81dd10da50dc1f18da490df32fc3398cc090db0f6cb4a442d9d7a0cbc22c8e8080bf10b41ed805f2d29213e20e8a88866f08aca33405f866e017c0ee8387065d211e1ef83e31b3d0cde02f842d07b6077419b8369070639aca0c8d48866f10b402f8db107b607741f18d8526665064427405f9b6210b41ed86410b22172c0ee805f10da0f2419b85b1288e211c44b85e30d8e5a4219bce6b1d1e0cdc1978035074521b61b4837f1d25017e6d8842d07b635c402f85430a7e39e473a837f0d8e113c74e84c080bf35c40ee805f07060dfca25405f885a5a440ee8db100be11a422793331b9d017e6d886c7085a19042c881dd00be21ac437886d10a2225445484350bc615ac999867f1b9e09a46f94d71885a0f6c1f18d85085a0f8c1ef86412d360dfc1e48db10b2207746cf8d8d09c20cbcac88d711afa0994a43569b885a5a461f18d98a897512c6ab55b388c239f2a38c7950ab93a76b4884349c03355c2348d329b13375c2348ec497bb11842378dd2909f35ac6978d891ae22f74b4e460f87c236aa216c31b109e07746d885430a7e4ccc6ed842d1d9a1b1c23484c110d621cc3d187f7288e3a7441f832f0716007c7008d63040209a443c442d865e5064700842d1b5602e46b1431bad363a1a043c5450a82021c307831aa48f15142a085430a7e33b41a28cba9d5f1e3c9f64d538c520ffa427c1dd06ba0dd41978e8683bb5a640ee85a5109e354c76483811abe0d749c34d938f1e15726a9c84f06ba16942b98d531d7a00041984d5386ba0cc49c3800b1abe4bc41b584871d31213e1bf838306d20d742b7884f06624e1c0038d491aae51c46a9487186a64aa46ab84871aa5213e000835d06610776b4c8db103ba5aaa3dcc5450a8614fc6598e150c5217ae3c9864a8bab1e4c2bac6af0de910b62a18395070e358c74e802504021ee202fc5430a7e017a0eec42d0c8217ac21686411b5638042ea858d0aea3a74a2388490fee0f840ee8ed48aeb10b43208dab1c0217542c685430a7e0e2c1c38d631d9a1b1c1f083cb1daa3abc0ee87f510e21304090844f1bb63afc0698574885b17542c68d93085a0f8c1ef8d71290e367c134816f1ad510b62a2853f1c0236ac1f08ed503ba1fb43fa87a3109e511c2168e9d01720e2c6b141dd83ba09a4722c16f1bb5364e2f5857107c60f7c1e48d9f1b1a0cc40048001212a364a2f5cdab07c20f2c76a8eaf2d620cc22eac5d51c020f8c6b845d58ae616347228dab0c82491c0058037006a00046b58d2f1b2609a410092f10baa1fb43f787a30f4e511c2f58d890d8e121c6cc52479b5619049238331290f521c6978025040256cc3f687ef0f461e9ca2385eb1b121b1c1c38d98a48f09a49238d6aa90f0e2c1ca8d891b3216c4a2386c70f46521a923c26104ca04040688d7c9c8b16341f183e107963b5475796b12d5e0774130826904ca376c9238e44ad5f0f8c1f08ed507963abcb5796b18ae2002400090951d7d5abe19887ed0f46511c74e87f510e2150c29f83871d9a1b1c260844f08d23afcac28ddaad575a642d296ab1b495ab601b9246ad5716941f18edcad530e2c19856a789863dd2b52c00900dd5a4eb498e7d2d470f7c7434bdd97ba511ab50c3db1da95a7e1ec8ed4ad3b09a42ea42458ca60994122569b87ba36aa21ac5410a86194421a5699ad265a5e743969587c63612b49c3dd07b636aab48c85110d5511e2a28543288d5a3e3d19426ad1b1e642ae4ee18f32236a6d8cdb107c63b82123c657048d5a2e215841717b15a262948892ad0f1a0c3448e0ead0b0bfc3588772ad0706bc03188c2acf3015cb3c56818be617b42c5567f8f3218a42b1818d08014346868826904ca41b2b3ec06513f959ee0318a24acf3171c1ab56778d6e1272868d04704ce4342b3ac5790ae21802b39d35304b12f565ea94f9179619d464154158b3e5052b38c063153d53e633994f8acdf19943308772acdb1acc3b98665093d43a622a90e8a2171164885566b8b7a07dab34c65b0cb21dca7ccc27f0dd23e6237fc653019635dc37f8436accf1c4c16656658e0e142c394534b8bf2192a72ec0a12695396672e8e590349494641588650906105473f92511105598e0ad96618fb620a4182565f8d5a1aac2c5565d8d3e12bc368565b8d5e59661a288d92caf066c200535580c64f5c9aa9226acab043434f8783061620ac3e98865117236549f4845d0d99120e08684af09054ea60d793a8aca74d5494956518be25942386c7110e1a1d8c2638da70d12537c1a592a4aca317dc952564f8f161d02869c34527713f067d082671f81432686990c8ac9b1a0c6d3564b8d5e1272b24c79509921572b1bd637168955ae1a9956b2c8b170c3b95505aa0a59125c9c61d0c3e2e4ab23c45308d6483ab22c2d116d219e45c456438bb62c82b20c1cf044d58fe006801300e558f698282a6ac7706d418556398cba1102b1bcb690bb62d9ab1ac037066158ce3be8d4d278d58c630983ba82071784081562f8eca1d64325562d8bde17d495254a3823641cc9359467294558ae2f985ed25494ebe00a8d6883af1e5492f41c7838e) (q (ReplayFast.packedGroup 6 0x14f40ce8773286e0cd48e286491d5150de44a9247adce5a5a4e5c89503ba14fc006899b1982492c3c989d52dce561c73c486f912a54741a7832102b2077429f849b0ec61acc0fc87ff076a162c006924b13365b0c44a951d069e077424d86af0c0107e60ca83f509f90566437853f03f2150444a81590a8633b42a28cbb2a3a491c1a7805f03ba1da43ae8629286e17fc37a486f8a7e07e42a0889502b2150c6768545197654749238c91069e21bc02f81dd1396126c3ad86af08363404300864a9397150429f89cb1392150c676854519760d3c9529247192214f40ce8495257e1dcc68184bf0f1a17ec764551d8932125c0cd8769080121be29f854103f2056444a81dd1b6221bc68254378a8214fc6818c910a8a32ec314951d097e3b225f9c1b9256d21be2a0853f0a8633b466c86731a061abc24b9247192212dc75a845908ba39e41998dd283f322542a0854303f221bc5f98cf290df07e40ac889500be07746d894372dd654ec4378345069e10b42fd96d38aca1e640de96eeaa77075c357953aa86f07e444a81591b625bb424d84970316075c92f87990a825b4c66d8345083650dab76c8950eb6157497481f90a713106b799400951b107454641f9912a056402f81dd1b6204243c793ed24be062c0fc96eb09361abc35b8c41068a0cbcb7686012d8531062a285412de107e60c68159112a017c6d885450a82150c6588ccf15f629fc20e842301d6321c677928703f20ba403c41f9a3960e246ec4159912a15042a181f902b2310467981090f1e333c2218afb27da034c53f8ca781d602446b54c41912a07e42a1854102b22fce6d88ae70f2a33c43398cce95cf4ae42a1854118aa4ba457d8ae70fb620a44584ae78a82150c0bf817726de333a0acc89503f22fcc95c805f1b6215142a0817f02ee5bac1a28c41194e0564b6981d70f2a06f42ae8ae709fe03acb3141598a8215145f98db100be22540fc96eb068a329c95c8c4102fe05dc3a381090f1e2b9c2ae93ed09fe29a404881592de71f6c414830aadd715142a096eb031606340de849d2c961da420096f1994e32fcb748ae69ab712e46ad56eb83ae497c3ad875d0f1e1274b2b96d2adcb185c73156c3912a017cb61523981224de25f9c1f92dd622546d8854124722fcc97496e52ddf14e42ae56e58a8236c444a81f92dd648e44278bf324be063c974832500be151429e85432dca321c63889972dda1abc2ea86292c561dcab72c5411b6222540fc96eb2472213c5f9925f031e0774b7796e5083a29d2b77c5450a82107453456e58a7a18a4b3796e4addb150463e8c9515b25ba625c80eb1ab5213eb74884f19255ba620e841b151548e629e93ed037e1d743b087950f1e157c9e896d30a72110c22383ff08021604249923903495b0e76483731d012fce3ca87990f1e50dc5f996c308525ba2b61d6c318f95bae44a8db10a8206340eb925f0f321e3ca1b96d301522fcc2148cdb2dd3341c3398d08ada715142a0886f194d2fce53a8a8d0ce62a3a427c42314b507e65f985410a7e150c676884f092207e4648889503ba36c420d8d012da65b9466c56e786e60f6c76656e586524c0c1978e7908d2370ab69c5410a7e324429e86652dca33641978d0306521e4cb6956e58a8214fc66c853d0ce612d46828d270f1a59ba70bc4651d012fce2a0853f0a8633b4427849103f232442a28cbb112a017c0ee875d0c523364aa385410a7e1bd476484b51a05213e29f854103f232442a28cbb112a017c0ee884f080218a466c84b72a8e3b22427c53f0a8215144278cba83f314fc2a08cd90a7e15042a28cbb248e4ee45d588950a8633b48398c1503ba36c45f98d0108462a24abe80a908021da4308849d078207e4004883f16ee078470b84651c192fce92385450a8214fc65d854319da18a4943965b0336340c46c86730cee34145f9930f05d70bac299484f8152213ab6cd6d91cea11c46e756d988b25b62b71c3fb07fa1da4b70c19b093d5b7e1fd83fd0eca065427e49d39c1e274c21188f8adbb150c29f8cf50a8614fcabe96db88462a02b6cc45d1b855b5e4cd841d11f104c61fd83fd0eca04c29cac4f509ee1d949ca56c783ba0cba5e2c14b178936366c696c6adab151429f89af135a14f4639832f2c1e0ca43c6931f2da734843b956d18a8214fc66c56cf8a8614fc6684d538a8a150c56b8ae50836107457f8d5313dd39be6c683c91cdd5abe2a285432d5d47a63c791e8ad9b3aac1e28e80ad9729cc2118cd290df15142a0886ea3d314a48f491669b1b0f741e28d8cad930fec3ff8487069e065438a84fcad8f39bc1e48e86ad8b31dc3398c78aa0354041fd56c394ea10a466d47158e2a1c642c556c18c521ffab5fc6171da95a86b508e7cad7b108c67a4d9f8a8614fc6cf8c5724ca08c4540942980c62dba6cfc75102ee1d1ca144a598a8613443ca856326ba06f4b5d8a5915ae02442918d9ead77150c20e832913de148c73e56b98a8614fc2a28cb30f2a13249ae8c6f083a299ab5bc47108de39f26adc75102ee060c3a38d5aad6b3a641af8e80ad67019c93256b18152100267bccf70ce619dc67c82e917d55abe6528cb70ce632e2b55ca870ce62a12b4dcc7b083a29cab48c41b083a33bc11a8a7eaab73244a43c41b1a01512e04583c0a4cb1d440bb81830e8e4992a23c76907e6) (ReplayFast.packedGroup 6 0x150c3cc878f197210b41ff874b908621c2013c5450a8632940ac8087086a225402f8db10e9a05fc0bb87470a861d2c3cc878f19a6335c20d84230c2e31ec53980a9037e0ffc200855f09c213fc2958edd1d9a2bc41c483911d0e358c1d48df3004d1d2e2a192b9189605fc0bb87470aba4fb497484ff14e6310457844358d7a021c0ac88951b62150c3ae855d27da14a4b5786292d9610b635e86732d560cf62118cfc810f056444a805f1b62150c29f842d010e0cf421a899b10e2212c4298345088a2f743ff8cf7068a150c29f86290eba1da44389255174e0e4437c8b6f28ce1d2c99781e118220a9c156818b256e08e23a5c5430a7e1d2c13e8bea8e97150c29f82610cf233e43a5807897bb150c29f8087085a214c1a289bf068e212c192843503ba36c429e81a107f22f7497986611aae2fac33b86791c2a4afc67c4d5797ba021c05685430a7e10b44298345137e212c192834901a600741fc853d034210d4979966f01c207740ac83470e2a36c444a833d10e2065427d84ff02fe05dc07b8afd1aae38543cb966318ad355e043842d10a60d1421a805f0972367a5eec1dd112a0564216808710960c940548bdd086a214c1a28db100be0cf44cd83910a8614fca148e0090a7021c6d8889502b20cf421a8871085a0fec1fe87690c52066c46c96dc909736c444a8159067a10d443880872dbe36c444a8159067a10d4438808700be266c21681dd0a8614fc1908345068e0e444df871503f213f43ff862919ea07a4b6d4435810e10b42a1853f086a212c04388950a8614fc6ab484b810e056444a81dd0a8614fc1928853010e10b42a1853f08690cf6043842d02b222540ee85430a7e212c19e8435063e150c29f885399a210f44dc96e4867b150c29f8895010e10b402f884b1b620cf442983891aaf547466848538a8614fc1d18435868a334219ec35d0a8a150c1c5839727723a6475e843510a6210419e92890b562f9470d484b909636c40ee889502b2021c421831f085a017c9998d2707120fecabe83fd0ed22f740cd88d9010e18a42a1853f2d79349e76484691bb12f762a1853f11f22a041a2843d2dc9212e6d881dd112a12d699984b4908720fc01b8bdd1b12138425ac4b508d2117475a44b59ba6113c6e740879a4e10b46d283890a8a22542a184b51c2e0d746e58e931aae3a9401f833f1086212c0438e2c9b97151429f8ca91b6211a40ee8d271c2e4ccc6b583cb1b95369602f8e171d5636941eb8edc9c2f151429f8e17195105160a2801c9c2f349c25a85450a7e26bc4d68543196610b40ac889500be07746d88e171d920e8c227834d06960ee475e4e1783ba349c25a85450a7e26bc4d68543196610b40ac88951b62385c9fe946307714ff62a1853f0a8a32cc98685f1238a33145ac8a6b0972018c6ab4e179b6207742168d27071212d42a2853f0a8632cc44a8499092e47143578a6b198a4ccc25c8e01017236621dcc43f087a13842c583b9003a00dc5ee8d889a4f14fc2a28159112a36c465489cb9b1a21c6438846508c2113c73e84e11ce921c673c845908d63ad42708ec4896b36c40ee805f112a0564216943f0a8a14fc4d789ad0a8632cc29e8ca91336203c25a88710932125cb6c81930316067408a88a909fa0ee49c6499b9c2e3b22438c53f0a8a05646548db103ba2254a1f887100662f744cd8d8890e336c40ee8159085a151429f8ca900be2254a1f839b096a150c659843d135e26b443881932486272cb5b84fb0772162c2f88d5b198912d62a2853f135e26b43888715198e17c425a49cb83ba0564a1f899b89c23632438cdb1112a150c29f85451966592c66286730cee331c1748bd8896b19cc662442d912a07742a2853f085a31ccb1f853f0a8a10b463984b5112a017c0ee85bb1d925b0c1c09436896b14fc2a2842d18e6150c659889503ba36c41ab800710e254443578cc50a7e15146398ca9249612d475a84591cf121c61ab8007255222540ee842f2496272c43883771cf110b60ac889503ba36c429e853f085a0c949fe843d1a4e266c63f8e0f2dca12441a787150b160ed43ff81a101521dcc52e96e72dd7108c64c56e78a7a14fc3878793193a19cc64d56e59c1e0fec20083b5033659dc2c54d27912a0774693963f865e56cead98e7906be3a4aad9c36706e639aa693c42d02b24ff421e8325112a07746d8853f069e349c1da84e1065e162c4dc83292b6639e2693c1dd065e4ff41a7842d0922056419281dd2d86349c1b989cb2d2e1ffc05485ff1a4214f4b1f4d27ad864ff41a7842d09220564192889503ba14f46938e7906ee355cb4b87ff015217fcb1fc6010f261dccb1f8714ad2f18a4aa355878b7651147055437866a357a9fec5430a7e4ff2216c5430a7e10b49fecc890836107467a82351501382e4e58e7906ee355a4e5c38106e6350a437c1930336382c27e442d82b22254a8e842d0ed212563b283f327fa126a216c8952a3a0d3c190815903ba14fc2168715001a266c92589b9096e0ca473c442d82b221bc0cd87ff076e045444a951d06a20c8402f81dd1b62125475e842d086a1eac41c832f00be36c429f96c31d02266c2ce832b003e007224ac8952a3a21bc24a853d033a1dcc1a7832103ba36c429f89cb286e561c2fd8c99257e1bbcb728c9cab0f1e4c3c68c9b193a19cc63f543783ba))))) (q (q (q (ReplayFast.packedGroup 6 0x192ca4343019cc20dd4726420b99220fcc216959881db017c013866d0ea21d342a0853d02ee060c3a3853f0cba12543a5868701da1bac3738d1f1cc259a41b483f31ca103b629f8747030605dc2a0874d0ea2009c343865d0cbe193429e85431096273c4e889972cd20c0417f82fd1a76349468e8d1b10a62eb460c8c2f03ce032c21d80ed04161ea24cbc5410c52225620d8d0690971d1c0c181770ea2009c250866d109653ca429cd1522fa347a425c53f0e8e060c0bb85410e9a1d4401386870ae6128426a80eb004e19b43a8854102ee060c3a386cd117a1f5409593a900b20e0c1bb884b218627c2425c1bd0ac60cbc7408f991c991d2e25084c3098e0d1468193b9250e4f645d58d01182a1b3445a8809102a4a645bb4687894219b464884c5192a1b34a8a88b7179a22743438c970adb14843964495804e197432f857300be128433687510e9a15040bb81830e8e14fc3ff83fd0c520d146fd868f092a324464984c50c8232543669515116e2f3444e954b192e14843944495892a15b47374495804e15cc6fd868f07060dd424a468f8ae60cbcb66456d8ae60cba24ace872836358a02fc0270a8214fc02f856d0ed218a424a865d2a3a126c1a2818b24be556a24ac7692a1e18b401394df068a0d441f984950b4e492c0069628892b12540ac8e0e8adb017c01385410a7a14fc3ff840108be0d141a78351085a12542b685a30c96077464893ed109d07760ee8e7906fe3a022b6c027085a100c19185410a7a162c309856d27da497c427818f0c9649a4300456d8a8214fc64883292d2912562a0853f001a265c4e48e0b27da01c2216c5a7065d100e7438ecd08ce11346ed93031d7d017e02f87ff08020d14201832f085a021a22fd6690cba117a216c05f0ffe10041a28403004e0f6c216445f8cb2067424d442d8ffe10041a2832f069e0c8c29e8d211cf2214c0e781c503a2389c7068deb1c6a182c2cd842d1cea12442768772885b14f469096690a82150c18e844b0cae032c73e843b09ce1eac3b9856d0d5e16cc34b86910d1e3a02201c0270a7e169c2d1864b010e100c73c8e8106fe190464c855d09c254eca744403804e169c1ed80879d0e3b34226845f1d7e138476a405f804e14fc314808700be169c2d1815909c20fcc2ae95b3073632641dc969f1d0d0ee61ed86411d01017e01380870cba1da4a87862d0c62017c2c541dd86ea0dcc7644159804e169c6c640878ed21254a8e405f8c5a18c43b4800d039e557c41f805f24be062c24e83f32005017e0e786350c5218c4013853f1292259c660834507364a7449781e11c11009e6d881dd00be22540ac8087004e0ee492f818d0806212c3a5842d0ffe0ff44cd83452d2d212e2018087112a0ee492f818f031a062c0ac93ed004e077429e884b11eb23d4479843510a61da4707843d0935214e38a87730ffe1acc1da858a9097100c04388950772497c0c6855d09fe4ba401392b90846107442584b5186e4e3c627484b95aa4e3c57b44b582fe1d1c91c4403810e22541dc855d09fe4ba49f692b90a8a05fc3a38403187e2b8c91c8a648807021c44a83b924be062c0ac855d0a5213fc97493ed004e4ae402f8db10a8a100cb258853096a3334b748aee896b15140bf81770e8e19cc6238c4115d9100e25a8db103ba22540ac808707721574201925f031e062c0c4852927da009c2a2853d0642212c429841d2d8a4c344da871509fa10f424889ca936b26cc33989b49097225401381dd109617524e5d31f0ee512d604388950772497c0c581590aba14a49f6802703ba36c42a284b50d5e592c37a884b909621c61c4832e909736c40ee889502b2021c1dc855d0806363225ac85308462e9a201c4e1096a21c21dcc027010e056444a805f03ba36c42a2875b0eb21e64a8784031096272c7ba855f0312062c0df84fb09f24c3424e834d195e21c41dc83891afa349a657ccab17bb108c53249cb912a021c201878f0f324ae402f87550a8a05dc4e58c3f195e32ac30b88a493970564043852b09fe100c3c787990f2a225495c8db10a8a05fc3a38ba71396185c1f18c4926f22bba4e5c5451b62021c3ca878f08061e645d388952572017c4e58c490eaa05dc45249cb8a8a36c404387950f1e100c3cc8ba7112a4ae402f89ca974f332c3398cc893971d542a281770ce6185c4528c4690a729c43398a6e9097225404384030f1e1e643ca805f1b621514b63884b2d8a266cad9880f1c15212e636841b1955100e013889503ba210c1978895004e100c421c75d0eb65962201c1dd112a0564013875b2a1e10d404387990f2a17ec20144358af615fc1a796e488070774043879902b21e3c6d8805f112a009c3ae8795086a5b0c76e8403190910d63a583fb068a0d3c19785fb1335009e0438159112a36c42a28543004e10d43ae87950f321e3c65b8cff19f6108c30b8a85037e0ffc2af84e11d7e4b047664435912a021c0ac8db10a8a150c2ae93ed0a5210d4b578a670846107465a8c6f0bf2397c3254435810e22542ae84ff25d24fb495c817f0e8e150c21a8a7315e248e46254435810e225492f818d02b2017c0ee8db1139610b6999832f1086349c1c483fc804f021c0ac889503ba36c42a28543086a009c339842d0aba497c294818d19721d2c3ff442d9b62009c3398435010e056444a81dd0a8a) (ReplayFast.packedGroup 6 0x4ba49f684ff08ee2a345738c5515f629fc679868b17d202440b04a8d80be14a4546805f004e1d340bf81770e8e150c46c89ef0846275457f4a8d8a862a1c2118cfd13ab18a49a548d98cda265a23bccf1160214a423b40fd8a82150c2648cf122d22c0429180eb11b214a42b18dd703124dd407e48d98a862c04336874d02fe05dc3a38477932e33fa105c05f004e082c8b4842d11b2275402f8027085a23648b484d10dae1b9c24a80ed288a18c423b88951aa511de01386e701da016425091690cda05dc0c180eb024a1f4442e8a8d09fe0ca423b4a8da6ba5aea52cc7110a521dcc0c7856293ab009c216866d0e9a05fc0bb87470a862b5c4cb8c8f0a52296246cd169004e19b43a6817f02ee1d1c2a1855d0a52236456b8997191d2366ad9958703b90d7e2dd94448417017c2a08543190e150402f85432d21017e2a0805f031a066c054820b06be236492f84c3098a2a3464a48d98a8214fc5448d03109e1074648484f8d5e131c46c435f897214fc2a0805f04160d7c054884f1511274e1cd943f0745213e013866d0ea215040bb81830e8e14fca65806316ed0fe633685a70b460e6c1cf835189420d421d4c5a30c950d7e02f818d004e497c261842d0752017c0c6925f0942130c10580a907f2213c4e9835f00ee35224e9c0771a85213e1bb836b1cd50fe6013866d0ea215040bb81830e8e296ca65806316910ea602f818d24be158c26186bd041602a40d080270a8214f41fc848d2cd21dcc39986910b46192c42740ed81da3a3c740420b80be06840c680270a7a082cb3489d324be45a426184c50ac614a425086910b46192c0ac8027085a0fd424a831b07720ea464f49d380be082c45e89d3091226d41fd84e10d5e068429e80272cd214fc56f89d5160d2e9e185947d0d952c1e191802713a25b924eac4b913a92b7e76283e11b31274e105805f117a26d41fd83b506461adc35781a10a7a009cb3480a90a7e547425089d315be1a442c58e1d11f2244c6be8ca695bf009c336875102ee060c3a385a70b46192c1cf83512759274e013853f085a5b5c2c585a3092a192c4e7d6eb14b926d63b1849103f122f605481a1033614f43b988bd06420d3c1fa83450a7e5b5c0ac8714917b127c27683fa8417017c054819b004e1da41fc83f7093a127c192865d117a131410548bd8ed2017c0cd83f9093e009c32e832507ee02a40ca820b22ce0564348420b8c5214fc0ac89d281db0dd41c18d4280bf082c02f802701da131c3738adf07fa26d420040ed917a082c076805f139e135256fc027085a03b402f848d15be0fcc6c64adf912a1ffa4e7c027068a0ff420089cf0aee161c1748696939f0c8c01389cf288e19742708e0f13a3169cb4949cf8e22009c0c9848b0e7e13e245ec20b01da017c01388bd098e0d1434a84012d32169c348865d2c0e2736173853a9397282c2118b7e93930edc1919243003a10fca2348bd841603b402f8027085a363445e86d70dce22544dac027085a14fc31483f3092a32644cdc3b9063522f610584d500bd082e076805f0942009c8b484c3098a10b41058d8d133610042468895917a22524cdc027085a18a4343957113350ea6013866d0ea205dc0c187470751266e013866d0ea205dc0c1874706360ea61dc83a8932f14949c9936e8753549c56e420b804e03b402f84c3085a131410583a90a52158c9ae818901fa121c200967f0d0e327c2118a608753017c01384c3085a0ea445ec3d92d450ea602f80ed22d2082c01384c3085a13141d48401091a225621d87a98a7a1dcc27396a08753009c216874d02fe05dc3a3868715be328c07586292ae2327c1dc83a8887734841ed8d2c8417009c261842d1b1903b63a5805f004e03b410587ff07fa18b43148321068a10ec3ea87a890a7225464a47d58b4e492c006858a8f53131425085410f52056420d89cd0b151ea62a087d5192510ee31485410a7e556a105c0ed00be1284013866d0ea215040bb81830e8e14fc191820b0986131c1a289c91a06100470785a70b460e7c1a8c0592995082e19180ed00be128401385410a7e10b41058447090e006c20086291c1e168c24a8c91192613143ea420b804e03b4216805f094219b43a8854102ee060c3a3820b08760d4464a87a907e653cc3ea80eb19262b6432581091097168c34847d58a823254013866d0ea21d340bb81830e8e53cc36680eb116e2b6444e81bd0212158c3488c9709fe168c1dc87288f53150402f8027085a0d441058c95094219b43a8817703061d1c2008629288e062c36688bd0faa04ac427805901811d2e318834f08010d4602f820b0d0e10041a783508d0f009c31483f32ae21256b5a837506d239aa1a8c05f0876082c013853d0802125417f835126c23a0475e83770d0d0d4602f8401091a14f417f87730c260d4421d8375070639d46a187a928963a7224ac40106a2017c21d820b092a0dd41c18e751a861d2c3d4c557037e39f403884570066370a3a5c05f0802123429e83751a421dcc30985cb091e03b401385410ac61ccc3258e870e3e19049e18d07160e305caa88d08892b017c1058027092a4d84740449580be100421d820b004e14f41bb849526c23af4343cd5f08b6114c6ec8ed30066155c74e925902ca03ea24ad3611a5510ee02f84d50417009c2a0853f0dd613143738c910416)) (q (ReplayFast.packedGroup 6 0xee49334325804e10b40ee808707b60ee4a738e788643009c21687390ec21d743ac853d0a7e14ec190879324d2077463f8c99193a185c0434321829e007c32e865f0c9a150c34a8ce304c203dc71e8eb51cf2374c063845b086e1f1407940fd8dc6155407e4131adc2100207ec34509a9017e013853f00be03f41d483210ae6196c32e865902625b8c1a296d110de07e424d87ff0c5231fc6708dfb0d1e177c5b2413181fa017c2a0853f19b20edc01383210cba161c2c28131075203f402f853f064a18a41fb944719c2062c9218423083629dc63f806d018110ee0748be0864b14f4b34845f2906347a190c3a901fa017c29f843b06420c944dc84b51c1e5b241da858b0d6e22f43a544b58a7e03f402f8027137210ec1d485a70b46236c67081590846106c53b8c7f01520d141cf840100d601b44e44325875203f402f80270a7e0c942d385a3069e4df463f4325875210ec19080fd00be14f429f89b909690c8619283230642540225ace0f086a5b9438a858b076a1ffc0d089b50ee510ee07e805f2da104c607e805f0a8214fc0988cd8869f009c2d384b482630ea407e805f004e14fc21d939502620c9432e8491068a0d3c24389b918fe1a1c45e87fe8d0f009c31696290faa12d62d181dc88770ea407e805f004e14f429f843b032a06841fb83f52cd222f43b184f9091226e4583443b876a0ea407e80270a7e1d2c21d87630eca196c2008345096a330411a96d6896b0c8c013858b0b4e225221dc53d004e0ea421d874b076a0c8c25a89d10b1512d607e805f0a7e26e221dc65d09f2064c0cb94472cd10ea607e805f2d9d03f621d80fd09fe017c013866d0ea21d342a087470a86333c2948cd70752334c30b841b08461ca463d8a73119654b49f688b9158633521d4c43b00be150c1d4823514e50ea601386290a86017c21d8541199e45a457880fd0a5214f405b80912d360ea46899668875318a41d489d50d2110ee343841d096a1314261802701fa1a1c02f85410a7a31f4294842d08463204314843a896b497c0c5818d26da23d497492b90d0e03f427f805f15aa12d461b48f5883a1a1e07e805f004e150429e868724be4fb40c5818d031e29d447a85a70b4605640ee84e114ae1ee61a2951c8d0f017c2a084a1098613143438c7d19ba1ea45b14687898a130c25080fd09fe017c013866d0ea21d343a385290d0e320c64286cd116e227439647a98bc25aca343c027098610b407e8529098a017c29e841b0d0e1ea421dc3a90d2210ecb3447a9804e130c21685570a7a29e405483ff087610042748e9c8d0f009c21686871b1903f607e855d0986009c18dc42d2d2503f602f85410a86333c9ae805f01fa150c53940fd8ac606249cc805f26ba063c0c680270a7a150c21189b719a65a6c314967f075259a45f787fe80bf009c2a0854300be1ea418d810901fa2bec294968926ba27bc2118aff0c520ea43dc40fd81fa12e4013866d0ea205dc0c187472a4d1ee618d87a900be009c2a0853d0a861ee462a8985130614a48f48a59076a158c32c858b031a170c20047b98ea203f43a380270cda12e436688bf106205dc185431b8a860c6c02f87a90a8233cc8b48b0301fa1af4013869501d60a0c423431b804e03f435e899b0d22196432d87a900be19b43a8874d0e8e150c18d91690f721484546862915fe185c211872913de232c9f688b9158712843664a8da2d21d4429e87470a861dcc948818f1586497ca8484a1119622e4a8d4a7f87c60f74743431b804e03f435e899b0d2216043d4805f0a82150c18d842d107e2b9c0048035070e0f0486183fb14fe18a42118cee8637017c01380fd0d7a266c34886590cb614f418d862908761dca18dc5410a860c6a4cdc7a900be009c2a085430b4e168c46d899b22d233cc18dccef0c2e0c6a4cdc0270b46236c07e805f0a86266c5818aff0c2e3b742ee8aa49337009c2d188db0b4e017c2a187b9133633f23dcc0270cda1d340bf81770e8e265a3d4c0fd0d7a017c01385410a8614fc67687b90f522a3457e8ad7160327443484ad78cb619747c04a8d8a8614fc67c853d0a4a34a454686292cd20ea43484a8d8a8614fc67c96bf19e91ea602f85430a7e1ee467c854119da03f435e80270f52169c2d188db19ea2a340ac47a9804e1ee407e86bd0d2213fc29f854300be14f429d87a9107e00d45f98a81084633d4314864b2cd221c40d084008f53150429f854300be33b4013865d0cb60eb432c87b919f203f435e843b0f5218a467a8a8d8c2e133c04348d9907e400a423cddb07c635aa3dcc0270e7e183e423860f1da9082ea3a88ce81fb017c07e8e150a8214fc2a18ced004e236457e8a8d17d603bc3dc8cf91c3a4dd468a820a8f731c842a180fd0a7e017c0138e15151a2fac07788d915fa150467687b90d32196c32e8ad71f0218a467a86171c891ee601385430a7e169c2d187b919ea0ee47438ddb26ea05bc75f84531da92b5e29e865b0cba59a47c0816f1a292a362a1853f11b22bf4336874d02ee1d1c34582df19f215b662b856d119e20c4184420b8a8614fc4df89c10a8233b429e87112d0e082a46cc0eb029e150c29f89bf13821504676874d0a7a05fc0bb874711b233e438896870d1601e468a820b9b7a1b643b940fd80be009c336874d0a8205fc0bb87470a86082c07e92b90aba) (q (ReplayFast.packedGroup 6 0xc8629f805f0a8a0774105924718e6150465d860f0a5a331c27f8087004e19b43aa874d0e8e1604348869905be310c19083a50b9617e466186170e52227c32243258a8a14fc02f80270a8232ec307852d010e1a4434c82df1886150c65986af03ba082c9238c730eaa05dcb10839b1cde172c2fc88a519850c8602c85450a7e017c01385411976183c2968cc7195213fc336874d02ee060c3a3832107b61ca446587d30256119c09143218a8a14fc02f80270a8232ec307852d010e160434c81dd04fe3932105c5450a7e017c1059231245e08d4661420b894207742a2853f00be150465d860f0a5a331c27f85431966009c33687510e9a1d1c2638cc510da1ca446588b90d99077602f85450a8214fc65d860f0a5a021c2a18cb3004e10b441f800902b2131c34885810cb619741df83ac82b3021c41f8035004e4d24423815907c634bc0908d9882b33b340908d6281fb082c3954087804e169c04380270b4e29fa043cdab07b6361202fc0fd02b2009c07e8087064a0d3c190805f07f2210c29f879b18761e4c2d381dd0cda05dcb4984e124d6338c3504087864a03f41a780270b46169c02f83f910860c840ee853f1932100c1dc808718fd100e0ac80fd864a017c3ad83f92a1e210c19081dd01fa1d7429f8435080633042c583b50ffe02a475489ce8807017c07e8403004d0fe61fc8543064214fc4df89c103ba03f402f875d004e100c67a842308362a0464480a927f5100e3c9878d0d210fe619085430a7e017c01385a703ba0c94b49873919f2056466880870c2e0f6c67a8e790f26384a192c02700be1b8c19081dd01fa1d743ad860f0e721a440ac84e102631354267834502610c8607e805f004e1e543c783210aaa2c02190c32503ba017c3c787990f2a03f401385430d22169c2d181592d2614ac1908cd719fa0ee40434321804e5a4c270866d0e9a05fc0bb87470a860c84043861707b62bfc73a8e7908a253f2190c321004d0c960ee805f0f1e1e643ca80fd004e210c348842d069e0c946418c9f1946185c0438158864b009c07e805f0f1e1e540ee86910f32210c216879d2d260d3c01385a30cda1d340bb874709fe05641928c85096a30da1a8d59124d507760ee86bd01fa017c013866d0ea215040bb81830e8e150c29f835119da100c64883451086128436683f9117e1a44418830b0f22317a201c1dd080622fc41883510a8205dc29f845f0106317a22fc05f0a8214fc3cd8d01085208c45444403804e19b43a887470d9a0dfc365435183ba150c02f87990a820d44677879d18aa15b401384770b463b742ee8b6c86a3017c3cc854108060d4464984c310850d4602f878f03ba1af407e80270d22009c336875102ee060c3a385a70b460d3c1a880ec8807017c3ce878f03ba1af407e80270cda1d442a0817703061d1c20184a109861b3434888bf0b4e168c418845f1872532c02c80ec88bf05dc3a3830a8807017c3ce81dd01fa009c2a0884308be30e423b85a70ada100c63e456d804e19b43a881770e8e19045d3447780be1e3c0ee86bd01fa1a44013445f80be1e3c0ee86bd01fa117c01341dd80be07742a085430a7e33b43ca8cf083bb077402f87610eba1d6401385410a7a14fc68186e32cb649a43728c911cc20dfc72d41dd81fa017c01385410f2a1e3c0ee8843192a117e1a78690867b06fc2af41dd80be1e542a087991a0e130c20d8c9481fb017c3ae875b004e19b42a0865d01fa0cf43ca87990f3a0774250847702620d14429805f067a1e5401381dd0cda03f43ce84a108ee1e643ad875d0cba04c41a2854108be318420d8c3888ef1d442a081770e8e150c62a947719e1077602f833d0f3a1e5407e81dd08ed12d63968bff010511de2a1854119e231542a1854108ee12e46674477804e117e336875102ee1d1ca3b41dd80be0cf43c787990f2a03f4013865d0ae615ec3ae875b02620d1424d85fb0316157c27f845f085a077222fc0270cda1d443a685410e8e31f464a8c93192e12e43668ec9116e1904aca433d8a7e03f42a0805f0eb61d74013865d0a8633b40988345192215cc2c0841d08362a2468080a90f261ffc1e080092496135432481dc81fb009c32e805f0eb21d6c2a1853f01fa13e47c0819308be0cf424d8adf19a22bf42918eb908a211346eb93491cf90cf602f87590eba009c32e80fd09f2065419e840088bf017c3ac875d004e197407e84f903120654200855f067b5a4c0fcc387085903f602f80270e721d643a681770e8e150c29f80fd03f2117c19e86e3099d117e67c8cd10cda117a0fcc05f0aaa07e222fc79b0ad90cf62a1853f19ea33e4668865d0fd2185c1d484fc83f303f402f80270e7213fc32e875d02fe1d1c2a187990f3a14ac0fc83fb080202a419e845f18b22bfc91c8a8288bf009c2a184230c2e0ea4539433d867a2a1a0fcc05f004e1ce43cc879501fa19743ae875903f21ffc29580270cba19b43a6854102fe05dc0c187470a860c8423b83a908be2bfc25c87e288bf009c320845f09720f6c73c445f8cba15cc9a488711bb23b242288ebc8753021c7668ebf269211446ed43218d2a150c66b8cd30c2e09fc73140fd80be009c39c84ff0cba161c2c285730af61d743ac875b0e9a05dc098834503f21ffc1db842d01fa126c92183210f2a1e643ce85fb03ba0c946408c85186e) (ReplayFast.packedGroup 6 0x4f4c93b49018ae2160434c48f58402533245fcecb07c6365a45ec54b26b1227e9a9825e912b087c950486f90de11bc231911890df447c234911290db1df409b851326f1214e35a82a5054e093c15d4847a6ca04d49d947e389924ae23ecc74905811f560ff86d08f8b13fc44947a98ef2567a3c8c56f0af61a623c0c2ad0eab1ac437e475189c61102081c1e102051d3631894448e974e9459246878d0e40fc1ed900e8e8f0e549c3470f8d3e501c45a965c8d9b04a40d89384863f0c7c801424787c20f7c80640cb8196091a343c3dd07c6479a254c3dd07c6478a24ac1b12ca911de1ed8434842f07740de925f0eb6085c24a86870ec24ae42a384a902360b9c23b44a9aa1e126c24e804d0952036cab0813a84af0b6412b46a1a1a245ec131908e8d0f4e1c41f838b0ae6537a32cd195234e116c83d46458c8a47641ee90328c8b0f8c1ed9006892b191424a838b037a4ae40eb82fb2c49191624a8217037a497c3ae93ff03ba075cb58822b0c8a0eec32c9003107e169c1cb856f0ae62f9422086870d421c3c3a386cd079647f23a3c3cb23e91c3e1e591fe8d9b1b1c2278ce70d97102465646a1a07640fc8158fe11fa61b1c227868f83fa2da2343c3e30792406480f9023089e1b1c3208ce68cb306f492f875d2d6207740eb93ff092a19141dd860e8c8b15c42a089d28c1f578481983cb23f1161625c84af19ad15b62538cfe8a8315e42b885fc8a5b15fc2bb85fc895302f40d24495837a497c3ae81dd270e400c24a8579280a0f0224ad38720065114b58940507790936935923c842f06f401a800b0012497c3ae92b903ba085c12683ff0782160422382e724d611de1589624849b0774004824c842f06f40368009000e497c3ae81dd042e5ac4126c3bd04990bee17382ba849b00d4801421786aa0d641ff85790781079e83994672991071e35882a282a7093414f40c38b4a16ec1c48600808b0bec69d8d21039237a423b826105ce0ba47128d831d0a368c015860b266a4b0c3f687f5042e200c4058211092a3a2c0228e4b04fa37040638d770512079c0f087ad1202248c49b8153060a1c94a9b4045892a3a2c6f48d8308ee098474293350fda166c712860b0056368c69d81c905fa0bfc719925b04ee030c7398dc1063a194422e81c70089125623b827f1c9511dea068e4a8187030c17e82ff24b6095c13b8e730192370222fc2fd05fe09cc12b443587ba0f6481c44038dce4d821fcc3f92156476422d920287f35464233845123a10ee625e8427105622e443287d308561e04241810d2cba12a49aa93d70b2200fc92843ad83924a321d4c54b0a9a0e240a4434f801e5a92192c42b16b10c8637384d4863711eca134301819211743288438841716541008d19267651520bfc1bd0ac905dea3380b32cf104e628686050fb204e20acc6af092d021e43b886280bf3bb478082651dcd009e2a2802700be15040ac80870a8632c42618c710942131465f87a916ad05262dd8352804f082c1808087004e05240de810902821a5414181708293082c0438159004e05243c787110ac6062427c96930cba169c41f842d0016130c97841498416021c0ac805f004e19b43a6854502fe05dc3a3854302920c6a180c159010e017c26296b88417021c294852b010e056401385430e8e05dc0bf85450e9a19b402f8149085a5a620a4c4c3029103b60c185a70abe15740c48795287203b20acc1592d3107762958f7483071e3c294855c8293329465c899715c903b627c87590ab9021e02f802703ba021c2a2853f19522ba4336874d02fe05dc3a380eb02921ba44cb8cc70d1601e46de408781da150c29f854500be32cc0c184c70d5e077457480270cda1d340bf81770e8e32a4043964d0601021e2a2853f00be32a407685431966060c357820b069607745748087135e26b4013866d0e9a14f40bf81770e8e162c07583211a2a37644cb8cc70e1e330c3208dda864332a4574866d00f21a2c180c997198d060e29f854500be077457480270293151429f8ca9198a19b43a8817703061d1c1a7414582920512076c20b0a7e151402f8c730642491c043802701da1b9c99140ed80be082c190853f0a8a31cc07692a90af632a42a18cb3248e123404385411976009c18086910e225b52180c05f064214fc2a28c73248e009c3758300864310b4013420b810e151429f805f041631ccb1f820b09aa14fc02f8545041631cc0ee8ae9010e009c3738ca9092a03aca0d924b006e371c1b58d32841714fc02f854503ba2ba4043802704160c842a2853f19522ba4336875102ee060c3a38325198a0d3e07584b929e50c9629f85450a8632cc574964b022a32a407583251b7a1ba44e94325806e03ea190c5430a7e1514659866d0ea205dc0c187470641082e29f805f0a8a077457485431966009c336875102ee060c3a3820b064312842638ca92a4e3312105c08700be15142a0853f197626bc4d681dd15d20e6c1058715073a01642a18cb30b96009c19086af198a56ac93243218a8a14fc2e58ae90a8632cc29e849d0316066c0ce8ca901d6356c66286e924d2545c6de420b8a8a14fc2e585f1198a5ba465441dd8a8614fc2a2805f19660774105924718e60c842bd834b06490c86190820b03ba151429f805f0a8232ec6548087135e26b401387150b1619741d6886d0751)))) (q (q (ReplayFast.packedGroup 6 0xb4cad7893c8e57253c481805f119d187602f893f0582240c0d582db127a59846d044db8582375c48142c1846e136c4a482c109fe4e4226dc2c105da23144a742c185b224f417682e7129e24e4384805f127e1df43e88829113a1cac3964237846e240c17684da846f136c174893901d2017c49f81ab12961e1c1858827103a20bc3f084db05b624f409a93290c3a0b0438082370a3a252230ec05f127e24e40d5894b0f0e0c2c41787e109b607440e79329047a13fc49d861d12921e3c11b8763054e04140c585610942544a30ec1d1039e29fc4a2805f127e06ac4a58787061620ac3e98d2c846f017c49f81ab12961e1c185882f0fc24ca427f84db046e1e3c3a044db80be253c26d89030c3a233e49c88cf128e367c17748cf80be24fc09b85131a4118764a784db12060b4c49e805f127e06ac184882f0fc204d430e44db89b6253a462c51712851cae33c894289b70b6449e870900be24fc4a587870c2e250c0d8830910522274290872e846f252c11b894f0cda017c49f8787118a240c16c893d0c2e1c2439584db119d231611b894f0cda017c49f894d128e2504462494d80be24fc4a58237129e19b43c38d9f127a1c246ec8d2a9283233c41888b09233161c2bb8698918b144c68e47d180be4f1c49f423780be24fc4a5823705da240c0d582db05d21cfc39d893d12721f444a49365105e1f846ad89428fa3017c49f81ab0ac22464250866d00be24fc00981cf001a57144a686eb09921b9c03a95dc846f252c11b894903a20624b33893d00be24fc4a187d12662240a3e8c1b90856239211bc05f037e08e202fc2371be60b3c49e8135034e017c3ed861da6de250a02fc7d100be24ec085823111ca24646fd80e91bd5017e18681d1039e29fc4a28d1305420a7c34e87690336017c11bc2e5129d017e4a684af021a37a4167893d0b0e074400d80130aee073c00687210e121ddc11b894b0c3a1cac30a82dd05c608c449c869301f201bc48c852d21ca57a4840805f212e3e7230ec543059e24f417a88cb118a219444484830c3a0ce44a042379bd208dc4728919035e018ca654dfb835e018c0914de99bd237ce1718902928310044a04de99bd2253c6f982e1127137ce0a7801b001a098407480f9061a1f660e8906b04ca4112146c7d9051937a60a78de9128619b40e886791afa24e415782849bd70b7449c4de9929a19cc4a14ddb834e4d6c9934d9f8296367a6ecc5251285375e29189428c5f18bc1134dd39ad61bec35882b084a7094c1664dcf8c6a55a26e5c1af26e202ea1d8d65d0762120a696c4ab1a59371e36b86e30ee52036990880c9b8716cc2ca81fd0bd137065f0842b145124c64988617126933be3b4875d0de923068e588c119da33ba6d2ced706e636926dec31f0e2e1c6cb404db18b6a0eb26d5c265282936961c083671ec9368e28685250a3234126cfc1d10e3a0b326ccc1ab035223b26cbc4fd09ee1c4429d4d8d9086236a6c4cb6515462cdca718b6a9b0b06c41824d838362594c6ca4d7786e2463a6b5c7932899358e7ab83631ebd357e1b2837d2341356e28c952e9aaf4f642664d538d620a92443c77b0aa51c0e3828703110d35362188481890205e49894d49a5564c548e483d7201d13d627a81891a871d642b14d338f0652d2697d04320ce09948344d2d821a3652695cd4d116134a62ee965c9a4f1e542b04821a9ee2082692c4512399112e22590849a434e9c29793c6939300ac4e44d1f8d621be268ec7070efa1cb268dd3b127e934560cc87729a271ac41504d09a79e342468991c29a130f3c6844d1387ae401a684c3e92035340e8a681fb222933de10081ff218133ce39f869899e31d8c3ac86f883d716d40f54cefa15a116c9024ced8942584266ec29903ed0c8eaf282011fbd0c7e191831e999f1dfc2ee9682999b02449af4cc5a3ba3db41b891bc998318a41fd424b8496071a65fc4a1260d32e635882a1267254d265bc665088132c633984b92a7932be2fc84c70ba932b6b1a8170994f439ca4f44ed8ee613b44e84ca384960aea64ac1470119323e281851d0a2a2bca643c51b0a2a2daa206c40d17f11a8686886a098c306fc0eb4c5f87b20f8480345898b421622502c4230812281262ac65d0d31311e856904d04ca41c2620caf7189e3384a718ce898731e2c37e4c2f90de413260cd2550499305e25486c70d0d30565ad841516fd28ce353810d24fa28ca5ffca7f01ba49aa5f7c79525d12fa62598cf4975b04545a44bab8cba111a5d3c7690eba1bf22ccd5d90b3243c42c790ee8b1300c42c4478197f2108451844b18f2e1e02251c4b109462dca5cec6af0d760ada230d08f08c242225bbcb772156119485b4b7788ce11c490e4b6d82de04025acc3e31fb526c620589b0895312a481d84a907b6402a5abc6b1054d2d26357849a964b422c23491e4960f138429b4b038816310a580c40b16b12bf605480a3077d285e5ce8a1695f7235c93b4ae7895e043493e848295bf54b40374ac38c525602000c33100020cba546c795098a4fb253fc6bb29dd1a8635090f294eb1384ac84a598e360b32126c24d25ed275630984e707812746b378446939f139cb1849c98ca250524e0c5a70d3126d63d18184935f19744cdc4e1088d265e1309504930b02742a2882b105e1f4c3e08187024624de0a880ba9247) (q (ReplayFast.packedGroup 6 0x8d402f82e703c20be40e881cf03ca258448488ed12e2262c53f8d990136018c4c185430f65079602f81e1036e01cc11a82e705f207440e7894d036220bc0f2896b11f625dc48a8a7f013604d44a189c483cb06dc039823505ce253441588b90efa07440e781e514fe085c10a8910842f1df4aaa89b7042b0434257869f0a7d07960db805f05ce0784483955512c501ce03981b700be084c17482e705ba0b4c11c821500be07940f0821704fe07440e782b914fe0ec426f89d9138e276c2ee8615836212bcabb44df8a5a009c0e781d114fe0ec43be83071056209c3e988b909be1a743a482a7020a471402c86150d3e24444ba81b10d82048c361903d02aa58ca30ac81d00be0be44bb8915036204d44a592c489bf1df426f89c313ae0434257853f8faa2f4a26fc05f0c3e501c4bb8d2912e50ec602f8989131a25bc4c589830c3e1dfc2ee85430e1d085e02f81c50d7a54b426d896711ba25844b6890712be25a429f92270f12147ca7187090c3e12ac413893f2c66211ca03860b0c2a193c354421580be084c0db82dd047207842bb857f042a17f44a084db12ce107c4b4421580be084c0db82dd04720b4c17382e900e609840f082152a5a136c70c4215804e073c85e805f03c20be40e8821711ba25844b6890712be25a44b593650f0e06ac09a861f0bba45bc7fd915f21c2209c03f82150056501c3d781078caa041a10bc05f042607440e7857f14fe0a7ca9a81050d3a1d6c1d884df042e52bc2ee898889bf38944c54217a3d6263448489890ef2069c8f588c31305074e7488f2c80e715dc2bf80730bfe58640e94073836e15dc2bf807303a6180410b84db83a2073c1558d12842f06dc02f81e105d20b9c16e82d312da241c4b0895f116204d441787e1041b37cc4b140738026003411a807283a7073c79e83e3118906de02f821303a2004c2bb81cf0afe00340e9830d041a29fc0db82170472136c3cc82bb0ef604140c584df06b2497c25086f3118a492c71c897b11de02e47124217836e08340e9830d05761deca969619238906de0e781d1041a29fc0e9830d036e260c10b82bb128a240c3bd810d0316064c4c3823513121e148e2805902561f4c43f855309fe23c446c8908842f074c18681b700be084c11c898711da0aec3c9894f084e236c2fc897a836f073c0e8820d14fe074c1868693042e23e447488f7244e1e24415882f0fa6220415d877b021a12ac6969513036e038447084ff1d8d085e186805f042608e410b8427082a073c0e88a7f05761dec0829355095626544d587d18c5224e210bc1cf03a229fc4df8063021a085c7124693841a074c18682bb0ef61a4c08291c500b23892349c1d3061a2514182882b0fa6083415d877b020a073c0e88a7f238a0164091869312b203bc4dc4693895612cc4db4217894e26e2106d4a503a7074c02f81e1041a23ac4a8858703a2006c0098577001a01bc0318f4b1e4209941318f631a823c2a106c1d300be07841188961046a25a43c381cf0fa242f4aee80bf12760834006801300ea25442c381d1003615dc56f84c312d6497c10b85dd0f1e03e4349881a927725940868bd3094238b425781d712d51f4611a89691282083620f896683a7017c0f2821303a2004c0e7857f001a29fc689829f2a6a3874082875b041a08d4118852d217a577403a835d0762251c712895311be262c4c181d313110ec625093ed127508360e78013001a01bcafb800d002601bc1f187d083a717743bf915f22de3fec87083b1041a01fc0e94e33818e194ca3d4e1d80be084c0e881cf0afe3872716c9650956259a713d0b91e663c72712c1b12c1925d64e394d31305251e4b9896f021a52bc5e989470f1225d270ec29f2a6a064c3b182cc9c3729fc15c4e1992c625b44b393bf12c134560fe930a96af3f640fe8ffa832f065c68a477b83a2073c5ab41ad835a1dea70bc77d280538568988f349c271e0cab642538286094a125c2ab0495383614193448ea319943a848718b4a21c20a9c11302a5382e262953a88bf034422f40af863e084c02f80ae9c1312dca7a477b8ef64e22083c1cd020d3806b0795a69be7069c9b741618362058217bc54305ed1ed629196048c0b08043da43ad88d2482a120c1ab0c0908fe3c192e683ab187cb0b41d383aa074c120823f075937ae8bc83e31fd137a605487fe9bb307440e7810b021a247453f892a8f6712bc08687b29baf018c05d4d5b84660ae2695d435200525c64b781351211253e4c388ed082a25f2145c827101220bc17c809b036a228c1458186929b1df4b1d88b111c1252e10a87ae92930a9c48e494792e254b44bb4945836206cc4c34941846a15dc2bf89409287150c9d049418bfa54b42ff493f8356499a49eca7f099d24ee0e881cf14fe344c70c49398f264d2a481c9870956260a478c519130123960fe90e291b3006c0068e9e846f29fc268405f846e017a467c79924be128446788f112fa06d420e898f29e2137c4d589a92caa26ca467c79924be1284205840511da23bca7884df11ee23cc24a88fa918b073c191c3232bce3b9a3e8c1cf0e5b3f647e181fb1ddd1cae3ca85628c3b066c11344db802600340374237846e160c00c83bf0aee003446c42c18812108c4784237816618d4b20405f846e08d426d805f127e0b0448188e5012218744a7877d0e56) (ReplayFast.packedGroup 6 0x38fa477cec304d237d2476c8eb1bbe36d41328dba91d735bc72482631c09238e2c885951c09237e32886531cee3c2471b43c791be0f7c1e38eb091bf3c3c46f8e8907d6361a46fc3e507ce36b2467c331065e001c2b78356919b14a49ae48cb919a209446588651a9921b6abf826920e91f667dc82691fa50f562a783d48d671df42938161812205822c1c68d0d0a079208ac4b3097a2e92080d46720e5015602a81010bf212ac87f4101895631ba02accb318e617e4b09401b8d66045424c401980ba006448d82e705d20b7416988ff126a248448f88b1026a20bc3f08df31251006602e801b00aa00642c1810111c610844979391037a14ac1e088df0ac9150e7e18fff04ca3f9a080c05d0036040411988ed11c623fc0da8305105e150c48f8d9f05b624b443689348a871f840da805f0136017447f826105f207440e782bd026a0bbc3ec891d14fe24ac2a18187020a0a9c98784ff259224a23ecc13503a208f4048940107be3fba2f4c26920d5161e35786f88037017c1098e2f003515de68c87ed0fde1fe43d38fbf050e17a22a2c10d252d006e00d81d10a8a433c8718fc304ce1f642bb83e92666436a2a2c26522e20f8c7f3401b8202017c10981d122e6439413190810472098400d800d05c603e21e2c4af29f50406080823300ba09842c385770d2e015408088e3124218a42bf8793078a1df43c48935125e1cfcb24855d0806192a1e2c79304c22484314866d0a9a58ec4158813078a24d439a82ed05b65a1447f891f125224740788e10878b1c8448c42c1a14e48b4844428b8a26230a080c10100be084c475410184c2246202ac545051601544778101081610744c741018b0600641df82610b0e074400d8577001a102c4be92b9099220fc47c80ff0d2e26cc3508677078a074484d917f04c6441a02ac545058226c402a8545060623bc0de88ce80ab1514080841500a90406444854511e2040414548f9881626a2080c055020223ce02e89288203104402f81b50606098417c81d10036073c006810100ba24943fe8dd9060a24ac4c28a7f098602e415883d291df102c21089ac851723bc17482e711e60a2c2a248f78352149c66648f38a8a0b74205895491e3017447f48eb85ca08e22f4d42b0bd1222602e892e8a8b0174471428b85a6017c17c81d1039e017447688eb123e23fc49381b50efa253409a87090a8a188c4178827247e2224082869d05162522477c05d123521b6048886c91db017449048eb80ba24d202ac05d124d014602a80508e9b17dc2f881e487ff430c1ff874d2afa1d741c793ec8e9b02a486183ff0e9a0ff2474c4df02e1238609d817091bf1e6469588da91bb4c1c59c48d98bf2374a462c0b10039230e09b9313279622c245bd46724aa59e2454c41729551ace24b90730d66096a3f2c7e5068110e6064843890ff3e441bb91d885930b24177485d924659e4a6448478ed21d7437b47fd81de129c08694d706091f5601b941c83d71ff40f547bb8b7e591238ac6cf08ea217445b431f863e1c523d9c31f1151051618f814482770c7c09d47a1863e5942386c31f0e191c9618f962a8e1f0c7cb2f46c3863e5a1a360c31f2c591aa618f96808cfb0c7ca684655863e383a2c5c31f27c114fe18f92e089bf0c7c9c644db863e4c7a1d8c31f257d0a3618f92a484870c7c920420d863e490a00ec31f0039079618f858a838b20ac4138817103a0a320dbcfc11fa901760f2820d050e017413f94a480bb083414381e5061a017415c4073805a1a4a02ec20d050e079403983b100ba5294186805f05d206dc0e28917121e042c0d893bf060a244c415881727d60a3c488874f151a3a8c47041c580be06ac182882b102e4fac08580eb051e26dc3a78ea311e608d454689bb083e26e20dbc90901d6260202ec3b10d7a08340f2830d00e607440e281cf09b6137c13e906320ca410482c8fa320ae4cd42cb8653005606dc03f87ed0fe6200c455942f0cfa0fac12187250a7e237c48487a1021601746ed453f841a0c1c415882f0fa61f849948095021637ea26fc4db0036073c006810112a6241483190411f46415c0d59335060a1fb441788030fc250bc1f5932889b7006c0068261020219521d8c1e5041a0a1c17394a4841b0ec40f2807303a2073c10694a514fe1dec082818b09be4314895864f20c6098c4ab84db0a7d1a4e3298daa89bf073c0f280730762083400d800d07c6137c07f8fa289bf01cc0e781d11fae3ef41d881e5041a52943bd818b020a29fc070826309be136c4ab465583a2073ca5e90408c9f006c00680fe89b701cc0f2830d12a6073c37486e50dd6136c7128cf72299136e255925f12b1083613084db04fa09fc29f820d09bd0ec60f280730762098413e827f0a7e0f8c26fc1d1039e3ef47eb8fa309be3f8a29fc1d1039e4314895906322b6137e06388070ca62eda1d8c85503c9085e08684af1c4908563c6864a841b254417482e712da241c10682350c2e25a2106c09111d506de3dd87bd10061fd40db41e580e6073c7ec83e3226506dea17823d266901ce0db82d300e608d402f81e1036e079402f82f903a2073c17482e705ba25b44bc891711fa4b744c68a7f026a026c18289c7128620ba0f2c073046601cc11a81b700be078417381e509b62584483895f129a04d441787e109b608320f2c1b700e6))) (q (ReplayFast.packedGroup 6 0x151c2a5819998fe12ac63d40818346067c3af85470a9606440cc876b1a7e02041ae94851cb24b5c1b786fd0292394a040c191033e02040d18199062e52144848e58862f06440cf80811a7e379c00281a30a9606642a489091cb20d94727831711fa399c97d86bd06390c5e0708d69062e52a21b2c005072611246b48e531b020cfe05c86048103379c69f81a3033e151c2a58191033236fc0408e59099e36fc43d8e57004a001435e833f0dce245444d8e671ca6393c328836524d90cfe6dc8d80810321ec72b8de70ebe151c2a5876b094243ec37e833f1c9e113404083c7800a04f219fcf0f1caa0f24732431dab6a193432884411cad0c5e00a88a71a7e159c2e585470a960df40ff8907063a133c35e92e3112e20ec18b845b1cad0c760d1819f0322066472c431ba6360a9a040c35d02920202088c95d045a4c6a064c57b0d2d020649d88eb1d2900be2a585491a7a21646aa400584c20f1c0409345005e250c2c98917063a00147028db506361af43798d6911c60cfc2b380c908ba345c4888369086e04446f644378a9a3c3c63683ef1be10cfe35e845d034606442a6833f1bda0e547878d731a6e03043e48df0867f0d742b380c908ba345c4888111822220d441c883710a222ac3d38439086e19ec2f1847d0ef21c1c1e3853d0c7e1904447431ba5f600ba002c005005e09a425088f125f5001601785470a9613344a18005005e3c3c7598db3063a245c0d181910a9a0e5418d80c123ed0cae2a3854b0de60e4c2654005805e164c2a3854b11f6250c476859304c235a419581fd294e0012195c943109235a418e865726120d8c2c4431d805e195c4a1859304c2152c2a6831d067e4bdc48a8d8b000a35a46b6831b0ace09a4224884926120c5c41a88370ff21e9c7df9465061a0a1ca15431d9286245c18e802f0a96153470289111bde16bc6da89151b1611746b48d3711c60cac41a83171bda505c1c3856f29150cae2b381c9122500be2518819101a00bc195409f824236d2017c80d005e206425186571286151c2a5876b0a9a0c6c04f833f25ee05241d488c121f635ac605812112490cfe4a18dc904d23a8204fc09f10310cae1958db4805f250c13083c7010200bc9a28916805f20641b38819005e027a18dc9431ace09a469a409f92861d7c2a3854b0ed61bd487d402f84c20f1c0409345108a206448d865709461eac23d89430b2623b401783ef067e00ec01f831a805f164c2a4854d005e09a46db8dcd11de027a017c9430a9215340178eb311df003c1de484992863a341348dc48637027c48e402f9286164c0178e491ace388c18d809f1ad1211613083c701024d1440c87ab0946250c47688451bbe04846b348458b260984134859f1a6a2114a538db6908b009442487f703f607623d5c8190cae250c13083c7010238144888df508f6113c47788450f5610dc06493451b6923be40c84a31a6e0dbc32b8df5005e37942c982611236529c6f048eb86ba24b46b481491a960dec7364819878e02042a38549129a252c6ea44a3805e09841e380810946206471f8dd501a205bc4a0481991de128c4a185930a9a203447689171bbe36d46b6844f101e20646e48db7008616d44a88dc511d600c499e93e492a350446b648ef84c20f1c0409345094637544a1854d122e35b423d880f1b91128e32b89430a9a23bc4a684a3101e254423d8ea104d237ba4a8c9430cae23bc22885470a9615346528cd111d631ec2098cd3129f17e487d48eb8a96151c25d8cd0894725344a1875f0ed61bd447584a2929b250c76882691bed23ae3af89430ed61bd4475859304c225344c88004929b1d7c4a1876b0dea35a40fe89430cae23bc702845d250637da4a1c3c71ab924b61ae83791259241e0908d6c9033012c04f4657885e229c43d89168b27164c3b5875f033e195c37c8199034606444a48e588caf164c7338de704d236fc32b889b1032393a41ec0d116d9195e2c9876b0ebe1bdc2a581a3033e151c0c8819921f6133c72c4593805e38c413083c70102067c3b585490a9a197c2c993af03be0a9412d80170e7e3a6c2b885a70786393c73283cf1ca9164e0178e310b46197c13083c719e602020e6cdb91ae500be4a6802f04c6379a017c94d04c6038411d81cd078e02044838d6911da520c45393af107a37d432b8451128600bc195c1211a6d00be6f788a71bea114418e85670a961534a4e881f1bda0d740178593065620d4489c7eb1226380a4a1c36d1285241e070823b078e241c040494d84760f1c040880d1b7e35b4483cf9911d91f2605c87c8901b0f1c04082612689128e2a3854b120e20342518b80929705bc29949498a8e152c87d4947a66e07da4a2c5bb06b5250e23d891b28c2507a49dc93b1ab20d9473d4941806603e249fc2cd05dd24ee1b783611a8924e62de85fe8293152c2a68148925b4b7c2a5854d1cf639b41c2881f1a89249e374807a924b36dc0fd8d34923b356469c8d55123711ec94449198056505248bc5490a9623b442c88ef1ba124562a5854d071a0522340c59f04ca1a02488c6510ca624446fa49138c16378a488cf091bc9243e4fc89f10a0a27ca484c1211a7d241e2a3854b101a2da2482c1df294207fc69b4903805a574247ec6e725f523ee37984ce8a8b06c42a248f98de60aea478cdbf1ada1bcc6ea483d907a) (q (ReplayFast.packedGroup 6 0x263600283589317014c0f84989837205c24c3c7370e2258c41e649858ec60b1c15349498e6e25224c1d4db088125f635a83a892d34394867826720890df64b495ed06fa55624b9c973073d25ee15282a712f309c415d497799de2e9c2c182b0922f438c48b907e92eb3e448ec837d243125ce1d284c72b0125c63c5857492df0aac14b879f037e06924b6c4a12ae525ae23e81f692d3400480583711de1259e14c83a892cb070c15c82970349006e947801a92af12cc4ab446d88da1eea4b0c7bb08e24c4245ec8bd0d6e0792428cc4710a2435488c495f90360dd4350495988e240d24a9c953189612ac6264957894e2a024aac34b0b91254e25984a718ad254638d81e488b7116c238902c929b132c978494b9f563eec22c8fb092931cf41d443d387a63bba4a1cff70d8e3fea1e8c3d121310f3e7d58fb9079e3eba4a0c16d0aae070a49dc46708d2118c8f046b98ebe0d5a35ac6b90d6a0792492c41f124924b630983a8924b1084a28491d8bae3dda48dd2490df5245e1319170922b2ddc8ec49138db21b941d449119e5244541be90ea92130e141b68ef2823b005c08e469b8a7a1a6a3f8c6df0de20ea21b1c7f123823dc41b18f7a920f40c4aae9006851b172414646f78d621bda482c5c519b923f66cb853291f723ec791838321dd23ee1ba83771e5923c66e08be291df0dc497748ed823a0692475c8530571123e2478354807b00f42d98eda827704ec0d248e98b4e3152471c8e301d603bc4f048e3945203a44f648df91be3f4c2c78fd091bf16542cd903a8bf73a0c12c81130bf5232604581a48bf7354c15285b90bf522be2cd859f216d229e10684989093568c51747d98fb240fa206c849114e103c20648a790922f6c2128bd889e713cc44b489f8c8e551a44bc613078513c62788196911f5874185483b83c220ea43dc31f09f5215e17e8dbd07512146623826904c64612424cbd11792104c5e748458996007241dc2072042489a41cc4b301de1e24aa448378f1e14a42b048358a4a0d9a40cc0af044d014e029804f0349037606e866924252036133927a8ff7005c07f47f9893a592c9b147c98066159a3ddc7bb0f92429423590848f93114c22a908e8f77569485847ab89722eea3bcc5dd0d9d05d60d581748ee709a4ad6476f877e0ef430984f880a31abc26386fc800b0014028476b800a4e2a3afc0050f751bfe00288e88ddb00146e346c5800a59ca276c00509d91a5e00289d08cff00149bf467b800a1bb2330c005113d195e00295a88ca30014b36463f800a38a22f1c0052cdd16be00296688b270014ab54575800a5a122b3c00524b915360028e408a9700148374549800a4b422a3c0050ff514f6002935289bf001492944d9800a4eda265c00527a1128e00284de88ff001494f4225800a089223ec00525e9112600288c88873001495d43b1800a0ec221bc00524d10f560029294878f001492c43a9800a1dca0d2c00503490d9e3bb950686cb06acb799328848306acb30824086570cac5b284ab16c10cae25995fa863b1c3c37c41518f2a13142ba40f3818a054407942eb8af619845f282a6800b00141ee83db1b59067e2598bea82930bac29840058292067c00294110ebe250c3b5831d0dea1dbc3258d690a8e153419586411dc61b1c1ea9156865705240cf800528221d7c4a1876b063a1bd43b7864b0a8e152ca594149833e052418ec7470009068e11a9230833f361c1f18e88832308d451240818af615cc2ff40158b6a1faa002c76f03461d7c0c8854d010200540cf8d371ae600146f6832b08923c3c6b48def1be2380c060864b0d8900160cf8d731a6e00540408005063a1af437986eb1ad236e4702837d122211c4ae7431da5f600520cfc365004a00540408005033e35a42b3820125f60c74a42436586ca35147878d4f079235921b2cd3107d2359218ec35d0d7a4d420cfc6f325f5005600a81499b360f8c767402f8fde1e9c73f401581020054017814906fe35a2017c02f1ace252469b86bd0dd235a49d78dc3033e2262017cd370a8e152c18e8d3508d200b47e383650ca6194401743659a6e0014a0a414986ba052218ecd370b3e001443d8d550ca2113c922867f115e067e3fb8d37000a34c499a8d64829305241b38d4a802b02040cf80151291073623d86fe81c70c3415c409f8ae617f200ac01501c6027c3298651039a04842a585492921073643d82731c75038e00a8381063a04840e682811c0a038c21b431d802a0c7414083a901c73c3c071431d824207366b686e91bbd027e35e875f0ed619b437a81cd013e113c2348f0f06ca37341e48ddc813f0c74a24809e863b1af40028025282907363368381000a0ea4ae78ded004a167c21c40158d7a0e0400280150dd20734012831d075210dc2cf83c711be10e633f88af0fee076c0fd937308fd10de002813d1d190ea626c83a91d1a377c226887b1d850ea626c8465089e515c6e2431d800a068c0c8854d07520c747508f0f1d6636cc06083ef0172289a18ec31d000a151c2a594ba863b113c2348f0f063a0d9643d8856863b151c2a5854d1b9237341f784b3094e32ca0e6c381000a381448881211b6a21ec6fa844f2b9e51246f640158d7a0e04002875f0ed635a437a8567002a241418e812103990c760129350833f0e040cf85470a960c5e25995c0833f) (ReplayFast.packedGroup 6 0x20ec4b14d178d62345a73ac31f09f139ce3b687610de9306660c946692630bfc06a93a2835b24c40d64e6f84ba4b9431f4e6d9532343420a8cca9b3f24145f29609259a0ea206ac0d51b3d39ae935838f27b125564aa8e678d2e399618f83a892c3189c2e447bba36e09948b7446d92c21eec237846c9cc71e543c786948eab1e543aa4e6185760ac43ca8e5b8d621bd272cd0c92199395e162816705dd35be6b7885087a341f4870826322dd0f3e1e783d107ae0fa48414be997d2535272acbf909562fb20a3c2a7028e3a0a729c92d077539465e58bcf17a24d0455c4e4f8e6a1a62690d0950b02266a278c4f11b0d311e63f8c7b0956384212cc1371a41036606c80d5188e0962726c2d11c9a2c642ee8bd09c9b1784b214e4b925a0f02308c6110c2610e42a049af979603a456a43c3935e138400b8901078539262108ce09c8b1a6497285ae925b18444964e41ab02244a71fcb4516ce10945b24e3d97562d226f6d5691bd9225e44b8ec10ae938ee07481289c6f1954b584e3597c24c1c5e04e318c22184c3f84e2d89c2110a5edcbdb084610245134bdb9462102c5ed49cb9396108420f8a0c9c5352c4b458a27082628ba711cdc30b2a000a70ecbf9080e2f6a70ccbe1084a2f8a708cc37168e31ea707cbd717c2104c5f14e0592e20ac2701c7351ba937de2ba896a833f129c0cf4df59cbe1e5437d8dd50aea0ac26f8c3e307924072328d36b0ca1304e60981871bde30c409a8b0a9bdf101caf14ddb80624cb43498dee806300c46ed4def9fae0f8c8954b5b883610145ad497d85fe25f26f6c8330751379e35784e1092d3796ab483bf077a1c644894de3a5e223026f0d5691bbf27541d4458b8d62162a5f4c4a717d137768eb90a908e2486a28cc5190a2e2b826edc02b005a3eaa6eac7630eb21bd24ecc7690eca19ac32a40c78ca6031c03f860b13b12ed65da880c813f15ec04f4af195ea12ac5784dd3948e4c1c53b4c158856105c61248a995d627d420a8b0a864b52b460a94ad11520c926e8c655080137361e28b709b93062c4bd4dc799ce313c1e28cd29b7b002c97e48578f26215a465c50b119532c63bb8cb095f706c46de466986e22bea079c02901e50bae33482ea8e1b1e843864d6d8cce35b2456c65f115923363c788cc86bf0e441af4dc589c215c41e080170ae6111a23ec1df08f937062e283a89b7f06c494b4dbd894a5952699c4b91a6536ee35d94a28b1754942c54dada4aa519a481c5b3120536666cc8521161924ee9e48d9915e902d605a81a488c336b449d84609b5b47548ed846f210d1136226907708a2464a62acdad18a91136226846720f136e69cd8d169b6f04d49d34c6598ca14846264db593560bba236c45708da474a6d6c3d91b59093602b92ed049936ce00792a08b432e0c2d092669b6319a4a6788d6896b1ddc25a4dad87c23fca6d5c5e30935367e06c81a49b372d4c2038b6498ab31548cb4d998a46149c6724d9797062d9459d953f155103f63be80fc89d713ac29b4d8b841a126a4b0d31112c24c943dd4d8789961a5a6c0c6af187122f645e83a89ae71c9421c4d6f9ce20d843504d6d858e09626b5c08b077935a602992a09acf17d40f24d65858e09c431f4d0389c614c23d5c5af26f504ee0d387aa81ef06e405e806b00da04ea07ac0f501ee007267bcf3919ee340a1b4c3691ef9357608681b3263a03ac3a2927e9ab31e0c18348b3823a22ca6aac6250c4e25da472c8e52265353e95a8f549a9b43748d582011eb5352e2b7883e908f186493a45838c4a189c2c188469a8b077c0f9847d9a7611f269eced91a7934fea3385bb2a1a0d624c6c75f131934f6a3393f106a534e627385308203040453f4d37840207ec8a247fd83621ff269ac08b0039262607f898884ab164401e425184a209541584d31837e0302696d3e7154534ae0c9808d048534a60fe8fdc9a4726ac29a4d1785fe090c00e81a501b20a9a680c145289533ce28f8ad4999b3d748d7820121bd30466668c1099bb07a44c44c11968e30422f2c5e510f133360858e24878f0f1c07d48ed88fe23b2659c5190a2e2aba652c51d0a2a2a8a24acb8916822dac24a8b7498e716bc34846518ca259dc0f24c6f806a5aa24aac6b712a9315e89690db03fa466262ac3d907ba3fe25abcb571f852d1e0868e24938b27140868b46842f2cd45ae821716a9311e17e81a498171bd413f8ba697d71d843b8864a97a7140458447b18eb61ec25ddc2a519460a9a5dbc3c9203d2bee2ca802515f500f60ff803c976742fc7934bb1a0a6449469190d896db15bc2bd869095f708049774adf87063c92559c36906d63cb2540ca8123de0e0c7bd4a8186d20dac7cd49f1ab760aea4f0d147227d276e1df900293b30c646d849d79fa60f2c88249d19fea46924e3cbcf260e2ef24e2ce251665270e3c986f50eda270a247c005091e06924e1c7930dea17543b18592937f15bca34493593ba019454f44bd897a2f8248fc6b5054d1c6e07482d08e2f1c6c38b874c91ff56345d841ad923e24d449781ad11fd16865978709170516762ce85a12aea44924a8c2cd0e2e25424dbcd010516318a4d9c7690eba1be24d8c5bb2ced21fe43f838106e63dc24d6c717059926ae38e946c823b003c08e49a98bc64bc24cacafb24d526469e695c6931f4f3455985271765)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x234036806b017e02f411a8143034a23b4082811d09961dbc27f956f004e52341798305105e20a444e8933182608340bd8baf247e330a499c41f0812331c3d48c24828705146b5408d817a000c1fe808d05760ac4a96892f028524ae263907282871ac403680bf017a08d41158d2b028624cc4958da692672fdc3d0843925ca5622497c059039e074402e892114fe37648818e24828701b403580bf017a34ac07b81a505de050c64a801c811b0b9c046892b872a400a046c003011a0ba430782b9017a01b403580bf094241cc87d88c31a5606940a28539067924a649484af094e3142494cc5b0972312a461c05d126612bc495408d85ce023238ec4071955083620f8dee83ab4424826845d22310236a9680bd00da016438e8105032602340ea820d00ba24844978e25096624a20eac71d032654b415580bd00060ff403680bf046a23b426588c309ee400ca088395107e37542b7964f25f208ac0ea48c3aa5a0ba429d471d80061c74444c4c72c951c76155871d0456502238ec003046a02f4035806d2a5a02fc0d283fd200650441ca8cef0c1e089c1748599028a07522ccc05d2205075629b948d17f616640ea83e10d1f0f8c1e591fa83ab14dc3478991131e0f7c48181d48d1f37c481c45998a6e16647e78c17132116661f083e32239124e20f840917b1067e0cf8e0e87b343ec307438f8ce61252145c6f50bc61d3212cc5f10dde1d3431b85e2828f007429b8145011a379c47640fd97863954712400398de1a3c0018147069e03f41a28de5200503f61c8868f00061b940a383d91b7a0bb41c78bef009a4c5c3368c6f04b208e474489130e0235d407e83f90c8a12a43208be881fb0a2c32283df01f90a2e6cd828b0c890f660a3868f00060f6413f82b11b7a1b941c8838f18de0d14935865d0926166470186890c66244a2ccc6e524d6197413f86d905de111c4d592910e3a0a441118e8d038651c41e1900289270d141a7839118de08e475b864a87b3000c13f82b1009a051c6de834f0d1e1b9436c8c6f07220e3c12c82391d12244c70182c91aca0bbc963929114b236741e0925484b32b0c32541478d1e000c1c7804d017a02fc03682590562051c08d926b0ef6069426581451c79051e115804d000602f405f814704b20ac4747868f00da1b64a3382a70326044c1ec8988824752340d8960b02450f6617694672a5a13fc1ec8d171a5614c41db84e71c81051e115825905621a3ca96806d017e02f400186d907220e3c02694670926074414981471a2d124ea338c6f0926191423b8e8b0655124e39f84359a460bba1ecc05d11122484881930684b309fc001c68f07220e3c637804d0f6e124c1588df50d62000c98b823904b20b641ec8345023649ac46b82a7043e059c21a8e2887b30e441c7868f0f6e000c11c825905b2013498b8cef09260ac43588df518de0f6414b8291043e059c23088f1086b11dc35043d9847236f430e82a704ba15ec95782268517108c5f44259809a000c1c8838f0d1e1edc11c931719de375424982b112e237d463782ef0b320a444d58435068a49ac2178e290d420a2c1ec8258886b0bbc4d5821f0386195c29d88c111e23064350881b0c8210d22ccc39118de1662145c8a91cda230c1458415136d0a2e65e828b1889230e545828b149d096612c84170856331c5748c43051632ea12cc8c3149a2a2454a825913e5230e2098a7113d629144618a688b3314ec23b8e8b1395000e05f80bd0d1e0e3c1c88dd519de124c15889710d6231bc2cc86bd06ba08aca338dd31d1a0bbc747864509521a1c95e8ddb006207f40018dc29d1f074414980f69d1b54ac73dc293058a06926e9c0bf092601b405e867e920707f43208fe089270e3c347839119de1edc35e8c6f009a0984155923d09264c5c11c82e904e20b9c113818d03ae240c29d846188ee1182481c04d00de007c1c8838f18de0d7432284a90d0e4af46ed8693027a240c8364d9b94e629dc2558dd292a71a1ca0a92bc89271a3ca9680bf017a0aac91e838f072231bc35e82d304fa09c41738e8d068a254c0d28493118219142548687257a39ec6cd495383262d2426589532b62400a746cc6f0d1e09c413e838f072254b4155923d1d19305e60b8fd09d1b1af4743c64509521a1c95e832b1cf707f46ed4e79802e23b44a9c08b2005051e00b8147034903f64a981b101fa335e67284ab19ad30665f48c40982f19047e9468f9cf20e3c60c93ed0eb608aca33833d07220aec15c8c6f00f609f413889f112f6044c32284a90d0e400c95e8c171c5a376c460868e983339e473d8391071e013498b823918de0aec15c807b05ce0ba47468905052e07d410f85a90032191460b8c1908ee118453d842319cd30662e38539063e0ea42ac81a509ca13a460c4e799d0e08ac73c4e879cf60e4474382bb0572013411c8e8d84e229fc744822703364fc49574e8ba2a60f847e24e898c6a5602743c2bb18de01340e7890528ce171c0fa822b043e0d3c6de807b05ce0ba416985a912ca1e7c732814c9d0b0414740ce25291939f63d8897a9cf739ec1c7856503160aec15c839104e208b4a3387b1054d39ee1168e79871e31bc73bc2bb057209c4080816da1f619120b3c16d02ce06924dcc4192bf926061fe96b10c5a381a4b1ce311c0d085e20482169077017c4c089291372) (ReplayFast.packedGroup 6 0x32c95e868709520e3c98542179b7a0d3c1df858125e215e411c82b90b52128414c821f1bda156c1e241cd8aaa399429c419f8062051c001819f072a08e49dc834f21f6274c2b883bf0c1d059611c81650571067e0a38003099e0e6a0b2cdbd069e0064019931904e6090c057963c828f051c264816502d717e43db4165800600c41558147047205943ca86dd0be24ee41a785f71bda0e5c80141658992075c0c687951cbe37542248226828f051c018834f0bf21e4c3db864b11b60e5475b414785d200c411c8dbd028e50440914147800600c41a782392772050c4e683cc82870efc2b88e310c22274a091c035072a01bc0578cef0096089a07ece6d01fa2a5420b8cc681fb104c2158a70811b129c67c406b806605ac0b2876a8063000c09182bb056224ac11a80bd017e01ac036808d02460aec158952d125e1ac4001803109420e541cc8f530cfe38c468081a5020a0a5c14982430286051c17680fd2c9e37e414640fd80b203f42994147828e238417741439356050c1dd87652d61051e02c853101fb0edc74040f79a2a12a2018c22b046a02f405f806b00da023409182bb056254b449786b10062369c17685f70be21e845fb83b12c9e345cb0092a2806302f405f806b00da023409182bb056254b44978235028e0a1c02c82ef1d1e03dc0828031033e2384363885109fe03f430b8bc7260e2ff20cfc12305620aeca96892f017a02fc035806d011a051c17780f7022603fa018c12305620aeca96892f017a02fc035806d011a08d40a382ef01ee0a5c0898e8f050e000c018941119de10040e6941105de05bc5f4832b033e206c320886d120500c609182b100da0aeca96892f017a02fc035808d046a051c17780f702263a3c35e8003073618443a6864d0062073607f88e0806305bc0188e2d19d900c601886a10d0e0f6c4364031a57a00c44a941ad8526395c0d241479cf6051c0a1c2cd04a634d2091c08d00da01ac05f80bd0006048c15c814320e6130c08d8e6b125e06942658d348287048c15c827d04e20984046806d00d602fc05e800304560ba40e684a109d2132c0a196b10ed2575415381050c5a00741db8656828702fc05e84cb07320e54250806d00d608d41ae8059257a12a40188143129a38b42bd935d17ca1dd423b81ad1d16085c45941ad8d96574c0d685212279050e02c892f02863a140d244e9839a0e641ca84a105ce0ba4091827d04e2098404680bf017a0d741e2c2b9050e4af42548687019600c4236853909d2069414b9139071f574c0fe838e839b023405f80bd0f6a0cf40e684cb1c5907360918003046a02f4036808d04c209c413e82b90f6a0cf49f6875d080220eca08877505d20a1c0358059039a18c41e286c7116621cc43548b39b9a2cf2439c23500ba050c4b783e31a523f32363d21d2156445c8c18bb5100d0f163638617078a1774435c3e320610f165a083c516e91b1e47992188c631b1c36586170c611b2e6358b4719fd1b1e90e90ab222e40cc901845d139107360918003046a02f4036808d04c209c413e82b90f6a0cf49f6875d080220eca08877505ce0ba4169828700d6230c0a1896f0d9622cca4c886b0d8e21cc1f18fb7207a404c7f6845103991b1e363890307c63f540fe8fe29207456c0fe8bb090d721ac363914b03fa4442459d41109fe01644948903124222cc439d0b308a221ca490c05911e5240e43588f38bba085a459c61708120f8c57795af185121ce91291ef039a4622435d02907c64832365c0590d96371c422c4a719f51b2e43988450d96114422790b70c8242d2422c86b108a4284234920e90e710245ae486b96d2211488690a1241e01cc8c04845908a07f448183e32291211660b83e3176120ee143835d073615041dd84e11182032e95e8687006204f42cf92750fda202c41d80cb1bd520ee8ba880d21091ed617382e90456048c15c808d00da01ac05f80bd00b224bc73b853b21f620fc26085712792340463281a5020a3892318cc67168e33ea0d6ccd5168e31420a3c7171ba9048ea96808d00da08d4001805905d20b9c0918147098e1abc0ac964b020a18b4a858b0709823a041db93cd035a3894626462d80b2017471289208b330174ade41ad9b4638945658acc828f048c17382e905a60aaca96827d04e2023405f80bd046a000c0a385992d6218b43b487650cd618c41ca8f531ba201740d646318eba1da460583970e9a23044794599817e023415585990de21b7c7188e5311660efa2ccc2ab05ce048c174952d00b214ec26093c918223192260d02f07c648520a3c4cb2c0623b2091d52d05ce0ba415586bd04fa0984046806d00060d7402c84a10b321abc0ac81232d62210c31686311816172c1cb85f7160e1284230883b2a1607941db864d028e154412cc7b515e9051e0a390ed209e56d488f4147827a00c4a0a91e08247166417382e904560aac00184a12c96041405f80bd02b2132ca96956f28121af4046806d00d608d41ae805917f65234091805d060a051c415880104b213042a8846319c21c762048ca8898313048aa42598c220962260c47908d22114260841f0e39211643588730f461fdc4038203251243da2ccc4a1055654b4138806d00d602fc05e80030b3224ccb58862d0ed21d743b28c0b0e9a0e5c3358e79108924cea96859905ce0aac11582e905a6)) (q (ReplayFast.packedGroup 6 0xd544b1c5791b5d241e48389631dfa0de4778496386f60e14805495f9ffe0f748ce49598eee516a497c92f1abe358a280c6ad0a01255639a86ec82cf059c29d4583846a00642c185ea92a70fa47b649439e2611c47c9493392b23eca497d1991aee3d52490c089078122d620e841914151b2645a86c8920746647aa820121b51ece1169466862f0e94b1283170bf250ca18bc317289258921e9c9b103ca1ecc6d54317ac4a169411683170b7a518c9504317ac4a030c1e9831691e72d842578b6891b320fc0058696918712e42538b729167178c22043d3a7be0f8c1e948ada2d6436c132919c87ff41cc1ff4897800e0d6218bcf5b235a467c8978ff721ba0dac05c8c8c83330c5c0cc4873aace2c04505486b89720b4241dc41517c1186630c81d8903f02441e947c988fa35a23dac1bf2be11dae3cc8b228acf00dc2b346e9870a3d92365c79b11b51b1e5d385ea8d733bbc7fd82011f8518de1d4854b0c6d19ae432848306720e8a278c4f1034902c620080b112b918ce1f1872c88f711ec83b8469233918c62a581e48c5b169498d44a38c6a128a289ca0308422d2a280c6af06b113ce2798f8f06ea3daa279c38306ee475a275cf2906e243d2251c0b3044d126635a82a0891f54d4975447b88ca119c8404477a8ce0e8a231c5a30bf90b0649582c08897519c1ce44499a1e12bc67c43ffa1fa12721e6cdad25ed0e6e4a18ffe866b3d8c175d5e921c90b36029895c858348f487e964a8503144c54441eba4d648f424b84990b8a43f208cc1e703e2519c0f981192ced035606a825c82cb108c20f8a2e8287368c28b8bd2824717742544085828631fa001c00305fe0ac413f800305fe0ac415c827d010a1d1ca088e72810b01141ee8084817f504480140bd9a5e3964131826922b90136916804d08c6112a026d22d1a4a0b02001c003270e013405e82b9000602fc53f84d101ef301c32240bf800601dc115940528ce58245f296b10af2276a05ec979009b000c03b80bf017a588ca02961901ee1b64091804d00660a04a1e8db90561013607b8003284a000cb118077017a02fc07b81230dd63184374822b009a05940d6c73f02d905960019623056204046ba8077046a01643228ea717d20cac30b84a90bbe0fe4623414d9d8e0a9a091c275115a39ec74140f7800601dc05f80bd2c465014b0c804d01ee1f240b184a281ef013415886b1000601dc11582352c46016419a80f705da0b6c0918dbb18c2369c040835f25e2097446082cd1ade3862091c0f7000601dc115878b05b6013415886b1066a02fc05e82352c46053408d812328ce121c1538e6f0c7e511c801414d8006013415886b1066a3d4c07b940500ee1e2c16d82ed017e02f4b119619099a4d7446687370cae05940a6898d0cd6374444b900282cb0a4c0d282c5029903de02682b1000601dc11580bf017a03dc0b2926b023636ec17594cf03490596001807701ee318402682b10d620cd40a3800300ee03dc630804d05621ac419a86bd02da0ac40018077017e02f4b11805909fe06b40b3829720061a1c7438e2d23960d7c0b28c4681ef000c02682b10d620cd403b80bf017a1bcc37880f7023613140d287e902d903de25082b1000601dc05f80bd099a4d7407b8539035a36d207bc00300ee4d741588335045602fc05e805905b214ac32b81ad2736367c1cd895f079a03dc0f543cd80b22c5c5a38b1c8737016470889c501ef03dc0cf433580ee02fc05e9623280a586401a8335003a4eac6dc8573281611fa0b2cd6f02c90b367288c7b18fe12ac42841eb97822d1c5ef416597c212ec71a404d85d2000c02682e700ee31849c381478a7605b2026c2e900064e1c37882ab00ee02fc05e9623280a0b9c0a3804d02da14ec26283ff12c623b2026c04d270e207c24786b9098a13ac27983cc828f000c03b80bf017a588c0b2853b028e13144c088ec82cb4e1c0b6414780064e1c36f86f1280a37848014143a60e30da091c6b102364f640d28db109e2582415340318a02145c64b40038062000c03d406b88f607aa001c03100061bac374839b0b4e274a018c03100d60aec09187930bf223641ca834f071e400a091c031047201ac15d81432822048a0a1c06b0062000c11c93b905760d3c0a19002824736f4091406b8062000c0358147057241cc08d8e6b072a05946de822d05d6111c801824789c205b623b824682cb0ae48399261072a16a473594e11b7a006411c816505d21e7a0b2c11b0d760594153822103de399a0b2c6bb0522093c31989548197108cacd406b82ca11243248399072e051c018835d059a2fdc0b6925f031601ac15c8853050e09846de92f1118209c4065455b94e612bc53d416d88920e641cb814702d911260b281470062000c22444e989d210842038a4489d32c0c526444985720d3c00c8449006a01bc121804b1cf911261a7839b20060e3c1e2c799099d091e12391df07c640221c7c64b11b655a2166c22d02c901ae97f806b2721067eae695c882cb051c018800302ca0e5c2a0823927720d3c4ed4165806208e40a382b91b7a0d3c00c8165006a01bc12180af00960ae40cf8238851b10245ee4217889e11a4825419f84e258f20b2c19f000600c411c93b9028e0ae414382611b7a0d3c1ae839b0942059480183bf0b024bc413882e905ce085c31780af003e) (q (ReplayFast.packedGroup 6 0x24b457e4d5f813e4dea32cccab080e3382226c44d0cb1357688a8641222d30e637d8c390d31016e1eb805a83ff435c40d820103fe42ec2354d3d86f60de47964bd7abb62f5a69dcf3b17f534ae2cd8d2a8e7b1cf418749bf86aa26fc1a946cf8bb61b3a62dd6372bd6316a436c86d231a449413190b68b3b16749594d379e2e080482946059f2e44748f68605243d34d62d3833297f3022c1df40c98ade03224b3c22112cd22f65e1930717f1127e45e849e961755ec5854d2f95ba107c56d4d2d89e650846d243e7846a0f9a340cf23070a43ba1f5c2650d010f9e95b825887cb0f9c805903b07ca40da1f3c3eb23c60f9c90f43eb87d60fa48ee4d2b9a5644842cb91229a5716542c8858f224934a62498e1c965f2cec1b28b2e9a4b2b742938ca09a47109458f49b99372586a68bcb4d0c2e2d42275c4eb070a0db47924d15a23a42bc13191869a1f06c40d78a4c9a1b2dfc30b8b8281bf283430b8a10815b066c06f80ac88972fdc22545c38b860d6a682c649125933960c080ba81570bfc72983bd053202aa66cc3db1dfd13be27783bc90833cec19183eb1e791f1e42087c69893418c1f48fa297af3dc47b383d71de1006e839801a958733942878cd88edf1dbc27b4a2f94464c1c517483b97ae20ec51440f982c603e208bc76914fe0a9c08b8ac291e740dc77d82011f9d230e46188f2932331244c88b829543105c5504d01881610845ec4c318c56575a17dc2e305f5305660a8c3099ff1a143a647298eee1ca267cc77713612ba62538c2c82872ba40a14cdf836a4d5c05d4ca983e657fc9668dc0927724ec9e48d9897532ea453b840b19512ea6203842114c917261d485c9063d25164a2839c8dfb1e5426486fc868f0d1c6e8487990f21654a3545778b2a15da28dc5030a36337a584c5150a1214846824259ac1e0962574c51d17510136250804c8e630f7c6f8458b8556162a35bc7590e610d2e35b834a93131e544c440ab8156089a544c4ff02d9268600c8235134126ee00c8235137515de0ff85768bf7197c2fd47e586321f924d8c4af24c5099e1338e328e631d946b246b5895635720a1c73102862a22011d3bb0972008a127c24f0d6a0a9429f861c91530d2463e4413915226c421588a9082626c2192d5dd06491166004924c88a7114c22c8ae91611132e2109592832f5644220844714fe087c26540b38c6a02cc0cb44bd90d612f245ec75b117933b601b83a49783404481b8fcf04163bea5d9cfb3206a1174812405b806a2ecc5e08d3700b533560488a789753149c5d4434b8696125a664c4c917dd331e211840b1995331695792f7044d085e10b911108a24152632c21f054d2ff66328bfd17a11ffe2648a8b0ffd330e7738ee504d23c02207ca79081e299265ec81b0706435a65dccb3095e32d665a84230816332265aca97081229ba659ccb30846102c65a4cb3950610245334c479d52311a64bd0a7242e117490048a781a6229a64ac2c505dd323e357950a88ff05a40b1847e991b002ca624a6d8836101420e8a6c99070a5416383a8918b231420f8421153131f6056840098cb3194518842717f131962148425145d0bf66b895851b150b2617782fd0591316e64085dd190531460c6925e8f3f1e3c9ae430f861e1e7a164c1a505920ea2626ca7f1a790a361468a79081632aa422c4b910892ea62888d0491ff23fcac68ba8984f10ac20a8c26989332cc56644bd897a0b42623d2330846107c52e4c438882230256ccad918fa144456a4ad98a12148c56c4c37955a02445074c29857613247304a8b831a075a492c5551bbd14162828c8484b3380420f9128816b323c545825880a7014c14b80b48197249406540ff8ff603fc12180d1054d3096a3382a689e70dcc279491985260a540cbc2cb032e06922b5c56b123130660fe8f36982f3e740fd9158982708040fe8f3e94d707f478240cb819629ac2049450918b2a542118d0c815b02b446246819afe167c93a8e1f0d01304696b8cf68827104c4f54c0b84620aea5feca2508562f3a1b9c38106e60dfc7b74bdd97a2108c51247fb80121fea5e9cf2701723f225e3c1fb1e852f067bf81fb22852ed62cf943b24e908de11b82b88597069416580d495c72bdc4f6841715c52ec612182a6975f1c4465b4b7395ee10a44f64b0d94c6108c6504b03882e3122229cb0308a62c32574c20115d111667c28b0304021162433c86709052d1e9ed8b869613591c5844aaf8a4614845574b0da1d243ca584d1cf08aa4792582c5210a4614245844b03a23e442c8764b018336374222cd22123ba1164903431b8d6a0c6a574cf8b1ed211547b94acd9a5a2d9212ccc8f04b114162828c7c95972d140318a568ca3077c91e8d3b093a1d6c3284a8b8a12148c582493d927a0ae2544cb0d0a162c12534c0630d9929668798f7303f645024e6cf6b227607ec87549c981b6580a235cf31224607fc863445388d6114c88849c5a69a000a4dbc2af000526c645489f3082e2ba245ec7630ed21db445e40d981b2096a3c0d3b9247a128a0b2c1650f01008e146802289e3046c35d84f127b1252e9678f7107d63bc227ec31f09f91d2e4cb874b05a1116e4a5845b200a403a4c8c5251551263e068863e93131abca6349818316134492f4979801626a24b8c65f1a250d8e1b1837d07d60fa4662496f86a6) (ReplayFast.packedGroup 6 0x19ea330c0450cc1195e02286568c7f011431f45e3808a178a2d7c0450b5d164e02285928a9b01142a6454b808a152a2a4c0450a91151e02285468a7b011429e44df808a137a26cc04509b110e60228438876301141d84437808a10da1d4c0450751069602281a49bdf0884b044cd1833212dc2568cd09b5331b42058a569afb01146f74d63a5e2348602292e50bc509660d893768347068c12c4ce59faa3c040fd8fe298a70c4c15d4beb821a1e24255951296b70114722494f88ca119c6b040b18c524ee405847ab808a1eaa45fc5a50b760e242ff47dd8b4a20fa3b8c22112b910462088cab085231b2208c417082232023b6c233171d04960d4815f0fba1f7c3e987bf19ca04923b0ce630ac50e2e6298617189d067653e861714f1063e5ad95c2808b06740c78331008906761c5819d17d50e2e02280351bfd06760229433031f01143b88761031e0e241c58e68831f1dc402287611a42063c1c98e68831f34840c7819d0eda22fc24e83a3129e37fa690c045072e2fac036946e831f1d84022818f24be0e4c3b8864b072a37fa022c0451a420f746d44d2187b60112166d44f0599343e2008412891f16f42474b579bb6315c1ee8b56984f1e4c5914c15a08e57d482d8e1d03f63c325dbc65f13812d1e11982ba96872d1c5a84b0b984e305256fc751118127ce0d781b313e5115e30587e4875b39641d6846f08ae4812037c06d00dd2ace501840b168527a6b3889e881e7432c1c180f28c130f8c7d34015863200521f7c3ef0c121f924c5c6490dde027a454c25902122b4a44ac2971315221ea33895d073d201e2ee8b428f970aac6a94767a61e369a34dc3e3005b3f4428683df206e00b4814845d9b8a20fc004800b1a4100b634d8fb707be40dc016903d249200d477e845d024240c235fc59b24e91176a418ffa805b1a6c7db802d07be40dc2cd82690602117426b88070fea1fcc3e588ab24de1afcae5469b87be40dca4b8ffa875714ec1d5894886035224180450d87c62eda22fc45f0d3504de2868136834306846b14013802622a228dc5150a350b2e3b382ca8e3b1e3c44345178a2e1c7235bc04f112919460d98d0e89df022c27744958ece1ada17fcddb00ed07360e6853a849f230c24a41d183a2093a029c2ff00a517ee2d185fa832f0bfc0cb42fd9afa0bf2327c1cf0ca103fe32780fe9153001c45442cb8cce0b2a160c4c705811376211840b18e9021e26e808727d1221e388958e83232f3c5e4840d082a064238ec1b30966221a32cc659083e1c72203cb0b083e101c57541d383a62acc56f4d7b9af6399482a84572221399622a846f2095237646e8b6e86eb08d4036825882eb06c4b05817480e300d41ca807081e73c541ba8f0c818b0314a1880f29cbf09a48f24e59875a325a012c3710049388e11980029ac33eec1f190b69a0b341430841d984c20aea012c201007e00940ec9285041600bc0d787ed0efe3584b474dc3898a592a5ecc6290a8d21e62d9887884ab02e412a4849909210442138bd897cb06540c681708503147c1404bc78f261be24e9c4b72a7d239627f8d1d16f103e68e891e708ba4232067c0cf01f123267b182651e9519f65e3912681b3036414988c90cf901b66dc806c81b314f406c404183fa01021cdc02b03fa388a036c9d300da376c11a835d2c4a0e5447283e316ae3fec32092490df60e6c5c248e5ac4a46d47fe90e3226623948d6859524ae1fbc92487a727ba370a4e9c22b17ca15bca338ddb13a6395e1ca96249cab3954a7f8a9a9cab03a4aa748a1821a2282728c1a72a711ea629087a89c830ba417381469b5b1d8c3ad847d1b5938f68ad81fb2249347e3cb82ad1a3d38d603381b10f0e177c4474e3394ae108463f42b785720b8415b497992f220fa6d5c2651b5538c66ed839100ed38b63799442805f16541008d1906e200ba712cff107c646320e3c2ab038d387e3238c7c9c3b376c930403d817200f270cc8d714fd18c62d186e70c62212a708d4c928ce248a707c00b066118c639c87330b5e18c2700c1b50175310ea6f8c42833f3c640cf81fb261518662cd8618912f0cbc198856f112d37d62d289389bdf25340d2491984fa05c206cc91901b117462b9856f0ba1218e6f78862826f04dc9a74d8789c6361a628c23500ed222e0d884af0d3e51e243bc10d095a57ba431c4c3068a210c628840082fb1a7c383843127d2218c4328877111605f49894df180c626c26f7c3451bcf1d743b484c329810ee61dc92269bcb32649838c3c928b25141d24de1a82258926efc4690d25376ea088dd99b7258925accb59227d374ea9282a10cbe079231bc92d0c6d3736a8e90fa9b8f0c340014dc19366548224bc1eb260a125a6dcc2310005346e68d88b0959b317c914472f8efa1cba4c8c991159936d629593ee9b630bbc4d585389b5f062427d436186f60d82056c19501590d861b08f789b5b0a640f94dab8ca62ed26cdcd9b06da0e147be4d6b89d635ac7964da389aa3e3a6cfcbd70402329a02dc32300b63cf26cdd1f106de3e72626d467189933d63fe8cf495e7143cace8af286a30d4453f4d9986ae130c1ad4d7f9e5a04848284d778b7e56da1b4cd7707060da26bbd1f106d63e7201ec641007935be7ee8ef92b723f326b5c36f21f135a6267958309a92536245894c9acb3bb41f18f509ac7)))) (q (q (ReplayFast.packedGroup 6 0x1dba03fcf3b26d2333200fd435070e15a40b386190662001c004832f0002233c2b78359091a01fc00f86292c5e151a03fd02b079647d41f98924803f15a40fc81670c320e1c0009211286a48343a38f892c6a428c887969d0fea1ef481588cf0662007c8b2807f188e02dc04a814f075607a447e86351aed1fbea338f3a8c3315a40b386190fde0f8481547ef870e000230cc56902ce0e1c00092088ad30e1c24388968a2706e447043f5916a144a0b3c38703f20cbc1988001119e58d4a1a8747245615bc2c680070012504c1ac848d090e363c1fa8dc502ce0f8c1ef902687eb0f8c7e541679c0a35f432083e3205a3ec4b4e87ef0f4e179c2b4861907721c841f983f5124a059a702c3e32051371634d82011af9363e1c38001286a1d1c1988007065e15bc1ac84870d360e0c6bec3e31ded357e13b93009563381415d436d86da38e41b08331065e3714272800b0ae6540a4cbcfa907c641fa451c2610d2a265c03c8d608e9f19e46b0428f8f5e52020f0c1e111461d3c147453f8db21cec34186890a7d24de008825c8f831b544968ab08e730434a7547338e661ce41d4418780c6069c415882f0fa61f040c389371bf534f69c187e6962f2c5c9838b1e99e744d48db485981d603bc55c41138886216445980110226575c1534c9796a62cd45ae8afb16a93216418875698331ac46a24bc78e761a521bcc379070a30625d2cba506f60de47cd4ba5a3c60e147b846819a7a1a02484c90920260dbc77e4a95861a09c470d4a8f861a27c2487d04d08e24462424c3a9063e3912140c90f05022a3c2838a94832321240c84ba389424fb25d0c1ad04f2197c16d825d00164922330c5a30a9617fa23ec47d2541171614e85c503ee004433044db846a006426d4b9fa492002c6ba417d8426017c29f4027804e05f2446c02711192e6e0139522972b009ca0347e7804e1f9a0c3c027030d1ebe01387ae8eaf009c3ab473b8e761cd41d44225844a1f225c6d1b321be09948b64b8b92ce0ae25acce330832107453b45198a32327456d852518fd146628c8cf319092c4e1488d449563168c2d781e494d3152c30041718a5605040de8170943313946be4587898a1e542c342a38ec60b2c15147cb9c962d623b6d2b925d21e6411c46e985c608e2367d235044210e2366cf6107c63bba2c9cfc307c6438a220cd8f08811056b17928087730f8c1e4901886db38e41b08ead06610d8671c80011dbd096612c83530b2604fc9664355a46e0d541bc836086ab0d541b7836d1edd0d5637491be84b300141aa423f947a28e453e8a770a3e562a104d421080102ee10480bb030a2864211840b17461f445cd415581021aac5e341158726589205dc23f0eda08245d28185143206d43c180bb17422c4c185806310561f4c99f8b9f10c6102c5cd40bb822a2e943c18185143206d411f82091626489c1dc930726aa018c534882f082a2e7c27f818101c21f045cd80bb068a05549438be5156108fe5d18e25174a08240c28a19047e2e6c4318b9f199e2c4a11fc185082e2862104cb95030a107450c4185846a061464b822b174606c4242878710561f4c40088b904b22e2c11f8b950bbe019c212887704122e845cf8e3b151a1b345d282690d9d08fe115823517461f2c5c6823f2a5a389211fc185046a08ac64b8ba3090a20ac45c8ba50bba08fc08a8e3b17411f2e11587cb174a08ac6af9467030a08d464b8ba3090a20ac45c87870bba59745cf94e11c4b107c5d04d5f84b2061418182350456325c5d18485105622e43c387cb174a0aec2ee965d29922e7a3e5c22b2a5a2e8411a8d5e84b3061418182350456325c5d18485105622e43c38e25174238ec12c8ba50bba5974368823f173e1a745c687cb172a130ca7081e728ce27c23e5c22b046a106c5d14259845638945d08e3b030a08d464b8ba3090a20ac3e981b12a5a2e540338e35025609640ef81050f962e3271dc22b094238ec6308ba49c7708ac11a8ba3097e12bc5ca8b9f10c610245cd4e25846a08ac6afc41f174510ee21d8af4992f08ac5894b8f87521c446ff4b1d97c6391c673496980ce38ea0c2c23104562e3a034c185007e01a23d5cd5f0c8e357c3c687aa88ab0b4458b888b16390eb622a83ad213e3582208c969082235842f4c2631c49104613285e8881f0d74208840e8417206c86b820b1ce111561d68c971ac2115484e4e53852235b2725c3dd07b63f8244acfa31f4207f47db44f189e2133a022c04511290eae02283aa9c4301147104bd9808a2f621e3c045078d34160228d0481b3011406c447f808a11fa4bcc04512f1361e0228d868c6301143184637808a18da46cc04511b1159e0228566929b01144a64967808a259a641c045190502ce02280b28b9301142e44ca9808a32a2492c045124913c602284f082cf01140b3498f808a263a1e9c04507a5255602289549167011445947c9808a1f224d4c0451351035602280d4839b01140e64e45808a392a308c0450c2137b60228dec925b01144964dff808a394a6fbc0451bed0a2e022828a9ae701146b94c73808a31ca476c04511d92636022898c929301144a44965808a25924b5c04512d5244e02289128fe301143f84005808a00123afc0450ebd1bfe02286fe8ddb011437646c5808a1b12276c04509d91a5e02286968cff011433f467b808a) (q (ReplayFast.packedGroup 6 0x3bc5b3436b86d62d3454dd52d16fe12ac194930686d7361441587d3036212b41b5895a94b706c441887d70616489c3be8b7f170e54b40848b4d16ce2aac25b94dc90cf06c44338082934b0d7471c80771c7236e4acc4993a8ce02c242bc23500321b7442b447f806601bc23f88d492a704d4384888c929b0f8c7ff494b9b8e46e249ac59b2bbd24ce4dc90c3031d2446ace8af28ed72574a31844a8d9f43ec939402d805a40ea30ac0d12769154e66c8ef08a231c24b1941b38366154c9538db68a1f0a446b686ce8a13305c235432986520bb419484ff0a22059c284850f0ed614845088615083a2d4230ac1bd1f0e2e1c30a87c58992349a30ac24f10c618523b5c5090652059c2888a071f0e108c5b3450f8f8a059a284c50f16d614245be450f8a42143c5b1461588122d7a288c167046a0ca427f85110c2a1dac2908b6718b6102403688a7a1862d4a3b5c893046a2d0c7ba84c3049d144627f83290372144439583828c2b0ca40dc84ff0e55144627f8893046a1444290818516ce2cdc30f86172c2d144627f8893046a0ca45c38b410c2a2dd420d96a716a10ca61948aaf1546149c5b54329994a0ca42918b6509fe1e3c9ae83290a461444503841d16891446288852309fe2d8c6c984c316c2043426484a12d120e0c59b87832a260ba458d4329994a13fc55483292c922a7c3c7935d083a2772194caa3194a2aa43c784ff07060ca454f855d09862a944498afb15390ca66528aa9154614245538aa306520e0c1ae88cd00ee24d41748aa31536395403c86771ac210b47864137826e1d24340415d8a4e057239cc2b924e51bfe19b83a28637150418d46d392961b4a11bc893046d1b4e77d89531f2d16ce00b88a68aef16cc2bb4681894e1ce22e2c75b0b8901160c98044802b072400a44dd883a13722a8c7590aa10d1e2b783468a8f1e1c2a340c58b4e1b4a009c011002501f603e80c4804f142c01340aba38e02aa2a8c7651b0d153e2508d6a8a2b0d7469643478af60d1a289c76b1619140e3408910819b253c49940a999e6265c2388c56800b145411a85030a9e068c52d814105da02a4b588de9076e0014adf89a50a42264a002c1b9000a13fc71086ff0016033428940a98a9e13fc2a885030a2a296c0a081b9195a1d947c080a9087a133456646ff83721bfc5f940a98372068c0548e2109fe32b44a68c5e94b7145411a854f0a3a106469745158a9e14545ac45038832108420f850314b608d46494aad8316066c06a4a0f969a108c50143838706283c16e82d0941f283c5b480ef11460b8c1c14a0f85ca0e0e1c18b85160a0e0c5c28b4f1702108c2048a0f16ba06fc296471ba14619048504383967e0e0c5568235141e06d45a78b8102122e243be830b105222743cc81bd22d24a2c5b48b7b09fe347417394f887070e0c5c48527046a053c61b8b3f0efa283cb1d882f0fc228745b44383829e0ba438d82bb07052d3e5a78235083e2e125a7c421141d2c1620d8b4e8e371c6c5564af9941a01945a6448b891659ec58c4af3960a2bcc57c4d67916214bc6f94d2180da02a48e2936c9a2308ec4d549ad84a226b2684c121132d0f1e01b83c6991f05f4aeb4c878af224b427e4bff83465ac46234bab86164a4c2a34b778f26020237bc7950ded258626293f6922b17bc6b3447b88f649ca45ac91516ee423423491e68d5b1ab42f689608fdf15bc2bd86ad187118ae31586270c5236ccab4452d80da4ada26fcce3191e0662233c95d2bae192a221c4c705750dd61ab84c706b5036e0868d8281af08d41ba81a30cb2110c06d8bab281e002c06b9249261a0e9494e9273132e119c45a40db8462321c1ba81a301b64c0c684857326660e9206dc23517f6068c1ba84430cb2036c1d1849109be369c298837503460e8c66e80b504561fba26fc3750346110cac882b90456040206dd591046a3444296809f0572111c5ff90730202002c00b80db0c5a029c26f8461037214ca221c443088200444a24d118dba5644688819b014e1274080840f056205242304d118dba376c8e280c1093a06e4207853308c1342611a9303013e1bbc1158d20990f08d4ac88c87260616042b983bb26664642643c285082234a2347c7310d1e40e2540c3851a11247e2bd85732542247a4d7c135273d2496a3395ff0801246e01a891a91c300d403745bb809601ba209c0eb0825121e13c865f17421a621a9c1f3045e0aca03ac5bb090e0e34a11835300224bc42b986651b225a5c33d406f80de01d2467c079132e232642c89ae8b1f01e455b8996870701e44cb403d8d2a53e46b040218042163c1c1803c916b04847aa4897802259aa3fac8c91e4115c60b181690349152e966854a8a8f1e0c3be8d108917019cb3e440f846a22fa1b4c0d104e64ed20cec747286a007c1ae842d06620d841978369001615c42b98a8125e2111c245840f033a58bc3148ee10a8d06767548dc30e3a1dac0ce8673083a106c54b419d883a06723b5c41d0fe9103e00592f10916111c004835d03460efc6e1871d0ed6103c9e08673198e1fd620d8a988ed7002c223962f0ed6559427b8557143113de6d7928a89eb13d427b475d8eba158a3decbe317862bec5f6476f8a1a487a30cd3d9297115a61d482c70c7d0eae4398cc1139507e6462819d0c2e39220b3cc87170614845b240959ba2) (ReplayFast.packedGroup 6 0x26609a82f500c61ddc0d4869f021a12bc99f968315ce26c414787cf0bc2174c2ec866f0132027440e8b950fca18349624103845202ea04bc1270206025c16e8c4e826713349394107820e313a04dc10305c6026c627412b90ce4cfc01f8482820f026c081c10701ce040c09581092a5a2c7434a8c0b129a46e2095c10301ce06e42968658820f0b9c073c47f15ee039c6698107025633845f495568257040c036952d1d5e339c67484af0d3e22c48f5882b0b9619aa083c0e719a6043457b81a702060614083952d19ce1e0c709869f17c60be417482d3061633a461588270e1204d45ca881d058608643d741078942039c669830315ee33846208beb05d22f8a073caf701ce338428e8cbf01ce040c690865881cf2bdc08184c3049654b44318eaf09fe14e46558ce9034e22c441787e10266209c404882b102e06143118547060626f472e81df025630ac1b28db71a3639445ca80e7020d04ae67389ab0476405c6078ca32991040e1a48ce90462313c3be81b119020614093830b00ce20ac41387d31172207443b8cd30a5e339ca748c5b020604ac44786d1181e04140bc81df0d3a2eec53f8c2b04764fca297cc81069233a41188c4f0832338409381b10efa0c2c41587d310ee2a34669447f8462313a1a4c2e9190208c4627834915ee2f8c20c8ce108fe1e3c5d1447f83620c1441587d312d2049a1a4c109083233821a3c0792092265a19ec30d132d092e261833c8137049c04bca791c920d1c04b8af714f2018c0da810919d21df4185882b105e1f4c412812b08161284655824b02f6026c05d810919d206f40ee855f24aa336c27f83a70b9d092e53c809715ee0424674877d00c6092c66f434794f20434669842119c2107414688631901025e53c8091012d092e53c8cd5081632ac0da8af7021233a43be830b10561f4c1a3824b19b50d1e03181710a560b9c070847f1bf61b4c086963510c6334a125c1b507c6300a04bca79036a025c3df882d0609025e53c8097083a320204bca79036a08f405d80631c02027465593b9067206040ba8be3012e16444dd8863068e0d24669886719ce592426484ff03ae062c1258c2b1b4214bc8c5424b849607dc251459180c633842c8878919be060404d809d26aa02ec65590d317d10576048815c847b026c6eb41c5826a06ac085823d038a0c2c3a18745104226ba2c8cce1084e3202241c77d05e65974241888b0d3e164473f85b10cde22443d387a30fd61c0c44186210ead117e641845e84e709cc4c74723a0623f3443c8fdc84ab4304794911504aa4462187c6f1061d1ace3a58e551ac108be1d487f11b5a08bc5c546118626070a1fac3f5046a26e201ec721007912d60d389f2896301e4471899687ef0ed429c431d8f3213242fc85830c960aac6aa42d58c7a1c8c3ab40659596019c0328a0683771314a38404f83e2013c49241378f2e0c7205fc27528fd012e6ed834f05fe0e441cc81372572376c11c93b90376012c6f780bf077e0ef42a087190f2a37da0ddd41120060bfc1c88399026e4ae46ed82392772373c1df82271516150209bcddb1c6236f46ed8077282205b48018ddb00320e6416a8581013e1aac703834f13aa42541df951d27722fdc11c81370f2e0b941d483f7037623b216ad4112006376c00c82d50e9a1844b1242d5a8220e64322816d2006376c2a0834f212a37341df41bb837614ea150d4111b8e589209bc5f7055a1ac468f82a11aa6197c580412993fa108458f412785aa2d9c0948b29021612c45908f8d16fe049c50681af01de32c41c18137167a38243f18b4c826f0b545b381291652042c2588b211f1a2dfc0938a0d035e03bc658838306061df43598dbf05622aac250899702de4fda094c2d516ce12c4590867901de049c50681af026e2cf43be93c71056204c136823b02520e0c15d955324ee2dc2094c127141a2d9c16a84b1164204dc59e86b315564f1c41587d3096a03bc41184a109922be40944823896a1e5416a84b1164204dc59e93c7105222745b3867927ee36d44724137896a04dc1718aaa896b0b545b384b116422dfc28b888510624f1c59e84b5059e2cc225ac6790e1249e2258c2d516ce0b7417382d3167a2aac2568b3085ab2e1c16d832905aa2cf45b38b8705da2aac0758127141a06bc598966126510b561728b86826f0b3c59882dd16420b945c38127141a06a4074813705aa128426484c515f22d9c5b88525114254ba16ac2e505ba04dc59080e9059e2cc45c381c1024e28340d48d2709fe565c4118b2904760ab435884b104520a842de9534826f2c84074814f1145049e09382311679049e5b3813716fe049c1c1883902122e1c16a8d7916410b5641c84b505aa2cc225ac13716fe049c1c1883902122e1c33981b10e120ca425a4839826e2dfc093838315560ca46994137907204dc5554839896606c41768b87253653b209bc83926622c841698b30824f04dca968795098a049a256c1351acd0dae1748538824f06fc2b18b71021a2d9c5a684a10362049c5558109170e38241738b20826f3184a47836b24e5049e08681b101d654fc0938b870f9e14a44308875026e2de21b5c36b2a5a2dfc913882f11022d9ca47851726562e1c1768aaa86d70dac5b88a8d13710dae0868d8514b620ac43487d306d62a6c5a684ad1b2a2b0459482ab1642))) (q (ReplayFast.packedGroup 6 0x5c0fe83a90b16252498d82d3259507f618982ff057607f4115848a84cf11ec7b98f0d08d23daa0fecdd5118211843a887a1068a1c5c17781b9037a38a2054c8c108c2178c1d484e3188501d66ee894f1649012e1cc847101521a1c0ef81fb00ea099c2ce81fd057a422c711804a857b22d4460846904d23774178844506be45dc8dd8653057a1fb400a860b22c10bc66ed88b51182118417891bb0722203c2488c8d200e0f5c23f91c285e316d402184791bb60af43f687a305e20d0a15ec8b5266a401a133cf6b1f2a296203ac59d03fa07ec0e481df1b8e30540cf8f6f14b23dc4379807508de3d947b685b50086099c408809f06ba0af42448a8e857b11146a88f4d066a3d9a133c1fb03fa3dbc7b886470c92178c1338d5117ad099e0fd81fd1ede191c32485e300ea3d9402185b50392077c244854909c656447a6865304ce0af439b92cb0a961c7c300861306ba0fbc7b342678632099c305867c88ff0fcc4cd84ed16ee3642238c399015207ec6e3847f08e20f6c78b447f87b63e7a054c1df015111ee4a7894287330e641ed905308e244921ccd2b121e10cd632983ee85d711fc48790ea815302a44cb865d00ee0cd2054c2eb015211ec1cc8d4e85d7265c23880a908f60bac1cc8f628cbb265c5ab83359a9e11c419a4327864e5892318c6f316922512317c06d1a62430c57e83bd119a51ca310d4c904e229fa30ec005260d185600190c28c1b06942b88c95054d10d60b784348bff15ec2de8dfc887701e44cb813f827e10ea2e9c53b0ba517ee64c84b31bc9176e7e982012075176669b90b288934f8c224408d99ae12cc04645d392763cea223ca19088d173e2ed85df070516ee3aa86b100be4fe22dbce0f1ac5168e6cf85918a1a52fa2bfc0d31ac513ae275854f222914be0b788928a5b1694300451f84ee00dc41e451d84ee185226fc57100f113661868271117512d601a85ba895700cc037449f8d9a048499989968907120c1f183e12361120e7fe83df1ff111fe4a7904708d243ca0aec13502b9118e880911d07ae3f3a226c2772d5910de66683e10d71100e73f88ef1122102c4da4397a4e6265c228846923510d26077874e867b0ea46bb84fa85ff1a844a7885085eb50d492f428b9aee0a2a141c067024d09d603c86b280bf09d402f8b6d0506017c23142c3894e12e454242b7801e0024037428f873a180a141c6490c8e16bc02f85a30d2209d602f82e90f55017e02f85f9085a0a3a09fc0eb01de2af202fc92700be09d41718231027e4bac36a86e10432168c17282dd0f221a645ad8079013617fc32e87e32a5249cc2588997089a0cac22883970e5a02e47ac427580be1b842d1823904ea0a0c17682e7037214b45ad4283856e0a0c02f82391bb60b0a15bc05f0472376c493821924e61b3403c8d0884eb017c11c85a3113e17fc10c86d50e76376c493879105060ada09fc9270daa017c09f85f10b46121ca9a413f924e168c49c8d1304f2249c2d189390bfe344c37086610bf61c4c3c8405f8daa249c2d1813f04ea017c49c861d054909d60be822112e1017e493813f0be22744109805f0daa1b8449385a30f8224b41108dd2827f084c02f85a305ea09d438b8437044605f411082ff25a604fc03c804b058509d602586e104ea08842d7966b0022001c2d18d4105850c867948f911e8a3be217fc21300be18bc67f427585ea249c11485a30daa084c02f85f104ea0bfc3178cff05de0b0c26c93b52c490bfe251822b031a08640eb80ca85eb08642d1889f127208ac11384a3031a075c75d42c3924e086415bc99724e6048436642a38c8e5482147c9272c4909d6341817d076102b605692868497166c423423f893e133a11ec195031a350c27c423783f6418a10cc23d08061b9c06485b70afe59d42bd86310b7a086413a8237047a0c8210cc219047b0e4c11e8f992c4908f61c9816c82ef06bc11e4085847e092c4ae8011001e001c975946705ca0ba416d85a50ae6073c17682bb11aa1e2c2f986f30bee08e46dd8de3051e37e49f684ff02ee137c042428f847e092c2d28dad129205b2125c24b044208fc14c89490b4a05b2125c2e9047e0b94158423f8b4a58920ddc6b125d505de1ae80f71bea0d7417f835d01ee180c3c582ed047e175c91e946702ee015c2e088b70d5e37dc38982e5129206ec11582e90236180c0e181a5054627244088b48847f092c008835d01ee369417486030db6204404082db04ba123c9dc835d01ee36943018221047d092e1ae80f71b4a180c4ae93b90ee208fe4c3867a843310b4b1241e1846a0064392843681ef0d7407b8107a866589207bc647046a00646b9878d06ba041c0f0873714d216944a480f70d760ada07bc35d01ed0786a19816c836709f415d4107a86a041a0c2c5570c21041e0b682e90c8e1cdc1868ab0820729dc04ec423012d026e16e82e300f2040c04e810715ea2f84074899701d20ab45b28c0d0216026a083c1030856025a081c09d05c612d404b8a7713da1e140818a7d0a3e0b744718a29020e29cc1678a3d047e06cc15684a11329041e28f8785095606cc1678a3c82070b8c1748103055a12c2081d4a50961027617182dd013a040c3f18ad482072dcc04ec097013a238c07487e308522f2a04dcdfb0f9e202440a81e10205025e04d8097020e412404ec0790679) (q (ReplayFast.packedGroup 6 0x3ac120878706ca2f2416b8c1e82eb068c20f806d17e62b6c63f80eb046255bc61d929310561f4c0728c89104e202441787e110261e1c1158b970c3e05d456d8c7f01d608c461d82d305d2308428c932882eb2d2c5cb80eb03f208c461d8bcf0562148caa093a7094205ec0bc8101043a05d411d81fb04d50cf611a81f90c0601b454a84d3182104fe20f813e862b348c58c42c3883e2c520fcc2c3067a01b40fc8235062a2fcc694865901de265c0b78482867f163c983843a867b0b0c173831583f214ec24142eb80da2fca161c2e905da07e411a843b083e0d1a099c1990265021649c805f010909b62a089da83b7530c0ed4249a34623d48da41f983f201b469886b70af22bf44e841f983f20c540fc824904620e0c11a812705d6102412b84b9098649ca12bc06d2186325a124c235012e07e4204806d114d08f62c2856d19d507e603686332bed042e085858683270b0c2ad40ed9f660f8c85540959df200be1f18f90801b169c924842d0432002404a800d0a7613242aa869518e6520c16e802f13a218bc1c78238805f373c4e8400d885a003426480ec801b02542169249001a00242d385310fd203b436b86e3098e1bac5cf8c87005e1a140c989d0805f10b407684c7173e1bac37180950fd214c4924800d001208642d39419003e4d2434c8e9b0f2216bc27e956904da2fcc0b28917118a0f8c34d81f90c2e03bc1248fad005e3e820c9c3bf0caa095a076c2e70d29025607683b3012903b607686eb090503b60769249001a002410c85a72832007ca1c869528e62db413082bf078239d40c9823d047d0afe231876f0e6247b481c833f1f2d08f62169649057e120a04ac23d0b4e4d247638be528323374924800d0012086400f842d047e1b5c37184c7173e025472282e1199a0eaa04ac14115ae0252170cb090a362b0a11fc5a7287251cc11f423d837a0b9c3b040eda49200340058009003e10b42d3893b12225924076943928e62db41df823d1cea10040c4875c85bf0f8c5e0426d8f260e3a10dc9130e66138c29c421184e2394a0fac2711ca62c4a0f1ce3d1f3d01de0368076837706ec247418f8f260cec96a822d1831055e8dc826522e104b661d8421148504ae31c85950bce22643fb812d1a323c5a078c6730d3e1294a3c40318062324463f850b1939039625392d8811f03c4072808f000a04ac1a3410b80be2622078c0e5011e0b7461e812b031e2b72072c00501ca0b8c1a380f105c23282078cc9901ca0b8c56e887d012d039604b80e51931023e64f80f1187a1e0c0478add000a025ca7480eb15f60d1c6df89971916042c604827724ed03c6047815715b9023ea74800524e613541768ca1193e025c0478c3d05be2f4434a852f0691023e04b86731ab206c4a3c88290e9222742908366800b023c64c830d187a025c00293bc811f025c078812b15ba023c61e8231055e0b9416782ad14be2f444648ca11846547c604408f81e204ac56e8097031e2f4404787fd098a322a0c7c09705d20b4c65084ad1845023e078812b15ba1e5404b89a117a209043fe8c9319161abc0478ca10e3a14a438888370d1214fc0c4818b067a1fe2095c09702120b8c16c82e7194230f46118bd10e121ff433c9633191613fc4b040f1993e063c650809702562f4407882e31af230f2078c12b031e327c04b8bd10cee2b740788157187a0bbc6ac82411056324c4098d1104d9063e04b812b17a2042456e80f105ca0b6c61e8c232a8a148c1b2412b85d2327c16e8c3d1ab220a444e809719420b9c1698add03ea308a072c0050bf5020e0d88083105622e443287d310624cfc031812a811f06c43be830b105e1f8456e808f012e024e2928a1c811f0d4c0d8877d0e420c2c414889d104e202441787e115ba267c4d183e31a4a024404780930e5e500c52f8705184601b411590c3173231d40c7821b1cba078c10882d3100a2f4407287ac86a732649df8096869f0e1c9dc43438bb63bfa19ac41f1b2d0c56a9682ea862701b417fcf3d07c60c8a178c59b1add0bae036823512650af611a8bfa851f12342e142678836049a036cdd900da4e1a12bcd390dd900c6018850483cf099c62882e703fa08d4176828f29361a546de822d24e643ec25e81e704ae1042147c5f90d8d099e72b8c508333334425d8198842f236c0d141fdac4a50443cc8235069e0e3c4e841778f260aea0abc1570462024452f415782ae04d41678c2282af2d340fe823114be025c0d482dd17a203c40ab87df0f7e05da0fec229173107d6384883483ab16542f240ed89ea03b4a1c84c51ae9073e41882d4832f024455c41138db21b942d387330b5e24043c881e48153167c49a404fa772013a03ac451089e358202bc21703a900466e3804b05d64544133820100ea015c08992eb2cd6088400880a90dba08b414740a98b7a23041ff80a913164bc2089c11308c20a6483982ab15be152414741138b7a1adc4608461032e073c0fa829920e602a411087710226004427083fd1ac507d60e788c125d659ac110801101522e744d441978b7a192432380a905321b741a940578f66171c9b4923d28ce0bac133820100ea230423086b700ae1bbc04f873d0ab206942728196839f1bbc18a82ba80af171c35b81f500ae241491e92ad28ce0bac133820100ea073c46084610752138c2a886970016) (ReplayFast.packedGroup 6 0x59e2e9816705bd02f603681f9238a021413880e7038e08ac10595ff0179082e02581f9061a12840738599070e1b7c01d8235061e172407381f900da47140428271038e08ac0fac1f103e6001c6a54175884a12dc6cb40e780da012c07381750dfe012c01d853b009600ec49d806d0096039c04281a102ea0e1c25081f511e60f8c130806d016e18120fac1f9061a00ec052c04b046a02920bac1f9061a0ae426a817483430cdc0af417582ea0cdc8394175800a01b496b891c81cf0214025823501ce0cf44dc40e780da07e4042830d04e2012c073893d0745039e0fc8085152a0c34025823506720c4c0938383083e2dbc4338b3a810b01b40fc803b03d2471418694a505de0aec3bd89ad045602140af85a928ce261407386550fe204fe1d284f30009039e115815f28ce02f6189804b0579021603681f9046a0c341158241010a13641898127009655bc05e835d0586107c1a9861f16762aa458f88a501d2414c78b857720c502f611a8127009600ec0028315084a2e0c1a48e3e814b0cd4093408583f20c3401d82ef009626ac29a803b00da07e418682ef135607a449f82bb1baa012c3b294a5238a1ac415383372d6202142218cb70d7a039c09f408580da08d40028cbd081900ee03691c5009607e4115817505d2529401d8085014a02f40368175238a08ac052964f1bf21dec11a87a1081e2ffa052c6b11742309405240bd810a00ec036817503f20ba4a5286b1238a1dec35e804b046a37e4b278da70e2201e405e83870e1a32dcb58813f01ce136405a8d3a81cf01b411a881b10da082c3208d7b01cd04fe11a8d28817b07e401d8df902ea0ba40258085294a1ac46d38235003e2ffa042c16d007701b40ba81f905d2529435891c50ef61e2c35e82db04561c840f4804b046a1cfc39b894900761bcc0d080bd03ea04fc04241f5834207e40368235016e4d14b0f85a506ba092c12b90531e2e22bc1e588c72132418c31b845d03e9095e12b806d1e5e09b6090911684af01b412b8f9f0242487212bc23504d22ed432686551a51092e03690331f72048477f41a183f201b4a4b922a817b0ba401d81f9294a02f40d0808580da0b6c11581f902ea1bcc6dd86b1238a08d40408005010a145449b82a6834301b416d82e903f25294115817500761bcc358894903d247140258235027f112c0d0839c817b0ba439f803b02ea07e4a5286b1129202f4115878b0d7a1c8411a93452c3e0d7409f8d6107c6092a0fac1f513b1092e0fc806d016e3e8477288c71f4607d46d58fa6827f012c390806d02ea1af417491c503f252943bd873f00761bcc35889490b4a4d1412b83e3027e182c1368269176a092c3268655092509b678081212069095e03683e303973f340dfc1211dcd04fe0368fa51dd604847f240bd8b36165c1f18fd480771cfc036817503f20ba4a5286b11b4e06fca4b84a112921cdc27f822b0f1608c48e2804b046a007c12b82a708fa001c01d883f066216349ea835d07da02f41a9886d162e04fc2ec40bd809601b411a812701ce412445e8d610bb2206c73880bd0ce216c40e5845684af07e411a84d904ae0c4c093425785b60ba446b873f02ea07e4a5286b11b4e06fc00f804b09b2355c1ae949704ae0d4c0368f3d1caa42ca12bc73f00da05d40fc82e9294a1ac46d39497094213fc35e82310096190479e8b171caa1f64829839b20c506fe036817503f20ba4a5286b112920b6c11581e9238a012c11a815f28ce06866bb82a711ae23f2052c1f900da249c3758101074600140cc8f76809701b43da90c300963abc3c78235014a50d400f81752a5a2a3400285b706c102960258eaf03f202940af86f302eb07e41748c0a814b01b469880a52186012c3cf8eaf1b320a3c2df894882bf01b44d2839f0009012e118804a800b07e411a80048097012c9ae87590eb606fc39581f900da34c43da91c503d2302c071826112f61adc2bc9467059a2bf427d8911057d00160ba8004809707e40af952d00da0b5c15c8271009634c43da83470aaa130c204825704da0c4ca3381a084db01b469880a3218608d4a1a826c834307e4036839f06260a640d0835313ae0d0c1e591fd04023e0a1a9c6410d350d1e0368d31014a47143da90c32a5a08d49f681010eb625141a982a682bf012c20d817480970d1c0fc806d046a430c025800501ce101411a8ccb13a63112025c06d03d21ed486184ff037e07e411a952d05ae09f413f812705a6025c1af84c302be50d4166804b0f95057e11a815f06ce31a460e8b91188a316463386230d3e2e6a1b3c1ab1755057e41787e101d601b42ec83e302bd0d7e0fc952d00da0ae413f827d238a1ed411a93ed00221d6c4bd83538c5a11da1a3c06d046a430c569823500da1ed455a81f916222b3c0d88309104e20248618aeb1cba077c31191c50efa54b416b827105720a9c169869d172a2b1216bc2bb03f10906a4a81f882eb05d430b82d682eb09040ba81f9046218541a942d7868e0b5c0ba81f9046210241af879518c245a42508615046a31b4a9f8ad286bf102416b817500da430c3da8c77172606c440388a4868f09041a383530c2e0b5c2048c710362300a1a9c40918f10d1e0ba81f90462185216bc1f902ea08c42048615186909060ba81f9046218542048175046a22a4466810915b208c46368c71186a))))) (q (q (q (ReplayFast.packedGroup 6 0x281218fc019063d103600289ca828b00640a2440580321e821ffc0190e1d0fbe00c86c287cf006436043d780321aa21e5c00525b90f0600c950a876f006432a43b3800a4f121d8c00527590eae002857c873700641d842438032090a11cc0050471070e00281c2873300145094391800a239a1c0c00514510dfe0028a3486ef00145114373800a28921b6c0051455007600c801c86cf0014504435f800a27ea1a3c00513b90cf60028a00866f00145204335800a28ea18dc005147d0c5600289fe83cb00640f24313800a277a184c00514410bc60028a1485d7001453842df800a299a16bc00514dd0b360028a448587001454942bf800a295a15ec00514850a3e0028a62851700145014259800a295212bc00514b9094e0028a84849700145324241800a27b211bc005140d08d60028a7c8463001451c422b800a29ea106c005148d082e0028a3c821f001408741f9800a29ca0fac005150507a60028a9083c7001452741cf800a289a0e3c005146106e60028a0a83430014530419f800a286a0bac005143d059e0028a1082bf001451b4147800a279a0a1c00513e904fe00289e481ff00144f140f5800a27da073c005152d031e0028a988183001452440b7800a2932053c00514a1029600289ee814700144f54085800a27e2036c005150d01760028a5280970014516403b800a292a00cc019000b012c01d81b903f201b417582e707ce0014605404b81ce54b4025803b037207e4036823504560bac17382ed05b207a48e280c10cb25234694854d014606c418280ef17f65294414805d113a02940428dbb014e03b4046820d17d21ea457440a580da00ec11a82eb01ce54b40fc82ed17f6017432c82e71a5203bc025948d0942131c05b80a50de6031c1a985d8800b00ec08481b903f201b43ca952d18c22a3439586f322d2001412c836d0ea20d82073c03b05f607e206bc9270021031e11a80c72a8633d2063c2350ffa33f205ec6b101fd029e01d806d01ea1f5401b933316921f742b79562810b01b401d81b90182029c8e281e90a9a08d45fd81f9027e021431889270be217dc06b80e70022525c43d40b783f21b7c03691c5007607a42a681b901820294051803b03f203d41b48037266615bc35b8bb1294902960fc86f1098e1bac379806d007606e406080a7238a07a42a6823517f6221c4b987f1014a15fc0b78452814b01b401d8cdd033e0bb4681408580da36941ce800480970c340fc403b8456012c05282312ade021411a81270b9600ec161861f083e2cec68688a4814b02940fc8235010a38b405e40a580da08c405b81f9010a249c0af827104fa029435e82ab045602f4975840f018e050c77c95f319c9050e036814307c6078a0a1c06d012a0f8c2348f16818f01b40a3922b0286031c1f18d650d263e7a0a3c06d028e3cbc2cb8f30828f01b42cd859f1f3d050e6728ee71dca01cc77640c780da3cbc78e8f311e3e3c6c78180c71e490296036805d014a08c405b81f902be09f41388261009655bc1ae8085124e00ec8e282b9028e16941ce801104560cdc080897b0d3a050c09e92bc828701b40a18f7082bf029402e823102be02f205bc0a500ba02f405b815f80da07e4042822b124e0ac420791c50b4a051cb2585f10dde00ec0f4804b046a0bbc38b89ad12a210e41298655089a196429d8d63075902de042806d00ba02f42d2814703f20aac13080a506ba02dc11592eb02be059c09083e305e23f320b3c1f904fa0f8c7d181fb1f41057e0fc806d010a017405e85a5028e0aac11592eb04fa453c090823720a5051e0fc806d238a08d415d82b904e20c6a0a1c06d046a29644e688ff08925364a5982f906121df40e740e783f21b743778927046a341414540bd8076012c0a340a580da00140528da5017a0e041bb8337139902f6052800500da21fc03683e30aa502960428005046a020402e804b081e169471b960e810b01b40fc830d010a09fc01d82ef014a07a44d689c0814b021401d813f076607e2042c03b009607e418680e7010a057c19c80a5027e02f42638143132236246cb88dd260e1ad454e4143810a01b401d804b0342174a05ec1f9010a06841868313007602f209fc06d027d029603684a106e60e94002408580da47140fc808504e2039c0e3822b014a050c9c0831300da07e411a812702ce050c052808505a6039c186803b238a012c4c8832b109e1abc21989a70dea12cc0758775165d059e03691c503f2021413880e7038e08ac052814327020b4c025830d2ade00ec67b8235024e107c19483530b422cea0a1c1f9010a01b407380a504561af413e922b061a09c401d800502863ddca338cf70179050e036838106fe3c547ce8f4f1bbe3cb205ec005009608d409381751c7d02960fc830d0076012c11a84a1014a001405e8127084a365a05ec0a500da08ac8e281f9010a09c407381c70076012c72185d2814b00ec0fc806d0942021411591c504e2039c0e3830d017a02940fa8f3c817b0e1c07381f900da021411586bd0076012c0a180bd0ade3a5c29d81668287039c26381f900da47140428271038e0c3401d804b046a0c3c25082d3045632a40a185351e76049c6c48d970c862c9c983931d153902f6025806d03f2021418684a1238a09c407381c70b320e1c11586bd0076082caff80bd13b255f41db83b5212a) (ReplayFast.packedGroup 6 0x17c026873512250136344868301361cfc6c0868b18721fbc96a82ed035601e4a20804d159906ae1ff89831aea58e40059623076a49246ce415b80be2e9a088c4db0221026e345873501361bb43c582ed02b60ea4357891308be49cc03c8af101d2265a0adc73501361bb404ec73f1b25026e04d86830d120edc26d809702c2026c176815b09fe06ac1e5868b0d121a0c1db878b174205f426d809701761da422f87870616209c404809d0482092c72e81df09621bac2b081890316599c153820b038a08c204ec6890d06136c04e41ab8d121a0c1db84db0cb1056e04d86830d12136c04b83b702b605861068417187d056e24486830d12136c04b868b05da06ac9b2882f0fc20584210815b26522e8409796670415058624486830d12136c04b878702c2117a244c6830d12136c1db82ed091d117e345845f17c2078420f809683c31a0c34484db03c2085222fc68b08be025c211838088bf1a2c176807907022aec39a86830d12136c48986ed03fa207a04dc233013509ce22f827288931da42e24045831601121b0c94b1f3d01f61ae8360805300a403e41d183a212621b8c5810a3505560aa8d9080d30dc4034443380322f62013c777004d10ae15f842b18fd0fde68084d8866f134c00c8448862f2a045eb42bd96160cda154c4230579098e8248429084109662a88259011d07be49788ce836707bc11c404fa47a013a0a4c30d096104c635783c08257196c72741158dda04460be823881a701e4210803c816b10241664071906610e2035c6250865010624f9624806722547d18fb100d63eb2017d04d1f6642ac84890a90082417a00cc7d1003201c47708d8d0d9e006403886cb00060e8c3e88ee11b1a00cc1ae82bb04c248ac19c863921f61ecc67b83830e4602c405c802e81630cf4433836680e301c43e8823305760ba42fa80190c52004c058968d02fe15940c5818d2d8202d408888ea816b0fdc29740b1816201c43e882331c820aea058c0190fa201c411982b92c2a0aec0619287016233040ca818d0336214c2b2852f076a43ec0a48919016a1302038c01900e25a342fa87d10c52034c87d87b9068a210c2f18cc10a5e0ed446c8c5481a70064939407180321f44b1280c3250e33040c6845d0aca54743674019803202b408a40198c521b2c77087b1042a00cc3e8801306ba034c1c3928719824ee4098819b00321174267807117ca24ec24182bb0572188495085ab02563bec1f18f96825748ac31c81b3223a487c100812a836734ac1f1869b0a1a4042069c6cb1dc21ec431482150fa2133c09883451ad2330400181e7160e05b2019c263036600cc3cc875b0fa218a400984ab2c4a192406983a30f66577415440d3870e11fc069813085531f446c695f924e5098e0d980372c4906ce019879b0fa206ca019c7d10c52192c13182a9006600dc927831685531f4492787d10c52192c00985f5022208cc13184ab062e030c94384ed031a066c068853f0aca0a7c87d8738815b0aa4056839309861e6432385e307cf400c6a8816c855302b41c986f3099e12242a483e71a0605b2056c6f3168e0e4c70e80ad03b7076c2a983e31ee108be4f083db079244da056c6470de6356c70e8263072600e410c859d04c20e342fa85ef06ba1bcc15493d90c321e6413880ad20064af4419822f0f9656e40fd840b192d0f865a88063051d098e44d816d292e58920edc3dd0aa500b601683e3005a1374006873f2692169ca0c922b033a007ca1a826303b60f8490f4263805a003439f85a728320f847cb41db8172076c1f091ec83b70804334840900d100b626e800d17424d242d394192456007ca1a88df005a3ee480a903b1dfe0d0c7f7826328a6076a016d43511be003439f93490b4e5064915819d003e0f7c016835320223bec286c8f308051376006873f09ba3f3c1ef8fd289bb0f8c006873f07c24472136c26d20a50dbe68a83e31fd63ed41318fce81e70864079428b844208e212cc4dd0812096211fc41d0836071a0d4c50d1f3647bc1b7850d243104b61458a9f163206a416982dd05d22cac599815d16a1006600c823e800b00140964413800a104a089c01902250c960028324804700140114559803239d2056c0190159122e002848a8137001404d4137803204da2a8c00514d9040e0028102863b006418e4185800a06122a6c0051c5d152e00286108253001409444b1800a12c229fc0190b6514d60028a0e8a5f006448a451b8032247a28cc00519750676002819c850300141404515803221220c8c0050321144e002876c8a1700143744505800a36a2032c00500c913f60028d0e89f7001455944f5800a27a2038c00500e113b600c8e1e89d300145ac44e3800a194226cc005145d134e002883a81bf001406f449980321262265c005175112f600284ca8977001465a44b3800a2ff2256c00512ad124e0028cb2851b0014146448f800a2b8a246c005188d11fe00c8c7c88f700145ee4165800a059223cc0050a25014e002805287a700641e9447780322542238c01909f911be0028a1688c3001443941cd803207320c9c005032503f600280fc88af00646e840cb800a032a229c00517b5114600c897c889f00146de444d8032362a225c00509d1112600288f0888b00144a0444380321c5a21dc00512c910ce00c897688430014471440f800a)) (q (ReplayFast.packedGroup 6 0x194c2cf86bf1de600543f640a395da2b1c5778ae5121a028c485808281130f2c205809b011203d40a3808b0149026e0cf82f102ea022e25795788113102c1e582f90c46028404480a700ba0cd40608777021a254a044c0a105f2102c1d38d85105e209c426880907e239740218319032600a60e480ed012a07ec01481ca80e300cc020802f04fe09c417482e7046601c423087990296192c071862b022e379c4618c97049e102c1a3833d2a7e08da038c0410466000c01782e905ce0bfc315864b0f3214ea019c1a30f3201040178271046600cc15580710f62192c3158a7f130225ea038c22d008200bc1388033189a0aac0d1879904fa08cc001827f286659d46c883bf001e005c2338a7f09a236946f185048067068c020802f04fe038c01981510bda01c2019c22d0356010407181a30f3200bc13f896f0d5a01c41c787b700120224045811d066200cc0d240718082191c2f980708083010406c809b0252577204dc62b008204a404d40d9805e0ba416982e70466589402084610f320e3c32585830796002400b862b0706492441f8d71050a15cc12f8621049e325c2058237067a03c41b34041820e378402040338aae05b2017c02f01b2041c01940d981b200ce019802f029a026c31595692bba116472a8996829b00bc094c059008f0c9c02340d9805e37840178040806700bc01980d903ce0106b1285f50726010206cc1a30f3206f417a9624806700bc0f380330137192c3cc84610d9a08b4aee86b928ce0f8c05c82490b2500ce01781e70c56471caee8f8708c100be11982bb05621e4c358892d077e1fec11982bb0f260ac4358892d077e005c6ff8177005e15d45c792910ad2273c0a682ee805f08cc15d879305621ac449683bf001e00246ff8287000605dc323862701365174924897309e6068c1ab85050aba05c442c84e1005e0fe41f180328137189c323876504660aec3c982b10d6224b41df8089002e003c0048bf91bfe000c0bb86f506ea03640df809b127e05c417f812881371054294809a81b30aec15886b10dea24b406c844509f249c49a182d91ea6152c6148330837f48ac31c8e7121ae21b40ff881b29ca34ac20141bb811206920bbc233045a36b40dd8177125906ee11683bf001e257431585eb10a901060209272835707cc4b181f083430194369419785760ac42f988572a66136a0cace1924d5046e3c982ab1a890146026805080930bb40d18d390865011e01a9627233500d6366874702361af44e88c6f24e600d403b84b511c20adc2278049008e065c0d092b904724ee40ca41a1a1f64db40114197a82207f43d8819682371b344e8811b28221ec419d81fd24e6065e6378035056e0f0487d411b806a046c25a82b7089e0656065956910324ae411c411b98de4ee411c92b92822246c1d840d584d2265a059c27700f1020604082330919020616e80b3299208cc0e0879d010206540cd8d53053e0a9430187630cc62634167825d0016588caee853506622692040c1c1016624c411982cf0236344c74180d501021bda08dc0770c06577429a80770c06577413340b3846607043ce80b30bae0b7408d829b032e06ac0ca94b7058a38ac16585731bde088423e850b000e06820d5c1c104660b7408d829b032e0a7405985d70f3a069411286b7043e1d942b7850b0ad2002cb1181a1a49607ba0cbc0810b7a52dc35b81a4823708cc114811b0376180a08dc19100ee0b9417182dd0166175c11981a1134a023c08d89171a2e1ae40cb861715c1065e0488617051d046e08d819706e5068611482dd04661e740c885ad085a104465c848b1c9a3d7a08dc37d0d722c62059c1c10f3a0b7493b811b0d760684163866710ba02cc70841a1a4ee046c35d83a9044a1704162892283230b8c16e807882d7013437d415b862e164208fc4230cee0682074c23f0836107433b80e6804f1ddc34f8681004e232cb3288610c761b22014c0eb023e03a401487ae829713240b54051ac9e1014701401bac92163c028801b00f22adc26481330296056c0c88bb71b61064626480030749056e6b0867900ba2b4462e8091094e3eca0a5c0510992013473040518bf201440a58539080a163c21c86350471052e3ca84c900a2497c0c585f10bee14a418f82ef0b1e17dc36e843905620edc31a82510ed60a9a028c5f900f22adc09980510a52163c4938d610cf2331c02e4051803613243ca858f0bf21b746ff860f094e124a00dc079156e13243ca86af10c601442fc85f70be2056c00d85391bfe01342c382b12a6222fc1e7401b8a520bbc0a584770036121c45f80110b0d014603c879500a20544026886309920ac493583c311d20f3a0adc33d08162cd2099c1331786108c1bb413386ee04cc20e8bbc82670ddc00c840b177d045630d821c81ef06fc7d0409b85d2026c250878b05ca0454259819101ee236a08ac2ed009a1e2c4e38ab9179e13fc28387410e222f3204dc2e905ca0bb4250811509fe1cdc04d81330fa20fda099c2390c6a34a208ac33705da01e4263804d0f161d042028baf2c5e11b411c834f1a51026e250804d2c9e1fc427f833e809b017c172873503c21a0c3448115013a01340f080ca809b0fbc4aa83ef03c201343c587351226360404d83a50265026e11c9249000e37dc251404d8e7e0134a0d816c809b01346e3815a809b) (q (ReplayFast.packedGroup 6 0x128401980050086301c46183a3079a0bfa021c01504660ae41168029003212841388100808300a400a82ab136e0abc3c98019094200ccb1783a30c961d7c03540298466005415d8033184e00a400a82b105761ac43c9804107aa006425080331cb60134001800511d22f14024804d0a621284474926b06561e44170807f0085012600c84a12da5010600a82bb0f2600cc0208217002a0aec3c98019094200cc1588e5b009a144c1774041802a0064250803300060e9400a82bb0f26006425080330562396c02682ef02fe00142d388e9008204ac3d24041802a0aec3c98019094200cc1588e5b009a0bbc02093491d8e2404021c5a703ca197c41f800706e1010600a82bb0f26006425080330562396c026857b138100660029003002a0064002860f033a007c021878d0f320bec0204043800a330430780332c5e1ec400a830d00320aec591864b05d20b9c1698041008613fc27b8910808701043138019002a0c3415c80050d1e155c29c804313e24f6421f843d0d6e111a021c0050d1e14e426b8019002a01ec9278dc7061a00cc31c80430816325c05182ff01221f241a184e507920ee47d78bd30602408a021c0151b8e0c3400c82bb006618e402181df05fe0e0c1a3833d1a6608da021c61b0086029c039805d041a2e6c19a404387960c14021831302ea34cc05d4043904e202441587d3022a39740c082d7014604ec1254041800a14ec49d868e803300cc00a8793008601040248019098e00a41ca962f0bd6309c23084cb0c3611bc17f81df1a8a046c156844b09c63a8c1828827101239740e787fd05bd012602180458f2600cc10b4043800a010c264860e8087010403b80331dc2005400286eb098a400c4df8331065e002c2b992f10086001c01980050bd630c402d404380ee00cc03e84fa808300143074033806617d40208015015a15940c480050bde00a4b4686470c9217e495c82b9018641cc4bc8471057605fc1b54041808200cc2fc8029072600141ec4041802a00cc2fc802907260e248398d5a806750cc014c005200500564e88005802a00640028107000a005400c80771dc200a4aee83f4805308b400a8019000a00a4250818f1dc2046496b4029802a0064770802900ee00bc1fa4029802a3b8400c83f50052005400c8ee1000a01dc6a68049002a00640028077086d00a6002801500323b8403b8029006657746a68437003e005400c845d0a760cc49ec878d0e6e001c4b54033802a006477083f48053005400c8ee1000a01dc0148d4d07e900a600a80191dc21332002c0150c5200a42f58029002a18a410a87b1003208cc770800507ea01dc31c82ff009e1ecc14b896d09aa127430e8f771912327412b899d1332020c64d402f8952076c10092bc805308cc2e58015003201dc3148029045a264c01982bb04c22a5417d8271079600bc34e85b90a5a076c3e592bd03f604b41c1841d011500ce3cc80150c52006421c85ed0dba1bcc2f9861324be14540c5818d001e0f4c1044029802a08b44c9864900660b9c174853b005100ce00a862900320aec15881970bda1b7437985f3032a1454004800f002e508423f4005800a106420e80b68053005400c822d13261924493862904e209f4014892d075200bc1eb86f30cca0eb4274402f81c627c44bd8d3f2cad00a636e85b90a5a05b200ac02f008208cc17383cb00660d7400a8043005201142e585f50bf217bc3248833015a15242ae869d08960154abc83b2808b011400a8033046600bc020800304fe1ec4029884108c1014e0a5928b1b92038a022c043045a01141df800f12ba014a022c22d008236b40218d0500a5010e0198041005e09fc11682e7046632bc54a80e3008a1ecc9ec94e109de070c0214029806608cc01782e707960104001827f045a0ba416980290b96102c02982ff01120d1c19e8167062a0d7c078810d05e61df431180a112a5014eb178033008208cc001802f045a18ac3d9811b0c960f141d140438376014a014c043074e00bc020823305ce0b4c174827f006601c400a83cb000609f4116840b00e600a4052869f0d4e03d415580fe80e7030434f86a7014e0aac0af40298ea61d243a28d85104e20a440e889d0052067c1cc830907221a943518135258a149c39788d311a24de2014c82f109a00a44134043874e00bc020823305ce0b4c174827f006601c400a827d04e208b4130840b010a0f2c02182f100ba0cd406082f90c4602842938709026a043469e87e7111a0f8c3ed8777223a488c85791871be601ca021c0850796000c1798d85105e209c414884d103a227401483990612026c3848135258a149c3be872f0bf24de4961911a8053202405083f11cba0c6402181df05fe17e432480ad0aba043c0144085862604fc042814705f2188c384877d190a3612038c3cb011203c406c807081e31a7c1c180d982961182044cb7516720d9c596815d154901c61c183cb01b100560198233005e0b9c1e58041139e01c42e585f90a92038c34e86bb002a0e0c04480d98816022e19e808b06cd022659a808b16a9005603886470c92273c01985f5008217e407184510c0e152435d822d1b5a1a7401780ad0b960d7413e8233000648ac17383cb04fe09c417482d304c218e404480a30bf2172c00a82cd05ae022c16f401580c602440ed8d6519ca3ba477f8ee70712) (ReplayFast.packedGroup 6 0xfc045814b0002016c06c8061105e1f840488093012d01860a5800100b61df4b1d808a807f052c04a811d1992027400081c705a2218c1f6814f06ba022c0da8303037e0c2c41588b9007e2f7ca7c84b90ef2115201fc1b5061620ac45c88650fa612bc086933f2cba222c43393e91b0600fc03085cd06821f1c937409d8296025408e8cc905a2218c0008bf115f62f9a04ac04b03d2023a045c04b0115021e96a805f19e102060ff8076807b01e401e404b88460e04025837f0002052a025c04b05a202040a584c91992108403c811d0c2e218c85584a706d902060f483728097108c040836d029600041bf861700960e0435e94f9094a5532025c00106fe185c35e84a107021484a7c8217004e1554025916901a502060a5842303d20474431837280fb218443a8480807b071401e805a80eb0f9c07c40538fc6064411481bb05ba014c4cb81e11191014e1578053294901a6251802880a70ab42dd84c90101002e2f081f0800b0dec8cc40018002364c39f800100a60ba495c8005012e0424005815d0846106c43182be8017025c21181f8800b014c00080050f1e497c0c582e90212364c0c1812900161da4034849b00ea01e45d9809501da02e421040698882564422e849d018601a4435860e80d301e4436881b07920f8c32081c51f5d002e00080050f1e364c0c1812900d2110434b88d90016169419883a309222522034c05305d200040848079257201a493582b5072d01a600082e9021201e4029839700d201d60c9842302ed01a600092b900a60ba415a80050f1e497c0c6810900f2364c0348851052a2522034c07903d204740a68401071203b403a81c480a70ba4000810900f2060c3c7805300d2161c4d988b3072d01a61748001257201a4730407580f201d4211842101d901d603c80750e36108c2104069800a014c08480011b261cdc3c7925f03160ba403c92b9030604a42e5943307121f7421c86dd0036592c00380090c361dc42208e4500ae183c03a80690772585a034c079038a049c78881fb20b9014e00082e925721e3c0c1925f031a00140298e6128660e243ee86dd001239141fe815c80a705ac37c94330b4a0e243ee86ab08ae00241de89d0800b1e3c00082e90212364c0c192b90252001402982bb2c49014e03c805320061cdc03e83a5073a5894015843905620fcc05540538d0e191445a846508d200b61f18faa800b0274000c12905d204240008149000a03cc016801f286a0324034808f0986014a034c07924561024211835308423c5c84990b30bb201a2029c10900f20b6c08f81c51ac2014c1688083018e036401981350e1610c4291808680a719dc02a80530176010c0d38138823f01e4211835308423c5c82990930bb202a4a1640f3800a0ba40848079029200040d6871d044a1a1c261808f023e0532064c2e90f1e14a438e85630192169c06281890ab100160a4800102520ba40848079000a06740f080f31ac105260a4841b012d0526000814883f30e041158241041a384c0fc4149812e1284174810908460afc11584c30efe10840fc854502920832000c4c9000201f604b841b012e108c15f400180020ba40848079009a1c74262822480030ba40848079009a1c7426284c9025250cc000801f088201f404788c90e3508960b690030aae03e41f386570b02248207cc45b07ba0f8c07c412980ee07fc95c80030251087605a809a842f1a54a7c9222842b01fc21180a684170ed417285368413397c84541ff9b8e395a056c0ad0816026a0fac1f5099507560ea84ca83fb225c12d40ef80822c0c02e40db81de129c06d406b82ea102403541f58236149407e41f38852109416141f18b9e049a074cf2d0c823cba002c00501d107be002828283d3001411f41e7800a0af20f1c005051506ce00281b283c30014131408f800a023a0eac0050825073e00283248047001401141cb800a0c3a0e4c0050aa1025e0028096820700140814127800a049a0e3c0050a8d071600290488383001428c41bf800a1ef20ddc0050a1506ae002838a8353001427e419f800a09620cbc0051615063e0028dc081bf001406f4181800a12f20bfc005097505de002884482eb00146634165800a124a0aec0050519056e002848c829b001423d414b800a05920a1c005127104ee0028478825b001413340fd800a03f2065c00501950476002845282370014203409f800a027a08cc0050a81045e002840c822b00144084107800a2fa2080c005263503c600285fc81cf001430140d9800a2afa063c005177102ee0028c32815b001462240a3800a07d2050c00503d1026e00281e2811700140e34089800a050a042c005159d020e0028bec80ff00146334073800a318a038c00501cd01ae00280c680b700146004055800a33ea029c0051a0d013e0028d0a8093001462c4045800a2bfa021c005161d01060028c68806700145fa402b800a08e2014c0050a9900660268766802b11ac6098508800b0054014826100860abc020831d008a0014173812c800b0114014801500860abc020831d00663b844db86bd04c2006425080050c72056c21689c3096e366c2a781a9121200ac2b581d4808b010c0198793003212840148015055e010418e8005136e168c21686f50d561754198800700162414978805a8083010c02080450087005411980030032)))) (q (q (ReplayFast.packedGroup 6 0x1160528045082e2b92048c77d061620ac3e982f301d6359c1b280e502f605e418d81871659022e26580fd0a96046c0d2812f1acd01ce0c581d709c603f43be8307105620bc3e988810fc20b9c0394085a8660e241c9802b2772002483982b905d222240c582d303ae132c07e82e703ea1df49df81d502360d940f34077a8660e24015819b043e021403b888915290216a24943307260e240158223031a4ee449385a500660aec2f886dd03ae0e6c03fc093099501dea198393071200ac10f819b031a4ee400485a505ce0b4c13882e907963614415882f0fa622043f0807303ae03c49f880e280e7132c0ea811b01fa07d40728517265230b2038c02b00df4ee4065406b8c2e04ea02ec5b9155a17fa027c189127d00be0ba802e804b4d140b6801f00f2013c77a8025094203840dd822900360aec15881cb0dbe01742b88055044609ca02ec00909c60c1441587d3020a365202acc650ae1013e012807903fe4d140b481bb003631541c980370cfe4ee410f81ce804b01e4b1a802480870aec05e82b0804b00cc03b93450086013c08a8363011e167407082e305da002409d84851056204c02a826f07ca1b4c30b802523e5015603b86790341013e9a28c5480874d141d78c54808354cc0be400b808200041ae804f001607bc03385cf07060b74004804302ce12fc0d895a10ce60192021c00b085207ba005c00b05ba013a005c00b009e0d7403b8041000200240e381b10d9a0c2c41787e100aa173c09d807105f60b4c02188f7017501561ae807700160e0c00480410d9a013c0d88001038e223c0ef8a9503620c2c41587d310ee094c21480548017013c130835d00ee039c0058f9b1e5a017401582131e8d01761ae8077061a1b32027c04906ba01dc42a86cc8093019c096404186ba013c005804106ba039c03b8ce31b45010603383f4807f00cc02d89c50076000409d834900c900ee1b08f1704d23cba017c06b05d5006e00b801b045200ec26181ff073e0ce401f8423005e049a01fc0090162219c09180a28077132400082290012130c250804100e2094c11580db007e00ea020c4c90706006c0ff806303b5006e11484c909860e1c9dc801a807703d40458070803700240ae817f15f6059200bc38d277205741c693b90992046404f83930432130c80183bb077e005c978816d0a5635c407c400d817203a2004c181001202dc21180728013002400d800c804f4b0c8b1401b88360aa2006c009011e107404d400980020274004800d0036218c0208027018631aa013c9290846029c01d80c1041a19cc01340418136010403f81af012e19cc04c401b80ba02b2006c0091992000429c96488013012400080d3001a218c04286af013a002437e8151000601bc346801b00f20362037c0490002034c0068863010a00240a886af0dfa1e5405a806f03d610f464786991bee086c15587190f8a062c327406f8002034c006804910c6021435780090dfa0544001809d1e7a06ac13f801a8013012400080d3001a218c04286af0f2a01bc00480b5013a17dc2f8831f1bda0ea404880ab02b210f408840ab854221c45eb8ca703f608ba048c5f10bee0b04126843d191d021604e8215015649ac21780c9010a03bc06380eb012102160a38085082e2b1a048c5210ce61c5423a85dd10be026c04287c30fae018c0488dca80df02d4024800d10c6035410a806f013a032493982bb04c200ac109832100c6087206ac04901ae003405a806f01a61abc17e810b01aa027206ccab70356176206ad6491c16138406a8bd700c6083206bc7dd2492054206ac0d7074902ae35e80aa816b0124431800d000e003c1a6813129c20854055c0c90e7101d61f282010da5017621180b48093034c000809d00ba026c04280410092018c0488527012e03ac253812480bb000403a842300b901d603a8795001a027430b802b08460304055805908120b3431a855d00261ffc2738df7041a129c8a740ab81a6003405a802b0f2a0f2c31a93b90aba1ffc19c84e7041a15d42538a3302bd01d6069800d000201d204cc09d01360104024806319f101d610a809d125203642ee80c30c2e486404f884b015648741698673183608344bf8ac90132312a006c4c9042a027400080d3098603642ee802b00ea0354254800d070e48949dc815d0ce603ba06cc3cb012e021402089590091035604e809f02320e4c10c838d07ce400c9dc83bf1ae203e404b820d199e312a03ac02b0986132406980010356035404f8119072608641c6807520064ee46b883be81ab02742648215000206ac01580d30796130c06a838727720d4c077816501361ddc3398df081ab400c0ff84c907c61ae415d827d28be091c22d40d3837a14ac3e282150a561af4241852b028206f448c82ba819312e4063c161012d030e02e8ccf18b902ae01982bb0cea46e49a391b4813b0cf404ac423024d024e1a480fc811703aca9f8d83021a01b2041d53f01f90016366800524e5002e35e800a80fb2e944ba4061a1ae206c1c28850809f07cc027842700e1016e87180d52371014e14284110065012e2078126807f0b9c019403d80a600040304033829600fc09980530002012c02d809729f2224c27f92b909420b443ce81e9023a023c4318083007a1a7c8b480330e0e10c4465872900fa0f6c42d847280c31a5413a403f8096) (q (ReplayFast.packedGroup 6 0x174186802b006e01dc927405d80e6249c02e4073861a00f40238073012201eca2f809317de0e940ad409380e601ec0268261061a001417789ab122201641b74075808e01d2048c03d00e60c340158261008e01ec15886e505fe02362d3812b12cd0176002805d10da35841328608810712840d480830995021e02380868117011c33e913f041e3f6a044c3870036072c2a584f0810f389c79e820f064501f6186854b059101de00294a5292a1fec358824300a901ce0028047103608040b9403b808e00ec366406b808e0804366405b84c200a4109804700160d5403e8907055648f49618e270079016629c80010a65013e002804706c23e6c78b8f5128b23e42020c005008e3c047728eed28b23be201ac0050822017c1e8402f800a150c0ab83e9115900563dd8005800a197c01a802e800b005401a8033000a0c3402082e32d59005601a80150cbe00be00289c1009a4d9a00ac04f006a0014009802b00b20ac414a82930522005401b80d10a3e02bc40c8df90c1a33bc6294015809e00d41588291000a004c0238015009e00d41588291006600140098269005d0166002804f006a00cc1b4808b008e004c02c8269002b005401e4059802600be017803c809f00d401980050a3a010602d899704d2253201ac00504e2098400982dd0056084c01a803d0077011c35c8201236a4b0c8af402f808e00ba013c047010a0804013402f808208045354005807609dc00294a5000a0c34015803b01a2125413b8025008e0a4c14884a3009e0b642b882bb04f64b6c0ca82230af610e466283a1005d013e059803a805f396c3ca81a2800b00ec13b802501a2011c0028311059e08a4171827b25b618fc2bd8573031e00f446a92a11c29001601d8277004a016491d8d5f273a15ec16d8005005e011c4a3804e800b009407081550df600145ea895e80b300ac01d827700d600bc02c406b843e0a6c26f4059808e013eaee803c800b011c366804f070a001201dc03b00e601640238927074a01cc01d8279294a01cc01d892700b22e840238291007a33dc1918f3d07d201dc035808e80ef011c03383791edd01ce01d805f008e00f435c807300ed016601d8ba1017e016401d8219008e00f435c8073808e1b3410083e92369016601d821900ee00f201dc0892c4a09c4019830d011a0d74039802b010e00ec02c81fb0a1e0242043d625061a01cc13888f880e702341ae9625011209c4019804700e60e84956803b00b208040fd8086811b589404482710066023401e803b03f602442e88142812331241348fe307d2456a046c091011e5894186808904e200cc11d807300760164100801103f600ac00484851056205c04380dd05224ab410f8497180a4e5c63d4087808e00543b9906080e70244b1282710066011c045808700e608040464073811201cc2c44091ac4a02241388033007a019c01dc04700760fa4661408d808209a400a4089ac4a022401e408b861a09c40464089861a09c40198089040207ec01582090a1e022a046c1e3246a08443f8408ba28209a482d4089808e3c341348f7280b301642c44087808e076a042cef11ee2083c7a14077808e240a039c16d200629d407c406d818a0134474405d84d217a202cc0cd07d222d2029c08d0c2e041a013d1e3004e402a025c20720423612023c0591b8e011a01ec127007a108c093841f037100f6025805305c600f2029c2dd0097025408b805d0f2a00240d88053005600240b380df0652499c02587010c6a4ee425185752479017604a805302ce00241c181b1024e4a4c414889d00ba037c1948e1705b20c5202ec00902ce0d1caaa823680a7000408b4023874643ec1a28022809f49cc0128996808b0b740154041a0a241840fd8f14805f5894009c5a5002603c4080809f054600bca1983930712504402f80410066013c02282cf00ba014c3fa854324e61f5405c834b021d0116a198389072600bc00985a5054603c40808044809f4ae4022c02b2772089c939819b261a0702020c5a50026040408c80f1054600bca19839307120b4c16e82e705d200ac9dc822703a206340cd8739261a43ec2af80890479004e017943307260e242d2805f031e004c16982dd05d20b9c015804103ae4fe40c6822708925124029404180564ee41e58009038601040ea899680834ee401b80fd03ea132c1e3958501f6087c0ac81530089004e01794330726169402f818f0712504401980410196045c9dc801307f600ac0dd895d026e0b3c1888d1f041657dc36283df1719010601794330726021c00092b903ae3324027802b005e50cc1c985a500be063c0eb87950b76063429e81fd044d00be186943307120e4c01593b900125124493802f05760ac4020806d036a0c1441787e1010a01cc03b408580020bb402881d50236065c27f932880ef0bbc5f780fc80831bbca1985a5088610e44b3804080db50cc1c48393005e0aec158892b006600ac9dc80092892249c039806d0002032a036c06d0ffa08d2039c0330e420d241778bef099500be03b802b0b4a00bc08082a3044d00be042807728660e241c982ab05d200ac9dc800905a601cc173808b28e200bc044c3cb001213fc0ae80458efa0c2c414889d1056205c3e9883105e6024402284a712b6024c09f808901fe1c2470b85110c7a0bdc9cb828905a9024e0318aa1024d) (ReplayFast.packedGroup 5 0x384135826f047619b46ea893f19da033a016c00b04c20c3401480510056087c0f194a505221ac414b80270dca592403e4029861a002c130802918a60e94015821f0acd00a6186800b04c20acc14c923503c62f1c013c005001f06dc1f1886c8017003c040800b045200a2005c00b0079008e0028f310e4e3caa010c0051ac21c9c8274017800a19041f18fd080170024007803305d20b9c6c2882b1002002c00b81df05fd005e002820300ce13d41f08009094254fc032400b80660b9c00782e90056006c00582ab0ba600ac91e821f044201ca005c03305d2003c015801b03960b9c13e8271094224f400282b90012361441588010056077c10f800b08762e2c0d98203040a005c0a2831f065a00e200bc06305024c1c1d585dd01410036002800c802b001401190c1222a445c79480211f9900460028d5d04a9003e6e3803304fa00143e6800f07c60014136400f800a3e840908fcc800b003c00280110026017c0174011807a0014007806b002a00d49a48e0d18a9003e0078013000a5892007c00500660114109803b0079002e0f6802a800b0c340158027000a04541c6801700dd001602e803304fa011c915827f004e004c2ce92750fda200c186802b042600f400880050946002c0e4813c8017011c04281fb01150016013800b0dde1b7402e803305561af413e8013007a09fc00885cb061a00ac0048047245600140ef85bd044207dc025800f009204f40328deb0bee1a4c28a8d4880170174019827d004e004c01e827f0022011c915859d24ea1fb4405830d00123614414889d000a002c09e80e3050e37ac3438a8907d62034122802d1c2d009e186802b04260174019827d008e48ac173827f007a02a493a87ed1006021c1108041004e013c02d87f10b4601d4273805880b700cc13e827f008e48ac05492750fda200c186802b0426009c02785a9010e088417382e901c606cc14c81cd00e9013e019801100b604f2020c30d005600f4109805d006609f4023922b04fe02a493a87ed1006021c110821f05ce0ba4020801f009e0aac0398781033d01ce00484c90f02020a027c01f061a00ac110821f01c602249dc819e80830174019830d005600f4109827d008e48ac13f80a924ea1fb4401808703be1fcc45580091b0a20ac4008041040201ca020c005008e013c190820700824b0c7a48f4128b23c1a039c04700961a6c2ec8121243101761308005061a00ac02e802500e6493c15886dd0dde01ec0b7805527de0a5c03b407ba92a017203bc4a3019501ce02e803d00e601dc706807480ef01cc130805d004a0c3401e8005249e39846ea8cef156210d403a407384c2))) (q (ReplayFast.packedGroup 4 0x746ea8bad09f2003a00ac2ed0276003421680050042008c4378064801f06640189112801b00141368f2e8013002c1308009004a00a43758001007e005c0474009800e2fbc01440078016098403c800b04c2001c002803d00923cb478185df0389001e002800100160984464905120a619040474003800a4af2000c30d00060c3400292bd00020e1c01484c900e100061d280090016098401383a3000200dc021400186ba000400a8007068a032a003c019001a492403685a70226001c02685310fd21e441ad83f308e10036915801b001e041c20f800d095a040a00cc005003200ac92487911202169c37286d9000e0d6c0f2812b07522b5c1f982e108c500ae00c802d012e107c0814001a45600045f781dd0d2a0ad400783510056064c2118096805b0014617886f00a6414a015c00502e2110402b40278012002c130802b05760ac43588291052e015401386e50119002600482ff0079006e00280f71f9900460028d7f2229003e00280111f9900260058009001e0c3413081e300560ac410f801b05320a5c0c2894903960b22007c00b29260c340f180090016098401488bb001e044c1d2400f804e002a004c30d000a002c1308009004a0ac414880290dd6003a014c1d900150026002800b04c20c340048d851056204c0148051005a) (q (ReplayFast.packedGroup 2 0x2c002850317de0bb4216800504c2140c275800d00c24ab4034807e801b1fec6a38333006e1f54280856f089a0d62004c007000200a4176800b04c2023c09d8009001a00943758349085500360048001011e001c014800b001e525c00886410019003e001800505da098400a87fb1a8e058c01b87d51a6a) (ReplayFast.packedGroup 1 0x140008013000500160028592800300044e2830d000a002447d80070012001400f81d2800f002400380010052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36873 : (runProg 6 (evenMask 217) (s36873,get4 s36873 0) p36873).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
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
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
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
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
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
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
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
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6247 := (m.poolC false [18, 27] [46] 0 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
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
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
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
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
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
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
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
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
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
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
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
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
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
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h28 h38 h40 h76 h84 h86 h88 h94 h104 h106
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u82 := (R u94 (R u88 (R u86 Z1113 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u102 := (R u38 Z1924 38)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36873 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3510,(R Z6992 u70 70),(R u1 Z8 1)⟩,⟨Z986,(R Z4773 u84 84),Z7833,Z986⟩,⟨(R Z2028 u104 104),Z5585,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2697 u84 84),(R (R Z6227 u82 82) u118 118),(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨(R u1 Z201 1),Z3762,(R Z7117 u28 28),(R u1 Z201 1)⟩,⟨Z1330,Z4890,Z1330,Z1330⟩,⟨Z2212,(R Z5771 u106 106),Z2212,Z2212⟩,⟨Z2990,Z6559,Z2990,Z2990⟩⟩,⟨⟨(R Z510 u106 106),(R Z4123 u84 84),(R Z7268 u82 82),(R Z510 u106 106)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5181,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2349,Z5863,Z2349,Z2349⟩,⟨Z3124,(R Z6730 u70 70),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z735 15),(R Z4526 u106 106),Z7620,(R u15 Z735 15)⟩,⟨(R u40 Z1836 40),(R Z5308 u84 84),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u113 Z2534 113),(R (R Z6056 u28 28) u70 70),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3270 63),Z6860,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3593,(R (R Z7014 u70 70) u118 118),(R u1 Z36 1)⟩,⟨(R u88 Z1162 88),Z4812,Z7850,(R u88 Z1162 88)⟩,⟨(R u40 (R u38 Z2045 38) 40),Z5668,(R u40 (R u38 Z2045 38) 40),(R u40 (R u38 Z2045 38) 40)⟩,⟨(R u63 Z2820 63),(R Z6288 u118 118),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3829,Z7160,(R u15 Z320 15)⟩,⟨Z1389,(R Z5065 u84 84),Z1389,Z1389⟩,⟨Z2242,Z5787,Z2242,Z2242⟩,⟨(R u63 Z3025 63),Z6600,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u12 Z580 12),(R Z4210 u84 84),(R (R Z7290 u82 82) u118 118),(R u12 Z580 12)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5232 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u38 Z2365 38),Z5915,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3177,(R (R Z6752 u28 28) u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z754 79),Z4578,(R Z7657 u28 28),(R u79 Z754 79)⟩,⟨Z1868,(R Z5490 u106 106),Z1868,Z1868⟩,⟨(R u49 Z2551 49),(R Z6088 u70 70),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3317,(R (R Z6884 u70 70) u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3644,(R Z7037 u82 82),(R u1 Z100 1)⟩,⟨Z1242,Z4845,Z1242,Z1242⟩,⟨(R Z2130 u106 106),Z5727,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u40 Z2871 40),Z6436,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z3866,(R Z7183 u82 82),(R (R Z401 u70 70) u104 104)⟩,⟨(R Z1470 u30 30),Z5113,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2263,Z5831,Z2263,Z2263⟩,⟨Z3074,(R Z6668 u118 118),Z3074,Z3074⟩⟩,⟨⟨(R u79 Z648 79),Z4338,Z7361,(R u79 Z648 79)⟩,⟨Z1788,(R Z5267 u84 84),Z1788,Z1788⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5990,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3224 u118 118),(R Z6780 u85 85),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z794 79),Z4680,(R Z7739 u118 118),(R u79 Z794 79)⟩,⟨(R Z1922 u102 102),(R Z5535 u106 106),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2633 113),Z6130,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3397,(R (R Z6904 u70 70) u82 82),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3716,Z7065,(R u12 Z152 12)⟩,⟨Z1288,Z4866,Z1288,Z1288⟩,⟨Z2148,Z5744,Z2148,Z2148⟩,⟨(R u113 Z2952 113),(R Z6483 u28 28),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z459,Z3978,(R (R Z7235 u28 28) u82 82),Z459⟩,⟨(R u94 Z1539 94),Z5156,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2326,(R Z5847 u106 106),Z2326,Z2326⟩,⟨Z3108,(R Z6711 u118 118),Z3108,Z3108⟩⟩,⟨⟨(R Z697 u30 30),Z4426,(R Z7448 u85 85),(R Z697 u30 30)⟩,⟨Z1820,(R (R Z5292 u84 84) u106 106),Z1820,Z1820⟩,⟨Z2503,(R Z6022 u118 118),Z2503,Z2503⟩,⟨(R u127 Z3252 127),(R (R Z6827 u28 28) u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z922,Z4754,Z7765,Z922⟩,⟨(R u40 (R u38 Z1939 38) 40),(R Z5568 u106 106),(R u40 (R u38 Z1939 38) 40),(R u40 (R u38 Z1939 38) 40)⟩,⟨Z2667,(R Z6172 u82 82),Z2667,Z2667⟩,⟨Z3456,(R (R Z6930 u70 70) u118 118),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3536,(R Z6997 u70 70),(R u65 Z20 65)⟩,⟨(R (R Z996 u24 24) u28 28),(R Z4778 u84 84),(R Z7838 u118 118),(R (R Z996 u24 24) u28 28)⟩,⟨(R u40 (R u38 Z2033 38) 40),Z5614,(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,⟨(R u49 Z2706 49),(R Z6247 u28 28),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3767,Z7133,(R u65 Z233 65)⟩,⟨Z1356,Z4894,Z1356,Z1356⟩,⟨Z2218,Z5775,Z2218,Z2218⟩,⟨Z3002,(R Z6564 u118 118),Z3002,Z3002⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z4146,(R Z7278 u82 82),(R u15 (R u12 Z517 12) 15)⟩,⟨(R (R Z1629 u28 28) u30 30),Z5186,(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩,⟨(R u38 Z2353 38),Z5867,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u63 Z3128 63),Z6735,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4542,(R Z7630 u118 118),(R u79 Z742 79)⟩,⟨Z1847,(R Z5312 u84 84),Z1847,Z1847⟩,⟨(R u113 Z2539 113),(R Z6067 u70 70),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3274 63),(R Z6872 u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3615,(R Z7024 u70 70),(R u1 Z40 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z4819 u106 106),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u40 Z2049 40),Z5686,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u127 Z2840 127),(R Z6312 u85 85),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3843,Z7164,(R u79 Z335 79)⟩,⟨Z1421,(R Z5069 u84 84),Z1421,Z1421⟩,⟨Z2248,(R Z5819 u106 106),Z2248,Z2248⟩,⟨Z3042,Z6616,Z3042,Z3042⟩⟩,⟨⟨(R (R u12 Z589 12) u28 28),(R (R Z4226 u84 84) u106 106),(R Z7304 u85 85),(R (R u12 Z589 12) u28 28)⟩,⟨(R u38 Z1723 38),(R Z5244 u84 84),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2377,Z5939,Z2377,Z2377⟩,⟨Z3198,(R Z6759 u82 82),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z760 15),(R Z4622 u106 106),(R Z7677 u28 28),(R u15 Z760 15)⟩,⟨(R u38 Z1873 38),Z5497,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R Z6094 u70 70) u118 118),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3323,(R (R Z6889 u28 28) u70 70),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3651,(R Z7044 u82 82),(R u65 Z116 65)⟩,⟨Z1260,Z4853,Z1260,Z1260⟩,⟨Z2135,Z5731,Z2135,Z2135⟩,⟨(R u88 Z2903 88),Z6448,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u1 Z415 1),Z3875,(R (R Z7189 u82 82) u85 85),(R u1 Z415 1)⟩,⟨(R u94 Z1483 94),(R Z5141 u106 106),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2285,Z5835,Z2285,Z2285⟩,⟨Z3092,Z6679,Z3092,Z3092⟩⟩,⟨⟨(R u79 Z659 79),Z4354,(R Z7386 u118 118),(R u79 Z659 79)⟩,⟨Z1798,(R Z5272 u84 84),Z1798,Z1798⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5995,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3237 63),(R Z6792 u85 85),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4694,Z7747,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u40 (R u38 Z1927 38) 40),Z5543,(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,⟨Z2645,Z6136,Z2645,Z2645⟩,⟨Z3417,(R (R Z6909 u70 70) u82 82),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z164,Z3724,(R Z7081 u85 85),Z164⟩,⟨Z1308,Z4878,Z1308,Z1308⟩,⟨Z2152,Z5751,Z2152,Z2152⟩,⟨(R u113 Z2958 113),Z6534,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u12 Z471 12),Z3994,(R Z7251 u82 82),(R u12 Z471 12)⟩,⟨(R u94 (R u86 Z1544 86) 94),Z5168,(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,⟨Z2330,(R Z5851 u106 106),Z2330,Z2330⟩,⟨Z3112,(R Z6715 u70 70),Z3112,Z3112⟩⟩,⟨⟨(R u94 Z709 94),Z4458,(R (R Z7488 u85 85) u118 118),(R u94 Z709 94)⟩,⟨(R u40 Z1824 40),(R (R Z5296 u84 84) u106 106),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u49 Z2514 49),(R Z6030 u70 70),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3257 127),Z6842,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z936,Z4758,Z7784,Z936⟩,⟨(R u38 Z1943 38),Z5572,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2671,(R Z6194 u82 82),Z2671,Z2671⟩,⟨Z3463,(R Z6961 u70 70),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3561,(R Z7005 u70 70),(R u65 Z25 65)⟩,⟨(R Z1048 u22 22),(R Z4783 u84 84),(R Z7842 u118 118),(R Z1048 u22 22)⟩,⟨(R u40 Z2037 40),Z5639,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u113 Z2738 113),Z6260,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u38 Z262 38),Z3793,Z7140,(R u38 Z262 38)⟩,⟨Z1369,Z4898,Z1369,Z1369⟩,⟨Z2229,Z5779,Z2229,Z2229⟩,⟨(R Z3012 u106 106),Z6580,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z531 15),Z4166,(R Z7282 u82 82),(R u15 Z531 15)⟩,⟨(R u94 (R u88 Z1647 88) 94),Z5191,(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u38 Z2357 38),Z5872,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3153 127),Z6742,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4561 u106 106),(R Z7644 u28 28),(R u79 Z746 79)⟩,⟨Z1854,Z5461,Z1854,Z1854⟩,⟨(R u49 Z2543 49),(R Z6078 u70 70),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3294 127),(R Z6876 u118 118),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3619,(R Z7028 u70 70),(R u1 Z45 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z4823,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2084,Z5702,Z2084,Z2084⟩,⟨(R u127 Z2849 127),(R Z6404 u28 28),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3854,Z7169,(R u79 Z344 79)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5095 u106 106),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2254,Z5823,Z2254,Z2254⟩,⟨(R u127 Z3051 127),(R Z6624 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4242 u84 84),(R Z7340 u28 28),(R u15 Z619 15)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5255 u84 84),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z5956 u70 70),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R Z3203 u30 30),(R Z6763 u82 82),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u15 (R u12 Z764 12) 15),Z4638,(R (R Z7683 u28 28) u118 118),(R u15 (R u12 Z764 12) 15)⟩,⟨Z1891,Z5504,Z1891,Z1891⟩,⟨(R u49 Z2597 49),(R Z6099 u70 70),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3328,(R Z6895 u70 70),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3697,(R Z7050 u82 82),(R u65 Z127 65)⟩,⟨Z1268,Z4857,Z1268,Z1268⟩,⟨Z2140,(R Z5736 u106 106),Z2140,Z2140⟩,⟨(R u49 Z2920 49),(R Z6459 u28 28),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3880,(R Z7217 u82 82),(R u65 Z440 65)⟩,⟨(R u94 Z1529 94),Z5147,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z5839 u106 106),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R Z3096 u28 28),Z6688,(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨Z676,Z4370,Z7391,Z676⟩,⟨Z1809,(R Z5276 u84 84),Z1809,Z1809⟩,⟨(R u40 Z2465 40),Z6006,(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨(R u63 Z3242 63),(R Z6816 u118 118),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4703,(R Z7757 u118 118),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1931 38),Z5548,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2655,Z6148,Z2655,Z2655⟩,⟨Z3433,(R (R Z6914 u70 70) u82 82),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3730,Z7102,(R Z189 u76 76)⟩,⟨(R u94 Z1315 94),Z4882,(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2156,Z5763,Z2156,Z2156⟩,⟨Z2975,Z6540,Z2975,Z2975⟩⟩,⟨⟨Z478,Z4018,(R (R Z7255 u82 82) u118 118),Z478⟩,⟨Z1553,(R Z5172 u106 106),Z1553,Z1553⟩,⟨Z2340,Z5855,Z2340,Z2340⟩,⟨Z3116,(R Z6721 u70 70),Z3116,Z3116⟩⟩,⟨⟨(R Z719 u70 70),Z4474,(R (R Z7576 u28 28) u118 118),(R Z719 u70 70)⟩,⟨Z1828,(R Z5300 u84 84),Z1828,Z1828⟩,⟨(R u113 Z2526 113),(R (R Z6035 u70 70) u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3261 127),(R Z6846 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z964 u84 84),Z4763,Z7795,(R Z964 u84 84)⟩,⟨Z2003,Z5576,Z2003,Z2003⟩,⟨Z2681,(R Z6204 u82 82),Z2681,Z2681⟩,⟨Z3491,(R Z6970 u70 70),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3578,(R Z7010 u70 70),(R u65 Z29 65)⟩,⟨Z1145,(R Z4806 u106 106),(R Z7846 u118 118),Z1145⟩,⟨(R u40 (R u38 Z2041 38) 40),Z5645,(R u40 (R u38 Z2041 38) 40),(R u40 (R u38 Z2041 38) 40)⟩,⟨(R Z2775 u22 22),Z6276,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u15 Z305 15),Z3800,(R Z7150 u118 118),(R u15 Z305 15)⟩,⟨Z1376,Z4902,Z1376,Z1376⟩,⟨Z2237,Z5783,Z2237,Z2237⟩,⟨(R Z3016 u106 106),Z6591,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4194 u84 84),(R Z7286 u82 82),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5225 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2361,Z5890,Z2361,Z2361⟩,⟨(R u127 Z3164 127),Z6747,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4573,(R Z7649 u28 28),(R u79 Z750 79)⟩,⟨Z1864,Z5470,Z1864,Z1864⟩,⟨(R u49 Z2547 49),(R Z6083 u70 70),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3298 127),Z6880,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3637,(R (R Z7032 u70 70) u118 118),(R (R Z87 u70 70) u82 82)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z4831 u106 106),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2108,Z5712,Z2108,Z2108⟩,⟨Z2859,Z6416,Z2859,Z2859⟩⟩,⟨⟨(R u40 Z366 40),Z3860,(R (R Z7173 u82 82) u85 85),(R u40 Z366 40)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5105,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u12 Z2258 12),Z5827,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R u127 Z3062 127),Z6659,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4314,Z7356,(R u15 Z634 15)⟩,⟨Z1765,(R Z5262 u84 84),Z1765,Z1765⟩,⟨(R (R Z2399 u102 102) u106 106),Z5968,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3215,Z6774,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z786 79),(R Z4658 u106 106),(R (R Z7687 u28 28) u118 118),(R u79 Z786 79)⟩,⟨Z1917,Z5529,Z1917,Z1917⟩,⟨(R u113 Z2622 113),(R Z6112 u85 85),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3359,(R (R Z6899 u70 70) u118 118),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z141,Z3706,Z7055,Z141⟩,⟨Z1283,Z4862,Z1283,Z1283⟩,⟨Z2144,Z5740,Z2144,Z2144⟩,⟨(R u113 Z2940 113),(R Z6474 u28 28),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3885,(R (R Z7225 u82 82) u118 118),(R u65 Z449 65)⟩,⟨(R u94 (R u86 Z1534 86) 94),Z5152,(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨Z2300,(R Z5843 u106 106),Z2300,Z2300⟩,⟨Z3101,Z6700,Z3101,Z3101⟩⟩,⟨⟨Z693,Z4406,Z7396,Z693⟩,⟨Z1815,(R Z5288 u84 84),Z1815,Z1815⟩,⟨Z2496,Z6012,Z2496,Z2496⟩,⟨(R u127 Z3248 127),(R Z6823 u28 28),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z887 u22 22),Z4726,(R Z7761 u118 118),(R Z887 u22 22)⟩,⟨(R u40 (R u38 Z1935 38) 40),Z5562,(R u40 (R u38 Z1935 38) 40),(R u40 (R u38 Z1935 38) 40)⟩,⟨Z2662,Z6159,Z2662,Z2662⟩,⟨Z3451,(R (R Z6920 u28 28) u70 70),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3739,(R Z7112 u28 28),(R (R Z193 u76 76) u84 84)⟩,⟨(R u94 Z1321 94),(R Z4886 u106 106),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2189,Z5767,Z2189,Z2189⟩,⟨Z2984,Z6551,Z2984,Z2984⟩⟩,⟨⟨(R Z506 u76 76),Z4034,(R Z7262 u82 82),(R Z506 u76 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5177 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2344,Z5859,Z2344,Z2344⟩,⟨Z3120,(R Z6726 u70 70),Z3120,Z3120⟩⟩,⟨⟨(R u15 Z731 15),Z4510,(R Z7595 u118 118),(R u15 Z731 15)⟩,⟨Z1832,(R Z5304 u84 84),Z1832,Z1832⟩,⟨(R u113 Z2530 113),(R (R Z6042 u70 70) u85 85),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3266 63),Z6853,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z969,Z4767,(R Z7810 u118 118),Z969⟩,⟨Z2022,Z5581,Z2022,Z2022⟩,⟨Z2690,(R Z6220 u82 82),Z2690,Z2690⟩,⟨Z3498,(R (R Z6978 u28 28) u70 70),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3517,(R Z6993 u70 70),(R u1 Z9 1)⟩,⟨(R (R Z991 u24 24) u28 28),(R Z4774 u84 84),(R Z7835 u118 118),(R (R Z991 u24 24) u28 28)⟩,⟨Z2029,Z5586,Z2029,Z2029⟩,⟨(R Z2698 u84 84),(R (R Z6228 u82 82) u118 118),(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨(R u1 Z206 1),Z3763,Z7129,(R u1 Z206 1)⟩,⟨(R u94 Z1333 94),Z4891,(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2214,(R Z5772 u106 106),Z2214,Z2214⟩,⟨Z2992,Z6560,Z2992,Z2992⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4130,(R Z7269 u82 82),(R (R Z511 u76 76) u106 106)⟩,⟨Z1606,Z5182,Z1606,Z1606⟩,⟨(R u38 Z2350 38),Z5864,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3125 63),(R Z6731 u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4530,(R Z7625 u118 118),(R u15 Z737 15)⟩,⟨(R u40 Z1837 40),(R Z5309 u84 84),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u113 Z2536 113),(R Z6062 u70 70),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3271 63),(R Z6861 u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3595,(R Z7015 u70 70),(R u1 Z37 1)⟩,⟨(R u88 Z1165 88),Z4815,(R Z7851 u118 118),(R u88 Z1165 88)⟩,⟨(R u40 (R u38 Z2046 38) 40),Z5669,(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,⟨(R u63 Z2826 63),Z6292,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z328 79),Z3830,(R Z7161 u118 118),(R u79 Z328 79)⟩,⟨Z1390,(R (R Z5066 u84 84) u106 106),Z1390,Z1390⟩,⟨Z2243,Z5788,Z2243,Z2243⟩,⟨(R u63 Z3030 63),Z6608,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R (R u12 Z586 12) u28 28),(R Z4211 u84 84),(R Z7291 u82 82),(R (R u12 Z586 12) u28 28)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5233 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u38 Z2366 38),Z5918,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3182,(R Z6754 u82 82),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z755 79),Z4579,(R (R Z7658 u28 28) u118 118),(R u79 Z755 79)⟩,⟨(R Z1869 u104 104),(R Z5491 u106 106),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2569 113),(R Z6090 u70 70),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3318,(R Z6885 u70 70),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3645,(R (R Z7038 u82 82) u85 85),(R u1 Z104 1)⟩,⟨Z1247,Z4849,Z1247,Z1247⟩,⟨(R Z2131 u106 106),Z5728,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u40 Z2873 40),(R Z6442 u118 118),(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨Z406,Z3868,(R Z7184 u82 82),Z406⟩,⟨(R Z1471 u30 30),Z5132,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2273,Z5832,Z2273,Z2273⟩,⟨Z3079,Z6672,Z3079,Z3079⟩⟩,⟨⟨(R u79 Z656 79),(R Z4342 u106 106),Z7371,(R u79 Z656 79)⟩,⟨Z1789,(R Z5269 u84 84),Z1789,Z1789⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5991,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3232 63),(R Z6783 u85 85),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z810 u76 76),Z4682,Z7743,(R Z810 u76 76)⟩,⟨Z1923,Z5539,Z1923,Z1923⟩,⟨(R u113 Z2634 113),Z6131,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3399,(R (R (R Z6905 u28 28) u70 70) u82 82),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3718,(R Z7066 u118 118),(R u12 Z158 12)⟩,⟨Z1296,Z4867,Z1296,Z1296⟩,⟨Z2149,Z5747,Z2149,Z2149⟩,⟨(R u113 Z2953 113),(R (R Z6487 u28 28) u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u12 Z463 12),(R Z3982 u84 84),(R (R (R Z7236 u28 28) u82 82) u118 118),(R u12 Z463 12)⟩,⟨(R u94 (R u86 Z1540 86) 94),(R Z5165 u106 106),(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨Z2327,(R Z5848 u106 106),Z2327,Z2327⟩,⟨Z3109,(R Z6712 u118 118),Z3109,Z3109⟩⟩,⟨⟨(R u94 Z703 94),(R Z4442 u106 106),(R Z7450 u85 85),(R u94 Z703 94)⟩,⟨Z1821,(R (R Z5293 u84 84) u106 106),Z1821,Z1821⟩,⟨(R Z2504 u104 104),(R Z6023 u118 118),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3253 127),(R Z6828 u28 28),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z923,Z4755,(R Z7766 u118 118),Z923⟩,⟨(R u40 (R u38 Z1940 38) 40),(R Z5569 u106 106),(R u40 (R u38 Z1940 38) 40),(R u40 (R u38 Z1940 38) 40)⟩,⟨Z2668,(R (R Z6176 u82 82) u85 85),Z2668,Z2668⟩,⟨Z3458,(R Z6931 u70 70),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3553,(R Z6998 u70 70),(R u65 Z21 65)⟩,⟨Z1037,(R Z4780 u84 84),Z7839,Z1037⟩,⟨(R u40 (R u38 Z2034 38) 40),(R Z5625 u106 106),(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,⟨(R u49 Z2707 49),(R Z6248 u28 28),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3771,Z7134,(R u65 Z238 65)⟩,⟨Z1361,Z4895,Z1361,Z1361⟩,⟨Z2219,Z5776,Z2219,Z2219⟩,⟨Z3004,Z6566,Z3004,Z3004⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4157,(R Z7279 u82 82),(R u15 (R u12 Z518 12) 15)⟩,⟨(R (R Z1630 u24 24) u30 30),Z5187,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨Z2354,Z5869,Z2354,Z2354⟩,⟨(R u63 Z3140 63),(R Z6736 u28 28),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4546,Z7631,(R u79 Z743 79)⟩,⟨Z1848,(R Z5424 u106 106),Z1848,Z1848⟩,⟨(R u113 Z2540 113),(R Z6068 u70 70),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3291 127),Z6873,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3616,(R (R Z7025 u70 70) u118 118),(R u1 Z41 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z4820,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u40 Z2050 40),(R Z5690 u106 106),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u127 Z2841 127),(R Z6316 u85 85),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3847,(R Z7165 u118 118),(R u79 Z340 79)⟩,⟨Z1424,(R Z5070 u84 84),Z1424,Z1424⟩,⟨(R u12 Z2249 12),(R Z5820 u106 106),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u127 Z3045 127),Z6619,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R u12 Z590 12) u28 28),(R Z4230 u84 84),(R Z7330 u118 118),(R (R u12 Z590 12) u28 28)⟩,⟨Z1736,(R Z5248 u84 84),Z1736,Z1736⟩,⟨Z2378,Z5943,Z2378,Z2378⟩,⟨(R Z3199 u30 30),(R Z6760 u82 82),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u15 Z761 15),Z4626,(R Z7679 u28 28),(R u15 Z761 15)⟩,⟨(R u38 Z1874 38),Z5499,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2594,(R (R Z6095 u70 70) u118 118),Z2594,Z2594⟩,⟨Z3324,(R Z6891 u70 70),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3665,(R Z7047 u82 82),(R u65 Z117 65)⟩,⟨Z1262,Z4854,Z1262,Z1262⟩,⟨Z2137,(R Z5732 u106 106),Z2137,Z2137⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6454 u28 28),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u1 Z426 1),Z3876,(R (R Z7199 u82 82) u85 85),(R u1 Z426 1)⟩,⟨Z1492,Z5143,Z1492,Z1492⟩,⟨(R Z2289 u106 106),Z5836,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R Z3093 u28 28),(R Z6682 u118 118),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R u79 Z660 79),Z4358,Z7387,(R u79 Z660 79)⟩,⟨Z1799,(R Z5273 u84 84),Z1799,Z1799⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5996,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3238 63),(R Z6806 u28 28),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4696,Z7754,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u40 (R u38 Z1928 38) 40),(R Z5544 u106 106),(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,⟨Z2647,Z6139,Z2647,Z2647⟩,⟨Z3418,(R (R Z6911 u70 70) u82 82),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z174,Z3725,(R Z7095 u28 28),Z174⟩,⟨(R (R Z1309 u28 28) u30 30),Z4879,(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨Z2153,Z5752,Z2153,Z2153⟩,⟨Z2961,Z6535,Z2961,Z2961⟩⟩,⟨⟨(R u12 Z472 12),Z3998,(R Z7252 u82 82),(R u12 Z472 12)⟩,⟨(R u94 Z1545 94),Z5169,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2331,(R Z5852 u106 106),Z2331,Z2331⟩,⟨Z3113,(R (R Z6716 u70 70) u85 85),Z3113,Z3113⟩⟩,⟨⟨Z710,Z4462,(R Z7568 u28 28),Z710⟩,⟨(R u40 Z1825 40),(R (R Z5297 u84 84) u106 106),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u49 Z2515 49),(R Z6031 u70 70),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3258 127),Z6843,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z941,Z4760,Z7788,Z941⟩,⟨(R u38 Z1944 38),Z5573,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2673,(R Z6195 u82 82),Z2673,Z2673⟩,⟨Z3465,(R Z6967 u70 70),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3566,(R Z7006 u70 70),(R u65 Z26 65)⟩,⟨Z1129,Z4801,Z7843,Z1129⟩,⟨(R u40 Z2038 40),Z5640,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u113 Z2743 113),Z6264,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u38 Z265 38),Z3794,(R Z7143 u118 118),(R u38 Z265 38)⟩,⟨Z1370,Z4899,Z1370,Z1370⟩,⟨Z2230,Z5780,Z2230,Z2230⟩,⟨Z3013,Z6583,Z3013,Z3013⟩⟩,⟨⟨(R u79 Z550 79),Z4174,(R Z7283 u82 82),(R u79 Z550 79)⟩,⟨(R u88 Z1649 88),(R (R Z5215 u84 84) u106 106),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2358,(R Z5879 u70 70),Z2358,Z2358⟩,⟨(R u127 Z3154 127),Z6743,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4562 u106 106),(R Z7646 u28 28),(R u79 Z747 79)⟩,⟨Z1858,Z5465,Z1858,Z1858⟩,⟨(R u49 Z2544 49),(R Z6079 u70 70),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3295 127),Z6877,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3620,(R (R Z7029 u70 70) u118 118),(R u65 Z63 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z4824,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2095,Z5705,Z2095,Z2095⟩,⟨(R u127 Z2850 127),Z6410,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3855,(R Z7170 u118 118),(R u79 Z346 79)⟩,⟨(R Z1442 u84 84),Z5098,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u12 Z2255 12),Z5824,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u127 Z3056 127),Z6628,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4246 u84 84),(R (R Z7341 u28 28) u118 118),(R u15 Z620 15)⟩,⟨(R Z1761 u102 102),(R Z5258 u84 84),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R Z2396 u102 102) u106 106),Z5959,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3209,(R Z6764 u85 85),Z3209,Z3209⟩⟩,⟨⟨(R u15 (R u12 Z765 12) 15),Z4642,(R Z7684 u28 28),(R u15 (R u12 Z765 12) 15)⟩,⟨Z1897,Z5505,Z1897,Z1897⟩,⟨(R u49 Z2598 49),(R Z6100 u70 70),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3342,(R Z6896 u70 70),Z3342,Z3342⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3699,(R (R Z7051 u82 82) u118 118),(R u65 Z128 65)⟩,⟨Z1273,Z4858,Z1273,Z1273⟩,⟨Z2141,(R Z5737 u106 106),Z2141,Z2141⟩,⟨(R u49 Z2921 49),(R Z6460 u28 28),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3881,(R Z7218 u82 82),(R u65 Z441 65)⟩,⟨(R u94 (R u86 Z1531 86) 94),Z5149,(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨(R Z2293 u76 76),(R Z5840 u106 106),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R Z3097 u28 28),Z6691,(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨Z682,Z4378,Z7392,Z682⟩,⟨Z1812,(R (R Z5285 u84 84) u106 106),Z1812,Z1812⟩,⟨Z2477,Z6007,Z2477,Z2477⟩,⟨(R u63 Z3243 63),Z6817,(R u63 Z3243 63),(R u63 Z3243 63)⟩⟩,⟨⟨Z878,Z4710,Z7758,Z878⟩,⟨(R u38 Z1932 38),Z5549,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2656,Z6151,Z2656,Z2656⟩,⟨Z3434,(R (R (R Z6915 u70 70) u82 82) u118 118),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3732,Z7104,(R Z190 u84 84)⟩,⟨Z1317,(R Z4883 u106 106),Z1317,Z1317⟩,⟨Z2157,Z5764,Z2157,Z2157⟩,⟨Z2977,Z6546,Z2977,Z2977⟩⟩,⟨⟨Z484,(R Z4022 u106 106),(R Z7256 u82 82),Z484⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5173 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2341,Z5856,Z2341,Z2341⟩,⟨Z3117,(R Z6722 u70 70),Z3117,Z3117⟩⟩,⟨⟨(R u15 Z726 15),Z4490,(R Z7577 u28 28),(R u15 Z726 15)⟩,⟨(R u40 Z1829 40),(R Z5301 u84 84),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u113 Z2527 113),(R (R Z6036 u70 70) u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3263 127),Z6847,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z965 u84 84),Z4764,(R Z7796 u118 118),(R Z965 u84 84)⟩,⟨Z2015,Z5577,Z2015,Z2015⟩,⟨Z2684,(R Z6211 u82 82),Z2684,Z2684⟩,⟨Z3493,(R (R Z6972 u28 28) u70 70),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3579,(R Z7011 u70 70),(R u65 Z31 65)⟩,⟨(R Z1153 u24 24),Z4807,Z7847,(R Z1153 u24 24)⟩,⟨(R u40 (R u38 Z2042 38) 40),(R Z5656 u106 106),(R u40 (R u38 Z2042 38) 40),(R u40 (R u38 Z2042 38) 40)⟩,⟨Z2806,Z6283,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z308 15),Z3813,Z7151,(R u15 Z308 15)⟩,⟨Z1381,(R Z5059 u84 84),Z1381,Z1381⟩,⟨Z2238,Z5784,Z2238,Z2238⟩,⟨(R Z3017 u106 106),(R Z6594 u118 118),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4198 u84 84),(R Z7287 u82 82),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5228 u84 84) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u38 Z2362 38),(R Z5895 u85 85),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3165 127),(R Z6748 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4574,(R (R Z7650 u28 28) u118 118),(R u79 Z751 79)⟩,⟨(R Z1865 u104 104),(R Z5481 u106 106),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u49 Z2548 49),(R Z6084 u70 70),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3299 127),(R Z6881 u118 118),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨Z88,Z3639,(R (R Z7034 u70 70) u118 118),Z88⟩,⟨Z1235,Z4838,Z1235,Z1235⟩,⟨Z2109,Z5713,Z2109,Z2109⟩,⟨Z2860,Z6428,Z2860,Z2860⟩⟩,⟨⟨(R Z374 u24 24),Z3861,(R Z7175 u82 82),(R Z374 u24 24)⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5108 u106 106),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u12 Z2260 12),Z5828,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u127 Z3063 127),Z6660,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4318,Z7357,(R u79 Z645 79)⟩,⟨Z1785,(R Z5264 u84 84),Z1785,Z1785⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z5970 u85 85),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u94 Z3216 94),Z6775,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u79 Z787 79),(R Z4662 u106 106),Z7736,(R u79 Z787 79)⟩,⟨(R Z1918 u102 102),Z5530,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2623 113),Z6120,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3372,(R Z6900 u70 70),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3707,Z7058,(R u12 Z146 12)⟩,⟨Z1285,Z4863,Z1285,Z1285⟩,⟨Z2145,Z5741,Z2145,Z2145⟩,⟨(R u113 Z2943 113),(R Z6475 u28 28),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3886,(R (R Z7228 u28 28) u82 82),(R u65 Z450 65)⟩,⟨(R u94 (R u86 Z1535 86) 94),Z5153,(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨Z2316,(R Z5844 u106 106),Z2316,Z2316⟩,⟨Z3105,(R Z6702 u118 118),Z3105,Z3105⟩⟩,⟨⟨(R Z694 u30 30),Z4413,(R Z7397 u118 118),(R Z694 u30 30)⟩,⟨Z1817,(R Z5289 u84 84),Z1817,Z1817⟩,⟨Z2499,Z6014,Z2499,Z2499⟩,⟨(R u127 Z3249 127),(R Z6824 u28 28),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z888,Z4730,Z7762,Z888⟩,⟨(R u40 (R u38 Z1936 38) 40),Z5563,(R u40 (R u38 Z1936 38) 40),(R u40 (R u38 Z1936 38) 40)⟩,⟨Z2664,(R Z6163 u118 118),Z2664,Z2664⟩,⟨Z3452,(R Z6922 u70 70),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z194,Z3756,(R Z7113 u28 28),Z194⟩,⟨Z1324,(R Z4887 u106 106),Z1324,Z1324⟩,⟨Z2191,(R Z5768 u106 106),Z2191,Z2191⟩,⟨Z2986,Z6552,Z2986,Z2986⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4042,(R (R Z7263 u82 82) u118 118),(R (R Z507 u76 76) u106 106)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5178,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2345,Z5860,Z2345,Z2345⟩,⟨Z3121,(R Z6727 u70 70),Z3121,Z3121⟩⟩,⟨⟨(R u15 Z732 15),Z4514,Z7596,(R u15 Z732 15)⟩,⟨Z1833,(R Z5305 u84 84),Z1833,Z1833⟩,⟨(R u113 Z2531 113),(R Z6050 u70 70),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3267 63),(R Z6854 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z973,(R Z4769 u84 84),(R Z7813 u118 118),Z973⟩,⟨(R Z2024 u104 104),Z5582,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2694,(R Z6222 u82 82),Z2694,Z2694⟩,⟨Z3500,(R (R Z6979 u28 28) u70 70),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3524,(R Z6995 u70 70),(R u1 Z18 1)⟩,⟨(R (R Z992 u24 24) u28 28),(R Z4776 u84 84),Z7836,(R (R Z992 u24 24) u28 28)⟩,⟨(R u40 (R u38 Z2031 38) 40),(R Z5610 u106 106),(R u40 (R u38 Z2031 38) 40),(R u40 (R u38 Z2031 38) 40)⟩,⟨(R Z2699 u84 84),(R Z6232 u82 82),(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨(R u1 Z207 1),Z3764,Z7131,(R u1 Z207 1)⟩,⟨(R Z1338 u82 82),Z4892,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2215,(R Z5773 u106 106),Z2215,Z2215⟩,⟨Z2995,(R Z6562 u118 118),Z2995,Z2995⟩⟩,⟨⟨Z512,Z4134,(R (R Z7270 u82 82) u118 118),Z512⟩,⟨(R (R (R Z1627 u24 24) u28 28) u30 30),Z5183,(R (R (R Z1627 u24 24) u28 28) u30 30),(R (R (R Z1627 u24 24) u28 28) u30 30)⟩,⟨Z2351,Z5865,Z2351,Z2351⟩,⟨(R u63 Z3126 63),Z6732,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z738 15),Z4532,Z7626,(R u15 Z738 15)⟩,⟨Z1838,(R Z5310 u84 84),Z1838,Z1838⟩,⟨(R u113 Z2537 113),(R Z6063 u70 70),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3272 63),Z6870,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3613,(R Z7022 u70 70),(R u1 Z38 1)⟩,⟨Z1174,Z4816,(R Z7852 u118 118),Z1174⟩,⟨(R u40 Z2047 40),Z5683,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u127 Z2834 127),(R Z6310 u85 85),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3832,Z7162,(R u79 Z331 79)⟩,⟨Z1392,(R Z5067 u84 84),Z1392,Z1392⟩,⟨Z2245,(R Z5817 u106 106),Z2245,Z2245⟩,⟨(R u63 Z3035 63),Z6611,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u12 Z587 12),(R Z4214 u84 84),(R (R Z7292 u82 82) u118 118),(R u12 Z587 12)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5234 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2367,Z5931,Z2367,Z2367⟩,⟨Z3188,(R Z6755 u82 82),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z757 79),Z4586,(R (R Z7665 u28 28) u118 118),(R u79 Z757 79)⟩,⟨(R Z1870 u104 104),(R Z5492 u106 106),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u113 Z2570 113),(R Z6091 u70 70),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3319,(R (R Z6886 u70 70) u85 85),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z113,Z3647,(R (R Z7041 u28 28) u82 82),Z113⟩,⟨Z1257,Z4851,Z1257,Z1257⟩,⟨(R Z2133 u106 106),Z5729,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z2881 u24 24),(R Z6443 u118 118),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u1 Z411 1),Z3873,(R (R Z7186 u82 82) u118 118),(R u1 Z411 1)⟩,⟨(R u94 Z1479 94),Z5135,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2274,Z5833,Z2274,Z2274⟩,⟨Z3082,Z6675,Z3082,Z3082⟩⟩,⟨⟨(R u79 Z657 79),Z4346,Z7374,(R u79 Z657 79)⟩,⟨Z1796,(R (R Z5270 u84 84) u106 106),Z1796,Z1796⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5992,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3233 63),(R Z6788 u85 85),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z811,Z4686,Z7744,Z811⟩,⟨(R u40 (R u38 Z1925 38) 40),Z5540,(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨(R u113 Z2635 113),Z6132,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3412,(R (R Z6907 u70 70) u82 82),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3719,Z7067,(R u12 Z159 12)⟩,⟨Z1297,(R Z4876 u106 106),Z1297,Z1297⟩,⟨Z2150,Z5749,Z2150,Z2150⟩,⟨(R u113 Z2955 113),(R (R Z6488 u28 28) u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z465,Z3990,(R (R Z7237 u28 28) u82 82),Z465⟩,⟨(R u94 (R u86 Z1541 86) 94),Z5166,(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨Z2328,(R Z5849 u106 106),Z2328,Z2328⟩,⟨Z3110,(R Z6713 u70 70),Z3110,Z3110⟩⟩,⟨⟨Z704,Z4446,(R (R Z7477 u85 85) u118 118),Z704⟩,⟨Z1822,(R (R Z5294 u84 84) u106 106),Z1822,Z1822⟩,⟨(R Z2505 u104 104),(R Z6024 u118 118),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3254 127),Z6839,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z924,Z4756,Z7767,Z924⟩,⟨(R u38 Z1941 38),(R Z5570 u106 106),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2669,(R Z6184 u82 82),Z2669,Z2669⟩,⟨Z3460,(R (R Z6941 u70 70) u85 85),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3559,(R (R Z6999 u70 70) u118 118),(R u65 Z22 65)⟩,⟨Z1038,(R Z4781 u84 84),(R Z7840 u118 118),Z1038⟩,⟨(R u40 Z2035 40),(R Z5634 u106 106),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u49 Z2713 49),Z6255,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z3773,(R Z7135 u118 118),(R (R Z244 u70 70) u85 85)⟩,⟨(R Z1364 u28 28),Z4896,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2223,Z5777,Z2223,Z2223⟩,⟨Z3006,Z6568,Z3006,Z3006⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4159,(R Z7280 u82 82),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u94 (R u88 Z1643 88) 94),Z5189,(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨Z2355,Z5870,Z2355,Z2355⟩,⟨(R u127 Z3151 127),Z6738,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4550,(R Z7632 u118 118),(R u79 Z744 79)⟩,⟨Z1852,(R Z5436 u106 106),Z1852,Z1852⟩,⟨Z2541,(R Z6071 u70 70),Z2541,Z2541⟩,⟨(R u127 Z3292 127),Z6874,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3617,(R Z7026 u70 70),(R u1 Z43 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z4821,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u40 Z2055 40),Z5694,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R u127 Z2846 127),(R Z6331 u85 85),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3848,Z7166,(R u79 Z341 79)⟩,⟨Z1427,(R Z5071 u84 84),Z1427,Z1427⟩,⟨(R u12 Z2251 12),(R Z5821 u106 106),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u127 Z3049 127),Z6620,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R u12 Z591 12) u28 28),(R Z4234 u84 84),(R Z7333 u28 28),(R (R u12 Z591 12) u28 28)⟩,⟨Z1754,(R Z5252 u84 84),Z1754,Z1754⟩,⟨Z2384,(R Z5947 u118 118),Z2384,Z2384⟩,⟨(R Z3200 u30 30),(R Z6761 u82 82),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u15 Z762 15),Z4634,(R (R Z7680 u28 28) u118 118),(R u15 Z762 15)⟩,⟨(R u38 Z1880 38),Z5501,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u49 Z2595 49),(R (R Z6096 u70 70) u118 118),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3325,(R Z6892 u70 70),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3686,(R Z7048 u82 82),(R u65 Z118 65)⟩,⟨Z1264,Z4855,Z1264,Z1264⟩,⟨Z2138,(R Z5734 u106 106),Z2138,Z2138⟩,⟨Z2912,(R Z6455 u28 28),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z434 65),Z3878,(R (R Z7201 u82 82) u85 85),(R u65 Z434 65)⟩,⟨(R Z1499 u85 85),Z5144,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R (R Z2290 u76 76) u106 106),Z5837,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R Z3094 u28 28),(R Z6683 u118 118),(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨Z669,Z4362,Z7389,Z669⟩,⟨Z1800,(R Z5274 u84 84),Z1800,Z1800⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5998,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3239 63),Z6808,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4698,Z7755,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1929 38),Z5546,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2652,Z6140,Z2652,Z2652⟩,⟨Z3420,(R (R Z6912 u70 70) u82 82),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z180,Z3726,Z7097,Z180⟩,⟨(R (R Z1311 u28 28) u30 30),Z4880,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2154,(R Z5761 u106 106),Z2154,Z2154⟩,⟨Z2965,Z6536,Z2965,Z2965⟩⟩,⟨⟨(R u12 Z474 12),Z4006,(R Z7253 u82 82),(R u12 Z474 12)⟩,⟨(R u94 (R u86 Z1546 86) 94),Z5170,(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨Z2338,Z5853,Z2338,Z2338⟩,⟨Z3114,(R Z6718 u70 70),Z3114,Z3114⟩⟩,⟨⟨(R u94 Z713 94),Z4466,(R Z7574 u28 28),(R u94 Z713 94)⟩,⟨Z1826,(R Z5298 u84 84),Z1826,Z1826⟩,⟨(R u49 Z2524 49),(R Z6032 u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3259 127),Z6844,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z960,(R Z4761 u106 106),(R Z7792 u118 118),Z960⟩,⟨Z1977,Z5574,Z1977,Z1977⟩,⟨Z2678,(R Z6196 u82 82),Z2678,Z2678⟩,⟨Z3488,(R Z6968 u70 70),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3572,(R (R Z7007 u70 70) u118 118),(R u65 Z27 65)⟩,⟨Z1141,Z4802,(R Z7844 u118 118),Z1141⟩,⟨(R u40 Z2039 40),Z5643,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨Z2764,Z6272,Z2764,Z2764⟩⟩,⟨⟨(R Z268 u22 22),Z3797,Z7144,(R Z268 u22 22)⟩,⟨Z1371,Z4900,Z1371,Z1371⟩,⟨Z2235,Z5781,Z2235,Z2235⟩,⟨(R Z3014 u106 106),Z6584,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u79 Z551 79),Z4182,(R Z7284 u82 82),(R u79 Z551 79)⟩,⟨(R u88 Z1650 88),(R Z5218 u84 84),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u38 Z2359 38),Z5883,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3162 127),Z6745,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4566,(R Z7647 u28 28),(R u79 Z748 79)⟩,⟨Z1859,(R Z5466 u106 106),Z1859,Z1859⟩,⟨(R u49 Z2545 49),(R Z6080 u70 70),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3296 127),Z6878,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3632,(R Z7030 u70 70),(R u65 Z65 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z4825,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2104,Z5709,Z2104,Z2104⟩,⟨(R u127 Z2852 127),Z6411,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z349,Z3858,Z7171,Z349⟩,⟨(R Z1443 u76 76),Z5099,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2256,Z5825,Z2256,Z2256⟩,⟨(R u127 Z3057 127),Z6655,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4250 u84 84),(R Z7342 u28 28),(R u15 Z621 15)⟩,⟨(R Z1762 u106 106),(R Z5260 u84 84),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2397 u106 106),Z5960,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u94 Z3210 94),(R Z6767 u28 28),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u15 Z766 15),Z4646,(R (R Z7685 u28 28) u118 118),(R u15 Z766 15)⟩,⟨Z1911,(R Z5514 u106 106),Z1911,Z1911⟩,⟨(R u49 Z2610 49),(R Z6104 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3352,(R Z6897 u70 70),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3703,(R Z7052 u82 82),(R u65 Z129 65)⟩,⟨Z1274,Z4860,Z1274,Z1274⟩,⟨Z2142,Z5738,Z2142,Z2142⟩,⟨(R u49 Z2927 49),(R Z6464 u28 28),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3882,(R Z7222 u82 82),(R u65 Z446 65)⟩,⟨(R u94 Z1532 94),(R Z5150 u106 106),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z5841 u106 106),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3099,(R Z6695 u118 118),Z3099,Z3099⟩⟩,⟨⟨Z689,Z4390,Z7394,Z689⟩,⟨Z1813,(R Z5286 u84 84),Z1813,Z1813⟩,⟨Z2492,Z6008,Z2492,Z2492⟩,⟨(R u63 Z3244 63),(R Z6819 u28 28),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z879,Z4714,Z7759,Z879⟩,⟨(R u38 Z1933 38),Z5550,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2657,Z6152,Z2657,Z2657⟩,⟨Z3437,(R (R Z6916 u70 70) u82 82),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3733,(R Z7105 u118 118),(R (R Z191 u76 76) u84 84)⟩,⟨Z1318,(R Z4884 u106 106),Z1318,Z1318⟩,⟨Z2159,Z5765,Z2159,Z2159⟩,⟨Z2978,Z6547,Z2978,Z2978⟩⟩,⟨⟨Z491,(R Z4024 u106 106),(R Z7260 u82 82),Z491⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5174 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2342,Z5857,Z2342,Z2342⟩,⟨Z3118,(R Z6723 u70 70),Z3118,Z3118⟩⟩,⟨⟨(R u15 Z727 15),Z4498,Z7591,(R u15 Z727 15)⟩,⟨(R u40 Z1830 40),(R Z5302 u84 84),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u113 Z2528 113),(R Z6038 u70 70),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3264,Z6850,Z3264,Z3264⟩⟩,⟨⟨(R Z966 u84 84),Z4765,(R Z7806 u118 118),(R Z966 u84 84)⟩,⟨Z2016,Z5578,Z2016,Z2016⟩,⟨Z2685,(R Z6212 u82 82),Z2685,Z2685⟩,⟨Z3495,(R (R Z6974 u28 28) u70 70),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3589,(R Z7012 u70 70),(R u65 Z34 65)⟩,⟨(R Z1154 u24 24),Z4809,(R Z7848 u118 118),(R Z1154 u24 24)⟩,⟨(R u40 (R u38 Z2043 38) 40),Z5660,(R u40 (R u38 Z2043 38) 40),(R u40 (R u38 Z2043 38) 40)⟩,⟨(R u63 Z2814 63),Z6284,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3823,Z7158,(R u15 Z309 15)⟩,⟨Z1382,(R Z5062 u84 84),Z1382,Z1382⟩,⟨Z2240,Z5785,Z2240,Z2240⟩,⟨Z3018,(R Z6595 u118 118),Z3018,Z3018⟩⟩,⟨⟨(R Z562 u76 76),(R Z4202 u84 84),(R (R Z7288 u82 82) u118 118),(R Z562 u76 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5229 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u38 Z2363 38),Z5903,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3166 127),(R (R Z6749 u82 82) u85 85),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4575,(R Z7651 u28 28),(R u79 Z752 79)⟩,⟨(R Z1866 u104 104),Z5484,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u49 Z2549 49),(R Z6086 u70 70),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3300 127),Z6882,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3641,(R Z7035 u70 70),(R u1 Z91 1)⟩,⟨Z1236,(R Z4842 u106 106),Z1236,Z1236⟩,⟨Z2121,Z5714,Z2121,Z2121⟩,⟨(R u40 Z2862 40),Z6431,(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨(R u88 Z385 88),Z3863,(R (R Z7176 u28 28) u82 82),(R u88 Z385 88)⟩,⟨Z1447,Z5111,Z1447,Z1447⟩,⟨(R u12 Z2261 12),Z5829,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3071,Z6663,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z646 79),Z4322,Z7358,(R u79 Z646 79)⟩,⟨Z1786,(R Z5265 u84 84),Z1786,Z1786⟩,⟨Z2401,Z5980,Z2401,Z2401⟩,⟨(R u94 Z3219 94),(R Z6777 u118 118),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u79 Z788 79),(R Z4663 u106 106),Z7737,(R u79 Z788 79)⟩,⟨(R Z1919 u102 102),Z5532,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2624 113),(R Z6123 u28 28),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3378,(R (R Z6901 u70 70) u82 82),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3708,Z7062,(R u12 Z149 12)⟩,⟨Z1286,Z4864,Z1286,Z1286⟩,⟨Z2146,Z5742,Z2146,Z2146⟩,⟨(R u113 Z2946 113),(R Z6476 u28 28),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3923,(R (R Z7233 u28 28) u82 82),(R u65 Z452 65)⟩,⟨(R u94 (R u86 Z1537 86) 94),Z5154,(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,⟨Z2318,(R Z5845 u106 106),Z2318,Z2318⟩,⟨Z3106,(R Z6703 u118 118),Z3106,Z3106⟩⟩,⟨⟨(R Z695 u30 30),Z4415,(R Z7422 u85 85),(R Z695 u30 30)⟩,⟨Z1818,(R Z5290 u84 84),Z1818,Z1818⟩,⟨(R Z2501 u104 104),Z6016,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3250 127),(R Z6825 u28 28),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z889 u22 22),(R Z4751 u84 84),Z7763,(R Z889 u22 22)⟩,⟨(R u40 (R u38 Z1937 38) 40),Z5564,(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,⟨Z2665,(R Z6164 u118 118),Z2665,Z2665⟩,⟨Z3454,(R Z6927 u70 70),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3759,(R Z7115 u28 28),(R u1 Z199 1)⟩,⟨(R u94 Z1326 94),(R Z4888 u106 106),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2203,(R Z5769 u106 106),Z2203,Z2203⟩,⟨Z2987,Z6555,Z2987,Z2987⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4046,(R Z7264 u82 82),(R (R Z508 u76 76) u106 106)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5179,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2347,Z5861,Z2347,Z2347⟩,⟨Z3122,(R Z6728 u70 70),Z3122,Z3122⟩⟩,⟨⟨(R u15 Z733 15),Z4522,Z7604,(R u15 Z733 15)⟩,⟨Z1834,(R Z5306 u84 84),Z1834,Z1834⟩,⟨(R u113 Z2532 113),(R Z6051 u70 70),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3268 63),Z6855,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z974,(R Z4770 u84 84),(R Z7815 u118 118),Z974⟩,⟨(R Z2025 u104 104),Z5583,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2695 u84 84),(R (R Z6225 u82 82) u118 118),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3505,(R (R (R Z6980 u28 28) u70 70) u118 118),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3525,(R Z6996 u70 70),(R u65 Z19 65)⟩,⟨(R (R Z995 u24 24) u28 28),(R (R Z4777 u84 84) u106 106),Z7837,(R (R Z995 u24 24) u28 28)⟩,⟨(R u40 (R u38 Z2032 38) 40),Z5613,(R u40 (R u38 Z2032 38) 40),(R u40 (R u38 Z2032 38) 40)⟩,⟨Z2700,Z6244,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z213 1),Z3765,Z7132,(R u1 Z213 1)⟩,⟨Z1341,Z4893,Z1341,Z1341⟩,⟨Z2217,Z5774,Z2217,Z2217⟩,⟨Z2998,(R Z6563 u118 118),Z2998,Z2998⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z4138,(R Z7271 u82 82),(R u15 (R u12 Z513 12) 15)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u30 30),Z5184,(R (R (R Z1628 u24 24) u28 28) u30 30),(R (R (R Z1628 u24 24) u28 28) u30 30)⟩,⟨Z2352,Z5866,Z2352,Z2352⟩,⟨(R u63 Z3127 63),(R Z6733 u85 85),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4538,(R Z7628 u118 118),(R u15 Z741 15)⟩,⟨Z1846,(R Z5311 u84 84),Z1846,Z1846⟩,⟨(R u113 Z2538 113),(R Z6064 u70 70),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3273 63),Z6871,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3614,(R Z7023 u70 70),(R u1 Z39 1)⟩,⟨(R Z1181 u85 85),Z4818,(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R u40 Z2048 40),Z5684,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u127 Z2837 127),(R Z6311 u85 85),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3842,Z7163,(R u79 Z334 79)⟩,⟨Z1393,(R Z5068 u84 84),Z1393,Z1393⟩,⟨(R u12 Z2246 12),(R Z5818 u106 106),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u63 Z3037 63),Z6612,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R u12 Z588 12) u28 28),(R Z4222 u84 84),(R Z7297 u85 85),(R (R u12 Z588 12) u28 28)⟩,⟨Z1712,(R Z5241 u84 84),Z1712,Z1712⟩,⟨(R u38 Z2368 38),Z5935,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3194,(R Z6756 u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),(R Z4621 u106 106),(R Z7673 u28 28),(R u15 (R u12 Z759 12) 15)⟩,⟨Z1871,Z5495,Z1871,Z1871⟩,⟨(R u113 Z2575 113),(R Z6092 u70 70),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3320,(R Z6888 u70 70),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3649,(R Z7043 u82 82),(R u65 Z115 65)⟩,⟨Z1259,(R Z4852 u106 106),Z1259,Z1259⟩,⟨(R Z2134 u106 106),Z5730,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u88 Z2892 88),(R Z6444 u118 118),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u1 Z414 1),Z3874,(R Z7187 u82 82),(R u1 Z414 1)⟩,⟨(R u94 Z1480 94),Z5140,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2276,Z5834,Z2276,Z2276⟩,⟨Z3085,Z6676,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z658 79),Z4350,(R Z7375 u118 118),(R u79 Z658 79)⟩,⟨Z1797,(R Z5271 u84 84),Z1797,Z1797⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5994,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3235 63),(R Z6790 u85 85),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4690,(R Z7746 u118 118),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u40 (R u38 Z1926 38) 40),Z5541,(R u40 (R u38 Z1926 38) 40),(R u40 (R u38 Z1926 38) 40)⟩,⟨(R u113 Z2636 113),Z6135,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3413,(R (R Z6908 u70 70) u82 82),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3722,(R Z7069 u85 85),(R u12 Z161 12)⟩,⟨Z1298,Z4877,Z1298,Z1298⟩,⟨Z2151,Z5750,Z2151,Z2151⟩,⟨(R u113 Z2956 113),(R Z6492 u28 28),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u12 Z470 12),Z3991,(R Z7249 u82 82),(R u12 Z470 12)⟩,⟨(R u94 (R u86 Z1543 86) 94),Z5167,(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,⟨Z2329,(R Z5850 u106 106),Z2329,Z2329⟩,⟨Z3111,(R (R Z6714 u70 70) u82 82),Z3111,Z3111⟩⟩,⟨⟨(R u94 Z707 94),Z4454,(R Z7487 u85 85),(R u94 Z707 94)⟩,⟨(R u40 Z1823 40),(R (R Z5295 u84 84) u106 106),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u49 Z2509 49),Z6028,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3256 127),Z6840,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z934,Z4757,(R Z7768 u118 118),Z934⟩,⟨(R u38 Z1942 38),(R Z5571 u106 106),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2670,(R (R Z6188 u28 28) u82 82),Z2670,Z2670⟩,⟨Z3462,(R (R Z6959 u28 28) u70 70),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3560,(R Z7000 u70 70),(R u65 Z24 65)⟩,⟨(R Z1046 u22 22),(R Z4782 u84 84),Z7841,(R Z1046 u22 22)⟩,⟨(R u40 Z2036 40),(R Z5635 u106 106),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u49 Z2719 49),Z6256,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u38 Z256 38),Z3774,Z7136,(R u38 Z256 38)⟩,⟨(R Z1366 u28 28),Z4897,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2224,Z5778,Z2224,Z2224⟩,⟨Z3009,Z6571,Z3009,Z3009⟩⟩,⟨⟨(R u15 Z530 15),(R Z4162 u106 106),(R (R Z7281 u82 82) u118 118),(R u15 Z530 15)⟩,⟨(R u94 Z1645 94),Z5190,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u38 Z2356 38),Z5871,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3152 127),Z6740,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4558,(R Z7643 u28 28),(R u79 Z745 79)⟩,⟨Z1853,(R Z5457 u106 106),Z1853,Z1853⟩,⟨(R u49 Z2542 49),(R Z6072 u70 70),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3293 127),Z6875,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3618,(R Z7027 u70 70),(R u1 Z44 1)⟩,⟨(R u88 Z1217 88),Z4822,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2083,Z5700,Z2083,Z2083⟩,⟨(R u127 Z2847 127),(R (R Z6344 u85 85) u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3849,(R Z7168 u118 118),(R u79 Z343 79)⟩,⟨Z1433,(R Z5072 u84 84),Z1433,Z1433⟩,⟨(R u12 Z2252 12),(R Z5822 u106 106),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u127 Z3050 127),(R Z6623 u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z618,(R Z4238 u84 84),(R Z7338 u28 28),Z618⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5254 u84 84),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2390,(R Z5955 u70 70),Z2390,Z2390⟩,⟨(R Z3201 u30 30),(R (R Z6762 u82 82) u118 118),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u15 (R u12 Z763 12) 15),Z4636,(R Z7682 u28 28),(R u15 (R u12 Z763 12) 15)⟩,⟨Z1887,Z5503,Z1887,Z1887⟩,⟨(R u49 Z2596 49),(R Z6098 u70 70),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3327,(R Z6893 u70 70),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3694,(R Z7049 u82 82),(R u65 Z126 65)⟩,⟨Z1265,Z4856,Z1265,Z1265⟩,⟨Z2139,(R Z5735 u106 106),Z2139,Z2139⟩,⟨(R u49 Z2914 49),(R Z6456 u28 28),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3879,(R (R Z7215 u28 28) u82 82),(R u65 Z437 65)⟩,⟨(R u94 (R u86 Z1528 86) 94),Z5145,(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z5838 u106 106),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R Z3095 u28 28),(R Z6684 u118 118),(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨Z671,Z4366,(R Z7390 u118 118),Z671⟩,⟨Z1808,(R Z5275 u84 84),Z1808,Z1808⟩,⟨Z2454,Z6000,Z2454,Z2454⟩,⟨(R u63 Z3241 63),Z6815,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4701,Z7756,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1930 38),Z5547,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2654,Z6147,Z2654,Z2654⟩,⟨Z3432,(R (R Z6913 u70 70) u82 82),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3729,Z7098,(R (R Z188 u76 76) u84 84)⟩,⟨(R (R Z1314 u28 28) u30 30),Z4881,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2155,Z5762,Z2155,Z2155⟩,⟨Z2966,Z6539,Z2966,Z2966⟩⟩,⟨⟨(R u12 Z475 12),Z4010,(R Z7254 u82 82),(R u12 Z475 12)⟩,⟨(R u94 Z1549 94),Z5171,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2339,Z5854,Z2339,Z2339⟩,⟨Z3115,(R (R Z6719 u28 28) u70 70),Z3115,Z3115⟩⟩,⟨⟨(R u94 Z716 94),Z4470,(R Z7575 u28 28),(R u94 Z716 94)⟩,⟨Z1827,(R Z5299 u84 84),Z1827,Z1827⟩,⟨(R u113 Z2525 113),(R (R Z6034 u70 70) u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3260 127),Z6845,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z961,Z4762,(R Z7794 u118 118),Z961⟩,⟨(R u40 Z1978 40),Z5575,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2679,(R Z6200 u82 82),Z2679,Z2679⟩,⟨Z3489,(R (R Z6969 u70 70) u118 118),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3575,(R Z7008 u70 70),(R u65 Z28 65)⟩,⟨Z1142,Z4805,Z7845,Z1142⟩,⟨(R u40 Z2040 40),Z5644,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u38 Z2767 38),Z6275,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨Z300,Z3799,Z7149,Z300⟩,⟨Z1375,Z4901,Z1375,Z1375⟩,⟨Z2236,Z5782,Z2236,Z2236⟩,⟨(R Z3015 u106 106),Z6588,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u79 Z555 79),Z4186,(R (R Z7285 u82 82) u118 118),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5224 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2360,(R Z5886 u82 82),Z2360,Z2360⟩,⟨(R u127 Z3163 127),(R Z6746 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4570,(R Z7648 u28 28),(R u79 Z749 79)⟩,⟨Z1860,Z5469,Z1860,Z1860⟩,⟨(R u49 Z2546 49),(R Z6082 u70 70),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3297 127),(R Z6879 u118 118),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3633,(R Z7031 u70 70),(R u65 Z70 65)⟩,⟨(R u88 Z1228 88),Z4827,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2107,(R Z5710 u106 106),Z2107,Z2107⟩,⟨Z2855,Z6412,Z2855,Z2855⟩⟩,⟨⟨Z353,Z3859,(R Z7172 u118 118),Z353⟩,⟨(R (R Z1444 u76 76) u84 84),Z5104,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u12 Z2257 12),Z5826,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u127 Z3061 127),Z6656,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4251 u84 84),Z7354,(R u15 Z622 15)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5261 u84 84) u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R Z2398 u102 102),(R Z5964 u82 82),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u94 Z3213 94),Z6769,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4650 u106 106),(R Z7686 u28 28),(R u15 Z768 15)⟩,⟨Z1912,(R Z5525 u106 106),Z1912,Z1912⟩,⟨(R u113 Z2621 113),Z6108,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3357,(R Z6898 u70 70),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3704,(R Z7053 u85 85),(R u65 Z130 65)⟩,⟨Z1282,(R Z4861 u106 106),Z1282,Z1282⟩,⟨Z2143,Z5739,Z2143,Z2143⟩,⟨(R u49 Z2932 49),(R Z6472 u28 28),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3883,(R Z7224 u82 82),(R u65 Z447 65)⟩,⟨(R u94 Z1533 94),Z5151,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2295,(R Z5842 u106 106),Z2295,Z2295⟩,⟨Z3100,(R Z6696 u118 118),Z3100,Z3100⟩⟩,⟨⟨(R Z692 u30 30),Z4398,(R Z7395 u118 118),(R Z692 u30 30)⟩,⟨Z1814,(R Z5287 u84 84),Z1814,Z1814⟩,⟨Z2493,Z6011,Z2493,Z2493⟩,⟨(R u63 Z3247 63),(R Z6820 u28 28),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z885 u22 22),Z4722,Z7760,(R Z885 u22 22)⟩,⟨(R u38 Z1934 38),(R Z5559 u106 106),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2660,Z6155,Z2660,Z2660⟩,⟨Z3439,(R Z6919 u70 70),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3735,(R Z7108 u28 28),(R (R Z192 u76 76) u84 84)⟩,⟨(R u94 Z1320 94),(R Z4885 u106 106),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2162,Z5766,Z2162,Z2162⟩,⟨Z2981,Z6548,Z2981,Z2981⟩⟩,⟨⟨Z502,Z4026,(R Z7261 u82 82),Z502⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5175 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2343,Z5858,Z2343,Z2343⟩,⟨Z3119,(R Z6725 u70 70),Z3119,Z3119⟩⟩,⟨⟨(R u15 Z730 15),Z4506,Z7592,(R u15 Z730 15)⟩,⟨(R u40 Z1831 40),(R Z5303 u84 84),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u113 Z2529 113),(R Z6040 u70 70),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3265 63),Z6851,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z967 u84 84),Z4766,Z7808,(R Z967 u84 84)⟩,⟨Z2019,Z5579,Z2019,Z2019⟩,⟨Z2687,(R Z6216 u82 82),Z2687,Z2687⟩,⟨Z3496,(R (R Z6977 u28 28) u70 70),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3591,(R Z7013 u70 70),Z35⟩,⟨(R u88 Z1161 88),Z4811,(R Z7849 u118 118),(R u88 Z1161 88)⟩,⟨(R u40 (R u38 Z2044 38) 40),Z5664,(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,⟨(R u63 Z2815 63),(R Z6286 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z317 15),Z3827,Z7159,(R u15 Z317 15)⟩,⟨Z1388,(R Z5063 u84 84),Z1388,Z1388⟩,⟨Z2241,Z5786,Z2241,Z2241⟩,⟨(R u63 Z3024 63),(R Z6596 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u12 Z567 12),(R Z4206 u84 84),(R Z7289 u82 82),(R u12 Z567 12)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5231 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2364,(R Z5907 u28 28),Z2364,Z2364⟩,⟨Z3175,(R Z6751 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z753 79),Z4577,(R Z7655 u28 28),(R u79 Z753 79)⟩,⟨(R Z1867 u104 104),(R Z5488 u106 106),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u49 Z2550 49),(R Z6087 u70 70),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3316,(R Z6883 u118 118),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3642,(R (R Z7036 u70 70) u118 118),(R u1 Z92 1)⟩,⟨Z1241,Z4843,Z1241,Z1241⟩,⟨Z2122,(R Z5725 u106 106),Z2122,Z2122⟩,⟨(R u40 Z2865 40),Z6432,(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨(R u88 Z396 88),Z3864,(R Z7180 u82 82),(R u88 Z396 88)⟩,⟨Z1464,Z5112,Z1464,Z1464⟩,⟨(R u12 Z2262 12),Z5830,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3073,(R Z6667 u118 118),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z647 79),Z4326,(R Z7360 u118 118),(R u79 Z647 79)⟩,⟨Z1787,(R Z5266 u84 84),Z1787,Z1787⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5984 u28 28),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u94 Z3222 94),Z6778,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u79 Z793 79),Z4678,Z7738,(R u79 Z793 79)⟩,⟨(R Z1920 u102 102),Z5534,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2632 113),(R Z6124 u28 28),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3395,(R (R (R Z6902 u70 70) u82 82) u85 85),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3715,Z7063,(R u12 Z150 12)⟩,⟨Z1287,Z4865,Z1287,Z1287⟩,⟨Z2147,Z5743,Z2147,Z2147⟩,⟨(R u113 Z2947 113),(R Z6480 u28 28),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z455,Z3931,(R (R Z7234 u28 28) u82 82),Z455⟩,⟨(R u94 Z1538 94),Z5155,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2319,(R Z5846 u106 106),Z2319,Z2319⟩,⟨Z3107,(R Z6704 u118 118),Z3107,Z3107⟩⟩,⟨⟨(R Z696 u30 30),Z4422,(R (R Z7431 u28 28) u85 85),(R Z696 u30 30)⟩,⟨(R u40 Z1819 40),(R Z5291 u84 84),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R Z2502 u104 104),Z6019,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3251 127),(R Z6826 u28 28),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z917,Z4753,(R Z7764 u118 118),Z917⟩,⟨(R u40 (R u38 Z1938 38) 40),(R Z5566 u106 106),(R u40 (R u38 Z1938 38) 40),(R u40 (R u38 Z1938 38) 40)⟩,⟨Z2666,Z6168,Z2666,Z2666⟩,⟨Z3455,(R Z6929 u70 70),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3760,(R (R Z7116 u28 28) u118 118),(R u1 Z200 1)⟩,⟨(R u94 Z1327 94),Z4889,(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨Z2211,(R Z5770 u106 106),Z2211,Z2211⟩,⟨Z2989,Z6558,Z2989,Z2989⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4122 u84 84),(R Z7267 u82 82),(R (R Z509 u76 76) u106 106)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5180,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2348,Z5862,Z2348,Z2348⟩,⟨Z3123,(R (R Z6729 u70 70) u118 118),Z3123,Z3123⟩⟩,⟨⟨(R u15 Z734 15),(R Z4525 u106 106),Z7611,(R u15 Z734 15)⟩,⟨(R u40 Z1835 40),(R Z5307 u84 84),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u113 Z2533 113),(R (R Z6054 u28 28) u70 70),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3269 63),Z6857,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z980,(R Z4772 u84 84),(R Z7817 u118 118),Z980⟩,⟨(R Z2027 u104 104),Z5584,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2696 u84 84),(R (R Z6226 u82 82) u118 118),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3506,(R (R Z6981 u28 28) u70 70),Z3506,Z3506⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36873 ok36873)
