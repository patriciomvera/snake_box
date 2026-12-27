import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1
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
private def s36540 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211559) (lf 108861046964236) (lf 57349)) (node (lf 8117288054694580748428) (lf 927843788759089210) (lf 7969939299124273365052) (lf 8117288054694580748428)) (node (lf 48933166964745) (lf 8043681221830785957916) (lf 48933166964745) (lf 48933166964745)) (node (lf 1990891) (lf 122605479067668) (lf 1990891) (lf 1990891))) (node (node (lf 13745036271623) (lf 3162451) (lf 7969903248337021779988) (lf 13745036271623)) (node (lf 12282290311) (lf 13087146068) (lf 12282290311) (lf 12282290311)) (node (lf 130306960629957) (lf 113255335444526) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727060930667) (lf 122608163455032) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1224988445433233416) (lf 3441021) (lf 120957285662756) (lf 1224988445433233416)) (node (lf 3422855189) (lf 117653516058640) (lf 3422855189) (lf 3422855189)) (node (lf 119311441649815) (lf 981894675969933376) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056315) (lf 1044950569250971730) (lf 2056315) (lf 2056315))) (node (node (lf 84626873552489231146975240) (lf 107212585173016) (lf 118759201898546) (lf 84626873552489231146975240)) (node (lf 16980091067) (lf 900803493995544600) (lf 16980091067) (lf 16980091067)) (node (lf 68725987057693) (lf 1008923970718318676) (lf 68725987057693) (lf 68725987057693)) (node (lf 1958079) (lf 111059801817096) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1204359) (lf 3375413) (lf 8707854071681992327180) (lf 1204359)) (node (lf 1319063) (lf 5637668899) (lf 115461874925636) (lf 1319063)) (node (lf 128107668906121) (lf 963856087936303132) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906676933) (lf 122606552809508) (lf 15906676933) (lf 15906676933))) (node (node (lf 900803497552822404) (lf 3391835) (lf 8707908119275567382548) (lf 900803497552822404)) (node (lf 10994736881380117200906) (lf 138549404860528) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 131405532717199) (lf 837769590544482358) (lf 131405532717199) (lf 131405532717199)) (node (lf 7584210991) (lf 12819333180) (lf 7584210991) (lf 7584210991))) (node (node (lf 12013756563) (lf 109964249595939) (lf 103365233573926) (lf 12013756563)) (node (lf 93694038668630720082395158) (lf 1135024762163740688) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332287234073) (lf 7516880960) (lf 53332287234073) (lf 53332287234073)) (node (lf 16846250171) (lf 6936642379230459625480) (lf 16846250171) (lf 16846250171))) (node (node (lf 972861642219094152) (lf 89620667334684) (lf 909834881834975288) (lf 972861642219094152)) (node (lf 565315) (lf 981868287690965016) (lf 565315) (lf 565315)) (node (lf 139103322218653) (lf 1826879) (lf 139103322218653) (lf 139103322218653)) (node (lf 3227907) (lf 7453151215494289850380) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630618117) (lf 3473729) (lf 6936777493816350752788) (lf 4630618117)) (node (lf 2214830097) (lf 138551552344128) (lf 115462009143366) (lf 2214830097)) (node (lf 120410416455883) (lf 963870381587218478) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040911015) (lf 122606687027238) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624500363) (lf 3514795) (lf 8117369123332002562084) (lf 13624500363)) (node (lf 1941645) (lf 85764994203664) (lf 1941645) (lf 1941645)) (node (lf 120410953375891) (lf 100063075008566) (lf 120410953375891) (lf 120410953375891)) (node (lf 2023667) (lf 1004421477313478724) (lf 2023667) (lf 2023667))) (node (node (lf 86321931657349) (lf 113260637044752) (lf 107763548586026) (lf 86321931657349)) (node (lf 1531963) (lf 837753097467314200) (lf 1531963) (lf 1531963)) (node (lf 51133398278219) (lf 9298077857433082495048) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599005) (lf 93467615510536) (lf 16980599005) (lf 16980599005))) (node (node (lf 14698111123) (lf 109962102112302) (lf 1062960569982206008) (lf 14698111123)) (node (lf 112713432342661) (lf 918820090991198236) (lf 112713432342661) (lf 112713432342661)) (node (lf 1827023) (lf 14966390792) (lf 1827023) (lf 1827023)) (node (lf 3244301) (lf 6936723446222775697420) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1543577607) (lf 3408201) (lf 7231970434992514236436) (lf 1543577607)) (node (lf 352291) (lf 981896882039767116) (lf 8707836091368343273546) (lf 352291)) (node (lf 42336231399437) (lf 5637668910) (lf 42336231399437) (lf 42336231399437)) (node (lf 1908965) (lf 14966669354) (lf 1908965) (lf 1908965))) (node (node (lf 1171471) (lf 3285391) (lf 8707709969688055742500) (lf 1171471)) (node (lf 32439284424723) (lf 117653515911184) (lf 32439284424723) (lf 32439284424723)) (node (lf 51132995510293) (lf 900822185693216826) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023667) (lf 1062972121162809418) (lf 2023667) (lf 2023667))) (node (node (lf 12282175639) (lf 89620398735384) (lf 7305757427780161077298) (lf 12282175639)) (node (lf 9224227824150620029082) (lf 819738702581776408) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1810525) (lf 963882476215369804) (lf 1810525) (lf 1810525)) (node (lf 1007711) (lf 7305757404690416893960) (lf 1007711) (lf 1007711))) (node (node (lf 85837127663781805736230924) (lf 837769597188259894) (lf 107764756545596) (lf 85837127663781805736230924)) (node (lf 127008023060679) (lf 7896044218846057807900) (lf 127008023060679) (lf 127008023060679)) (node (lf 942181) (lf 1004410478438940684) (lf 942181) (lf 942181)) (node (lf 3391773) (lf 1044912086343680012) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 548869) (lf 3162411) (lf 7748542315054057996300) (lf 548869)) (node (lf 8117414157133615890572) (lf 1008913531397734458) (lf 8707854098070271393852) (lf 8117414157133615890572)) (node (lf 57729259970569) (lf 7600977378459460927516) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990819) (lf 9932627988) (lf 1990819) (lf 1990819))) (node (node (lf 40133852274697) (lf 3342675) (lf 120956211920916) (lf 40133852274697)) (node (lf 11208532105) (lf 1008923975214694486) (lf 11208532105) (lf 11208532105)) (node (lf 1062970472097464516) (lf 123151745450030) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 68727060930637) (lf 1564728) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1204243) (lf 3359103) (lf 8117513238520078680100) (lf 1204243)) (node (lf 4093943829) (lf 138546787123216) (lf 4093943829) (lf 4093943829)) (node (lf 9076798002144061472918) (lf 927853678659469376) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389615675) (lf 6051162634893771505672) (lf 8389615675) (lf 8389615675))) (node (node (lf 84628054252200188107210760) (lf 85766202220572) (lf 8707854092572713254962) (lf 84628054252200188107210760)) (node (lf 532543) (lf 9298059816646293913624) (lf 532543) (lf 532543)) (node (lf 68725718491165) (lf 119854284357716) (lf 68725718491165) (lf 68725718491165)) (node (lf 8658067553) (lf 127552476479496) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1335435) (lf 3522871) (lf 6936714443421567451156) (lf 1335435)) (node (lf 1269911) (lf 117660831105088) (lf 129755526299716) (lf 1269911)) (node (lf 8560262138234951729288) (lf 1134992876326518812) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1892455) (lf 1004411579561197604) (lf 1892455) (lf 1892455))) (node (node (lf 5033271307) (lf 3539291) (lf 765702100364902436) (lf 5033271307)) (node (lf 1053944578863022218) (lf 819738698689216528) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1071978770998050958) (lf 100061195796534) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 131407344877774) (lf 1004423675799896124) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1220629) (lf 83567380201488) (lf 118758396592166) (lf 1220629)) (node (lf 100617327796375) (lf 6715317487938654404632) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709622509769) (lf 117655261069376) (lf 123709622509769) (lf 123709622509769)) (node (lf 68727732019293) (lf 8117233999950018412552) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1946378259) (lf 981874339434151964) (lf 990899676335603768) (lf 1946378259)) (node (lf 1614019) (lf 8043744270026546003992) (lf 1614019) (lf 1614019)) (node (lf 1135030266232520860) (lf 1004393985495842824) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3318163) (lf 8117234002149041668108) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9463472261) (lf 3178821) (lf 7748434233061047418900) (lf 9463472261)) (node (lf 4362346521) (lf 981894683016511560) (lf 129755660517446) (lf 4362346521)) (node (lf 120410282221707) (lf 102258876825646) (lf 120410282221707) (lf 120410282221707)) (node (lf 9076870068535266164902) (lf 1004413778718703654) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 15944059559941) (lf 3228003) (lf 891802890870915108) (lf 15944059559941)) (node (lf 1062952877562298508) (lf 918820090991050768) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 981902380672499858) (lf 9298140897932261146678) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577880275) (lf 1004413780866187334) (lf 16577880275) (lf 16577880275))) (node (node (lf 83572884127876) (lf 123156241842192) (lf 8117477213021594533930) (lf 83572884127876)) (node (lf 67623924883483) (lf 927825091356901400) (lf 67623924883483) (lf 67623924883483)) (node (lf 104575551798932480008470554) (lf 109958679658568) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 17249050813) (lf 97865662087176) (lf 17249050813) (lf 17249050813))) (node (node (lf 1286173) (lf 113260637044782) (lf 15570108472) (lf 1286173)) (node (lf 1026930679425286276) (lf 85769423536156) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 106390194929471084095537184) (lf 990896930509520904) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3408145) (lf 801717703244398604) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4765048839) (lf 3244363) (lf 7453367392674450538516) (lf 4765048839)) (node (lf 1400995) (lf 981897979403911246) (lf 127557442535506) (lf 1400995)) (node (lf 59929625468997) (lf 7516717102) (lf 59929625468997) (lf 59929625468997)) (node (lf 7315742763) (lf 122607492333618) (lf 7315742763) (lf 7315742763))) (node (node (lf 5301739535) (lf 3457393) (lf 7748515306650433257508) (lf 5301739535)) (node (lf 133603213631667) (lf 100059853537296) (lf 133603213631667) (lf 133603213631667)) (node (lf 12544200349672429617172) (lf 7896125300132025040954) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 16577880279) (lf 14496292952) (lf 16577880279) (lf 16577880279))) (node (node (lf 12282159239) (lf 918817891967852568) (lf 8117414167024857743410) (lf 12282159239)) (node (lf 4362575931) (lf 837753099212242968) (lf 4362575931) (lf 4362575931)) (node (lf 53332555816989) (lf 1135019264605585484) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105591) (lf 8560136001704948105224) (lf 2105591) (lf 2105591))) (node (node (lf 121506572230797) (lf 900827140072210486) (lf 8560172059089269456956) (lf 121506572230797)) (node (lf 118211393151111) (lf 900805692213428252) (lf 118211393151111) (lf 118211393151111)) (node (lf 843811) (lf 12818939916) (lf 843811) (lf 843811)) (node (lf 3359007) (lf 7969840193544191967244) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 155659) (lf 3326251) (lf 115458116829196) (lf 155659)) (node (lf 778273) (lf 109955995164736) (lf 8117459212916736180292) (lf 778273)) (node (lf 128106595147973) (lf 8265060165114212745244) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047258149) (lf 1004421474092253204) (lf 7047258149) (lf 7047258149))) (node (node (lf 9740205143287027277830) (lf 3359063) (lf 8117513229723985657876) (lf 9740205143287027277830)) (node (lf 15637733513) (lf 1008926174237950042) (lf 15637733513) (lf 15637733513)) (node (lf 8707854107422429315212) (lf 1008923970718318638) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16980484331) (lf 118760074313784) (lf 16980484331) (lf 16980484331))) (node (node (lf 5570256915) (lf 3539327) (lf 8707854084876131860516) (lf 5570256915)) (node (lf 1387141673934684180) (lf 112155823800336) (lf 1387141673934684180) (lf 1387141673934684180)) (node (lf 48934106603593) (lf 1008918473160097856) (lf 48934106603593) (lf 48934106603593)) (node (lf 8255135803) (lf 7231754255613330292744) (lf 8255135803) (lf 8255135803))) (node (node (lf 119307280507017) (lf 900805692213190684) (lf 909830483788398648) (lf 119307280507017)) (node (lf 1564859) (lf 8043699234030272217112) (lf 1564859) (lf 1564859)) (node (lf 123709890977997) (lf 138546787516500) (lf 123709890977997) (lf 123709890977997)) (node (lf 8657838145) (lf 8560280116893024223240) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 7158066364012550996100) (lf 3440955) (lf 7748371182666264117268) (lf 7158066364012550996100)) (node (lf 1237135) (lf 123156241842240) (lf 8117540277710028996676) (lf 1237135)) (node (lf 50033081294923) (lf 981870488190664732) (lf 50033081294923) (lf 50033081294923)) (node (lf 7047274535) (lf 11006631972) (lf 7047274535) (lf 7047274535))) (node (node (lf 9597722763) (lf 3277149) (lf 8560054952304818077732) (lf 9597722763)) (node (lf 1941675) (lf 918817891967762448) (lf 1941675) (lf 1941675)) (node (lf 50033618231379) (lf 7527172402059630149686) (lf 50033618231379) (lf 50033618231379)) (node (lf 1657395039200723048) (lf 909834883244310596) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1946361877) (lf 13086605328) (lf 6936777505910978658346) (lf 1946361877)) (node (lf 1107989974220161174) (lf 7526974227183351070744) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 119311441666201) (lf 123152819290176) (lf 119311441666201) (lf 119311441666201)) (node (lf 68726792364093) (lf 7305649318299359805448) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6107127827) (lf 107212853608476) (lf 945864778902454328) (lf 6107127827)) (node (lf 1613893) (lf 9298140881439586730008) (lf 1613893) (lf 1613893)) (node (lf 1826911) (lf 122604673761288) (lf 1826911) (lf 1826911)) (node (lf 3383707) (lf 6936714439023520940044) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11074117765) (lf 3293509) (lf 846758097833099284) (lf 11074117765)) (node (lf 6510092321) (lf 1135017065582231587) (lf 115462277578826) (lf 6510092321)) (node (lf 8634058124478226456770) (lf 963872580610506798) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 13282160193960349040712) (lf 1004418176765280294) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 9887797112474035109892) (lf 3211625) (lf 990882084149461028) (lf 9887797112474035109892)) (node (lf 11142328850567594852390) (lf 1008892084880637968) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 48933972369477) (lf 927843783054721082) (lf 48933972369477) (lf 48933972369477)) (node (lf 16309182643) (lf 1004418178912763974) (lf 16309182643) (lf 16309182643))) (node (node (lf 1677910035) (lf 138549404860432) (lf 882803388063350834) (lf 1677910035)) (node (lf 94905178124558541550600218) (lf 83570400280600) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138003542139091) (lf 963880278936961096) (lf 138003542139091) (lf 138003542139091)) (node (lf 139104127525053) (lf 846751500763332616) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 51129237020685) (lf 117658683621422) (lf 1044950569250865208) (lf 51129237020685)) (node (lf 98531217821735768226848834) (lf 7527091322972686172188) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 123709890961569) (lf 1004384090159480844) (lf 123709890961569) (lf 123709890961569)) (node (lf 3522833) (lf 8117369110137863028748) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13355786375) (lf 3391821) (lf 8117450179329202356244) (lf 13355786375)) (node (lf 1351813) (lf 117660831105108) (lf 129756868477016) (lf 1351813)) (node (lf 12249124504285601153092) (lf 109956800512046) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 15906726091) (lf 1004410480989077554) (lf 15906726091) (lf 15906726091))) (node (node (lf 5301723143) (lf 3539315) (lf 8707745998485074772004) (lf 5301723143)) (node (lf 1089971177395601554) (lf 102258876825616) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 48934106488855) (lf 981886979388637242) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577650871) (lf 14967079004) (lf 16577650871) (lf 16577650871))) (node (node (lf 13745439023113) (lf 927848735823216664) (lf 107764085456946) (lf 13745439023113)) (node (lf 8389107771) (lf 927825091357048856) (lf 8389107771) (lf 8389107771)) (node (lf 68725718605901) (lf 1008918474234003532) (lf 68725718605901) (lf 68725718605901)) (node (lf 2056439) (lf 8117450172732132589576) (lf 2056439) (lf 2056439))) (node (node (lf 121506840682645) (lf 1008906383028650038) (lf 8560181066288524214332) (lf 121506840682645)) (node (lf 8486430125394151096454) (lf 963856087936139292) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925349) (lf 990896930777956364) (lf 1925349) (lf 1925349)) (node (lf 3522847) (lf 7453367388276404027404) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204357) (lf 3457327) (lf 129751768203276) (lf 1204357)) (node (lf 778267) (lf 112155286855744) (lf 7748542345840383574084) (lf 778267)) (node (lf 128106595147913) (lf 7896134290838605381660) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906709733) (lf 1004396186398179364) (lf 15906709733) (lf 15906709733))) (node (node (lf 10268778629) (lf 3178841) (lf 8560262109091584475156) (lf 10268778629)) (node (lf 127554490237064) (lf 1135026963804553306) (lf 127554490237064) (lf 127554490237064)) (node (lf 12322920488879339945998) (lf 1135026961187029038) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16980484301) (lf 129755190755384) (lf 16980484301) (lf 16980484301))) (node (node (lf 12013707411) (lf 10939293742) (lf 7231925408891845099558) (lf 12013707411)) (node (lf 31339772698647) (lf 113255335444496) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106505241) (lf 963883575726948416) (lf 48934106505241) (lf 48934106505241)) (node (lf 16980598971) (lf 8117197971152999383048) (lf 16980598971) (lf 16980598971))) (node (node (lf 119307817394313) (lf 918820090991370268) (lf 990895278289027128) (lf 119307817394313)) (node (lf 96718788228421268288241696) (lf 927825091759816728) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 121510733389981) (lf 9298167937122211463254) (lf 121510733389981) (lf 121510733389981)) (node (lf 3162371) (lf 6124985642184786214924) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483101701) (lf 3350935) (lf 8707601874500905631764) (lf 2483101701)) (node (lf 1826959) (lf 13087146048) (lf 8707854102468317904964) (lf 1826959)) (node (lf 99739700883462732043010058) (lf 1134992876326748188) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040927463) (lf 1004421475165995044) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476787339) (lf 3408225) (lf 7305712384087305895972) (lf 11476787339)) (node (lf 1351821) (lf 981868287690473488) (lf 1351821) (lf 1351821)) (node (lf 102157552558725185994768402) (lf 7896125297933001785398) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8255332435) (lf 14966882372) (lf 8255332435) (lf 8255332435))) (node (node (lf 5704458261) (lf 10939269136) (lf 1044928579018096682) (lf 5704458261)) (node (lf 3825655833) (lf 8043483061248158040088) (lf 3825655833) (lf 3825655833)) (node (lf 15101272217) (lf 7896125307828606435400) (lf 15101272217) (lf 15101272217)) (node (lf 114852675792889672121417788) (lf 91268592222216) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10537361547) (lf 102265520603182) (lf 945866977925742648) (lf 10537361547)) (node (lf 97926681079912863791333380) (lf 819740897712652316) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 778319) (lf 1004410478170505224) (lf 778319) (lf 778319)) (node (lf 3293449) (lf 7969732107153134878732) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221798021) (lf 3227975) (lf 972858889278521364) (lf 13221798021)) (node (lf 123156108116120) (lf 112161125466188) (lf 129755928952906) (lf 123156108116120)) (node (lf 8634058124478159274122) (lf 1135009369000722478) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15638257865) (lf 1004410480452206634) (lf 15638257865) (lf 15638257865))) (node (node (lf 10537246853) (lf 3195245) (lf 103365099356196) (lf 10537246853)) (node (lf 3959873587) (lf 4295344144) (lf 3959873587) (lf 3959873587)) (node (lf 46734814781461) (lf 1008908577555349562) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023543) (lf 14966931530) (lf 2023543) (lf 2023543))) (node (node (lf 3691175955) (lf 107212584632344) (lf 990889780730855474) (lf 3691175955)) (node (lf 102816351084699) (lf 7527091320773662916632) (lf 102816351084699) (lf 102816351084699)) (node (lf 8191345281055680184474) (lf 1008916275210747976) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056879) (lf 945830694041878536) (lf 1056879) (lf 1056879))) (node (node (lf 85837127537679366701088780) (lf 123151745310766) (lf 1062968266563715128) (lf 85837127537679366701088780)) (node (lf 98531217821735768159698950) (lf 837755296893321244) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1153045214564941984) (lf 1004400582834143244) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3408153) (lf 909804095509299212) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13355901063) (lf 3440975) (lf 7969885233938512265236) (lf 13355901063)) (node (lf 56628540203047) (lf 123156241842260) (lf 8707836095766389784658) (lf 56628540203047)) (node (lf 112713566560397) (lf 112155823800366) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846250155) (lf 14966734898) (lf 16846250155) (lf 16846250155))) (node (node (lf 113259295359110) (lf 3219847) (lf 111061680865316) (lf 113259295359110)) (node (lf 3825623077) (lf 109955995140112) (lf 3825623077) (lf 3825623077)) (node (lf 103367511432038939215151126) (lf 9298167921729048674362) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2105561) (lf 15839256684) (lf 2105561) (lf 2105561))) (node (node (lf 48929945329673) (lf 981891931351760920) (lf 8560181060790966075442) (lf 48929945329673)) (node (lf 68723839311901) (lf 1008889885857677336) (lf 68723839311901) (lf 68723839311901)) (node (lf 68725987057749) (lf 1008919572671791182) (lf 68725987057749) (lf 68725987057749)) (node (lf 2023663) (lf 7969885227341442498568) (lf 2023663) (lf 2023663))) (node (node (lf 121506572181645) (lf 102265520652346) (lf 118759872987196) (lf 121506572181645)) (node (lf 48933166964805) (lf 1134992876326354972) (lf 48933166964805) (lf 48933166964805)) (node (lf 1925351) (lf 1062972117002059788) (lf 1925351) (lf 1925351)) (node (lf 3260709) (lf 8117450174931155845132) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 90117) (lf 3227943) (lf 8560181039900245147660) (lf 90117)) (node (lf 8117414157133615939732) (lf 107214866645050) (lf 8117540273311982485564) (lf 8117414157133615939732)) (node (lf 57729259986953) (lf 8265042150715703230492) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925315) (lf 1004406080929234964) (lf 1925315) (lf 1925315))) (node (node (lf 40133315338247) (lf 3195219) (lf 8707773011286746021908) (lf 40133315338247)) (node (lf 15503646887) (lf 138549404860500) (lf 15503646887) (lf 15503646887)) (node (lf 121509793800333) (lf 1008919572671741998) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129722712141) (lf 122608700391480) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1224996691971784716) (lf 3473789) (lf 127554355527716) (lf 1224996691971784716)) (node (lf 4094107685) (lf 119852807749648) (lf 4094107685) (lf 4094107685)) (node (lf 9076798002144061571270) (lf 1008916274136809536) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389615731) (lf 1044956072647655516) (lf 8389615731) (lf 8389615731))) (node (node (lf 84628054144109948558278664) (lf 89620667023388) (lf 120958225186866) (lf 84628054144109948558278664)) (node (lf 139100906021021) (lf 7896107267041817853976) (lf 139100906021021) (lf 139100906021021)) (node (lf 68725718556749) (lf 117655261069396) (lf 68725718556749) (lf 68725718556749)) (node (lf 9445859000902036996286) (lf 115457848393736) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1335431) (lf 3424565) (lf 6125057704176870785044) (lf 1335431)) (node (lf 1319055) (lf 10939433024) (lf 118760409858116) (lf 1319055)) (node (lf 1044953874296258756) (lf 981870486714220572) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1876165) (lf 860290893927120932) (lf 1876165) (lf 1876165))) (node (node (lf 1138699) (lf 3440987) (lf 747687701855387684) (lf 1138699)) (node (lf 12550758539) (lf 138551552344176) (lf 12550758539) (lf 12550758539)) (node (lf 131405532684431) (lf 7527109351664846848054) (lf 131405532684431) (lf 131405532684431)) (node (lf 7449731119) (lf 12617244732) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161240211) (lf 113260637044803) (lf 8707709970787567370278) (lf 14161240211)) (node (lf 93696104730989123407855638) (lf 1135030259721961488) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12691792317210438565960) (lf 138546787287104) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 16846119099) (lf 7231790284410349322248) (lf 16846119099) (lf 16846119099))) (node (node (lf 972865490711134344) (lf 85767544659996) (lf 13153894456) (lf 972865490711134344)) (node (lf 581699) (lf 1008889885857841176) (lf 581699) (lf 581699)) (node (lf 139103053652125) (lf 1004379691844468744) (lf 139103053652125) (lf 139103053652125)) (node (lf 3260675) (lf 81373255860236) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2483200005) (lf 3506497) (lf 7231925398996240449556) (lf 2483200005)) (node (lf 4362346525) (lf 918844288233209928) (lf 118760544075846) (lf 4362346525)) (node (lf 129206509478091) (lf 981884780365135918) (lf 129206509478091) (lf 129206509478091)) (node (lf 16577781959) (lf 882796792805621798) (lf 16577781959) (lf 16577781959))) (node (node (lf 7453250302387237781643) (lf 3539297) (lf 8707664933691781955620) (lf 7453250302387237781643)) (node (lf 12684927117) (lf 837755296490422288) (lf 12684927117) (lf 12684927117)) (node (lf 133605092909203) (lf 1135007169977679926) (lf 133605092909203) (lf 133605092909203)) (node (lf 2056435) (lf 1004423676336767044) (lf 2056435) (lf 2056435))) (node (node (lf 702645114753925252) (lf 10939432976) (lf 8560172049193664806954) (lf 702645114753925252)) (node (lf 33539064487979) (lf 83567179055128) (lf 33539064487979) (lf 33539064487979)) (node (lf 67626206978123) (lf 963880277192114248) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980598973) (lf 8560054936911655288840) (lf 16980598973) (lf 16980598973))) (node (node (lf 12550627467) (lf 109955995164718) (lf 14093533240) (lf 12550627467)) (node (lf 1026932878649893058) (lf 85767544487964) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1843297) (lf 1004418174752014344) (lf 1843297) (lf 1843297)) (node (lf 3293453) (lf 91268860657676) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2617319431) (lf 3424585) (lf 103364025614356) (lf 2617319431)) (node (lf 417827) (lf 1008918477656555596) (lf 8707854105766852788298) (lf 417827)) (node (lf 59929625469003) (lf 117653516058670) (lf 59929625469003) (lf 59929625469003)) (node (lf 1908937) (lf 1004418177033715754) (lf 1908937) (lf 1908937))) (node (node (lf 1140973579) (lf 3375473) (lf 7305793448880598712356) (lf 1140973579)) (node (lf 63225878437907) (lf 119852807602192) (lf 63225878437907) (lf 63225878437907)) (node (lf 12544200349672429731908) (lf 9298059835337991585850) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 2023655) (lf 14093639762) (lf 2023655) (lf 2023655))) (node (node (lf 14429659287) (lf 83567380529176) (lf 103366038880306) (lf 14429659287)) (node (lf 9224227824150619963546) (lf 9297978751853001097240) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332555817045) (lf 981896874993287244) (lf 53332555817045) (lf 53332555817045)) (node (lf 974959) (lf 103363220307976) (lf 974959) (lf 974959))) (node (node (lf 86322065875085) (lf 878304194132918326) (lf 7748515319844572790844) (lf 86322065875085)) (node (lf 118210990497927) (lf 8264979100320919928860) (lf 118210990497927) (lf 118210990497927)) (node (lf 876647) (lf 1004411577950584844) (lf 876647) (lf 876647)) (node (lf 3473693) (lf 1062926485121597452) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 90119) (lf 3195179) (lf 7969903243938975268876) (lf 90119)) (node (lf 270363) (lf 102265521045562) (lf 7453376426261984362564) (lf 270363)) (node (lf 57730333745161) (lf 918820091528314908) (lf 57730333745161) (lf 57730333745161)) (node (lf 8929278100447367282850) (lf 9932890132) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9739988966106397196292) (lf 3391829) (lf 127553281785876) (lf 9739988966106397196292)) (node (lf 15637733541) (lf 1008923977362178134) (lf 15637733541) (lf 15637733541)) (node (lf 990904631520952460) (lf 7516880942) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13429734148749317144652) (lf 778296) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 1543675923) (lf 3383707) (lf 8117540260117842952228) (lf 1543675923)) (node (lf 11363464596172407341076) (lf 918844280247222288) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 9076798001593970114710) (lf 112155823800384) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8255332443) (lf 6567671468958578475016) (lf 8255332443) (lf 8255332443))) (node (node (lf 84628054252200188107194376) (lf 89620667170844) (lf 8707908135768241799218) (lf 84628054252200188107194376)) (node (lf 516155) (lf 7600977376260437671960) (lf 516155) (lf 516155)) (node (lf 105180088500219139439820828) (lf 1135026961187029076) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 8658067521) (lf 129751499767816) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1597579) (lf 3277113) (lf 7231862348601457147924) (lf 1597579)) (node (lf 1269903) (lf 119857706909760) (lf 8117513256112264724548) (lf 1269903)) (node (lf 1044953874296258696) (lf 8043744272225569259548) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7449944167) (lf 1004413778584485924) (lf 7449944167) (lf 7449944167))) (node (node (lf 2885902347) (lf 3178845) (lf 6936741473815424745508) (lf 2885902347)) (node (lf 1400997) (lf 837753097467133968) (lf 1400997) (lf 1400997)) (node (lf 1071978770998018190) (lf 1008906378532094006) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 62129856946281) (lf 1062954528037240892) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1677893651) (lf 107212584452112) (lf 127554489745446) (lf 1677893651)) (node (lf 135801968418983) (lf 6862891440528599253016) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101272279) (lf 1135024762163740736) (lf 15101272279) (lf 15101272279)) (node (lf 68727732019261) (lf 8559955857719852957704) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 3959660571) (lf 1008895937198424092) (lf 1044942872669356088) (lf 3959660571)) (node (lf 1630403) (lf 8265105198911463276568) (lf 1630403) (lf 1630403)) (node (lf 9298167940976811278492) (lf 860285394489851912) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 3326211) (lf 8559955859918876213260) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10000343173) (lf 3195205) (lf 7969795161945964691476) (lf 10000343173)) (node (lf 6509830169) (lf 1008916280780783688) (lf 8560262136579375169606) (lf 6509830169)) (node (lf 129206375243915) (lf 900822184887795758) (lf 129206375243915) (lf 129206375243915)) (node (lf 1908841) (lf 12819152934) (lf 1908841) (lf 1908841))) (node (node (lf 42333143965709) (lf 3309923) (lf 11006312484) (lf 42333143965709)) (node (lf 25841409253391) (lf 927827290380009488) (lf 25841409253391) (lf 25841409253391)) (node (lf 1089988771729391762) (lf 9298167919530025418806) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880243) (lf 13289119814) (lf 16577880243) (lf 16577880243))) (node (node (lf 85771907383428) (lf 123158389325840) (lf 118758665027626) (lf 85771907383428)) (node (lf 94902964506261946789871642) (lf 83568521232408) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 104576584825608357357961242) (lf 1135017065582329928) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980484317) (lf 7969795155348894924808) (lf 16980484317) (lf 16980484317))) (node (node (lf 33537051025421) (lf 113262784528430) (lf 15838576696) (lf 33537051025421)) (node (lf 1026932878448541828) (lf 1134992876326207516) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 12987084341976450695200) (lf 1044909887320743944) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3440913) (lf 6936777489418304241676) (lf 3440913) (lf 3440913)))) (node (node (node (lf 9597689991) (lf 3260747) (lf 107762072190996) (lf 9597689991)) (node (lf 1466531) (lf 113260637323342) (lf 129756465823826) (lf 1466531)) (node (lf 51132458639373) (lf 138546787123246) (lf 51132458639373) (lf 51132458639373)) (node (lf 7181262891) (lf 860290894866645042) (lf 7181262891) (lf 7181262891))) (node (node (lf 3154239499) (lf 3482023) (lf 7969876235535350530084) (lf 3154239499)) (node (lf 133603213598867) (lf 900819985864507408) (lf 133603213598867) (lf 133603213598867)) (node (lf 1761367) (lf 918836586081779770) (lf 1761367) (lf 1761367)) (node (lf 16577880247) (lf 14967046232) (lf 16577880247) (lf 16577880247))) (node (node (lf 14429642887) (lf 918823944382414872) (lf 8560136024794692288562) (lf 14429642887)) (node (lf 35738222026781) (lf 9297996766251510611992) (lf 35738222026781) (lf 35738222026781)) (node (lf 51133398294605) (lf 8265105227498765598796) (lf 51133398294605) (lf 51133398294605)) (node (lf 2105583) (lf 7305793433487435923464) (lf 2105583) (lf 2105583))) (node (node (lf 121508719730843) (lf 918834390481076278) (lf 8707746011679214305340) (lf 121508719730843)) (node (lf 127007486173319) (lf 918820090991345692) (lf 127007486173319) (lf 127007486173319)) (node (lf 942187) (lf 9396019212) (lf 942187) (lf 942187)) (node (lf 3408159) (lf 8117414146134136815628) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359023) (lf 118756651761676) (lf 77978150488493595035746308)) (node (lf 221207) (lf 109964249595968) (lf 8560181070686570725444) (lf 221207)) (node (lf 110514274869385) (lf 918820093407363100) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315693637) (lf 1004423673115541524) (lf 7315693637) (lf 7315693637))) (node (node (lf 9740205143287027277828) (lf 3408215) (lf 8560235087493820203028) (lf 9740205143287027277828)) (node (lf 1351817) (lf 1008926176385433690) (lf 1351817) (lf 1351817)) (node (lf 1062970472097415308) (lf 117655261069358) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 15906726093) (lf 122610042732600) (lf 15906726093) (lf 15906726093))) (node (node (lf 5570453523) (lf 10939293712) (lf 8707908128071660404772) (lf 5570453523)) (node (lf 1387141674337337364) (lf 963882476215304208) (lf 1387141674337337364) (lf 1387141674337337364)) (node (lf 48934106603545) (lf 112157702848576) (lf 48934106603545) (lf 48934106603545)) (node (lf 16980599027) (lf 7305541231908302716936) (lf 16980599027) (lf 16980599027))) (node (node (lf 88520954912905) (lf 900827138327379996) (lf 12616958008) (lf 88520954912905)) (node (lf 1564855) (lf 8265060162915189489688) (lf 1564855) (lf 1564855)) (node (lf 139103322218715) (lf 8265123247394833252438) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105597) (lf 8707854069482969071624) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1089541) (lf 3506491) (lf 7969732111551181389844) (lf 1089541)) (node (lf 1564823) (lf 123151745310784) (lf 8560262135479863541828) (lf 1564823)) (node (lf 58829979639883) (lf 9298140883638609985564) (lf 58829979639883) (lf 58829979639883)) (node (lf 7986798663) (lf 14966620196) (lf 7986798663) (lf 7986798663))) (node (node (lf 10403029131) (lf 3342685) (lf 801730897383931940) (lf 10403029131)) (node (lf 15906201765) (lf 927825091356721168) (lf 15906201765) (lf 15906201765)) (node (lf 63227757764691) (lf 900819986669961270) (lf 63227757764691) (lf 63227757764691)) (node (lf 1990771) (lf 1004413780731969604) (lf 1990771) (lf 1990771))) (node (node (lf 46731190542357) (lf 100066497314832) (lf 846770192461004842) (lf 46731190542357)) (node (lf 1107989974220062870) (lf 7600761203478323494936) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14564384921) (lf 1135030259721961536) (lf 14564384921) (lf 14564384921)) (node (lf 14020102025499227553884) (lf 90169080578056) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 3959644171) (lf 1134996726765027356) (lf 972886377069330488) (lf 3959644171)) (node (lf 46734412161093) (lf 1008889886931681304) (lf 46734412161093) (lf 46734412161093)) (node (lf 794719) (lf 860290892048072712) (lf 794719) (lf 794719)) (node (lf 3178761) (lf 7231862344203410636812) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221601413) (lf 3342661) (lf 882786895388934164) (lf 13221601413)) (node (lf 10805813401) (lf 1135017065582231619) (lf 118760812511306) (lf 10805813401)) (node (lf 8043708269824413548682) (lf 981886979388424238) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1621353597059760200) (lf 1004421475300212774) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 10537246859) (lf 3309929) (lf 1044925280483213348) (lf 10537246859)) (node (lf 11142328850567594852366) (lf 1134992876326060048) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 48933972369429) (lf 102260219052090) (lf 48933972369429) (lf 48933972369429)) (node (lf 2072819) (lf 1004421477447696454) (lf 2072819) (lf 2072819))) (node (node (lf 1677910023) (lf 702645107102547992) (lf 891810587452309554) (lf 1677910023)) (node (lf 103916399648939) (lf 1134990677302951960) (lf 103916399648939) (lf 103916399648939)) (node (lf 138003542139083) (lf 9298122893429356281928) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445872513899808129212) (lf 882780298319167496) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 51131384569877) (lf 119857706909742) (lf 1062964968028782648) (lf 51131384569877)) (node (lf 98530627489893313900199942) (lf 819740899725983772) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1153045214564942040) (lf 1004392886252634124) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3277077) (lf 8560090967907697573900) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208351879) (lf 3457357) (lf 8560172037099036901396) (lf 11208351879)) (node (lf 1876133) (lf 119857706909780) (lf 127558113624156) (lf 1876133)) (node (lf 12249124504285601103884) (lf 981894675969933358) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16040943819) (lf 1004411580500721714) (lf 16040943819) (lf 16040943819))) (node (node (lf 5301985295) (lf 3252619) (lf 108862657576996) (lf 5301985295)) (node (lf 1089973376418857106) (lf 918836583665713168) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 47834326425623) (lf 1008908577555513402) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023657) (lf 15570821224) (lf 2023657) (lf 2023657))) (node (node (lf 31337759301641) (lf 107212584943640) (lf 8560172053591711318066) (lf 31337759301641)) (node (lf 68723570860061) (lf 83568521379864) (lf 68723570860061) (lf 68723570860061)) (node (lf 51133398229021) (lf 9298167931624653324364) (lf 51133398229021) (lf 51133398229021)) (node (lf 2056431) (lf 8560172030501967134728) (lf 2056431) (lf 2056431))) (node (node (lf 121506840682637) (lf 1008913531129298998) (lf 111063291478076) (lf 121506840682637)) (node (lf 8486466154191170060422) (lf 981870486714056732) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990885) (lf 1004423672578670604) (lf 1990885) (lf 1990885)) (node (lf 3178789) (lf 107761535320076) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335429) (lf 3506479) (lf 8707809035685718540300) (lf 1335429)) (node (lf 188431) (lf 112163272884288) (lf 7969903274725300846660) (lf 188431)) (node (lf 128107668906181) (lf 8043708243428550230044) (lf 128107668906181) (lf 128107668906181)) (node (lf 1908965) (lf 860285396368900132) (lf 1908965) (lf 1908965))) (node (node (lf 110511187370117) (lf 3211609) (lf 8707836061681529323540) (lf 110511187370117)) (node (lf 1400875) (lf 123156241973344) (lf 1400875) (lf 1400875)) (node (lf 12322920488879339913230) (lf 123152819290158) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1135037413930598604) (lf 1004410481660166204) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 14161191059) (lf 107214597963811) (lf 97867675353126) (lf 14161191059)) (node (lf 30239992635415) (lf 123151745450000) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287332425) (lf 117653516222528) (lf 53332287332425) (lf 53332287332425)) (node (lf 16846315739) (lf 8559919828922833928200) (lf 16846315739) (lf 16846315739))) (node (node (lf 720660063086346376) (lf 918841536836894748) (lf 1044938474622779448) (lf 720660063086346376)) (node (lf 11806492703664705601568) (lf 8265069170114444247064) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 139103053766813) (lf 9298167939321234718810) (lf 139103053766813) (lf 139103053766813)) (node (lf 3187075) (lf 666609714423037964) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630585349) (lf 3375425) (lf 7231871355800711905300) (lf 4630585349)) (node (lf 8191210140627507527822) (lf 138546787123235) (lf 8707908145663846449220) (lf 8191210140627507527822)) (node (lf 99740291179273090748661770) (lf 100059853537326) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577798375) (lf 1004423674189283364) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624270987) (lf 3440993) (lf 97867541135396) (lf 13624270987)) (node (lf 1941669) (lf 1008889885857349648) (lf 1941669) (lf 1941669)) (node (lf 102158438020455122562727954) (lf 9298077847537477845046) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8255332403) (lf 945863680263340100) (lf 8255332403) (lf 8255332403))) (node (node (lf 5704491029) (lf 13086752784) (lf 103365502009386) (lf 5704491029)) (node (lf 35737953558553) (lf 8264843990133075312664) (lf 35737953558553) (lf 35737953558553)) (node (lf 14564270233) (lf 8043699260418551283784) (lf 14564270233) (lf 14564270233)) (node (lf 14020088513050138345532) (lf 765686707202113544) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 12550643867) (lf 10939269166) (lf 972888576092618808) (lf 12550643867)) (node (lf 97926681115941660810297348) (lf 837755296490569756) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1843423) (lf 1004411577682149384) (lf 1843423) (lf 1843423)) (node (lf 3326217) (lf 8117306059743079727116) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7231862348606289805445) (lf 3260743) (lf 990873288056438804) (lf 7231862348606289805445)) (node (lf 1335331) (lf 112155823800387) (lf 7969939306820854759498) (lf 1335331)) (node (lf 1679437) (lf 109955995140142) (lf 1679437) (lf 1679437)) (node (lf 1908967) (lf 1004411579963850794) (lf 1908967) (lf 1908967))) (node (node (lf 112710479093893) (lf 3244397) (lf 7969840206738331500580) (lf 112710479093893)) (node (lf 7717969971) (lf 109955994992656) (lf 7717969971) (lf 7717969971)) (node (lf 51133264076869) (lf 102262098100282) (lf 51133264076869) (lf 51133264076869)) (node (lf 7986896983) (lf 1004418179181199434) (lf 7986896983) (lf 7986896983))) (node (node (lf 5838921751) (lf 819744752580083736) (lf 1044932977064607794) (lf 5838921751)) (node (lf 138001260109995) (lf 819738700702728216) (lf 138001260109995) (lf 138001260109995)) (node (lf 9224371956933029675162) (lf 9298167929425630068808) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056863) (lf 972852292208754696) (lf 1056863) (lf 1056863))) (node (node (lf 85837127663781805736280084) (lf 123158389325870) (lf 1062977062656868408) (lf 85837127663781805736280084)) (node (lf 118211393167559) (lf 7379535384781250838556) (lf 118211393167559) (lf 118211393167559)) (node (lf 1153045214564909216) (lf 105012756152332) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3424537) (lf 9395699724) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13356032135) (lf 3457359) (lf 8117459186528457113620) (lf 13356032135)) (node (lf 10846928735012479320070) (lf 123151745450051) (lf 8560280157574954451026) (lf 10846928735012479320070)) (node (lf 130306960629963) (lf 981896874993221678) (lf 130306960629963) (lf 130306960629963)) (node (lf 15772246187) (lf 1004418177570586674) (lf 15772246187) (lf 15772246187))) (node (node (lf 9346855575561) (lf 3375485) (lf 8707773020082839044132) (lf 9346855575561)) (node (lf 3825623061) (lf 112155286831120) (lf 3825623061) (lf 3825623061)) (node (lf 103367511432038939215052822) (lf 918844280247222336) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1908953) (lf 15838576735) (lf 1908953) (lf 1908953))) (node (node (lf 48932092846101) (lf 1008895936929988632) (lf 8707755013380910923826) (lf 48932092846101)) (node (lf 8389107741) (lf 83570400428056) (lf 8389107741) (lf 8389107741)) (node (lf 53332555767837) (lf 113257214541902) (lf 53332555767837) (lf 53332555767837)) (node (lf 2023647) (lf 8117459179931387346952) (lf 2023647) (lf 2023647))) (node (node (lf 121508719730837) (lf 107214866481210) (lf 120958896275516) (lf 121508719730837)) (node (lf 57729259987013) (lf 7527172387765978988572) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990887) (lf 1004392886789505044) (lf 1990887) (lf 1990887)) (node (lf 3309861) (lf 8560172032700990390284) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 155653) (lf 3309863) (lf 8707754992490189996044) (lf 155653)) (node (lf 8117414157133615939724) (lf 981886984287633466) (lf 8560262131081817030716) (lf 8117414157133615939724)) (node (lf 57730333745221) (lf 900805694897848348) (lf 57730333745221) (lf 57730333745221)) (node (lf 1925283) (lf 1004411578487455764) (lf 1925283) (lf 1925283))) (node (node (lf 13745036271621) (lf 3227987) (lf 115458653700116) (lf 13745036271621)) (node (lf 1035927981061849222) (lf 138551552344148) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130305886822541) (lf 117653516222510) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727060930661) (lf 122608834625592) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1224996691971784712) (lf 3506557) (lf 129753378816036) (lf 1224996691971784712)) (node (lf 4094107669) (lf 123151745286160) (lf 4094107669) (lf 4094107669)) (node (lf 8191327264458147414166) (lf 109958679560256) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389615723) (lf 1062970471157170268) (lf 8389615723) (lf 8389615723))) (node (node (lf 84628054252200188107210772) (lf 819744752848519196) (lf 127555295051826) (lf 84628054252200188107210772)) (node (lf 16980091037) (lf 8265042148516679974936) (lf 16980091037) (lf 16980091037)) (node (lf 51132995575837) (lf 1135024762163740756) (lf 51132995575837) (lf 51132995575837)) (node (lf 2105473) (lf 118756383326216) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1597575) (lf 3359031) (lf 6567779561946705330196) (lf 1597575)) (node (lf 1564833) (lf 5637693504) (lf 120959433146436) (lf 1564833)) (node (lf 972888033719779464) (lf 1008892084881096732) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1876133) (lf 1004406082002976804) (lf 1876133) (lf 1876133))) (node (node (lf 1812045835) (lf 3473755) (lf 6936723459416915230756) (lf 1812045835)) (node (lf 15772115115) (lf 702645106632753168) (lf 15772115115) (lf 15772115115)) (node (lf 1071978770998051014) (lf 900819985864589366) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16040943823) (lf 14966816828) (lf 16040943823) (lf 16040943823))) (node (node (lf 14161436819) (lf 83565232717840) (lf 7305793449980110340134) (lf 14161436819)) (node (lf 93696104730989123407757334) (lf 138546787516432) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103971162662587912732344344) (lf 981902372551442496) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 9298289549712696230074) (lf 7305577260705321746440) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 972865490711117960) (lf 107212853379100) (lf 945863679390810168) (lf 972865490711117960)) (node (lf 614467) (lf 83570400591896) (lf 614467) (lf 614467)) (node (lf 1135030266232520908) (lf 1004384089891045384) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3285391) (lf 7748299120674179547148) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630683653) (lf 3522881) (lf 7305712375291212873748) (lf 4630683653)) (node (lf 6509830173) (lf 109964249694280) (lf 120959567364166) (lf 6509830173)) (node (lf 113813212455051) (lf 1008906378532012078) (lf 113813212455051) (lf 113813212455051)) (node (lf 16577781927) (lf 1004410480183771174) (lf 16577781927) (lf 16577781927))) (node (node (lf 1155085) (lf 3162467) (lf 846766893926121508) (lf 1155085)) (node (lf 15906349221) (lf 85766202163216) (lf 15906349221) (lf 15906349221)) (node (lf 133605361344659) (lf 9298122883533751631926) (lf 133605361344659) (lf 133605361344659)) (node (lf 1990867) (lf 1044942872669577284) (lf 1990867) (lf 1990867))) (node (node (lf 702645114753925252) (lf 13086916624) (lf 8560181056392919564330) (lf 702645114753925252)) (node (lf 32439015923739) (lf 900803493190025240) (lf 32439015923739) (lf 32439015923739)) (node (lf 51133398212635) (lf 981894675970031688) (lf 51133398212635) (lf 51133398212635)) (node (lf 17249050861) (lf 7231925392399170682888) (lf 17249050861) (lf 17249050861))) (node (node (lf 14698111115) (lf 109964249595950) (lf 14496235576) (lf 14698111115)) (node (lf 918844288368394372) (lf 981870486713909276) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 12987084341976450695256) (lf 972852292678778888) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3326221) (lf 765688906225369100) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4764803079) (lf 3162443) (lf 7969840197942238478356) (lf 4764803079)) (node (lf 1351843) (lf 1008918479804039244) (lf 118761349382226) (lf 1351843)) (node (lf 51132458688525) (lf 119852807749678) (lf 51132458688525) (lf 51132458688525)) (node (lf 1925227) (lf 1004423674591936554) (lf 1925227) (lf 1925227))) (node (node (lf 1140973575) (lf 3408241) (lf 7453367401470543560740) (lf 1140973575)) (node (lf 92487031319406406267060242) (lf 123151745138704) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 12544200349672429731860) (lf 7600977394952135344186) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 2023639) (lf 14966997074) (lf 2023639) (lf 2023639))) (node (node (lf 12282159251) (lf 107212584779800) (lf 7748479285549995622450) (lf 12282159251)) (node (lf 9224227823600260169882) (lf 837753097870065688) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332555817037) (lf 1008918473160163404) (lf 53332555817037) (lf 53332555817037)) (node (lf 115457138689183988937637950) (lf 7969840191345168711688) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 103914386186389) (lf 100066497396790) (lf 7969876248729490063420) (lf 103914386186389)) (node (lf 127007083520135) (lf 837755300114546716) (lf 127007083520135) (lf 127007083520135)) (node (lf 942183) (lf 909832137485139980) (lf 942183) (lf 942183)) (node (lf 3490077) (lf 7231970430594467725324) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 155655) (lf 3244331) (lf 8117477196528920117260) (lf 155655)) (node (lf 270359) (lf 109955995140131) (lf 108864805060676) (lf 270359)) (node (lf 12101460469257547055112) (lf 7896125283639350624284) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7315726437) (lf 14966489108) (lf 7315726437) (lf 7315726437))) (node (node (lf 9740205138888510980100) (lf 3424597) (lf 129752305074196) (lf 9740205138888510980100)) (node (lf 1368201) (lf 117660831318102) (lf 1368201) (lf 1368201)) (node (lf 1062962225558880396) (lf 138546787287086) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13429788191944845590604) (lf 1826872) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 3422724115) (lf 3408255) (lf 8560262117887677497380) (lf 3422724115)) (node (lf 1387141674337452068) (lf 109956800512016) (lf 1387141674337452068) (lf 1387141674337452068)) (node (lf 1777753) (lf 963882476215304256) (lf 1777753) (lf 1777753)) (node (lf 8255332411) (lf 630578718380752904) (lf 8255332411) (lf 8255332411))) (node (node (lf 84122774184073) (lf 85766403784732) (lf 882808885621522488) (lf 84122774184073)) (node (lf 516151) (lf 918817892505059352) (lf 516151) (lf 516151)) (node (lf 105181121531399715726917660) (lf 123152819290196) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 8657969249) (lf 7969939270536971042824) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1335443) (lf 3359035) (lf 7305649324896429572116) (lf 1335443)) (node (lf 1564827) (lf 119859854393408) (lf 8560235113882099269700) (lf 1564827)) (node (lf 1044953874296242312) (lf 8265105201110486532124) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7986815079) (lf 11006369828) (lf 7986815079) (lf 7986815079))) (node (node (lf 5033385995) (lf 3195229) (lf 93469494558756) (lf 5033385995)) (node (lf 1548459) (lf 83567178874896) (lf 1548459) (lf 1548459)) (node (lf 8781650092016033906830) (lf 100063074844726) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 70926084186217) (lf 1062952873400983612) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 46730922074131) (lf 89620666875920) (lf 129753513033766) (lf 46730922074131)) (node (lf 855784546461073558) (lf 702645109048705048) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 123709622509721) (lf 1008926169741606976) (lf 123709622509721) (lf 123709622509721)) (node (lf 70926889492573) (lf 738665109437841416) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 6107144219) (lf 1008913529384468508) (lf 1062957271447273528) (lf 6107144219)) (node (lf 1663171) (lf 963853890657894424) (lf 1663171) (lf 1663171)) (node (lf 1135028616763637916) (lf 1004400582565707784) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3350935) (lf 8707529812508821061644) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221568645) (lf 3227973) (lf 8560090972305744085012) (lf 13221568645)) (node (lf 4362346513) (lf 109962102440008) (lf 8560280150977884684358) (lf 4362346513)) (node (lf 120410416439435) (lf 918836583665713198) (lf 120410416439435) (lf 120410416439435)) (node (lf 62129454243913) (lf 11140849702) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 81000833945388945089052676) (lf 3342691) (lf 945846087204667428) (lf 81000833945388945089052676)) (node (lf 61026049810471) (lf 85767544340496) (lf 61026049810471) (lf 61026049810471)) (node (lf 1089990970752647314) (lf 900822184887844922) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16846315731) (lf 13288333382) (lf 16846315731) (lf 16846315731))) (node (node (lf 85772108734596) (lf 10939662352) (lf 127554758180906) (lf 85772108734596)) (node (lf 94905178124558541550665770) (lf 981868287690653720) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 104576584825608357357895706) (lf 8043744296414825070664) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980484285) (lf 8560090965708674318344) (lf 16980484285) (lf 16980484285))) (node (node (lf 51129237069837) (lf 10939433006) (lf 972892974139195448) (lf 51129237069837)) (node (lf 1630279) (lf 6863008536317934354460) (lf 1630279) (lf 1630279)) (node (lf 12987084341976450662432) (lf 1062954524547579912) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3457297) (lf 7231925394598193938444) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10134560903) (lf 3293515) (lf 7748515297854340235284) (lf 10134560903)) (node (lf 1351717) (lf 113262784806990) (lf 120960775323736) (lf 1351717)) (node (lf 59928551661581) (lf 918844280247222318) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960235) (lf 1004406082942500914) (lf 16040960235) (lf 16040960235))) (node (node (lf 5301723147) (lf 3506545) (lf 8117450188125295378468) (lf 5301723147)) (node (lf 837769598262853778) (lf 918834384642424848) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 48934106587207) (lf 9298077849736501100602) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577781975) (lf 14765514844) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429905047) (lf 918817891968114712) (lf 8707709977384637136946) (lf 14429905047)) (node (lf 68723839311931) (lf 900803493190172696) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725718605909) (lf 8265123241897275113548) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105567) (lf 107761266884616) (lf 2105567) (lf 2105567))) (node (node (lf 88521223348365) (lf 107214598209590) (lf 108864268189756) (lf 88521223348365)) (node (lf 8486466157489772093634) (lf 927827290380304412) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 106994141370981130044981282) (lf 14966423564) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473695) (lf 8707709956493916209164) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1106053) (lf 3408175) (lf 120955675049996) (lf 1106053)) (node (lf 221199) (lf 112155286831139) (lf 8707755023276515573828) (lf 221199)) (node (lf 128107668906183) (lf 9298077833243826683932) (lf 128107668906183) (lf 128107668906183)) (node (lf 7315693605) (lf 1062972117538930708) (lf 7315693605) (lf 7315693605))) (node (node (lf 10268778631) (lf 3424599) (lf 8707809040083765051412) (lf 10268778631)) (node (lf 1908901) (lf 119857707090010) (lf 1908901) (lf 1908901)) (node (lf 1695823) (lf 1135024762163740718) (lf 1695823) (lf 1695823)) (node (lf 16980484325) (lf 120959097602104) (lf 16980484325) (lf 16980484325))) (node (node (lf 10134659219) (lf 89620398759960) (lf 6936741474914936373286) (lf 10134659219)) (node (lf 1499191) (lf 1008918473160097808) (lf 1499191) (lf 1499191)) (node (lf 53332287348809) (lf 1135019264605519936) (lf 53332287348809) (lf 53332287348809)) (node (lf 16980599019) (lf 76974940848136) (lf 16980599019) (lf 16980599019))) (node (node (lf 119307817394325) (lf 918820090991108124) (lf 945859281344233528) (lf 119307817394325)) (node (lf 11806208975238779568160) (lf 918817894384107544) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 123709890977949) (lf 9298140915524447191126) (lf 123709890977949) (lf 123709890977949)) (node (lf 17249050849) (lf 8707908112678497615880) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 872488965) (lf 3522875) (lf 8117306064141126238228) (lf 872488965)) (node (lf 1826967) (lf 123158389325888) (lf 8707836088069808390212) (lf 1826967)) (node (lf 50033081278475) (lf 1008892085954936860) (lf 50033081278475) (lf 50033081278475)) (node (lf 7986798631) (lf 945846088077295652) (lf 7986798631) (lf 7986798631))) (node (node (lf 11476770955) (lf 3318163) (lf 6936777502612443775012) (lf 11476770955)) (node (lf 15906201741) (lf 83568521052176) (lf 15906201741) (lf 15906201741)) (node (lf 63227757748243) (lf 7896107283534492270646) (lf 63227757748243) (lf 63227757748243)) (node (lf 7986896979) (lf 13154902084) (lf 7986896979) (lf 7986896979))) (node (node (lf 1677893637) (lf 107214597963792) (lf 882798990016839722) (lf 1677893637)) (node (lf 9076653868811560468630) (lf 702645110390882328) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272265) (lf 138546787516480) (lf 15101272265) (lf 15101272265)) (node (lf 14020102025499227553852) (lf 7969732104954111623176) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 6107389979) (lf 100066497314862) (lf 1044943972181000248) (lf 6107389979)) (node (lf 97926681115943860034904130) (lf 9298167903037351002136) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 778331) (lf 1004406080123928584) (lf 778331) (lf 778331)) (node (lf 3211529) (lf 7453223273088327909388) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074183301) (lf 3162439) (lf 9932570644) (lf 11074183301)) (node (lf 15100813469) (lf 1135017070347386952) (lf 120959835799626) (lf 15100813469)) (node (lf 8634004080183119200394) (lf 1008908577555300398) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1621357445551800392) (lf 1004423674323501094) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 112710479093899) (lf 3342697) (lf 1062939679261130788) (lf 112710479093899)) (node (lf 11142328850567594819598) (lf 100059182383120) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51132995625029) (lf 963872580610555962) (lf 51132995625029) (lf 51132995625029)) (node (lf 2072805) (lf 1004423676470984774) (lf 2072805) (lf 2072805))) (node (node (lf 3691192343) (lf 702645109250031640) (lf 11945836594) (lf 3691192343)) (node (lf 103916399648923) (lf 6863008534118911098904) (lf 103916399648923) (lf 103916399648923)) (node (lf 121510733373595) (lf 8265123239698251857992) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056891) (lf 891787497708126216) (lf 1056891) (lf 1056891))) (node (node (lf 51131384569869) (lf 123151745138723) (lf 990910671452045368) (lf 51131384569869)) (node (lf 98531217785703672605851654) (lf 7896026204447548293148) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1013431976714764448) (lf 1004393985764278284) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3326229) (lf 846753699786588172) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13355835527) (lf 3359055) (lf 8707745989688981749780) (lf 13355835527)) (node (lf 1368103) (lf 119859854393428) (lf 129757136912476) (lf 1368103)) (node (lf 121509793849541) (lf 1008916274136809518) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040943787) (lf 12819251250) (lf 16040943787) (lf 16040943787))) (node (node (lf 13892706443) (lf 3449251) (lf 7969885242734605287460) (lf 13892706443)) (node (lf 8929061901273685835922) (lf 102260219002896) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 65426780905495) (lf 102262098264122) (lf 65426780905495) (lf 65426780905495)) (node (lf 2023641) (lf 15570108511) (lf 2023641) (lf 2023641))) (node (node (lf 48929945346057) (lf 963859940656201752) (lf 108863597101106) (lf 48929945346057)) (node (lf 4362575901) (lf 963853888912883736) (lf 4362575901) (lf 4362575901)) (node (lf 68725718605853) (lf 1135019264605814860) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056415) (lf 8707745983091911983112) (lf 2056415) (lf 2056415))) (node (node (lf 121508719763613) (lf 100066497790006) (lf 7969903270327254335548) (lf 121508719763613)) (node (lf 8486466157489704943750) (lf 1008892084880932892) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1876163) (lf 1044957718492545036) (lf 1876163) (lf 1876163)) (node (lf 3195173) (lf 7748515293456293724172) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597573) (lf 3522863) (lf 8117540246923703418892) (lf 1597573)) (node (lf 86441664369572614215221262) (lf 113260637044800) (lf 8117477227315245695044) (lf 86441664369572614215221262)) (node (lf 119310502109321) (lf 8265069172313467502620) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638241477) (lf 1004400584444756004) (lf 15638241477) (lf 15638241477))) (node (node (lf 13490004101) (lf 3277145) (lf 8560280123490093989908) (lf 13490004101)) (node (lf 58827831894059) (lf 123158389456992) (lf 58827831894059) (lf 58827831894059)) (node (lf 131405532717255) (lf 1135030259721961518) (lf 131405532717255) (lf 131405532717255)) (node (lf 1957999) (lf 1004411581171810364) (lf 1957999) (lf 1957999))) (node (node (lf 12013723795) (lf 13086752803) (lf 846767993437749286) (lf 12013723795)) (node (lf 65424633258023) (lf 7516880912) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332287332377) (lf 119852807913536) (lf 53332287332377) (lf 53332287332377)) (node (lf 16846315707) (lf 8707493781512778776584) (lf 16846315707) (lf 16846315707))) (node (node (lf 7969714099905612644488) (lf 927831143905607708) (lf 1062952873400696888) (lf 7969714099905612644488)) (node (lf 11806492703664705568800) (lf 927825093638864920) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 139103322218701) (lf 122606687084582) (lf 139103322218701) (lf 139103322218701)) (node (lf 3195139) (lf 7231790286609372577804) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1409392645) (lf 3408193) (lf 8707610881700160389140) (lf 1409392645)) (node (lf 1318945) (lf 138549404860480) (lf 7748542346939895201862) (lf 1318945)) (node (lf 99740291233316286277107722) (lf 918834384642424878) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 15638257863) (lf 1062972118612672548) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476885643) (lf 3473761) (lf 7748434241857140441124) (lf 11476885643)) (node (lf 1548429) (lf 83570400100368) (lf 1548429) (lf 1548429)) (node (lf 102158438020456222074355730) (lf 981884780365381686) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7718199347) (lf 1004418178778546244) (lf 7718199347) (lf 7718199347))) (node (node (lf 83418980732527781374738436) (lf 109964249595920) (lf 8707709972986590625834) (lf 83418980732527781374738436)) (node (lf 4362543129) (lf 702645112269930520) (lf 4362543129) (lf 4362543129)) (node (lf 1008925627905540248) (lf 8265060189303468556360) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 14020102025498287898684) (lf 7231889363602151653384) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 14698127515) (lf 13086752814) (lf 990902974870536248) (lf 14698127515)) (node (lf 97926681115943859833552900) (lf 85766202310684) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1827035) (lf 12818907144) (lf 1827035) (lf 1827035)) (node (lf 3178765) (lf 8560027917512914272268) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1105927) (lf 3293511) (lf 1044916484390191124) (lf 1105927)) (node (lf 303139) (lf 112163272949836) (lf 8707809069770579001418) (lf 303139)) (node (lf 51132458688581) (lf 112155286831150) (lf 51132458688581) (lf 51132458688581)) (node (lf 15638257865) (lf 1004413778987139114) (lf 15638257865) (lf 15638257865))) (node (node (lf 13758603405) (lf 3309933) (lf 8117414159328276348964) (lf 13758603405)) (node (lf 3959840787) (lf 112155286683664) (lf 3959840787) (lf 3959840787)) (node (lf 51133264076821) (lf 1135009369000771642) (lf 51133264076821) (lf 51133264076821)) (node (lf 7986896951) (lf 1004423676739420234) (lf 7986896951) (lf 7986896951))) (node (node (lf 10268893331) (lf 837759151089598488) (lf 1062947375842525234) (lf 10268893331)) (node (lf 7010609527555859234970) (lf 7896026202248525037592) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9224371956933029609626) (lf 1135017065582559304) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007735) (lf 1044909887320424456) (lf 1007735) (lf 1007735))) (node (node (lf 85837127663781805736280076) (lf 10939662382) (lf 7305793462074738245692) (lf 85837127663781805736280076)) (node (lf 127007486189767) (lf 7527109337371195686940) (lf 127007486189767) (lf 127007486189767)) (node (lf 843877) (lf 122604942196748) (lf 843877) (lf 843877)) (node (lf 3490073) (lf 945832893065134092) (lf 3490073) (lf 3490073)))) (node (node (node (lf 7305658333200028598407) (lf 3490127) (lf 8560181044298291658772) (lf 7305658333200028598407)) (node (lf 10847144907794593103878) (lf 123158389325908) (lf 8707854113463434182744) (lf 10847144907794593103878)) (node (lf 121509793849485) (lf 1008918473160097838) (lf 121509793849485) (lf 121509793849485)) (node (lf 9224444023324234301610) (lf 1004423675128807474) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 18143082815497) (lf 3391869) (lf 115459727441956) (lf 18143082815497)) (node (lf 4094058533) (lf 113254932676624) (lf 4094058533) (lf 4094058533)) (node (lf 119311441748167) (lf 109956800512064) (lf 119311441748167) (lf 119311441748167)) (node (lf 17248887001) (lf 15839518828) (lf 17248887001) (lf 17248887001))) (node (node (lf 31338296188937) (lf 1008913529116033048) (lf 111062620389426) (lf 31338296188937)) (node (lf 11658900736126696767516) (lf 1134990677303099416) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 68725987057741) (lf 8265123242996786741326) (lf 68725987057741) (lf 68725987057741)) (node (lf 2023615) (lf 8560181037701221892104) (lf 2023615) (lf 2023615))) (node (node (lf 121508719730829) (lf 900827140340645946) (lf 127555966140476) (lf 121508719730829)) (node (lf 40136939708425) (lf 7600959364060951412764) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892547) (lf 1004393986301149204) (lf 1892547) (lf 1892547)) (node (lf 3326245) (lf 8707745985290935238668) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 286725) (lf 3326247) (lf 111060070252556) (lf 286725)) (node (lf 8117414155484147122316) (lf 1008908582051905594) (lf 8707836083671761879100) (lf 8117414155484147122316)) (node (lf 48933166948361) (lf 9298059818845317169180) (lf 48933166948361) (lf 48933166948361)) (node (lf 1990851) (lf 1004413777510744084) (lf 1990851) (lf 1990851))) (node (node (lf 40133315338245) (lf 3277139) (lf 118757188632596) (lf 40133315338245)) (node (lf 1368229) (lf 981902379597906006) (lf 1368229) (lf 1368229)) (node (lf 130306960629901) (lf 119852807913518) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129722662989) (lf 111063492804664) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 1224996691971768328) (lf 3539325) (lf 7969939285930133831716) (lf 1224996691971768328)) (node (lf 3825508373) (lf 7516717072) (lf 3825508373) (lf 3825508373)) (node (lf 9076798002144061571222) (lf 1135017065582231616) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389615707) (lf 5460866824533992112136) (lf 8389615707) (lf 8389615707))) (node (node (lf 84628054252196339615170568) (lf 837759151358033948) (lf 129754318340146) (lf 84628054252196339615170568)) (node (lf 138551150198940) (lf 900803495874592792) (lf 138551150198940) (lf 138551150198940)) (node (lf 68725718556701) (lf 1008926169741606996) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658067569) (lf 120955406614536) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1204363) (lf 3424567) (lf 738671706507608084) (lf 1204363)) (node (lf 1826977) (lf 13086916672) (lf 127556503011396) (lf 1826977)) (node (lf 1044945627757707400) (lf 85769423847452) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15369543845) (lf 1004410480049553444) (lf 15369543845) (lf 15369543845))) (node (node (lf 2885787659) (lf 3490139) (lf 91270471270436) (lf 2885787659)) (node (lf 15771984011) (lf 83565970915344) (lf 15771984011) (lf 15771984011)) (node (lf 999912930287337614) (lf 918834384642506806) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040911055) (lf 1004418178241675324) (lf 16040911055) (lf 16040911055))) (node (node (lf 7748434236364146507923) (lf 89620398407696) (lf 107763280150566) (lf 7748434236364146507923)) (node (lf 93696104730988573316399126) (lf 702645107840745496) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12691792317210438565912) (lf 1008923970718318656) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 2072701) (lf 81372987424776) (lf 2072701) (lf 2072701))) (node (node (lf 1269787) (lf 963877533110681628) (lf 972885277557686328) (lf 1269787)) (node (lf 680003) (lf 1134990677303263256) (lf 680003) (lf 680003)) (node (lf 1008927827197264028) (lf 1004392885984198664) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3293443) (lf 7969660049559096819724) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630814725) (lf 3547567) (lf 97866467393556) (lf 4630814725)) (node (lf 2214797329) (lf 963880284506996808) (lf 127556637229126) (lf 2214797329)) (node (lf 129207314784459) (lf 1135007169977434158) (lf 129207314784459) (lf 129207314784459)) (node (lf 15503777959) (lf 1004411579695415334) (lf 15503777959) (lf 15503777959))) (node (node (lf 15944059559947) (lf 3195235) (lf 882795691481956388) (lf 15944059559947)) (node (lf 15906349197) (lf 900805692213133328) (lf 15906349197) (lf 15906349197)) (node (lf 1089990970954113218) (lf 8265123229802647207990) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1990835) (lf 1062972120760156228) (lf 1990835) (lf 1990835))) (node (node (lf 85772108734610) (lf 119857706909712) (lf 111062083518506) (lf 85772108734610)) (node (lf 67623924949035) (lf 918817891967942680) (lf 67623924949035) (lf 67623924949035)) (node (lf 50033349713947) (lf 1008916274136907848) (lf 50033349713947) (lf 50033349713947)) (node (lf 17249050845) (lf 7305712368694143107080) (lf 17249050845) (lf 17249050845))) (node (node (lf 14698373275) (lf 112161125400622) (lf 14764703800) (lf 14698373275)) (node (lf 8412634141899923931268) (lf 1008892084880785436) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 12986944728738600517664) (lf 1004421473286946824) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3375377) (lf 93467883945996) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2617434119) (lf 3195211) (lf 7305793440084505690132) (lf 2617434119)) (node (lf 1368227) (lf 112161125695564) (lf 120960372670546) (lf 1368227)) (node (lf 59928551710733) (lf 123151745286190) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315742795) (lf 105015306289202) (lf 7315742795) (lf 7315742795))) (node (node (lf 3154255887) (lf 3441009) (lf 107763145932836) (lf 3154255887)) (node (lf 102816619585683) (lf 138546786975760) (lf 102816619585683) (lf 102816619585683)) (node (lf 12544182333624451366932) (lf 918836584202731578) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2023607) (lf 14497079384) (lf 2023607) (lf 2023607))) (node (node (lf 14429642899) (lf 900827138058944536) (lf 7969840214434912895026) (lf 14429642899)) (node (lf 1548349) (lf 7527109335172172431384) (lf 1548349) (lf 1548349)) (node (lf 68725987057755) (lf 112157702914124) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105595) (lf 8117414143935113560072) (lf 2105595) (lf 2105595))) (node (node (lf 121506572230805) (lf 107214598045750) (lf 8117450201319434911804) (lf 121506572230805)) (node (lf 127008023109831) (lf 9297996768450533867548) (lf 127008023109831) (lf 127008023109831)) (node (lf 843843) (lf 1004413776973873164) (lf 843843) (lf 843843)) (node (lf 3522845) (lf 103363488743436) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 548871) (lf 3309867) (lf 8707773006888699510796) (lf 548871)) (node (lf 270351) (lf 109962102112320) (lf 7969885260326791331908) (lf 270351)) (node (lf 119310502125765) (lf 8043699236229295472668) (lf 119310502125765) (lf 119310502125765)) (node (lf 7047258181) (lf 1004418175557320724) (lf 7047258181) (lf 7047258181))) (node (node (lf 9740205143286557491204) (lf 3473749) (lf 7969939277134040809492) (lf 9740205143286557491204)) (node (lf 1908903) (lf 1135024766928781398) (lf 1908903) (lf 1908903)) (node (lf 1062970472097464460) (lf 981902372551442478) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104127639757) (lf 122609640030264) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5570207763) (lf 3506559) (lf 8707836070477622345764) (lf 5570207763)) (node (lf 1387141674337452052) (lf 1135017065582231568) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 53332287348821) (lf 981896874993221696) (lf 53332287348821) (lf 53332287348821)) (node (lf 8255266875) (lf 6936606350433440595976) (lf 8255266875) (lf 8255266875))) (node (node (lf 119307280507029) (lf 107212853215260) (lf 891816085010481208) (lf 119307280507029)) (node (lf 516143) (lf 7896125281440327368728) (lf 516143) (lf 516143)) (node (lf 105181121517887267174711324) (lf 1135030259721961556) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 8657969217) (lf 8560262102494514708488) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1597587) (lf 3391803) (lf 90169885884436) (lf 1597587)) (node (lf 1826971) (lf 123151745286179) (lf 8707809066472044118084) (lf 1826971)) (node (lf 1663051) (lf 8265123215508996046876) (lf 1663051) (lf 1663051)) (node (lf 7047274567) (lf 12819136548) (lf 7047274567) (lf 7047274567))) (node (node (lf 5033517067) (lf 3244381) (lf 7969759141945038684196) (lf 5033517067)) (node (lf 1400973) (lf 900803493189845008) (lf 1400973) (lf 1400973)) (node (lf 1728595) (lf 1135007169977516086) (lf 1728595) (lf 1728595)) (node (lf 1657395039200723052) (lf 1004411581708681284) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1946329107) (lf 10939121680) (lf 801734195918815274) (lf 1946329107)) (node (lf 1107989974220161190) (lf 7379400274593406222360) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14564384969) (lf 1135026961187029056) (lf 14564384969) (lf 14564384969)) (node (lf 70926889492541) (lf 7231862342004387381256) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 3959644179) (lf 89620667564060) (lf 13288128568) (lf 3959644179)) (node (lf 1728707) (lf 8265123213309972791320) (lf 1728707) (lf 1728707)) (node (lf 1135030266232406172) (lf 105012487716872) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 3482023) (lf 738667308461096972) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10000375941) (lf 3260741) (lf 8707664924895688933396) (lf 10000375941)) (node (lf 6509830161) (lf 109964249923656) (lf 8707908146763358076998) (lf 6509830161)) (node (lf 129206509461643) (lf 102260219002926) (lf 129206509461643) (lf 129206509461643)) (node (lf 62129454227529) (lf 14966636582) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 9887797105876965343236) (lf 3178857) (lf 972867685371543588) (lf 9887797105876965343236)) (node (lf 11142112669538808283150) (lf 981870486713761808) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 51133264076883) (lf 918836583665762362) (lf 51133264076883) (lf 51133264076883)) (node (lf 16846315699) (lf 14966898758) (lf 16846315699) (lf 16846315699))) (node (node (lf 1237015) (lf 13087146000) (lf 846774590507515954) (lf 1237015)) (node (lf 94905178124558541550665754) (lf 1008889885857529880) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 121510733439179) (lf 8265105225299742343240) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980353213) (lf 8707664918298619166728) (lf 16980353213) (lf 16980353213))) (node (node (lf 33537050976269) (lf 13086916654) (lf 990907372917112888) (lf 33537050976269)) (node (lf 47834058006599) (lf 819740898383806492) (lf 47834058006599) (lf 47834058006599)) (node (lf 141302345474265) (lf 860268902083624972) (lf 141302345474265) (lf 141302345474265)) (node (lf 3490065) (lf 97865930522636) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11208302727) (lf 3342667) (lf 7969876226739257507860) (lf 11208302727)) (node (lf 1315106069256880132) (lf 1135020366734786638) (lf 127557845188696) (lf 1315106069256880132)) (node (lf 59929625468941) (lf 927851479636181038) (lf 59929625468941) (lf 59929625468941)) (node (lf 16846266603) (lf 882803389875388466) (lf 16846266603) (lf 16846266603))) (node (node (lf 3154239495) (lf 3539313) (lf 8560172045895129923620) (lf 3154239495)) (node (lf 1089973376620322978) (lf 100061195714576) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 65426915254343) (lf 927843783457488954) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577781943) (lf 14764728412) (lf 16577781943) (lf 16577781943))) (node (node (lf 1253401) (lf 918841536568459288) (lf 7305793456577180106802) (lf 1253401)) (node (lf 4094124061) (lf 918817891968090136) (lf 4094124061) (lf 4094124061)) (node (lf 51133398294557) (lf 9298140910026889052236) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105535) (lf 7969876220142187741192) (lf 2105535) (lf 2105535))) (node (node (lf 103914654638229) (lf 963870386754863158) (lf 7969885255928744820796) (lf 103914654638229)) (node (lf 7896134315035445444742) (lf 85767544635420) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1892581) (lf 1004418175020449804) (lf 1892581) (lf 1892581)) (node (lf 3490079) (lf 7305793435686459179020) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1138821) (lf 3440943) (lf 127552744914956) (lf 1138821)) (node (lf 516123) (lf 112161125400640) (lf 111063828348996) (lf 516123)) (node (lf 119310502125705) (lf 927827290783072284) (lf 119310502125705) (lf 119310502125705)) (node (lf 6778560549) (lf 1004393987374891044) (lf 6778560549) (lf 6778560549))) (node (node (lf 13490004103) (lf 3490135) (lf 8117540251321749930004) (lf 13490004103)) (node (lf 1908873) (lf 119859854573658) (lf 1908873) (lf 1908873)) (node (lf 12322848423038629232654) (lf 1008926169741606958) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 15906676941) (lf 122610311200824) (lf 15906676941) (lf 15906676941))) (node (node (lf 10403094675) (lf 89620667195420) (lf 6936777503711955402790) (lf 10403094675)) (node (lf 31339772796967) (lf 112157702848528) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332287348761) (lf 113255335444544) (lf 53332287348761) (lf 53332287348761)) (node (lf 16980599003) (lf 7969624018563054534664) (lf 16980599003) (lf 16980599003))) (node (node (lf 119307280490633) (lf 918823944650850332) (lf 972880879511109688) (lf 119307280490633)) (node (lf 11806492703664705601592) (lf 9298077831044803428376) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 139103053766861) (lf 1008923971792142422) (lf 139103053766861) (lf 139103053766861)) (node (lf 2105569) (lf 6051198665889813790732) (lf 2105569) (lf 2105569)))) (node (node (node (lf 1409359877) (lf 3277117) (lf 8560027921910960783380) (lf 1409359877)) (node (lf 1564815) (lf 10939662400) (lf 8560280149878373056580) (lf 1564815)) (node (lf 99740291233317385855918146) (lf 9298167905236374257692) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 6912794663) (lf 1004418176631062564) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624254603) (lf 3375457) (lf 7231925407792333471780) (lf 13624254603)) (node (lf 1548453) (lf 963853888912556048) (lf 1548453) (lf 1548453)) (node (lf 102158438020456222141603906) (lf 918834385179476022) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7986896947) (lf 13154115652) (lf 7986896947) (lf 7986896947))) (node (node (lf 46730922074117) (lf 102265520603152) (lf 11408965674) (lf 46730922074117)) (node (lf 4362543159) (lf 7895909108658213191704) (lf 4362543159) (lf 4362543159)) (node (lf 123709622395033) (lf 918844280784126024) (lf 123709622395033) (lf 123709622395033)) (node (lf 14020102025499227422780) (lf 8560027915313891016712) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 10537361555) (lf 107214597963822) (lf 13556596792) (lf 10537361555)) (node (lf 97926090784102505085681668) (lf 1134990677303492632) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 778327) (lf 882780300131205128) (lf 778327) (lf 778327)) (node (lf 3227913) (lf 90169349013516) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221666949) (lf 3211591) (lf 945837291111645204) (lf 13221666949)) (node (lf 15100813465) (lf 112155823800355) (lf 127556905664586) (lf 15100813465)) (node (lf 8634058123378647646346) (lf 102262098051118) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1621357445551784008) (lf 882798991828877354) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 13758472331) (lf 3178861) (lf 7305757420083579682852) (lf 13758472331)) (node (lf 1466419) (lf 102258474074128) (lf 1466419) (lf 1466419)) (node (lf 51132995624981) (lf 981886979388473402) (lf 51132995624981) (lf 51132995624981)) (node (lf 16913416420) (lf 13556768842) (lf 16913416420) (lf 16913416420))) (node (node (lf 5838675991) (lf 89620398587928) (lf 945853783786061874) (lf 5838675991)) (node (lf 138001394393267) (lf 7379517368183718068248) (lf 138001394393267) (lf 138001394393267)) (node (lf 9224371956933029675210) (lf 9298140907827865796680) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056887) (lf 9127264264) (lf 1056887) (lf 1056887))) (node (node (lf 85835946946058649289785356) (lf 123156241842222) (lf 1044953867785797688) (lf 85835946946058649289785356)) (node (lf 98531217821732469624815622) (lf 9297978754052024352796) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9445746397716005191840) (lf 860285394758287372) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3375385) (lf 882782497342423052) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11208417415) (lf 3408207) (lf 108861583835156) (lf 11208417415)) (node (lf 30239724199943) (lf 123151745450019) (lf 129757942218856) (lf 30239724199943)) (node (lf 130305886871749) (lf 1135017065582231598) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846250187) (lf 11946156082) (lf 16846250187) (lf 16846250187))) (node (node (lf 13892706439) (lf 3187075) (lf 8560181053094384680996) (lf 13892706439)) (node (lf 4094107699) (lf 1135009369000722448) (lf 4094107699) (lf 4094107699)) (node (lf 103366625961301253300994070) (lf 1135009369000935482) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2105577) (lf 15571083368) (lf 2105577) (lf 2105577))) (node (node (lf 31337759285257) (lf 963877532842246168) (lf 7969885250431186681906) (lf 31337759285257)) (node (lf 8389140541) (lf 981868287690801176) (lf 8389140541) (lf 8389140541)) (node (lf 53332555767885) (lf 981897974504915022) (lf 53332555767885) (lf 53332555767885)) (node (lf 2056383) (lf 108860778528776) (lf 2056383) (lf 2056383))) (node (node (lf 103914386137229) (lf 107214598438966) (lf 115461338054716) (lf 103914386137229)) (node (lf 1646665) (lf 85769423683612) (lf 1646665) (lf 1646665)) (node (lf 1876131) (lf 1062954524816015372) (lf 1876131) (lf 1876131)) (node (lf 3227941) (lf 7969876222341210996748) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1138823) (lf 3162419) (lf 8707836057283482812428) (lf 1138823)) (node (lf 1319067) (lf 113262784528448) (lf 8707773037675025088580) (lf 1319067)) (node (lf 128106595131529) (lf 927827292662120476) (lf 128106595131529) (lf 128106595131529)) (node (lf 1941733) (lf 105014366765092) (lf 1941733) (lf 1941733))) (node (node (lf 13490135177) (lf 3359067) (lf 8707854076080038838292) (lf 13490135177)) (node (lf 10994736874783047434250) (lf 1135030264486920288) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 113813078204559) (lf 138546787516462) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584211023) (lf 12616982588) (lf 7584211023) (lf 7584211023))) (node (node (lf 14161207443) (lf 10939293760) (lf 11140530214) (lf 14161207443)) (node (lf 65424633159703) (lf 138546787287056) (lf 65424633159703) (lf 65424633159703)) (node (lf 48933972287513) (lf 123151745450048) (lf 48933972287513) (lf 48933972287513)) (node (lf 16846250203) (lf 6051198663690790535176) (lf 16846250203) (lf 16846250203))) (node (node (lf 972865490711134356) (lf 85767544397852) (lf 891820483057057848) (lf 972865490711134356)) (node (lf 1597507) (lf 963853888913047576) (lf 1597507) (lf 1597507)) (node (lf 123709890863261) (lf 122608834625599) (lf 123709890863261) (lf 123709890863261)) (node (lf 3219847) (lf 7305577262904345001996) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483134469) (lf 3440961) (lf 7231889370199221420052) (lf 2483134469)) (node (lf 2214830105) (lf 138546787147840) (lf 8707773038774536716358) (lf 2214830105)) (node (lf 99740291233317385788735498) (lf 100061195714606) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911047) (lf 1004400584578973734) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624369291) (lf 3490145) (lf 7969795170742057713700) (lf 13624369291)) (node (lf 1941693) (lf 1134990677302771728) (lf 1941693) (lf 1941693)) (node (lf 133605361377491) (lf 1008906378532257846) (lf 133605361377491) (lf 133605361377491)) (node (lf 13651140118578511626290) (lf 972885278027612228) (lf 13651140118578511626290) (lf 13651140118578511626290))) (node (node (lf 86321931657363) (lf 112161125400592) (lf 7305793452179133595690) (lf 86321931657363)) (node (lf 1405158271937331224) (lf 9297861658262689251352) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1794139) (lf 918844282663174216) (lf 1794139) (lf 1794139)) (node (lf 16980599021) (lf 7305676339897124077576) (lf 16980599021) (lf 16980599021))) (node (node (lf 12550627475) (lf 109955994992675) (lf 1044946171204288568) (lf 12550627475)) (node (lf 125907840344261) (lf 900805692213280796) (lf 125907840344261) (lf 125907840344261)) (node (lf 1827031) (lf 9127583752) (lf 1827031) (lf 1827031)) (node (lf 3195149) (lf 8707601870102859120652) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1006706695) (lf 3342663) (lf 1062930883168108564) (lf 1006706695)) (node (lf 319523) (lf 981896879892283468) (lf 8117540281008563880010) (lf 319523)) (node (lf 59928551710789) (lf 113254932676654) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638241481) (lf 11409285162) (lf 15638241481) (lf 15638241481))) (node (node (lf 918820095354028164) (lf 3342701) (lf 8560136017098110894116) (lf 918820095354028164)) (node (lf 7718002739) (lf 5637521424) (lf 7718002739) (lf 7718002739)) (node (lf 48933972254741) (lf 7527172404258653405242) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986667575) (lf 1062960575552520266) (lf 7986667575) (lf 7986667575))) (node (node (lf 10268893319) (lf 83567178965016) (lf 7231970451485188653106) (lf 10268893319)) (node (lf 9224227824150620029098) (lf 8264961083723387158552) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956382669815962) (lf 927853679062138956) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007727) (lf 7231970428395444469768) (lf 1007727) (lf 1007727))) (node (node (lf 85837127663780156267462668) (lf 13087146030) (lf 7453367414664683094076) (lf 85837127663780156267462668)) (node (lf 113812943986823) (lf 837755298235498524) (lf 113812943986823) (lf 113812943986823)) (node (lf 876645) (lf 860290892316508172) (lf 876645) (lf 876645)) (node (lf 3375389) (lf 972854491232010252) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1122313) (lf 3539279) (lf 111060607123476) (lf 1122313)) (node (lf 10847144912192639614982) (lf 10939662420) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 130305886871693) (lf 1135019264605519918) (lf 130305886871693) (lf 130305886871693)) (node (lf 1941613) (lf 1062954527366152242) (lf 1941613) (lf 1941613))) (node (node (lf 10035172900632860393480) (lf 3416479) (lf 118758262374436) (lf 10035172900632860393480)) (node (lf 4094058517) (lf 5637668880) (lf 4094058517) (lf 4094058517)) (node (lf 135804250415303) (lf 963880277192015936) (lf 135804250415303) (lf 135804250415303)) (node (lf 140753999036632) (lf 990907373118521426) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 48932092846089) (lf 89620399128600) (lf 115460666966066) (lf 48932092846089)) (node (lf 12685107357) (lf 7527172385566955733016) (lf 12685107357) (lf 12685107357)) (node (lf 53332555702301) (lf 981902372551442516) (lf 53332555702301) (lf 53332555702301)) (node (lf 1958111) (lf 8707754990291166740488) (lf 1958111) (lf 1958111))) (node (node (lf 6936696433977169445004) (lf 918836589504331834) (lf 129754989428796) (lf 6936696433977169445004)) (node (lf 57730333745223) (lf 900805693018800156) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892515) (lf 860285395295158292) (lf 1892515) (lf 1892515)) (node (lf 3162407) (lf 7453376395475658784780) (lf 3162407) (lf 3162407)))))))
set_option maxRecDepth 524288 in
private def p36540 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4dae1d7811b09954da638c8360a6cf4d9c81884d520694d9e27084d922114d961d784caa6c718bc032865326c3023c972c8d30f7322d43dc4813a5ca204a3d6c0e705a91ade31a86b7063a17b413f87ad11990d8e1c88362a6bf0e4438c8362a49706ec10250218c1e194a1dbc3a1076d403613080a705413ff67fe92330806483a7fec40907fa492a7cdcffd02fe05e47cd4ffd9fbe05dc7d34ff19fe23ff47fc845f20413ff67f8900d08ba3ff2807c4090c1e0eea806c4631fe3403c80684691fe14d7602a8142a6b71dc43b386fea6b31e1c39b535782c6141a95ec3a50cd64af49a7523988ca118491c535580824d329a9c21f045206729a8c3910d861b1c1af534f84c202bc150534d8c260ef2404c46d0c2619a41d08261014e010415088090779214645a88509e3b087c11481a2901b214c3eac8390fa9200e234846b1e391f3609d81da82b3093c3c685b30d420e3c0738341116e22f448588eb0fd2204c48487cd11d24d2c16a8103020a1abc358829b0c62018c05380350cd21834150880f101a22d447987a71192200c00985ed04fe056436e821d0eca069c3808362a6971a841c780e705a54d263c387070d1215c439c86af11fa23fc47253478f160e629a2c5b30f1a172a942c0dd01a64a140398030a6874b5c3f95341a63e1e4c3c1533f875617042df83f4a67b05fc0bc9052903f23dc40f41a58c161b4c34d41a1834208840d24323871a0c8a99dc7b510954ce601d80351fe54cde287851717194c161c49304a66b00ec1dc5333a44611b48095331816e114a997c1bd0372114a996c4c11aed4cae41d93299216204a993c8b90fc323fc3f0532582c6068a991c78d0b661a7c24d86b126434b9443a531f8e2a1c4c305531d8ce61aa2989d31b24524c4c90b531ba636118422f9018a63749642369006a633085408153178e2e166c3a95315835a1532989c46708be3fca988c0b708ad4c3e7b68f8b08da3c52986d30d245211ac80c530d88d211bc7f9530ba02a49d42369224a61316cc12893050b964c1e42188bf918222fa982c25107394c0e38881b5069d4c062de83910e461e0a97fc6d1024a0bc2104c6c10dc6182a103c207043e0822977c5ed25de1a3297ec63700d20f5a97dc7f50f6b23e43da52f98232013c0fb814aa5ef236c3fb52f59122242c3eb52f3809e07e406f52f18f362122977c8d711ee2312976c6670d154bae129819ea5b70ee4346884d11b723cc46d4809a5b620223d4c8510f524ba63fd826ea5bf1bc40b6833090cb219496dc8f710914b460c9818d04754b3624183caa5931b3c39182f2a58b1bc40b68506a583091410e85c90fd2242c45b47d391c21f4a95ac0d110ca23dc3de52b18de61bdc3c152a780a60f1a0a6c7170ab5051e0a68019028d176e2dd85da90db0eb4436528f8cce118c346486d8cf6030422a48558752106c1e44009822e045411d4007800e002442a803905724b641d48033079600e4310910490ab4a3c00447ff8ca61e7e96d87fe80134ac401a82bb2031001e073808701d2038401c80370f3e0ae481782b9000e4b0401c80090006215422d847921f2199c21d886d0f52203c96890ac90ab0ea401992a71c6638bc856928525a2215485352a78066037c0139282878b0ea41e24007a51e0ae4003528583c607b4069823b022a4a12003c03922064b2430e83a90066001c95a528f85724b02942c26701be00c40f181ed2509201e135928e8953170425447ad8f5a201a003c009000e000431b827d07aa21764028801916a21723cfd2b101ce4a9c01a92cd006a4b7c400879f10164b4496252a7806a4a9a95cd2b910114b9e3b286b112124b9648588e2a5c723dc43252e187520f2a42ad2ab25bd1e6e3cd8854a5bf001c000863104f94b7642a92db91ee233a439c8eb10e54b662429104a5670ea495952d791ee202296ac02702954b4e42b8866a57f19a495f52d1800e000c334829e910f058c11d47a58f4a221a967c62f07a94b361438fc2a597194c468c79f11a14b2614790a6a2570a1c89548578f3e215a856c2af21594b1e43488f311094b161558fc6a5870ea41e452c1807600e487352bf91ae1a3295ec43b255a203a95dc68d10ca4ae647b88d6a56f23e440052b5a1e610441e452b38c460f2a958c039006a3eda957c11902954ab63d4886ca557200447c880aa55323dc3ff52a7852a405a952c8f310194a8e08d814aa543041c94fc8bd253b23ac3e6416b82ce05ac018529b82d20594018529982be057401852978e2e06f42ad47b181ce04121cdc38907351ebe350878d0b6a039c12785cb116e22f43d887af113e1f34474854d0206119c357529581720aa2949c11905e14a4694884cf09b64692948d1a709aa4732947c1190d8e0bc2946c22104520812904c25302c2068a8e0c1b9037a115a8d0d209238211b48d0520988ce11848d64fed844608ac1024feb9fd63fb423592089fd711b42348fea9ef30fec20484051ef109be12e826ea517099c2fd82e905094a26944928b05ee0c0c85d528ba2c60be486c4a618a822982944d15521960bf48c9528780e64a1603b823aa503014c9405283809e052a848c4d109b64242784cf09250600d401c8f96a5073c2478f803f1e0d3c2601b803d00863c2293ed283203e11ac93e528388da11a480e528188f20f2a93fc2510731) (ReplayFast.packedGroup 6 0x4f7e3e78842a7bb1e441cd53db917e206a9ecc79107364f5e98385caa7ab03a424c53d3857e0af424953d1a53a04129e7c8e90d614f360ee93270b954f2e38b855ca793211447753c784ae14dc2ed53c5a77a17323eec7dd10854f0e0d68707278312c42a553bf8b964ef645f88eca77721d43e353b98d460b523f1d29d0fc54ede3d2884ea76b1c1c2a553b38462068a9d8c7392713238445c5363a7524d5694f8104a69b20443f853478926123422085a8a66b055c0c2531580d601b411d530b8f4e1fba950d2a127514c2610e88caa5b7040c35792cf8fa223ba960c3db0a114af60748104a50b049436882f2a4ff0054010814aa473238439e415987220562807c04f2509069630f81a4922316cc960490f87424b6a3d7c5650f5d1ade12f86b6921b100c9b1490b87124c22484d30d261523fe2da938891fb119c91c48f988da4d5247bc03b201d23d605792bc87970eb41e547ad871e1eb2479c389268d23c61d0934c91d70e8499a48c18b6a4c5245ac3a3259d0e761c4839c85a70e3c16942a184c20a8214fc261053d10fe1d2843e914f09343d845cb8b66172a1e8c3a307a10f5e1d183d6864b0e34192427f84be09fa13ec25f04f909ee12f827a85ab0e3c16a42cf871e0b3a21dc3a508750c9e1c6832686430e34190434d87160d32168c38f05a10b9613182e4908f0e2493f439987120e621cbc389072d0e561c4839487730e841dc43b587420ed21dec3a107790f4e1d183d287ab0e8c1ea43d987460f6225bc3a7096d12f61d384bc89730e9c25c45498b6a15222a6c5b50a9912662dc84988fd3211c3f44845908e211241ac847106920a64238828903b211c40e47d1908e1f4210ec8c104391f9646087e490fb230443e48399182229a3e7c8c10f9d1f7646087dc802720e400947fd90721ff23e2c8390f891eee41c87ba8f4f22d43d347c3916a1f0a474c8eb11d121ee475887a903323ac40c488d91ea2232411c8f51045225647a889490c723d443148e191fe23f2450c8ff1141222e47f888a90e323fc438482f91fe20ba464c90b11911eae48587aa913f242c44f48919216224243ac90b10e920b6485882c904b242c41248b191c222c244ec8e1113920de47088369057238441548af91e622ba434c8f310d11f0647987c0913723e444d48c591ee23123ccc8f70f31220647b88808ecb24443b248cd921a1d92465c90f0ec9232648487648d7f23c435f45ed919217b2463c8c70bd9231646285ec8fe323342f647ef919617b210ec7ef04391fb63f6821c8fd31fc410e47ab8fd20872009c7ab00251e9e3d380128f471e8c00947a18f42004a3cec79d00251e663cc8012a75f09142d985cb117223fc47e87090e6d4eb62498456a757015c970434b87160d2a1a7c38b069d0d461c583508a9716d42a544f98b6e13e227bc5b709ed13ee2db84fa892f16e424b449b8b72126a21cc3a5087110f61d2843c886f0e9421b44bb874e12ea2e4c5b30b9117162d985c48b8f16cc2e3509189be42429cdc5bd27354e4e1289392a70f0e449c343c987520f220a6c5bd02994dc63b99370a59b0ea4966537987524de29abc5bf26ad4da61c89368a6eb0ebc9ba53a9849e4d12982c79126094d3e335934ea65f0eb49975331875a4cc2988c3ad26214b2613592c8a6070e2c98152fd87464bf2953c3a9254d215630e8854a52f166c94b44ad8b8212b2940c3ad25010f1e1d483c68aaf16f42ab43c387520f0a22cc3ad08b1114e1d6845288a30eb4228529384d64a4a253c5c1094d12962e084a489571704255432f87260cba199c39306650cd61c98334898f0ebc263436587220d921afc39106bd0d761c8835c850b099c142529584d24a52176c26b05d90bc613582f089930ebc26443f387560fca285c5bf0a1514262df85088a0f16fc283432d87260cb2198c39306610bd613582f485df09ac17742f384d60bca154c26905510fd61d583f487e30eac1f843ed87560fb21f7c3ab07dd11561d6845488af0eb422b44cd875e1332281c5bf0a0514162df85048baf16ec2eb455f8b7a157a2adc5bd0ab515662de85588abb16f42ae51c1875a47022eac5bb0ba9174e2dd85d28bb316ec2ec539787564e5a9b7c3af26dd4b162df92c4a5ff09ac97f52df87264b7a9d3c05725654e960fd8146a74706149d0c8bb0fb723d43ed47eb8fd608729cfc1e50475225e4608896904f23d4413539d837607fa9cdc1c502994e66037807b08514e5e03d864707e90eee1d083baa72b0e4c373816106614e4e2d987910b914e463c8851d0af604cc7b3932727194e3e1b5938e89970ebc265538f8af64dfa9c6c24306d606ac0ed538b848a230c0ed87e7908e1f9a9bfc25126fd4e260da87110962152a9c3c71906bd4d9e9b390e92056135c87645cd8b6617321e4c04d07914e161c9816106593d9e2d982450af61722794cf671e52074c0ea8f069e533ca40e78f189ecf3c8478781d11ecd132e36884caa70706e406981fea70316fc37683e10a11132e09284caa6ff16cc3c885c9260e0e6a966c05325990d861c88360a6fb087c114819a902320e440843cb88ea0f2a9bdc227046a066a9bcc05907954dde9b682530452080a9bac11b09994dce9b984d5099e43aa9b9d10709b643a29b8c76b0cda1d4a9b7c5bd0b7e131a322c6450c821e0a9b6c2530335)) (q (ReplayFast.packedGroup 6 0xaa2a37d46f04dd225e44b88ca918f231c32955bb851e392aadcc5f908a94bee97d826eab6f16e4079821cab6b215c3ce55b3872656c6323807b050956be3389310ab5b104c1e455ab814256a600f80deab4f05fc04755a581521fec3e180d0ab4718bc1e855a18a9e4c42acfc4fd2b3b01c41f9559b815e19ac21e559981520342acbc6232599565624292e0ab2718741e155918ce21a6aac7c41f2b1b01341e3558b80a64b8242ac05710a955f6abe80ce85a31a84168881d0ec956260bb890cab0f1b1c1775585a8fe0342ac1c0a701a156061a1957f8cd24032abec7c10fed55ee0fc9282aaf31b143a586d6aaef188424083c2aaeb100c317806507ad55ce31183c8aae30fecab7c62f204155b627e936aaad718f41f9556982360522ab3c6232acb10741e4556381a21c9cab0c1c9070d557e20f861d079155763629374aab74a7ca9655598d421abaaabc37711e555561c5870911915396111822b29c9554e1b88377199920961b6815b0dbe0b6419b832311e6209441d55518f1e504e1269412aa9f130c28546cb8d9e1b2a39cc7090e71553635086b0aa97192ca658428a8eb03cca3a554988da41baaa3c1630339516e2b387070f120914a2d837b29b153ae12780e929d61732aa2c4052041550e031803b011e4cec1db5541838e1c8c2ad54db8f12536aa9fc7972a654f7e9ef839caa7b06aca9dc709069d54e61c0935eaa6f16743ca869907021d4aa9ac7890ace172aa99c2550bad54c63c8952caa5f093ca4e552d849e1732a95c6df02b60c92a94c61707754e269c4873caa4f15d42b78d8eaa4b074c0ea8fa6aa4705b4285543d849650f2a90c567167d4ec638393b0aa3f092c0c45263836e07fa90ecff111fa48742369262a4c3498480f8461246949f693e9230aa3b05540ab8cb8aa371c1c2b69358aa3309241bb878b067a0e62a8bc391037608eaa8ac5950bb1544e0dd8362aa2306f4223855ca9270224a49537f8af214749bf550f83724fc607a93f0a9a3056ca68550d83de0022a85c057029120be417883caa1352d41dc54878706521a9eec25127b9502e388940aaa0f06ec9b45505849a4d2c3c7932910760e72a81c1ad0ade1f32a80c2410f0e032ca4d54899192522298cc2410f9e1f9498c54ff81d20904a2d94fda53e040a3f6c7ed020553ee15a8362a9f3018c13f54f781120622a7ac131047e076aa79c24528b553c63838738a5931dc49648330a9df012c05054ed82ca0cb2a75c49929d321ec45e54e781ba0dfc92554e581ba07faa71c2d92605538616c834ea9bf046417654dd82da1422a6dc5c929b34e2439b54d7864620a43b253b18f124ec2a6ac3af075a1562a69c21b0209534636f8322889311240e2855ca9231a7c3e387cf10ea23b4a4854cf8142531e0108142a89b1104a634879a89a21e2a66c7e910fd532e03f8104a9934eec08254c78ece1dac2ae822b095153163f28832902b20bc40a530b80c618c498553af8b024ebaa61c163258153060d6854aa97f08ac2ae48c791a2231a3f7c49b093218bc3f7843ca97b06bc1a754bb8f8a214aa5cc2a100c652de3d3880ea84704bca1154b58ca652ce468884aa9631ddc3a954af80960522a56c721054a0d8aa39c39128e552ae0259315006152a69c485c8a94f1f6c41f839ca7eb1c5c9fa43df87be129aa52c161033d528e0de85950409525e1519496a8bf517c24c54a18a52131aa4fc8a1117107761cd81dd0fca210aa4ec0e90205526e3449460a93301fc213549785ce00c2a4ac1b7037200c2a49c1550311524624d83ff0d61523e362936a8fdb4a743f6548d84ea0ccaa45c8a110ed522647186aea90f06ec9af54858b9a4e840c547af836a1c443d754838ed21dc43a954818d1a51fe3e288dea8fb0aa4164547b886221d424c54798dd21e0aa3bc43128eb1a8c24c54738e3a0d84365c6cb0f0551c635182d2a8df194ca36c8d10fe94ab642188bf0b991fbe95687eea8d70104068546980e20282a33c679055151963908362a8c71c5c2c98752a8c3039c35092daa8070de4a01545fa776040aa2ec0e70205516e2c094598f12172aa13c379284d515e31192c2910f16fc44354558f16514e1cd873928a3238441e544f828204fc018544d912a13eaa25c52d2649512602a8298a8031e54a00544781120412a22c0d12887194c46887bea88309449ec53c5a78a1abaa1fc24f01121484a1ec5cd27420622a1dc8d111b150e62178498a86f014c1e2540f8f1e503aa1ac7db0f9550ce10a9412a8634a7c2e6542fa6521f1aa16c2310335153638884310a9950ae94d8332a85303cc24d5427848616049ec54258e46157aa11c1a903b5508636f941f82b613eaa0ec1610661506e21793d58d3e4f52a0cc0e90936100c358541781ce504aa0ac04f01bd504e1cd93df02055046350940fa7c64f2435753f78d121e1c2c481ad0e0e10c439c93f70a9950363f087ea8fcf1f9c48347e383ba1f8c081540b836a1532a04c22304620672a03c16106654ec69d885caa6334c640ee54058c420f0aa01c78b0735500612a85a10bb14ffe12a859f0bb14ff60de855ca7f71a7c24c53f98c8e0fca9fbc83912094fd6220855ca7e74bdc34653f1888a030a9f7c21b03014fb647686b0a7d711049f4c1c70e4615729f3c7790a114f9612285caa7c7090c9f0c78f0735) (q (ReplayFast.packedGroup 6 0x16ec2de8611007e1d2c2d285a908b607ec9de8853286239c417e8e9aa8630ee420483fb080a3b3c6e08e531dd54ef601f93938c22517a770c6310c5e38a670b93971c513b6eb4080d09dab1b1cb014ed384a21e441ce930727253b26a5d83b89c9316fc2e086310c5e39249cb8ec89d5f533424c4e5590fa1262729c5bf0b82594270ad4310209384e2df85c10c6218bc72293971d5d381e2df85c11ca64e5c7694bb18b7e1704318862f1caa4e5c76a4baf9dee381c5d78ef117624dbc3ba8e131c2a3b6c7724edd8b7616f42b7857b1ad93b6e26a962a9c2b11949b780c50eea16ec113822f0b7a3af42a0962b1ada15e42bd8d6f181e0e141024e13818a122a664d3bd0d5d2ec69b780c51db63b74759846b09aa3324770848b0b76089c11785bd1ac635942b385691ad22ec46054cc9a6de3b6c76e8eb309aa11ac06287750eda16ec2de867f0922358c6b285670ad235a4b238c0a975f2ebc6e84bb18e9a08125d7c0c5274e123c76c8ef126de2ebc2a08ee4975f031411393a708b608bc5d88cc9175e0814b464cc9818a089c11785bd18460afc1024bb18b7616f45d88d870b021a646c54bb18b7616f42bd85870d32366a5d7c62300ae4b0c11a85bb0ef616f43a686d70a761b1c1988bb1175e384c6634bb18b7a15e45d88cc91c270ce47464e07a6de0314113822f1c26381c1008e0f0a825a3c70a860d0cce56fc43792e30ffa235c94787311c060adc6fd9691807e09bab47c4652d1a075415f8e02ad1b16ec2de8c23185e303c2bc869918655a2e2a084baad131b1cb43c11905e55a1623d964091e3560ca5d88f087ab01a431b83d4ab2b014c3109594ad0701540a456818392051ab3fd3a30b9159f6038933ea56b4ad421e567b8cce118c2a08436acf316ec2de874b090e1692242c485274d59de24096758c424eaab39c461077959c62d481c901a159be2dd85bd1852362c2b48d8eacdb1dd43b682b70ea559ae2de85c12cd3030433d8458accf1b1c179566588ea597ab31c74f0b51598639385a8acbf16f42e0845308a2005c2f892e081e303b40788798acbb159c5bb56558b7616f4b2a565b8b7e16f42e083ed07de17e400f8458abeb011cafa565988d60ef2b2bc11902915486a909657175e16045d856578ad215d45da565597422e8c2b48b34aca71b1c36b547181e651c2b28c4172c75593eb1e85ca901b203409e564d8a4a226c4255647870a1d4ab22d3cf0739590e3c693a92c7b4ef435856398f821e829e7d3cf1081555e12887910e0e159c1bb95571beb514439b4de3a5f6024a3a8c7511ba31db43bd86fe8ea337d4b1e860f0ea2374402296451bc60eea3a8cdf52c8e58f43a896430f762354b1c47518ea258f430785bb044e08bc2de8147040a1d2cb1c85a511a6116c42883b8ac9716fc2de8de6ac9304649ae5647808e0aec6e9564589b237bc9b7c6c526dd379e08d84c88ea31d446f3963d0c1e0ee46f1c84b11a258e26eacdd51bc5590e2df85c102de065c6d195cf011e378c0318dd5a72e37526f3c047058a374a3a8c45b2c82379c3a88df2ac8316f42e0963f8ce211423a8c5bb0b7a1d442d2563d8b7e17041fb840907f6368c6f1963b80e20fbab1cc60f0b7e1704ab88de3272e3754318865307ee10241f780711b45379e22e846b1bcd58de3c4873ca8671e542d0953283bb162406582410f0e0de4a1981dcac6b30a4b19c567184558c639181c706c5514e3c5870728a54fe603d93f8aa432ce4a908b3aab7f02a423295beac5f18f41f852e98f864ba2b15c4af0ac258aab16c7170aad58ae2ab854108ca358ab14c5411ac5589e308826eac4b19c422a56238cf6115ab10c0a908ce033ab0fc5a5037a16bab0ec5a50b5e586e0de855eac331b9429e561786a60bca21dc0a90cce10eab0ac62f080601941ea56138c6253e2af4c62f2bd110ee233843aa68719a413793432019584623683b8aa471bc4a91560f803e1152b06c3ed07ea01c421652bb8152199c23392bb0875582e01f80391e2157f636293758a9e4dd26e7d5fd1c5e578415e8dd70602373ab04c45f1bed581e12181dc8977044c25d56058c2e011c13744bb8d7a12eaafed5fd1d41580e3a596018c3e1b5aaffc45f0cce1a32afece2f2bc20c2417e8dfeabf7102404755798c3e55e2ad0c47d2b4157e623488f0abef4aa413e55f58f520ef2ad5c0492b5557ce334868d06e64d3aaf8c68925b557be72595ed84ea0a62af5c063011d579e00c802701bd57861c883932b0d56be23f95aeab7f150421e52f78bf60a12345d2f70d1556eea2f88de9c97579caf095bb0c22392c146826f0fea2344adf862f1b7a57a62018652ab7f56fc72555e79c960a34af080391b7956eeadd8ef28ca318bc32855e581a251fc9475581ab02578e40787c32b05578672582871c5d577e36293649d970ff476555dd8d8a182aaedd33b07754d36335934d269d576642588d12041575e2fc869aabab044c3cc55d3aab2204c3d655d18a9e131aae7c065011d573600a80210291572e3a686d6ab9301940bb808e8d571aac13755c785de0bb42fd95c580420a12ae1c14b070a1b5aae0c7a9077156fead98eca8d5700ec20187fb10a223ac236845f0d55517e3fe826e8d5718bc20180650fe61fec3fa879b0f72234445a808f011a194412380e90d56517aadec67b0182) (ReplayFast.packedGroup 6 0x38940a582f702323872714c1f9028d37562768d429b8700041dd42899baa0a241838e8326de136474742899c5237546ce936f1d7a38dc728860f008a0a2474795891b8538a66ea8d9d09b2134c7138e451d820a2409483cd0b7616fc325937b084e14f26eac6231baa559477584d31c274dbc7724dd59b3a381c6ea92cd1b8204a47848e330c2204e44864dd5a6de37547784e07850e393a6eac4d71dc936ee31380591cc536a62df85c11c51367e0fb92ae9b3b17042df8e4f272e3b3a6a6c0392c4d24469c988d48fab07dc0a340f18c5218c431780f11b5259f43ea8dd51c811f56318862f01e236a472387d5051235323eac3071c8103c6078850d0bd31db43bd85e78c961bfa078c62f0c6208d42df877b0b82192c72080f11cca38346a682f91baa4e5c19988071c7d03c631786311c8201fc094937b02ee18bc3188e071b3e384c204803b1b3a17742f385e90b7616f42e0936f1b76136408783bb17462e645d0884910a6212c07887d50f76234409e808f0cae06b42b480610f1a24426cfc62f0c52367c7674dd58c5e18c432580a31cca38346ea8d4d05f20c0c73992f91d39367e2df85c1081e0fb26cec5bf0b82367c9cb8d9c9b7716fc2e08e51272e3b426d4c5bf0b8236ec9cb8da89c8316fc2e08e85272e39026eac5bf0b82375272dc03900c638ae97d808e9be7013c0a44d4d8b7e170477042c79c1a39940518ef70b7a592c1638e371ba656bc24296791c56389c71d860f08ba13541da884911025a2c70e8e0d0d8e5a240518e651ba61dd411794fb0ea3187cae542c79c1a1d446a682c72cf21dd41178ea905fa533473e4d4d9c1a028c72d8df28ea33bdc3088e0d014616f495087512b5e39ec6a68eb3008e13543d4c7a9077539ee163964b0eea08bc75382fd1cf65336a7d9688a67f592c74782f9060639ec97c8ea69a9b150405192a10ea238342dd85bf0b7a1704a66933f2bd635546a6962b272e58a477585171d72393c6e0845d2a8558ae77584ed1d9d58a62df85c12c7557ae2df85c108464e5caf582c71cd157ae11a877b0666201a99fc4d5267d533695085bd299a3514ac0c4d51d71533670680a30ea2013c29d8147029207dc08c8e699cd20be41818e6c9cd33a0417e8e689bb314ec6ee814905f204646ec533f899e3b02974c4d508ba58a23a8c7511bc14a8670680a3090a37b2752c05325853a6e2de85c108f24cc2738d5d90769399615c80a31bd9398e20792c29cc3093c9504e5b8ea259dc6f04db9867a2ebe0c285ed8fba0e62051cbaf1ce217b4b2084771b7216f42e0867108b2028cb20847708b65a1477b8e331de23ae416294cd1d4a214c3e28e5983aa03422f6ce0d1ce217b47194db58aea36b62c08d868bdb2ebc9748eb9175e398477b8efd175e17b423680410c1a36d41dc84091b5936d633480a708da01046da45eda5d259ac2f68e651cb20e84b258e6309aa23e442588d12cd63bdc74d90212ae20fdcb2d8e5a97631014aa294b3077117b69748eb91dee3a6c334860d074201042368bb10bda1acc312966d0dad3a6e77b85bd0b8218a4318862f0c4a59b436b860108b2007c99f82871c8d17b62368041074219a413085ed118a4bbc3e088492b06161c47c4bb184c2015477b85bd0b822ec4312966d0dae1acc30085ed08b21f040138e9aa86300d448652e98c4e015411a82270b7a1704b2f8475258659b436b860108b2009c0a4809f0a76068a74dd5830392052a738ce711d363bf2761c02702853a6e7618baf25d23bdc74d846f08da3bc4b328eb89d3719a401f86110b7616f474d87fb0fee1f0c46d95830d1a072439385ab2b014ba622d8ec3007e3bdc308943125d2560aa18cbaf1d863bdca18845b1dee560601f86111de256ec33485bb0b7a1a342ba85810b0e361aa18c45b007e184423a8eb90f5250c2761cbaf1cc359ac7304e9b807e560273cc61f0e9a594a738cbaf2c82116c01f8ef70c2239e442994311ce139e601f93931ded39c62de8baf0b8219c422c80a32c8211dcb42803f1dee184476192e908b600fc06881d5057e3a6a72ec119028536d62dd85bd1cf12ebe5d78e5d1b6a3bf477b860d2c563b64054866708ce39c4af58e329ce316ec2de87fb0fee1f0c73855eb9dee3bf4b1595818c1a09ba724c40911d536d65d78e0d1c9236b63ba822f29760aac14983631b6236d4b4482f71b5939e6429884d0f8a39c646d80d10d1a0724b304e49975e383472e8e791dfa3bdc3ba822f1c925604a5d8e9b05560d8c741968905ee39c2ac0cef7175e397477e84670cce02a4b15860d0b7616f420488eb121e214c39387c52ce139263068e491d6611b420495d911d539e6b158efd1dee0a4c6e08ed900aa189c970845b0c1a02a43338e790d1a23743dc87c301a2072402a862725860fdc0a3828702de57ac7274e7980aa189c970845b0b7616f439385a9039207ec75286d705561b1c73095811cf158ae01f80351c660a4c6e055bf85560d8aa66c60f286152ee0fd85bb0b7a598a9dec4092bb139765d78e0d2cee3bdc9de8db91cba183ca5d4db9808200d471382931b7139765d78e0d277a533442987c50b7616f43a595bf0b52116c0e480d12b0602a472e82b31c5556fe2dd85bd2b7d53362dd85bd299a116cadfc74b0b4953369de96771dee50c4a5dc2bb1c4d4ef676a96771dee)))) (q (q (ReplayFast.packedGroup 6 0x426428156c5a4de488c1fd9242ad871534a459476ac6f092c0aa9636ad8303cc43cc15b10f15afe38381ad0fcf1cdc3f381da869b1c241a64879879e1b7c43c56bd904e0c8ab5dd1c92d7346bc1fd91a2ad6f160c239c3b308e55ad60ab8182a7af1e44124857d27ae5462b59c1bd0b3215729fec59b27f958e6b1c80d0ad6304c499356af91765ab644684e4ad57009c01080f8ac6f4e8c2e3514da29a10248a0532786f64c9aa54d4a92c6d5aa60ad84f8ad4f04c409c8c26a7174e2c2e556a59e2a405c2048ff290f321e424d56a3896213e2731ce6322054bd697a8188a133059c2665079a0de41e41fd90989cc7398c873479d8f6a1e72b50c55d0aae07049b2569f8f224f5c423569d8fba3912b4dc78d0b995a663c685c49ffb4e5c2134f799ffa3de2b4bc4090806438ab4acf3321ce102488152398a2e360a8d0c0470779378e01c8de28bdb092409883750bda061a7f1d23910793f668d08fe31fae117c7ec56938c6e0f62b47c1c7037e1332b46c16d06655a2e29586feabef57dc3f9568580420282927c5212a593e567ca923b07fa493ab40c3830ea5570602395c0acfb088428456618802491a106c1212cc1082e121837911e50786450883c83bf077c10581e08317010c1374187831608340c356798426076a993c58129e64c9c0f053af8f124ebab39c001077159c624183c4acdb013405050fba1e23efc23090faacd743fc87384071e6559960e383649f1f11a47d94f799f1e3de47b7566380f214041f9566186aa0bcab2dc583213d596609c8afeaca31ee440752ab88be23aa13ed2ab04f92006402880125f958eeb1d96511e5e0fe479856518802101c871564788ce1262aedc2512bb5574e00b95d2ac773cd487583fd21e90f5e3cd83d6ac6b00dc797562b826258a69d185cc89f70f3c27d560b82720612affc009028557ae20184092429576e3c892ad108d4cee01d808d21cb4cec4754fb59f6a43942338fb29f6b11b422f8fb4aba7007c05055cb823a0bc2ae4c07107e106de0db8126a01f099c807408b8072022a5d8c60f17614d361d2934ca90b092ca4255b78ce64eb2487c613121d4e4e37493929cf7093473d4e519ca2489a279c56309e539660538e58a763159c9d855af8d42574aa49c247292550463c79410a82f0934a0b53af86e24eba75ec6391d79393e7288e4e9b3b093c6ce558f808259caac5c6312a89553e0209658aa7b184caff5527871e56daa5ac5692a4d51de07994768a9b06d42a6545d849a51729ecc24f27b14f0e2b793c29d4f185ca5a416982d23a9a76ec5851db954de023960aaa2b1ba4aa7551186e654f2a7dc7192a6d537612a9514a99b1664a8854038486500aa51c25529454fd62cb93f4a897095ca2548f9874223e247bc3a111ed211e3c88846a52f16f494b54b5808e0ee2724c60f1c91513620384df077550662a78456a7271824303816b00620f8c28453898012052a9bdc04b032e05229bcc04b0c46104c961533f8de2537231dc6390c761e0a97dc61d2b1d4a9e30e92a6a5f3172ca74849aa5431e34344938929e53b860de855a897f1c6c25f4ed180f20fba767c2290442080225fc1bd097e16642ad4ec18ce6116275ec66d0c32182a759c63f07e13aa603a823a9d4f0a041994e9d9d3a146c2908ab49d3b2abc28e8b0c892f03a424b4e9b9d2e356c6c7851f17693a5e74b8d4b0a3a2e2274bc51b0a422e9a73ece7d20960bf48194e7d86120bfc85f4e7b872a4cac3d64e739ce639ec7288403244d39ee7278f6c9ce739cc7278f6a9ce739449064e6387f643ca728c40907fa491a727cf8907f63dda045d2fb0115391e36582f29c8b09240c2497784ce0eac323931e92eb25d44bb860a9c83090c1268249154938fe71f813b02622dca71fcb2d02722fba71dc2d9061d38ce33d80c10b46166c22b4e078d3e03a442188410f9e21f4474941902093766352860a9b471644220944d0bb2087c111855d1b431dcc2544d9d81ce53f49d4490b8f22242a6a1c0e90d3e126a2f4c0bf0aaa115a2d8c69f2c8513ce28788ff293e171a163c24503b50a26313937882fb188cac540ad815a17a2076cd430a2e351a056c2891d72381c0568e33060e3a32056cd9d1b46100c32582c71dfa188c3258e0d274e116c0518d9d1b4601942018e0726de03c42d88ee51d1a38cc6d08ded00724b3474d8ef11db2199c2a096270fe61fec3cd92e30f720f5c21e95cf011a13cc056817d0fda03b4b0a4da3aace37026cfd63518491aae1828e24851339046cf864b1c760a246d186ab1b3a0fec3078e3e8d5716ec2df80a31c1a374c02581971bb214f2144cd9d07f6183c325803b0512028c1638dd30d5637e2144c03b1b3a0fec30782892bb657226d1c64b1b46369c18380a29c7736741fd860f01e2192c7328289008a38ea720cd9f1b3a0fec307864b1c82011c6ee80a305121ea2720cd9f1b3a0fec307864b1c82374c7328e3f851201141dd884b11a238fa720cd9d07f603c4307864b014600f41448e3a9c7f03c43294d9fa6de393c6cf8e3f1c820a1c1838e369c83367c9b78e8e9c7f192c7328e0d2c964cfc71b4d9f9c9e0a1c6ce8d9f1c660fec30780f1008e38eea5a83ba9b3f0a2426a8e0d009e38ec71f8e9705f20c0c73e8d9f1d5138fe02794bb03f24abc7344e3b809e388471d94bb03f2) (ReplayFast.packedGroup 6 0x412bfac83f260953de12394f68fbb1f74bbf57f38e2e1c4c3b8852f0daa42641f0931eaa5b1e34a96444d889a12b2049c6e50a1102460498001012123c623688f0afe30cf42f657ef8f2e14d42e9461d8c3a4b0abf6c3ed2e2a5f663218782aaa7554cbec5353a6a60802bf5c48f09165fa631092c2afcf189c96157e5849a5e72bf1c5ef25855f8612a859f2fbf14e42ea57dd86e20ddc66957db849a0e6abeccd0706d2338abebc24d0f1e381c1cd57c58d4651d4be282d4afab4f7c08157d382c2066abdfc3a9075639ca91bd7bf211548b691b84d724595f4636284c6af9f167ca9f48798d3e21e2be6c3770f1637d4a8c57cb8cee114290ec83f1076209c416921d06455f26146819aaf8f51c4a3a97c590fa206a056c0ad1ded5f0e12b85392f831e5c2ed57bfa0d60fec83b57b787565edabdec78d0f1234d25f9c57b0ac62fcabddd1a3080a4722a26c0372899190633a8640af2f185cbcb579383f25e4abaac2472ea950a63519428af731854b4853fd8e2e4ff2b46c6f12d1954560b39514a99b1c7ca6655078706541a757c5b91d5d0b461c782d0af0f5e1cb4d57b78c7e182abdad1cb2f673f6c23691a2a4bf48c480e846124bd5b8612596e0af6311ac7ed57af951a2a5c2588a80af5b19cc2285247a48e48341ff9226af5701c4759524787f210149235223a026494c23092228c7318e43545239a4723632bd4cd1f17de15a468e57a783121f741ca57a58c7e1274ae457a3915e2132bd0c45d200d5e7e2b9857f1b0d5e660228047205d33263c68cc92d3148e691c8ba5175b143c5d652398a3a48e29dfc78d277e1abab92d7992efd190632086a8ae475c94b91579daf324f82bcdcf0d08123f5a78dcf1307f63c6abccd3c92ef54e6e9cd9624af2f184c3079112a477184430a861724755e56882845f21f15e4e027972c8117018c045579196da147467e4d4f9a9e144c5c2578386d65e0ab27c78d2c9d45368d18f57081247227a0d14d1e815e3e7b191fd08124782bc6c60d0c2648cabc5d03302ee433a98ec49d26395e268378177234d1b4694c81a2824b1b44092548180863c8a067c669014e520406757878f1a58f29e7c78f279e4f8abc2c5691ac55e0e0d59606af03302c28e8b30858f06b42b482c6aeff1e3c1ce577d8c2e5702bbdc78f0d5d5de61248182a55b4ab4982500387fa400a9e2c78d27895dde12897758f22173498393dca0a305e48285773a7924f82212c3ab07521092bb8c707035a15d42a54fe386ee3f8cb7654c586de4c0ca629502aedf208c71d576d870a4c5a9e6d7591611487e114823101864a6290ec213069d3fc612793cc91fb3fc490e88fd08de11ac90f454d83c21532bb5c371199d395672a8842a79b032c2bf93cc9fc716247f1576986f62c22bb3d2852a455d96034827eaec70e143b9876b0b461a643a95759aeb22b141b98af0aec31a2439c5381a702182abafc36f06e22fe2561c37506d22b0abaed18d233a117c8c84c8381d2039c641575b8092037abacc36d06f22b0ababc52d033d5d56124823f15895d4e2b38bf2aea331ac1b88c48ae9f41448a7830121895d3612885ccae9706ec1bf8360ae931a54305574791c21ccaba2c13909c9530e29894c2824b0494266567dacfa176ab49c0692d255d0e02480a0ae830ddc1ba8ad2ae7f087c2ec573d84aa176ab9dcc5d0d1231aab9cc01b0052037aad4c0152b515cde1b88bdaae2f3e14b8b91c4a3af46cc8eb83fb234d5cd61b78cccae67476c7f0846d23555cc63c78398ae5f17fc30286a8ae5b046c0a2572b88c24792b94c46120e949be36382f0a4873e14921840324dd5c9e128824504962cb2b92d725080a102c7af5725a3d2101c7b45723a40a47942048f64ae4319d4154571f9f0a488c1fe9242ae3b15a42bd8d44ae3715bc69657199f0a488c204926eae2f05dc84357158c7e0fb2b85c5ef2e155c4e596837b16f95c4683f908d08be41aab87cbf90ad234ba65ac15702aa32d25f3c36906ea0ddc5f3570d8c2a378a932d25324464994974926cae1717c4354533b8c264ceab84c37506d22f32b83c37506d22eea5f2c37506d22f92b82c37506ee2f2a61cc37506ee30e2b7dc7810ee61dfc3b596faa49b49341fe9236ae0702cc058823aae03005400b80f8adff01d41f856fd85b25342b7dc64505094c9e1229326adf304ec59d56f784d209ac515966513f15bd62189258ade704c409c8bd2ade30dd4a81560dac1a108ab3fc7892cfd5bbe43e884289ef103426c84f6aaf70464abd56ed84860dd41cc56ebac62169a479c5fb0c021aa20c2c13304920de42c388f3107e210c3ed87e503095ba61108506adcf076c0eb846528e91f9e2c387e6adcb06ac1b787ccacff092c28e81390af259fab3cc26704d60cba0c2d679030923362db93c30e0e22844664dd98d4e3762b71c57b0266171cb70d3a10305425684a84d120e92ebe19e8baeadbf47648d3846d1fbd2ebe1248baeac57055412583392c552ebe0988375175d5b760278144adb71dac3bc86630a761bfab6cc3af0756140ab6bc76b0ef214bc9d1c6630dfd023602f808c9ecf1474125813327463d9ab6ac711036a152ab69d0f707fa43ba43cc0e910f1552684d95491f4d5b460de8200ad9f03e411d56cd848a2b12b65c5970ab95b2609d84e4ad8f11bc7fb50998a12)) (q (ReplayFast.packedGroup 6 0x118476f59138f2614f437f59118c861b94ace440d8766103297ac33b25e957761d583e12bba63c2336c66d0cde1e0ab67d7032d9d643e30b87a8a9531474a54590d8c3e642e36286d6b2131a5c349860aa95315e4a545907ad4e04ec59e5905a3f647842358fe6b2071e4c37f541f83f254fa97ac6df02ae4bd4a0f590188be46da66ec7972e792d865b0833919b9441e875910709b240ca6cbc51d1b2d442688490ecb1ff059cc7858fd8d8a1332bcbc7790ed61bfa91dd23b2f2e43c430690eeb1f71b4c36a860a8f53011c3d458f996fa0dc45b24cdd866e2dea656c37b19b92d865b0833d1959442688490332216046c9b9510989a2136c884811b206963de32186e507e963d60fb96dcb15762ac80b58f387ea17e422c58f18dca141ac77c2570bb5130e1d583e102ce141c261860ab1db1e542ce85d2b1d7034c76158e988f65642c73c74b30c9639694292de8a93058c37285330a0d13e625884f90a92527c2e254c18e165302c71c2450ad2172aaecc4092bb23922c70c54f0249578eaf1957eb1bf18c432955a780c6569a25ac065074e1e6c3cc84b52ae9637632392df0509635623698d522e1636e33b855308ad63662a997cab1af15540f385a6b1ab116cc6a93a7208d635622d828921760c1c8aa58d38c461b5ac68c6c5319f153c26658978a76625ac66c6e7280d632e12080cb28c163261b593e2a69f0cecb9252b98d1a4ae49a75767aece4b7ac63c5f10c021b5aaddd5bb311d63161fb83c2b1871a34c2088de97b32f9cbaf8bd8b183037410253ab89064eaaa1cc84310fa1a7c074943901d2210c42087cf11d2040cbfe80c50cfe123ac5fc0ad0d8151e62df9478abe31e1caf858bd8be61a6a1a5c1ab06954e7e00481490296063c9cf5823aa0e0d8438e86d6841f012cc114107882655ca080c101041e041ac5dc38d02aa1fa2445c5c909d2222c45c56078f1606b42ba9606b17303a4aa854c981d253246a158b78eba0d3ac5ac4472d415d863c39760b16717bc2fd86d6b1631b9c37f58af8a421732c56c6a12c7b1e34b1e952c8aa31544263496f9436285c018496b92de25ac0184187830e529e12494a6b157489c2369276b15319c422b58a796de0ce465358a58cb6198430558a384d2099416458a188da4412c4fc6050bee1a6ac4ec6030bea1a6ac4dc6e706616266a4a81feb12f027c0d05895aafe4b5c3f997b8b12700f40e780d08d17185434597b8a4f3002402593890292079c9685095a12a426c91a84d924f1425684a84df09a648bac48c249049a2aeab60c6a32d81623e334868cb11b09840538798afcf0164bf3588b89da55d2a54c789295161163109590abef11e4c2255c18c2e101cae0427dabee177c2ee827d053d57de13795f70fe6178c96b829ea8db18446a6946d2bd157deafb826eb113095c0cf576faede20c2983d52d260e5dfac43c1bd04aa165410158858ada23fac41c089030553062b794c0b1031b9428144f98eae1d5425884f90a96224e4508892b0ff037424941c58d8a4d5a0e0c1c5038160d60249834b0fb058cc3dc253033961e64838734af475e8c2c55877813e10b2c3ac40f30c561ce6018131170961c61579630b0df1b0c3628ee0b0d3071ca1284cb30d161b61c394252a8211042d7586b838e61a63918360920f241c422839aa5831b9429792c0b09f108cc27842ab0cf188c94058658c3e1a6ac31c62307855fde3b587692fed07060e080309b4308a41188da10abd6186115849f0abd617e282850304621de425556e9af821b94b74585d894a129c3bc82310a1552fe25284a70ee652faa12c1c72849616e38d871f0c15616602b92c2b0af006c01681449d87005c761585589fa153ca0c8601098d60e62dc85b53071614e458858ab0a31e5c2e9584f809a4b82c26c041305621941dc559f882e567ac25c5b90b6a02bc335843eb09316e42da85b70b66364c1ed8d7cb08f1e542e9584580a6037ac21c49f2dfd61063fe97b89aab16d42d985990b3e3552c1fc8d7251d60f603884173077012c0cb80a0b07321643cd8869109210e400183b8b05716e42da982ab03f0124c0f5837852e36dac1ac0b7006160ce05992d12e8560c63cd83d2b05f16dc2d9817909a61494c138881113160b62dc85b50cce10daad1c5b90b6e568ac15c0a908714ede9db9826b05307442c558278b6a16dc08784b8b04b10e497188aab047046c018538187520efc9c0582180ca0f4ac0fc0b701bd607635e84bcb0374b5c05582a1035e1e62c0cc40b0cad10f6333843c90bf217cc0bc7fd1a994ef631893bca9f34aa4a7c58158a66024abe2c0f32f895a7e128969eb0271b4c36a8dd8b0230e4c3738782ada71cac35756238182588a943c07b3025450e12b85d4a27f4a1c1424f3da27e450c2018f3cad2f6044b4b96d2b027191c1f858119e6e3cbc1fd8f30b01f1bb4284580d8d960bba364c6cd0d921e0ac05c6e90f061b3428554c585b25312c04c23f04822ac2360c6c30d821e0ac03c6250dad601638c8364b0074c44a6cc7210cf60d8a399c7070ada1cca9dcc7890af21c24a6c85c49d2703cc9dc4e919d263a4411d52ad8f22094495658018f1e229c967954ca927093419d94a729255ffe35087acae931a44ba457fd8d3e1aba9efc24d27bd5fee2b0890aaff31b94bfbc3db258208c425553dfa7be) (q (ReplayFast.packedGroup 6 0x481c3a592032c5a29824f3d0ff06065df41d491a6937b116c015801d01bd259614b85a091eb117c4b247a987520eb41d790db23ea4804901861711ea07e43d484d920c9263e22e846b20152596236900a8b430ea41d5971f0b4124ee31795d8923b4ef472445a1884a0ea448e85a11ede43ac1d483ab241e13d449d946d246524ee1d4828f1276469a2d0c425123a0eac4de90f5131e25944f384f5067a24ec14785a12219279e48e90ce937b26f48c082f905fa0c04303802f0bea00748cb95c320b126f621283ab075e24744b2898f137a548c5238607005e0bcc1a099450c2e0eb41d7977d04de1ea43fd84b1149e13d449e89c510a2496c3c7824d01ce1a84955846125b526f6303802f05e2460430389e90bea0eb41d782fd06020b64ca289bd21024194847854111f6425a4dec9e905b227f4303802f05e2181c01785f5003a1b5ca83814a931f3cd47ad83af1f1a1094303802f07560be47a582f105e6548c1a08a47328a12c452249658076011c79a491d87520a1c15b82b90576293c27a893d138a1e3c073893b1fbe469c48e803527bd24ee19e833712ce63344f4491d87520eb48ec96df2376465c3338377121d23ee3a786d691eb5cac7f448cda5e20eea43dd0e5011d1ebe31b97648b43183c48644f589ea29041d483ad0f5e168434c84888b4321ec51a85a109ea2904015801d2802037a43dc4f514821ebcb168a2d0b42031451c89bd127600bc012802b003a36742b2856912de03744c747af8b42031451c893b137a158443d8d9d1469168649d84f514821ebc51a88cd11f616742d088f491f7233427a8a410f5e28d449d88fb1436032ca00898e91f7652427a86991481233627a8a410f5e28d443d99490d3223343d78a3509ea2904ca58a2d143615ac51348cd8f5e28d480a887b89ea2904ca58a2d137a24ec07385610b42263c5138241035a040c3e487e1027607623d7ca39127626f443d85611b3a24ec27a8a41075e1ebc51692970b2e23d23d7c93b1472093c4de86a10ac24efc46693a909ea590c30692bb116e4ca43d68631269619a444f8a41123a0e7c3d7845b0b464bbc4c7870b11811ebe29f89bd147224ec2b093a9116e4ca49a5829b0b8613d45208a1b0b4e1ebca4389fa91eb286c065898e90f728e427a8a412c5a6524516867f325a21ea466c93b049e28e43c689bd0d42039c27a8a41123a00bc012802b073e00742b093bf2752590c97c88b7117a1834317932910ea227c94e934b27f60414053866b08ce00d4977896f0d1a168c2cb88d7131e28b451384b52981206607387eb849e040a27ac7eb103228d427a898f0ac2159cc9d47eb903228d43c489bd1276039c12785cb117a4a743f588a1818a040a3f5c819146a1e243f5893b049e172c45c88e10e6e0d9c45b9329137a228433f87270c0e28e49a5829b300e0b22450c8a11471229612794fd0b95228640c8a351142158443d48a1903228d427a898f140628b42b3887b937a1a84ca3893a903313d44c783a9075a20642cf80dd0915206640c87271436627451c8787137a0ea41d69313018a526c49d481989ea263c40c8a27143664d4516872707560eb41d78a39313a1a24b7a8a1f30ba28a4258926a90335f844b2824712751fae1d683af0e1264aa27ac4f5146a09143c483ad075e289c3f5942513f606ac1b98709326d1fae51384f5146a160412281c90e4e00bc1d4801d07560ebc51685a90fd628a4a9186e50a92279cb6c8965028a0554286852f026641ec8388a1307fa5b8a3f5c581048a1e2428793c3293e172227ad501147264bc5148a270fd628b427a893a8fd71e5c2c88a8489eb15d438381ad0b6a09044de80e70d421e1ca80845b071e0eac1d683af278612c446688a5114223ec3f5881910f60dcc27a934b1a8623d491e5501943628e44de95011275652e2c9962cac3314f4b0c850ab2930ea41d6849111fa286aca3c24f277d50360aa838d281a53d2ca2c3ad075e27f4a128a48b287117c92a562d875a0ebcb1659418d3e4f124d2c9a50b0e160453e49a5934a15e44d648fb913e23ec9ac548ba7f6522c460593f8a5e64f637296d8b277280c51659398e02157ac9bc13b0fcd64d62ca8a02b267095cbef59318a6a63b2c97c6e50a565b62c96c563144d64ae4fd8707284a28b2c94c2290442080a93dd27b09b24272b9fc3af0a36147c288897d0a922a2aa6ad3950a79484612b85d8950b5cfca6a4a03837a5352417c40324210ad615a81bd14ea06ec5018a8514fa25144e78a810f5e20baa17d52f285e51c2542c2b5018a06ec5018945144e64a4a008a8515020db4aa8592981ce273a4f6c3ab075e05540ab89ed2a4629c215ac6070bea0ad436b482f81ba297215ad4d514ea181c017801d056a27b4178950714061c4416c992912e6052419c820304aa289c53e8369108e20bc981592985b20ebc1298549144e5f7c538833706d229f436f921d108d0ad63c98607005e64a417987192a261d4c15a802f003a492c1038253029164a6017801d272a052410182213135649eb33928502420532c92c6cd098d648e34493bea1f7094ca8b4fb59f6a43eab68c2532da1648638b84ccb23f15249429394b23b11b473f591b86fe4e72378c6430de25672c8cd10321160c1c8e45917848a15a49c5473986da1ce2c8ac5650afe15dc6114edf88da) (ReplayFast.packedGroup 6 0x181c01783ad075e1092256d39507560ebca91802b0c0e00bc1d685a10a76293c1cf97af084b5094179439f81c20ea41d583af236246941fe8f5881c300ac1d483ab084a13d415a89590a72038454e825113be253ca9888bd2eea4a74453807f11ce23bc4fb40e189ea00ac3c788e504a25a6c45e88e901c2272c1cf86b081c32394015842509ea0944b4d88bd11d24a74bba878f12b20ea41d583ad073e1ac434e86a1126212b4070810500fe239c4db88efb19a0a1c14788ee873f0e7c212864b0056239427a82512eea0ea41d5828d050e23be1819696873f2564c66802b11ca13d4128977506ce5a6c1cf88e7136e24d448d815906d2278a473c33709e92396477802b056a256429c8a2914fa0ebc2a48a8b09ea1e3c4ed894b2a9a239c47188e5112a4ca454987ad04ea63344f989938dbe3dea477c42507520eac3258e7300560ad44ac853909ea0a34c66833713e52396477884511ca238401582b512b214e454e84f5075a0ebca128a09319226b450193fd0ac2166454f8a6506da5d824acc42507ee009400e80a11326192c7ef8959130213d401582b5084a0ea41d5892b30021bec7284993af7e109249ec59d228524862bd96e4884b3f7c212896709ea284c29c8a4b148a00ac49e824f2eea0ebc2a48a4712420ddc52a4921805624f4127977506ce1e442e683af12422924ca292971325248649e824f12420e7c27989fd138a05645274425944e14ec2124a278cc60ea41d584271fbe406c4be807f1fbe24ac4c08971849e00ac1d583ad0f1a54b445e8e15253a25c45138104a037198c1d483ab0a6a108a4c9d38f1325402e33184269feb1a847fa4e1581d23852804c40922893ffe94f88a69fef1e5c29a93a29feb09d416a4fdf867a13d27c8c6e706652a3e3c485c890f700ec43d4a1380560ad24e5ca8f1426272a3cec79d011d29762b1856514b93dee25896a892631a844984a8f8d3e1a8c4ef4a85a5ba57a2536c4890582122a530cf711ef60fec7c84a3582620b1a50dc24b2c51273e0ab8e44934b093c9aa4973ae8e22e2015ca1b0a1a00ac4b99143139e28d44d28a9e946b273c286802b12e6450c53e8a35135a00bc00e962d152615bc53049a58a1a00ac4b99143139e29f451a802f003a2694530c14b14c1273e53685150a1e25cc28689ce90635af44184a6180560ea41d7909120e22906269922a946b14344b9802b2a7e3ffc286802b2a7e28d4286850f0a2210945254a358a1a00aca9f8a7d0a2a273e2128a44934f1a7cbce4973805614347fa8973151654fc4b989a70c0617f42fa860712ea00ac01783a9003a0ebc5388145026642448388945899e41b2015ca1b139e00ac7ef8945146a273e4e7850d0849273e4a28a1b139e00aa4a2ca1b1fee00ae27a8a6100563fd45428a8a805700ac5478a4115161674804402b94c200ac7fa8a8a8057269c1bc878b0c0617f42fa860714c225d412489450ac200ac00e8a7102665afc543859101bd40264a2850d00560074a1980de9fff10947ff500584a607fc4dec229033d25164a289bc9fff29c4b9f8a469feb170c30385f50c0617f44e78a710a3a25d24decfff0a1a26f4c9e8a8a937b27ec53e89cf2e7e292c017801d0e9626f453285a30296625a7a5c78b27bd25167a5850f1ffe15844a24a35946a292a7efc5150a1e29127c6c78f0d6128d6b9f8a7c94531a844ed49bd87520eac1d789bd1f1a28a42338fdf1fe926f61d583af137a28d4230901b09da40127ffcf4b1fef5f0c4b94fdf89da3fba514c3a907560eb41d78a289f1b11b422f8f8c937b0ea41d583af245e13b490a4973937a3f7c4b3851112e53f7e2898519148926f628689bc9f1b0eac1d683af1ffe13b48044f4b8a1a64f45364a858a1a50cc4fd4a6d94e2143430385f50c0617f453089750a3e26f45234a6194825f0c5454a4194e2143430385f50c0617f428e851b12ea291c212c09f084928e6c6681a305221bfa4e7c9cf14fa145c4b949cf8a1e144c4be494594fa1454522850d09ea09445409345117a4a741d483ab139e251435080e72a96590a51ac3ab075a0ebc92e84ed247d28b626984df23c528a690c84ed2415289e07084a6943f032c6ce49bd87520eac4de4a1b8a1a64f2509c6a114d9279e0d694f4937b198c211499b848606b40ed498f8e0e1e2c39b49658dce0cba15ac5a105260ad247ac1bb06b921368f783fb24090ad615a896507520eacb6244bd8b6e16d425e47a98c2e57d215ac84d11ea263c3d4926d14060ad42b2857714e90ad650182b52a7e2a7c2b88a92856b280ca198385152615ac15a47a9931e23d40fc884d21fe181c1d483ad0f520c24837908108be580c84d47a9931e23d40fe8561109a0ea43d491e4931f21341d483ad244523d6426860707520eb44de898f2c06498447a921b08ce3fda4c7d25f131e486c2328ff6909b21344f38a13143629944cd8607005e17d400e8a5d02961b5c09d857b0e9e425a50dca131336181c01785f5075200741d683af14ba052c36b813b32961d3c84b906f211e4ba48404a13870a27ee30385f50dad279e30385f50dae21341d483ad0e9a1d3c15e8490909b43fc1d489e723ca3a9c42688db13f60eb48fa83a923ca181c2fa86d70e4e54f434c920693f70ea48f28ea7109a236c30385f50dae0ebc90083ad23ea0ea48f287272a7a))))) (q (q (q (ReplayFast.packedGroup 6 0x2484497894112a224b449c869f0d12503a497c92f133a26cc4c5868912af09344d3492f81960904497869f01d262e4af88a3c925f29bc0ee8a1c8a9b0d9c2a68381130624bc065824112ae29bc53496071439260e4a08951128e4fdc496454d930625044a3892d127224dc2b984250a9a4f824c1c92f019609044ab8a69143a28042b9878f2f05255e34f80e93172040c515947b0f8d24be4ce89a913161a7c0748431049a39549f049218bee006c2c992e111f924661b697da9127224c47f45ed84d609a41c09386847b08f4170c6090bee1b5a13dc575131d08f64dd89dd047a09ec4c1824305c20e043a78749137217b44eb98c910861f9449089cc9123198c14c45ed93761e3c2eb850d2fbe255c5d785ed02ae270429489d08bdb26ec19e85ed011224ba3b1c57f28810b8613d89dd125e260c1358269270e26e40d589bb048622443c782652fb6210c3f282e1138e5ce40658fb11f960c040eb42e1937622443c797db10861f3c3f2826b04d24e1c4dc81ab04861c9c48c826708b61a64c5180c52f06075c2b087632906255ca0389b52aa2040407180e5000e26dc01b826b04ca09a407180e505c244c418090aa85c309ac132825b0cd20a7c4e2880f11ae1e9cc4782e10c2a42d213dc9dd070a09ec405c69901ba628a13dc9bb125e22443c797db10861f3c135950713720e1448c826504b6099c13489c71362628c06295510202038c0728007136e1a1c34189c50fe609bc85290ab216a0a7c407880b0f4e4adc13d49c584d6096c133826925ae4aa43cc829f222a44c413dc2e104f526de132826704d2448c870827d227926c64e38891070a1d2c1608207274e6412448c9bb04d609a41b3938706d226e211ec9dd137609ac134821f300a26e444889d706d208f44dd89b11306094c4ab892f067a4c1c28e89cc936309ac134821f300a26e44dd878f035624bc9ec8ff10ad263244e389d310861c5c9fa96cb10fa506c4e4489184d609a410f9805137208844dd89dd04ce095c12a895713060dacc64883f10461d8c19e8e3b065a26d23b1c13313991cf6c5b832289eb071c27a473ba38a1cec26884d320a51cee8e6905709be469227dc24b0a3a173224dc73d0eaa1cea1e7c3cf10ea224424d876309f526b67ff9530930313f49fc497d848e4fbc07f49798a2e273a4bac6f50df21e0a4b8c1f9016e50524b3d3f90de31bc4a03495989c213648e743838706080a4a7c6310c22194a406c0451019252e3718648821f0114087880d901a0eea48dc78b1bea0e5a477d71f123623bc1fc8f76927b037ca0a80492a8d24d61bb8c1492631604485492b855a0d9248dcf6d11df1004203920c91cf19a401d890e8c0f15bc2c3857b1b35180e7f391fb03a2418a2fac2450486090458244f584d609a43918364884b090c1208938875f157c2ac87170b5d0eb600e823101ea03dc0d1820f033d0eae1bb837518510ea63c79644873f186434d42b5856a3d7c20191e8856b0ff41fd8f6881c3381cbbf402f81124f7a015c2490fba3912012c5391279007600e802b056a03841d483ab0df65aea00ec02b056a00bc00e842509ea0e7c1d6853b029217d401283af14e100962fa801d00560ad421284f5073e0eb429d802f029214d40ab802514fa0ebe09c80e120a900962fa802b09ea158401283af27425a622fac02b056a109427a839f075a14ec29a802507520eac4be8663084e01fc30143af80560ad421284f5073e0eb407083a90756547c3319498875b181c01783af075a5094179853f0ac20094070802b148e65142fa8a4b2d3222ec41396fd29aa27a22fac6070bea652c36b439f884a00ac15a802f003a0ebc1cf85350a72291c5248a450292239c4b3439f884a00ac15a802f003a0ebc1cf8a8b1526292c29d8a7d029225f4473c1390bfb12c4842439f884a00ac15a802507520eac2fe853b0cc6109c03f839f0c0725c449545fd948e292452284b101c20ebc8e144f5884a17f427a442580560ad401280e107560ebca91852f325e15244f48a451496259c0aa878d084917f6b1689fa89eb00ac15a8607005e17d430185fd003a239c47785350a76052427a8a8b14e225d454385630272422227ac01d005e00ac15a853b029214d407084f514fa29d452e91c689eb0094070802b123612c454989790f1a13d248dc3a9075e488493384e1210923be1d78a471492290c52284b10ad6499a473c3ad075229b2472c78f292513d60ab84258272286a1cfc0250f1a0384015943d290a04e44f641458806467a012c39f02de009400e8145014223944a7808908490e7e27a8a13130214e41cf8a9c91cb293c0a2c02b056a14d454e853b327e0514070802b075a27dc5468a811302056c27a87911da63d9c2bc856313622a8c9fe8a96884b03847ab439f81c200ac9564145884a26041d583af2a462a340ab84f504921b9c070802b004a00744a7814500fe02840c48ff70fb65fd454e4145884a26041d583af2a462a340ab84f501c20ea40a28a9d0f2250fc8058a4e828b10944c08a1307560ebca9180e1005e0ea400e8535149e2a041cf80892f5e3d4cc9a84d9028a41522d0cf5507f63d72256c3fd081246d2212c4ad084a027c5274425895a63341d583af2a46038401583a9084a168414891d68b4303841d483ab075e5ebc8d891a50df60fec8e84425a72a) (ReplayFast.packedGroup 6 0x90cb7840eb8926166422c406791420c6c0338939127e250c4a489b72881019e03380eb05c20b3418d8a672802228454d94410aee29fa166c24d11420b32033c31b146e019c127895a863703ac40582e080cf08f4350826504d2285c03382c90cfe250c51889b3277d019e50b823d01ce0b8406282c102061f1c416831b0d0e0d1c03385b30b6a28c448a8a2a868f257445080eb05c209ac9818a2b0b3624548b489b31461019e11e86a126521eb49a5882d123e039c4ae88a1071e0d141a387ab00ce1adc46489430f1a28c218dc23d0d42039c08187c726521eb49a5895d11420e3c1358ead22da0d143d5831b0691269e22d8207040a47049d388fc930b4ca43d648a191420da44aec8a104d609a41709387047a24dc505824d0d4227ccbbf833713c1228651b82e1127203ac4ae9433146222844c28a230a36283c4c3c09f138126164e28a3092bb24e428688a112b7250c51848a1849e08f435080e704ca09a4a9693c5117a19fc94e88a10591250e075940105c10a7635083a881d703ac4968943047a26bc350898b049a0a724a1c26b04d20b849c380eb130e0da44c54917805a006c0a542cb8276250a075c0eb059609ac01682650036250c0a5813b208240a417c974e859703ac135826905c24e1c4d340eb84d6099c4b280ea853b27cc9f040eb922e0b2c170826b04d24e1c016801b01d619fc14e8a0b13ea29fc0a582d90276410214ed411047903ae48b80eb05c224544ad829d1529256e48b82cb04820b3616693e0853b256c0d582410b6a0a744fa94c514fd256e17080eb122a09ac1349387141628142da81ad053924563ca9462859b27dc11e429d84820b2c11e93e110860b34073838f043a261414e42cd81d60b841328269004a273214ec23d0d42090416593e110764ca43d680e705a621143c7826b04d20b849c38727071e099412d895d12b6245414e89e304f20c743b290b522da0b343868a42930b03ac13482e104ca05540ab89ef0a560b24c769738922f0b2c120823d01ce0b84075879504d609a49c38a13146e245c16097390b3a1d4c38b8a2b0b6a275c4f2802512c2288c2b7940c922f0904170823d04ca09a4164867f0d32285cc6580cb0eb627ec1a4c9d713c90b3611e826504d2116cc65973913a10b2e135826905c24e1c1b7837513f103ae165898b01d609ac13482e1270e0dbc4fc42cb81d609ac13482e1270e0b2c1b4898685970dd4075c9d7141203ac4c289e50f220b8411e826504d21d8c4f5869905920314a0b893281d7282451489cf04d609a41709387059a261c1a489f9047a03ac165879104d609a4170938704ca1d8c4ff869905920314a09893681d709ac13482e1270e08f49ee87630632210c4ff821501ce03bc07587e514050d26135826905c24e1c11e86a114150b361358267059a0b6488b4319a7ba4cac16a42cd939e08f414e8a09145216cc1708727071e09ac132825b059a0b2c13c8a27216a26ec3c893dd10760c6450081ab0692116c34c8917119245b436e8a438c2a4bba18cd3dd108609ac11e8a290b660e3c10e8319229d26ee51485b3146e1e344dd4a27847a0b2c16685b3071e0d14513831c94530944122898a944f1e443c68a36941326ac504823d1462252454d80e72aa12826170826504d20314164869914c6032c4a44a0184d609a41709387140227fc0d58996940309ac13482e1270e284c3c882151412504ca2080cb08de2802509c9f90356262a504ca09035624b2504c26b04d20b849c389369407099c13290a504d6445c170872704b609a422d86990592448c06286690c2a075c489868d021a010c46d87a09403094411e89af13fb1a84bce49fb847a039c1c7826b04ce3f047e5831b0fd9273e4fd89cf146226ac11e894915364d2c99598c8939f27ec11e826504d227f449c898b146e039c120878d2696206c99487cf11c6040c4e7955893fb08f4132826904a227f449689af01ce1a849a5881b26521f3c4718103139e5dea4fec2e1047a09ac133826906d606ac88a913127ba20ec994882d06a21d7c38882d301ce251c3b19133127e0c5c34c85971266520c19749fb84d609a41709387047a261c50389f9048a24dc0738a0b0d424d2c40d89f3117e1f3c9ee93a903aa040a409c6a10f1a4d2c40986ae93ef1a844f949e193ae27824f9c84111d2210c3e7823d04ca09a4bbd89cf28b927b6c9b8a2293d31c0438387092ded278e41d932910860e3c073824d0f5a0c7c10e49df8f165f6ca01892c93bb09542cf89da8d6f0d3c35b835093b71e5c2ec49d784d6099c4b249d38082560a4e8c67f0591273e33f80c505911ade14e86b6939b5ce416449cb82c660524e2c9c512c1272681c82fb2185271e3258298938b147451149c184ca099c44849bb871a09ac133826922c644ec8908345063b0d1c18d831d261126e61b39412936f15dc4a149b58af2250a4d9c577144526c685d90cb05f640ba4d4d4410af629fa4d3c939126e0dac4964983a88215e453f494d93062a444a689aa9307260c4d485631341260e2b4857b14e525362b78a7881c309343c780e0925f0934bbf4921883a0a623acc5352a7d1816132826905920d9c302802908aa24bc4a68a6b146e26bc074824d0196040ca0987c70eb21e2c43a8aa1093224842188a94925f099413482c906ce181401484550a9a)) (q (ReplayFast.packedGroup 6 0x100421284f10a1e08740e6858f11564b8c21e959b1025109607386a1084a238c994934b05aa566c96992fc884b1a84aac86b1087a4b4caba4397927209fc4a88941019e08f44c186a100ce0d9ca2093dd04a25e74421883b108221f499488e928ea51c44fb84630c1a2a5449685690693566c97192be84ff033c033836704fe24e44da944084ff033c4c1827f049e1e3411e834928c2039c35086af11da1f3c082803511c64ca443e806706ce4ec49e28a81135228721a4ca1d047a039c1a4858115261a84a7988b726520b54031882d049e1e3445f86850b66019c1b3838f25f20e8c4f488cb13be06ac35b4349847a1a841278a8101ce1e3450e834927da08f407386a1049e2a041a4881b05aa4d2c34086850f1a16cc212887f0fa204140818063123e0e5a212c23d01ce1a841278a810692206c16a934b0d021a143c685b3071e096c9ea8d43074a02bc034842508060e5ca978d9d0f8e159c39488c90fde1b7436d8656884b08f440d934b27aa350c07386a105aa18c4342824f15021e3470a8a9307fe159cacd92cb10cd0e5e419806706ce08f41c7825b006a578cac187090f7a232cc0d86b686931a0412788bf0f9e21f4a9a8105020600d49ea80a925690b3634286a1049e2a040738843107622fc3e793292a5a0414081934b05aa00d420580a70c62511213fc23d13061a84067824f1502039c3c685b300ce0d9c1c794272fca5544a20977727ba0c643428729108620ec42088c90f9e4ca44748635114e4d2c4fb80350816029ca2240cf85c2033c03382cd04fe0e144ce42cd80ce0e144d5427f847a09fc0738983019e1a840338367152a262c3c797e52aa25f6c33f80c5108621f49ea842f08ce265c165c59d091d09fe067898300ce24b44a0894904fe0e144a8427f92721e1c11e86a104fe210c420887d11d251d4bbd842f0cfe1a2449f859f01ba123a13fc06706ce09ac13383972a320cdc49393851265033e11e89830d420b3413f8941126e033c4a88787035608f407985b900ce0d9c1358267084a24e41cd88431076549c9949555029e0b5436c831f066a24ca067c1ab1226072411e86a100ce0d9c135826504b61c9c2128939122e4f3c3c7941107360b2c306884310761f9443e932903ae5b9ca3a942928e219ac31780cf25de00fc16f902484ff08f407389830d42019c1b3826b004609942ff83490e4e13d49e7878f2fca5544bed860d0196210c41d87cf2652229c9a582d500c619a4c47863111ae237c46c92d725521ff4468900d04fe5ee432983f708060fc416c90b889eb019c15e82bf0692090416681c9005a008c014801b1462284c27a860512dd13d650e89833262167411e80e70d420e3c2fb801b258600944eb849112c2279421781551d5d0d2616681c9070e019a166c98300ce0d9c1a484f50bda26bc51e878f2fb6210c3f282cd150513d6033838112a10d264c1878709ea0d040e4823d0d42019c1b3838f084a15344078941128e24e42dc80f3035a1c1c2ba94530736522c3428843107620e443e932911924ed4a1494710c660d22407c78709ea019c1b3880f0ac215d45158a6914be50e4bed480f8f0e13d41a0806706ce203c51589e9035a27b21a4c6b50691203e11e80e70f0e1a84033836704b65f94aa897db0d02031c064884310761f943e7887d2652508c453934b05aa018c806880f0f4e0e8c6a1892293bf27e427a85ed1456516c51e49af89ea17b454c49a9a8ea50a4a388e930802566c43788670f76215cae7851725f9260e4ef89a9135e28dc54d8a951542019c1b38982952b0e1403349a993be2a6c0338367135228da4efcead1d7a2a844d7806706ce0e1c51b84f50f16277c54a883d0e0e15d447087369d7b5cbc3ca85bb00ce1d3c3a185d90ba608944ba4ead80ce0e141704ea9846a08e403e4e55941e0672262c71b098a3b82728c61b0dad01e603c8ea88cbf197c32c860a9beb1e349f24dd981964c621c1c1bb070530a6129937d03fd2a8ebb794e2953f03dc01841898436062254ec5bd25612a5e3a786c52d1e4da2549c24f26c52a363c3868929e12a2e09c833d0a26055cb4e8394950f143cbbb4a818afa648a53ec385040d200602b95688caf20043d746558cae177432a49938c7e5f62449c8931325007600e98fa94eb0074c844a73803a5d22107c01d041d29c600e98a494df0074c1a4a6d803a616a0e0c01d038129ae00e989894cf0074a4a4a65803a5fca531c01d2855297600e98128da300743684a55803a487a527c01d292d292e00e8dd89493007475e4a47803a513a522c01d2955290e00e900e945300749a041a5803a0692104c01d0411289e00e931e942f007494d4a0f803a4a620b5c01d02d500c600e80308c170074305420b86f2082ca28849a94171474b05473d907e20ec413882d0e7928264b0898b0266288a502c02d00360522501c5790e6d280612497a681d703ac24643b780820eda4fdc24d073924663c5891884f70de413d47398f161ce24fbc6a11f1927ce12598ae93c7392cc5f49e180f663724e7c461309927361289306938b14bcbfc46cd8f225d322a8c6cd0aa127061289890937702dcafb49b78a565ba24d9c477308925763c897bc92b71e2c7f14943848a4e2a450c5752d7d202e11f96b08d0f15f4950434984c24d321a3c5852f3d0c6e1b4975e859b) (q (ReplayFast.packedGroup 6 0x112c70682c31dd608d4161822708961a3c0ce86af0db305e46e046af8a8a028cb2a468faabe0b0c6e8444b85861db43bd844b2abe1bfa225c2c3046a089c0d180a3028d0b0eab386d9081e106c05682751d521dfc3bd86490a860f049b786af0b7616f4051894d0ac21dd43b686d30a7600740a3868f0ea6112c24782c30531112e3bd8235066608bc2258031024e0e0417746d9aace188c11a85bb0b7e089c961853d00ae066a2a2ce13099e151437d8eea8a8b1b6470984cf09ae39942a28eea8db3560470946af81461b64357966e8db316ec2de86070db2158c2b68c368db316f42dd8607186615e461746af814616ec2de86af2c663092357c5bb0b7a36d231ac0610f39151605686232aca57b2051c0a30a861584113822f01ba0802051c635070a592c31a81f702521abc385856d0db215146f780a31d1e16ec69982350ef60cdc665828f06651c2e36c86af0a86158411a85bb044e08bc3bd85bd01ba539c1008d2d0e160cdc3f68cc68e17592c38584cf1d1d1c2e0948239046a089c1178ddd1d221bec05140cf8492033a36cc6af0c6a16f42bc85630e161b641c28d2e8e1716fc2de83851b291b66357863506ce2a1a357c63506ce150c2b085bb0b7e089c2de86af1b0e35fca73838519e234746c58251104a32f42dd85bd1b0e17046bb82350ef60ccc13a8c8701e61a8c18c46af8c6a0d9c2a18561046a16ec2df8227045e1dec36c870b0fa2361406e94e7040233dc691871104a21e443578cc30fdb5a2419847d1870a18d2385c3851b1d1b6631a83670a8615842dd82270ace539c6798d1f1d1a17042dd8d79046a1dec19b8cbf06620ccc16b827519124c0c40a8e928c6b150c2b08227045e63022fbc8bd253a1faa2a2c5bb0b7e16f46cc8d9b0962363a2a1c5610eea1db42de85c10db215143a9963f0a864dbc31a85f68db3150c1c285448d5f1b7c19b82d9243a0e6231ac227045e5654b3a82008a8b15142dd85bd0c0b163c3028d6c8c674cdc5c7851d1ac118166b9856d1ac917de76c8ee525d23ae22c7c58f0af2158c6b745ed82ae286a2c7cd690ace358a2a6c54109ae358a2a1c5450b7a150c2a5c54b0af65e122a5cc0f0ac6302a2a2c5451db2117475c854b0a8a3b6423295951bd91516b2085448a97151477e84631db115162de85c12662597c2a28ec708de37822a2c46908d637e22a1c5bb0b7a150c6128c110ad630ba2a1c5bb0b7a3b741a38d6489eb161c39b44f181ba081a277c51b0a3e2e4a25ac68912b510d608c8807319a0522219ca852ae90b3642088e90f0e1a84a139559059a1ac21e3c3f31ce50c7e2be944085c31e1c3449558839b1ef4ac140cf82ae36e2014c3371c75008e03382bf019e17dc00d89d7039a008c01482e10e9e4b0c15e83850bda1244220894d063e28c44d58a07152225244f88a79049a531218fc06706ce0c7c3c694411446284c4c5813b12850d2684b909120e10c7e033836714fe293428d9777146d09fe3c686b08053008c4eb86090bee006c1e386d700ce0afc304802d0bee006c3a795c3057a0d24484831e804718242fb86d704fe10d44c38663039a275c0338367070a17b4011802914461d8c4d0402980ce0d9c2bb8433288228244f289610a3a58da011c02d004600a400d899712d629644b7939113fd09fe13f8987039a019c15f80cf0c1209ac01682650bee006c36b8149057a0e142478441129a460c8808301211110d64c381cd13ae18242fb89f10dae25ec135802d0036052453c8139208e0b642f68a06886708f41328267053201fc219833913ea24cc1cb89f0886708f4493897f12f60e5e0738a92869309ac132915521960c0482a41cd839a1e5c13f85d2863f00b40118029003627ac19b896e84ff019c30485f711f50736011826504ce006c29a85390df6028414c40cf80ce0d9c11e89830d42033c13f839701ce096c0e697e52aa25104bbb93dd063211bc421883b10821f3c99488e9114e4d2c4fb86690c1a18c4205854d0d19096e12780e70f1a16cc350887f10ea20743e888b711c64d2c16a8105020654b42e595590d62018c01a846f0cd21834205868d11ae237496b92a90f721f0cabf9613011e560c0d598ba839b260c13f8397143a033c127823d0f1a16cc35093d51a860734a3b825b277e4f142a1854509e1096e11e84f5086610d41d280e704b60c7c9d48a931b3a16c445b803500ca1834317889f0d1a4bbc46b870b303612d42a5431f847a13d412785690a86151418f952f06924a7445e969a863f0e94127823d01ce1e342d986a100ce0d9c1c7831f315a5a6c70a860d116e00d40329329105a2324af186b705a90c7e1e6878d0b6608f4350838f04d6099c286858f0d624b9c47688e30db213bca939329029e0c7c16a458f8c1a18bc1ff928f0a9b4b2c46c44f5886a093c073878d0d424d2ca17881b265222fc3e788e30b96638c08295590d6200d430695e489e314341e6823d0d420e3c13582672b5e1abca4488ed0db213bca93814f063f0c7c19a850913dd0d26127823d01ce1e342d986a1071e54bc3f687c7292213c499488c905aa0c7c32b41cd872e260c13f8a1d27aa033c11e878d0d42073440d88ed26965564358860d0692118c2338d9c884b15fc50f41cd847a287412780e70f9e040c082878d117e172ca9685b3071e4f546a180a908ca) (ReplayFast.packedGroup 6 0x39a6299853b2e29399602788ca9867158c6194e53aace1bfa723d24924520fec93b4e3d8a2e34e271cca0f006200240cf4e37a33a3f54236918c92f70e4c0b6897b25bd389e69e8d4117f61604712cd3d288233ea3cfc79f0f5d38861238ad09c3b1bac1984da78dd650726d2cda71b491c8602b97e889874e4c26195148cbf1c8438e865e9c3304e409d8b269b530d9438e8da89c2f1c743908a709c231dc47084e15946e574a709c5812ea5384633e86ea8e471c8cb324e0f8dc60a12706d2df27f1381636493649c0711142544e01ad4e641c5d24dfdb1ca4b126fdc07907e537e601380f89bdf57141784ded8ee20d5c1984de18c6635926e9cdd31e3610248014cc3a1aa330c82f4ddd8f26235a6e9cfef1ff6100c78845458a8a2de26e8c66f0e3a182a376d4790dda182a6e3cdc721c60ffc8774dc7880a0fe487b47118e222dcc68d85171a3d1c46388851d0a26349a6e0c24b295136e62b68d2c9b6b340c0448b789a5f158c2bc8d2e9b63092c5564da98e42182a6d3cf9b1e0e05ec78b4da59f363c326cad729210536167ce8fad08be3e826b9c1f50ba209626b7cd21174a0cec6604d4f92820fc267fccff20e63cac1fe907c99ff33fc20483fb1e4933fe791840320cd1bae37786eb0c15332e53681c10ab919de33b8774998f5b844f94cc386024572607d0011fe60fec80b4aa9a21a43ac1fd90f495433cd4886840921d529e649c81268b7b16f46814a6994f205fc5344a9b817203e254cc25303fd2a5654a91e907fe477254ac3f9080a47c2548d1e123fa0fec8f64a879f2a57ac7ba83fb1efd2a1679e8a8520123cfa542c3fb07fa3d0a541cd472e3a2ffa51cc18f032a08ea15ac2b51472477253fd79b1fc129e6790817b1ec929a60bb906494bf3d448289196875f0ebc2d3454da3be479c830854d23c5293613a8e4b0476285c4784a458456088c1014a4383e607a411d4a3da602169251cd1f108123d82175c2eb0c1528de0c88199047528c6533823a945704640184a298c46642a511ca23027204ec5524a23956a04c45664a1facce0bbc0b28f90943b283c9754a1b8382156a509ca6d0aad28263638a70940f13b42a092e3110210f400884b88a0b05ac2824359817e02ec40e435586aa0d6416449ff8d960bc24fcc67708b127d633492b893e3471c8c98731239527be88291010e6243624f6ca6d0ab927ae4f5830705f2411a4f5d055060245524f4d08721fe2796180918093bf070c0df803093af3d941fe91ee9317013c0c681931226262c06f81e30fa126d605f84568c331864c7449afa48e5b124d4c52125592686111942c933b0e4c0b0823a932f1b9c29d86633205264e29c879704ae1b9c0b08a389317008c489804f148e037a4c3c25702c65d5a4c1c617234101de03b8073047525fe21597e692f70d6411d4975804e05224b7c8cb12d7078c11d49618a0e4d5c0b3814892b70cdc42349518cc658ba4a6c0bd0475252622a84530cee156a4a3c6e50a5e1bfa051c0a3128e05fc0bc9026928f3cb40bd8f1e81475e2c79a4079814601e24a0c0a3132524fe05189749273028cc064937814657fa499c0a32d9d19b6051866c925b028c87d492b81464e7a493c0a33065248e0519278923f028cc0549178146391a489c0a32e051b2605186c88d83028c36048fb81465fb2478c0a3227d235e05198109197028c9c4481d81464b4231dc0a30c751b2e05186ca902b028ca8648138146545a407c0a314891fb605194728fa3028c98a4645814619123c1c0a314851dfe0518a288ef7028c9584009814600223bac0a30f0508ee051823a8edb094c767819e8e232de42878b748e17028c0f195fe8db3028c03c83f08d571b1cb0b468f835a645a2e0cd4f0b7f143c28e8b828b7b33fc28b8b6c8b77120c953435388da5df211ac4d1080e643a117c4d1321d028e0518e8c83fb0054a6340ad95520cdc55640a383fa0a5405681fd1cca0bec182827501460adc73640a381463bc43bd823506661dd411786c7300e0bbc3a795be844f012c04f8e5c83fb07f405686fb0ef608d4113833303fa0a3c056422783fa02b49b782350b7e089c2e086ab033e0d4c9cb82910b7a38447078e051b4a13b40bf85ba8b7b07f405686ab06a60a441138235033e4dbc2df83071c7238dc6d48da70db213b42ddc4010cc62e0a1a9cdfd060e385a0fec77b046a09d4199870b0d1e028c778874f26de16ec2de85a91c1a07240fe830705f6374c71b8e1d007a1b1c36b960105de188c71e83531c4e386426c88f08e171dec11a827506661aaa357c04b02951aae0518ef1100e52ec7348e1d05ee3892347c68f0d5638041818e028d570c1c1848e808d1f38843558dfa8a8b0ce465545438096050a225c92b070d0ef627692fc84735cdc60340f18c1e01141de40a3847202b413a877b046a0ccc22580f10a8a16ec2de80a3066e5ea2225c545014616ec2de82c397a632f42b48cbe81e308e42258ef701e20b0c2a2854308b616ec2df8e830c1e1a3c29e83f71ce11a3e1618e83047202b477b85450a86116c0b7868f1b621024aa1468f82de08e477b82c31d06183c9b78e8f0896151472981971d0a38341fd810f03a6074474082bd1bb9112e6e88239814608e411a8227045e0a5c37d81a30d5e051c2258e911b8e05dc708444b8db238040bf8da48587)))) (q (q (ReplayFast.packedGroup 6 0x3faea8996312f953f967f58fe523d611bc8f34f8d8b5e24225bac241157516f62de8f8d0a4214545ba4b5d866e2d725c5cb8b28522d1a965c0d901a6298a7efc91301bd1b2636484c69eab0a9430549d79eaa3f7c7a945c193ae47922d5c7230b5503b62e080ec85d70bac8d152bfa31a5df486247259eae05e482a46798cf21c92768d2871da1247ec87918c838b058c376891f0ef20714bdb4f6b88163daa95dc57b27b1499e92284ed24cd4ae61349246a56f089411981a2a56b088c9d952b18c7a37ea955c7750c761aa2954c6eb06653b46b4683ed1da2190c19950f58dca0fca79acf35080643d2953d4650c154a86c2c848ca5371bac19752998c1e184c8ed528f8cea19e43bd527980ae1872930c7232a41497e2888ba2a4bb5ff49908d42a48f1bdc3799246a4b71b0c3a08e509eab101c1fc8f54a48f1dfc3608e50a47f1a849e2523d82420d8a917d631262138f617892ff31fd25164a28e3c9d033a048d15223984a347c1b58cf29867181c2bc8c32a1235dac68a4ced86d20ddc6764d97a45e341c1bd8be89483488c6a3494587ee365a1a4d091069213744a24349a12229041a45239870e48ac2d452339a8233ec1bc8bfaa45f0ddc1ba8c069a03341c68185671a0148ae39182ad30d5488e7698cfca4431014881521f99b20dc4699465789da195a90ed1630602418a907d0fd09b240ba7fdcffb22bb483c8ae439f8cda0e7a90dccf32816361a1a3c34718494866297933e912732ac6968d271126336290ac52f0125378609d8139166118ce3198de0a1c71a448714935926a34541bd8bea926b0dd449a46338c6635ac2898b929ff348547fc81d31f3948560ea81cf20e1483e23597a0a41b0f74221860aa10308a484041f583ea07ac11d520b8382157a902c06703ee615a8fac6e53102640c51451d794da156a708c7791c213c1608e8f04801300240a451318efa1dbc37f4dc78c8a0692067c139019d2aa66e38aa8a0d31e5cc584fb59f6a0c1c6c2505da262475a6cad05d21a60c048ad4d859b0a3654233846d20d12eb65d69238a3e31844a3751ef8cee11424fcc7410e2e27e424851e9a8321804c674e6da4de1b1c090811d1cda0bba8f1c67708ad450ebaa9142a3bf439cc508fb6a3b33e4417851d1970204c45ff51cd803a16a285cd0b91d4d470636b91bb91e61b0233bc6730ced46d626098f081db03b45c051b193f23b0446b51a188ea4aca264c54f099145767f98465242d2446488894ea29f631cc324e3d9c7a34f28a2c6d50efd450e09888a0a27f0e4c373866ca27b17bcaeb491fa7ce247a89dcbed28ea2ef274ccddb08da3a62898d13123560fe48da513187fe10148cf50c3808e430a891c57f180d44563af9454a1f712ac43650e5a3f640540e79088a1c71a54790501da03a073c84b4f7f8b36081a6fbd2df31c2548a6cbce3d1efe2e4a277c4ef1bee14846b24bad9b2e2eb45d94d978a26365a867c57b0af2301a741c0411d05430e01f80431f3942e697883d4999b0de46664f218f263c82855cc251842145c59a509b844a07fa847ca4b095542163b887730c91420e30098bca10308840ff45ed8a2e17b283dc5872d9113d61bd84f4821f13640874a038f12280a505c24b14150eb611183ac8e271c4cc90504184924102493c0b1124d29ae0338a6a951b1854c4745718ae22a3278dc6cf1e3541be0299670a0db011ca94497188fa25c2830c54f08ea17c422b80270be6133282fc09d012e415e01180308c8b09d43225053abba024a27cc56309f141460dd9822a0831a849a74927803e249a814c2613035409e1b893b8a037094c9a94a4f84d6293a807d33324e10baec8091ca837f06fc175500b84a64e0c50e4fef835653d27f1cfe306ee3fba2dfc51b0b7d40266998d110b06347a801c3312cf2285a7ffc067148e2a6270ece1d04ce0cb27fdd255202a11849124ff196da04c45f44f4396de33ec7a18bea9fdf0dec5fa4fe3986e0dd469943ab8756348c1bd8bee94c759e45314fdf8802467a7e0c2d903561cf27d8d1cb234611a48e345458a8a3e8619e833716bd2d5619b8b549f370cdc19e8b5685d7019c17583629e0b048411d4df789de2e326f8cdf108d211ac6fb4df19e0a11b46f84be397c60dd41b78cd897c72fd41b48be29cfb39f483290db0602459a7cacd8f19e60db468f4f8d96f214646934f7f8a3235aa656cb3b1806147c61242eb854a0bac1b0431b863632b27bdc36b19c53da62bc8d149ecf092c5b74f658a423d7628d8b72817b02f41544f59994e31746868cfb2d8234227a1c13119fd2fe62be857f17f13cfe2be85771a453cf67c39225081249ca71ece3d0a2a14845c74e3d9c7a2dfa795c6e532051bb637687749e43082439f87749e370d5c1774f17817e114a783c7730ea53bf68ff8fe708da478277bd1f923da0fe48f046459c961912778c9411bf5154e2a985a4951709245454eeb8f161cd4a28951899973d7c8c6817720c10f8e2018f3287c30f841f18cca9dcb07042ac4edd97e65ea276cc2290186285a763c363037e27fc1af4ebd882e252a75cc0272c493ab62c08bfe9d532e845d18567174d3a4668597771ac93a3e2a58d6d1aca15bc608454bb22a152a746c5730ad234f2742c4051de5247e48f980f0c150b9608982e49d0701147cb4e81af62471a736c3910475) (q (ReplayFast.packedGroup 6 0x47ec17e9100a2631e5c29a86fea08343748b482f923313ae61ee908e97e32fc41b78cd48cbb33e428e8b6a8467198c119913100465e5c871865c9b8f5e5c898802321c6453a263c28f051a10b2119c023098e08ca4f1d8650df21bd433644c78576107420d829905820ac426386990d2226ce39f87451b8d131e13a8e4b0836187cc63914f2c0226cc37c83c10d8e278c8dd83df247a5bea119d48b0466027c0a3809d0842105c146861f236a0b04158867f004614bc32e86990d221cfc00e86d312961a9c26381d31d723feca3d90408cbb0aec7f596008467008c8da861f05760b04331852f0df2522414c842728563ff411983dd227e19740d293e50d81522ea45828d058246d4103809d086a524615d9288a9170b048da928d0046522615d86630a5e1be437a8299084e50ac7fe83dd066244fc0d286c714e94916868977d2351452605380a922913e1e9228f87220251b49394d9b8aca15f46c5456b8aee15ac2c18d9aa36b0aecb018feb8d8e4a22385c22d0e15387e4368fea9c37386c70f43498a1a0d221efc0f707bd46ce06a950e9e2319ec78850538f2e46ca775c167236928ae1358a2a8d6f1d7435b431d87160c7250fc6c7143d130e2f984c28fc709043f14cc78a42331a504c26b141129361338a4c92df013c4b7470b843e1c2a6cfc52f20a513e628784f8986f0ddc7754c339b3e30cc61b4df582b237d2a42c2992b6210aa666cccd0be64daaa3dced9255151e606e96dca6ab08a41189354a47b1baca3051e78526479a701ce0307e908165338204a1cb0bc491e82ee83a7074c8725473822a142aa37c59f040d518e12a8a6aa8c33b64198545b82f605fc793545585e20bbc090935ea3cf0a5421349b5936a479cc545453ad0e4a4c0b0892c9ffb0a341478ffc8f0709d47258782a6431da4990465d8dd6182c525865d05060f74324491f923e4312a28c24f2d9937466e88362a89f032c5de544585e206fc177543f851e5a32a1ec055119550e61418332a8671974a17c283053150b6bbe91a2a857109cad88298a79b3c141764af78a6a3372569d3cd2eb22bdc1b58ad296931a7c3508b48a83b08dc3c084a89eab088c7aa541b863647eaa09c3dd0d4e1292061c1b901855036a8996ea9127224c68f540b8952129c35383f2a483292c2544de7a0c6134c8fb46038c0600f40218fb68c0740bc01f8fa283a7074c3014ccd9bce06f46664f839f0643f4920946d24d14fee2bc888a92c31ba44b04a9582361412426ca95109a47929fbc1ef03ca1f429fac0192d0939c63078e70a7df0e4417653ed8382157a701c031153e380a0ffc92303fd4f9e11185daa0832f445f58b31182641045e053e5893a122a2ebc5d70442024a7a3c3fb1e8d3b2e75a8ecb1b794ec69d88206a63f41ac84584091e4d487603a80f883a7074c0ea8fa2a08f4c7c01845f7a43a0c2417e90468b8b17dc2e253bda77a2fec69b856f1a754ef69de8d450ae62ffa9dec56b0b0a30026fcd27f119637e40a553b988d65df29d9c2550b3e539a05ec255040a492c05e53b18292045c1024f1f8076011478f4fffac3e3ffc2d753a380b6293a9d0d38b03f94cce06980d90061152e9fc92c52b610d1e2a59333068d3db61b48c4e9d1f334c1b78bee999b4dac6f385fb13d9285e115822303fd0cd64ba8149142e046419a4be7ae322f9c202840b1ed92f9e91384071f1108e611c8e8f199a0d041b9823896d763e41b4837716d52f6617f902e86372f645f3831aa73f47f47b190d928da47b29c2d3850ee92a7e07a8a9ea7372fac1b78cce97b70da45ed4eb9a73658fa263c4c726ca3ae4b5053938c8a29ca9c8d3210a0d4e3e9a788f4a6a74d4c90b538b83e2079c11d538999f60ddc6a04975802e25d29c2c6450d514dbe57f8b1f06f22b329b1ceb5321e38ba9aac0c302d54d4e92b84091f014d3ea6f9293269b1b3ca895341984e2fbc5668957182d4cfe3ca9210a43f13f43644f7b8e2e6492747cf7b1a0d33debee8d2306d233da67cd21f06ee0da467c43478a960d1c74753379ad2342c1b68ce68ddb1da437653339d1e15ac2c28c2e9ed315dc7b45285837a15626dccdb91a6530de61b856d185d1bb63b887790dd92176092963125091ebe42e87aea4434884873532b80823eda990c7710ef21df437649b58ce226d2964c9410c1548ce22d98a90b4e3fea7bad6251ff5389e9198e269e2303041ad82a892674b24b0d41f383e607a4499480390063dd42378f109c370bdc1818e1aa6134c24614455f94da157a953ceb51b7a10247794f55845608dc77847ed8fda3d5495340b9817228e236cc07904761b6407a8030a63f283c03e53158dd6501a702c3911c0a5092984c0d901a6283c9b653078af63b4a4a6c0b912994a9e3f692a681b7036c06a8a0ea4d7046448b51b38dca5a2a8d3c6c712c916861f798f72d1512b6057827c828b051425685a09eb749ac26c908c93af275c7ad91b3234d3e86bbb8fa0a1eb1b8c87a4f9b9f362db419c8ca49ccf1d0c49f4e1f9c3e0bf473352eb87ba0f9c29e4fd9ac463f62973c089049e4d544f94cbb9a2a32ec19d8b96a5bb1e2cc3c49738f1225cc547467986b619e296dd86b0b494b468f091f308be47fa8f5d68d0a793dc62368f70a3670ff48d94f53ae825da45624145a35605147a94ed984623b628f3c0bb0475) (ReplayFast.packedGroup 6 0x419436a80670412640c3058b611efe0f743248287051a50ac7398f9a87bb15146d8850d079a4bacb4d88b710ea0f74484845185724a221eed8a7067a2e2a194c1f32b260e1483286d500ce0824c8186d30c161e4cbb68f7f0ea619142d1832925de0a641ee8f9b1ce64a9c4a043dda3ce0f744a084511c963ad47798dbd26262472977d40103e615145b0878d0ac214346d885c9116e4ca42d190651efe0e1414982c9053638cc98998a7067a4bbc9a58ab0865307e415c82af21ca52520f9c38500ce1b540f98741144e0a0c37381ffa5964a347c841f3ab261e4c37386d30daa4194bb68393070a019c3a987750b46292cbd681ff0c82521c194989b2cce00840f9828705910ca6194944901b2034c801544980ce51841648055210107fe373839325963e444b28229044208c4840843503fe51228ecd3db2695419634c8691070a0b0483298e7040d4196832823321374fd4a57506585820aec34c869131ce0e14ac982990562521c53e928d0d221a543a2873f2d121914ae68e1d05093dfe7bf823321353dfe7bf86232b7d3dfeaeb8623070a019c8328207210208b414492e10e8e1d041648017003257947bf95dd054a541c305864523b157761c2822d040e0b243a09721127d3dfe1c295d7045a081c3a3906505120b2431192e1002e019c50b98631c6657747bf801931fa013400a8741210257ac4a098f107e957aeac9842aabcb1b1c36095072e41577631184a914965c843639506abaf0e149d3805701ba168c7f695d72a0e123caee95bd059157769d385a3070a4624a41862300ae4b0cbb1959300ce577420782870c921dfaaeed3a70b4603741c2928d0c46015c96195dd04a6027c0d155dda74e168c06e8057070a4a34a4186232586200494b8507052625d4ae685a301ba123c1c2959300ce10acc7986d32419575e36394532cad502625284a90826103ca0455cf82061fac7d555938cc6564a0dbc13f036d571619e890aab8727041ce55938f26570c1c2861b00ce196c51387532b2607e414a82af051e521c50f89b0ab271e4cae183850c36019c32d8a270ea6168cac994050cca1c9c14a82c9251e38cc6f48ef91c5e4c4ca8655c3870a019c34894058da629c284dc699280908b6116909aab7f037406c92e0ab4b0abca9c55818e325a02aa5d659155929e6685836919cd1b263648a78aa8f3b44a91551f807e5694b4852e9ab0651fcc47492384ae261c491944a9e63567479850e98096067a818d0e909be40c2874d0e909a640aa8c8d191232a4664974918ca7cf547c9f353c1835a4f028a2c2751c96099c8a2553388621f1c43a93d4aa630a6c13a82cea7a322f410d93d09417055419c8a0aaa53055c28c94f6aa4f1584bf750598a2641629f3c52907b65fdc9f384aaaa4b03a495e83cf0f8d5486b9288430f9e21f4b238102aa3f0f6c3b587790a5259f2a8bcd591da63412277c4ef1a6d5456b3c832f0d8e182a955c6772555526e33482a09d930104764946a9d07430c74153c98a36409a98ed77313ed4bbe61e833b168d4a464fb93c927b93d9e7b38d1104922e4a7b3c2511ecd3b7e688833d1725379676f96091bc949f675a87a91c5d407e80f927c9d2b376c2358e94a3ab48a490b84632449473e2349942a3534a448d491cf09a24752783c76b1e0d48d6ab58f30a03f407cb639234a03f11ac234901ea4071654a99486d870e16b4a12886d0e4538ae04a8f1c84d300e471540b9828204fc134803114ce02e287bc1fb2a7d41962d18206a03b01ac07c4f7d880e3df2804c22b20110e361c6838919493df61fc8f7c9e6f090406581d88d972f643658f369e9f1af49774cb5996a549480e4cb5a0ca3fa40e89202898313042d64bf38bde17cc6f74b8397e6526a31fc63f26391b2e20090f68cf31b2c33c877496af32d45c1815b16ad3c2e78598d51e9d543e68a9027199d4b6ea8392daaa1b1854c615501b2061b5aa7ece510e821deaa7acd9726d22f6aa78c94107e54fbe20384051e6d2f6e9f7837517b5537ebca90e6a9ab018c7a852338b4e48cc48454c78df21bd433681a513c61a9c39f893e87db0fbc1f680152fc5531682a91a309b2470aa60d1e123fa3d8c48e9120a977188cc2c4dd180ce374279acf3505e1416e8d4895920b552c66ad97771a0d52ae13a8e4b2fa64df447854a98e2e5a82a4fcc032eee2fa2520ca831481526eb8d8bf4a9334c8428553efae6a2fa28c4c76f296143be5f3956b11dd42860b1819ea12346748c68fd506a6431279ac8f313fd26c64f589b09e2f155478b4e8d9c4a2fec7468d3a9e5f3cbc20590ee9e634fe414c4bd99e6a102c1ff8f308bef17dc85d8bd921b140f6888909f060246226d8c9c11b613eae4e08fab048e2c12804c231024e2a7a5bac23f16e933b667690909f5727046d88b788b9b1e242e64e139c265c3a7ccd0a108da3eaa7b4d03d08da3e6279fd0091e7e342c7b490089b63093c6d849ffa7de27fa964c66d2591050e0f28142a92f0dfcb444e419c822cb2a4ac9eb292a40ba8d2c4d72349525617d90baa91719b49c245ab8b560e1a119c2bf04654e4e3a2873f0d22187c6d393150d8e4e4aa44c22926d151ee3228284a8e7103c25353e5a38e468c26a91c2a47b0ce4657503189a240c232ec65d19ed46d609f8782a3070524ab49472a2d363ac979513fa306))) (q (ReplayFast.packedGroup 6 0x225427b977891cb342c69b8cb71ace2c444728b8c9e77556c3f54f358bde0f2424646c98e321b2233ed35b2f2e19f2786c40b31be4b94ad34f0382fe09a2776c52b01253b2e03295b52ae915f676585890afa300a765d1231ab5290eba195ab00d601b45214e85867a2dfa5aac22525e6013c0fc8b5531d5391e30f807b0c8e0fcc27f95b304ce1be4336860b0d8e27826e4c16b293132ee3b98ee11d81253e13195d491230cf455f478195360d72150d4831e0e1dfa11bc7710ef224fa112c2b90449000e46788d325ae1ee41508003011d089611294bb1d6a38bcb0287f511a2185c11b8781032e224477394bb1d6a392c74298df1de5224614b8781846e392c13a82990df64ada11bc22529763ad471796050ff6214472582750f0208dcc75889103f207f44a7829912e24bcc22d8ea71d9612a4b17494f809e533a448c2252976224475a82c11dda11a477c4891844a52ec75a8e2f1c9609d493e889105321bec77395c109b63722448c22529760a5c75a8e2f2c0a1fec4288ea70726013c15e82c101424fd48c48ea100e251e4b5d8cbb1c8e1cc477642259c9609d411286630ede0a62112c2250236224404f98eb20bd224672582751121089672582751122027c14b82248edf1dbc3be8e52844b0fdcc758e4b0eee1dbc1128eb51c5e4d8cbbe960508b61fd4a0a92f311a23b8406085d90ad6253c78147ff8ffe584a171c70d05c652f20c2c51f03092a6e1c8821f045606eca1e49ff85064c52496c05511e75a24b2b8073255d204e306890c8ecf40c488341bf86fe06fa05cc297034101ce12980b900e61d9c0cf480fa0620c1c17c904309a241223b3c25300460dfcc8d938301b2283a38ec47528110a8e58d944115fd03ae97680a92b0902e60a0813f00e606ec1c882530172036c075881d01620dfc7f640eb81d601cc904837f271d03ae1298391037601cc09f81410546036e011880f0da102e603981bb03f602e406d880706c1036e1c8877326b61c74a7e40b9828204fc03981bb0722094c01198cd2412267403b8a9f15360a449ad951280e706ec1c880230a7214cc06d80eb027e050451c8a9f0ece07ec96d8e1f099650942d28793290e02e403998cd1e691d9e01180eb027e06ec1c88a3902822a7c129837f24961e0cc66876710261dcc479929306c11d9e3b382af06c5204e1bf89ff055e23d2075c25300460dfcc8d938301b2283c49680eb203a2682075c02304a60dfc9c1991b01b2283c49685330376080c06d853925b6132c29d80eb102661c42d2481383761e4c2cd871930063c32075c77309422974b0e40db84a6008c0758f3b1026036cc8d4f3b81d63cea723c2971c8d3cee1bf94e481d714ec0dd839104a6008c0cb818f027e050451c8a9f1e7607e47aa80b9129a01cc15282b101d65f9c93c82989eab3cec0fc853b03760e4451c802306fe094c47a934f319a01dc52380bb29763b542464f3b84a6539a790c2d727293c367aa84a48287045c0a14ed9a9aa447275ed7971e4139f601f957d2f71392601f89109c67399cc5949b38ee63af49ad469b93661a6a5eed39b06ea0da45ee4e11818a0a6c16446ed935e57245f345038dda140a5c5c2230462067a5aac195031e3f7a53fc6231d49270676c8e110665243e4f093f891cf01c420980a091bf1884ab247ed880e569a352c3412ac11146308840307bb019413441e980e201341e485ef2b3a567c2a480a081a3029c95287c111b655fc0688373311d02fe05f8e1481833dfc0f980c107ba5ecc06081e903e641947bf845b1f620bac2cd874126224cc43528e89127d0f7683281f3239503060f99065239607cc7bf91a303e603041ee845105721996bbe90ca88a303640f98f7f2b260fdc8a694692d71030606083dd83e6564c8e440c183e6564c83292991efe0e1439380c105920a4c1ee8f0d14fe239c7e243dd8e4e072402083dd0d1a243c46e84090f86274c79d43dd8bc619a4aec8f3a818307ccac9906525321c9c0e484510d1a237446f88510ffa392406083291e1a58141498fae818307a40f990651efe0e148db8e330cf603047838fed040e124c1ee929708ad11460f9906503d23dfc1c286650cce11448db8e331e0e3fb4103849312ea1fb41ee92968fdb124c22b91bc88a3199c33281e903e641947bf83850ac23c1c7f68207092625d41ee929708ae46da1eec4af0d8a0f74ab690fa87bb4ff4aae91b883d307cc8e295931e560f7406e81f320ca3dfc1c28067280211443b4877929065db42b081e903f25f4431987110e761b5437189c10fda0bac5d6842f0f1e570c42188bf10724d1490d4451ab26640a1eed0652b260e141ee948332050f760f990651efe564ca0085a332061b94bda8632865302a4a9e947f28d507ce0f987932802151483283850daa1b4c19485f90e2a1d4ca2285610b46541c1ee81f3070a1b4c36a83290bf21c54a2295070f2641943a98561280215147bf84510ce62e2c06281f90572373c3ba893f0dca39f4388833d28820da45aa4b8b86520e147bf906503e61b5436987150bf251143c987532b2611443398e3305920a4c5c5893f085a07cc7bf959317ce3e6a5c5ceb517160bdc6ef846d1d552e2ec8e8dd688a3114498943ddb14e0cf4a20836916cd0ca6194874120ca3dfcc3f940103e61b4c194871905de1d043b99593070a) (q (ReplayFast.packedGroup 6 0x2076112881c8c77089431d4815844a20523e8c2250fa11dfe112877e8ef708943bd4775844a1dd211dc225047532c60768cb10a3e14646c04cb1a4be2eaa5abc40b2cc112265ab8d3f19f632c42448b7e9b1746348cb90c51ea208d48ca4c338b5211f49054607986652d43038dad1b153a6617c8307209a410c1fd90449d2b0be4183904c9d131854add4e87844a25341544e7f848e511a73ad455270d39ae00b92d49c97012c9574e45851a6332720c2232f9138be126869f01d254844974e23a8b65c5a70fc5390b492d6619b8b589c370cf4c534a31844a094c5184dff995e00c26f8d587136137860e481311bc22e32260c4c10a0d37a6c4681cc975f055c3c88517175d379600c82e72005377e11291c09bb70d0480646a58e4e1a92406c1091019375e90692409b9f008c805480d839220326e6d5b1258a4e5a1e3c3f7078d36f602a8287056e468c8f0843505ee45c26d9d2d129be4c4c1848db32452485c83584632af648926d9c45d2af641fc22f908c88bb473c92c845d24e917062e08db308020fe47af4db3a3ba101c7b04daf86060bdc1829024995f02540cd4bd797ae0dec1ba8cae97af2f3c1bb8bd69b570e241c78c608fbb091c3ee94f693c74794903835321b51ffe31887fe8eef025404c89de8edf48bc1644391844a1d2c4f142259c9609d41c88777053208943b795729aeb02a4333930a923b00e420589108fdb529c722466b8cd6387a1c8c7ed07223a223f6c76f24f208921c8c391044a1dbcbf38e2e8edf198c3b7477d8c2a3c0a3b7c76f00fe392c13a82990eef0adc7448ea12bc20bdc73a476f9b7a089420f876e8c330adc14c423f847e5d54720458f88ea35d21c9c36f15e108b604a80990061089630c8ef31d121fb4116891d1d6a089471780411c96589c3fa88d12b163b9c0cb8391abc20be41838dfe845b18643f68e4b04ea0a6475a860f044a08b41c983912b0e27ac71744578c1e5422116c22d057e0ab4062861907263ad43bb877d0096051c9d2956903920e147708df1029225d4c6393f507ee44c49e98ec90a8a163c22b91488fdb0adc116ce89045a578470d87ec923b1864af747ed9c460be4735422d85761864779822d0c323ad472582750532578415c87ed1bbe375c17b8dda8fdb0ae46e78dcd123a1fb46d7491d9c9624746d982f71b553736725891d1b99373e74c846d1d560bdc73f422d85263a8475a82250722031416495bd1b9e3794246822c9b9f3a841c896891c3508966f482251b9d1fb6236891d1c9518667aa8ec71bd20a5c6de8f351df23ad430b8e4b008e3b1c13787fb0f721bec77387ed2b823a54230874b0c323a1a79aceb508da570479a4f55852a38ba79bc6c52ad93cd637d8ee69d8f031411282951b9d08b61b3822d17b93b0e31d86fe9d0713f4aef4e338d8e634a264c4fd0991387e1d280af2615383e2a796228993132401398549bab0d0c057949a8b8b1e342e24b17913614924fac34313e913de27b902f006e3cca2c7cb170b1d36e60d3935e87af4d74b24811531350b5635082d486170cdc16c830a800318bc6d891f1119e00041eb4db18c5e0ffc3294d9b8c16289c33687529aeb41849708017003247a2697c119255e0524b4381fb1c3e2a7ca294cb9a4ae117c913959724ae118c9394b8fb1fe4b141784b758526068249ec3f91ba9244e0b18913127925bec4394a081bf3b0c06f44c38c02130a4a7c22512dd0e9e1d3894e8c7319d431c47ed80761fb22b7c56f27812c5e2bb8d9a931708944c5470b84561c2a493c225124d092e2bc824a91cf013447341b782ba06da226c3b11d0503d607a844c96273eac576c5c31b6109161228b7492d707b4112896a95d70944a28434586f6450a18ec3450639281630d9246866b281419a45a1ac5e168254ec46d1eb527e61c88ec68c131cfc4fc44c38c12130a547c717153925166978db891cb186c95c47af8f5e0f52460cfaf2efa3f5a44bc8b72652230c1c787e905aa053ca4648638a3a409a3efc7970dfe41a470746df866e2baa125c24b0a3a2a3a364c0e9035a10c479b87df10ea227c24c875f11810816033825304091a9e02b92a2847f08fc120824315590f8e88183e321e5191eb9888471ab117fe08292cf04fd13de01c80431e4d122619d802a83d307a424485fb2c011226353941d0bfe438a1f3c3e72206183c87343e78c22185c91341e98d4e12a407a8231044608ac252864307d618f4a09941d0bf617bc1f39743112e067c0f4975b057a13dc10141e983d2122427bc8630dad0f9ea098f350d4e129431e83eb07ce17bc2fd941d0c8612a411185f90c8e08c42ff92a901ea08ac27b8099112e1b7c018819f0dae1e4c9e586c9127d1b7e36f88978bf617bc0cb95008dbf067c36f88638e8224fa36fd7c31c663ffa27bd4130bde1a9c25284a904463cd4ac693130c8e17e411885ff255201fc1f38643283a4fd427b894528261a9c25283e70c7a190cc8984a90bf64bac9b2935b30c2587493244f7879a5f043cb850d0eea1764380874111ca1f2c36f84f716fe33ec6588d39048e4bd236fcafb15ba2c4c5768b1707121b7a3e5c7cb0f1e1e2c6ba47cb9a261e1c68a44f789ee344c62e8d0d194e0e3c36f44f7871213dc5ca8b8f168e2d6436fc5b70dbe1a8444b942089ef5474a498cb9187a229c3e587db10c6) (ReplayFast.packedGroup 6 0x46240e491491dd2559c2198dbea313015c2da85b70d4e4abc0a58ee31cee0424c0e4855a74e116c02b85b510aa557c7748dbf1ef2216c42c87a5116221a4c158ed708ea3bbc8a481c90d4e4abc7718e77099e12ea8a4c5b50b66162c2c684cf0e4e450e5148ee2a24f16d42d981d50e6216326e7cf6d1ef2373a874d5a31ef2372a25ec6bd022612f2833c4050c1e0eea7bec869305919be337877a9ef316e42db982092d701b4035896a9cab02dc05a8e549ee71004c1b8ec49edb16e42db9692990f02a42dc85b508ca60946434f6b83925662758c79b119e36c2638cc711785395e22d847730563b5a72ace5730963ac26e7ce43052236da646c3fb07fa322e77a82971b7d32262dc85b710ce4b8c42b88491b860f4a643c5b50b661194c144c8582f622742934c81909e0744c29486588c260ac432958e98f337ac777846b1d6d31c697895a298c32ebc6df4c4f87f6568a61fc0411787184cb084baf8b7216dc03283fd07a52d2e22f982c817f02ec05f4adf8b7210ecc20886e951f022473f943503050b6e16d870329ad291635080e70d021a142d98d9d15264ea401a88b7265220b49a582d52bc6560c03195550f7a40a435b46018c02449a51ac98b01b2373a4f3c5210a2a2e7a4f2ca45061526d6185937c92f3618c739495b85760a62407c909136a3fea39dc25300464e0c72a4571849a5f5225fc297135d0fa683383ff20e50e4e39d8767101e0be44f2904a8643008c0a0818d14610c2e0118099012a28c213ecf7904fa10147be427d84fa10041ff8f7284fb3dac909423d80f20fba070c3931589024e0708b4b01260cf46304093812631820d9c21b1cfd024e56f80e11696091c1f48395107e210c41e87db0f9e20e447080930f2e08f463880892a52321429592bd0202320413e8c7901962f0ca0092030366323213ec52b2f9e63b46d18bc3136e323464384af2ee108f60498adf01c22d2c12383e9072a20f447088432a4e03845a5823d178614d43f28adf1bb231e4c28859113ce321a11ec5350f2e50044ee9203191a31e40d9cc870ae2322a049c0e116962b7c64489a918e2091c1f48395108621f43f2883f104608f4119895b189e25e425f8c85012632343c9838514ca5fec3a9409381c22d2c56f89a918e212fc6428233048e0fa41ca883b105a210c43e883f104e208c3ed831f18f203749ec870915be03845a582470ac2159c6438093029e0884118816d1d9e30fc094800905b20c2c0c08033069e0d341908081036609f225fc0e116960fa428b97768127533456f823d0a5e12fc04992c127020f346408491085e125a4bccc4f01c22d2c56f823d1786051c5d78131146a32148318c870dca0e1c38b87930eea297471d8c81187e322c6a183cd2431256e64480e116960fa44ad8bc3028e04c48318381126232324adc0e116962b7c64489a918e208cc12383e9072a210c43e883f0fb60dfc5478c8d063e31e406e895b01c22d2c56f8207251a04a44bc8c850a5e024c9608c8b079a350c6404a8f8f2656044adc56127b10fa6070837506ee2f0c0608c8c875b29c49ad40e199160384be18c8881c32b7c6308f6d187e038419b89cc81c3256c6388c61047a143428a8c8513961524372833701c2242c1f483ad21d22f0ca138569191a321cc818a5d151d43a60b18253146243a49924f6d932632246308c8b272a256c6389143178601cc7b6991f2eee1454642514395be0dd4a1397d70ec64f646468c8118f215842b48c8727d6649a4adc6632f86322429d809f312e10ac216812926b63c749d383c1228630fc40395b112b60a6441f826d0556208c1b28c611eda0cdc1895143a4124abc9ca495b987e201cad8829905560d946308f6d12b5448e04f842aa20f10bc9f450fb974604c461250e3867a0cdc5ad50618eea1c5c7554fef86de3fba165d8ed0df6188c011859d0f2a64c43698ea52ae65f9c96180170032414caef98ed046e0b2c33b85d9043e088c0a6845914ba423c49f897705310b2e34c82caa09b18549f9826ea0931c543a1947c8c93520c3248d9aa063051c4d85027802a502a812d303069e06ac61140e198c2322c64080e115bd3c5e14694070141244e09890628c033f0c236912c8bd308ac78b85e90c02423a112c22512253b0e1128ec29b3708946cd4237844a08da004c225001124de112893681b7089406d4e15844a385275ec2251d790a8611282a0948708945214359844a0d6280ec22527ed02fe11280be929b08944a64503844a140a491c2251245402e11292aa9fff0894a784fdf844a522a7e2c225298d39961128e649f570894a1e4679844a19e27b0c22529f93d7e11293cc9eb7089496449b5844a26d27aac22527413d4611293849e6b089490f4f05844a4e2a6fcc2251bf13be611290e29de708949354e67844a399a36cc2250db10e7e112839e838b08940e24a05844a2812778c2252561239611288e49dcf08949474ec7844a478a75ac2251e0907d611281f48cef089433b4eab844a47ba750c225237538e61128ef09bf7089471c4dad844a37ea51cc225147128de1128a369a9f08946a74077844a01da547c225151d01e61128078928308944a0493f844a24fa49cc225127119b6112866c925708944954917844a245a360c2250d8123ee11288fa91e3089447848cb844a232a443c225110d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x178446683d2856714cc0a34211a58e12f208fc51f151d03c6be195cc805b0f7c6f5802d1c1603c41088efb0566047c73b826b100e0464363892d0dce110c2408ef50dee19dc23d411f9bd60f7c1088efb023e3b5c2408b4b10de0adc40882ab1d46375472f411f85660fdc1088efb005a382c07883df1bd657f477184bd11121e943fe884f11f2134477486fb0df21bd477a811f08123b346df97a50eea1b04bdc8741300e38c2159c3df04223bec30980f1005a382c6f580411786273c4248ed71102118473b84bd056511ee37b8e5124b618ec00e446184223bec6f583df08da00b4705892d2efa38c2221c40508123ba49bd8dbe856757f47714219880e322a108c02d01e208447518ed51cee0bdc74542118e96382c3b0821904221d6c2db85b306ce4e9423081fb0a925f0c6cc8c2d0fce3602078c3df076216d42db8c7901e23bec22182b31d461d3416284611c623b8c4c18849110212dc35996008567110c0788efb1dde0f7c1d88c791bd601042da85b303aa162c45988b10f8a213c72c89831cbe0acc71844618d8a1d42221c0f11df63bbc1ef84d51dc61b143a88ea31dde37ac0ea83df09aa3b8c26d8ee9005a382c362956d1d9a03c477d83b118f2323422182bb1c61110e1ef8deb0b7216dc30b8ea71d922124005983081e33bbc1ef802d1c1603c426d84d51dd23b8c362956d1d9a047c091c6fb1de903c61ef83b10cfe124c7778c79005a382c6f585b50b6623e442788b10b16449c0e48ea301e23b8c362936b1aca051c296985081e30f7c6f588f9109222042da85b7097212ec0848e772cce1aac1a088091cbd00b66f583df008216d42d984611df611b40168eef09c23204afc402d87be118477d861301e23b8c3628deb0b7216d40168ef5023e3b340918ee909be10144328ed731a257442a7932d07b63512091c4611df600b477a811f1d9a03c47718deb07be11b430986c5076216dc2d98e8309fa048cae885511dae12344e78d6b07ee173c2e88e38823f37ac1ef804107f631c2016c3df005a137c37d8ee8805b186c0788ee31bd60f7c2308efb08da184c36285b90b6a219476b98d12ba2153c016811f265a358c22193210c161bec31e850888c303c477183df1bd616dc2d984a51dea149c23d8ed70df61184c158ee91d1621ac26f8c848a4f129477a8deb07be0ec463c8526894b03c477183df076237ac2da85b30c1e129463c8eef09c20744bd1954e894b0f7c3078deb08f63b5c4e783f7080a0fec2048ee91d9a36fc37c807109fa15447ff447b88f619c4a0c802731a103c66f583df09b2609c3d2884f11f23bec30f84a50e9603c423098e91dad03c607889830b1b3bd426bc2951c6112961ef84d9304e221445783b11bd616d42d98c7930523bba1efcdeb07be0fdc75b94bb0c46129438e8e0b1dea55ccbf392c31b7e1634718801908063ba47668e831dc6135c777957708ea120477d44d789ae074422d85b50b66321c2c58ed7116611dc3fe97b91df51c7675b8623318a0f7a2c6cdbf08163bd2252ceb70c460f7c1fb8deb094a0f0ca5d845b08ea382c293ceef03a216d42db85b30df63ba474584dd02f6162c293889b115912961ef83f71d6e37ac25294bb1c163b5c77d95770df63bbc77484dd190d129675b83df07ee37acbf384819dae2b7c718446587fe3dca1f0c595037a095410043df90aa37ac75b8e0b0b1a0f7c77781d107c2618c6f58eef03a20f842dc85b708ca120460c852930a112066f58eef03a216dc9f38c0d08de08cc77d446583a2188c2dc85b70b66304460e89ab185a11942378ed71df619c499094c3167604e461243e18c4616e42da85b70b6612041e097ef183a26ac6178c2d08820f84a5f44818b7216d42d98bfd1806368c60043df9ed6116c23a84811dae3becc15886f0ffa35f470585b90b66217c1ef8c1d027635e21efc4750c460f7c1ed84a530ba008c3628a4a87bf11d41ef94130782188c70585b50b6e16cc6c08d93185a2a249f681330d8a2eac525871c90bf16d42db859110be4f9c6bf97d118563b8c09984d3175214dc774485f8b7216d460d813b1aed16360e48deb1c1635b477495671b7e3554777858d0512618cc3a8e3108363b3477a885f21d11636ab38dbf08b6163445588b30f364b8c3fe8f791cae3b3477d840f1afb5f9cbdc8e308b1b16d42d9858d0b161c9c26b91429aab3dac6aa84750b32168c2078a290b3e16e42da85b70b6635f4c2e8d929ed7382c14491971c6135b67058deb0b6a16cc2868f6b1dde45246df982f1dc6163cabc8a291dae3bec9fe85a32802119c6b651498c4616e42da85b70b660134ad692b32f9e16642d18d7d1b2628a4c2f4f6b8392382c6f58561040e3dac6df955f1dea46248cb88ab1c624524162846f1df5465e1838e8aa3131e6cad181071d993dae28685612a7e382c26e85b300fe05e480d8ba290ab37ac42a8eb7274e52ec9bc845b0822103c6df8ef51dd23dac77791891c622c5c0e49149302e22ca58bc5b70b662c5a8c4ceef2976103c77485b70b66465c58bc6a72312051c771888302de133c58b5197a976103ca9f8f7f309261bcc034f6b806a4e9c22d80570c4659dc1e58efb1dae60b4437886b0f8a1e947b5918890ab3b342db8eb7274e116c42a8ef52b46216c42c87a5116221a472b982b1df63b5c30684751dde) (ReplayFast.packedGroup 6 0x19c98480c0836f1e4c98b80670092030406980dd146a094cc668533141e561cbe881b71bfd0b6e9bb992913c9001600282da87b3001444b431d800a0c721e9c00531750f46002955485a30014168421d800a08721dac0050f55099600287e8843300143b24211800a23220b5c7490e861dd2091d0810e9e3b3a05bca2b200502ce12982011d9e08ac4da405d80da53ba029c141146100c602a80530296009c018819729760994496822304560a54155828706ba37e402e831b1dfa530202eca5d127e1d0438b8715275a123c47e8bdd2981014e018819704ca189411b892d04620cc4a5d8055027e414454f8295050e3fb4286822304561be42998ddf047a166c2d18e731d564c4ca608f5906d2337a018c625046e14340a380c10df61be436b8293125a08c419886c1297601540948ea1094612848c18e73091a4c4c244402d8022356c60185871a8d00468678ead1a950036aa988f51b2d002e30d86c10c1500160058ee90df6001476680b30062002c7748e311dea3a2c0168eb7081200440298ee309aa0032029c00b1dd23cdc02e40119dea02cc0058ee9005a3adc0188e311d16004477184fd1e6e132c4d840118022382c17c84a4805b00b4029840f28ad02ce7458dbf00163ba401880051d9a38c420b8071307601761838e0a80630ae4016401189b24edc47b400b80623bd426b805d1b7e002c00884df080e05e41ef40318062002a02ec00b052e3bd4018c0310016004426f80450b6e16cc202964d20cd00c60bd8e8a802300147668eb7001600b42db85b32b2e188c0298eef09ba0f641fb84131b7e05e4292889925c2565494092e308b63becc168ed68017382c00580b300223adc01680d7274d004601681ed028e00b40f6821f0022013c0c98257004602dc02e803102363adca5d89bb0245017601682b900ba3adc24294bb1b7e3bec7188e8b07ee1df2059c00b00221434016816b004602cc10881e300f2291a108c00b016e3adca5d8eef07ee2c5a05bc02d2b2e3ada059c02d016202dc059899d110e201ca4782192b2e395475d82111cdd08662da85b70b6615642ea8d9282d70044016804f0a1a05acb968eb72b2e188ca5d92810baa612490281fd1dc905ae008802d009e078c0fc95691d6e00b431194bb2502276c091c559309100460028ecc8017002c705802d0236048c00881ed2505048e01680230236013c00280b1006201d47664011805a0044114894e802300b4362936b0046013c11d888731d605aa005ce0b07a2101c1e9812320da212444092e30016186c10c816f005a013c00285b90b6a16dc0118ee31d9a12e425b84bd0c7a004408485eb0d6639dc38598f5087e182cb4494d91dad048e10c816f005a1344091400b84320f44203816f07a6002c01685b50b6e3c04268906d109222041da43d18016322a10cc00b04320f42200c96b29dd0f461e9804707a23b8a1efc5b70b66593483643d18b6e16cc26883d10a490f4e005858c87a316d42db8899113a220442784b70bc20eea005c00b07be10142db85b31dc61344836884f113a148a005cdbf080a183c01685b70b6600ec00583bb1092213c440889d0a4a05bc00682b9005a16d42db8e35076b12e40848df2801b183c01d83bb302e214a005c4d11dc500160028ef5001600343178c4f0f36233caa2412389b638a477f400d82463ba2005c00d1d6d0016002800b08b6048c006802d1d6e3ba477d861307f2100420f8ed708fa3bbc26d83b510921e6c7b682911c99002e22d8123001a00b42dc85b50b6e121c23f8eb71dd23bbc76b83f909b6002c2ef85dd086e4b4c1e8400b8b7216d42db983919120f4c0058438800b110c00286c51df61186230874d08ca019c5244461b13e44f423044658e7e1dea230ca490c3619bc3054005800a3b8a221c29708031004091800d000a3adc7748ee31b7e184c20f86c5175e3b5c3cd884911d651342348e0b26ea3bba200c123001a110c75f84011b6d110e09183fd07f2371220fc5b90b6e184c22f8b4b30724b8c1e988492ce50fee05880b31c29048e0068eb7024636fc1fd81231b7e107c3cd88cf001a3adc14b956f1de9048e091800d1d6e2ebc3cd88cf07fa55ba1fdc3fb08c1107e0068eb71eda313c22143df852638c2006c00d07b3188c752802c801b00b4029862307ee0f6420f8ef5001a568a1ecc02d00a6188c6df8f79001b5654959928110b23bec22d8f7d1dad00160068ee9005a0014029956728ae0f7c6df83f710ce215c7bc4005800a3ada006c00d099e134c70583d9097a1292006c0051d6e0034442886907bf00b4acb8eef0c4616e4aca928107be3bea1ecc88510d2220c42b8005005a16e41ec84852b2e188c77d8eef25020f7eb3d8ed687b33db472183d92b46373c76243d988020ffc6db82911d89003600285b90b6a16dcc1384b9096e003408485e507b2216c44e83df07ee382ca5d846487bf16dc2d9852502de00b46f98e0a800b16e42da85b708f613441fc8481097212dc00283de890316e42db88830f4a215c42783d107a617746e1447b88f6135426c84bb090212f225dce0b094b00b473b957b1ddd11ee25288490f3611ea252c5b50b6e1204c1384b9096e001408485e107760fec1fe8ee9094a1bec6e544a5a6f6382a240c88310ae11ee6278c6108c30a5c77a44439c9a0a4477a43df801a)) (q (ReplayFast.packedGroup 6 0x4cac873486b9dc207f450d48698cce231a0c6c1e926b501760c6805c903b122c24686990b510c860a38075318d0286050881d0642045c0a54867b1d24102432c5ef0bf61b8ca8041e98cb6281207bc0f7093e07a41f9485fa1863ecc01e902a90b718bc22b4859802e007c4ba8a6a90af39cc9c4939e8fa7093442a47c1896e051c6f090628f47074c25b47a187e214bc1fa47998eea23949ad43b78dce298a015c157005504f6989890931b2402a067c7cb1a6e2dfc69c80cf19f503361d0803d0f421e8c3cc87c10fa62124066813d01120eda42ac78b120e263a429d7cf25c10a468da829126d9213e38482d906e20d3a408c1ab29c10efe1df87e9846655ca3cfd0d90a0b0c1c8c943bfaae6104c20e955f009a0a4c04f828d25660efcbcb894a877f0efc21a850521be466c17c916a8a0b0fdc28290e1218a429486b90b50c1a637c18b879e8a0b141488e82f9222d14168fc83f700ce55a4a858975028e53b428297cf1c92037406d8fd4877f0efc9ad87e90f8a1b1ca2247fd8f2e63b436098d28fd3469c13547e7929a0b223e2d0632e9e0c1c17d90b481ab262c06a8a468f5706840339005009228723d2c6c7041a1b5a3bec0350f3a1e640b787bd1db51dae01a860d1ae9120608d86c509011c96b8b8e230e49168639f85a08ed3081c79484b68ecb1014c6f94b320cd1d8686882f721811d6e0b095ca8ea3019ca728a308e93051c82a85238a46474238ec1471c7e4152385caeb0bea2fd2376d7bb23891aae29791f5085119c60ac952c8cdf1da43b887792a26245a31dc6fb1521118623086d3210517fe82d8959234908ee0f281ef047517ae29597ce8bcf198c8344045808e3c7a021c045008658d22f2c0cb2aa11786176934d05e10d5e3ba8357122d177e201908a8bbb1dac25445d5807a00dc78745d1813e3c722e7c0391f1516e612785fe8b6f039c08293bb28e916d67d1906b08da42322d9c48d262612da2d0c7450ee9163601185ef0bf227fa293ceb13115149637986770015148e09c813b165d142676f8e912882543a27cc1572d45135e3a087470ee912f62bc8b8c8973055c12380892a4912de25c84a5166212dc5f5833d255912ee70b935a897312dcbc084a5982612dc4ca89991592129437398cd17d609d45e086a101ce0c643d6836717ba4ca40ac88e3126a54b44fb87930a1a179a252cbeb17a20cdc60984b70b8612946068ac9139a143c60544b79822304c56484b717f6198c29a97c316622fac3cb894720d230345e8833b1662302c0a3813920b112de25b8bc12f862cc40448beb0f1e039cc0093df0c960cec8348bd0896f5f0c5988beb0a1a14ac6068157067a1f72252cc11094a230c4228ac90f1e5f6c5ee8367132a26640ac8bc0894b058c564853313960f3460884b718124b042528bfa896f09343c780e90d3e350c92e932325f221fc32588452fb61cc47958c14894b1b3428d8c0a8943087c4de448989965a3497f4487947224da242c2330591120602a980700ea052a0a6c55b029a62cc536447fa74e015c36392af0b46634a23dc19700d601b47aa446591ae51ec14c445db1021b1484c444fa65e2522221d3ef1e5d0d6600b801f06b20282200c98b080256aa21fc469220110e601c9480886f036402d441f88ba47521f2c04f02321e0c72e43df84ae2672179c125152d0bbe098837520c50b9e01382e705510a9e838907508de3e72135c6e70cc6540212cc6630859083607c86d5054e1b1c373838105e604747c8828f2a0108162bd81e7a4625df488541b7a7ea0a6207cc6c707020bcc03a80f91d6a06dc12c81e70a6a4fd20f3c74d057a079c1c096890d8e0bcc10282b70e9e24240db80f91d6a01d412c85350042649c153874904d61bec14c832b02d6083452e85a112f23a147a1420da29a4ef492241b781f21d340f3874f057a242415682b70d8e0e0410299272d1201d4153820d0e920d9c9088a371e121bec3938997036e3a347a08e892d2903e6363838105e60084013826b05de297407c42ef8e920a9c3a188d6854f0e04ac3420583ce0af43a7849283cf0af43a786c704d60e0417982ef324e006401392b3091e1d243a188d714ba46c20dbd10523960c1c846407da53e54b203ac0750e9a019c77c80750e9a019c39f874b0da61b543c9877914ba29247ad8fdf058229f4832928d1fda54040a08205032e01f203ac38500e9048e95980192bbd036e3888545067a438c2878b5c80eb01d403980c080eb01d406d81230182285c1858c2881b701d43c9931700ce1b4c36a96892aba036c149829500aa3dfc060828704a64e542a481b729063c1c3a982a1040a1924a808715003e4eb41f583e50a1a269c2488f5929820da46728ce9194633ac66f887915e506de3c993172aba036c060854904a60a1c1558f7f00aa0a54149807500ce1b54a0085a303ce06dcc8186d103464ad410486e30186053c217844f085a1bb46de82a7201e5ed4c55930f0c02183c99c8f0c854f34e469d8d3719be34f40da84f8836f14ec0188a3881b701d403386d501820b24129813f028206dc37a820929060a9c0f380da836f030412980750592564c3c986d30daa54040c7894d2e4241243ba407580ce1b4c36a8793036e07e40f194831e0e564c06080d32a0246d451c8a4700ea19220dbc1b7051a0f7a0dbc1b707bf) (q (ReplayFast.packedGroup 6 0x1196175942c87b30124959439fa38a137c82a4213860e0c0c83141c58c1e1d920c1ccb3066e33f20b5c6df15f1044629d825881df05040f9811101de024c0c1816b067a31aa0b5c33d04e2013c02580cf003605040b5811115da03bc04981f303061474094878d09f622ec44688b911c2230c4228213073e15e41b385c3038a06eca56830306725d1461d89730cfe0b241ec828f14e20ba44b243d98dce12bc00b80150126012c02b804f07b216640f88c650962318c96f816d258a142c4bd835b0df214bc23284a31da10f66aa084910ec2442cadb8f110df211921cfc75f0e564f12109d3dd18d615e4a8d8a0309ca3194380821283072d0c5a9837708a903be138804f00ae012c067814102d604443c68aed03e6072422d81290d42060c07783d901ce14241cf8331020a05fc5b989630af22914ca343d995da0f645568ab508ab15e4a2043d9867a2bfc27d85790a3a22eca6d888d0e021c1c2728b03042712bc2cc8ee08307060c44885c301ce0e7c28682591d35060e6918b7d1612147408fc0e7073d03be138804f0096033c0a0816b0d4204443c68aed08b604a408f821b01ce03bc1bb8aff155a13ec2bc851d1176593c664888b0fb6060c204933a823f09c4027804b019e05040b581110252047c1bb83f70d421e34576845515fe2ab474e84fb0af20ce4bc38ae911161b9c1ec84090426331a22ac78d06620e7c73f8f5c823f09c4025804f019e05040b581110f1a0cc41b38aed03e60ddc08f8105073e05fc5b9895f12c62dac2bc83c782b24ea21cfd8ad2a5a192c27388b6823f2bfc5568af9078e4f6c27d411184e2013c02580cf028205ac0f98111023e1154284833d06ce2dac1cf837717691426073824d0f1e5f6c98e883b0c96139e9948ff50531115619e89dd169d047e08880cf02820cf44ee8aba8223033c08889dd16090446138804f00ae012c067814102d607cc0e4845b0252047c1fb823313ba198c91d8b1318ce347c5bc8d33145e28cc14c838f01ce1e1c13a833105aa573c0828817103605fc0b98081111a08740528ec90efa0444273411f819e047c4ee8c66823f033c0a0811f13ba2de208fc0e704e2013c02580cf028205ac0f98129048e115419887871a66341c2f58d2b02ae047c6914455848e039c08289dd1b690cc635087c70f9e4ca447682d50d6209d44e3416b83e604a45b086e702d62dec6348b071a4234d412380e708aa34c4be78ff70bd6143468283311a51115658380e710c6092c66d88b7117a0dfc994929d078e39fc682416b83e60cf40b543c78cc61214a98829882d72af45db8ba502d61e2c1bb97db108622fc4ee8bb30af2172a1cfc2550b3e492a0b5c24d048e2dea09ec3f721dd03e614d89d0819f033c07c813d002a012c1388299050a1b8c2fc96fb009e005c3c985a102d651ec38c947c827b0054067804b04e203e414c98b3050903e637d813c819f04f40278271002e005437380cf051e198c37e8f912d1a63344b28221046214f42ec93a5028e07cca6e839f1d8e0b24a0586390cf1033e373813d009609c414c828308aa03e4295804b00ae013c00b8015078e14ac29c85350a1a051c19081f329ba619476393132712033a05ec2ad01790cc60ab8a8e838b31245a18c6b10c6319a07cc6e7009609c414c8283027a013c00d8331272a071436380f9228a29cc1648a5d0c810cc619886e708aa012c1388299027a015c0278017002a14f496f9689028e0c840e481f306fe6194164835b08ca3d442848909262619846fb450987ce22bc42b96952d4a1274a8f935286631b9c22a804b04e20a64141813d0a1a015c027801b002e0054119853b084e198419886771d8e18fc00e93011dbe33b4bbb8f3f0a110cc609e86e7009609c414c828308aa015c213857d002a005c02782330cc21e8400c8e830a762c4c13a850d00360cc423285570d3a297430287cb1dbe172445b93290ab21eb457d833d1561156662e833d168d0cc63738773228a12a411582310ab2626c1988679090915f600c8e830a76012c02782710036005c00a93a5090a15f433987730e8228f4a33467388ca587433a801c8cc32424989857db1b618fc23244558df204f20e2c04b00ae00540a085330a7616bc1e38e270afa48d47c3413d84e2071402b804b04b2013c00d8017002a04f4c6398b3229e2424989900f2832115414c87df17ce0a142a585af1bee05040764455802e631c0278057229e4c4c22a89092832403cc59804b04b2006c3308a05115a12740a08cdd11de617c076413d8f2601d40a397c324661c5c339865b140a1bcc2308a5d027919ce14c88652f2e22aa0e2c04b04e200540e2867305322194bcb935b11573774142467380ae012c12c8075028e5f0c369804f04e2006c00a865b140a1184538867514ba19cc164895106ce1d3c47789cb29523a320e2c0570096096445598b3318e006c00a88af17ce43bc1478661140a1bdcb468773038a2262457c7cb18da33ec5858d3f1a7a4e246a082cd2fb522b60258057009e006c00b81471e3a5f0c91985af13da564448448ab99ba2276be1814691372424ac88ffa9133629c70d8b588fbf1f7c14c46a5ab061a94c4748979c1a2592444d7c32f9e051a442c6c12c01220e2958dfc910314aca9f43318ee237b4779833090f35c046fc486f90de011c01f8ff290df) (ReplayFast.packedGroup 6 0x11de30d806708c211dca5d9577142613c4303831b20811e8e34c84608f431894b2946af80a61aba3b6d68d0dce501c199853d0442276a3b2c0530ed91d8607380928e77210c28487cf29951cae9948e1105a511ee23d983a8b435f0c2d0471f8ac24c348ae80bf08b63dd238dc9af1ce61c7c0cb96bb246e0a4c38d471f9ce65aec149871f1cc51c1e3838c0e8e431a7c3c694ea8e3f39cc1fb8303060e2a4436c92368e0f39cc14996bb0e0e48dc38dc3071cc51c1e73989af07ee19e6c1d81970cf107f6c1d819703f91bf630f8dde8ddb014cc3d45d38b22174a1d6c71b0e3e0eb236cd3f529de40742a14679804251e4200461d94d2297a226c3c1089a4e0230cc363210a374211dc23b03f9166e08c950b00a6052a2b7cdd7211d13e612a852b2f8112fe2c898508917386404943df80a6094c10143599e3a4ad41ef42ed8f5a52e416942db8ade1d7427c41b985f21b5c3639180834b014c984419d834a014c16d81b9033a094c9c180dd0f5601d470f41eb80a6625a0dcc1bd00e6014c12997c303720d9c67c859b040506e60de805304a606941018599312e5f0c6888d1f033a340ca1b83b323c1069615e819d80a65f0c0ce8367034a22a441a807319b207ac69681b92da107ae98194e305ae4e5465541a5af86347c059856100e633640d28d2d03731664be18d1100e633640ce81eb1a3e014c0dc8cab2b0e0b64c4b8d0330c60ecc8b841b980a6094cc6686791339069647f96d51a4e12bc2a440b380a602ca0cec053153206f4103856104a6498c9ce90052f86143429988932cce4e520a0c8031e323dc47c9413f804e2a5206ac05304a6067439d80d92101014e0d2825305da014c43280732d124e5437680750282008c06a8f1d0da2068c99286190532034c9468273055629541e5842d1b5a09f4aa986fc81ab04fc0a097c304a6008c04f809500ba55cc06a8a67148e1b641ac84bf2626123445741a584a60bb4029886500e65a249ca86ed00ea631c011895b013e0254ab980d5034a291c1ac848b03f65242029c2ed00ea01cc0cb853b03721c844ad8053057e0aec1e2955305da065c29d895b00a64e7a1e2c61d056906e60dc85330a7607941298023027e05044958a9f047a065c17683c5297639ca1e2d7c300460504129892b0a7607940fb81fb0a66063c0cb82ed00ea0adc14c8077148e02ec66692852fd60f1440788ae8dfb3bf414394c08c3b5a5c18181448c3307944788618837301cc129818f05da01d4c638e87027e14ccaef853b29761be40cb81410dfa0ae4c0380310d821b0c51c8f05050e3b840dc95b72fd623f430e46fd832e0bb414c91b505911bb64788e2b05091ba601a92e88c3b33b4a604053a7f2058c09f8141004601ec9438a9f00a50c2e222848c85db198c17682970dd90bb630e830b027e094c4ce829500e60bb4944461d857e07dc0fd95930616050430e97c304a6124c4848297115e1ba4376c6fb25691ba651c88871de223ba36fc9e31fd10c2e11582290616094c37d81a28d9f10148e246cb93ba2272088c09f02211b261b7881089f3144c27c44b98a3212e233cc2311c8119ce0af8cae8bbf1b8c76144c38bde177a226c6e9098510e6226885e808f011c21c4661804e3792305cea10c151906a8981bb0d9e0d721a2c1c9068918e61d18eca8c0b0d9ca7a445f8ae61b22194c45f065117e628686ca8bbf17ec75c444388862a821f7c94b0a660fba2ecc5d9213a41cc26a90928bb348b4270927a8b773a6455445598d12160c2abd1152f39086e0448f4b04361f7225ec559172e2dbc2dd836d16ce2d1c1b384bd0aae3d9c5c98b9512d225b49a28159156112f62ac8b970aae12f45c945bb8aae2ac42ac8b9716de2e4c25e93d88aaf16ec2ab8b7f0a6a198c83488988b7715645cb85a1096e2dbca0188430fca20fc4118379301216ec1c38b8d1bc2540c1878b910b930b5c91545bb8ab22e5c2d084b716de0de43e045a196de2ac41268559172e0ddc2ab8b7f0f2e14d4a9f92030ac221545c8455795622d1c0738b6f049a2e542ab8105253a21042dd93e08aaf168403f8899168e2e545588b6f0ab22e5c3c386e702d216eca0b8509018a09c415b82870aae0cd4a3145bb8ab20ddc5cb45a1972a2ac45b78559172e1e1c497884310821f3c4748b47114e5534204801b234515f649788430f9e229c03f8509056e4632269c4b7028e134a2accb6f01822ac42abcb95096e0dd49f1884111d220ec99488430f9e1e3c5a386a10f5a553445382750c9601fc14c82b70f81142e1ba84b683c30784a0144fb8bf219dc2af401b8512006a269cde120a9006ec3184fb09a661d420e801b2392432c8d7946d1ead006e26992b30036006437c86f530c614d429d841d09f64e9c3118899053250cc4d886c70f4a599c36b860b0e32366c8a286752819134e27d93a70c46618c269850b0341134e27d8557274e134c8e290ff060e421a2abca291e56048a269c4fb09a6226483492c50c65134e27d93a70c46618c82a91c309a62e34392850b8826613a27dc66330c5139e2ef907688cb081c3d143d9b25216ec84040b5b03e0a5c16083d908ca5d6c05a826d247646fc8ed91ab227232e4b0284b70fe61fdc96b88db057a57cc8cd4465a5f647221ecc46507ee0f64325975b07f61bb2232c3d905821192251c39f321d)))) (q (q (ReplayFast.packedGroup 6 0x18342194003805e056c001809284ef197c9ad4003974601cc61283f70682347c58d824d0d420dd4a0893e1263a210c41d860d0f9e4ca400188a70ffe1eb2001c24d263a183407386a10f1e0cdca8293df1cf619a413c82770006194a017c15b1a3e2c6c04980e71a8e1e3c18e8ba3067a00ba18ec6a11a8e09340398c2506ea4f8c98e884310761f3c99488a70f5a01fc20482750a12633415b97e7197e0cdc8c6431981f6075a101c1470a6d056e690815b163a0cdc18c8cc082b715942528d83163a080c613824106ea11242b398970a76265c2e8880719820c740ad8cf51f820e522b3c203184e0dd42528d831a92159c6c685152bb5159ebe18564889311242b244a5894a159610186aa894b008c1c1844988925f0c6c644499b22080c4988c26870714cc79586630949080e1c18ba52f86363458e8d21049a01d46c8878b040615842e588c3108a112404997db13f60d9c4004449963a348412680751b221e2c1c18ba52f86363410185610b9622f494e805304a65f4c3b094ca870734841c18d49163a01d46c8878b2a320cf441f88430fb622fca94924f1b0613e46c64383870607ac5d2438387062bdc6c643838b8605bc690833d255a11245d642039a422c74be18d8d049e014c12987910ace03d41018d890aca172c46188450706364458e879106ee5f6a1c1cb1d070633d41b497da8407159c07a97c31b1a014c12981bd0406168c2bf8d908b470d9c18f4567af8636343c8805304a62c742d185670eaa36246bd81bd2da203a410180c513711d5e02980dd2da11d562d18d912f8636343c8805304a62c742b38d8927d65b4467a80c506da505c04945679b222c7412795350ace22e447094e719ee263a2d1c5a30ea915fe07a857f267e36322bfc57f00ea309a2bfcb1d049e032c2bf8d210eae172c45e929d28ba024a401d47501251d5e3c899331b191d5602980dd14f91cf612789f327a2331a355c1471c02415224bc3db088252fa224c1eb174a14bc3318f2b1b224d6c8298d8d2dae54649eb8377067a210c07a95572d3e21f44e28d890ac235ec58e8eeb2d661124217905f092e0f34355439983560cf4121837502aa0b6439e83990eaa1d5c41886c88633200c0b098cd012609d4143828d051e039c4c98d8d0f22203c6c8881d184e500c1bc883d063223843af8810903b014c9b648118b021cda407d8cd05060a049ca86e7004645144cb84a5003a4e4c10686d51a920fcc9b8867505924b3438d4803867a2e92400cd21004635bcbe181a501aa363403f850d13591ac63aa875f0d611f7e3b9849d2c1e353a3eec053255d1a9e40080530d4d1eae4ef83628f4718c422b467380e23ffa2bec513210d14de1bd8912848b0914b938e208a17014c12986731852026453544ef828e288c82a44a58a66272c2a480751e561b1436a81e914965eac759927f03410c761c0936881eb024c685831d162209346b3977f108223a4350878f0d6203d425e8b11094a34dc18e8d670d42342c126977f10764ca43d6827510861f3c04f8a590c960a6445382b70512550c0d2850b0af90c7607a84bd1a160c743d188431076210445f87cf265223a468585371aca1e4458880e71ace13bc350952d10320b5445395590d6212dc064860d1e1914de2528d370a6e095cbe047a3962209349f08d66863b129469b80f5097a027c6858a5906ce069428540f59a16092418e8d650f22024c07a932910760cf41ce40f59a160c740b784a51a6e1e8c13a8e931abe1eac28686330dca0f6cb6b866300364b0422e842902ce03d482f47ab9a160c746b292ad067a342a3d1cd0b0f4632dc19e816f063a5a3431992ad1ac91e8e18e8d6506764c14956831d1aca05bc2528d370a1a18cc3728d670cc6640c6b482cd16210c761248389094a34dc6b3878f0f4614343d58cb7067605541ce883f108620ec41393290cc61e5c4a3935b16223584a9594d105ae024c35080e72696087414d831d034e0d9467347ab8f46143425285e71a6d1e8e2528d370cc614d483491c5067632da277c4a503d634da252c4a52f8612f42778d0b067a134a277c4a5280235a458880891a160cf43b08f4a894b2c446b284a5097a342c1fb84ef011226b404944a59a16359c6b28b11049e12946b487a31ac21454b4d97770f5601cc53c47ab86ce295c52d8bdd02b2024a3d1ca590a6601d479581e9096e192c34e8375279d12966b28727284e129425b850d0a2a014c12990a11ac119b6029901a894b35a46858e91266e0de403984a48b8314acc2844a7a05e41dc84584511e4d11de7b191fd081647e2093c15d024d1186ace8f1d1b590ff61fe8f471e990ff61fe840922f1002e15f800a87b3014c0d0400b852a002a06ac05304a64e0c3d5400b8f461bdc379866d00ce29c437d8a0908c20ac49a8800b2e7a222418d87c4801708cc3d186f70df6196c379866d0c36019c6ef8a7105624d4416082970d8a002c23080d5310215249c8863f1b424d5423b94bb2aee0f6418d860723f511de40e805b01de362c32e91c481ab08cc3d186f70df6196c379866d0c36019c6ef8a7105624d441479515052e1b14504846108b611dc25380d50fba1704ab595cd0f8a1c945b545c193ae1704181963a8fbb3e6c00692be894f0c6c6c587dd0b82129c01688668fbb55ac93f87c4894f17047cd92b5094d) (ReplayFast.packedGroup 6 0xc3622d890903f707ec3a793a52f8616aa185c29f21ce468c170c30720d503e614f80c501f10a7e15b91e123460c146de906a853b4f54a7493a884970a3c19741e9acba2df20dcc5792d5e092a0b2c9c921a904f618382f9209d04d6310823330b1035e0118015003e008404a92b5208d02e605c8b2d066e2ca205cc33d06722f3a045c0d7061500be04582970df61c9401181e9026a196c14782950cc6002c37986f701721bec30d94bb028e57344ba832114e2545430586c50d8e00bc16493a530de56dc47e8491113246a407a402f8046196c14a82970cc6037499981f931fe13141f98ec7083e04f401741358046196c37986f701721bec30d87991dce29c436382ad026a051c4ba90512e4104d604582970df61c92045c0230cb60a54331800b0de61bdc05c808b0cee149453886c7251226c4a5d93a50faa051c4ba986f2b6d022e14e8165026a1c9c1478295052e198c00580b90df6192c0458e5103721b1c156928881170a740b28135051e0a5414b8663001602e437d8e9d1f0a44a493890ff0d0a022a0dcc1b905c20d2c5a241b9b15a3e1489490ff2296494c0318039095904d614e85c3052a198c05c86fb0c3604d403a8e9b238a06e487f413580460a742e182950cc602e437d8135280a29c474d81470d8e27a209ac29d0172059432d829500161bcc30d864b318e5c9c01182dd026a158418682a082cb008c14e866301721bec5c38165176e01d4a02832102b6380428d908682cb02e414e8789069e2e7432d8b7b157a008c00586f30dee186c5a8860b0d4619dc0b29441282e0c7c2b080c5091e12f20b2c0b916a22dec14e87890cb60a3c14a800b06ce059414f434f81722dec14e80230cb60a3c1a7944112160d9c0b2434f8c361bcc32d82dd176e0d362bc815a8697146c04942e18f1a1a8407398ad04fe0cc44718819265203149a5829b05920d9c9488f5d16d90b7652e877e853b02e414a829d05ba0d9c14b82e0861b01d4106903085c32ecc5bc8abb0a122d3a16ec65b0df6186c66e97c130a2008c10f874f055a0e1c3d28da8853b0a7414782950df60b8477382dd2f82087ca32958725110b8603382951fd629c216ecee71f2225941149465143d0596379861b02ca2d8214fc0e713f615c4395883a853b02e43258bb3053e2c4c5bc829d169d0a7e32d828f0de6186c14f81659f222594a8a822902ca3b9ca329666853f02e42a2429185ee412a112c6a101ce16e2100c5bf1961079e09c96f8826b2d24b2740b9852a1bec09a80b883af00b4820413583ae0a3cc6688070269075e33181d70df60a5c0d0805303ce152493f923483cf1bec14b81a1051e6334403800b00a63c7401186c52aba523c53883ad07063b9c22582c883af198c37d8297034252ecbe188ef00a64ad401181d70956297400593470401075e37d829703421bcc37b866329765f0c47780531e3a008c30d800b0cb6075c0f3900b0919079e4e5948f00a652ec0118201003a19dc27d9313075e4ef469c926703cd080602994bb1f1a389a0ebc65b00161bdca5d861b0ee6289c29292a12626389a09ac2bd251104be2ff90548087010c81540ff8a9e63440138452814b4b449988efc805f125414780ff005e02949249105217244b207fd1a3235e432c85c911e814b184cbbe8f3321e6429c85d88eb0c6e0c5ca7c8848805f439c17c9170800f095c29682248007000c03a80068007347c58d800319e6363c48c883d11c220ec41688430f9e3e54003824d02b600bc1298053014a03fc65f884f29c6069c6c382010ac21664bb080f481ff4e540b082d7103a54ec03f821502090296003800319e62c6c68f80c5014a32fcc668161323e037440e81eb02fa0a446a389670e0d02960298919107620b442187cf049a213c41282151b0203fc299807f30f900be68f8b1b000633cc6c78f95014a056c01780f4814b2e8c0978d1f00063e546c78007039233cc58d815b08b629dc53d8761123220ec41688430f9e1c241269551020a39fc01a8081026a0b743be8de9014a0d4209ad53b069a06bc6f4412f9a3e2c6c0018cf31b1e3e54003815b005e03d406e812f026a00bc19e8919107a238441d882d107e208c38481c90f1e30dc39b86850ac23b3c0eb9303061a162ca2f88b283af0b5c16c989b197d04be19e9054805f1c24126868925b9001e0018cf31a3e056c61298c9107620b40038d8f070e00bc1018ba2800f056c0118d1f000633cc61298c9107e209c41d882d025e32fc00382d7272a2e8c0a3833d05c1001e6128b1b02b6000c6799223000e032c3c980231a3e632441f8827108620ec416884111d204bc65f80c710fa06ac53b8a7b069e4c0c380875f0e1a1c3c46b8a5d1af2320ca0786b10c1a1fba097c1ab07320cdc4278ba32dfa04bc6c740079a3e632441d882d10861f9441f882703562c6c126802303ae04c45d1802f1b1e001c65f83372dfa04be1c18d80800f632441d882d10861f940d5824d03ae04c45d1812f0f9e29dc53d939505ae0d3c1a5870f000d00be0d59511109e0b5c01740078f1e5544a0b810101c6039414f8007296d00be9ca8cbe8007347c001816f067a00bc612814705c304c482a402f805e08cc0ad8b1b1a3e1e3c001816f067a570c41d932901264d2c14d884111d206eca43837f06ba363c17080f501ba1e84164431d9a86)) (q (ReplayFast.packedGroup 6 0x15c02980910796027c89192b509521164240886524fe15241fa4459813e0a644f0939687db625c0a9c3ed2976054a1f6c6fb0a660fb4ab394bb1342618ca2b8475204d0fb6bf383b106866464bf3906f076255dc1a186030a660fb40b78459220a43cc306890d2ace3cca22cc6110a660fb4bf3906f076205bc1a1860308b246bcab3890d1ead11ae1838fa288b35f9c1d883430a660fb40b79567060e129a0a9d573034105460a881530f4d08760d5821c88a7116c05a443da44243fa21dc03f2f6a199221ac6130c1e00bc93b441b8a46418a0dcc51d037110461c3831b20c50ef65a1813117790eb60a39055074f079c87d4067857e1a4434a80671f8a3af21d1cd590a3a545a01ed1111f7611b48764037806e3c9401a8f9e806f00dc01e8f1287332ed4bbb8b7c86bb48fcca08c5e86a3147407a432784fa4d6c47d4219a2223efc23590f0822700bc83440fd97b217e488640eb81121cf2048c05711e501961198065005e0efc048853b1efe051a048c06708561b4c03a814724fe188c9d39903256a15bcc7b40658cc647f41df8f6300ca436401c91ff07ee47c42f1904d08b64e9a032c66323fe0efc7b191fd0c1a01948fc82b9077901968ff91fd0c1a189c1df8f63081e47b4af488cf0f36585424a80618df2377a003c34303ee00fc393800700c2106c20e840f00ca3d8c8fe91ed046647fc30693a70a7614bc37c95e9291e233c3cd9615092a4e7c15c9807091e051c4ba8cbb0d81019603083430a6a14ec01f850d0e4e07dc02b81290c46166c0a3905119ee33e4589878927f501861a180072fde00fc0fb82330122018439886230e4e1b5c36386c3227e1cc4224843480c308cc04886230e4e0fdc02b83bf1ec647e474f91fb0e521cb4bf789f102fe03ac4f7861500725c347818e5b04de019403087f923da20ac20891fd23e218ac3168211043220ec41497db067e0be419340eba3f647e40339807090217ec36191f701fa133c029986f1d5102468ff80eb220a188c39386d70d8e024207ec60723ae174443540eba3fe24b48c382f713e1001e0fb803f000e0d42048c2fd230d001e01f81f706860d741d1864b0e4e015c094860d075a01fc21580070c464e9c23f83cb08b6044c22980911f6e0bf47e7409182520e8c30683ad0e4e192c03f842b000e015c31183cb274e116c229847f012243e417e917c81230eb401a812907461834393864b00fe10ac00380570c460f2c9d3845b08a611fc1cc83f708b2024407580fd074d03ae1bd80ea812343fc01a96210f7e1ed4048817f21950e9e85d80a9006a4e9c22d837b2b321ef497183a7087a14fc2a3955d21f90e9e07d8e2d015200d4971843d087614fc6a1955d10fe43f41328061074d116622d860d06f6547a229cfe721b247ccbdc951f0cce02a43f9868b1cfa4b8c3c380fd114210f2089c03f03ee0d0c1ae93a700ae188c1e5847f0e4e0e8c32583ad00fe10ac003860d0ac2601c24086b30d861b2c22484351fce47cc8b191f7006a0e9433380a904c6044c98580b0886b1c9c094872f063633e467b843500a62bb4445444995360d8221ac31b00a619721decfe7006a464c78680b1850e4482003c483275607e42f785af03f225c497991692b5202c4c7780070bba0fd21d6c3a30c9611fc1d6842b05264a221d6c0570c460f2c23f83a30c1a1c9c2098f631e923e0433383ad05fa3cca1d6cf81074a098c1fb98070d66231c31882871e710e8e1d683a3082610447c443ad87ee015c31193a72b2e11fc1e5845b005e47f480b918524ae098c1d280a905fa440c240926902261df4031912a87470e8c149802f12fd0e8e23f802f23fa461417e910287330f3403f802f08550d7601f834303ee0d44207841b07ee015c353859b06ba47f48f691f722c618341d1862f0d7a098c31183cb10d247ca1aec7270e5e0ddc1b880570b36103c09486230a7608dc0a38975230614d4801905119422dac66a8cd9067217b21a8d67700ae47fc2cd918705ee472a1a1d4bb007d0c36157914683ef00fca5d803f061a07dc02b86230f4a08dc29d814712ea573403a900325ee1b5a0fbc03f061a07dc31187a523020adc0fb91c505f243fa03dc06f00f610aa0fbc28d057e1434133862329764e9c353802f08564d6c1a186a7274e015c0a393a50642542c435897503ee123c40a849f08b10d0e9ad87a504ce014c95a8f1d0a924e5c2b786d308950c5e5368a1a861b00fc18694bb00ae00bc21a86a706860c5c15b90ca862f0fdc15b90a7217643f418b865706a243ca1a7c60d22090d0e35394bb07ee015c21a802f069e0d741cc937906861844c6f88cf0f360be48bf83bd22e90e66136829886bb09b4a5d802f06a200bc8e486110d4e470ca5d83f7235e13b4000435188260a621a7d11f00ae10d417c911a861b00fc18694ba86870be48c2430d861a00bc15b8920861b0adc02b91c521fe10d417c91808617015c3ee40f98c461e9201fc03f22820ab407c91e085c31b1c14fc0cf1a5d00fe01f922901f20afc8f040f9a3460a7c18190e6807f0a7c873803f01f2478201fc03f053e439c30a82bd1fe621bc9a140f98606468a01fd1a3053e439c01f83412d120b8201fc03f1fe645c41a182bd23c100fe1a0829f21ce5ee43fd87f70f86236c07c830b2d12029c01f80c50cfe0a6c18695631519) (q (ReplayFast.packedGroup 6 0x185e37d871b2bce4a0c30b85390a45185e845803f1e4e41dc15c946d241d182e6cb841a808f093456840459e0e182a021c045008e010a201ce3f1d1e418a011c02308050c5e011831685bb008c16e422d804608b21c1c023070504fe011813e889b008c22646158046380a0c6c023031912ee01184ba829b008c0a6460f80464cca2f4c0230bd1182e0118648834b008c0d2456f804615ba2ffc023186517e601187768bdf008c6cd45ed8046277a2eec0231b910a8601182a08ba3008c34d45c980462702281c0230a0516fe01190088b73008c94d45b78046286a2afc0230abd16ae01191cc8b47008c6fd459b8046369a2c5c0230dd515fe0118d9e8acf008c53a420f8046083a2b2c02314dd154e0118a6c8383008c0e045518046299a2a4c02314c9151e0118a5c8a6f008cbdb452d80461b42292c023149513fe011877e8413008c10444fb8046289a19ac6e70669139e38e8ed30759135e01786fe8717167c3a4421dae7631a20b2c38b043904f6661813d02c90fe6183908887d341e41f483f9080a41f2267c6c52c311316182813b293d130e1df884c8237046c02586af2ad105060a087688967116c26b906111f9100e0d280c087fb0ff48b9916f08063d1220dc147083512b62bd809288d715e404943a38a264cd21a6cd0508d635740ad83a3170e0d341bb8a8b1aa212ae017905288d734141a6940107462e1c19e86aa87475f0c1a6cd05069a12ac0ad8d59170e147468283a3260e15e42358c04895712ac5c3833d1a0912ae1a68d04891f1724187446b80ea357222cc02f053110ce7c8926e87bb438c5b9833919510f565c197a88647055436e82110d760c8a1a7c6b50d720842170ca7f007d0b1610689b08553154c49f429f8c4e6162133c02300920abc3d54237acce17da100d2cb210103b6658820113ce03b20f9c42f0b6d07162479242837f18441a741098c6203fe14690a680d303fc80a8069021212ac0e28fb72efa1ea41fb81bf08f6404c20284c2837f12ac1d88fa309be404c37d81bf0e3503fe03481c51f6e12ac1d8977d0f52136c27084d520263e8c80886fb1e6e1c6a034c4ab076201a4484931b2032042414b9017038a3edc30b886f03e60fdc7ed826f321e1fcc3fa88d101fe400420b9013060e08bc11b40ff8f36116c25581c51f6e185c12e83a10c5e194434188c5051a3f0c1ea92fd092a12cc07f901083e73f6c25583b100d224240848297202e07147db861710de09bc3fa88d103e63f0cac5901308f611aa0f9c28d021101a6084845b052e405c25581c51f6e185c1d8886f0c3e09bc3fa88d100d2226c1c890132b160b12034c4ab038a3edc30b83b110de042414b826f0fea23443f9879b04661d2c3a2873f0d2240547fd82c5202e116c25583b12b16404c38f849503e6400438d8069116907ce3ef845882130aa425583b10df65a9480b8f15038a3edc30b810908a2643cbbe8e5b2002116c7e182671fb607cc4c0890f20221b1c18384d51f46405476a829f263507ce0e28fb7021212ac1d886fb2d4a3c5430b8e5b1f86405c22890011fb6099cbbe845b321e07cc7d18f372022135480a823326360be41708fce855300bc1ee84ab1e2a404c20381c51f6e185c08483b1085a0aa4c878e5b09b63f0c80a8ed5121d0f762558f152026101c0e28fb70c2e04241ee9000858b0a347e142a98956101c0e28fb70762643cbbe823509be4c6c4848237a02257f47d141f3895a071614a9017021212ac1d88293050e3c54b528fc3007618c403195fb0f762354810410982120a4c0e290130df6405c7db84ab076221bc307826f0fea23447ed81c52026042425586fb202e55c4800983d08d506fe2558fa309c2136437c90152022567c27e8551128104260e2901302de3c540848fb71fb605dc7d181bf202e07cc9d284ab0c2e0ec480a8237028e404416284d51212124c07a42379e6e523c80084eb086507ce7db8fdb06063f9a0dfc6fb202504262558f1500760714809816f07621bec31290172d4a183c7ed81771f46015424081492cae4044ae68975028e0c8411b81091f9e07cc80182630d7a601cc598f9b0d8606fc2978427127e0fd424e95b10552401c7e1866b1f8d07167ed817f1e2a0a4c0bf8f1502f63e8c0b784ab076221bc025802f051a405c7e181c509a255a480844c3852e405a255cff3095607dc7f380911f9e0bdc7ed44ab9fb63e8c25584ad860e3eda255cfa31fb60adc1828fe6858b187c03a82c52ca63f3a162cfdb05ee0be47f382c51f6d0d366ac84ab180a01cc03a95531aba0d34a2044ab9ab20dd4a20857b02b512a6065949c86cb09340738364894f18bc3189124894b29849268409105d123e5ab8f7707fe3e2223fc3f71c9e0d0c2738f2688b3105c3ba84ff0ce504d609a82ff057e1f1217fcdaf20aa0c2417f90b287db33b447a893486cb1cecbed42779a560cdc662401da9760c2c0c9819500ae094c111821f02a664cc0118623274e4abc3538549029a0fb413b836106ca04d4157848f2cd219ec261801d08950fb6017927f274e188c011842b10ca0fd42b786d30c0e0e1ca0d43cb88164f7a185c30b312e0c2c0f5805711960c2c29d809f25690c2e185945700ae01644d8430b86160f2c36395670eb6066a1e5c1a1009a625ca2b41538796198c0a943cb82a614ecbcb862307da) (ReplayFast.packedGroup 6 0x4c6406580f529f600946778fef17310d3e9f1883b26524d2c13087ad01ce090c42187e5284621f43e788450f1e255cc5c92bd27aa350c9e786690192031c1d2859b0c720bb436d870d05be0d3c35f431d85f61b4c36a815b0a4a01d45668bef182e4d0412693d90f1e0e6cc5c97d7184a210c5ff887d32624f5423380f485f71b4c36a815b0126149403a836705f62b344cf89a317de305c12684470f1e056461294fb01ea38bc19b833d17a6264c59a415982b2172a17dc3670da61b540ad80930a4a019c03a837514423a3c5128aff1a2e0bec6fa800285f72bfca7d891501ea3474a9984a8854b235c3ba89f9054a0822177c6e5316a0822125c71900ea092c2238e8e858f347c68e82c717dd092e03a82ef008e092c416883b106622fc38b815b00064f8457f8edd27510bbe125882d10761c643a1874100ea64cc11f840302b6111c9f0424b8daa13ec38b873f0e321d0c3a087010ee201d418e82ef3266051c201844720c6125c220902505ae0bec28b824b0c52135a28bd6f316b5135e8fe9933028e1dc42fb913105265f9c15c8f631fca57648c6431d8e2e1c643a1870100ea0c740a38403088e418c24b902505f6464a201c1470805125e5b4813117bd0c7638b87190e0201d418e8e8f19a6347422093031e4232a2177cd1f1b0e33cc5f18c2529c64c0c65f82d7272a051c1778ba2888f0da41ba8bde88831b24a718c22863b1dc43c984d70a1a1b3445b932900ea5ddc18e92ac8053145c28a84eb04a21e44014839b107e209ca20856100ce1e4c3a9820d08824e542238cb303065bf46704441a882158412887910736210c43e86d300ea2cd43b1856901ea2e84b50842f0882200c5cc444780ce00a4a2085610f261d4c10684eb04a21e441cd883f104e01d49ca85630ec615a407a844719e2125c65e44478da6111cb50456397be2f4c24bc3372df9111e3c986d5088e0824b6d8774805301d41b4837517be146c287802917b615245f0431d95860cdcb8486e7280e5c1c13a97ff17c900a613f807500ce1e4c28d802906ce2f6c1b483750ea6265c5e68561066e242a014c50f04fe01d43c8825100ce1e4c1cd9441107e15842bd84dd10461d4c106939507062f840148bd484ff01d43c882510f2617d428d850f0a3a17ec1cd9441108621042b0857b0ac615dc3e7887d11d22a9459b8b2f167212dc37284970eea2cf4599869d04fe5e7418e92bc8bf70da41ba8b2a8beb01d4bbb92ad06d20dd419e8b2a8447088c43c44c181ba13022f9cdb5160912a612084a8837304e40dc42dd8daa0b72011c385004504fe00c813e8bd3014c54c424582de09122e8c63b1ded16fe2ff85ae87df14ec1f745b980ce4d1a2cdc25f0ed5001636e80048b17091c5474031857200c2000c3ff000102f615780bc898328d40d2416782ce13020c6c7730319028602580a08acf134449e44cf925a1e0223dc65913650d8e2c5951485e32c346a389cd19f90ac6c55803f08124c3a0e0c377164504d604994291a2d01f603e87ea808f17d457580470e1502fe119800d8c3e594c00682bb0381003605f82bb08b2002c30f86fb2ca60aec09a82bf056202fc723939f0e3600320c8c4b11601019e0c880670d2e1a64b2941c5828a1d220e0d28913621d34365914e83230aec15f92888017002c34c85e8801700bc0c882b1038208cc15d82bf017e1164ad8800b038a00349cf41c1af2e1e5c44241918bd2002c96f861f04661a4c2dc8e1d0b364fe4114822105e208ccbe08191057600bc15f81c1273e0714aa942f18c3e002c34982f10b7100863778019004e0a0c531400b8576002c010926e838317cc2fd82b1057e3742010c00b0382008414295c70bf60ac415f84bb21c9070608c811d0466116405f988927e9002e11981c1001641a2178c2830acd070605f8067005e1b1ca178566817f064405f82bf038200bc9ad82b105260bc425083632b0e17da178c807251107067228191a7ea52bc9fa806705620afc14980bf005e4d6c11b86970d2608249a8835f06c6159c1788229287102fe14980bf032211ec03382bf3166159c36385f68323064405f850d00ce0afc0e094ef09e258041589351047b129c20841c1817e06440368071099e58020c8c0bf321a019c04a8197013202fc37c8191057e1d4414698cd0a660ac40cc8297052608f451b81c10b520bd630383f0847b187c2df86c70ace08f429280f7129508f6115823d2d56186417a45bf8b7e1bf21c8c9a52a5902fe34c8067a29e17442f4823300ea07f41c8829711be0b043a684651ff602fc03396248ba30aec2e845f1860e4c7a2e8c02f0532453c34886950ba117a60178dc68bbf060c52040ad815a0cf419c8ae88abb5ddc57f44a7874e38fcbbb8305255900de46e88d910a22344329862f094e00dc1dc445d8dca48542a4852f0452157422e45db8c46082472943f187e2176c868830521b9176e184830723310fc681a821320a90a9e81e83f1007a63542368301054d0fc67e88fa906023eea10fd4010b3a56ac10f852b0bd1087e3a7874128021674ad594372b521e542ef821f0a8e0fc447745478da61b542a382dd1ec243d413e421f8f2a5004c7785db0836087cad28bda8bd31d1c3a0859d280256a47ff95e72506164cbe8874b0e9e565c30b80f505720abc2fb96671b6654e43b785f10bd1))))) (q (q (q (ReplayFast.packedGroup 6 0x2cacbe397c5053609d473a935f04520cca01bc0290da61b5401285250d3a158403a809b16762cf45938b33049e1e341cb8d9d315a039c01b409b86ea2dec120836f06ea1d3c2b0809a806f4f1497c860d286100a628686d30daa0094292869d0ef2005403a823f00520dd409d836f020616742c981350a2607cc01b8ad916062bf45808af1071e06b421880f305e6141c0a78eae806f005409d83750daa1b4c01285250ef21d3c01b824b05e6074468c41f3804a1de43a786d300ea2f740f98d0c8497005409d83750daa1b4c01285250ef21d3c22f80371a4a07ce17981d18a0e2e3ca44413596e22ab425e845f16ed040e014836f06ea01d411f874f0ac2040c091c09b16f5040e01483750e22143403a86d30daa00943a780150a3a147c5f18d0304d639d471e8675152e14dc281409b96f22ab45a1895f12c62d943c68158805301d436986d50e821d3c2b080150136040c0148b2d12a625545528b3b164e0f1c13f40298a1a14745fa8be3195a2b445e3833d04d600a4a824103967a147461a409b80ea1b5436980250a4a051c286859d0b2612dcbd6809b1862307c700843120fd026e03a859d096e164c36986d5004a08fc292810301362b045678acb158a51dcb77977e81371b5436980250a4a01d40a3801501362ccc09c90548207044c05c409b80ea167425b8e2f0e3900a614d8e74804b1b543a087930eea1b94371877b127e235c3a780150da601d4012836906ea0a94a228be1179a0cdc8e2850f0a22144c5f18bdb0bf6164c0a997d1005210b2012c7410f261dd437286e3127e235c3a780150da61b5403a82a5288a2fc4012809b16ea0bfa04dc741127e01d400a879311ae1b543a782a50eea1b8c36994450dca2fc401281530ef64dac93f8029085a1d043c987750dca1b8c3bd893f00ea2f6c2a3832680530a4c01491c50a22027c5ed403786de335c22f8cd080530c0c17b90bf216e134485e4025828e1c7471f82f70172412c1b7851316c9005636a80750f26092c01280150e9e00a408182a51d1d00a600a874f04961e4c0128775127e1dec46b80750dca464c1ee8153006e49fc0149877030500a61fb8028806f0f740d09897012a060c014cfff1099005601b86d504961e4c0128775127e002c37286e30ef6235c36980750ea60d9c106801507ba00a40d09897052602540c18fff079216ea014c3dd02524dac93f809b00520f5419b82c2805300a419b8aef27b232fa014caff1a3e0b1c3f088b92752056a00ac24b004a24fc00587930ea60d9c03a80370daa1dd437286e311ae1b4c8e28135002a04a49b5927f013600a468e8ca915460e0466940298daa092c012893f0f261dd4371807511ae1b9401b800b0ea6471409a80150da64dac93f809b06ce00a4b4f80028137156c18b804b1e3900a603a824b0f2600943ba86e5006e24fc0058753238a026c00183810051005603a824b0f26009446b87750dca00dc49f800b0ea608348e281350dc61dec36986d503422e2c82a81232fa20a4c00a830122b2455c1a3809b09da454c33984130ade583204dcd811afe15a4610401583421b9437190d103a2005404d804d21ea417454141d18342625c54192c32b3a4172091c07504961e4c01288d70eea1b9401b893f00161d4c8e281350942068436986d505de52a42ad80f5303e048c740413586ce051c38e83ad2156415442381310a2e20fc5cf88272dfa0e0424b40378496009449f9847006e092c01286d50f26235c03a874f02065f0c871919282070a94223403784961e4c01288d700ea5f0c1ee871c804b1b4c36a80750f26149404980250ac2040cc99803715fe2fbc68b8b7301ce07443e38875026a0f340f98cfd0972346c29585d683e71b4c36a815b006e2bfc2928d17020601d45f780250ac264cc5b9809301ce07443e3887527aa10bc09a83cd049664c422e80f52d4215cc68e41d195fe12a473f80f5326233f201bc075004a15840819933006e2ad419e84ee806f01d40128561020664cc11f814700ce092c3c9875306ce056c04980e703e61794049815b0f1e0e6c41d93290d3a1eb413a934b01ce210c3e785610e4e03d416589fd263a5544453864b0c1a03140e8807f311e124431f8cff006d07ce08186d50da61494033824b0f2600942b0875306ce056c03a8c17268262e4beb846f17fe64c407a41038daa1b4c033824b0f2600942b0875306ce056c049869d0ef201d4393804700061e3408181f3073627f498e8acd108620ec30680e72aa21f3c994810505a611bc37441f386ce5ddc28693cf0c965402081c6d30daa056c001878d004a1584049852500ea1c9c57f8edd1a2e096c9ea8d43085e0f34a5489cb08ba38fc5b980eb19f9009636986d502b6024c292869d00ea1c9c17d831d004a011c00194410546096c21283972c864efc68b93d51a86183433395e928761a32012c31d05f61b4c36a815b012614940128aff1a2e090407381f302061f8c3e381ab035a21d46698d1d27aa164c88341f38da61b540128aff0a4a345c18e82410126019c06280cb2f8603d45b9859d32620b2c67e8491011207ca012c31d05f61b4c36a815b0126149403a824327c6210c41d87e52652009458c947105365f0c0a38a2320c6076c9c6820d034e601457a4025863a0bec36986d502b64f8c42187e5012636ac292869d069e) (ReplayFast.packedGroup 6 0x579c21685651c0900de7d38f9d1b0a13442a78fa480535f0c71f802527ce1b940a38535046600542d6841102ce179c937986b0e460af44368e0f14523612012d7c3096e04ec29a8147097a00942be8d0c804b051c25b813b0a6a00a40129086805314d4be04025a7ce344c57d8d0901d212f4012813b048214d41108eed31e238241e68d43299221dc43f81750fc209942f396e5035a4bfc667922b1a1d00962c380151a2900861bf986a803f044400e98968033112c1b0401780a6094c0cd815f02ba183a00ac02f002e00541628067002a00a401286d50f261d4c00c802500ce1e4c3a987190daa0a847838017002a1b4c0228283013500664bb8458802f00a400a8075028e019c00e927f0706005c91a80190e861c6438a818d2d12063c0ca8e8705923994115871b0c0a4e7a00cc015005201d40a38459004a019c93f87930ea608349ca947a802f01d40a3801d0221005615b80152fce08cc36a80250da61e4ca4186ff1b76028200ac0250f260adc00a800b26b61d4a00ac2b70daa00a401286d30f261bd42f780150ea619144ad4015856e1e4c01286d50da61bd42f780190052005403a87730e321c5c00b801f004200dc7bd8f350a5615240e285451f3602e42bd84a4806f1dcc3c987190daa0adc01286d30dea17bc03a801500321c5c00b801f004204bc05c82b903a5007e37a8917099a04bc15c8287065e074c05c40178e2e1cfc38c8773056e1e4c01286d50da61bd42f78019002e00a403a993326fa625c1c1858d1ef624e415c8287055601140938037003e0fac30484b3068e2f7479e8e8c806f0fbc82b93f11212119200cc017004a01d43c981470296045c033875326b60654243853b0061005e15b80670f26009436a86d3002e006402c805500a200dc37a85ef0c5200a400a80750ea61c5c26685d9014a050476388fd2bb212dc7fc854c814b009402c8051092502861438044806f009400a80750f26002c3a987130692407c65a8493096d00a636a80290dea00dc27f893f01420a3423d40a1805201d40fe8293006e24fc38c8e67004a1e4c146876d013724e42fb403780ea026c0a3802500ce3c1c10680292ace1bd400a8293051a0af49e9832f121200dc269409b804a019c783820d00520a4c9ca8197070237c2014c02f004a002c36986d52a02520c15e802500161b4c36a95012906083403a829300520f2404f903080530a4c012800b1e564d6c00a807530a2242424984b7013600a438d8d391a7a143c102409b8016124c48484b730a2027c0a38de10c66421a01bc0b91132161415340298f262504ae4991105b90096012874b0e9e005436986d500ea1c9c01483f7006e051c83191ff013614346f384df04d600fc97f83bf259a163c8b18f630baa01a48f98263021a05e41d286670152119ca86879d21b2018c058409b80ea1d3c0128037028e418c8fc8535094d00de0a98110805300943a0874f0da601d43c980290eea24fc3bd86e5006e054c04d927f26d63ffc8fc803f23da159c8fb409ba0c60684149879e806f106c23b9911098500a6012874b0e9e1b4c36a80750a4a00a40a3841b20c600dc2ce85930f820f0c0524037802a01d40f3851b094d00a636986d50a4a00943a0874b0e9e005403a879302de054cbe1838311f6464c01f91ff0c2600a483185d109be1312014d1ed007e49fc11180a11ec600ec486802f23f900963a0874b0da61b5403a8793004a14940148153006e04a493f82232db60e0c0508fff005e5e5c23f8a39031e06545ed81c3153617b44a781c71d8210ec24680ce806f00dc01486d30daa00943bc81a1052e540201bc02902a61d3c36986d5004a14943a5801500ea143437d853b0a7239a438d803f069a2f6c1d0803709b2026c03481cf18062b1c5df89910ce1026e3a0874f055e0ae41af935f10ba17e47c14037a0aa41dc845908d2ae2234c4288c3f060601a415c902e80531b4c36a802500ea051c0148037002a04e404d859d0a4a1de43a58ff720aa0f0c10f8303067a0ce484385b5205e329c37d8cfb05263b4423f409b813600dc03a8245002a04e401486d30daa0094292869d0ac21c9c070837506de040c2e388bb116e1f6c44a888d10ea227c50584e909ca12bc09a8c69189230ec62f829d1a8610bc1e694252a46319416d8c62826b039c1c785c7117a4a7445b93290f5a1fac73f81050192072c06587a3076a593c0b986aa82071b5436980250a4a1c9c03a80150ac21a740148037013603841ba824502721d3c6418be318ce040cae787c70f924ca43f082d303b20a6c6dc41038e4e01d400a8561004a1a7436a86d30a4a00a401b809b01c20dd45f18139028e032c688859705e6139c2a281031a4e4b1429795468207165c69685fd00290386122813901c22fd45e38c83186a30741b4833d0f1e061c71795052e4a15c404295e281c304e42e388bb116e22f44468875253a13a4ae28bed17ee0d7489d83292a5d026e01b80290da61b5401285250d3a158400a807501362b14ae28ad08137091409c8375160a2c1c0708ad915fa1e342e3962b01e622ec45b8ae925f2223443a83cd09ca1264257842f284a548c0c88b02806f01d401b8aa506ea2ab201bc6d30daa00942928015006e16742c984bd01360dd409d813481371b4c36a85250ef21d3c2b08075164e2ccc59c96c30862)) (q (ReplayFast.packedGroup 6 0x1c6c1e90ff00e2049449394ef041e1bc486590fd09a2060a092d83d21fe106404f9103011a136c26891012f2643f2084c109024902ae1d880aa824b0ec40df91050ca6115c469845b29be10fc4288971077640bc90784df099243fa07fc0ff007e04a4bcc864b0e3643cc31782c1220a0f9c329845711a6537c21f8851002a0eec90798c72b41040e09480ff007e5e6426f90671096234403381032ae243ca081c10302f6432a081c0710206440407f803f09be192c91083e7024a537c0464125824a20342b2410381fe00fc26f864b2442019c8828469011903feaca80392b2e44140df90ff22021374c339573220243e487f83f7082643cc6d888cf0f36040c87e86c501fe13acbe894a9145103fe97e80fe8207118c50340aba9be25c421f408d821239c2042c2d50f5a023201cd5670572021405590cb00723d5a055d56714fe0ae404283b109ee07dc003806501560c0c79940abab2a559c0be82b9010a040c1d884f7000e00bc23c845b090600e405541038b9e4412042c2bd02c2040c0be847908b6120caca8085211a0c248ff408582e602140b283f913e105ce282906282cb1cc404241618206057e15e902f21b20c14865415da17627d4856410394fe00bc1d8817d08f2116c2419595000e07dc032808525b202ae88090f9220606fcc1f910125c61a9c87e85412b3642b2042c173209a199c334830c806f00dc5c480112f86356a01bc037067a341a01bcb0f069a341c497884111d220ec994878f0712057c1238a5314a2040c7ab808502ea05746038c770d42039ca8283b5015600dc334955882bb05740af850d02063d5c0bc816120a90576587824702be14340818f5702f205d40ae8341010a0d34683892f108223a441d93290f1e0e240088d5b14a629448c98d97276631dc6a086a101ce5414aac8683076a0a6c05582ed2c6206c46ab415da0aa2c3c1a68d07125e210c0088d5b19c6554c0ae8c0702c2507c587834d125e20ec1c480111ab63f54a5180fb1aae06d41da4161802243dc6ad4103801a2c3c1a68d07125e057c28681612aa6040c03f80b1076205bc14988430f9e20fc3ed905512fa1b64062909082c305bc9fa80111ab6058482a854329de09540dd87d082c3057c28681038206352a0afc15f161e0d34683878f0311057e683834d18ee1a84587892f10764ca43d6883f104e54143c7838f048e294c52883a92e4a183431886690ffe0c8c463401793ba182a008cd0700222e2419e8011002e341a0aec7e503560c640b240179d2e4ab2008c5c302c200442998d531a962c3c1a6824f00e6338c2798d57037a14342e194b106ce0f7c2f480170ac2031403f8e6080232c3c1a6801100fe05741cb8c7682bb170c01685610022019c129818b0eca0374185815d02be159420f8d408023066c2b0819d0022014c37682bd325106760cd85610b8619b4016419b87b20d343c68b0f049e294c5288d0728820d9c11c815918ed0586683802d1b2e5102037d8cd02c21b9c0d194a500de012c78b418984920e7441f87db03124f7a015c139067a144c01541918b3e13c20c7c7210d3e10bcc9c82108317094c029819e830f53cc45e88e9253a16043c3869f01d253fc2d892f9257a5ff4064881282e70c0c8e5416799fa060c19e98cd1701054e29d81a082a34e9c35380152f2e0074c6386d70ffa25d410489612006036a0a5c5530ab611d42af41418d820054c034135aeee34f2097c39510861f3c9568a0129a62c52093c39f016103960728104824b11f4c0f4111968606745de410d8f220f2c9564107a356434c8ed83531fc1040e09491c5073e05e405840e1808e0f6458940bb81764872058c03f00033d5c1498f57000202c2068d1a130a10006ab391c52abe4724865860d01a20d0c20991af000213ac276948f238503468e290cb20aa557c8e4860d03161fd4468955f239236c408391ae81633d5c3f491ca80b302c48c9860d00b2447c12f86312566116c23a97e7236e0fdc1d280a90cce034482a9443312503461d880910902001c8aa8f4f238502c68c980592566116c01a860d0cfe27c48e381d525d20aac89b40a585f20ff2050d7b5057a464a040c4610c7a190c37f40258036020467d853519ba0094685409b8cb61b8c37f408180365f0c62e8afb0102343425e851902ae039c2c5813901e9020600d8afb0102026c67d8993002a12f43e58c5d1a265a3482980e7052e0a2c1988e7e813703d400d8029010205b400d87970a5663c490181253135020600d84f9096e2bec62e80e7194e006c07a802919f65f0c25e81550266147c2c540458a3e620a00dcc5d1a22006c25e8afb1432285468983510d42039c1c7824f2d360e4491f98ad00fa22dc4618081010a4ca49a587ad0cd2029c0229029006e0732022c3d3076a584c0a88804806f039c0d581a905d9006e0228d11006e344c62e86a115f6039c0b7824f142a2864b4d8391247e62b403e88b70c1a4ca4416934b0f5a18c4031809b0812006a04dc669014e00d4047879d0f661edc96b88c501a20b8ca4d40378a1a00dc67d8051b12e007412c4037806e3442022cd131a222bec03f809f19f6317411280e70722101400dc01b007d00de28d80f480535fbcbe181471c7e009429a82330f2e00a433190690e3a44c4bcb80ad01721b8400a80cb31a616b420880372b52) (q (ReplayFast.packedGroup 6 0x14c0e4802312ea019448480f501b20f6c27e844f007e01a421a8ec90152495426a925081b3014c018850d0252033e03a8077897a006c3e5833d2b861fb44218157117e1b346b54065804610540298027307a0ae40278df311e60454c4d942a806303c401140278046103ca5d402380ee0ae414a82870046009c067802300ee0a7c29a8b1305120154ab482732a16045c0a38f7f3166052c4ba83210bba0a1c06c94ed05560adc26783b10a1a04a401d83dd0a8a25749fd888b04ee01944a2802b16d5009e15b82bb05263d5c03491c900b2472a011c0770526033c0118147032e045478282b7052a0aec2138030804701dc14380d9032e53b408b8027019e0154ab48273056e0aac15d82b90526051c0a68023300e1be436095b7092623f444c83ed2321065e067968300ed03664968077819e051c06c837f03ca07bc1c280cf032e0afc9d282bd08b200bcc59968900ee25d437a8285200603bc02b8f571d0205140de4197800e1b6206cc0cf005e0c840a389752b9a0304c5980bf0dea070c22c828501b202dc04883e501de065c7ab97b50379036680180d901de015c164947d1eae051491581bd08b63f620dec107037a432449d90c68387001cc1d41c183822c120dec1072efa51b48cf4197878a525c05240cf8a7652ec0cb81bd0a72019c143805324fe39ac37a801531660a149ca80b72d12013c1aa8a392e0216e42d78e27019e3a020cbc197037a0a3c0e1811900a624b494183c52d2e374c1568e792cce2a1454383413129070e0a283fd014a0adc17b82b4837b065c017829900a60adc15d819500623eaa0ddc60d10f506d6b7f849f09190296052814481e314ac29a801501e206cec5983f283633d8c20591fc835b0fdc033843a8353019c24941a39eca5e420cfcd010a4207a20cecd2b0a2a00da0cdc5990ead062e5fb817d1779060e69a8c6b02fb039c1c84171826605d2085d44f15b103ee07d83b502e2042c31a40e381c658e20bac247036601120b9d1d92a59059629a906881573d5c05591c4827b5f9c09e4163a3fa1024bf3918c827b0a4cbc740f38db24fd4b33813c8177127c05d40bd802a58c4a3285ab05e902be0b18015157e2ab405e80f3015e2ae455281ad03c24ed20b1c163156a02bc55c84af096226dc55b416382c62aea079c0af157202f45528575002a2afa057c0bd154a005455f837b02c62aec55e8aa70d4214fc4928929155a08fca019411263a210c41d86850d121a0443e9329105a12f42c88da3156603cca389475085e02bc9f487ef15560b7ca884163802a2afc05e8aa5284e2ab205ec075157e05cc55a8015157e2ab41bb8165017a058c0ba8ab90ada246c44180ac82eb165400a8abf1102058a0b2c015157e1c240b2417382e62ad20b2caab017a2ad20b1c163157a1a244ee84bc82c72adc3cb80bd15561c240b28abd0f0e1cd44828839310a2ae4901853527fe058c25e40bd82ca2af455386a102e64ecc25e80bd26922ae205ec1bb06fe52b42ca80bd2c6105ce0b28aad08aa2aea0b2c3771559058e55783b30b062ab455e87870d12058c447888d10e62404238849b0e661ce42178367157261a45554163956e2abc28883b30b062ab455e868909c613a425784b102522ae40b188731206126c1b38379310e2a920b1caaf0766160c5568abd0d121c9cb5b8471018a10bc1f09425154a2b4ca088aa682c3549c6ec407d81ce094435086cd072258f491f807d116e00d4306932925d24d2a0afc1a5053202b415c812482bb058c0c541259f22259414c8109925a4202081c6a1049a1e3c1cd89fd263a20ec30687ff130903fe00a8fe300e633e206fc0411ead035e4b287a10531014604f8050816b4c4c42c8ec6814b0294b4b403d807a11bc7c740ab880e46aa050c07f01620ec414b810680e301fc05883b10141010614990cb008201fc05883f7321d010603f8007024e02c48e284d107620a4c11983f70236474c8d490cd013e046c03f80b1028e07e41a98fdc807725945b04033aefa00fa003c03b07ee00cc22d80412efa001a020c41d007d00ee20e803f00d201041fb803308b6107401f841723ce00ea003c2b9000d00ce1198033082e107421083f7052600fc0348041051a00e401dd77d00e243ca01cd8ab23be24443004033883a00fc15c8007046601241fb809f2efa00ccc0f80df016a0c1cb884033883a00fc15c800707ee643cbbe809f0466030415e803916aa00cc17594c50d8a153c4b785a4806700e45aa82b90066001a01cc2b9057a034c04b8049027e107411982b9000e0fdc01f977d1f6200ce15e8212801b005400640078076001c20b90f30df6440c01c803f07ee00cc03882c1220a02ac07f902e80e31bec42d9102800f43fc0038297205e040c8814007807608cc88283f7000e4e9c14b803f084602ac092400788b600ec119910501ba01c401f800703ee557c23c83bf2206392c87c81bf02b901c601d823307620fdc038802f22060424211407180e200bc8814071876200ec11983f70c960584211403b85c20ec4017828d2206429c318815f0802116c33c90ff087a2ec403880d6806700ec7998097013e5e6401982bd31d604fe515928881af00ccbcc803b1e66249c20080dd299e43cc01d8f332f32065c06b822d21fe083c09f856721f905868829799015600ec7998125851a) (ReplayFast.packedGroup 6 0x24a018c09300260404072824d00420054b8293e1108223a441e88e1108621f43e787e5107e223405d80a90f1e04ec27a85870062126c382870303be076c34280c7042a1d7c3588105025a31b44df89c318e61fbc078412d881610242744013820203941268021002a5c149f0884111d220f447088430f9e1f94054878f13b2275463a8bc7012604ec27a858709361c1438186b12632508c0ed86850c9a031c06482150fe20414041801281cb02ec56e8ae500422b6c05497c3015e092419e9519107e1f6c0728ac10bd6024c57081390745039619e8185012502ee05480bb15ca040434497c3012602bc2c1824906ee155a05dc0a90202093404983770ab102a600a8c9d0042005401b8ae72f862d4c04481010f1e024c028c51f067a0622010c0a901260084028857906ee4f62028c051002a008404980a916a614740994051802a008404980a903d65c149ec85790af62f2a010c13500a202a400a810100422d3c0728af7017503963cb801516a604d404980a9049a5f3c2e98b2700622d32010c13501260404054812d002a0cf409c802b125e20fc41e882311c204dc09f8c9d19220ddc831830f2a36051c16b8c97004203946fe82d9188904fe0548101067a24bc41f882710461f6c049802b027204d4126812d002a198c2f3814d192a31041bb813f02aa47f4189875d03022474192414d8cc6414a09fc3772f9a418c2b0953f028d04de19e91c5026b024c08080a9002a143429a853b0a5e04cc5a7802b192104ce0809777139a0ddc19e8b52815300540998ae515ce04d40f580a9015d04d60998ae5002a04be0978ae6826714d42f38ad5066e1e5c00a8ae702662bdc560413382021e3cb76883d11c209ec57185d3096a2b72096c12d026a2b9429a85e715aa024c00a8ae70f2e0d9c080878f066e04cc1bf8ac10486161c09d820b11421a2457185d315b904ce0968135002a2b9c572853501ca0e1c38481eb2a7e02bc2b097cc825b00541b381010f1e5f6c41e88e1026e04b41bf80e50e124d642b08759026a024c096837f01ca07ac080878f06ce5f6c41f88230fb609345a7833d02720e8c71d8c91188a14bc6fe412d827e5f0c00a813f012604dc29a824d02021e5c2f38367025a053419b83870f1e5f6c41e88e12a3604cc63d883f1046122c24741338126005409b836702021e3cbed883d11c204fc29a951b049a1e5c2f3812d029a174c5e28797278e14d42e98015026e04043c783672fb620fc3ed824d0126198c0188b4d02660cec0aa8181074601fc647842d145226da0a6cc3d1772174c0188c42827f04d400f8b4f067a0eb209bc1010f1e0d9cbed883b105a210c3f28135012632743cb85350bce311c09b812d179631fcbf785d3278e158464c8b530266266a09bc36706fe480c07294e3193104d60498367026a4f64bbb85790af6147400a8b5303d62f2a09ac135002a2b9a09ac09306ce1152096c101049a04b45e586892a4e155a096c1010f1e5f6c0b088428203040400a8c9e8203024c096810116a204e419e80d90a2612ac649412d82022d4464d80a98152024a080d7c30e4e04045e494271935040603997c300f2326a054c37726fd01e6072810118d60da408080e518d602a45e59777025a00dc0f5807916a504b60808c6b06965dda054cae706d602a2080c10101ca04d409693af177904b6235812c826b2b64097d42715810406072810115b20db409780af03d62b6c9e48092825f4dfc049410181ca0404634809306da1152080c0e5012615e49d488b911c20404096c36d27b1040607287092ea2280a078cda318dd0396097801501e23162071c177025a04dc082810101ca038a097c01518b204d40978bba826b312456b9403107e210c3ed87cf026a312cbe18b4102e2024a09acad718ae31240ee8c4d0f2e093429a85d318a600c4049412f825e03c403a8c58825f312462b80150f2e5f0c62c8b4101260ddca8c8a8b107a3144470852b2a36480c62940f198aa31241bb846b288103668e2800920a9034e09c8092819f04ec04940bb96a62c9c0ee84bc81534aec04940798a3a024a032c003174e509c59a4055878211d42e4404f803a054a018c3790b0e2152013c689006d008e1a68af918b6340c2de98ac80372d8c5af94271651002601880650036051c01181f903e2002402a804f004e03bc0d64023809e019400d814703f225d4013802302524874033850d093e0f6c2469313019d013e032801b028e008c29e85011e0a13f4033807503f24e94013804f1da2225c24f8119091a24cc2d2404f83f2201c02798b33085013e033848d26264b6c44c8ced2325006e03c801b00ce009c011804f01761232027c2b9057a013c479928880f3006c029927f1cd6008c054853100f2127cadc83f48153006c0298e6b004601e424f95b9308501e600d80230456014c0328f37075d006e0ca805300ce01942b080270a1a28e473281a700f2169cc6b81c7008e16cc98980f500362f743e697770fc235c441e93e080f301940ca80531cca28e40338027091a155400a85a880cb019493f80650046051c29d82b3002a06ca034c4bd06ce2c4c00d833d026a4ab4097808916290196011806500a600c429e84fd00ce009c034890900ce61fc07a84bd27ca0cf400d406985720af402781e303da034c03c813e80cb0fdc013806730fe)))) (q (q (ReplayFast.packedGroup 6 0x342da8307061201c2024c00104da14e40358049055e0af414683fb076e17dc00a98b324de561c0908073017901ae006806b0b6a0c1cbda406b852e00042998015316600fcace871b2ef9005e00a98c7316614e478d9587127e01cc2dc86a8800301fc14b93f5051a005c1d888e7000259b418182f9060e01b403583bf0476559c219832d0066412c82283ff1f35005e84d828d27ea0a5c13680170126116c05d82af057a56ac52185f70cde07fc2f040bb801a09b491d807f087209bc3fd8851017602c48e29733024e419a05dc00d060e16d2049c01701660c0c1839063057a0be41468297012625940199043209610147cd40b380fe02c409387a881274fd414b80172cce0d04146926f2d1a0034181830720c60ab401c977d07d22194ace40399f3a41d4c4a903e802f005c14695d327ea09b401c8049055e0af4ad583b70bc217da01cc017052e09b414693f500723e4493789b080730034136923b087209bc00a98b30fea234428693f500fe0884118966301262594b33991b011e1c6c01c408f897a12dc01287cb2fe1005e00b8221051a4fd41368f91011e0af493785f6802f0a349fa826d002e02cc15e84330bed02ce00b808f801a0a5c136923b087209bc3fd87c308b61434008828d27ea01fc7c8801524de62cc2fb82ad0166023c054852b2b3902ce03f80b120aa1ea4180813b1f92274c89740a996c202b40be8544806709b474a8d94802f0a349fa8297001a09b4118806d2e8600cc11b85f7059239b41ad968d002a1be4339853d0e36005a019c29700da5d0c019409380fe09b4736808f016241546ca83012ae2454a047ce991f3500ce22d800d09261d3cc5996630e3600ca03cc9270fcd01467cc958b1ed1011633e820880633f2c236916c80531a043428279118d004e2c0802906e6004a014c78d01ce0e3c2c094f300260e5c45288b70356032406380fb1285004e35080e7328e0e5c6ce93a90d0200d445b932905aa0b4c031900d2ca2023a008c01100a2004c01880450052024a022c01315ee00c602280b3006101160098011015100c60088c5b012621843ec801115b2014401280310026091c044851f008a103403c814f079a3bb463140b3816615840088c5b18d201440128013002a0874635878710e223840498473021616543998c648167004462d801315b200c4c998b430166318c28c80790fb21f840088051004a004c00a821d006231ac56c80bf01762ef4a9f80930012596a05dc0cb0b120dec0ef40b38b82004a028c0930022004c028850d2f9e2ef4634801518d61e1c05d8b43097e0d146324051802600440288c5b0062005463580b327ce14a4be78bbd210e161c93681470446248a059c011002602cc4ee8bbc81670044009805118b602cc63285912fdd02ce008801518d6161c6318031278612c4b5688a280f3091c04496b480a301e400880130176014463185eb028d01460088ad9016602ec5a1824700261e5c018801500a231aa05dd7c3002502ce00980110a3e02a6be18b4280f3004400980790a3e14445a1898718c501e60088013002a31ac0188c690f0e2b6403c97cf177a09042c3837b1142425c2c88c6480f3004c00a8031002262ccc63879715b20fdc29585390dea1bec5a1905501120ce461d816907e63c9c2ed871a80a3055c02287d7113e014462f8da327fe31949e18bbc80a303a41e7403181a6004404980130b8604ec0884021a38a05e406f401380220084009801100621c9c03c837f177a033c00880510152007c62d40a980260044634878d15b200c4393807906fe2ef42c083671286085c0d3868f18ca53cc45c88e11176223445b80931406146c3ae907b095e61b40c78c5e80a3004c0088ad918d21e34018836716860054635807906fe2ef41de8581128608549738011002a31ac009803100f20dfc5de94f31172238445d888d10461f6c1b383bd1686202c2c08341012614740dc8dc11416280c2748703187e0d4c4248311103e0b92018c051002600c400880c50e4e01e40548b4300e62ef4067932681530044062872700f2202c5de80a900eb1b9c0b486610c1d014600980310e4e01e4033801100a201d43738169168602cc05d90811f22626c146828725160b24c6993a281771b9c0b48129001212eca89974b149e03bc049851d01b102ce0088b4304062ef203ac013006201440088075168502a6008807598760ce40aa967f012501460498031002600442858bbd18d22b64127872702de0dec09d868720c6061c012801d0b72317a018c01100430054635401398ce0046080801304a2008403a807900e600440189345118621141bb951927b202ba018c01308d60046010801300ea01e4039801116a60cf44d4402180260054010803108d62f2a018c013095a00860098015025e004c00a970527b10046009802100622efca138015002100c6010801300ea00dc2358021002601d403c80732b8a2d12009c013017600840188c7513ba31b2018c0130392040407280bb015200c44ec89d500a22d3c049951910861f3c41f87db049a147c0ba80e30435014600980bb18fa037407280a9002a01cc0cd80b3192e33e42b087d28063004c05d879700624ffc2d0403181260404072878f01120142009c10101ca093401080152e0a4f8441f88430fb61f3c0098031177e5f0c593848b02ea) (q (ReplayFast.packedGroup 6 0x11402d8e3312c9016e00388e723ea010403f80db0151011600386231fee0114003804d01a1013e00a82b700020af4027850d001214ec29a852f00f6016c14c942b23be109c7fe94330502017c2dc8493011612342a88d73093e293202fc05f00ed01ee0048f090125013e21682ad009e00c414c842b00f652146e686e70156015c0a393a7236602da055c6232ca626c2052c0011eae434c8e290c90a4e4332010c02120a9002e001800b02b5024e2078091810a00047999103205e43cc0df9588807b000401e8218810b000486540798012081c2b08255310e51bc05a803727122c2c67d87d31a7500a61a69873059a02bc0988ac6800b00041a686a1071a1e1c7f88b6d141a32945089039206e408c0aa8005005101c66cb803280df095c185406d8002477a035c0150dad017e07a8139097901761d38a231c02273471f40518002444c40490b080870004881403380024362013c0af097a032c5968b3f063e2cea007c0270699002e08f855c8003003c0218001005e01aa000c04300660024005805d001e000413682bd005e1164036810705f245cc7e98353231500ce007802f0065010e02e800f04da010c2fb8009001601440008f6306063d5a028c05f04da003c2fb80010c960a643088d4d0fea2344af4805105fa0be48c78d8b13c2523a028c26d0002192c14c8d4d0c221fd446895e90ff220ac0368011001e17dc028830302fe60648b691611bc61ab41b295b1062a0cfa028c00f22a645444f08235291e455a021c0510012002c13680010c960a64308805d001e0af4a9b96270ff6214403680431eae0be47a28f0b0771010e02e864b04da000414c806d00a2002400582bd2a6e589c3fb88db0ff621443e182ad0c22003c03782f90086116c0fd8e8080870004a9b826d11d6230489a80430d4a46b2037c05d0c9609b4000829900da0144004800b057a54dcb1387f511a20054a368655098e003c487803722f645bc8bb86892b8101b6007800104da0fdc48780a480d747f418182fd22b5017e00791c506060be48b3405d80a2015c004826d000200bc14c8623002a007443298c72b9a25d410480b7050901464f5800f8d8e003c025c01531a500e68318a2d027604e48f2810f2401003e00780110072017440380010072069406080bf04da00bc91d805d023211643c1953704de1fd446887f9106e1fec3dc82c905365a241a08275001204a40e482d705020cac02880ef1eae0364025810702261bfc32a91f116261e1435080850c5a205c99482d1104620ec471830f073a5b4c1be400f80d6201c017806b001209b40008299001e0d640a3400f80d609d418a81190022051c941816f008e09b4004800b24765a24094803905ae0004a9b82c904de0a6c3fa88d100da0c0c7ab80d90096041c1348de3001e017c167881b26521f3c41d830304ba005407f865523e20eac3c683c70fd64c142f195af0af22fe4a86404b80963d5a036c26d24760004a9b826f0fea23443fc882b1ec647f4b9182690dbe017c16788172652208c41d830f30324f8419f406b80720176017800104263d5c82a8309231a47f4204826d123e4afc251813909b2138422d806708a246541f8975d0992463a025c40b015500e60178038808744d48d698951fad00e601c800900025a244038113057a0dfc21680090016005402e83432efa116c7c64039857a0004035802f085a39e4156806b06ce000401781a117ce010c02580011b4a4ee401c404b869a00041368b6d009602ba021c26d0002010c017923b04de1fec42887f325ae06845f3806d20d2561c7cd8341094644d48d6957f1fad01b600081a100da00e4836977d027216d2036cb6d28822e12035c2bd00d60fdc01f820d1cf2000413684592efa14bc29a845b0df6109c98989091ffa1274154406b84da00fc1068e7900d65df4c87834d006e5ed43448583060e3ed47d6909f31c22a72035c6fb000217c48a6403980723d5c7b7817b1e4501760008be6809714240084039a67a5e22018c01514510006000807f01be00e41098303077e0be400383f7012e00c408d804b00ba459c11791648097025c11381190c1d00c603f80df0426012c18183bf05f208cc1fb826d090a014402e80312ef90146b448a4f100d00e6000809f007200bc00080070c46013403f80df051a0044028814701224e94a9f833502a202a2028c07f01be09b4a4a803b802a38ca01cc001013e00e40008663000e046c00a818d00960af403f80df05f20fdc14693a50286025c2db801100922594225803b015a0144a9f977d321e15142b5839680a345cc7e68e4922310126a4b82268073000403f80df005e0af4183800704660fdc146826d087248ec13787f511a200e4bbe80512a9100e67ce90731c9240ea000d573000209b401c80530091017603f80b106060be48af4053857a0054004818d124e064c029804b012a0a5c1168a2b041e168c1338df931fe0c6cbe180f70b7e130c0eb4049800200e41368019852e064c02e8009001a00549ad806f100e012416480790326014c004804b012a08b42d198c7022e006494a404980a6112c2fc8386807300040248039057a084c2608453016500e6035828d000201240598213055a0a5cc66830705f24d6c00a84a1001a00e4bbe83e932222194ace815d26ae122422540398072410c1a0958680d7) (ReplayFast.packedGroup 6 0x23c422c4019800200740038019034a00fa00cc015000200e4004850d00220074003800304a61164c5994aa80070d9c023949f000600b409d8077003248e201cc001000e00741ec8039007f00540384039802a0d9c00081a10252038478e83d9031a004400e80070896006616b8017869a1a8422c80dd04ea20844119329107e1eb49f08af880035f0c14698cd0032007400380010a1a06641858039002a62cc00b85f725fe39b4937958701f608acb558073017a16bc15785b8802f00641468015319a005c1bf8df080730d340b382f0802f001c006800103320c2c15e806d055a0d9c299850d051a633400c8099012a00741c3802d0bda389400b844b0e4648e4c9280fb0bbd000600e8007002a000406a80708003001c00682bd003a0a34c66801500321284ab9806d17160634000837f04a63d7c4d84001852e112c97f81190086000401f401d800e00743cb82570a7212ac040830b021e0a5c080401d800e007401c802f0a6600f614c93f9024100e600e8533000e0a5c0cc830b00430054c59959d0e3500760088007001a007403f828d052e633400a801b0032008406a80330bee011c07f8f5317ae0c1436387b1066e032c0698e3d253a067439888bd28b1008601082530616049a010c2bd055a128400a98cd031a001c006844b070e4bfc1a080072ae6007e08c801f015601ec0648809013d007e088840500a2031200cc00700a6006200ec1a1003a040a00dc0e30d9e02c2003c02f000e0a4c00d8009085a001c00d823300120a1c00884810c4a5e5c0c68129052600f400a801f076224b49d381472a1611244b288650282116c4ee81c9022e63fc3c28b13029600840af83dd01b62d842a293fb111601f44a2402181b219748c9401b800e0aac119803d002a010400d8641300d006e119801f000e0ae4155801b0082008429a850d007a081c2b09081052600541fb8011050e3e4401c815f01522d842a280e70d4254b4b1e99470b8a22dc306803526521eb403186310ffe194c19c936080730a4c82a8039027204aa01cd05519ee0332010c03d21020a4c00a83f7031a5e5ca898625300e631c3d081410d8a15fcc4d8797050e00841ee80db212a5e3401c8305052100861fb802116d60112020c007055608cc01e8015003e01042868535047a4d44c0340418036001c1558293046600f400a801f2f2e601c0a086c526a21e5c18d8411047a187471f8a2d00c9006e00382ab057208cc01e8015003e189c00d8a17040e0a2423a8191008251cc0304041962600f400d8a17040e0a2423a80c3050e189c02a856121020ec400a818d2f2e19f4a898141089a1e1402083dd0a8a036c8fc8305111501060108b6b2325006e01e80150036143429a823d26a2012a00dc287052600f400a83f72f2e601c0a080d726a21e5c18d84110c3a023471f83370035001e119803d002a007c02b80070082063404e828d012e04a408d814700b625d4c6388f302920cd4ba583dd28fa03dc0fc810a80b7007c02b809d051a025c0a38011000e542c479862310a653b402d409780ae08cc020828d000e00f400a801f07ee17dc019830501a6022c078860d31be234c4288097007603d42448c3f023202fc1ee807519ed025e1fb823300ae010401e8007051a00cc182808b01a6183407898df11a621442fb86c7012e063400a804b063603d41338c3f017d015e00a801f053202ec00489753166573414286e7016e015c216412d81c602d430680a4817708cc14c8011007a005400f85f70d8e04b402598c7316637bc140812f086e00cc02782c900ea33dc5b581390175013e02785f6825f00f42fb852f09961b1c02585350a1a0a6400a80031ffa03ec2d785a90b7211f4c34831b006504b6119803d0bee1b1c14c8015003e0634051803300162daca8998d308524e6421b8a4f2b61002eb89837706ea2cfa001c00b02b6000c08f936e819b38dc066412b96d60232066cf5722663b640228fd519960984098812b014e0332046c2931eae47f40228fd500b24672000c001011903f600080fc824f000421e412180020f8a08ec00108850466000876682230004873410f80022aa2051c0010145042e0009108820f0004b4b410580025a52081c0012cd50406000963a81f700049b340f780024dca07ac001205503c6000902281d3000486440e58002431a071c00121a5037e00090d081bb000418840d3800240e2068c0011f5d033e00090c48197000481940c9800243aa063c0011e5903160008fbc817f00047cb40bb800240ba05ac00121a902ce00090a881570004857409f80023ee2049c0012145023e000902c8117000481b407b8002443a03bc0012069017e0008f6302fe436a027c2e7149e08da024c337020501167ab91fd233a38dc8c68ed9037500f6027800700820a4c03f82bd002a0634146809f013a0044022814300924e9422589652a7e016c01e40458002013c0208011013a025c04f828d000e5e5c00a82ad057a0a4c03f804500be00f44b28f912d1a0474b33837f0846477c43286150c66023a01ec0ad16c215140738a930ac200f4249889880bf013c15e82ad00820a340088045013e001c14981650956017c1bf83e12b0e0f74be8839280bf0004027800700820594156828d0022011404e8097013e063400a8293070e17b422592ff0ece0f72022c09f002a))) (q (ReplayFast.packedGroup 6 0x2e0038001056e000c0068295050e0aac15c82bb001e554c6cb800b1626001c1a680370f0e004400082ab056e554c1bb96311a06284457c8a0d1a020562007c2931eae3f548fe919d223a016401a800f0f464632006cf9b002a0032005c25511ea24b49ce4003800209c414a82ab05720aec15b8293000e005400184ab001a005c7ab80050016022400e8b09164a2c840158b1e8017002c00d8b6a803b0dc41bb8f5315e2006e12a938f2739005e00a801700360cf491e401b96fa0cdc5b14017827a0a4c1bd837701720954bf393b10b3e0ac4012400d850e1e844b240038002005400882931626000c7ab800d002e02bc5be8bb5176e039c00cc6a1021a0ea200bc089164626a4584400d800e000415b8295000a0a4c7ab8b1300220aac1bb8371001a2dac2f98b7b12be258c0918019015d00361bb808903821484aa580d8800b0a4c0b18f568007000415b801504e200441398295050e0aac15c82bb0526000c002800d002e2df419b812516c5005e044833d161100360028b1300020adc00a80110556001c00680af002e0ddc1b88b6b0be62dec4af896302460066b18819f0ce1005e002800d015e020c043801101ce001c00082b705760ae41558287052a09cc138800303922c4c00a829323fa06c400b85f316f6258c4ae85cd1e761a84540864f02e648fc45b95e31bd24ca441683d1035e1adc16a401780020adc14a828705720a4c0928fa0801b001400082b705760ae41558287052a09cc008827100060a4c044815e800b000415b82bb05720aac143829504e600441388003002a0a4c7b18005001a02bc5b58b7d176a544c4d6850d26b5003619e8d33161214840c1400580020adc1498f63060a0aec15c82ab050e0a54139801104e2000c5898015000e0ddc1b8800512ba00340578b6b16f6048c0739631033e0e42006ccc70a42053c7c880a8800b000414382b9056e1514373833302122592001c0150526000c0068f63036200141cc400d9ea63f8c005830512ba03aa001c0150526000c0068f530112002a006c293002a000c58981b1000a00345bc8b2d0b024ebc091400d815e2c4c3c597771f42505cbed8bb3076e17240138e07088a2e6a002c08902ee02b41eb906280073d8c1bb8f531fc6002c1bd85210315000600c8007001a000c00a8005006e00040898f9b016a003c00d80cf002e0e2c9c4401b800e000c00c84ab000200140898f9b069a005401b800d016a1a1400e8681001e0af415680d1003602ca00ec79701360394058802f00fe3cc401880a48037029c61f8ec91092072496b8ddb070d0066003800d00321bec00485f70d8e012c0028003002a00043cb86f52ca6182c03c801b24de2fcc0db401b800e00b200cc019005e0af40048007001a000c25586032ace0a649fc80908033002415e84390006001c006806d002a12ac01798b30dea3cc404880030956001c017801531663cc4c638797057a0034002800127ea0a3400e8f9b062a25941b1966706ae0dfcb858523092a023c3d780f0802f033c06f8731016900160038003000a005c01781132ae6006a00bc005005e000c00384ab2ace00f2002c005005e0412002c007052e000c2558020800700140088001000e000c00b801500320d3401b801f06ee340c57c81a3023d007e067805f004500660018005000e007a00bc003000a0004008800706ce0af400b80291f36008c06380d1014600d401782992b6252ec00c4029805e006e14c95b101f9005e1b38003000a00045898011000e007c1a6801b00060014003800100220d9c00f8023014604a40c68b1300ce0a6400a801705ae243cc4d92df04520454a47844b025a03bc0a44023869a2abc2848b6c803f00bc14c80fd023a00c42a54003800a002400186fb0bee0a64363801f17e601aa00fc0090bee1b1c02586f5002a019c0038169003e008c21b8029005b01d4aa980328053002416498c7009d008e0038070803f00242fb86c700961bec08240038a1a00140088001000602142a280ad023e2d8200cc067020e01b47cd80e501c6216c074400386ce00045898011000e00641a680030037192ca1f931d0045000e0008007000614f401d92de8007001414c8283057a14340338001000e01b4001837f00d214f40b69767035206d40fa4003800a002400c850d0022001c00a8002803300bc0028001000e14f496f80f90209001600280070002574c146829727ea005400c801f0bee00cc00d926f1b2e1b9c1008f90803f001c84d401b80fe006c2fb803324de0c141db80cb0116013420280f480330014000828d000e4fd400485f723d649ba002c001000e1b6415e828d27ea019c3018019000a0dfc06080f3001e00747cd966712c90076146807f016202843d18092800b006400080070db20d9c14682971626019c008801d002a00dc00f8f9b000a41540148646803f5a34076852301950066000828d00fe004400c850d003e02a4042401f8002001c8f5401d8a1a0004003828d00fe004400e91eb0151007602e80d880330a340038001052e4fd403f8011003600641bf966712ca1514054851b07b900660038001052e005403f801b0db20ab415e828d27ea019c008838706820064373816912ca0ba4b46966d26ca007a00ccb610a8a02b4937895d01ce4b9c93083968003000400c879704ae14e4089809b1e3a) (q (ReplayFast.packedGroup 3 0x95c149853916ea39ac296400b80020adc1498003034a001c0028d971ec600dc0088287008e001c1a6816f319a05ac0248d03142228340098be8800b00040018295000e002c0068015000900361498257289601bc29c879701020512002c001056e0aac0038295001600141498003034a0c6cb1880111ea6039c0238fe3001a006461c400b802a000414982b7000606940088295050e0aac003800b063658c4007800d04ae512c03785390f2e020413e400d808e00347f1400f866e63345eb400d92ba3d4c709800d06f634d451d8a3f02b100365fb898d13120562005c2950279000e00080070006003400580c10e91) (ReplayFast.packedGroup 1 0x415582b905760adc1498007050e0a54001816f034a0014005808d1b2e2f6ca9c8f1d00124df2005c00105260adc00181a504e2003400a800a801b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36540 : (runProg 6 (evenMask 217) (s36540,get4 s36540 0) p36540).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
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
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6141 := (m.poolC false [9, 39] [30] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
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
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  intro h26 h40 h84 h86 h88 h92 h104 h106 h122 h124
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u90 := (R u26 Z1288 26)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36540 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3500,(R (R Z7002 u40 40) u104 104),(R u1 Z3 1)⟩,⟨Z719,Z4482,Z7718,Z719⟩,⟨Z1827,Z5152,Z1827,Z1827⟩,⟨(R u113 Z2534 113),(R Z6124 u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨Z146,Z3697,Z7147,Z146⟩,⟨(R u84 Z951 84),(R (R Z4664 u106 106) u120 120),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1967,(R (R Z5481 u87 87) u106 106),Z1967,Z1967⟩,⟨Z2755,(R Z6452 u92 92),Z2755,Z2755⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3876,(R (R Z7274 u40 40) u104 104),(R (R Z376 u24 24) u40 40)⟩,⟨(R u26 Z1296 26),(R (R Z4853 u72 72) u96 96),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2224,(R Z5712 u96 96),Z2224,Z2224⟩,⟨Z3124,Z6663,Z3124,Z3124⟩⟩,⟨⟨Z586,(R Z4112 u120 120),(R (R Z7613 u40 40) u104 104),Z586⟩,⟨(R u86 Z1535 86),(R Z5014 u106 106),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2364,(R Z5839 u106 106),Z2364,Z2364⟩,⟨(R u127 Z3261 127),(R (R Z6856 u40 40) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3563,Z7032,(R u65 Z25 65)⟩,⟨(R u79 Z743 79),(R (R Z4525 u96 96) u106 106),(R (R Z7748 u40 40) u104 104),(R u79 Z743 79)⟩,⟨Z1864,(R Z5172 u106 106),Z1864,Z1864⟩,⟨(R u113 Z2573 113),(R Z6188 u92 92),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3735,Z7170,(R Z189 u72 72)⟩,⟨(R Z1048 u22 22),(R Z4726 u120 120),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2019,(R Z5587 u96 96),Z2019,Z2019⟩,⟨(R u63 Z2815 63),(R (R Z6506 u40 40) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z449 65),Z3934,(R (R Z7346 u40 40) u104 104),(R u65 Z449 65)⟩,⟨Z1362,(R Z4893 u72 72),Z1362,Z1362⟩,⟨Z2260,(R (R (R Z5735 u96 96) u106 106) u120 120),Z2260,Z2260⟩,⟨(R u127 Z3165 127),Z6737,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z615 u92 92),(R Z4162 u106 106),(R Z7644 u92 92),(R Z615 u92 92)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5037 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2390,(R (R Z5926 u40 40) u104 104),Z2390,Z2390⟩,⟨Z3321,Z6893,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3617,Z7096,(R u1 Z42 1)⟩,⟨(R u15 Z760 15),(R Z4552 u96 96),(R (R Z7776 u40 40) u104 104),(R u15 Z760 15)⟩,⟨Z1899,(R Z5437 u87 87),Z1899,Z1899⟩,⟨(R u113 Z2633 113),(R Z6248 u92 92),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3763,Z7223,(R u65 Z239 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R Z4753 u72 72) u87 87),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2122,(R (R Z5635 u106 106) u120 120),Z2122,Z2122⟩,⟨(R u122 (R u113 Z2940 113) 122),Z6552,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨Z496,(R Z4018 u72 72),(R (R Z7446 u40 40) u104 104),Z496⟩,⟨Z1447,(R Z4954 u87 87),Z1447,Z1447⟩,⟨Z2300,Z5760,Z2300,Z2300⟩,⟨(R u122 Z3209 122),(R (R Z6786 u40 40) u104 104),(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4330 u87 87),(R Z7665 u92 92),(R u79 Z657 79)⟩,⟨Z1751,(R Z5093 u87 87),Z1751,Z1751⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6004 u40 40) u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3375,Z6921,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3653,Z7118,(R u1 Z90 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4604,Z7810,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1931,(R (R (R Z5457 u87 87) u96 96) u106 106),Z1931,Z1931⟩,⟨(R u124 (R u84 Z2688 84) 124),(R (R Z6324 u40 40) u104 104),(R u124 (R u84 Z2688 84) 124),(R u124 (R u84 Z2688 84) 124)⟩⟩,⟨⟨Z300,Z3823,Z7246,Z300⟩,⟨Z1247,(R (R Z4807 u72 72) u87 87),Z1247,Z1247⟩,⟨Z2154,(R Z5665 u106 106),Z2154,Z2154⟩,⟨(R u127 (R u124 Z3045 124) 127),Z6624,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4078 u96 96),Z7579,(R u79 Z544 79)⟩,⟨Z1496,(R Z4988 u120 120),Z1496,Z1496⟩,⟨Z2348,(R Z5796 u106 106),Z2348,Z2348⟩,⟨(R u63 Z3239 63),Z6830,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z697,Z4422,(R (R Z7690 u40 40) u104 104),Z697⟩,⟨Z1799,Z5132,Z1799,Z1799⟩,⟨(R u49 Z2511 49),Z6064,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3452,(R Z6979 u92 92),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3517,Z7010,(R u1 Z7 1)⟩,⟨Z723,Z4500,Z7728,Z723⟩,⟨Z1834,Z5157,Z1834,Z1834⟩,⟨(R u113 Z2538 113),(R (R Z6141 u40 40) u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z159,Z3706,(R (R Z7154 u40 40) u104 104),Z159⟩,⟨(R u84 Z999 84),Z4678,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1971 u104 104),(R (R Z5490 u87 87) u106 106),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2767,(R (R (R Z6466 u40 40) u92 92) u104 104),Z2767,Z2767⟩⟩,⟨⟨Z406,Z3880,Z7279,Z406⟩,⟨(R u26 Z1305 26),(R (R Z4858 u72 72) u96 96),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2240,(R Z5717 u96 96),Z2240,Z2240⟩,⟨(R u63 Z3128 63),Z6714,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z590,(R Z4145 u96 96),Z7628,Z590⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5020,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2368,(R (R Z5844 u106 106) u120 120),Z2368,Z2368⟩,⟨(R u63 Z3267 63),(R (R Z6866 u40 40) u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3579,Z7042,(R u65 Z29 65)⟩,⟨(R u79 Z747 79),(R Z4532 u96 96),(R (R Z7752 u40 40) u104 104),(R u79 Z747 79)⟩,⟨Z1868,(R Z5177 u106 106),Z1868,Z1868⟩,⟨Z2594,Z6200,Z2594,Z2594⟩⟩,⟨⟨(R u1 Z201 1),Z3741,(R Z7190 u92 92),(R u1 Z201 1)⟩,⟨(R Z1075 u87 87),(R Z4738 u72 72),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R Z2027 u104 104),(R (R Z5601 u96 96) u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z2855 u87 87) u120 120),Z6520,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨Z459,(R Z3975 u72 72),(R (R Z7378 u40 40) u104 104),Z459⟩,⟨Z1381,Z4908,Z1381,Z1381⟩,⟨Z2273,(R (R Z5740 u96 96) u120 120),Z2273,Z2273⟩,⟨Z3185,Z6744,Z3185,Z3185⟩⟩,⟨⟨(R u15 Z619 15),Z4170,(R Z7648 u92 92),(R u15 Z619 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5042,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2397 u106 106),Z5968,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3326,Z6897,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3632,Z7101,(R u65 Z62 65)⟩,⟨(R u15 Z764 15),Z4572,(R (R Z7780 u40 40) u104 104),(R u15 Z764 15)⟩,⟨Z1906,(R (R Z5443 u87 87) u96 96),Z1906,Z1906⟩,⟨Z2645,Z6264,Z2645,Z2645⟩⟩,⟨⟨Z258,Z3769,(R Z7229 u92 92),Z258⟩,⟨(R u86 Z1127 86),(R Z4759 u72 72),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R Z2131 u106 106),Z5646,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2952 113),Z6572,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z4034 u72 72),Z7464,(R (R Z509 u90 90) u106 106)⟩,⟨Z1467,(R Z4958 u87 87),Z1467,Z1467⟩,⟨Z2317,(R (R Z5771 u106 106) u120 120),Z2317,Z2317⟩,⟨(R u122 Z3216 122),(R (R Z6811 u40 40) u104 104),(R u122 Z3216 122),(R u122 Z3216 122)⟩⟩,⟨⟨Z671,(R Z4338 u87 87),(R (R (R Z7670 u40 40) u92 92) u104 104),Z671⟩,⟨(R Z1762 u106 106),(R (R Z5099 u87 87) u120 120),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2477,Z6014,Z2477,Z2477⟩,⟨Z3393,(R Z6959 u92 92),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3665,Z7129,(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4630,(R (R Z7820 u40 40) u104 104),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1941,(R (R (R Z5461 u87 87) u96 96) u120 120),Z1941,Z1941⟩,⟨(R u49 Z2707 49),(R Z6404 u92 92),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3829,Z7251,(R u15 Z309 15)⟩,⟨Z1274,(R (R Z4827 u72 72) u96 96),Z1274,Z1274⟩,⟨(R Z2162 u58 58),Z5674,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u127 Z3056 127),(R (R Z6635 u40 40) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4085,Z7584,(R u79 Z555 79)⟩,⟨(R u26 Z1501 26),(R Z4995 u106 106),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2352,(R Z5801 u106 106),Z2352,Z2352⟩,⟨(R u127 Z3249 127),Z6836,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z706,Z4432,Z7694,Z706⟩,⟨Z1809,(R Z5138 u96 96),Z1809,Z1809⟩,⟨(R u49 Z2517 49),(R (R Z6074 u40 40) u104 104),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3460,Z6987,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3525,(R (R Z7016 u40 40) u104 104),(R u1 Z12 1)⟩,⟨(R u15 Z730 15),(R Z4515 u96 96),Z7737,(R u15 Z730 15)⟩,⟨Z1847,Z5161,Z1847,Z1847⟩,⟨(R u49 Z2545 49),Z6152,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R Z166 u20 20),Z3716,Z7159,(R Z166 u20 20)⟩,⟨(R u84 Z1006 84),Z4694,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1975,(R Z5495 u87 87),Z1975,Z1975⟩,⟨(R u86 Z2788 86),(R Z6474 u92 92),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u1 Z424 1),Z3886,Z7288,(R u1 Z424 1)⟩,⟨(R (R u26 Z1313 26) u58 58),(R (R Z4869 u72 72) u106 106),(R (R u26 Z1313 26) u58 58),(R (R u26 Z1313 26) u58 58)⟩,⟨Z2244,(R Z5721 u96 96),Z2244,Z2244⟩,⟨(R u63 Z3140 63),Z6721,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z600,Z4149,(R Z7635 u92 92),Z600⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5024,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2376,(R (R Z5851 u106 106) u120 120),Z2376,Z2376⟩,⟨(R u63 Z3274 63),Z6878,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3593,Z7047,(R u65 Z34 65)⟩,⟨(R u79 Z751 79),(R Z4538 u96 96),Z7759,(R u79 Z751 79)⟩,⟨Z1873,(R Z5184 u120 120),Z1873,Z1873⟩,⟨(R u49 Z2598 49),(R (R Z6207 u40 40) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3746,Z7199,(R u65 Z221 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z4742 u72 72),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2084,Z5608,Z2084,Z2084⟩,⟨(R (R Z2884 u24 24) u40 40),Z6539,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u26 Z471 26),(R (R Z3992 u72 72) u87 87),Z7412,(R u26 Z471 26)⟩,⟨(R Z1390 u92 92),Z4912,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2277,(R (R Z5747 u96 96) u120 120),Z2277,Z2277⟩,⟨Z3197,Z6755,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z631 15),(R Z4180 u120 120),(R Z7654 u92 92),(R u15 Z631 15)⟩,⟨Z1712,Z5050,Z1712,Z1712⟩,⟨Z2401,(R Z5984 u92 92),Z2401,Z2401⟩,⟨Z3341,Z6906,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3639,(R Z7107 u92 92),(R u65 Z67 65)⟩,⟨(R u15 Z768 15),Z4585,(R (R Z7797 u40 40) u104 104),(R u15 Z768 15)⟩,⟨Z1918,(R Z5448 u87 87),Z1918,Z1918⟩,⟨(R Z2670 u20 20),Z6272,(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨(R Z272 u22 22),Z3794,(R Z7234 u92 92),(R Z272 u22 22)⟩,⟨(R Z1151 u24 24),(R Z4764 u72 72),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2138,(R Z5655 u96 96),Z2138,Z2138⟩,⟨(R u113 Z2958 113),Z6580,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4046 u72 72),(R Z7568 u92 92),(R u15 Z513 15)⟩,⟨Z1471,(R (R Z4963 u87 87) u120 120),Z1471,Z1471⟩,⟨Z2327,(R Z5776 u120 120),Z2327,Z2327⟩,⟨Z3223,(R Z6818 u92 92),Z3223,Z3223⟩⟩,⟨⟨Z689,(R Z4346 u87 87),(R Z7675 u92 92),Z689⟩,⟨Z1786,Z5118,Z1786,Z1786⟩,⟨Z2493,Z6032,Z2493,Z2493⟩,⟨Z3399,Z6967,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3672,Z7133,(R u65 Z118 65)⟩,⟨(R u86 (R u84 Z902 84) 86),(R Z4652 u106 106),(R (R Z7825 u40 40) u104 104),(R u86 (R u84 Z902 84) 86)⟩,⟨(R Z1945 u40 40),(R (R Z5466 u87 87) u106 106),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u113 Z2732 113),Z6412,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3841,Z7255,(R u15 Z318 15)⟩,⟨(R Z1285 u90 90),(R (R Z4838 u72 72) u96 96),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2198,(R Z5688 u106 106),Z2198,Z2198⟩,⟨(R u127 Z3063 127),(R (R Z6640 u40 40) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z567,Z4092,(R (R Z7590 u40 40) u104 104),Z567⟩,⟨(R u26 Z1507 26),(R Z5004 u96 96),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2356,(R Z5811 u120 120),Z2356,Z2356⟩,⟨(R u127 Z3253 127),Z6844,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z710,Z4454,Z7702,Z710⟩,⟨Z1814,(R Z5142 u96 96),Z1814,Z1814⟩,⟨(R u113 Z2526 113),Z6086,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3467,Z6993,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3540,(R (R Z7020 u40 40) u104 104),(R u65 Z21 65)⟩,⟨(R u15 Z734 15),(R Z4519 u96 96),Z7742,(R u15 Z734 15)⟩,⟨Z1854,Z5166,Z1854,Z1854⟩,⟨(R u113 Z2568 113),Z6176,(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3725,Z7164,(R u84 Z181 84)⟩,⟨(R (R u84 Z1020 84) u92 92),Z4706,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R Z2001 u40 40),(R Z5502 u87 87),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u86 Z2799 86),(R Z6486 u92 92),(R u86 Z2799 86),(R u86 Z2799 86)⟩⟩,⟨⟨(R u65 Z440 65),(R Z3915 u87 87),Z7322,(R u65 Z440 65)⟩,⟨Z1349,(R (R Z4876 u72 72) u106 106),Z1349,Z1349⟩,⟨Z2251,(R Z5726 u96 96),Z2251,Z2251⟩,⟨(R u127 Z3154 127),Z6727,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z609,Z4155,(R Z7639 u92 92),Z609⟩,⟨Z1629,(R Z5029 u106 106),Z1629,Z1629⟩,⟨Z2383,Z5859,Z2383,Z2383⟩,⟨Z3317,Z6885,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3613,Z7051,(R u1 Z38 1)⟩,⟨(R u79 Z755 79),(R (R Z4544 u96 96) u120 120),Z7764,(R u79 Z755 79)⟩,⟨Z1893,(R Z5191 u120 120),Z1893,Z1893⟩,⟨(R u113 Z2621 113),Z6216,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3759,Z7218,(R u65 Z232 65)⟩,⟨(R u88 (R u86 Z1114 86) 88),(R Z4746 u72 72),(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨Z2105,Z5619,Z2105,Z2105⟩,⟨(R u49 Z2929 49),(R (R Z6544 u40 40) u104 104),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u26 Z475 26),(R (R Z4006 u72 72) u96 96),(R Z7431 u92 92),(R u26 Z475 26)⟩,⟨(R u26 Z1397 26),Z4916,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u124 Z2287 124),Z5755,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3201,(R (R Z6772 u40 40) u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z646 79),(R Z4322 u87 87),(R Z7661 u92 92),(R u79 Z646 79)⟩,⟨Z1735,(R Z5089 u87 87),Z1735,Z1735⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5992,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3357,Z6912,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3645,(R Z7113 u92 92),(R u65 Z71 65)⟩,⟨(R (R Z810 u72 72) u96 96),(R Z4594 u106 106),(R (R Z7801 u40 40) u104 104),(R (R Z810 u72 72) u96 96)⟩,⟨Z1923,(R Z5453 u87 87),Z1923,Z1923⟩,⟨(R u124 Z2681 124),Z6312,(R u124 Z2681 124),(R u124 Z2681 124)⟩⟩,⟨⟨(R u86 Z290 86),Z3811,(R (R Z7241 u40 40) u104 104),(R u86 Z290 86)⟩,⟨(R u26 Z1236 26),(R (R (R Z4802 u72 72) u87 87) u96 96),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2145,(R Z5659 u96 96),Z2145,Z2145⟩,⟨Z3018,(R (R Z6604 u40 40) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z524 15),(R Z4064 u87 87),(R Z7574 u92 92),(R u15 Z524 15)⟩,⟨Z1490,Z4982,Z1490,Z1490⟩,⟨Z2343,(R Z5783 u120 120),Z2343,Z2343⟩,⟨(R u63 Z3234 63),(R Z6823 u92 92),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z693,(R Z4355 u87 87),(R Z7680 u92 92),Z693⟩,⟨Z1791,(R Z5127 u96 96),Z1791,Z1791⟩,⟨(R Z2504 u104 104),Z6052,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3433,(R Z6974 u92 92),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3683,Z7140,(R u65 Z129 65)⟩,⟨Z935,(R Z4658 u106 106),Z7835,Z935⟩,⟨Z1957,(R (R Z5474 u87 87) u106 106),Z1957,Z1957⟩,⟨(R u113 Z2744 113),(R (R Z6424 u40 40) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3868,(R (R Z7265 u40 40) u104 104),(R (R Z349 u72 72) u87 87)⟩,⟨(R u26 Z1290 26),(R (R Z4849 u72 72) u96 96),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2212,Z5704,Z2212,Z2212⟩,⟨(R u124 (R u122 Z3109 122) 124),(R (R Z6646 u40 40) u104 104),(R u124 (R u122 Z3109 122) 124),(R u124 (R u122 Z3109 122) 124)⟩⟩,⟨⟨Z580,Z4104,Z7602,Z580⟩,⟨Z1516,(R Z5008 u96 96),Z1516,Z1516⟩,⟨Z2360,(R Z5819 u106 106),Z2360,Z2360⟩,⟨(R u127 Z3257 127),Z6851,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z715,(R Z4470 u96 96),(R (R Z7713 u40 40) u104 104),Z715⟩,⟨Z1820,(R Z5147 u96 96),Z1820,Z1820⟩,⟨(R u113 Z2530 113),Z6096,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3493,Z6997,Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3501,Z7006,(R u1 Z4 1)⟩,⟨Z720,(R Z4488 u106 106),Z7723,Z720⟩,⟨Z1828,Z5153,Z1828,Z1828⟩,⟨(R u113 Z2535 113),Z6128,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨Z148,Z3699,Z7150,Z148⟩,⟨(R u84 Z952 84),(R Z4670 u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1968,(R Z5484 u87 87),Z1968,Z1968⟩,⟨Z2756,(R Z6456 u92 92),Z2756,Z2756⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3877,(R (R Z7275 u40 40) u104 104),(R (R Z377 u24 24) u40 40)⟩,⟨(R u26 Z1299 26),(R (R Z4854 u72 72) u96 96),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2236,(R Z5713 u96 96),Z2236,Z2236⟩,⟨(R u63 Z3125 63),Z6690,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z587,(R Z4130 u87 87),(R (R Z7614 u40 40) u104 104),Z587⟩,⟨Z1536,Z5015,Z1536,Z1536⟩,⟨Z2365,(R (R Z5840 u106 106) u120 120),Z2365,Z2365⟩,⟨(R u127 Z3263 127),(R (R Z6863 u40 40) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3566,Z7037,(R u65 Z26 65)⟩,⟨(R u79 Z744 79),(R (R Z4526 u96 96) u106 106),(R (R Z7749 u40 40) u104 104),(R u79 Z744 79)⟩,⟨(R Z1865 u104 104),(R Z5173 u106 106),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u122 (R u113 Z2575 113) 122),Z6190,(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩⟩,⟨⟨Z194,Z3737,(R Z7176 u92 92),Z194⟩,⟨(R u86 Z1057 86),(R Z4728 u120 120),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2022,Z5589,Z2022,Z2022⟩,⟨(R u63 Z2826 63),(R (R Z6507 u40 40) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z450 65),Z3943,Z7351,(R u65 Z450 65)⟩,⟨Z1364,(R Z4900 u72 72),Z1364,Z1364⟩,⟨(R Z2263 u60 60),(R (R Z5737 u96 96) u106 106),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u127 Z3166 127),Z6738,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z616 u92 92),(R Z4163 u106 106),(R (R (R Z7645 u40 40) u92 92) u104 104),(R Z616 u92 92)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5038 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2394,Z5956,Z2394,Z2394⟩,⟨Z3323,(R (R Z6894 u40 40) u104 104),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3618,Z7097,(R u1 Z43 1)⟩,⟨(R u15 Z761 15),Z4556,(R (R Z7777 u40 40) u104 104),(R u15 Z761 15)⟩,⟨Z1900,(R Z5438 u87 87),Z1900,Z1900⟩,⟨(R u113 Z2634 113),Z6255,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z244,Z3764,Z7225,Z244⟩,⟨(R u86 Z1119 86),(R Z4756 u72 72),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2125,(R Z5637 u106 106),Z2125,Z2125⟩,⟨(R u122 (R u113 Z2943 113) 122),Z6556,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R Z506 u90 90),(R (R Z4022 u72 72) u106 106),Z7450,(R Z506 u90 90)⟩,⟨Z1452,(R (R Z4955 u87 87) u96 96),Z1452,Z1452⟩,⟨Z2303,(R Z5768 u106 106),Z2303,Z2303⟩,⟨(R u122 Z3210 122),Z6790,(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4331 u87 87),(R (R (R Z7667 u40 40) u92 92) u104 104),(R u79 Z658 79)⟩,⟨(R Z1759 u106 106),(R (R Z5095 u87 87) u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2454,Z6008,Z2454,Z2454⟩,⟨Z3378,(R (R Z6925 u40 40) u104 104),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3654,(R (R Z7121 u40 40) u104 104),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4606,Z7813,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1932,(R (R Z5458 u87 87) u96 96),Z1932,Z1932⟩,⟨(R u124 (R u84 Z2693 84) 124),Z6328,(R u124 (R u84 Z2693 84) 124),(R u124 (R u84 Z2693 84) 124)⟩⟩,⟨⟨(R u15 Z302 15),Z3826,Z7248,(R u15 Z302 15)⟩,⟨Z1254,(R (R Z4808 u72 72) u87 87),Z1254,Z1254⟩,⟨(R Z2157 u58 58),Z5671,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u127 (R u124 Z3049 124) 127),(R (R Z6631 u40 40) u104 104),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4079 u96 96),(R (R Z7581 u40 40) u104 104),(R u79 Z545 79)⟩,⟨Z1497,Z4990,Z1497,Z1497⟩,⟨Z2349,(R Z5797 u106 106),Z2349,Z2349⟩,⟨(R u63 Z3241 63),(R (R Z6832 u40 40) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z702,Z4424,Z7691,Z702⟩,⟨Z1800,Z5134,Z1800,Z1800⟩,⟨(R u49 Z2514 49),Z6068,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3455,(R Z6980 u92 92),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3519,Z7011,(R u1 Z8 1)⟩,⟨(R u15 Z726 15),(R Z4502 u120 120),Z7733,(R u15 Z726 15)⟩,⟨Z1838,(R Z5158 u106 106),Z1838,Z1838⟩,⟨(R u113 Z2540 113),(R (R Z6143 u40 40) u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R Z162 u20 20),Z3708,(R (R Z7155 u40 40) u104 104),(R Z162 u20 20)⟩,⟨(R u84 Z1000 84),Z4680,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R Z1972 u104 104),(R (R (R Z5491 u87 87) u106 106) u120 120),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2776 u22 22),(R (R (R Z6467 u40 40) u92 92) u104 104),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u1 Z408 1),Z3881,Z7283,(R u1 Z408 1)⟩,⟨(R u26 Z1309 26),(R Z4859 u72 72),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2241,(R (R Z5718 u96 96) u106 106),Z2241,Z2241⟩,⟨(R u63 Z3136 63),Z6718,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z591,(R Z4146 u96 96),Z7630,Z591⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5021,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2370,(R Z5846 u106 106),Z2370,Z2370⟩,⟨(R u63 Z3268 63),(R (R Z6867 u40 40) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3585,Z7043,(R u65 Z30 65)⟩,⟨(R u79 Z748 79),(R Z4534 u96 96),Z7755,(R u79 Z748 79)⟩,⟨(R Z1869 u104 104),Z5178,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u49 Z2595 49),Z6204,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3742,Z7191,(R u1 Z211 1)⟩,⟨(R u88 (R u86 Z1103 86) 88),(R Z4739 u72 72),(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨(R Z2028 u104 104),(R Z5604 u96 96),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2860,Z6526,Z2860,Z2860⟩⟩,⟨⟨(R u26 Z462 26),(R Z3976 u72 72),(R (R Z7380 u40 40) u104 104),(R u26 Z462 26)⟩,⟨Z1382,Z4909,Z1382,Z1382⟩,⟨(R u124 Z2274 124),(R Z5742 u96 96),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3186,Z6745,Z3186,Z3186⟩⟩,⟨⟨(R u15 Z621 15),Z4174,(R Z7649 u92 92),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5043,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2398,Z5978,Z2398,Z2398⟩,⟨Z3327,Z6898,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3633,Z7102,(R u65 Z63 65)⟩,⟨(R u15 Z765 15),Z4576,Z7788,(R u15 Z765 15)⟩,⟨Z1907,(R Z5444 u87 87),Z1907,Z1907⟩,⟨Z2647,(R (R Z6266 u40 40) u104 104),Z2647,Z2647⟩⟩,⟨⟨Z262,Z3773,(R (R (R Z7231 u40 40) u92 92) u104 104),Z262⟩,⟨Z1141,(R Z4760 u72 72),Z1141,Z1141⟩,⟨(R Z2133 u106 106),Z5649,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2953 113),(R (R Z6574 u40 40) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4036 u72 72),(R (R Z7469 u40 40) u104 104),(R (R Z510 u90 90) u106 106)⟩,⟨Z1468,(R (R Z4959 u87 87) u106 106),Z1468,Z1468⟩,⟨Z2318,(R Z5773 u106 106),Z2318,Z2318⟩,⟨(R u122 Z3220 122),Z6813,(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩,⟨⟨Z679,(R Z4340 u87 87),(R (R (R Z7671 u40 40) u92 92) u104 104),Z679⟩,⟨(R Z1763 u106 106),(R Z5101 u87 87),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2478 u40 40),Z6019,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3394,Z6960,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3666,(R (R Z7130 u40 40) u104 104),(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4638 u120 120),(R (R Z7821 u40 40) u104 104),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1942,(R (R Z5463 u87 87) u96 96),Z1942,Z1942⟩,⟨(R u49 Z2719 49),Z6406,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z314 15),Z3830,Z7252,(R u15 Z314 15)⟩,⟨Z1280,(R Z4828 u72 72),Z1280,Z1280⟩,⟨Z2189,(R Z5677 u120 120),Z2189,Z2189⟩,⟨(R u127 Z3057 127),(R (R Z6636 u40 40) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4086,Z7585,(R u79 Z556 79)⟩,⟨Z1503,Z5001,Z1503,Z1503⟩,⟨Z2353,Z5803,Z2353,Z2353⟩,⟨(R u127 Z3250 127),Z6839,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z707,Z4434,Z7695,Z707⟩,⟨Z1810,(R Z5139 u96 96),Z1810,Z1810⟩,⟨(R u49 Z2518 49),(R (R Z6075 u40 40) u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3462,Z6988,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3536,(R (R Z7017 u40 40) u104 104),(R u1 Z18 1)⟩,⟨(R u15 Z731 15),(R Z4516 u96 96),Z7738,(R u15 Z731 15)⟩,⟨Z1848,(R Z5162 u120 120),Z1848,Z1848⟩,⟨(R u49 Z2547 49),Z6156,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R Z167 u20 20),Z3718,Z7160,(R Z167 u20 20)⟩,⟨(R u88 (R u84 Z1008 84) 88),Z4696,(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨(R Z1976 u104 104),(R (R Z5496 u87 87) u120 120),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u86 Z2789 86),(R Z6476 u92 92),(R u86 Z2789 86),(R u86 Z2789 86)⟩⟩,⟨⟨(R u1 Z426 1),(R Z3895 u72 72),Z7290,(R u1 Z426 1)⟩,⟨(R (R u26 Z1314 26) u58 58),(R Z4870 u72 72),(R (R u26 Z1314 26) u58 58),(R (R u26 Z1314 26) u58 58)⟩,⟨Z2246,(R (R Z5722 u96 96) u120 120),Z2246,Z2246⟩,⟨(R u127 Z3151 127),Z6722,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z602,Z4152,(R (R (R Z7636 u40 40) u92 92) u104 104),Z602⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5025,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2377,Z5853,Z2377,Z2377⟩,⟨(R u127 (R u124 Z3291 124) 127),Z6879,(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩⟩,⟨⟨⟨Z35,Z3595,Z7048,Z35⟩,⟨(R u79 Z752 79),(R Z4539 u96 96),Z7760,(R u79 Z752 79)⟩,⟨Z1885,Z5186,Z1885,Z1885⟩,⟨(R u49 Z2608 49),(R (R Z6208 u40 40) u104 104),(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3749,(R Z7215 u92 92),(R u65 Z225 65)⟩,⟨(R u86 Z1109 86),(R Z4743 u72 72),(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨Z2086,(R Z5610 u106 106),Z2086,Z2086⟩,⟨Z2912,Z6540,Z2912,Z2912⟩⟩,⟨⟨Z472,(R Z3998 u72 72),(R Z7423 u92 92),Z472⟩,⟨(R Z1392 u92 92),Z4913,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u124 Z2278 124),(R Z5749 u96 96),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R Z3198 u58 58),(R (R Z6757 u40 40) u104 104),(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R u15 Z632 15),Z4186,(R Z7655 u92 92),(R u15 Z632 15)⟩,⟨Z1723,(R Z5051 u120 120),Z1723,Z1723⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5986,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3351,Z6907,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3641,(R Z7108 u92 92),(R u65 Z68 65)⟩,⟨(R u79 Z785 79),Z4587,(R (R Z7798 u40 40) u104 104),(R u79 Z785 79)⟩,⟨Z1919,(R Z5449 u87 87),Z1919,Z1919⟩,⟨(R (R Z2671 u20 20) u60 60),Z6276,(R (R Z2671 u20 20) u60 60),(R (R Z2671 u20 20) u60 60)⟩⟩,⟨⟨(R u86 Z281 86),Z3799,(R Z7235 u92 92),(R u86 Z281 86)⟩,⟨(R Z1153 u24 24),(R Z4767 u72 72),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2140,(R (R Z5656 u96 96) u106 106),Z2140,Z2140⟩,⟨(R u124 (R u122 Z2992 122) 124),Z6584,(R u124 (R u122 Z2992 122) 124),(R u124 (R u122 Z2992 122) 124)⟩⟩,⟨⟨(R u15 Z517 15),Z4049,(R Z7569 u92 92),(R u15 Z517 15)⟩,⟨Z1478,(R Z4965 u87 87),Z1478,Z1478⟩,⟨Z2329,Z5778,Z2329,Z2329⟩,⟨Z3227,(R Z6819 u92 92),Z3227,Z3227⟩⟩,⟨⟨Z690,(R Z4350 u87 87),(R Z7676 u92 92),Z690⟩,⟨Z1787,(R Z5120 u106 106),Z1787,Z1787⟩,⟨(R Z2501 u104 104),Z6036,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3417,Z6968,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3675,Z7134,(R u65 Z126 65)⟩,⟨(R u86 (R u84 Z903 84) 86),(R Z4654 u106 106),(R (R Z7827 u40 40) u104 104),(R u86 (R u84 Z903 84) 86)⟩,⟨(R Z1950 u40 40),(R Z5468 u87 87),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2738 113),Z6416,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3854,(R (R Z7258 u40 40) u104 104),(R u15 Z320 15)⟩,⟨(R Z1286 u90 90),(R Z4840 u72 72),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2204,(R Z5689 u106 106),Z2204,Z2204⟩,⟨(R u124 (R u122 Z3099 122) 124),(R (R Z6642 u40 40) u104 104),(R u124 (R u122 Z3099 122) 124),(R u124 (R u122 Z3099 122) 124)⟩⟩,⟨⟨Z573,(R Z4096 u106 106),Z7594,Z573⟩,⟨Z1510,(R (R Z5005 u96 96) u106 106),Z1510,Z1510⟩,⟨Z2357,Z5813,Z2357,Z2357⟩,⟨(R u127 Z3254 127),Z6845,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z712,Z4456,(R (R Z7705 u40 40) u104 104),Z712⟩,⟨Z1815,(R Z5143 u96 96),Z1815,Z1815⟩,⟨(R u113 Z2527 113),Z6088,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3488,(R (R Z6994 u40 40) u104 104),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3542,Z7025,(R u65 Z22 65)⟩,⟨(R u15 Z735 15),(R Z4520 u96 96),Z7743,(R u15 Z735 15)⟩,⟨Z1858,Z5167,Z1858,Z1858⟩,⟨(R u122 (R u113 Z2569 113) 122),Z6182,(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩⟩,⟨⟨Z182,Z3726,Z7165,Z182⟩,⟨Z1023,(R Z4710 u120 120),Z1023,Z1023⟩,⟨(R Z2002 u40 40),(R (R Z5503 u87 87) u120 120),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2800 u120 120),Z6496,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u65 Z441 65),Z3922,(R (R Z7325 u40 40) u104 104),(R u65 Z441 65)⟩,⟨Z1355,(R (R Z4885 u72 72) u106 106),Z1355,Z1355⟩,⟨Z2253,(R (R Z5732 u96 96) u106 106),Z2253,Z2253⟩,⟨(R u127 Z3162 127),Z6728,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z612 u92 92),Z4156,(R Z7640 u92 92),(R Z612 u92 92)⟩,⟨(R Z1630 u24 24),Z5032,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2384,Z5865,Z2384,Z2384⟩,⟨Z3318,(R Z6889 u92 92),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3614,Z7058,(R u1 Z39 1)⟩,⟨(R u79 Z757 79),(R Z4549 u96 96),Z7766,(R u79 Z757 79)⟩,⟨Z1894,(R (R Z5432 u87 87) u96 96),Z1894,Z1894⟩,⟨(R u113 Z2622 113),Z6220,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3760,(R (R Z7220 u40 40) u104 104),(R u65 Z233 65)⟩,⟨(R u88 (R u86 Z1115 86) 88),(R Z4747 u72 72),(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨Z2108,Z5624,Z2108,Z2108⟩,⟨(R u49 Z2930 49),Z6547,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u26 Z478 26),(R (R Z4008 u72 72) u96 96),(R (R Z7437 u40 40) u104 104),(R u26 Z478 26)⟩,⟨Z1400,Z4917,Z1400,Z1400⟩,⟨(R u124 Z2288 124),Z5756,(R u124 Z2288 124),(R u124 Z2288 124)⟩,⟨(R Z3202 u58 58),(R Z6781 u92 92),(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4326 u87 87) u96 96),(R Z7662 u92 92),(R u79 Z647 79)⟩,⟨Z1736,(R Z5090 u87 87),Z1736,Z1736⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5996,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3359,Z6913,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z87,Z3647,(R Z7114 u92 92),Z87⟩,⟨Z811,(R Z4595 u106 106),Z7803,Z811⟩,⟨Z1924,(R (R Z5454 u87 87) u96 96),Z1924,Z1924⟩,⟨(R u124 (R u84 Z2682 84) 124),Z6316,(R u124 (R u84 Z2682 84) 124),(R u124 (R u84 Z2682 84) 124)⟩⟩,⟨⟨Z291,Z3813,Z7243,Z291⟩,⟨(R u26 Z1239 26),(R (R Z4803 u72 72) u87 87),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2147,(R (R Z5660 u96 96) u120 120),Z2147,Z2147⟩,⟨(R u63 Z3030 63),Z6608,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4070,(R Z7575 u92 92),(R u15 Z531 15)⟩,⟨Z1491,(R Z4984 u106 106),Z1491,Z1491⟩,⟨Z2344,Z5785,Z2344,Z2344⟩,⟨(R u63 Z3235 63),(R Z6824 u92 92),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z694,(R Z4356 u87 87),(R Z7685 u92 92),Z694⟩,⟨Z1796,Z5128,Z1796,Z1796⟩,⟨(R Z2505 u104 104),(R Z6054 u92 92),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3434,(R (R (R Z6975 u40 40) u92 92) u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3684,Z7141,(R u65 Z130 65)⟩,⟨(R Z938 u20 20),(R Z4659 u106 106),Z7837,(R Z938 u20 20)⟩,⟨Z1958,(R Z5476 u87 87),Z1958,Z1958⟩,⟨(R u113 Z2745 113),Z6428,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z354,Z3873,Z7270,Z354⟩,⟨(R u26 Z1291 26),(R (R Z4850 u72 72) u96 96),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2214,(R Z5708 u96 96),Z2214,Z2214⟩,⟨(R u124 (R u122 Z3111 122) 124),(R (R Z6647 u40 40) u104 104),(R u124 (R u122 Z3111 122) 124),(R u124 (R u122 Z3111 122) 124)⟩⟩,⟨⟨Z581,Z4106,Z7603,Z581⟩,⟨(R u26 Z1519 26),(R (R Z5009 u96 96) u120 120),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2361,(R (R Z5820 u106 106) u120 120),Z2361,Z2361⟩,⟨(R u127 Z3258 127),Z6852,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z716,(R Z4472 u96 96),(R (R Z7714 u40 40) u104 104),Z716⟩,⟨Z1821,Z5148,Z1821,Z1821⟩,⟨(R u113 Z2531 113),Z6104,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3495,Z6998,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3505,Z7007,(R u1 Z5 1)⟩,⟨Z721,Z4494,Z7724,Z721⟩,⟨Z1832,(R Z5154 u120 120),Z1832,Z1832⟩,⟨(R u113 Z2536 113),Z6136,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨Z152,Z3701,(R (R Z7152 u40 40) u104 104),Z152⟩,⟨(R Z969 u87 87),(R Z4672 u106 106),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1969,(R (R Z5488 u87 87) u106 106),Z1969,Z1969⟩,⟨Z2764,(R Z6460 u92 92),Z2764,Z2764⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3878,(R (R Z7276 u40 40) u104 104),(R (R Z378 u24 24) u40 40)⟩,⟨(R u26 Z1300 26),(R (R Z4855 u72 72) u96 96),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2237,(R (R Z5714 u96 96) u120 120),Z2237,Z2237⟩,⟨(R u63 Z3126 63),Z6694,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z588,Z4138,(R (R Z7615 u40 40) u104 104),Z588⟩,⟨(R u86 Z1546 86),Z5017,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2366,(R Z5842 u106 106),Z2366,Z2366⟩,⟨Z3264,(R (R Z6864 u40 40) u104 104),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3572,Z7040,(R u65 Z27 65)⟩,⟨(R u79 Z745 79),(R (R Z4527 u96 96) u106 106),(R (R Z7750 u40 40) u104 104),(R u79 Z745 79)⟩,⟨(R Z1866 u104 104),(R Z5174 u106 106),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u122 (R u113 Z2576 113) 122),Z6192,(R u122 (R u113 Z2576 113) 122),(R u122 (R u113 Z2576 113) 122)⟩⟩,⟨⟨(R u1 Z199 1),Z3738,Z7177,(R u1 Z199 1)⟩,⟨(R u86 Z1058 86),(R Z4733 u72 72),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2024 u104 104),(R Z5598 u96 96),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2846 127),(R (R Z6508 u40 40) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z3973 u72 72),Z7353,(R u65 Z452 65)⟩,⟨Z1366,(R (R Z4902 u72 72) u120 120),Z1366,Z1366⟩,⟨Z2264,(R Z5738 u96 96),Z2264,Z2264⟩,⟨Z3175,Z6739,Z3175,Z3175⟩⟩,⟨⟨(R Z617 u92 92),(R Z4164 u106 106),(R Z7646 u92 92),(R Z617 u92 92)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5039 u106 106) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2395 u106 106),Z5960,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3324,Z6895,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3619,Z7098,(R u1 Z44 1)⟩,⟨(R u15 Z762 15),(R Z4564 u106 106),(R (R Z7778 u40 40) u104 104),(R u15 Z762 15)⟩,⟨Z1901,(R Z5439 u87 87),Z1901,Z1901⟩,⟨(R u113 Z2635 113),Z6256,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z247,Z3765,(R Z7227 u92 92),Z247⟩,⟨(R u86 Z1120 86),(R (R Z4757 u72 72) u96 96),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z2128,Z5642,Z2128,Z2128⟩,⟨(R u122 (R u113 Z2946 113) 122),Z6559,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨(R Z507 u106 106),(R (R Z4024 u72 72) u106 106),Z7458,(R Z507 u106 106)⟩,⟨Z1464,(R Z4956 u87 87),Z1464,Z1464⟩,⟨Z2304,(R Z5769 u106 106),Z2304,Z2304⟩,⟨(R u122 Z3214 122),Z6808,(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4332 u87 87),(R (R (R Z7668 u40 40) u92 92) u104 104),(R u79 Z659 79)⟩,⟨(R Z1760 u106 106),(R Z5097 u87 87),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2475 u40 40),Z6011,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3380,(R Z6934 u92 92),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3661,Z7123,(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4608,(R (R Z7818 u40 40) u104 104),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1933,(R (R Z5459 u87 87) u96 96),Z1933,Z1933⟩,⟨Z2700,Z6336,Z2700,Z2700⟩⟩,⟨⟨(R u15 Z305 15),Z3827,Z7249,(R u15 Z305 15)⟩,⟨Z1261,(R (R Z4809 u72 72) u87 87),Z1261,Z1261⟩,⟨(R Z2159 u58 58),Z5672,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u127 (R u124 Z3050 124) 127),(R (R Z6632 u40 40) u104 104),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4080 u96 96),Z7582,(R u79 Z550 79)⟩,⟨Z1499,(R Z4991 u96 96),Z1499,Z1499⟩,⟨Z2350,(R Z5798 u106 106),Z2350,Z2350⟩,⟨(R u63 Z3247 63),Z6834,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z703,(R Z4426 u96 96),Z7692,Z703⟩,⟨Z1801,(R Z5135 u120 120),Z1801,Z1801⟩,⟨(R u49 Z2515 49),Z6070,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3456,Z6982,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3521,Z7012,(R u1 Z9 1)⟩,⟨(R u15 Z727 15),(R Z4513 u96 96),(R (R Z7734 u40 40) u104 104),(R u15 Z727 15)⟩,⟨(R Z1840 u40 40),Z5159,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u49 Z2542 49),(R (R Z6144 u40 40) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R Z164 u20 20),Z3710,(R (R Z7156 u40 40) u104 104),(R Z164 u20 20)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z4684 u120 120),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R Z1973 u104 104),(R (R Z5493 u87 87) u106 106),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2778 u22 22),(R (R (R Z6468 u40 40) u92 92) u104 104),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u1 Z414 1),Z3882,Z7284,(R u1 Z414 1)⟩,⟨(R (R u26 Z1310 26) u58 58),(R (R Z4861 u72 72) u106 106),(R (R u26 Z1310 26) u58 58),(R (R u26 Z1310 26) u58 58)⟩,⟨Z2242,(R Z5719 u96 96),Z2242,Z2242⟩,⟨(R u63 Z3137 63),(R Z6719 u92 92),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z593,(R Z4147 u96 96),(R Z7633 u92 92),Z593⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5022 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2372,(R (R Z5847 u106 106) u120 120),Z2372,Z2372⟩,⟨(R u63 Z3272 63),Z6869,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3589,Z7044,(R u65 Z31 65)⟩,⟨(R u79 Z749 79),(R Z4536 u96 96),Z7756,(R u79 Z749 79)⟩,⟨(R Z1870 u104 104),Z5179,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u49 Z2596 49),(R (R Z6205 u40 40) u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3743,(R (R Z7195 u40 40) u104 104),(R u1 Z212 1)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R (R Z4740 u72 72) u96 96),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨Z2029,(R (R Z5605 u96 96) u120 120),Z2029,Z2029⟩,⟨Z2870,Z6527,Z2870,Z2870⟩⟩,⟨⟨Z463,(R Z3978 u72 72),(R (R Z7381 u40 40) u104 104),Z463⟩,⟨(R Z1388 u92 92),(R Z4910 u96 96),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2275,(R Z5743 u96 96),Z2275,Z2275⟩,⟨Z3191,(R Z6752 u92 92),Z3191,Z3191⟩⟩,⟨⟨(R u15 Z622 15),Z4176,(R Z7650 u92 92),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5044 u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2399 u106 106),Z5980,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3328,Z6899,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3635,Z7104,(R u65 Z65 65)⟩,⟨(R u15 Z766 15),(R Z4578 u120 120),Z7791,(R u15 Z766 15)⟩,⟨Z1912,(R Z5445 u87 87),Z1912,Z1912⟩,⟨Z2653,(R (R Z6267 u40 40) u104 104),Z2653,Z2653⟩⟩,⟨⟨Z269,Z3774,(R Z7232 u92 92),Z269⟩,⟨Z1142,(R (R Z4761 u72 72) u106 106),Z1142,Z1142⟩,⟨(R Z2134 u106 106),(R Z5653 u96 96),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2955 113),(R (R Z6575 u40 40) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R (R Z4038 u72 72) u120 120),(R (R Z7471 u40 40) u104 104),(R (R Z511 u90 90) u106 106)⟩,⟨Z1469,(R Z4961 u87 87),Z1469,Z1469⟩,⟨Z2319,Z5774,Z2319,Z2319⟩,⟨(R u122 Z3221 122),Z6815,(R u122 Z3221 122),(R u122 Z3221 122)⟩⟩,⟨⟨Z680,(R (R Z4342 u87 87) u106 106),(R Z7673 u92 92),Z680⟩,⟨Z1765,Z5115,Z1765,Z1765⟩,⟨(R Z2479 u40 40),Z6022,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3395,Z6961,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3668,Z7131,(R u65 Z116 65)⟩,⟨Z864,(R Z4640 u120 120),(R (R Z7823 u40 40) u104 104),Z864⟩,⟨Z1943,(R Z5464 u87 87),Z1943,Z1943⟩,⟨(R u113 Z2727 113),Z6408,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3831,Z7253,(R u15 Z315 15)⟩,⟨(R Z1282 u90 90),(R Z4829 u72 72),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2191,Z5679,Z2191,Z2191⟩,⟨(R u127 Z3061 127),(R (R Z6638 u40 40) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4087,Z7586,(R u79 Z557 79)⟩,⟨Z1504,(R Z5002 u96 96),Z1504,Z1504⟩,⟨Z2354,Z5807,Z2354,Z2354⟩,⟨(R u127 Z3251 127),(R (R Z6841 u40 40) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z708,(R Z4444 u106 106),(R (R Z7698 u40 40) u104 104),Z708⟩,⟨Z1812,(R Z5140 u96 96),Z1812,Z1812⟩,⟨(R u49 Z2524 49),(R (R Z6076 u40 40) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3464,Z6990,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3538,(R (R Z7018 u40 40) u104 104),(R u65 Z19 65)⟩,⟨(R u15 Z732 15),(R Z4517 u96 96),Z7739,(R u15 Z732 15)⟩,⟨Z1852,Z5164,Z1852,Z1852⟩,⟨(R u49 Z2548 49),Z6164,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u84 Z175 84),Z3719,Z7161,(R u84 Z175 84)⟩,⟨(R u88 (R u84 Z1009 84) 88),(R Z4698 u120 120),(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨Z1977,(R Z5498 u87 87),Z1977,Z1977⟩,⟨(R u86 Z2797 86),(R Z6478 u92 92),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u65 Z434 65),Z3899,Z7296,(R u65 Z434 65)⟩,⟨Z1341,(R Z4872 u72 72),Z1341,Z1341⟩,⟨Z2247,(R Z5724 u96 96),Z2247,Z2247⟩,⟨(R u127 Z3152 127),(R (R Z6724 u40 40) u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z604,Z4153,(R Z7637 u92 92),Z604⟩,⟨(R Z1627 u24 24),(R Z5026 u120 120),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2378,Z5856,Z2378,Z2378⟩,⟨(R u127 Z3293 127),Z6881,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3596,Z7049,(R u1 Z36 1)⟩,⟨(R u79 Z753 79),(R Z4540 u96 96),Z7761,(R u79 Z753 79)⟩,⟨Z1886,(R Z5187 u120 120),Z1886,Z1886⟩,⟨(R u49 Z2609 49),Z6211,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3756,Z7216,(R u65 Z226 65)⟩,⟨(R u86 Z1112 86),(R (R Z4744 u72 72) u106 106),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2099,Z5611,Z2099,Z2099⟩,⟨(R u49 Z2926 49),(R (R Z6542 u40 40) u104 104),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u26 Z473 26),(R Z4000 u72 72),(R Z7424 u92 92),(R u26 Z473 26)⟩,⟨Z1393,(R Z4914 u106 106),Z1393,Z1393⟩,⟨(R u124 Z2285 124),(R (R Z5751 u96 96) u120 120),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R Z3199 u58 58),Z6759,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4318 u87 87),(R Z7657 u92 92),(R u15 Z634 15)⟩,⟨Z1733,Z5053,Z1733,Z1733⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5988,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3352,Z6909,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3642,(R (R (R Z7111 u40 40) u92 92) u104 104),(R u65 Z69 65)⟩,⟨(R u79 Z788 79),Z4588,(R (R Z7799 u40 40) u104 104),(R u79 Z788 79)⟩,⟨Z1920,(R Z5450 u87 87),Z1920,Z1920⟩,⟨(R (R Z2672 u20 20) u60 60),Z6280,(R (R Z2672 u20 20) u60 60),(R (R Z2672 u20 20) u60 60)⟩⟩,⟨⟨Z282,Z3800,(R Z7236 u92 92),Z282⟩,⟨(R Z1154 u24 24),(R (R Z4800 u72 72) u87 87),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2141,(R Z5657 u96 96),Z2141,Z2141⟩,⟨(R u124 (R u122 Z3002 122) 124),Z6588,(R u124 (R u122 Z3002 122) 124),(R u124 (R u122 Z3002 122) 124)⟩⟩,⟨⟨(R u15 Z518 15),Z4051,(R (R (R Z7571 u40 40) u92 92) u104 104),(R u15 Z518 15)⟩,⟨Z1479,Z4979,Z1479,Z1479⟩,⟨Z2330,Z5779,Z2330,Z2330⟩,⟨(R u63 Z3232 63),(R Z6820 u92 92),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z691,(R Z4353 u87 87),(R Z7678 u92 92),Z691⟩,⟨Z1788,Z5121,Z1788,Z1788⟩,⟨(R Z2502 u104 104),Z6040,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3420,(R Z6971 u92 92),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3680,Z7135,(R u65 Z127 65)⟩,⟨Z917,(R Z4656 u106 106),(R (R Z7828 u40 40) u104 104),Z917⟩,⟨Z1955,(R Z5469 u87 87),Z1955,Z1955⟩,⟨(R u113 Z2739 113),(R (R Z6422 u40 40) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3861,Z7260,(R u79 Z341 79)⟩,⟨Z1287,(R (R Z4842 u72 72) u106 106),Z1287,Z1287⟩,⟨Z2209,(R (R Z5690 u106 106) u120 120),Z2209,Z2209⟩,⟨(R u124 (R u122 Z3100 122) 124),(R (R Z6643 u40 40) u104 104),(R u124 (R u122 Z3100 122) 124),(R u124 (R u122 Z3100 122) 124)⟩⟩,⟨⟨Z574,Z4098,(R (R Z7598 u40 40) u104 104),Z574⟩,⟨(R u26 Z1512 26),(R Z5006 u96 96),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨Z2358,(R Z5815 u120 120),Z2358,Z2358⟩,⟨(R u127 Z3255 127),Z6846,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z713,(R Z4458 u120 120),Z7707,Z713⟩,⟨Z1817,(R Z5144 u96 96),Z1817,Z1817⟩,⟨(R u113 Z2528 113),Z6092,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3489,Z6995,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3543,Z7027,(R u65 Z23 65)⟩,⟨(R u15 Z741 15),(R Z4522 u96 96),Z7744,(R u15 Z741 15)⟩,⟨Z1859,Z5168,Z1859,Z1859⟩,⟨(R u113 Z2570 113),Z6184,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3729,Z7167,(R u84 Z183 84)⟩,⟨Z1038,(R Z4712 u120 120),Z1038,Z1038⟩,⟨Z2015,(R Z5505 u87 87),Z2015,Z2015⟩,⟨Z2806,Z6500,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z446 65),(R Z3930 u96 96),(R Z7332 u92 92),(R u65 Z446 65)⟩,⟨Z1356,(R (R (R Z4886 u72 72) u106 106) u120 120),Z1356,Z1356⟩,⟨Z2255,(R (R Z5733 u96 96) u106 106),Z2255,Z2255⟩,⟨(R u127 Z3163 127),Z6729,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z613,Z4158,(R Z7641 u92 92),Z613⟩,⟨(R Z1631 u24 24),(R Z5033 u120 120),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2388,Z5890,Z2388,Z2388⟩,⟨Z3319,Z6891,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3615,Z7066,(R u1 Z40 1)⟩,⟨Z758,(R Z4550 u96 96),Z7770,Z758⟩,⟨Z1896,(R Z5434 u87 87),Z1896,Z1896⟩,⟨(R u113 Z2623 113),Z6228,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3761,Z7221,(R u65 Z237 65)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R (R Z4748 u72 72) u120 120),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2109,(R Z5633 u106 106),Z2109,Z2109⟩,⟨(R u49 Z2932 49),Z6548,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z481,(R Z4012 u72 72),Z7442,Z481⟩,⟨(R u26 Z1406 26),(R Z4918 u120 120),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R Z2290 u106 106),Z5757,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3203 u58 58),Z6783,(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4328 u87 87) u96 96),(R Z7663 u92 92),(R u79 Z648 79)⟩,⟨Z1737,(R (R Z5091 u87 87) u96 96),Z1737,Z1737⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6002 u40 40) u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3372,Z6914,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z88,Z3649,(R Z7115 u92 92),Z88⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4596 u106 106),Z7806,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1929,(R (R Z5455 u87 87) u96 96),Z1929,Z1929⟩,⟨(R u84 Z2683 84),Z6320,(R u84 Z2683 84),(R u84 Z2683 84)⟩⟩,⟨⟨(R u86 Z293 86),Z3816,Z7244,(R u86 Z293 86)⟩,⟨(R u26 Z1241 26),(R (R Z4804 u72 72) u87 87),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2149,(R Z5662 u96 96),Z2149,Z2149⟩,⟨(R u63 Z3031 63),Z6616,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z539 79),Z4074,(R Z7576 u92 92),(R u79 Z539 79)⟩,⟨Z1494,Z4985,Z1494,Z1494⟩,⟨Z2345,(R Z5787 u120 120),Z2345,Z2345⟩,⟨(R u63 Z3237 63),(R Z6826 u92 92),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z695,(R (R Z4358 u87 87) u120 120),Z7688,Z695⟩,⟨Z1797,Z5129,Z1797,Z1797⟩,⟨(R u49 Z2509 49),(R Z6056 u92 92),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3437,(R Z6976 u92 92),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z139,Z3686,Z7142,Z139⟩,⟨(R Z940 u20 20),(R Z4660 u106 106),Z7844,(R Z940 u20 20)⟩,⟨Z1959,(R Z5477 u87 87),Z1959,Z1959⟩,⟨Z2750,Z6436,Z2750,Z2750⟩⟩,⟨⟨Z364,Z3874,(R (R Z7272 u40 40) u104 104),Z364⟩,⟨(R u26 Z1293 26),(R (R Z4851 u72 72) u96 96),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2217,(R (R Z5710 u96 96) u106 106),Z2217,Z2217⟩,⟨(R u124 Z3114 124),(R (R Z6648 u40 40) u104 104),(R u124 Z3114 124),(R u124 Z3114 124)⟩⟩,⟨⟨Z582,Z4108,(R (R Z7605 u40 40) u104 104),Z582⟩,⟨(R Z1524 u22 22),(R Z5011 u96 96),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2362,Z5828,Z2362,Z2362⟩,⟨(R u127 Z3259 127),Z6853,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z717,Z4476,(R (R Z7715 u40 40) u104 104),Z717⟩,⟨Z1822,Z5149,Z1822,Z1822⟩,⟨(R u113 Z2532 113),Z6108,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3496,Z6999,Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3506,(R (R Z7009 u40 40) u104 104),(R u1 Z6 1)⟩,⟨Z722,Z4498,Z7725,Z722⟩,⟨Z1833,Z5156,Z1833,Z1833⟩,⟨(R u113 Z2537 113),Z6140,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z154,Z3703,(R (R Z7153 u40 40) u104 104),Z154⟩,⟨(R u88 (R u84 Z997 84) 88),Z4676,(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨Z1970,(R (R Z5489 u87 87) u106 106),Z1970,Z1970⟩,⟨Z2765,(R Z6462 u92 92),Z2765,Z2765⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3879,Z7278,(R (R Z379 u24 24) u40 40)⟩,⟨(R u26 Z1302 26),(R (R (R Z4856 u72 72) u96 96) u120 120),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2238,(R Z5716 u96 96),Z2238,Z2238⟩,⟨(R u63 Z3127 63),Z6713,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z589,Z4142,(R (R Z7616 u40 40) u104 104),Z589⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5018 u120 120),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2367,(R Z5843 u106 106),Z2367,Z2367⟩,⟨(R u63 Z3266 63),(R (R Z6865 u40 40) u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3575,(R Z7041 u92 92),(R u65 Z28 65)⟩,⟨(R u79 Z746 79),(R (R Z4528 u96 96) u106 106),(R (R Z7751 u40 40) u104 104),(R u79 Z746 79)⟩,⟨(R Z1867 u104 104),(R (R Z5175 u106 106) u120 120),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2577 113),Z6196,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3739,(R (R Z7181 u40 40) u104 104),(R u1 Z200 1)⟩,⟨(R u86 Z1059 86),(R (R Z4736 u72 72) u87 87),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R Z2025 u104 104),(R Z5599 u96 96),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2849 127),Z6512,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z455,(R Z3974 u72 72),(R (R Z7355 u40 40) u104 104),Z455⟩,⟨Z1367,(R Z4906 u87 87),Z1367,Z1367⟩,⟨(R Z2265 u60 60),(R Z5739 u96 96),(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3177,(R (R Z6741 u40 40) u104 104),Z3177,Z3177⟩⟩,⟨⟨Z618,Z4168,(R Z7647 u92 92),Z618⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5041 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2396 u106 106),Z5964,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3325,Z6896,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3620,(R (R Z7100 u40 40) u104 104),(R u1 Z45 1)⟩,⟨(R u15 Z763 15),Z4568,(R (R Z7779 u40 40) u104 104),(R u15 Z763 15)⟩,⟨Z1905,(R Z5442 u87 87),Z1905,Z1905⟩,⟨(R u113 Z2636 113),Z6260,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z249,Z3767,(R Z7228 u92 92),Z249⟩,⟨(R u86 Z1122 86),(R Z4758 u72 72),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R Z2130 u106 106),Z5643,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u122 (R u113 Z2947 113) 122),Z6564,(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R Z4030 u72 72),(R (R Z7461 u40 40) u104 104),(R (R Z508 u90 90) u106 106)⟩,⟨Z1465,(R Z4957 u87 87),Z1465,Z1465⟩,⟨Z2313,(R Z5770 u106 106),Z2313,Z2313⟩,⟨(R u122 Z3215 122),Z6809,(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4334 u87 87),(R (R (R Z7669 u40 40) u92 92) u104 104),(R u79 Z660 79)⟩,⟨Z1761,(R Z5098 u87 87),Z1761,Z1761⟩,⟨(R Z2476 u40 40),Z6012,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3392,(R (R Z6939 u40 40) u104 104),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3663,Z7128,(R u1 Z102 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4610 u120 120),(R (R Z7819 u40 40) u104 104),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1934,(R (R Z5460 u87 87) u96 96),Z1934,Z1934⟩,⟨(R u49 Z2706 49),(R Z6402 u92 92),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3828,(R (R Z7250 u40 40) u104 104),(R u15 Z308 15)⟩,⟨Z1273,(R (R Z4812 u72 72) u87 87),Z1273,Z1273⟩,⟨(R Z2160 u58 58),(R Z5673 u106 106),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u127 (R u124 Z3051 124) 127),(R (R Z6634 u40 40) u104 104),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4084,Z7583,(R u79 Z551 79)⟩,⟨Z1500,Z4993,Z1500,Z1500⟩,⟨Z2351,(R (R Z5799 u106 106) u120 120),Z2351,Z2351⟩,⟨(R u127 Z3248 127),Z6835,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z704,(R Z4428 u96 96),Z7693,Z704⟩,⟨Z1808,Z5137,Z1808,Z1808⟩,⟨(R u49 Z2516 49),Z6072,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3458,(R (R Z6985 u40 40) u104 104),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3524,Z7014,(R u1 Z11 1)⟩,⟨(R u15 Z728 15),(R Z4514 u96 96),Z7736,(R u15 Z728 15)⟩,⟨Z1846,Z5160,Z1846,Z1846⟩,⟨(R u49 Z2544 49),Z6148,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R Z165 u20 20),Z3712,Z7158,(R Z165 u20 20)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z4692,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R Z1974 u104 104),(R Z5494 u87 87),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2787,(R Z6472 u92 92),Z2787,Z2787⟩⟩,⟨⟨(R u1 Z415 1),Z3885,Z7285,(R u1 Z415 1)⟩,⟨(R (R u26 Z1311 26) u58 58),(R Z4867 u72 72),(R (R u26 Z1311 26) u58 58),(R (R u26 Z1311 26) u58 58)⟩,⟨Z2243,(R Z5720 u96 96),Z2243,Z2243⟩,⟨(R u63 Z3139 63),Z6720,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z595,(R Z4148 u96 96),(R Z7634 u92 92),Z595⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5023,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2373,(R Z5849 u106 106),Z2373,Z2373⟩,⟨(R u63 Z3273 63),Z6875,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3591,(R (R Z7046 u40 40) u104 104),(R u65 Z32 65)⟩,⟨(R u79 Z750 79),(R Z4537 u96 96),Z7757,(R u79 Z750 79)⟩,⟨Z1871,Z5183,Z1871,Z1871⟩,⟨(R u49 Z2597 49),(R (R Z6206 u40 40) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3745,Z7197,(R u1 Z213 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4741 u72 72),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2083,(R Z5607 u96 96),Z2083,Z2083⟩,⟨(R (R Z2883 u24 24) u40 40),Z6536,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u26 Z465 26),(R (R Z3990 u72 72) u87 87),(R Z7411 u92 92),(R u26 Z465 26)⟩,⟨(R Z1389 u92 92),Z4911,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u124 Z2276 124),(R Z5746 u96 96),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3192,Z6754,Z3192,Z3192⟩⟩,⟨⟨(R u15 Z630 15),(R Z4178 u120 120),(R (R (R Z7653 u40 40) u92 92) u104 104),(R u15 Z630 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5047,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2400 u106 106),(R Z5982 u92 92),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨Z3335,(R Z6905 u92 92),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3637,Z7105,(R u65 Z66 65)⟩,⟨(R u15 Z767 15),(R Z4580 u120 120),Z7794,(R u15 Z767 15)⟩,⟨Z1913,(R (R Z5447 u87 87) u106 106),Z1913,Z1913⟩,⟨Z2659,(R (R Z6268 u40 40) u104 104),Z2659,Z2659⟩⟩,⟨⟨(R Z270 u22 22),Z3793,(R Z7233 u92 92),(R Z270 u22 22)⟩,⟨(R Z1150 u24 24),(R Z4763 u72 72),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2137,(R Z5654 u96 96),Z2137,Z2137⟩,⟨(R u113 Z2956 113),(R (R Z6576 u40 40) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z512,(R (R Z4040 u72 72) u120 120),(R Z7567 u92 92),Z512⟩,⟨Z1470,(R Z4962 u87 87),Z1470,Z1470⟩,⟨Z2326,Z5775,Z2326,Z2326⟩,⟨(R u122 Z3222 122),Z6816,(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩,⟨⟨Z688,(R (R Z4344 u87 87) u106 106),(R Z7674 u92 92),Z688⟩,⟨Z1770,(R Z5116 u96 96),Z1770,Z1770⟩,⟨Z2492,Z6030,Z2492,Z2492⟩,⟨Z3397,(R (R Z6964 u40 40) u104 104),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3670,Z7132,(R u65 Z117 65)⟩,⟨(R (R Z887 u20 20) u22 22),Z4646,(R (R Z7824 u40 40) u104 104),(R (R Z887 u20 20) u22 22)⟩,⟨Z1944,(R Z5465 u87 87),Z1944,Z1944⟩,⟨(R u113 Z2731 113),Z6411,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3832,Z7254,(R u15 Z317 15)⟩,⟨(R Z1283 u90 90),(R (R Z4831 u72 72) u106 106),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2197,(R Z5680 u106 106),Z2197,Z2197⟩,⟨(R u127 Z3062 127),(R (R Z6639 u40 40) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z565,Z4088,Z7588,Z565⟩,⟨(R u26 Z1506 26),(R Z5003 u96 96),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2355,Z5810,Z2355,Z2355⟩,⟨(R u127 Z3252 127),Z6843,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z709,Z4446,Z7700,Z709⟩,⟨Z1813,(R (R Z5141 u96 96) u106 106),Z1813,Z1813⟩,⟨(R u113 Z2525 113),Z6080,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3465,Z6992,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3539,(R (R Z7019 u40 40) u104 104),(R u65 Z20 65)⟩,⟨(R u15 Z733 15),(R Z4518 u96 96),(R (R Z7741 u40 40) u104 104),(R u15 Z733 15)⟩,⟨Z1853,(R Z5165 u106 106),Z1853,Z1853⟩,⟨(R u49 Z2551 49),Z6172,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3722,Z7163,(R u84 Z177 84)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z4700 u120 120),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R Z1999 u40 40),(R Z5499 u87 87),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u86 Z2798 86),(R Z6480 u92 92),(R u86 Z2798 86),(R u86 Z2798 86)⟩⟩,⟨⟨(R u65 Z437 65),Z3903,Z7321,(R u65 Z437 65)⟩,⟨Z1343,(R (R Z4873 u72 72) u120 120),Z1343,Z1343⟩,⟨Z2249,(R (R Z5725 u96 96) u106 106),Z2249,Z2249⟩,⟨(R u127 Z3153 127),Z6726,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z606,Z4154,(R Z7638 u92 92),Z606⟩,⟨(R Z1628 u24 24),Z5028,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2382,(R Z5857 u120 120),Z2382,Z2382⟩,⟨(R u127 (R u124 Z3296 124) 127),Z6884,(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3602,Z7050,(R u1 Z37 1)⟩,⟨(R u79 Z754 79),(R (R Z4542 u96 96) u120 120),Z7763,(R u79 Z754 79)⟩,⟨Z1892,Z5189,Z1892,Z1892⟩,⟨(R u49 Z2610 49),Z6212,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3758,Z7217,(R u65 Z227 65)⟩,⟨(R u88 (R u86 Z1113 86) 88),(R Z4745 u72 72),(R u88 (R u86 Z1113 86) 88),(R u88 (R u86 Z1113 86) 88)⟩,⟨Z2104,(R Z5618 u106 106),Z2104,Z2104⟩,⟨(R u49 Z2927 49),(R (R Z6543 u40 40) u104 104),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z474,(R Z4002 u72 72),(R (R (R Z7427 u40 40) u92 92) u104 104),Z474⟩,⟨(R u26 Z1395 26),Z4915,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2286,(R Z5754 u106 106),Z2286,Z2286⟩,⟨(R Z3200 u58 58),Z6761,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4320 u87 87),(R (R (R Z7660 u40 40) u92 92) u104 104),(R u79 Z645 79)⟩,⟨Z1734,(R Z5055 u120 120),Z1734,Z1734⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5991,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3353,(R (R Z6910 u40 40) u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3644,(R Z7112 u92 92),(R u65 Z70 65)⟩,⟨(R u79 Z791 79),(R Z4593 u106 106),(R (R Z7800 u40 40) u104 104),(R u79 Z791 79)⟩,⟨Z1922,(R (R Z5451 u87 87) u120 120),Z1922,Z1922⟩,⟨(R (R Z2673 u20 20) u60 60),Z6311,(R (R Z2673 u20 20) u60 60),(R (R Z2673 u20 20) u60 60)⟩⟩,⟨⟨(R u86 Z283 86),Z3810,Z7239,(R u86 Z283 86)⟩,⟨Z1235,(R (R Z4801 u72 72) u87 87),Z1235,Z1235⟩,⟨Z2143,(R Z5658 u96 96),Z2143,Z2143⟩,⟨(R u122 (R (R Z3016 u90 90) u106 106) 122),(R (R Z6603 u40 40) u104 104),(R u122 (R (R Z3016 u90 90) u106 106) 122),(R u122 (R (R Z3016 u90 90) u106 106) 122)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4062 u87 87),(R Z7572 u92 92),(R u15 Z519 15)⟩,⟨Z1480,Z4981,Z1480,Z1480⟩,⟨Z2342,Z5782,Z2342,Z2342⟩,⟨(R u63 Z3233 63),(R (R (R Z6822 u40 40) u92 92) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z692,(R Z4354 u87 87),(R Z7679 u92 92),Z692⟩,⟨Z1789,Z5126,Z1789,Z1789⟩,⟨Z2503,Z6050,Z2503,Z2503⟩,⟨Z3432,(R Z6972 u92 92),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3682,(R (R Z7138 u40 40) u104 104),(R u65 Z128 65)⟩,⟨Z934,(R Z4657 u106 106),(R (R Z7830 u40 40) u104 104),Z934⟩,⟨Z1956,(R Z5472 u87 87),Z1956,Z1956⟩,⟨(R u113 Z2743 113),(R (R Z6423 u40 40) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3866,Z7262,(R u79 Z344 79)⟩,⟨(R u26 Z1289 26),(R Z4848 u72 72),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2211,(R Z5692 u106 106),Z2211,Z2211⟩,⟨(R u124 (R u122 Z3108 122) 124),(R (R Z6644 u40 40) u104 104),(R u124 (R u122 Z3108 122) 124),(R u124 (R u122 Z3108 122) 124)⟩⟩,⟨⟨Z579,Z4100,Z7600,Z579⟩,⟨(R u26 Z1513 26),(R Z5007 u96 96),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨Z2359,(R Z5818 u106 106),Z2359,Z2359⟩,⟨(R u127 Z3256 127),(R (R Z6849 u40 40) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z714,(R Z4460 u120 120),(R (R Z7712 u40 40) u104 104),Z714⟩,⟨Z1818,(R (R Z5145 u96 96) u120 120),Z1818,Z1818⟩,⟨(R u113 Z2529 113),Z6094,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3491,Z6996,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3553,Z7029,(R u65 Z24 65)⟩,⟨(R u79 Z742 79),(R Z4524 u96 96),Z7746,(R u79 Z742 79)⟩,⟨Z1860,(R Z5169 u120 120),Z1860,Z1860⟩,⟨(R u122 (R u113 Z2572 113) 122),(R Z6186 u92 92),(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩⟩,⟨⟨(R u84 Z187 84),Z3733,Z7168,(R u84 Z187 84)⟩,⟨(R Z1046 u22 22),Z4720,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2016,(R (R Z5507 u87 87) u120 120),Z2016,Z2016⟩,⟨(R u63 Z2814 63),(R (R Z6505 u40 40) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z3931 u96 96),(R (R (R Z7336 u40 40) u92 92) u104 104),(R u65 Z447 65)⟩,⟨Z1361,(R (R Z4888 u72 72) u106 106),Z1361,Z1361⟩,⟨Z2257,(R (R Z5734 u96 96) u106 106),Z2257,Z2257⟩,⟨(R u127 Z3164 127),Z6731,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z614 u92 92),(R Z4161 u106 106),(R Z7643 u92 92),(R Z614 u92 92)⟩,⟨Z1659,(R Z5036 u106 106),Z1659,Z1659⟩,⟨Z2389,Z5918,Z2389,Z2389⟩,⟨Z3320,Z6892,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3616,Z7072,(R u1 Z41 1)⟩,⟨(R u15 Z759 15),(R Z4551 u96 96),Z7774,(R u15 Z759 15)⟩,⟨Z1897,(R (R Z5436 u87 87) u106 106),Z1897,Z1897⟩,⟨(R u113 Z2632 113),Z6244,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3762,Z7222,(R u65 Z238 65)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R Z4750 u72 72),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2121,(R Z5634 u106 106),Z2121,Z2121⟩,⟨(R Z2935 u58 58),Z6551,(R Z2935 u58 58),(R Z2935 u58 58)⟩⟩,⟨⟨Z486,(R Z4014 u72 72),Z7444,Z486⟩,⟨(R (R Z1419 u20 20) u60 60),Z4920,(R (R Z1419 u20 20) u60 60),(R (R Z1419 u20 20) u60 60)⟩,⟨Z2295,(R Z5758 u120 120),Z2295,Z2295⟩,⟨(R u122 Z3208 122),Z6784,(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4329 u87 87),(R Z7664 u92 92),(R u79 Z656 79)⟩,⟨Z1750,(R Z5092 u87 87),Z1750,Z1750⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6003 u40 40) u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3373,Z6915,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3651,(R Z7116 u92 92),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4602,Z7808,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1930,(R (R Z5456 u87 87) u96 96),Z1930,Z1930⟩,⟨(R u124 Z2687 124),(R (R Z6323 u40 40) u104 104),(R u124 Z2687 124),(R u124 Z2687 124)⟩⟩,⟨⟨(R Z295 u72 72),Z3817,Z7245,(R Z295 u72 72)⟩,⟨(R u26 Z1242 26),(R (R (R Z4806 u72 72) u87 87) u106 106),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2151,Z5663,Z2151,Z2151⟩,⟨(R u63 Z3037 63),Z6622,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4077 u96 96),Z7578,(R u79 Z543 79)⟩,⟨Z1495,Z4987,Z1495,Z1495⟩,⟨Z2347,(R Z5789 u106 106),Z2347,Z2347⟩,⟨(R u63 Z3238 63),Z6829,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z696,(R (R Z4360 u87 87) u120 120),Z7689,Z696⟩,⟨Z1798,(R Z5131 u106 106),Z1798,Z1798⟩,⟨(R u49 Z2510 49),Z6058,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3451,(R Z6977 u92 92),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z141,Z3688,(R (R Z7145 u40 40) u104 104),Z141⟩,⟨(R Z941 u20 20),(R (R Z4662 u106 106) u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1960,(R Z5480 u87 87),Z1960,Z1960⟩,⟨Z2753,Z6442,Z2753,Z2753⟩⟩,⟨⟨(R Z374 u24 24),Z3875,(R (R Z7273 u40 40) u104 104),(R Z374 u24 24)⟩,⟨(R u26 Z1294 26),(R (R (R Z4852 u72 72) u96 96) u106 106),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2223,(R Z5711 u96 96),Z2223,Z2223⟩,⟨(R u124 (R Z3122 u92 92) 124),Z6659,(R u124 (R Z3122 u92 92) 124),(R u124 (R Z3122 u92 92) 124)⟩⟩,⟨⟨Z585,(R Z4110 u120 120),(R (R Z7612 u40 40) u104 104),Z585⟩,⟨(R u86 Z1534 86),Z5012,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2363,(R Z5838 u106 106),Z2363,Z2363⟩,⟨(R u127 Z3260 127),Z6854,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z718,Z4478,(R (R Z7716 u40 40) u104 104),Z718⟩,⟨Z1826,(R Z5150 u106 106),Z1826,Z1826⟩,⟨(R u113 Z2533 113),Z6118,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3498,Z7001,Z3498,Z3498⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36540 ok36540)
