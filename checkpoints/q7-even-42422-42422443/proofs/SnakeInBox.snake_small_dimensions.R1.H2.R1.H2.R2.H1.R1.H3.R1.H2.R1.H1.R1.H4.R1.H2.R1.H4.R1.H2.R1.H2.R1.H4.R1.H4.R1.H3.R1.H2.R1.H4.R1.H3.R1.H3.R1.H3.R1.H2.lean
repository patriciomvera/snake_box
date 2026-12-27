import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1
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
private def s20002 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8264961083723387158552) (lf 57349) (lf 57349)) (node (lf 1071961176664227982) (lf 105012488208392) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12987084341976450695200) (lf 13959315468) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3391773)) (node (node (lf 5033385995) (lf 8043744272225569259548) (lf 5033385995) (lf 5033385995)) (node (lf 136901614297269) (lf 122608834625572) (lf 136901614297269) (lf 136901614297269)) (node (lf 7315742763) (lf 6174687252) (lf 7315742763) (lf 7315742763)) (lf 3293523)) (node (node (lf 10182836931263069331460) (lf 16107798640) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1035945575865450695) (lf 111063492952138) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 7986798647) (lf 909818389160345638) (lf 7986798647) (lf 7986798647)) (lf 3441023)) (node (node (lf 1269911) (lf 9298086860234290741312) (lf 1269911) (lf 1269911)) (node (lf 123709085524113) (lf 936839991085285384) (lf 123709085524113) (lf 123709085524113)) (node (lf 2105535) (lf 1044946171472969802) (lf 2105535) (lf 2105535)) (lf 1135020366734786638))) (node (node (node (lf 1335435) (lf 981896879154085912) (lf 1335435) (lf 1335435)) (node (lf 133602945179827) (lf 6376013836) (lf 133602945179827) (lf 133602945179827)) (node (lf 1990887) (lf 97859890610196) (lf 1990887) (lf 1990887)) (lf 3309863)) (node (node (lf 3154239499) (lf 138550143057966) (lf 3154239499) (lf 3154239499)) (node (lf 16845856947) (lf 14966226980) (lf 16845856947) (lf 16845856947)) (node (lf 7449927727) (lf 97859890659364) (lf 7449927727) (lf 7449927727)) (lf 3440993)) (node (node (lf 13745439023113) (lf 136355548954736) (lf 13745439023113) (lf 13745439023113)) (node (lf 15638077641) (lf 6376095826) (lf 15638077641) (lf 15638077641)) (node (lf 13872528070710259515496) (lf 1044936275599491114) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 10939990040)) (node (node (lf 4362346513) (lf 9298167929425630068808) (lf 4362346513) (lf 4362346513)) (node (lf 1108007568553853078) (lf 114358336847880) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8658034753) (lf 127551134302290) (lf 8658034753) (lf 8658034753)) (lf 100065222246416))) (node (node (node (lf 4765048839) (lf 100066027552796) (lf 4765048839) (lf 4765048839)) (node (lf 64324987297813) (lf 14965620756) (lf 64324987297813) (lf 64324987297813)) (node (lf 7047274567) (lf 97859890659348) (lf 7047274567) (lf 7047274567)) (lf 3391803)) (node (node (lf 1224996691971784716) (lf 123157516910646) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 2072733) (lf 105014501474342) (lf 2072733) (lf 2072733)) (node (lf 1657395039200706664) (lf 97864319909924) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3195245)) (node (node (lf 828750302635278472) (lf 9150449850652492824628) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 120410416455883) (lf 127556167499880) (lf 120410416455883) (lf 120410416455883)) (node (lf 8389615723) (lf 7785513002) (lf 8389615723) (lf 8389615723)) (lf 12885450816)) (node (node (lf 417827) (lf 9298140915524447191126) (lf 417827) (lf 417827)) (node (lf 16711950489) (lf 127550328307724) (lf 16711950489) (lf 16711950489)) (lf 3219847) (lf 8265042144118633463824))) (node (node (node (lf 9740205138888510980100) (lf 8264952078723155656732) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 9076653869361651925142) (lf 12818677780) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 62129454243913) (lf 101161244229652) (lf 62129454243913) (lf 62129454243913)) (lf 3424585)) (node (node (lf 5570453523) (lf 119859653066816) (lf 5570453523) (lf 5570453523)) (node (lf 1581241) (lf 122607895199800) (lf 1581241) (lf 1581241)) (node (lf 68727597867123) (lf 111058459639844) (lf 68727597867123) (lf 68727597867123)) (lf 3342709)) (node (node (lf 8043618171440365453450) (lf 9298023804341949300790) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8781650092566125265038) (lf 801715503818244104) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727732019293) (lf 101161244442680) (lf 68727732019293) (lf 68727732019293)) (lf 16644333688)) (node (node (lf 1035927981531652258) (lf 1004393985495842824) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 68725987057693) (lf 91267250044940) (lf 68725987057693) (lf 68725987057693)) (lf 3326221) (lf 113259898847256)))) (node (node (node (node (lf 155655) (lf 7379562404179991855128) (lf 155655) (lf 155655)) (node (lf 1581201) (lf 14965440524) (lf 1581201) (lf 1581201)) (node (lf 843877) (lf 13959593996) (lf 843877) (lf 843877)) (lf 3408159)) (node (node (lf 111061010333835) (lf 9298140883638609985564) (lf 111061010333835) (lf 111061010333835)) (node (lf 136902151184565) (lf 14966980644) (lf 136902151184565) (lf 136902151184565)) (node (lf 68727060930667) (lf 7785381908) (lf 68727060930667) (lf 68727060930667)) (lf 3424599)) (node (node (lf 3691192343) (lf 131955220676686) (lf 3691192343) (lf 3691192343)) (node (lf 1035945575865442438) (lf 111063493083210) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16712130743) (lf 828753597075750950) (lf 16712130743) (lf 16712130743)) (lf 105564055560256)) (node (node (lf 1237135) (lf 8855419045659984740416) (lf 1237135) (lf 1237135)) (node (lf 8855446076609906933904) (lf 74772965048328) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2056383) (lf 127557308317778) (lf 2056383) (lf 2056383)) (lf 1135039058432458864))) (node (node (node (lf 2483101701) (lf 9298086838244058185752) (lf 2483101701) (lf 2483101701)) (node (lf 8929043885775664726162) (lf 14966030348) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1990819) (lf 13958938644) (lf 1990819) (lf 1990819)) (lf 3309867)) (node (node (lf 81605370723237347941498886) (lf 13691682868) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1581243) (lf 1004411579695415334) (lf 1581243) (lf 1581243)) (node (lf 16175194319) (lf 5503270948) (lf 16175194319) (lf 16175194319)) (lf 3539297)) (node (node (lf 31338296188937) (lf 7379508373079091216430) (lf 31338296188937) (lf 31338296188937)) (node (lf 15638012041) (lf 127558314950738) (lf 15638012041) (lf 15638012041)) (node (lf 13872528070710259417144) (lf 111056177938474) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 10469531676)) (node (node (lf 10805813393) (lf 1135024767532761174) (lf 10805813393) (lf 10805813393)) (node (lf 1761433) (lf 74774039117832) (lf 1761433) (lf 1761433)) (node (lf 17249050873) (lf 7785513052) (lf 17249050873) (lf 17249050873)) (lf 13691387920))) (node (node (node (lf 13355786375) (lf 113260167282716) (lf 13355786375) (lf 13355786375)) (node (lf 31339772796967) (lf 122608834625556) (lf 31339772796967) (lf 31339772796967)) (node (lf 6912794663) (lf 6174359572) (lf 6912794663) (lf 6912794663)) (lf 3350935)) (node (node (lf 14026940559) (lf 105565599039546) (lf 14026940559) (lf 14026940559)) (node (lf 516155) (lf 14965948458) (lf 516155) (lf 516155)) (node (lf 141303419314385) (lf 101160573141028) (lf 141303419314385) (lf 141303419314385)) (lf 3342701)) (node (node (lf 6107144219) (lf 8043681235024925491252) (lf 6107144219) (lf 6107144219)) (node (lf 981897982156300426) (lf 12818743404) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 8255332411) (lf 97864320254002) (lf 8255332411) (lf 8255332411)) (lf 1671203)) (node (node (lf 1315106070263537698) (lf 9298240000213807661152) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 67626206978123) (lf 97859890610188) (lf 67626206978123) (lf 67626206978123)) (lf 3293443) (lf 7084252369413516525592))) (node (node (node (lf 84122371432581) (lf 918839887569354780) (lf 84122371432581) (lf 84122371432581)) (node (lf 35737953558581) (lf 12818743316) (lf 35737953558581) (lf 35737953558581)) (node (lf 13282196226605860044900) (lf 114362497417236) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3260747)) (node (node (lf 15944596496403) (lf 138551351017536) (lf 15944596496403) (lf 15944596496403)) (node (lf 680003) (lf 122607895478328) (lf 680003) (lf 680003)) (node (lf 68727329300533) (lf 13959528484) (lf 68727329300533) (lf 68727329300533)) (lf 3449251)) (node (node (lf 51129237020685) (lf 918839889582620730) (lf 51129237020685) (lf 51129237020685)) (node (lf 132505178595533) (lf 74772964868104) (lf 132505178595533) (lf 132505178595533)) (node (lf 14020102025499227619420) (lf 101162318266424) (lf 14020102025499227619420) (lf 14020102025499227619420)) (lf 864790095440904244)) (node (node (lf 32438747488267) (lf 909832137216704520) (lf 32438747488267) (lf 32438747488267)) (node (lf 1567320846489067548) (lf 97862038208524) (lf 1567320846489067548) (lf 1567320846489067548)) (lf 3457297) (lf 131951596797976)))) (node (node (node (node (lf 1106053) (lf 8043645190834743672856) (lf 1106053) (lf 1106053)) (node (lf 1466419) (lf 105014500835340) (lf 1466419) (lf 1466419)) (node (lf 942183) (lf 7785299980) (lf 942183) (lf 942183)) (lf 3178789)) (node (node (lf 1206973497100812292) (lf 100067235512366) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 9150449853405433594008) (lf 6376095780) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1639371844329750628) (lf 801731996492808228) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3391835)) (node (node (lf 10268893319) (lf 136353804124246) (lf 10268893319) (lf 10268893319)) (node (lf 1477237857281687560) (lf 13959422044) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16577781943) (lf 114360350244902) (lf 16577781943) (lf 16577781943)) (lf 810737552788455440)) (node (node (lf 8191210140627507527822) (lf 9298276011418640646208) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12470404365078690807826) (lf 828737104401334280) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 1958079) (lf 13959528540) (lf 1958079) (lf 1958079)) (lf 7379382255796850196496))) (node (node (node (lf 1122437) (lf 8265123213309972791320) (lf 1122437) (lf 1122437)) (node (lf 31339638579221) (lf 14966161420) (lf 31339638579221) (lf 31339638579221)) (node (lf 7047258149) (lf 7248052244) (lf 7047258149) (lf 7047258149)) (lf 3457327)) (node (node (lf 13892722831) (lf 123157382692916) (lf 13892722831) (lf 13892722831)) (node (lf 1532061) (lf 91265841119270) (lf 1532061) (lf 1532061)) (node (lf 8855513644349823500462) (lf 7784972324) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3260771)) (node (node (lf 10330428896601853558792) (lf 9298023799943902789678) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 15638012041) (lf 12818743378) (lf 15638012041) (lf 15638012041)) (node (lf 16712130745) (lf 13959315498) (lf 16712130745) (lf 16712130745)) (lf 11678277678)) (node (node (lf 15100813465) (lf 1080987069562355808) (lf 15100813465) (lf 15100813465)) (node (lf 1843401) (lf 74774576201736) (lf 1843401) (lf 1843401)) (lf 17249018081) (lf 136349106503696))) (node (node (node (lf 13355901063) (lf 131951865233436) (lf 13355901063) (lf 13355901063)) (node (lf 93696104730989123407757334) (lf 14966980628) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15638257831) (lf 891810587452260372) (lf 15638257831) (lf 15638257831)) (lf 3473729)) (node (node (lf 936836693155233928) (lf 117660227125306) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1564859) (lf 14966226986) (lf 1564859) (lf 1564859)) (node (lf 1153054011731804368) (lf 101162854842404) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3457393)) (node (node (lf 10537361555) (lf 1008918478797406260) (lf 10537361555) (lf 10537361555)) (node (lf 14027432139) (lf 74769206706184) (lf 14027432139) (lf 14027432139)) (node (lf 16980599003) (lf 891813887463702584) (lf 16980599003) (lf 16980599003)) (lf 14362632278)) (node (node (lf 1368103) (lf 122608834625599) (lf 1368103) (lf 1368103)) (node (lf 138003407790235) (lf 13958938636) (lf 138003407790235) (lf 138003407790235)) (lf 3211529) (lf 9297861658262689251352))) (node (node (node (lf 900803497552822404) (lf 8043681221830785957916) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 66524816023607) (lf 122606686879780) (lf 66524816023607) (lf 66524816023607)) (node (lf 136905372803301) (lf 111056849027092) (lf 136905372803301) (lf 136905372803301)) (lf 3440975)) (node (node (lf 29139004497941) (lf 119860189937736) (lf 29139004497941) (lf 29139004497941)) (node (lf 1876173) (lf 122608834723910) (lf 1876173) (lf 1876173)) (node (lf 13724936101522781798452) (lf 7248429092) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 3219847)) (node (node (lf 270359) (lf 8265042170506912530496) (lf 270359) (lf 270359)) (node (lf 123709085573265) (lf 801715503818375176) (lf 123709085573265) (lf 123709085573265)) (node (lf 1056879) (lf 114362497728582) (lf 1056879) (lf 1056879)) (lf 864793393975787578)) (node (node (lf 10994736881380117200906) (lf 105012487929864) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 778327) (lf 101160573141004) (lf 778327) (lf 778327)) (lf 3277077) (lf 8264925054926368129048)))) (node (node (node (node (lf 1138823) (lf 9298023787849274884120) (lf 1138823) (lf 1138823)) (node (lf 63225878437907) (lf 108864469516300) (lf 63225878437907) (lf 63225878437907)) (node (lf 1925349) (lf 127550597431308) (lf 1925349) (lf 1925349)) (lf 3309861)) (node (node (lf 1140973579) (lf 13691633710) (lf 1140973579) (lf 1140973579)) (node (lf 11585104751532957909034) (lf 7248535588) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 7584211047) (lf 114360349671460) (lf 7584211047) (lf 7584211047)) (lf 3293533)) (node (node (lf 12282159239) (lf 138553095848026) (lf 12282159239) (lf 12282159239)) (node (lf 13490512009) (lf 13959528543) (lf 13490512009) (lf 13490512009)) (node (lf 66528440393833) (lf 909824986230177834) (lf 66528440393833) (lf 66528440393833)) (lf 927831143100301328)) (node (node (lf 6509830173) (lf 1008918480139583560) (lf 6509830173) (lf 6509830173)) (node (lf 12618104422856248672278) (lf 936857583271591944) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8658067553) (lf 13959594092) (lf 8658067553) (lf 8658067553)) (lf 8264843985735028801552))) (node (node (node (lf 4764803079) (lf 9298167903037351002136) (lf 4764803079) (lf 4764803079)) (node (lf 64324987412501) (lf 12818087956) (lf 64324987412501) (lf 64324987412501)) (node (lf 1908965) (lf 114360349671444) (lf 1908965) (lf 1908965)) (lf 3424567)) (node (node (lf 7600842263877932630150) (lf 102266795671606) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1581213) (lf 1044940128051331110) (lf 1581213) (lf 1581213)) (node (lf 13577380161132323242088) (lf 114361155076132) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3211625)) (node (node (lf 12416393367) (lf 7379517383576880857140) (lf 12416393367) (lf 12416393367)) (node (lf 12175328519692063694914) (lf 127558314950748) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16712016057) (lf 13959594026) (lf 16712016057) (lf 16712016057)) (lf 12215148598)) (node (node (lf 1335331) (lf 9298140911126400680014) (lf 1335331) (lf 1335331)) (node (lf 1646745) (lf 111055640625164) (lf 1646745) (lf 1646745)) (lf 17248821441) (lf 7379535378184181071888))) (node (node (node (lf 13745036271623) (lf 7379508363183486566428) (lf 13745036271623) (lf 13745036271623)) (node (lf 100617327796375) (lf 6376095764) (lf 100617327796375) (lf 100617327796375)) (node (lf 16577781927) (lf 97864319909908) (lf 16577781927) (lf 16577781927)) (lf 3162439)) (node (node (lf 3422724115) (lf 109964048269376) (lf 3422724115) (lf 3422724115)) (node (lf 1441187619047669792) (lf 1004413779926663224) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 7852679219) (lf 111056177938468) (lf 7852679219) (lf 7852679219)) (lf 3178869)) (node (node (lf 12550627475) (lf 7379562420672666271798) (lf 12550627475) (lf 12550627475)) (node (lf 12322920488879339913230) (lf 74774575415304) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16846119099) (lf 114361558073400) (lf 16846119099) (lf 16846119099)) (lf 15033172035)) (node (node (lf 10847144912192639614982) (lf 122604673400840) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1126021967331803290) (lf 7248052236) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3178765) (lf 102264782405656))) (node (node (node (lf 1812045835) (lf 1008918477186793500) (lf 1812045835) (lf 1812045835)) (node (lf 66524279119897) (lf 122607492284452) (lf 66524279119897) (lf 66524279119897)) (node (lf 1117024664621465800) (lf 13959397396) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3162451)) (node (node (lf 10182728842672787832836) (lf 138551887888456) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 47834058006599) (lf 108864469893190) (lf 47834058006599) (lf 47834058006599)) (node (lf 8121147479) (lf 7785381924) (lf 8121147479) (lf 8121147479)) (lf 3539325)) (node (node (lf 1319063) (lf 981896881838440512) (lf 1319063) (lf 1319063)) (node (lf 132506252353741) (lf 74772964999176) (lf 132506252353741) (lf 132506252353741)) (node (lf 2105595) (lf 111057922834506) (lf 2105595) (lf 2105595)) (lf 1080969474624847936)) (node (node (lf 61026049777679) (lf 122604674056200) (lf 61026049777679) (lf 61026049777679)) (node (lf 1827031) (lf 101162854842380) (lf 1827031) (lf 1827031)) (lf 3408153) (lf 918833290231054360))))) (node (node (node (node (node (lf 90117) (lf 8855256894083166552088) (lf 90117) (lf 90117)) (node (lf 1581231) (lf 122604674252808) (lf 1581231) (lf 1581231)) (node (lf 1585337444088922144) (lf 13959397388) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3490077)) (node (node (lf 5033517067) (lf 8265105201110486532124) (lf 5033517067) (lf 5033517067)) (node (lf 106115288719513) (lf 111063492804644) (lf 106115288719513) (lf 106115288719513)) (node (lf 7181262891) (lf 127550328815636) (lf 7181262891) (lf 7181262891)) (lf 3342675)) (node (node (lf 1237015) (lf 16644669560) (lf 1237015) (lf 1237015)) (node (lf 963883583378350214) (lf 111057050501194) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 7986667575) (lf 91267250077734) (lf 7986667575) (lf 7986667575)) (lf 3506559)) (node (node (lf 1269903) (lf 8265105220901695832128) (lf 1269903) (lf 1269903)) (node (lf 8855446076609906966728) (lf 828737101985300488) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 2056439) (lf 1044946172009840714) (lf 2056439) (lf 2056439)) (lf 1080981569252753494))) (node (node (node (lf 729663413244969092) (lf 1008918476918358040) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 102816619585683) (lf 14965948428) (lf 102816619585683) (lf 102816619585683)) (node (lf 1892515) (lf 101158828146708) (lf 1892515) (lf 1892515)) (lf 3326247)) (node (node (lf 5301723147) (lf 100067638165556) (lf 5301723147) (lf 5301723147)) (node (lf 138001260109979) (lf 105014500868134) (lf 138001260109979) (lf 138001260109979)) (node (lf 7449731119) (lf 101158828195876) (lf 7449731119) (lf 7449731119)) (lf 3473761)) (node (node (lf 31337759301641) (lf 138554572243056) (lf 31337759301641) (lf 31337759301641)) (node (lf 14027399305) (lf 14966030418) (lf 14027399305) (lf 14027399305)) (node (lf 113643749955258445950943288) (lf 101162854842410) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 1080953530968047640)) (node (node (lf 6509830161) (lf 1008919579919646798) (lf 6509830161) (lf 6509830161)) (node (lf 1843415) (lf 1044949471886901256) (lf 1843415) (lf 1843415)) (node (lf 8657969249) (lf 7785513042) (lf 8657969249) (lf 8657969249)) (lf 102264245534736))) (node (node (node (lf 9597689991) (lf 105563585773596) (lf 9597689991) (lf 9597689991)) (node (lf 12416622771) (lf 122607492284436) (lf 12416622771) (lf 12416622771)) (node (lf 7047274535) (lf 101158828195860) (lf 7047274535) (lf 7047274535)) (lf 3473723)) (node (node (lf 1224996691971784712) (lf 131953610063926) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1135012671697354908) (lf 122606687518758) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 132507192074449) (lf 891813885987192868) (lf 132507192074449) (lf 132507192074449)) (lf 3244397)) (node (node (lf 1946378259) (lf 9298023803242437673012) (lf 1946378259) (lf 1946378259)) (node (lf 120410282221707) (lf 127558314983528) (lf 120410282221707) (lf 120410282221707)) (node (lf 8389615707) (lf 936857586090164274) (lf 8389615707) (lf 8389615707)) (lf 13422362659)) (node (node (lf 1368227) (lf 9298239994716249522262) (lf 1368227) (lf 1368227)) (node (lf 1117015867253129368) (lf 7247921164) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 3227907) (lf 85772107743256))) (node (node (node (lf 9740205143286557491204) (lf 7084369465202851627036) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 9076653869361651826838) (lf 7248535572) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66528037642341) (lf 1044936275599491092) (lf 66528037642341) (lf 66528037642341)) (lf 3162443)) (node (node (lf 12013723795) (lf 123158187999296) (lf 12013723795) (lf 12013723795)) (node (lf 2105537) (lf 105015709237304) (lf 2105537) (lf 2105537)) (node (lf 68727329415221) (lf 13959315492) (lf 68727329415221) (lf 68727329415221)) (lf 3252619)) (node (node (lf 1286173) (lf 7896107283534492270646) (lf 1286173) (lf 1286173)) (node (lf 8781650092016033906830) (lf 828737101985120264) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 70926889558125) (lf 1044936275599704120) (lf 70926889558125) (lf 70926889558125)) (lf 16912449571)) (node (node (lf 1035923583015338118) (lf 105012487602184) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1567320846489067610) (lf 101158828195852) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 3162383) (lf 117657945423896)))) (node (node (node (node (lf 155659) (lf 918839887300919320) (lf 155659) (lf 155659)) (node (lf 1974465) (lf 12818087948) (lf 1974465) (lf 1974465)) (node (lf 876645) (lf 6174687244) (lf 876645) (lf 876645)) (lf 3440927)) (node (node (lf 15944059559947) (lf 9150593952646429409308) (lf 15944059559947) (lf 15944059559947)) (node (lf 136901614280857) (lf 12818464804) (lf 136901614280857) (lf 136901614280857)) (node (lf 68727060930661) (lf 127550597431316) (lf 68727060930661) (lf 68727060930661)) (lf 3490135)) (node (node (lf 5838675991) (lf 136353267253326) (lf 5838675991) (lf 5838675991)) (node (lf 1646665) (lf 111063493148746) (lf 1646665) (lf 1646665)) (node (lf 16577880279) (lf 828753598686363686) (lf 16577880279) (lf 16577880279)) (lf 131952334995523)) (node (node (lf 1564823) (lf 8855446067257749012544) (lf 1564823) (lf 1564823)) (node (lf 8855446076609772716176) (lf 74774575661064) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2023663) (lf 13959528530) (lf 2023663) (lf 2023663)) (lf 5756068777307456864272))) (node (node (node (lf 1409392645) (lf 8265105198911463276568) (lf 1409392645) (lf 1409392645)) (node (lf 8929061900174174208146) (lf 127556167467020) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1089999768121016482) (lf 5503221780) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3326251)) (node (node (lf 9731956875) (lf 113261777895476) (lf 9731956875) (lf 9731956875)) (node (lf 1532085) (lf 1004413778718703654) (lf 1532085) (lf 1532085)) (node (lf 16175194287) (lf 6174359588) (lf 16175194287) (lf 16175194287)) (lf 3162467)) (node (node (lf 84626873552489231146975240) (lf 918839888777314350) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 15638077641) (lf 12818677842) (lf 15638077641) (lf 15638077641)) (node (lf 13872528070710125199416) (lf 111056849027114) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 810737553593761820)) (node (node (lf 15100813469) (lf 1008926176989413466) (lf 15100813469) (lf 15100813469)) (node (lf 15101255881) (lf 74774039199752) (lf 15101255881) (lf 15101255881)) (node (lf 17249050865) (lf 127551134335080) (lf 17249050865) (lf 17249050865)) (lf 117657408552976))) (node (node (node (lf 11208351879) (lf 117658213859356) (lf 11208351879) (lf 11208351879)) (node (lf 65424633258023) (lf 111063492804628) (lf 65424633258023) (lf 65424633258023)) (node (lf 16040927463) (lf 7248101396) (lf 16040927463) (lf 16040927463)) (lf 3375425)) (node (node (lf 10805715081) (lf 109963645616186) (lf 10805715081) (lf 10805715081)) (node (lf 516151) (lf 14966030378) (lf 516151) (lf 516151)) (node (lf 17248952553) (lf 101161244229668) (lf 17248952553) (lf 17248952553)) (lf 3285391)) (node (node (lf 3959644179) (lf 927853685504589876) (lf 3959644179) (lf 3959644179)) (node (lf 1053955576194228362) (lf 7785513055) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 8255135803) (lf 1044932977870307378) (lf 8255135803) (lf 8255135803)) (lf 1671331)) (node (node (lf 1315106069256880132) (lf 9298276029010826690656) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 51133398212635) (lf 101158828146700) (lf 51133398212635) (lf 51133398212635)) (lf 3318163) (lf 8043483061248158040088))) (node (node (node (lf 110511187435657) (lf 8265006121918684200988) (lf 110511187435657) (lf 110511187435657)) (node (lf 31339772813337) (lf 7785406484) (lf 31339772813337) (lf 31339772813337)) (node (lf 13282160193960349040712) (lf 108858899480596) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3293515)) (node (node (lf 29138736029715) (lf 13691846728) (lf 29138736029715) (lf 29138736029715)) (node (lf 1679561) (lf 909835989198389318) (lf 1679561) (lf 1679561)) (node (lf 13724936103172250681444) (lf 13959594020) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3506553)) (node (node (lf 10478164982626875818004) (lf 8043681238323460374586) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 114912858316945) (lf 1044909887320129544) (lf 114912858316945) (lf 114912858316945)) (node (lf 14020102025499227553884) (lf 101162855137336) (lf 14020102025499227553884) (lf 14020102025499227553884)) (lf 981883685752750132)) (node (node (lf 58827831894059) (lf 1004413776705437704) (lf 58827831894059) (lf 58827831894059)) (node (lf 1826911) (lf 97864319909900) (lf 1826911) (lf 1826911)) (lf 3490065) (lf 136349643374616)))) (node (node (node (node (lf 1138821) (lf 8265006119719660945432) (lf 1138821) (lf 1138821)) (node (lf 32439284441139) (lf 122606686879756) (lf 32439284441139) (lf 32439284441139)) (node (lf 942187) (lf 127550328897548) (lf 942187) (lf 942187)) (lf 3195173)) (node (node (lf 1206980094371930122) (lf 102266258800686) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 1116998273120780440) (lf 14966030372) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1639378441600868458) (lf 828753594659684388) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3490139)) (node (node (lf 12282175639) (lf 123159932829786) (lf 12282175639) (lf 12282175639)) (node (lf 14027399367) (lf 14966980700) (lf 14027399367) (lf 14027399367)) (node (lf 16577650871) (lf 91266713616422) (lf 16577650871) (lf 16577650871)) (lf 837759150552727568)) (node (node (lf 2214830105) (lf 927853686846767176) (lf 2214830105) (lf 2214830105)) (node (lf 12470512451469747699730) (lf 8560117987306438590472) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 9445859000902036996286) (lf 13959594076) (lf 9445859000902036996286) (lf 9445859000902036996286)) (lf 85771570872336))) (node (node (node (lf 1105927) (lf 8855419023669752184856) (lf 1105927) (lf 1105927)) (node (lf 64325255864371) (lf 12818743308) (lf 64325255864371) (lf 64325255864371)) (node (lf 7852630117) (lf 7784923156) (lf 7852630117) (lf 7852630117)) (lf 3506479)) (node (node (lf 13892706443) (lf 131953475846196) (lf 13892706443) (lf 13892706443)) (node (lf 2072763) (lf 122606687240230) (lf 2072763) (lf 2072763)) (node (lf 1974385) (lf 828760191729549348) (lf 1974385) (lf 1974385)) (lf 3309923)) (node (node (lf 10330428900450345598984) (lf 8265042160611307880494) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1663051) (lf 7785406546) (lf 1663051) (lf 1663051)) (node (lf 17249018089) (lf 13959397418) (lf 17249018089) (lf 17249018089)) (lf 12080021539)) (node (node (lf 15100813457) (lf 1117015866581385312) (lf 15100813457) (lf 15100813457)) (node (lf 2040033) (lf 2416082956) (lf 2040033) (lf 2040033)) (lf 17249018049) (lf 138548129792016))) (node (node (node (lf 13356032135) (lf 136349911810076) (lf 13356032135) (lf 13356032135)) (node (lf 101717107957927) (lf 12818464788) (lf 101717107957927) (lf 101717107957927)) (node (lf 16040911047) (lf 114361155076116) (lf 16040911047) (lf 16040911047)) (lf 3506497)) (node (node (lf 1204243) (lf 123157785346106) (lf 1204243) (lf 1204243)) (node (lf 1564855) (lf 114362028539954) (lf 1564855) (lf 1564855)) (node (lf 1990771) (lf 114362497417252) (lf 1990771) (lf 1990771)) (lf 3482023)) (node (node (lf 10537361547) (lf 1080976072835465268) (lf 10537361547) (lf 10537361547)) (node (lf 13960323274) (lf 114358336192520) (lf 13960323274) (lf 13960323274)) (node (lf 16980598971) (lf 8560181064089500958776) (lf 16980598971) (lf 16980598971)) (lf 14631067738)) (node (node (lf 10846928735012479320070) (lf 13960208479) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 137453853434058) (lf 5503221772) (lf 137453853434058) (lf 137453853434058)) (lf 3227913) (lf 95667712540696))) (node (node (node (lf 900803498022609030) (lf 8265042150715703230492) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 66524279136281) (lf 12818137124) (lf 66524279136281) (lf 66524279136281)) (node (lf 9150666052579048063176) (lf 111057922768916) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3457359)) (node (node (lf 29138736029701) (lf 123158724870216) (lf 29138736029701) (lf 29138736029701)) (node (lf 1679493) (lf 108864469696582) (lf 1679493) (lf 1679493)) (node (lf 13724936103172250566708) (lf 7785300004) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 3391869)) (node (node (lf 188431) (lf 9298059838636526469184) (lf 188431) (lf 188431)) (node (lf 123709085556937) (lf 828737101985251336) (lf 123709085556937) (lf 123709085556937)) (node (lf 974959) (lf 114362497794118) (lf 974959) (lf 974959)) (lf 1080966176089964602)) (node (node (lf 1433647) (lf 74773166702600) (lf 1433647) (lf 1433647)) (node (lf 778319) (lf 101161244229644) (lf 778319) (lf 778319)) (lf 3293461) (lf 6715425574329711493144)))) (node (node (node (node (lf 1204359) (lf 7600959361861928157208) (lf 1204359) (lf 1204359)) (node (lf 92487031301390908245950482) (lf 122608834625548) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1990885) (lf 127551134302220) (lf 1990885) (lf 1990885)) (lf 3326245)) (node (node (lf 1140973575) (lf 113261375242286) (lf 1140973575) (lf 1140973575)) (node (lf 11585104751532957909018) (lf 14966161444) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7584211023) (lf 91265639432228) (lf 7584211023) (lf 7584211023)) (lf 3318163)) (node (node (lf 14429905047) (lf 131956428636256) (lf 14429905047) (lf 14429905047)) (node (lf 15638012103) (lf 13959594047) (lf 15638012103) (lf 15638012103)) (node (lf 66528440295481) (lf 97864319909930) (lf 66528440295481) (lf 66528440295481)) (lf 981874338628845584)) (node (node (lf 2214797329) (lf 8265069196502723313736) (lf 2214797329) (lf 2214797329)) (node (lf 12618104422856248573974) (lf 909801897023062024) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8658067521) (lf 127550328897618) (lf 8658067521) (lf 8658067521)) (lf 8855139796094808195088))) (node (node (node (lf 2617368583) (lf 9298239960631389061144) (lf 2617368583) (lf 2617368583)) (node (lf 31339638464533) (lf 14965571604) (lf 31339638464533) (lf 31339638464533)) (node (lf 1892455) (lf 1044926379994693652) (lf 1892455) (lf 1892455)) (lf 3506487)) (node (node (lf 1187857) (lf 105565330604086) (lf 1187857) (lf 1187857)) (node (lf 2072769) (lf 1044957720237375526) (lf 2072769) (lf 2072769)) (node (lf 1657386792662171752) (lf 97862709297188) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3309929)) (node (node (lf 10805780617) (lf 9150404814656219037748) (lf 10805780617) (lf 10805780617)) (node (lf 12175256455500754599946) (lf 7248535644) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1153058410315186360) (lf 6174687274) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 12483584058)) (node (node (lf 303139) (lf 9298167932724164952142) (lf 303139) (lf 303139)) (node (lf 2039961) (lf 13958807564) (lf 2039961) (lf 2039961)) (lf 3162371) (lf 8265006115321614434320))) (node (node (node (lf 13745036271621) (lf 918833290499489820) (lf 13745036271621) (lf 13745036271621)) (node (lf 135801968418983) (lf 14966030356) (lf 135801968418983) (lf 135801968418983)) (node (lf 15503777959) (lf 891813885987192852) (lf 15503777959) (lf 15503777959)) (lf 3260743)) (node (node (lf 5570207763) (lf 13691781184) (lf 5570207763) (lf 5570207763)) (node (lf 1441222253865320504) (lf 114362028589112) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 7986896947) (lf 111056849027108) (lf 7986896947) (lf 7986896947)) (lf 3195253)) (node (node (lf 14698111123) (lf 7896071254737473241142) (lf 14698111123) (lf 14698111123)) (node (lf 114912858300615) (lf 74769206771720) (lf 114912858300615) (lf 114912858300615)) (node (lf 9298289549712696230074) (lf 1044949475108126776) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 16107044899)) (node (node (lf 100617059360903) (lf 105012487421960) (lf 100617059360903) (lf 100617059360903)) (node (lf 68725987057755) (lf 7784923148) (lf 68725987057755) (lf 68725987057755)) (lf 3244301) (lf 105563317338136))) (node (node (node (lf 2885787659) (lf 1117004868243882012) (lf 2885787659) (lf 2885787659)) (node (lf 66524816023577) (lf 105015708942372) (lf 66524816023577) (lf 66524816023577)) (node (lf 1117024664621449416) (lf 127557308317716) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3195219)) (node (node (lf 10182836931263069331474) (lf 13826097230) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 98531217785703672605851654) (lf 122608835002438) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121147447) (lf 127550597431332) (lf 8121147447) (lf 8121147447)) (lf 3359103)) (node (node (lf 1319055) (lf 1008918479602712640) (lf 1319055) (lf 1319055)) (node (lf 123709085556881) (lf 1044909887320260616) (lf 123709085556881) (lf 123709085556881)) (node (lf 2105591) (lf 111058459705418) (lf 2105591) (lf 2105591)) (lf 1135012670153392192)) (node (node (lf 11142328850567594852366) (lf 1044940126038065160) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1827023) (lf 111056177938444) (lf 1827023) (lf 1827023)) (lf 3424537) (lf 9150395792063801491480))))) (node (node (node (node (node (lf 155653) (lf 9150404799263056248856) (lf 155653) (lf 155653)) (node (lf 1433745) (lf 12817956876) (lf 1433745) (lf 1433745)) (node (lf 15101206689) (lf 127557308317708) (lf 15101206689) (lf 15101206689)) (lf 3522845)) (node (node (lf 13624270987) (lf 9298122869240100470812) (lf 13624270987) (lf 13624270987)) (node (lf 136902151184567) (lf 122609103093796) (lf 136902151184567) (lf 136902151184567)) (node (lf 16846250187) (lf 7248429076) (lf 16846250187) (lf 16846250187)) (lf 3359063)) (node (node (lf 1677910035) (lf 16913105020) (lf 1677910035) (lf 1677910035)) (node (lf 1035941177416278150) (lf 122609103241290) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16712130803) (lf 7453313359374526644262) (lf 16712130803) (lf 16712130803)) (lf 3539327)) (node (node (lf 1564827) (lf 8855401031261475225664) (lf 1564827) (lf 1564827)) (node (lf 8265082710607389065360) (lf 909801896485928968) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2056431) (lf 111058459918410) (lf 2056431) (lf 2056431)) (lf 1080987066810892384))) (node (node (node (lf 872488965) (lf 1135019266484961304) (lf 872488965) (lf 872488965)) (node (lf 6863008549520194945170) (lf 6174531596) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1990891) (lf 108856349065236) (lf 1990891) (lf 1990891)) (lf 3162411)) (node (node (lf 5301723143) (lf 105565196386356) (lf 5301723143) (lf 5301723143)) (node (lf 1126004372998078618) (lf 860288695038050342) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16175194347) (lf 111055640805412) (lf 16175194347) (lf 16175194347)) (lf 3490145)) (node (node (lf 18143619751945) (lf 138555109113976) (lf 18143619751945) (lf 18143619751945)) (node (lf 1908937) (lf 127556167467090) (lf 1908937) (lf 1908937)) (node (lf 13872528070710259515448) (lf 909835981346619434) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 10469269532)) (node (node (lf 6510092321) (lf 981902380201885782) (lf 6510092321) (lf 6510092321)) (node (lf 1761481) (lf 114358336978952) (lf 1761481) (lf 1761481)) (node (lf 8657969217) (lf 127550597431388) (lf 8657969217) (lf 8657969217)) (lf 105562780467216))) (node (node (node (lf 10134560903) (lf 109961632350236) (lf 10134560903) (lf 10134560903)) (node (lf 12349513906) (lf 105015708942356) (lf 12349513906) (lf 12349513906)) (node (lf 7986798663) (lf 111055640805396) (lf 7986798663) (lf 7986798663)) (lf 3506491)) (node (node (lf 1224996691971768328) (lf 136351656640566) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1564735) (lf 13960208426) (lf 1564735) (lf 1564735)) (node (lf 16175194345) (lf 909828284765110308) (lf 16175194345) (lf 16175194345)) (lf 3260781)) (node (node (lf 1946378251) (lf 918844287226544180) (lf 1946378251) (lf 1946378251)) (node (lf 129207314800843) (lf 127556167565416) (lf 129207314800843) (lf 129207314800843)) (node (lf 8389615675) (lf 891810590539431986) (lf 8389615675) (lf 8389615675)) (lf 13423108168)) (node (node (lf 1466531) (lf 9150593986731289870426) (lf 1466531) (lf 1466531)) (node (lf 1794139) (lf 7784792076) (lf 1794139) (lf 1794139)) (lf 3260675) (lf 6641530511643681980440))) (node (node (node (lf 9740205143287027277828) (lf 9150404801462079504412) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 9076653868811560468630) (lf 14966161428) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66528037642313) (lf 101162317971476) (lf 66528037642313) (lf 66528037642313)) (lf 3195211)) (node (node (lf 12013756563) (lf 131954281152576) (lf 12013756563) (lf 12013756563)) (node (lf 581699) (lf 122607895412792) (lf 581699) (lf 581699)) (node (lf 68727597867109) (lf 13959397412) (lf 68727597867109) (lf 68727597867109)) (lf 3375481)) (node (node (lf 15944730714125) (lf 1008918478931623990) (lf 15944730714125) (lf 15944730714125)) (node (lf 114912858317001) (lf 891787497707831304) (lf 114912858317001) (lf 114912858317001)) (node (lf 68727329366109) (lf 101162318184504) (lf 68727329366109) (lf 68727329366109)) (lf 16912769148)) (node (node (lf 1035927981061849222) (lf 122604673646600) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1567305453124927516) (lf 111055640805388) (lf 1567305453124927516) (lf 1567305453124927516)) (lf 3375377) (lf 119856968712216)))) (node (node (node (node (lf 286739) (lf 7600923333064909127704) (lf 286739) (lf 286739)) (node (lf 1974417) (lf 6375637004) (lf 1974417) (lf 1974417)) (node (lf 942181) (lf 127550328815628) (lf 942181) (lf 942181)) (lf 3490079)) (node (node (lf 15944059559941) (lf 9298275991627431346204) (lf 15944059559941) (lf 15944059559941)) (node (lf 864792845495992472) (lf 14965948452) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 13429788193594314408036) (lf 127551134302228) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3539287)) (node (node (lf 5838921751) (lf 123159664394326) (lf 5838921751) (lf 5838921751)) (node (lf 57729259986953) (lf 13959397439) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577880247) (lf 936857585284857894) (lf 16577880247) (lf 16577880247)) (lf 734172510832263184)) (node (node (lf 1826967) (lf 9298167925027583557696) (lf 1826967) (lf 1826967)) (node (lf 63227757748243) (lf 801715508247674888) (lf 63227757748243) (lf 63227757748243)) (node (lf 2023647) (lf 13959594066) (lf 2023647) (lf 2023647)) (lf 83572547584016))) (node (node (node (lf 2483134469) (lf 8855401009271242670104) (lf 2483134469) (lf 2483134469)) (node (lf 8929061901273685835922) (lf 127558314950668) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7315726437) (lf 6174310420) (lf 7315726437) (lf 7315726437)) (lf 3359023)) (node (node (lf 9731956871) (lf 117659824472116) (lf 9731956871) (lf 9731956871)) (node (lf 12550840477) (lf 122609506500646) (lf 12550840477) (lf 12550840477)) (node (lf 16040943823) (lf 127550328487972) (lf 16040943823) (lf 16040943823)) (lf 3195235)) (node (node (lf 10330320810210796666888) (lf 7600923345159537033262) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 14027399305) (lf 7248535634) (lf 14027399305) (lf 14027399305)) (node (lf 16712130793) (lf 1044946171204288554) (lf 16712130793) (lf 16712130793)) (lf 927831143905607708)) (node (node (lf 10805780625) (lf 1117012568046501978) (lf 10805780625) (lf 10805780625)) (node (lf 16711950551) (lf 74774576070664) (lf 16711950551) (lf 16711950551)) (lf 17249050849) (lf 123154966773776))) (node (node (node (lf 13355835527) (lf 119857237147676) (lf 13355835527) (lf 13355835527)) (node (lf 65424633159703) (lf 122609103093780) (lf 65424633159703) (lf 65424633159703)) (node (lf 16577798375) (lf 7784972308) (lf 16577798375) (lf 16577798375)) (lf 3408193)) (node (node (lf 14026940553) (lf 13691732026) (lf 14026940553) (lf 14026940553)) (node (lf 516143) (lf 127556167467050) (lf 516143) (lf 516143)) (node (lf 16175145169) (lf 1044936275599491108) (lf 16175145169) (lf 16175145169)) (lf 3375473)) (node (node (lf 6107389979) (lf 963882482523619380) (lf 6107389979) (lf 6107389979)) (node (lf 1053962173263995018) (lf 14966227052) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 16980599027) (lf 97864320385074) (lf 16980599027) (lf 16980599027)) (lf 1671235)) (node (node (lf 10773348927598900822020) (lf 9298276037806919712880) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 104576584825608357357961242) (lf 108856349065228) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3350935) (lf 8264843990133075312664))) (node (node (node (lf 7379382255801213173892) (lf 9150449837458353291292) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 66524279136309) (lf 14966226964) (lf 66524279136309) (lf 66524279136309)) (node (lf 13282196222757368004680) (lf 108859436351508) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3342667)) (node (node (lf 29139004465171) (lf 113263120072776) (lf 29139004465171) (lf 29139004465171)) (node (lf 1876169) (lf 122609506762822) (lf 1876169) (lf 1876169)) (node (lf 13724936103172250681396) (lf 6174687268) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 3539321)) (node (node (lf 10478164982626875817996) (lf 8265105217603160948794) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 123709085573321) (lf 74774038609928) (lf 123709085573321) (lf 123709085573321)) (node (lf 17181942010) (lf 101162855268408) (lf 17181942010) (lf 17181942010)) (lf 1080962877555081268)) (node (node (lf 10994736881380318601250) (lf 114362028195848) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 794719) (lf 891813885987192844) (lf 794719) (lf 794719)) (lf 3522833) (lf 138548666662936)))) (node (node (node (node (lf 1204357) (lf 8855301930079440338968) (lf 1204357) (lf 1204357)) (node (lf 32439150206995) (lf 105015708942348) (lf 32439150206995) (lf 32439150206995)) (node (lf 106994141370981130044981282) (lf 7248510988) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3227941)) (node (node (lf 1206980094170578948) (lf 105564793733166) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1116998273120764056) (lf 127556167467044) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 1639378441399517284) (lf 891803990382395428) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3244381)) (node (node (lf 12282159251) (lf 131956025983066) (lf 12282159251) (lf 12282159251)) (node (lf 1646791) (lf 127558315802728) (lf 1646791) (lf 1646791)) (node (lf 9150697582724241866934) (lf 1044926380800540710) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 864780748316999696)) (node (node (lf 2214830097) (lf 963882483865796680) (lf 2214830097) (lf 2214830097)) (node (lf 12470512453668770955282) (lf 828737105475076104) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8658067577) (lf 127557308350568) (lf 8658067577) (lf 8658067577)) (lf 6641530507245635469328))) (node (node (node (lf 1543577607) (lf 9298140881439586730008) (lf 1543577607) (lf 1543577607)) (node (lf 29140480991253) (lf 7785406476) (lf 29140480991253) (lf 29140480991253)) (node (lf 7315693605) (lf 91262283989012) (lf 7315693605) (lf 7315693605)) (lf 3162419)) (node (node (lf 13892706439) (lf 136351522422836) (lf 13892706439) (lf 13892706439)) (node (lf 1581237) (lf 105014501277734) (lf 1581237) (lf 1581237)) (node (lf 62129856946281) (lf 891810587452260388) (lf 62129856946281) (lf 62129856946281)) (lf 3342691)) (node (node (lf 10330428900450345582600) (lf 6863008549512073887796) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 58829979639883) (lf 14966227026) (lf 58829979639883) (lf 58829979639883)) (node (lf 141303956185273) (lf 127557308317738) (lf 141303956185273) (lf 141303956185273)) (lf 12080930868)) (node (node (lf 15101075617) (lf 1135030265090900064) (lf 15101075617) (lf 15101075617)) (node (lf 1843353) (lf 91262015406092) (lf 1843353) (lf 1843353)) (lf 17248952545) (lf 7379508356586416799760))) (node (node (node (lf 7305658333200028598407) (lf 138548935098396) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101717107957911) (lf 14965948436) (lf 101717107957911) (lf 101717107957911)) (node (lf 16040911015) (lf 1044932977064558612) (lf 16040911015) (lf 16040911015)) (lf 3522881)) (node (node (lf 1543675923) (lf 131953878499386) (lf 1543675923) (lf 1543675923)) (node (lf 1564847) (lf 122607492825138) (lf 1564847) (lf 1564847)) (node (lf 7986913395) (lf 108857825738788) (lf 7986913395) (lf 7986913395)) (lf 3506545)) (node (node (lf 12550643867) (lf 1135019268364009524) (lf 12550643867) (lf 12550643867)) (node (lf 1695823) (lf 74772293713928) (lf 1695823) (lf 1695823)) (node (lf 16846315739) (lf 909828285973217336) (lf 16846315739) (lf 16846315739)) (lf 15033172003)) (node (node (lf 10847144912193109418018) (lf 14966030399) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 122060489179290) (lf 6174310412) (lf 122060489179290) (lf 122060489179290)) (lf 3293449) (lf 98966247473176))) (node (node (node (lf 900803498022609028) (lf 9298059818845317169180) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 35737953542169) (lf 14965620772) (lf 35737953542169) (lf 35737953542169)) (node (lf 1080992019110461640) (lf 111058459639828) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3490127)) (node (node (lf 29139004465157) (lf 131954818023496) (lf 29139004465157) (lf 29139004465157)) (node (lf 125358017413252) (lf 122608834805830) (lf 125358017413252) (lf 125358017413252)) (node (lf 2023543) (lf 127550328897572) (lf 2023543) (lf 2023543)) (lf 3416479)) (node (node (lf 86441664369572614215221262) (lf 927853686309896256) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 132505178579145) (lf 909801896485879816) (lf 132505178579145) (lf 132505178579145)) (node (lf 974943) (lf 108859436531782) (lf 974943) (lf 974943)) (lf 927847087293972544)) (node (node (lf 25841409253391) (lf 122604673974280) (lf 25841409253391) (lf 25841409253391)) (node (lf 1843423) (lf 1044936275599491084) (lf 1843423) (lf 1843423)) (lf 3326229) (lf 7084360455804573614104)))) (node (node (node (node (lf 1335431) (lf 8265042148516679974936) (lf 1335431) (lf 1335431)) (node (lf 102816619602099) (lf 13960208396) (lf 102816619602099) (lf 102816619602099)) (node (lf 1876131) (lf 7785512972) (lf 1876131) (lf 1876131)) (lf 3162407)) (node (node (lf 3154255887) (lf 123156980039726) (lf 3154255887) (lf 3154255887)) (node (lf 11585104751532957843482) (lf 12818743332) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7584210991) (lf 91266713174052) (lf 7584210991) (lf 7584210991)) (lf 3375457)) (node (node (lf 7896026202252887867526) (lf 136354475212896) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 13490512009) (lf 13960208500) (lf 13490512009) (lf 13490512009)) (node (lf 70926621122665) (lf 909828284765110314) (lf 70926621122665) (lf 70926621122665)) (lf 1080953530431176720)) (node (node (lf 4362346521) (lf 8265123239698251857992) (lf 4362346521) (lf 4362346521)) (node (lf 16577650887) (lf 909801897694150664) (lf 16577650887) (lf 16577650887)) (node (lf 8658034801) (lf 7248511058) (lf 8658034801) (lf 8658034801)) (lf 95667175669776))) (node (node (node (lf 4764852231) (lf 95667980976156) (lf 4764852231) (lf 4764852231)) (node (lf 64325255864357) (lf 105014500835348) (lf 64325255864357) (lf 64325255864357)) (node (lf 7449944167) (lf 91266713174036) (lf 7449944167) (lf 7449944167)) (lf 3277113)) (node (node (lf 9346855575561) (lf 109963377180726) (lf 9346855575561) (lf 9346855575561)) (node (lf 1482909) (lf 105014501408806) (lf 1482909) (lf 1482909)) (node (lf 1657395039200723052) (lf 1044932977064558628) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3342697)) (node (node (lf 12416458905) (lf 7379562419573154644020) (lf 12416458905) (lf 12416458905)) (node (lf 12175328513094792527882) (lf 12818743388) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2056315) (lf 7248511018) (lf 2056315) (lf 2056315)) (lf 12885426211)) (node (node (lf 319523) (lf 8265123247394833252438) (lf 319523) (lf 319523)) (node (lf 16711950537) (lf 5503090700) (lf 16711950537) (lf 16711950537)) (lf 3187075) (lf 918844284810625040))) (node (node (node (lf 40133852274697) (lf 7896017197248293535772) (lf 40133852274697) (lf 40133852274697)) (node (lf 7010591510958326464662) (lf 127556167467028) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1908841) (lf 909828284765110292) (lf 1908841) (lf 1908841)) (lf 3293511)) (node (node (lf 5570224147) (lf 113262583201856) (lf 5570224147) (lf 5570224147)) (node (lf 11806492703664705568800) (lf 122609506648120) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16577880243) (lf 1044946171204288548) (lf 16577880243) (lf 16577880243)) (lf 3277173)) (node (node (lf 14698111115) (lf 8265006136212335362102) (lf 14698111115) (lf 14698111115)) (node (lf 8191291231262545068174) (lf 747672307484491784) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2072701) (lf 114361558204472) (lf 2072701) (lf 2072701)) (lf 16107462768)) (node (node (lf 127005875364007) (lf 105012487553032) (lf 127005875364007) (lf 127005875364007)) (node (lf 53332555816989) (lf 828753594659684364) (lf 53332555816989) (lf 53332555816989)) (lf 3260685) (lf 109961363914776))) (node (node (node (lf 5033271307) (lf 1135019266753396764) (lf 5033271307) (lf 5033271307)) (node (lf 11511308765289750364184) (lf 122607894986788) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1925227) (lf 13959528468) (lf 1925227) (lf 1925227)) (lf 3227987)) (node (node (lf 10182836929063844724740) (lf 14362968150) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 98531217821732469624815622) (lf 114362766843978) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986896983) (lf 127551134302244) (lf 7986896983) (lf 7986896983)) (lf 3383707)) (node (node (lf 1564833) (lf 1135019269169315904) (lf 1564833) (lf 1564833)) (node (lf 132505178579089) (lf 74774038741000) (lf 132505178579089) (lf 132505178579089)) (node (lf 2105583) (lf 1044946171204436042) (lf 2105583) (lf 2105583)) (lf 1080973872671359048)) (node (node (lf 11142328850567594819598) (lf 105012488142856) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1843297) (lf 111056849027084) (lf 1843297) (lf 1843297)) (lf 3490073) (lf 7084369463003828371480))))) (node (node (node (node (node (lf 286725) (lf 8264979098121896673304) (lf 286725) (lf 286725)) (node (lf 1974447) (lf 6375505932) (lf 1974447) (lf 1974447)) (node (lf 1153045214564843680) (lf 13959528460) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3359007)) (node (node (lf 13624369291) (lf 9150566931048665137180) (lf 13624369291) (lf 13624369291)) (node (lf 136901614297241) (lf 13960208420) (lf 136901614297241) (lf 136901614297241)) (node (lf 137454927306954) (lf 7248510996) (lf 137454927306954) (lf 137454927306954)) (lf 3408215)) (node (node (lf 1677910023) (lf 123159127523406) (lf 1677910023) (lf 1677910023)) (node (lf 1035945575462789254) (lf 1044957722653294666) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16712130791) (lf 828753596404662310) (lf 16712130791) (lf 16712130791)) (lf 1335363)) (node (node (lf 1826971) (lf 9298122889031309770816) (lf 1826971) (lf 1826971)) (node (lf 8855378520966094717072) (lf 114358336438280) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2056415) (lf 13959397458) (lf 2056415) (lf 2056415)) (lf 1117024659922944112))) (node (node (node (lf 1409359877) (lf 8265069170114444247064) (lf 1409359877) (lf 1409359877)) (node (lf 8929061901273753084066) (lf 12818546700) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1925283) (lf 111055640756244) (lf 1925283) (lf 1925283)) (lf 3195179)) (node (node (lf 5301985295) (lf 109963242962996) (lf 5301985295) (lf 5301985295)) (node (lf 12953542837) (lf 1004403883113906214) (lf 12953542837) (lf 12953542837)) (node (lf 16175194343) (lf 13958987812) (lf 16175194343) (lf 16175194343)) (lf 3514795)) (node (node (lf 31337759285257) (lf 6715425586424339398702) (lf 31337759285257) (lf 31337759285257)) (node (lf 1646729) (lf 127550328922194) (lf 1646729) (lf 1646729)) (node (lf 13872496543863466164280) (lf 114362765885482) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 10940022812)) (node (node (lf 10805813401) (lf 1008923977966157910) (lf 10805813401) (lf 10805813401)) (node (lf 2040023) (lf 114358337044488) (lf 2040023) (lf 2040023)) (node (lf 8657838145) (lf 127551134302300) (lf 8657838145) (lf 8657838145)) (lf 109960827043856))) (node (node (node (lf 11208302727) (lf 13691486236) (lf 11208302727) (lf 11208302727)) (node (lf 1499191) (lf 108864469516308) (lf 1499191) (lf 1499191)) (node (lf 7986798631) (lf 13958987796) (lf 7986798631) (lf 7986798631)) (lf 3522875)) (node (node (lf 9731956873) (lf 138550679928886) (lf 9731956873) (lf 9731956873)) (node (lf 532543) (lf 13959421994) (lf 532543) (lf 532543)) (node (lf 16175194321) (lf 114361557778468) (lf 16175194321) (lf 16175194321)) (lf 3309933)) (node (node (lf 3959660571) (lf 7600959377255090946100) (lf 3959660571) (lf 3959660571)) (node (lf 1053962173398221003) (lf 127558315049064) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 8255332443) (lf 114361155616818) (lf 8255332443) (lf 8255332443)) (lf 13422362691)) (node (node (lf 1315079680977813508) (lf 9298276025712291807322) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 51133398278219) (lf 2818867212) (lf 51133398278219) (lf 51133398278219)) (lf 3285391) (lf 6715317487938654404632))) (node (node (node (lf 84122371432583) (lf 7379562406379015110684) (lf 84122371432583) (lf 84122371432583)) (node (lf 1515577) (lf 7785144340) (lf 1515577) (lf 1515577)) (node (lf 108807751488355205487820872) (lf 101162854842388) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3244363)) (node (node (lf 97866870866067) (lf 136352327729216) (lf 97866870866067) (lf 97866870866067)) (node (lf 614467) (lf 105015709433912) (lf 614467) (lf 614467)) (node (lf 68727597867061) (lf 127557308317732) (lf 68727597867061) (lf 68727597867061)) (lf 3424633)) (node (node (lf 18143888187405) (lf 8265105215404137693238) (lf 18143888187405) (lf 18143888187405)) (node (lf 123709085573325) (lf 114358336258056) (lf 123709085573325) (lf 123709085573325)) (node (lf 114852675792889672658419804) (lf 1044936275599786040) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 16912449603)) (node (node (lf 8486322024707295297670) (lf 1004411577682149384) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1567320846287716380) (lf 13958987788) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 3440913) (lf 123155503644696)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7896071238244798824472) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 131954281660560) (lf 14965571596) (lf 131954281660560) (lf 131954281660560)) (node (lf 876647) (lf 7248429068) (lf 876647) (lf 876647)) (lf 3522847)) (node (node (lf 9887580933094851559428) (lf 98967723868206) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1116998273120780468) (lf 12818546724) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 13429788193594314408036) (lf 7785512980) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3359067)) (node (node (lf 10268893331) (lf 131955757547606) (lf 10268893331) (lf 10268893331)) (node (lf 180324806475784) (lf 13960208476) (lf 180324806475784) (lf 180324806475784)) (node (lf 16577781975) (lf 114360350113830) (lf 16577781975) (lf 16577781975)) (lf 10939924496)) (node (node (lf 1564815) (lf 9298239982621621616704) (lf 1564815) (lf 1564815)) (node (lf 12470512453668972421186) (lf 936849886690082824) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 2023615) (lf 127557308317788) (lf 2023615) (lf 2023615)) (lf 7084234350616960499728))) (node (node (node (lf 2483200005) (lf 9298122867041077215256) (lf 2483200005) (lf 2483200005)) (node (lf 1482805) (lf 12818677772) (lf 1482805) (lf 1482805)) (node (lf 7852597349) (lf 127550328438804) (lf 7852597349) (lf 7852597349)) (lf 3440943)) (node (node (lf 11745239183) (lf 119858847760436) (lf 11745239183) (lf 11745239183)) (node (lf 16980074677) (lf 105014501195814) (lf 16980074677) (lf 16980074677)) (node (lf 16040714415) (lf 7248101412) (lf 16040714415) (lf 16040714415)) (lf 3228003)) (node (node (lf 10330428900450345598996) (lf 8265006131814288850990) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 128107132035209) (lf 14966161490) (lf 128107132035209) (lf 128107132035209)) (node (lf 136905775456441) (lf 111058459639850) (lf 136905775456441) (lf 136905775456441)) (lf 1080953531236483100)) (node (node (lf 12953329817) (lf 1135026966556016730) (lf 12953329817) (lf 12953329817)) (node (lf 16711868569) (lf 1044909888126124040) (lf 16711868569) (lf 16711868569)) (lf 17249018097) (lf 131951059927056))) (node (node (node (lf 11208417415) (lf 123155772080156) (lf 11208417415) (lf 11208417415)) (node (lf 93696104730989123407855638) (lf 13960208404) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15638257863) (lf 828760191729549332) (lf 15638257863) (lf 15638257863)) (lf 3440961)) (node (node (lf 14027071633) (lf 113262180548666) (lf 14027071633) (lf 14027071633)) (node (lf 1581247) (lf 12818743338) (lf 1581247) (lf 1581247)) (node (lf 17248952529) (lf 101162317971492) (lf 17248952529) (lf 17248952529)) (lf 3441009)) (node (node (lf 85232590957988797898440714) (lf 981896881033134132) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1053962173398212746) (lf 74768132964360) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16980599019) (lf 936857586492817464) (lf 16980599019) (lf 16980599019)) (lf 13825761358)) (node (node (lf 10773348927598900822020) (lf 122606687084582) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 104576584825608357357895706) (lf 111055640756236) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3178761) (lf 9150287705672744402968))) (node (node (node (lf 900799099506311300) (lf 9298023790048298139676) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 35737953558553) (lf 105014500835364) (lf 35737953558553) (lf 35737953558553)) (node (lf 136905372803303) (lf 111056177938452) (lf 136905372803303) (lf 136905372803303)) (lf 3359055)) (node (node (lf 15944596496389) (lf 117661166649416) (lf 15944596496389) (lf 15944596496389)) (node (lf 1646725) (lf 108858027163718) (lf 1646725) (lf 1646725)) (node (lf 13724918087124272316468) (lf 127550328815652) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3187075)) (node (node (lf 10738704538) (lf 918844288031850560) (lf 10738704538) (lf 10738704538)) (node (lf 132506252353743) (lf 74774575480840) (lf 132506252353743) (lf 132506252353743)) (node (lf 1056887) (lf 114362497597510) (lf 1056887) (lf 1056887)) (lf 1135006073083625524)) (node (node (lf 10994736874783047434250) (lf 122609506254856) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 778331) (lf 114361557778444) (lf 778331) (lf 778331)) (lf 3178773) (lf 7084333434206809341976)))) (node (node (node (node (lf 1335429) (lf 9150449835259330035736) (lf 1335429) (lf 1335429)) (node (lf 63225878470707) (lf 122607894986764) (lf 63225878470707) (lf 63225878470707)) (node (lf 1892581) (lf 7785381900) (lf 1892581) (lf 1892581)) (lf 3260709)) (node (node (lf 1206980094371930116) (lf 109962840309806) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 1531963) (lf 12818677796) (lf 1531963) (lf 1531963)) (node (lf 1639378441600868452) (lf 909818389160312868) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3277149)) (node (node (lf 14429642899) (lf 136354072559706) (lf 14429642899) (lf 14429642899)) (node (lf 15638012103) (lf 13960208492) (lf 15638012103) (lf 15638012103)) (node (lf 2039929) (lf 91267250618406) (lf 2039929) (lf 2039929)) (lf 900799095143424016)) (node (node (lf 4362346525) (lf 981896882375311432) (lf 4362346525) (lf 4362346525)) (node (lf 1761367) (lf 828737106011947016) (lf 1761367) (lf 1761367)) (node (lf 8658067569) (lf 127557308416104) (lf 8658067569) (lf 8658067569)) (lf 7084252365015470014480))) (node (node (node (lf 2617319431) (lf 8855446045267516456984) (lf 2617319431) (lf 2617319431)) (node (lf 64324987412517) (lf 14966226956) (lf 64324987412517) (lf 64324987412517)) (node (lf 7852564517) (lf 828753594659684372) (lf 7852564517) (lf 7852564517)) (lf 3277107)) (node (node (lf 13892968591) (lf 138550545711156) (lf 13892968591) (lf 13892968591)) (node (lf 16980123829) (lf 122606687322150) (lf 16980123829) (lf 16980123829)) (node (lf 70926084186217) (lf 909824986230177828) (lf 70926084186217) (lf 70926084186217)) (lf 3178857)) (node (node (lf 10268893321) (lf 7084369478396991160372) (lf 10268893321) (lf 10268893321)) (node (lf 50033081278475) (lf 127556167467100) (lf 50033081278475) (lf 50033081278475)) (node (lf 17249018041) (lf 13959528490) (lf 17249018041) (lf 17249018041)) (lf 12080144436)) (node (node (lf 8265006124671490523280) (lf 1135043459230433400) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 2040009) (lf 101158828015628) (lf 2040009) (lf 2040009)) (lf 17248952513) (lf 8043591143241168617488))) (node (node (node (lf 1122313) (lf 7084360458003596869660) (lf 1122313) (lf 1122313)) (node (lf 135802102669491) (lf 12818546708) (lf 135802102669491) (lf 135802102669491)) (node (lf 16577781959) (lf 97863783038996) (lf 16577781959) (lf 16577781959)) (lf 3547567)) (node (node (lf 1812111379) (lf 136351925076026) (lf 1812111379) (lf 1812111379)) (node (lf 1581121) (lf 1004411580903374904) (lf 1581121) (lf 1581121)) (node (lf 7852679251) (lf 108859436351524) (lf 7852679251) (lf 7852679251)) (lf 3539313)) (node (node (lf 14698127515) (lf 8265123228703135580212) (lf 14698127515) (lf 14698127515)) (node (lf 12322920488879339945998) (lf 74772964802568) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16846250203) (lf 114361557991480) (lf 16846250203) (lf 16846250203)) (lf 15033720928)) (node (node (lf 10847144907794593103878) (lf 105012487356424) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 137453853434010) (lf 127550328438796) (lf 137453853434010) (lf 137453853434010)) (lf 3326217) (lf 100065759117336))) (node (node (node (lf 1006739467) (lf 981896879422521372) (lf 1006739467) (lf 1006739467)) (node (lf 66524816023605) (lf 105015306240036) (lf 66524816023605) (lf 66524816023605)) (node (lf 1117020816129425608) (lf 13959315476) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3539279)) (node (node (lf 83417800140907063963435012) (lf 136352864600136) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1630279) (lf 108864469827654) (lf 1630279) (lf 1630279)) (node (lf 8121147507) (lf 7248511012) (lf 8121147507) (lf 8121147507)) (lf 3506557)) (node (node (lf 1319067) (lf 963882483328925760) (lf 1319067) (lf 1319067)) (node (lf 114912724066449) (lf 114358336389128) (lf 114912724066449) (lf 114912724066449)) (node (lf 115457138689183988937637950) (lf 111056849092682) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 981890282822516800)) (node (node (lf 61026049810471) (lf 105012488011784) (lf 61026049810471) (lf 61026049810471)) (node (lf 1827035) (lf 101162317971468) (lf 1827035) (lf 1827035)) (lf 3375385) (lf 7379508360984463310872)))) (node (node (node (node (lf 1204363) (lf 9298059816646293913624) (lf 1204363) (lf 1204363)) (node (lf 100617462112403) (lf 12818464780) (lf 100617462112403) (lf 100617462112403)) (node (lf 1925351) (lf 2818867220) (lf 1925351) (lf 1925351)) (lf 3211559)) (node (node (lf 5301739535) (lf 136351119769646) (lf 5301739535) (lf 5301739535)) (node (lf 12550824091) (lf 7785406500) (lf 12550824091) (lf 12550824091)) (node (lf 7449960527) (lf 91267250044964) (lf 7449960527) (lf 7449960527)) (lf 3408225)) (node (node (lf 1253401) (lf 138553498501216) (lf 1253401) (lf 1253401)) (node (lf 1712329) (lf 12818546770) (lf 1712329) (lf 1712329)) (node (lf 66528306077753) (lf 101161244229674) (lf 66528306077753) (lf 66528306077753)) (lf 1134996725959720976)) (node (node (lf 6509830169) (lf 9298140907827865796680) (lf 6509830169) (lf 6509830169)) (node (lf 14430036119) (lf 909801899304763400) (lf 14430036119) (lf 14430036119)) (node (lf 8658034785) (lf 7785381970) (lf 8658034785) (lf 8658034785)) (lf 98965710602256))) (node (node (node (lf 4764917767) (lf 98966515908636) (lf 4764917767) (lf 4764917767)) (node (lf 64325255864341) (lf 122606686879764) (lf 64325255864341) (lf 64325255864341)) (node (lf 7986815079) (lf 91267250044948) (lf 7986815079) (lf 7986815079)) (lf 3359035)) (node (node (lf 18143082815497) (lf 113261912113206) (lf 18143082815497) (lf 18143082815497)) (node (lf 2072757) (lf 122606687453222) (lf 2072757) (lf 2072757)) (node (lf 1657395039200723048) (lf 97863783039012) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3178861)) (node (node (lf 12416393353) (lf 8043645206227906461748) (lf 12416393353) (lf 12416393353)) (node (lf 12175328519691862294538) (lf 14966227036) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8389615731) (lf 127551134302250) (lf 8389615731) (lf 8389615731)) (lf 12886237248)) (node (node (lf 352291) (lf 8855419057754612645974) (lf 352291) (lf 352291)) (node (lf 15101141145) (lf 6174179340) (lf 15101141145) (lf 15101141145)) (lf 3195139) (lf 7896107262643771342864))) (node (node (node (lf 9739988966106397196292) (lf 8043591149838238384156) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 9076653869361651925158) (lf 127558314950676) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66528037642343) (lf 114361557778452) (lf 66528037642343) (lf 66528037642343)) (lf 3375433)) (node (node (lf 5570256915) (lf 117660629778496) (lf 5570256915) (lf 5570256915)) (node (lf 1441222253865320480) (lf 105015709155384) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16846315699) (lf 111057922768932) (lf 16846315699) (lf 16846315699)) (lf 3309941)) (node (node (lf 14698373275) (lf 9150449851752004452406) (lf 14698373275) (lf 14698373275)) (node (lf 8781650092566125297806) (lf 74769609424904) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68727732084845) (lf 114361558270008) (lf 68727732084845) (lf 68727732084845)) (lf 16107044931)) (node (node (lf 819750800901554310) (lf 860278797419986952) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 68725718605853) (lf 114360349671436) (lf 68725718605853) (lf 68725718605853)) (lf 3293453) (lf 13691453464))) (node (node (node (lf 2885902347) (lf 9298086840443081441308) (lf 2885902347) (lf 2885902347)) (node (lf 101717107974297) (lf 108864469516324) (lf 101717107974297) (lf 101717107974297)) (node (lf 7315742795) (lf 13959594004) (lf 7315742795) (lf 7315742795)) (lf 3277139)) (node (node (lf 10182836931262867980292) (lf 15034056800) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 98531217821735768159698950) (lf 111057050419274) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7986896951) (lf 7785512996) (lf 7986896951) (lf 7986896951)) (lf 3408255)) (node (node (lf 1826977) (lf 8265069192104676802624) (lf 1826977) (lf 1826977)) (node (lf 132506252353737) (lf 74774575611912) (lf 132506252353737) (lf 132506252353737)) (node (lf 2105567) (lf 111058459787338) (lf 2105567) (lf 2105567)) (lf 1080977171206242382)) (node (node (lf 16040452263) (lf 122604674187272) (lf 16040452263) (lf 16040452263)) (node (lf 12987084341976450695200) (lf 111058459639820) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3244315) (lf 7379517368183718068248))))))
set_option maxRecDepth 524288 in
private def p20002 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x38746e146d3858e3812368c1bb1c1d1a9e2418dfc8d370b946de4693805e37420e6c1bb0399071e0dd81c683f70b340fd41ed837e07b20f8c1bf03e107be0df81ee8caf06846d842fd85ca0bf2128c2cb04a107660de81d883ab06f40ea41d7837a075a0e9c1bd03a507f616681fc867b0b9c19e429985920a620e7c1bb039d0b7616382dc85b70b1c16d42d9858e0b621c9c2e907250bee17282fa85ff0b9417f438f85d20e3a1c8c2e907210f3e1f783ce86af0fcc1ab45ff8cae17fa32ac6570ca9191e32b86468bdb195c2f641758d4e05d2301c6a70c0519d635386748c931a9c34945eb8d4e17aa2fec6a70bf9186e324861a8bc319242f045d78c92175a007c69b001d1a6634d86988bbf1a6c2ef46818d361a02365c6d30da119ce36986728c631b4c31846898dd21a22330c6e90cc11ad637a86f28d231bd434846418dea1902355c6fd0d55172637e85c88d1f1bf434746858dfa1a12337c6fd0cdd18fe37e863e8d671b2c36e46978d961a5a31ec6cb0c79053e371814e8d2b1b8c34a46678dc6199a2edc6e30bb5182e377860a81531bbc05445bb8dde16ea33cc6ef0cf115de38285768d631bfc2bb46af8e0615da356c7010aed1aae37d8576882b1ac420a460f8d5e1052306c6ad0829182e35584148c0f1ad420a46018d6610520bac60d02e917fe30781748bc7182c0ba45c98c0e05d20a7c5ff029d02a62f180a8801f172400745c58b8a003a2e1c5c3001d16fe2df800e8b7716ec007440183320fb4200869f0dea18040a3816b0de615142b4869d0dfa18fc11c829b85920a6a14ec2c905390f361f783cc87330fc41cc439b87e20e6a1acc3f306b10cee173833a867f0b9c19f433985ce0ce21cac2e907290ffe1f683fe9c6706947144e318346380a708c4831c21377621a8ddc9bab07146ea414d859205326f7c2e51bdd080616a820086c70fec1b143d387ee0f4a1aec3fb06b90d861fd836084bf0b4c12f426385a6098a132c2d304c90a9616882a483cb070c0f241e1838607820f3c1c303cd08960e282248453071411441df8386077a1d0c3f907410976169825c84c30b4c130422d838a08b2113c1c5044d08ae0e2822a87af0fdc1eb43d587ee0f521ecc3f707b1101e1fa84069baf0b4c6eb4dff81b2086c6ff80fe9c5f1a842fdc6e90bf5182630481749c5b18ec345c6a70d1518e637486389c5717cc36f430980a6116c1844e2987da169c1ff4e27828e05aa055c15d01560642302c1990d5205ac32b86049c4b069470c4e23835a0502201c3ed0805129e2288476894b129c252842a9c430b4c089825c9c3f1a84373c6e90dcd387670e87db04e21f5a70ec27b04e622ea70dc57b0b0615b26e1cdc30fd538661f685a707fe1a9416f4e1782ee06040a04e15890201ec20a81ef0d6a18ae324862a9b87239c13788c4928305fc0c681409277116422a85928437070410d4937834e050235dc441007211b403186bb0bab1a6c2ea411984c6044c08c80708c5b070c22881e089b712fc6e1862c888f02740fe424b888e136c125841503b2173435a47f58fea1fee0df807b03e11fd631285d88fe720143f987f5126e09ec49d47f584de09cc4a047f3900a1fec3f982710fe9384e2cb85689c2306fc04181f09c1f036c01782411ba238366e580fc8be71a6c2f94e0b899613142c945f58c9217d22adc41f0842156a4afc45b12bd38262c485850b06077413281890401381e24e82cd013a07ea702c59b05b9380e1f685a30801380621a8481037e01ec6ee81ef0c4a18426ffc6350bdd14d62a685a90b2514be29785350b2537f604181ee8c6b1bbc31a4dfb81620342127c2cb049d37e63258df78dfa18b20c7c17d031e03426fac69f1be71bd4300454d8a9e153421541e38386078a4afc1c312bd37c624e84be86bf0fec05b835e8d4b194c2a5c6a70d4905362a5814d0535378620a8de10929073621881cc9bdf112402082fc9bdb072c6f5c0610de3184c2e8c6f10ba137a62a985929bcf16ac2b64de58d8618526f1c5650929378635f86ef0d55377e2b284f0839306ec0e44ddd837600b40e74ddb88fe12426ecc48109211b0e37186c28b8f171c36e84f09baf144c08d82608cc7198c37786109bab137c2ac822a9ba7036c07f4dd1886e09040e74dcf85d2135c06d83949b9b03fc6e5c6170be31b2c2f84dc9812a198c37785d89b8f05a404b46db8bfa1a9c3754075866201ce03a801100e5125e29685330b25124e24b840b0925172e23f84948b8310bc2e885d50b82172c36d86bb09de1044236435f895e0d7a6e2c3fb095e0d8a311c3fb06bd17362e686228cbb1a6c32e4dc38dfa1b3232cc6ef0cc516f62de86589b83120423f8ca48c4b1bbc3124dbf85c20a526ddc4811b75001e0038003090207ba33fc5c70cfd36f622082fa8d73170435c46378b8e18da6ddc6bf092936e633586289b6f198c37786be9b6b165c25f461f8de2187a335c5cb0cd5189e30f86f10c4d1876377861c9b671a8c2f4c6d30bd1044608c81150045043e088810f004536c604e80c292bf014c0f242df858e0b7a40bc81704ee09a4462481791ce09b445d4805900a205c13c826d0ff9205e402895f04d6205a402c27704d209d44024daf84a60a420e5c1bb039536b66d68daf004a00a45d94daf9b5a2d6c0168b4e9b5b009c015802f16a1) (ReplayFast.packedGroup 6 0x7827b0c4810c153bce77981e89ebf004417a4f5d89060cf27adc41f06953d665878169149d3d360f48f4d05ea3d5618f8f549eaf036c26b83929eab0ee416982cf076e1b741498ada9ea70fcc05381749ea3018c7a7c5d10c26072a7a6c2d305aa00440ef4f4b86aa02ec25983869e9310dc5a24f47801e18627a2c589030a0f5a0f3c2d305aa116c02981e69de70b4c16a862c958301f47798094957b01f455ac6190bbe0252183c049060d2abe0418483067d29be03e8094947b0c9423c41e994de07a421b8ac083d32b0453781e9045e28f401781cf0c2e1acc5578ab50dd22af27a1c11f05253d061948f3f80620bd2557c4d7155d123e361848e9e7b071c79dcf3301213ce607e8e2b09dd3cde75680949e6b01ec04a47fb89021fea799c5db0c293cb628b829085fb0c34220803905f93ca60178e2d9c5a03f2551c5810b1e14ea508c44f060d24d649c87f704de24f2493c4ef04a31acc30b41e99e520b4c12882d5124e0b4449a8a6f1e5a284455e8aa3005a37740f581e90c3218542ef86c305a20b3c24a80950aba058c1614f2d958210dc5374e2d8be2185c0e74ab989b213ba552c4ef13bf1b8435dc61b039d0ebe05d8eb684a30b4c1678aa5051a047c1338a6f1e5a145c7948539027e0ebc51e8ab913be00bc21886bb115a140c08682511c5a0e6a552cf29059e2a9479883bb1e5936ce6d98f0a9e631f5413788a49e5f0eec1464f2d9e520b4c16788b5051e2a94795c27111493ca651e8ac1048229ba793c2d305aa011c0ef4f25893a12f2791c2c90a8a1aaa73ec5a5034239f226ec4df09b915ae2a2856a9e43317c6af8241198d3c7e01781c69e3b13e42904ea9814e3aa26efc3db0a861bf62cc81991bbe1bf276ec1a3013e3b7420146f18de2073a78dc15f0ab20f5a769c5991da53c66034806700453afe0d88ebe9cab395416e4f17828e3c562a2829a9e2714441324f118b320f6c1ff4f0f8b4e3c2a786c1a31d713c2e0d1840284a3140c08682509e13042c27c83989e0f186c3034f0587b626b2722c19902920f747224f0384e6042427d82509e03119448d4eff88ca249277ec11b07411f461ed87d09bc7150c6f14efb89f2149277cc3231def00c40384ef5865e11e2745c19f1d153bce1ef833e9de306742cd827505b93ace02e8eb29ddf12bc05b83609ddb0a74729c6410c9911ee0d28e5288f311e420b847a9dd736cc0604ee9821a140c0ba863b049d3b9e33f83949c7f068c71f4eb1832a03c402e8eb102693b9601b81d89dc701740994ee181e2064c0b54edf83321bf2768ced102d53b761ab86738ce61a8a76dc25d0a1a08aa0a8c15102dd3b66109829a9da70ffc6efcddf0ad1378e2cc8de29d230d0476946719d2219c276bc5ff0ced3b560ad81909c3b38740614ed38af215f41ec81830c453b4630186449d9f00dc2218db088030f842004ecd859218fc2e4829b02063b2e10882609d470d641ab84411d460cfa764c14b05353b1e0f880371d8b003c3144e3387b638ca761c5fb0c9e0b72760c1b50b72101a75fc5ad080d3af634486a09d771a4434f4e9983563a620b6c2df02da180c3294eb9813e030275bc4b3041d3ad6199835e8c6f041c082821b0c6e17120a9c15102a6008a759c10902653ac674380c29cbf397c16e4eaf892a3ab62f086c89d570ed4039450b8a16164a754c4a306ad137626e85929d4f128c0fd4ea58d72184a751c66b0c013a862dd8611039d3a7e0a3816c9d3b162c1004e9b828e151414e4e998b6a101a74bc59b1d2b0b7c2b586b50c993a4e3568e918d120e6a747c05d018539a60ab8e689c7b38f425e4e5b86ca396a746c1a300ba3a2e2018e2f02651b0635c86c09d1316b47314e878bf6179a062c05d01893a166fb85e49d0706240a04e7b8222098a37dc0a706b114060cb8e7a894315140a382c907c216640cc83ed0d3a1a7c31f8df30d6a0a7414d816b02da15ac2b486fb00f6120426c80d909221afc31286350c1607bc10d850109421aaa740c11304c1393e24d8e4e9cff027c1ac830d097d39f616f8e55018139ee1f08e189cf3044c1314e77808e078a73ac10b026539ce2cd82de9ce306ac20345f98bf204b2737c45b060d39b60c180d09cd705241ef8543079d39a61a083d89ccf10d46ee8e659bca1252731c1b306f6101a730c2df1cbf194c2a584029cbb05cc0994e5b86820d7a2b8c6d5097d13060af855907b112ee2608571097539660cb8e578b4a0b7a72ac5eb0ca5394e2d382de9ca316ec2f780fc9c9f027c1ab4e4d8b46392e04f8e3f9c7e030a724c5e90185391e36584be9c8b05b46fa83fe9c87126c17c83588daf195436b45f99be617e2720c1a702dd03160628e3f8bd21a8c2014e3d9c6a100a71dc5fd0ca50c4617c83109c7336f40374e3787fe38d62a586d48e0b37c438280c29c3b19bc2f24e15841201ca707c0cd00e5381625181fc9bfb03fc6f6c00b0129378e1ff856b1bbf1ad434f4dd19c62371e6d980c29b870b74329854b07fd18ae31586069b7b010c02281909b63003c30047058bda1b5a381c3b905291c0625484d08dff027c06146fd8b320f841ff46478c8e1aa237dc569086615aa37ac1bf1c2904661698118849706f412546bb861a1aea379c0291bd91bbe0158dc68dd310cc6ef46e38866378a055c3f70155111e16684468dbb)) (q (ReplayFast.packedGroup 6 0xfe41fd8e0e861311744f389d115da278401484311f52073c30886190c2e19e42f986b301fe2aa41fd83f90612250459c85c109e20e541ef8af495532aa457689e1005210c40e786130d72185c35983f507f238b408f8fab06160f0c28b8b390b8213ba7d5c41107ea0fe42368517062a0f0a7d4c24116713a4e0148f769c3f094c1474aed863a2bb4196831d15da033418e8aa9154f011c50dc03100dd274606d89408b83135c4a044118882110c22e89e70882110c59c84110482387a208c441088610ec22e85c114362aa44e789e1082228224e7c13f064e00c45a144118882110c59c89cf087e10f4204841107d6009c70f81cf0c22186430b86790be61acc4a080db072603f41ca84ef09e2042c28e85431d25273e1fc83fb13a20c244e749b3805e03f24a0c3f907f62acc1848af08b831174504844308822a9c59c851f0afe163422e853b136627841fa83f9004e049c4a083c31f520c2c00485c100c526ce2bf83f507f2163422e89b30a760c9c1e149b388820c7457889b31f56036c204811f01fa17c430b81cf1c3d3eae0178e1e9f53049c22084430812104407e85f30dbe275c59c4a1b87f20fec18a830093cf2dc450d49e187f20fec4f3830913c12a9e1fc83fb15ae0c245534a1b87f20fec50d4e1f87f20fec70f4a0996e228227b0c1bf085a3d827d3cec3025d2dc65b88a3a89d715942754fa589ae13ba5b8ca6514822dc40524fa3806e1bca5b8ca551f4600b42188b709f470ba44d98481086206ec30584d714d929461a88a509f43177c30c81ca9f3f0b841614f9d85c2083a773c6591ee93b5e221803703ad387e22184411c1f29c41848a809b8706942d38dc293670fe41fd8443088228fc1848a4890f721ec1ee89b29b930cb47074b479dae0d5a335c09f1c7d00361e382e709b619a4335867f0c0200341ca4b43808e01c259cc3f907f62b0c1848afa96532adc1848af4906b135c41a8dd28b8b19fc2e24b079c3e14a252fc43b0c1528b66e4833e814b2d1c59484d7014a2c1c5168b3914be19a41e380db1dcd28b659480a5160e2d0c23f8b3909b628b219cc47f078e0ce218ec3f907f60c7242dc95110b60f744a74e2b86463cfa052c0a514592c5614b82c2814b297c5a180a5168e161c2bf817f030e2ce40b7856d0aca21f41a88b14814b05a459c40a3814602942dd483987f20fdc1fd83010606107c00c834e906b38ac27847cb8f9620e441883e1106920e61ee83df10713a9e0538ea69f13098c113431d863a3e22440c3f907ee0f6c1f088809f37036c26b8db09f33169c7cbc1a51cbd3e562d2849b03423e4e72382dc9f23168c7188e359c6a12fa7c7c5db0b853d3e2d282da9c8f391c32840659e9e01927c6c0db14453e2e10482949437286c1848a129f1301241814e9989f2042c2d0827b05ba193c2fd86890dce04cc1cd830d0a513a562cd85431d2939be1bc8e988fa3014c73747cb8f961f443e64de98b5637a2736c1771cd93e1e02081d696e318440e544db80fa136a5b0cb61046e08e45ad4b6196c209045b84f8588260e527c1c5f10bb93e0606d8169078e3cd41ca86790bb13dfe6e68ddc9efb19e42f74f7b8b1613427bcc55107a53dde21881ca9e9710840f2413d88fe3dd406f8f4b0921037e03e809080f30ba406f80790b7504e609e813903213dd603e8f7485f71104186803905f53dd623f833c9ee7094c0f24ee588863b927b8c441061a11b2706ce0d1bb93bf62898efc9edf106420b835b060a00641a5461f8c3e184a7b6c6ed0a493d3621b84d9039e086c31a86109e4f39cc2e4864a82db065c0b646ed8caa1bb2779c6b30d892bce2d085250dda195416e4aeb8b420b72560c3c7072929ce2dd85ee943318740eb49f78842106c23b49e9806e049c02f49dd841a11d24ebc51f09dd172e24086e289b70f1c19f43af9eb23cd20e4c61b039107a66f2849083cf3bcc0f48f271eea0ebc53989dd09b610c47a681e903ce0d440e589d70c22186430a8a1915d62bcc32c85df0d86172a4ebc1e91e4e0ebc53989dd09b610c40e589f713d2275a4fbc9dd14e6136c21881cb0c261ae430c85d508820c3401c846b09663da403049e98c2a1b0c30c85df0c2219647a6835114e6277426d843113ee27a42e5c5cb08fe2b027b4c0bb159b0b54167820e875f29cc4ee84db086207a40f382d5059e2bdc2208f2713fa0c3401c83af039529ce0f48f2713ba00a401689d689b707a47938ef316823bcc5158acd1de627744fd8029086a3d9c0e5807b0c22186430a86250bbe1b0c0f780910922125424e859709b6111a4eec1e91e4e29cc4ee8025141529fe220846a94ef025475685ca94e70b540f482d303c2077c5398f4d00663bcc54a81e714fe3c9c4ee830d141601ec7b48a7703820b9421d8a97085a12047ba8f6d09660dd42488f731edd3db60e082d5059e083c7b683770bb23dc47b74f758b22160416a82cf031e134410746298c52177c79a4f738d7e3dc62dd82190c153dbe16888ca9edb0b54167820f01763d945054b3181b62cc27b5c3c309ae145c277462b847a073a241c4830c56384236dc10b1df61b6c0974f319e62228a796c11f1e590ebe30c86130baa1ae403083af08d53da616882d305aa077c00d822d084207827b3c48115993d9603d80909ec71ae42354f4d83d23d3416a82d3082e) (q (ReplayFast.packedGroup 6 0x40a646c8dc311e5409e218830d007237aa36bc6d71cad409647188c104e22472806c1a50332210a74cc19d1d311b5e36b900c9ebb020c7ae4db1808236c2811c7df120609ec46d4c95806e00e464a5021886236aa80fc45503c5407626c84f0a0371acc802c4d709e137ae0148deb039d3cf603d8f3c9d5f120403d8eaf0121343601c80371a193fb68028feca033168c71a4e478b4a391c72c5017828e05b24b5c3a107851f3e0a4814712d51f1e3e387ce9fe3067413d8ff89fdb3fc47f647c784f61f1a80acfc508ca38d2809c465097d2ace0a483dd1565404621b81691559403e21886eaa01b169425e4e3d8b4638f2805c1a51cc3169c73050098d4a11ea1aec34106b9401e36b8e5681a305e40c480d0a00b3fc40ce81970f9921962a1814907be0f323e7c86504de1f3a323cedf0c8e3a6a801c181031202240874ef182ae3902293c4e71de21bb42934fbd8dda3ef2800c6411e2d020613c84f9021602022bac04103b10c4602e846509f2042c188424f8aea093a4c6c5a113193bee2738595034209dc36986ed1df51e5e0ce81930f2d3ffe1b38ec09ffb069420140938b3e13e40494fcd85563f327dfc0411f7d3fee2cc8f848f8f1f2413887c6931b16544c6452b805a14aa321c6cb0c853fe62d282dc9fef0f744bc4cbf986208e465f4ff581620d724c5c59f0b42262a62bc23718ad02b605680549fe700a46f581c69fe306940cc819f0f913fbe22983008963105c2584963821604244b14fed9026064c435456f821615ba258c41909613fae072829f04493f0e27c82f91f860e6a0a7c1c50eee053c3b8494f87b6253a7f4cfbb0a4d3f9e34586529fcb19d43294fe185f23f842014fe3889611d27f0c6730df53f7e00e8304844309fc1104fdd8842109425845e384ea22d227dc4fb0bc53db613d8ef109ce3db27d3c1c3038a097a768cf17028e3b42717ce2f025915be0ce80f11f4d08861108e808a5710d40e545278a5615bc293463989f214a2086c0a7021a18e2583c3331d5119c613d8b068c730be42818670849f18e41274fdb9dfa0f0a745c5991d153f6606d89e69faf055c1ec4f8f9f1e02527eac59f080502e600f801b01713f4e08d82649fa33144292830d01e532f608683988c0b18141ff4cb9850a14ea62ac19f03361eb2629c59f1241314662a8c51197a33f2331cc5319d630a411c8cb881e7198c0794fcf854e3f361168244997b08e41208cbc8ce319c41ac4fcb87c2370a7dbcfb711bd3f261b98e708ba3042474545bf8ba216fa7e3c4f907353f162d1840298a33154617452598a214927e1c17306b11bc6378805e80cb00a40324fc18abe1aaa7dfc44905fd3e1e0148e93061a00e46f54cd78236098a50cca190c2132d600d806c891f123c30a40078d7e1b24312861b000e072a5c6c4491f0d2d860728fbe91871a4432646eb805a3e847b24003805a3e8400146e58a7211e2095c0f10255198e5b08b6f046a2e320b8c663067d04d601781ca826304d40b8813089f718e427d44018b3210022fec7e911ca09bc46145c38472307a292ccd7184a08e465a43578b3e024a0a7c15f054904be02981e281e72d845bf408189ce165404f83f30336149437586e50bfa19d40ba8f230d5604bc099835701ae02042a180f101e601640a785c29f7f0a7c1154fbd8b2a139c2924fb9802600640384def808e01141324c91833e100a313c2391921075e31381d68cbb188432e8dee8cbf004c7dc431185f20c441cd86850cbd2c1e0ce8b069cbf0be41cd4b078b4e397a04bc3b3076e0e22049cb070805000e04b800301250cbe19780729f771b9c36744b98d461b2c25c4a7394e603fa7dcc01900d93ede0858e8a9f6b11a47d9c4e10c153ec606c821a9f5f1b942924f7f805a3dfa706c02d1c19120e17384829dd30fc477440c5833603124ebc42f13ad352e0d08d4a89d710cc2754f4d846e3d326f1c3db1bc53ace0cd8eb29cff039473f4dcd83323732576c1a315d93d4e01681ca93a300bc4e84de985a237a2739c2cd1ea538660d18e18957f0dac55f4abb832e39ca353c1bf0d4d1a4e0dd869282ef0d9c0bb45c18b822aea7d6c441088634327d5c07b090207ba7d4c44b089a164a7a0c4391e8113ee27d824e9f0b0ffc33983589e3308ec11f8b7e9dd701441814ed5830205e40b74df9809a06426a5c2d91bf2111a6a3cb8716a62e947008b769a8b110c0eb4c5398a608d41208d4698a731fc11b8c5298a3314411b823518d9314662882411a89315676a8d4b0482315276ac237046a323273fc187030a38b626e822a9c1f06740974dcd87ba0ffa3c5c197034206743c54b398936027c32986510bd619d43658e7f0185188e63c8ce50482364a0bbc3411d22101c0bb817b07b216143114aed813a3bac7184ac3813e126c1ac4ac18afa16142b640ab835a02ac78c83f71da92afe0d48dfa956f126c7c84ab3833205aa051c09f014617640484aad805e090441a421b89b2086a555c3f507ee267443883e1133d29e6120823914f120961ed88249553036c5604a138cf20e4a4f3c02f1b9a073a4f0ca0f02d22a4a4e8c23b039d170622e85c116e2284a4a0c3c71f0a136a2e0cab3082205fc0c38ac3156e10bc26b8aad142605bc0b485c106a22aac55f800d88fe00322e0cab71586161c2bf8abf0ada159443e43098612) (ReplayFast.packedGroup 6 0x9120afc15f213526862d08e548d0b06ac0b7435988de382a036c2f90cde1a141ac85731cbd007600b801d00d9088e11182a4933b268443983df1339372e1208693005e372a3ddc199032e06543dd509b838a156415250998f160b627c9c5a51f25425e0ce8e3b1c1d40261dd80709e1f40247874f27858e0524793460d8a12098a2a0c5410a7e18322dfc5bf00c542560ce8ff8a12703c45594fbb8b3a3eea620cc1f188208dc6264fe189463f82058c0b106c542462cd8e54a11f0be437d50458b4a12fa25cc49b0971407e0cb814902d5406e2a1859b0ad136c60168db09fab394c78b4fd3830e164a7b7d01b0d893d8e06d90449d4306ec016807d1d413c1e0dd843508fe3c1c0e74dd59baa0f4a7aec029086a07a40e54575889215d27adc1a3018138de0d18e369e9b126c71e4f399dbe10042504f038346030c776c5e90d464162742cf0d1d0a3a9a6e2c0b71b893aee75d88fe9d8709dc7cc4ebb908e3f2c4824e7d83320f743024e59810e0d3a182c3510609394644a86fb11b9390e13a826b117538d613c88a49b73184c2078f628f431e9413887a08d4f3d746dc86a69c3b2f5c0b48c2e8dc305243704e11813e390c706c67320b1380e0d18fd48c53144c7e9438d8c521fea0d7c1af20910e1601c82e90b7a16ec1c682fc87070e14106838286b7133423c43059ede0d6c17a801100263d6c1824db189ae2a92650c68307252cfe2f980049653090470646e183320f747018ebb079907260e486e08a170fe42854b2389ba08b2589c4d701b63ce2582c15b07a92bd614f822c8a53167432786510dce1b2c65085288acf0b2c08485fe89cb1394245856682db166c0a483df02d92b2e04f8e7c87ff027c70e8ac2879f0ffc75d83ce952739640a38eec94b712742d18e3520b128a60ce8ec281c303847a649f98b16407c13149d58872113c18b84768c8306f401b81271ca118ee21a81e90a551826221846a8547044c16985931cf2099413f82a31cfd0436251810c88fb120424a440b9d5a3cd2204c1bf00f616ea1a4c1bd1b6100f601e8a92807f0fe41fd8317211d00f61a489f907ee0fec01e8b05007e0d1c20c8e2b162500fe01e9091160900f601e8437167d00f6514834913f20c7457a8a5b167e102401681cb0c2e1acc30c85f30c22189403e82e5037627541f5840b0482003c79480ff09e22a94020803f007a064c0b2860902ea190431d8f031e9a3c5c7088aca869328a459f843708122ca4582802d039618440dd83f707f642441a3834908fa1064591801305d20bd4589860b06421044052509186a22c4a594cb3f086e28a403e82e7165200b40dd83f507f6072c30886190b76177c2058b71012202ec8488b1296530fe41fd803700722ca2848c4cd06420e22802c43713be4012205c0db1645102626b8b2283df135c1ca41d780f64244205840903ae07ba848c1cb14321844207862503dd3a962188e931d4a3dc250cca1903951bf63f4885101e222ca352c3e10df91a4682c86a51ff11a1e3488686a11f113c180415d82ba423a37cc6f90caa0b7a847c15b004542362548fe2a117060c1ec50898aaa155c215508781620d82842c205025d420e34086dea10308fc4eb507f8b5e134283ec049063201c281fc031063240fa839d0730c2141ee12090369efb3df46e9507989ae0fbc1f8838ea0e30fbc1f69070a0ef0e4434190758c361a4a839c4d707de0fc433c838ea0e315941f1439187de0fc406d8390a0df16f417e506d8b6a1c020a5c62500fe07c40a585baa0d711fc19f4ebd8c363a4a27dcfc51d7a0e6a06ac0d701aa036427d506380a6418a834c1691069419e09f8fd0a0cb1e7c02e87d4a0c7116c1825061883e106423b4aa5886e2a9243fc2f910fd38160538e049f2f16947cb505f8a0e1414215505d85ba05cc32785fb1dc53ace0d0826f1d863aca82dc2f71ddd12f624d84bc9cab068472a80c29f8f042c7e34ee383363b8a71dce3b1ff141662d18f0aa0af154482ac5a90ad9414e2ce8f0b0d421a8c37386cb0a4232862b984be86fb0df41a94bc9976608e45e445c38b863282828c4570b25413e23288b2a09b070c1004fe988ca3fa47e14e9d9d3a099277dcefb11f101360268302a097068416f4f338a563ccc79a4fbb88ca12747dd8f1ca02706842d28b3905bd3f0e2ce90128d9f126c2ce8465097e1b3c36a86891f8541260898140a08f0d9c1af5045805e073c6e5cdcb01ed3f0e33a8fc29fbf108c7ef504389361b5a77dcefb114d4106037804300920d8277dc8ef11ee1e9c77d88d89f773eec25f503f809201ba80ac59d202911c62d08f9688df11c4237854ca07b044c14a41019d4e3aa433a863281f7036c79440058202001407d503b837600dc7a3cf47038d263e2d18599131d40e648f83df109d2ab621b8aac93d3009c4f4498d8b3e26323cbc19b0f2d262e2ce898a8df7128c37d503780520732110c50d0441335e2898cd6825f116c09740a380ee028a5a3c3f3168d18de0848636a03340647e24f3d8366101a717c19f1c5d26b60168f3c90f721ec4d65035802a006c0385033889610e423a5031802e00740384133826638ec16c501f808e407a817c16901fe002c0474dfb83660dc46fd445588aa07824adc10b12b538de2d18e37097940b646c88f704f61f7225cc5a309720ffa815ce2511e5)))) (q (q (ReplayFast.packedGroup 6 0x53e0e281c30b69052674980290c221864309861d0baa1ae47728247036903d60a485b881db16c47e4408181021d9400b801d03e61d2c1078fff05720aa43ab83490e4d020e04e897e810300740f9824a802f005c07a80ed1c1a402c00b808101da053c07a81a3003a12747278ac3010638f400e824d066a0cdc173809d037207ac718897f15da2adc34e8025007210b4220868f092a378435f854702960e141e641eb803a09340d183dd07920f2c0f58f0d0bd21a8c7e241eb85ce068c00e809d0b460fb424e82cd14b63f14725842d0d3a009401c8df70c7e1aac1c681eb03f9093619b81a3013a168c24e8e071d0a18cc6fb854b0bd61b346e680c31e4a12fc012842d14ed020e07680170102053c72780f5003a168c24e829d0c661b547038f25097e10b4041414f8f020aec3ba40ed81021c7c07682bb0e2903b6040871f0e3203d400e8017093a389423d81a50dae194c32586510cea37dc3658ea91d4e274421682c10e1a0f74041caaf0cb236ea040c0f50106402c38a82b90e1a020477484010e25020e00b80f5003a12740d1824d1c7a020c07684450ee903b600e809d01060f844bf849d1dbe1a746fb81fd006e18fc0d185a30a96058c24583ed059a3e141728445029e1abc076814703d5111615482b50e6a0d26200873a8107007424e809d0b460d242228571003a027424e81a3088a18cc0fe8e070912122c2d183ed010619dc2f680c3018200dc383846c8107007404e849d088a18cc0fe8e070912122c2d183ed059a06e47278ac305ce020c0208483061a11b47868aed0bca0f6c2b086ab1d4613fc27e865c8907068c726446d8c8a007416681b9004a0e3479a85450bb21abc0a581ea888b12240d1854b0bd619d478880c301820094727807d14590d2639682b90ee90a762a59058849b402c07a424b8576083a0dac46d1e5a018a07ac01709661d5c1da83b107660e8c0da40ed83460fb400e809d059a1c243ba87710946057c15982ab0eee1dec241814907ba3b7c2cc814f1bc63fec6ef869d079e39f423f86ab09d2138c313833701ea03b422283488103057c38d83dd02920aa415982ab0e2a1c7c38885a71b86377c11f8e7c802f020410580170eae402c39f4081802e0204397824b05721de2125d00b0f09020600b878501021e2415d900b0ef102061f08e250ef20ad4154876d08021dca00bc0170efe092c040801d03e63db2040c71d0eda1e2400e84a30e160b340dc83b3076a0e8c3c3872301021e0a125c0170efe1df439782b3057e0aec3b9876d0ef2051c1da871d0e5e065400e84a30e4609d484c8d4b0ca617ac33a8e730cae1bec085810900ba197200bc77d002e0acc00e870f013a0b34393874f0e76065425181470e960de475f83530e420ccc3988b46802f1c3c3be872b002e0aac00e82cd038a070c39f87650e761c9c3a781a10b360a740a3854507e6128c329864b1ce61aac08184f5049a092a395c2b5002f005c39a4483803a128c1f9872b032a1dbc16682c30ed20a5c0af859b15761dac329864b0c9a150c1ef8e950c9219d46fb86ab0d6a15a42198e6b0df63a9c22284d50905005e0e2841d002e198c1bc837f05e91df616082bd05721d2c00e83b51cde1c8c38e87890eda1de404e859b04ea395402e83b10ef937e60ab89d680a301446fc42a584ee0a926e8c15302dd275e0d4816e930702d401143cf829206641e7497f834637420e4c437047a07244eb40018002002407e495d81b60e52211c423083a11da02ac42308a2113c02a8022925f25fc497895d021a260a2bec58b0afa14ea7a3c1bb1e8d197632e857488a7114c8284fbd84ee3ef43694f1d88ca3c725e4cbc917b53e462b284928bbb1bbc2b285dd0bc21acc36484f189e2104c3714ef38b963bcc2754627838a070c12086269edb0ad41074ee98e220ad438a44a189423b7a770c10b02653ace1f08f90826706740994e9d85c20a32731c1851fa52bd60d082dc93a3127482246918aa215b22b7c1a50d21088e2d0856e82b30564111498f8b4e3ff2141c0e515e906be14181ae87b310c44e8415b82b60f62189c5a7131d0c1618983048c6f00ac8174605833218120e0c1c10c6d1f1e16b87c68adf09ec2b74e618b363db2003c435000d120e0df84828ec30b2c7744731838a070c084810b0e7218a43a845b987be3b820a7c53d0a8615140a7424d8c9637dc32982cd013a0684223824d02e90a762cd904b15761c320f5c29b03d60a72255c0292075092e132873883d707ac125401d803a1d5c39882050e1e068c2558e610e7d16d63908e210e7112ae1018730854b06847c940af813e395200ec7310e960074057904d0afa398a00ec731040600720d8c1a11ff100763a5801d0e6212ac0e281c3036218a41da83b30e621d2c255801d06e6426c0dac75d0e9e1c3c3a287210ec20c443a841b186e60ed43ae870f0e7e1d1439087390b4a3aca00ec01d03861cc42be8201030605ec0b781c5003a15e40e187310afa08040c182a5213e16c42dc85ad05860ed41498244803b1cc43a583b109561074211801d076611ca00ed09b038a070c203817902f606d40d88e9d003a3f7c0e2874507660a4c7e882450e6912ae0e184ab0b6a0de4100817b080d427e0e281c30af615f41328189040142760d09042a13702dc257904c9cbf0f7c80d4e0b838a) (ReplayFast.packedGroup 6 0xb40158c22810337740168f3a807f184c35c8a7e807b0b84149401d89ae3d82006c03d001a047c01f400d810200740068a09014a2ba450b80d70be2185c34940a5803a28240528081086208ec1ec86190be600140b480d9146d035e0068169005603e406d8ae081030074052800d14fa2a8425f8a0f16e205a4840823f167e1b7a01fc01d001a02042bf83f507f2163429d82eb0785007600e800d01ae00fc0c389fe807f00fc006801d01ae0a6c0f78081069205fc14e8a51149905fe01f84d707ea020417583f902fe0634006801d02820f0c28b8ef313c90a760068081024e2b641a88adc85372ba42a38a6c83df035c00e800d0822061c2b28ae9024e29b20c3ca65024e2b9206bc57f0b0e15b40bf818d001a00740a083f5030e0fdc0b787ca807f05fc0c6800d003a050404082eb007e161c2bf83f907f62bc452a8ae113ea049c06b856d105220bc17c881e81af2cd42b28b2e803b007454680d7003b00fc00681ef15ae2bec5248af1047e00bc00e900483df0c6c14e801d03de0a6a14ec02f053a2cd459784370aca073c30a86c308fa2b2218dc08105d60bcc178846d008e402425341ef8afe161c2b6808105d600340f78ae915a208ec2408e67146d07be06d83f507f6135c1208aad0dd2058c36c831b0cf207bc1c983dd07090d262bf85870ada0204175803f001a0fe41fb83fb078e26e44cf89c105f22b5c57d8a49047e135c55490830dd1035e2bf85870ada007404082eb007e05fc0c38a8102de0d2406b831a853700745a68a6515362ab40b48a30803b0a6c2b2801d15350a6e550801d87d6003400e811f05362ba4536823b01f50a6e2b286d114c901d632c86791281007604082eb030e05fc0b782f3001a06342c680751f7240d45a1826306fa3f341fa83f7003a08a414d437d81020bc417583f707f610842128475069e0df200ec01d07c20f6c42f4547824e280a29ec9b30a4f17c430b8f1e8a07033419744ff841a01ca27ec7dd04ea2362208ca030aca27fa184c45108e9035e1fc83fb10fe2212006c00d05d60202006c0d7139e035c0e884fd014a0c24006830d0b0e15fc0bf818702de15b418d400d8822020450189f5085e135c4ec89ef06a227fc00689ea89fb035c29c84e98872129a271c20d143512561ed884c86370fd41fb899d15560f741ed8874849700b455240d78636092c06b803f1491002e835800b03dd120e21b823720390c6e18d824b08db299417281bb086a29b451f8a550aca112426b8a41090237821c2c2f913750c6e51d824b81ae092c5508a71153610cc0de856508da12fc2418a8506362a04172838486370c6c41c4483954212fc0de8a9b092a120a25fc4d715191256224803f1501120e173846d154210cc300868115522a32236c48114e9092e12583eb886a10dc5a6424b81ae092c017808107ea0fe41758b350a720f0c06d811f039618642f980f902d228da125c0d701020fd41fc824b05d614e41e1811f0da1092e04082eb048200bc06b8b2f0aca092c37484f30826145c23c84b3091a0c7635d86c88497090401789de81af1704052824b02fe061c06b8a0f16e205a40b78aa10102161c2bf83f715120d44236856d1536159444440d784ce0fe40bf818707f6035c51b8b7102d205bc59a80db05c20fac24184bf092a280c18e8afb10920be442544bf81020bac422449580ba000a241c3f50f9a3e643e443eb805a047c07c85f10c2e072a06bc26701ae282406cc08105d609040178f8d039e3ca430b811f0d660fd41fc8f6b1445035e052841107ea0fe40bf818707d62dc40b4802d048205bc4f381cf0012036406b86110c32185c30e85f30bbe1acc6a281d9000a18dc166809d03361d8406a8883110213ca23dc3b707720a4a222c46510a5108e797828e870b11246f0434993c228ea19ac1a509f23ef2040c48307ee0d2415c82c1079a3e6423d8349058202041fb848305720f3419a827507760e121a4c5870afe15b41a4433589060fd41fb842306920aec222887b090611ec76183348847120c23d83f705720b041e680811d86108a241c3f511fd11ee15f82bd069111b654283c7151911167fb886888473c144db43cd92f20f6c4be43cb9d9605321c2c82510410d261fa83f7066f0cdc4da89ab07be21e219bc33710fa0f6c43b433787ba0f844d7408187ea0fdc0408954866b0fd41fb885a853b2cd41208a8c85370a6c5368a3b046e290a14dca7915aa08d4550424d923e139c48e424b885e10c4550421384c6099413f822a83fb09e429341b98b323a320b6c5031979057e65f824118ad040e11f8127162502064a78950803b21841ef8956802f1d2c175870f01021cd415e8727057e1d9415a873f1576194c3a585eb0a96005c00e81f31dbe195c3ab810306ce0f04211906d041d053e81e826482071c3c3a2805d0e410206040810304ce082c39f826904ea053a081c081002e040c105873f05821c3c3b281a10da6194c2a5874b06d239bc3ab8e3306a60d043a94103810212cc00b835504161cfc387872703420b64329864b0c9a192431f86b502061cec0af82b30ea61d940b68e5f1cd60f7c74a84e91eea36dc6ed41038342007404e8727045e0b340e281c3052e051c16185ab03721ce4314875107e205d40818e1b04c907ae1208c4e8373051c109829b0a7a15b20dac5d91e69)) (q (ReplayFast.packedGroup 6 0x12942e887f50e9e1b32252c7270fea258c25245d18ba224ba1e7c543079d20e612a829f01ad054e0e281528b67162c2d9482f916a228c13987d481cb08ac7ee834881c7038c0724827904e1f9a134c7d704d21f6a2e1c5c3196120ae0b487f0904f209c3e145479bf2151a414c8a704f21f72413c7d50fb210043f64239984e338411c8cb6904b22947cc88b0903f22d482788a6903b23ac48084651205205e13588c4901f16a429d480d87ae0d32098c0f10261202e39c80b48e3f1c7c40585e384f6178a405ce3511cd1f2e3e588e49003191c46445118a2239da3ffc7e1117e09bc46e47fd91a2233c7f088928feb3e642e847f18862000a222c44510a11f2e23288e68efb14343be43cf87ba0f3a109c11304251dc60cb87ca8e2b10d423e45558b3a3c72256c4df0ee10d162ce871483b312b41a240b5816a07620adc55502b5190601386408fdf0b9c75047cb87de3c9a0a5c1bf0295035616580d489cb1674272442b841a005c215478984fe39e22dac5b51e410a0e14182448e131c2447f42238fbe236c48188fd108e088c454478784c614e438742659bde09923c2c8e3116209d43f344c991be0be446e44c389861324731426184c2070c12e478384f6210a3c0c8e3123a09ec3f3477f8b3e26423becfa71cf51dee26b81c88ef324d413482750ffd1dde47f8f9911b5039607280d68e131c2448247758b5e14ea3b9c8c9117209c446b44a58d9a2072215c4a508551d860cf880a8e27237c46e88bb021a22522e8c7610e26166474585d112b5142e28580d8830f11bc0c342af848a0abc11647718542089a3b7c2a104860d223b6cdf71c090b6e2d082da83c30f0c289896a831b07440f081e703191dae775812f1e260c023b4c2e71e0d1d962bc858509a1114e4ce845310ea0f744cf411191f223cc1f0884481130604044811084cb0b4c088802301ae0394132476192e626044b08987021a24c23a7c74b0e9d1c4e38988088ea339b44eb474f90023b844b3474b821204ca3a2c7e711c609bc460411d8322047239dcd1f02d2310a39cc03120f91cd675d88da81cf087c07346f180521bc2398c853108209c4421472f8af63dea087c111021e0a4a081c02702051cb646c872ba01623ca393c727101225c474589728e4f04cc7cc881c8e4722b4451888f021a22aa390c91f201623a21cfc8ff2016236a006c00d073e035a36bc2950dad1c7e3ea87db04ee1faa38ec8b5114a22c433887d486070c0418184171ebd1c6e46388e904e22492366c801104e1fc4086882a8b6b1b342da823d18fd098628682608857121c215471991a6151448f47158b3e16544e445b38b0616ca35dc6bb0cbd1c4e3fe880f0fde043440645b3890e14321fbc5b307ed013e02781de8e233344659823918451c3e13182650e1b090c14a470b91b23e644794709908e191c466450f833206543d6450b8a16143c2154707971e356c1868d4e8a1b1444286842a8db338bc64845318a6214dc06c46d799ae0f0a36ad05f0a751b4e2c185790a751b362da8c28823b047406b417fa0be05fa1cfc39f06051aee09b813b01ad1a965eb851f17b51a063408bd9085a2f5a340c431086a306233bc7f51ec919166568cdd17ae33bc2b88cf4835306a40aac15502dd15362a6856c8c4f05a4307c5ed0c3105760ae83d68c0342241e945ed805617cc2ef8dfc8b83091c2ba45b9942617ba2dac23b047e33aa2c9cab5038d163614f81608b0f35840b48bf08a0705a421a8002897f37947c84497886a10dc64744858aca401206fc02d1f4200b406f441189ae249a0b8c47f02e10f467b284090bb10ca60f7822883b3076410681d90196125c1e8819108720ca423a841f0a0600647a08f45097d0f460c28439065212141e88583089a0e142084485898a3f8a1e8c18506520f442bc84cb070a11e21e8c185092e140c00c8f4101b20f441a98485069d0f460c280d907a20d4a0ecc32900e604fc0ec457f84160a3a25fc34f06a5076625f84cb065210e42bf84770b1a161c1948497008e00c421c8477089a046421d89f70966140c00d803305a2079c58b8adb045a124c56986bf049218740ec458d8a06163458b8b0f0aca2c722c6c4bf09960ca421c857f08ee161e14e849700624184039850300323d0409d831b06a60f441a7457f8652155e1dd8072897f0ca425f80728a070ca47a08503019a13342ab8388812b01f40b4802b012a3e0c002457180563e022abc379078211e22a3c4c1058503fe06d8169005601d42f780fe8a6b01f4040400b886611fc17383c709ae183c20a86670cfe002a1a1c15d06860222297c0d90ada0b4416144e399ca05a45e844dd9796332c0b48c22892f0ca40188071092e12fe1dd8478894f0d4480144978652138a229c3e107b621c205ac439065242347a0803108a60d441b58363016a01ba073c11501cd11b60bd8e8288a7421c8204345868a155c8458362882310e41948476809f013c02580d687f700ac0b48dd287f308e47d843f78a1232e21fac5450d49014640b88a31e5622d2006c00d00a10fae006845286b300341ac4385801a125a09cc00d02710df60068b22854700341514349801a38b218dc00d1c710a760068fa8853700346f441ef801a13720c8c00d1b790636006893a830f0034297417f801a14d206cc00d0b25035e0068190814b) (q (ReplayFast.packedGroup 6 0x1c12433c8670b46314a433c91b0b3a247242ec44300152126170802283e312040f8480b80ce0824011480180ce202a099c27502651f5e48f88d3109e1dde7ea8aba8ec3401c4e841a5834a25ec0ce8822834b06943b0459382d2164a3b7c0291ea11db626681528ed704fc0114757802a006c037473f87660ed414942cb85960b1c4ac41ad90862004474403d835a090c01e836b06ee0814288837b06ee3bf439f403d80ce00f20d6c20500ce00f4121831f00ce06b439f862902361d2e09781e08e7f019c1e141ad9bf60e8c0d647139d32243a0d6c20d035914460978848896312747f443578ae60d5a229c43905e90c0e1d18302888b33d41868cd4823b0474385442784ba1444740434b886a3994295432b8d3a23743b6889484c310d444041ad91d6240c48088fd0d9e23ea0b0c07d20d5047608e87ca82bf11144224153865611e20a0c15f1a9a33fc11a8c8e826f12c47f140d1810e0d2a056c8732016219a055c2bd084501ae3e88201081a3fba034c7130e15019e03580ad035a1f5c0338069057a0ae43eb83b5077604dc7208dd102a6109c20e826100a21d5c3a58f970e7d01ae0568141057e382c11780d1076a0eec066820d00d6058406380ab00d6047c10680bb10ba114c42f40ab826e3d1405542db9ace318c0b48bf4828302b40688209076a03342da880681a306b4056814101a20ee416d83b5094f08241cf42db815a388c10483bb075206b4824837b041a0b6c2538e0b00a10c066b38b91061a3542056c13f015a054613383b505c21dda056c87b035a0bac1798abf1c8206a476a815107520eec170876b0486054c1158e1f08420c04056476b85c20ea43a8876f076a2afc15e820508461dac133882520ce1c2a442c4370de5220643f8cfb086633f243fc431085e10b467f487d982633d46d285351af921ee1dd83b507720ea4133820d04120b6e385887b123a238c48d82db0a5311942944713821a3e64389410d913a2434460810d120d21ee8068f9911be239c3e5809290bb365c6c48ce70da231ea391c723114d177621985dc823b3e6408e44a785e6129a416c16907d1205e5d78b6b04822dea0b0c43902c1114e22988190ffe11120b0c1610169200e25a8fc082db200c0b6882c8fff0f7c1f089128f93229471288b08f171664201432990ba0ca23a2c78b0f9117f615c82bd052912e67f687450ffe17f424a84b8829310c40a445858af216121a2c3fd06891dbe26688168ebb015c6d6474b802e08343ae45858b0a1dba137c26f0e95170e2e1888b111a0f6c4434593805a164a2e1c5c307c20f744e3450b8af6142a43ccce51b26300c6d88d8690ef038c112487596a22d3c1208b588097257c6e2804a90e305a47ec486d90da00ac0178bd090db30a40168bba90d316c47384863802a32d2430ca8f02d228e2059c0b306c1217e6018ce5135a34ca42ec2d10449216e2d68f3c909700a402f48498c521daa420c4c1044d170e2e189ca88ab249448e83e110a50d8e42b885d1d321f12025c12f03be115402583628957036c17484aa907701042044345868a16642d189cc816702cc4c1414f829e0a3a419c49d0936226a0adc15b044912ae03d84aa9063110c50c482f9c12083a414cfe71f8d206677f8922902f0cac372415782ae0f52409ce150045142e2c1858b0b1e142a408ceef12be1032403c8a5201622c21dfc3bf11fd1fd60d387d79c2e05ba3e3c8d9022240aa3d0c46d04011de628f842f020509ae46088b104d61f9a3a7c9350ef2202413589588a0f01740d18dc7192110ae283842a8e7301743ed4735890207a2393c7a51f321eb2139c7c710c61f24139886c8e1b017405746cd909e3e64421408983120222320c91f1f3223a22e8c2e901b619022e1c3df138912561f084948b1b081c097427184e2224228ac8f311b2211447883dd1b8507a621a81e9039d14165cb824116c50cc6198882e89e72364453827711ed12fe21a84bf039509a61348f3089db123c0e544d18f4e2364476909d11e9098e83182628857160c282842a894b120431d426d91ee22f413688a688af1e843d8426399ae0c04775845704c5103625780b704010fae06c83eb0a290d76279840d09d90cc619887eb04da1f5a198c279102d0c4e6b68ccf04823192134ce4304d1099624e8e3c84ab20a447b4191972215945ca4161889e11d20a6c0e30455008e011814d019a02ec01182d3051a08bc50e8a87135a2b120a6c5910b020b54039820f06620cb426840239b92008a087cc410b8608d41208d1a8047008c149832700e6032c0638fb92062053439c8031168609942bd8f3d0526043c0f0414d80461c3208ecf011239008e1938073023a0a3428480cb018e40d47dc853700461a4416082551bde3bda011c3a70a6e0c9c03983b3023a0a3428482050196031c10690351f7240c413380570e7200c44e7802304ca0644108829f0456039420d8ff51e7e0d040b0862306260534408881907b6204a0a6c14d1f2e20ec1ed8832829b20c441b8807029a394c7a7431386ba238c1898fb686bb3b840ce82d90c9618fc1ae8f9713860f6c4df435d92da05344de425584aa163406b416180ae1f544528ee111590476193828104ce14dc1d983a700e6032c0639035023a3ee415e82ab02c21a4415590351f72058439a8073040a031c02b873906ba) (ReplayFast.packedGroup 6 0x35403c88e281ab00a40c5824103ce00dc0c78f55017e107c1aa83f3070603543f783ae88b7274c50e80bf01aa14f2060c09d0482063c0d08af50ca617ac33a80c10df6107c4e980d51e51107e2c4817d030a062c7ba86d1075e3d140b78de7066e2c7a1d7c3af1f222c020b6c2670da2125c16982cf102a11c457a88370c9e1a241d1816c87a3052418682d1074328145238a4f060a143453042e78a2e0b4c1678f4285ab28a4707414985a200a40f38037031e0b541678149039e37ac30980bb0d723adc304414983ce00dc22182cf045e0522168ca9d0b12160454b8a870ada2a3c2b282d115060d4448242d1821a2a540f38443037a002c545418f821a10c47a4418b896604340f381bd145e2d044fe8a61169221fc01b86930c22184c35c8609061a2bdc1828b0905ce01f42dd80db165504367aa841f041a1b9420f80b5031e04341d9876c821b107c21c8f5513ba163c0c5844f074210840c2841f13ae16241eb80b5031e019c10680bb08ba3d5416882d305aa0b3c25b8227045a08bc00a82bf08a61c84396836b06a20434034849507a212e220fc45b05aa0b3c20f820f099a02d44f68029143a14ac30c85df02fa0614587816f1eb2048c42383af15f9143652b812314950ebe1a883af158912de0be818502de16241688581059e15b412282c2883f107c58b4005824e00120cac1950f2e1d121e8cb01151e14d451342158cee08541e8449780ce2b3222dca87083f133456643f984822eda1e4cf65012201dc0fd438785d2036c539434d9bda03e21a1c20d00ce1fa218cc81911f102c626c8dfe80df047c1fe83c28093012418c806e808f02c4614802716ed008601880468033008400c4123886a048a19fc0b711710c0e18a830284931084124432f8b5a1a4218dc5890b090a6e4008072803300641a1424988361802115c17711e106560c98195032e1e3a0b8c7ff109d04ee285905f078502c6014802f16cd01e66d98f5a808701e41928c33008631fc1a88c751912323c5e284970245010e09d8079178a05c4619843905ea004c0218c7f07160e0c115841f0896113c058834d1e3637e423c844b14d20e142a884970dd61c22115c079027610e463f804313ba0e2a0b8c04301760e2c63f413b80f2010c094c3b308f101e65e28c7f00f22dbc6468323025231d41a880cd00860e2c1d9881c825330cc647852b0c22196464684310455048e03e852b02e211fc44683df069501e66478c8d085a2f140128057008629ac533813b18ce30cc0dd8e930c2218642de86590d3231fc18f829b18da116c01c830d007e3e1c752869b05fa04a409184b5096e02ec05e851b06aa0e1c03c838906a2322435783fd18ea15841e483e2827730cc2168e930c22196409d8c6d053631fa09dc42d061a0922021cc4d191e12046198c8f00862dbc2598f5c808708341938073186604ec6468c8f18fe04fc633804317890a7e105876a8493099c01c80290ede072c3798ea5007e066c308859d0db641ba023c04700dd04ee09d8c7e816b200405a413b899a3bd440083bb065d010e0668043207e31b2021c33f1b9204ec196802d1eee184430e80cd14d22a9c01883f9187e0c6c0218b8d0aea07cc1238249041e0e6414f82b510ed0cfe0168f770c2a1b0c21a84b31bb2313214dc30518ea08ae23f807d111a0d2c19f83df1911056e42084c102b5060e210820d002e1434789829b045505ee70e8cf480d7060c0bd816e809b1f44206804d00d518ae3c188528baf3d9c5a045498a92250c16088568a930afc15e82b510dd08662a482191d91116e5b785b718d90fe61918a1a862f376c03e8f3681c3019c10687db11ca238c46e819f1e99014e652820d0c56340418b85d7170a00a41fc830b114634b41868d2508b6014c6978f7303ca34a468c824701c1175e405831687f318ac68083f9210a34921fcc863045e00e4014831700ce02ec03085d70d7a0fe469684311ee2145c7c543f9862e18ac1fc8d0090c70c5c3158d010176409c431431781763474622823b118e34b44008b8511a20c2c18b8d2500723fca468c8c71a5a18ac680820d1145231e68e8c450c5634044678b85118e34ba467c04700622212463c51f0862040c6944885864e01ba431c3f91a5918ae46381d1170a218c3158d2e90c72e1401b820d1a5e218c696888506161b92431cd2f170a31145f2907b048218642f98862910b02ec44248c7819a349a431cd2b07f634a21fccd2f040a18b412382531a32329443186110c6a0fe4622462b9a3a02ec31586190baa34044f48c448c5710dc014862a90c71a4c622480f804e090480246c1889e0c5c23a46bb90c602ca1cccbeb19820e6430c85df005a31646a481691e6a346a1ccccc117d614ac6a640798d1605d403c8398807f10c4749830d007d16de218830d00721dba038c509101d01be037806700e100160b48004816b40fc05a446b885a11ac3608dd8810f021c35d414f8af616dc0a748bf869a355245eccd7025e3bf2291c5a10a4522ee02e87a889db10d427648b980d63712451c4390611226e1f883ef13492246369856c911b00b455e8f5291173cd4756847c803b0ba400e48878a5206c20dcc599110e06e2444c6a302e63922443c1731c7d21ee0ce84f904f62bca2f2c19b00ba168413d905d1ca901b604f86ff00da1792382c19b00ba))))) (q (q (q (ReplayFast.packedGroup 6 0x318c6118043014a3ddc30a86c318c2172c6214029886a00a21f8c3f1029214121f8cb731e322d6a1f7c3db11c10fb62d385990efd01b6085819b00ba01b21f5c46f04a10f460a48c2d047e33e209bc13706d620046fd84a6826f08341028136879f0eec6e443c9898e03621e0c4350d26159424743af8c2e104c2e34385805e0e121d0c0750bb229ba1cecbd9178630746d68385181d0e4666f8c73070b1a4c30c85f30c2219e412090051b9e0f7c6e94149847605221bec405036d0b1606780c901c509ce1ce82c4849f142413941e584b611640f2801b049d0216042880286e702142b34363810a3c8a1adc0851d990d6604286ac82eb02140ba4357810a17221a4c0850bfd0cbe04285768627021435842ff810a1aba17ec0850d5507666bf8d771eae31c207dc23b024e03ea014c0290395070e0fa8476810b070c51081c3140e021483b8a0c8387070c0428b1903b22c4217dc16905cf1a4c120860e83b341c434b86c50b962b1a0e1c34905ce02140e18aff20f219f434a90711605070e173831f010a0fc41f68351060a0c4c1ab832f134e0e0c0ec81c320f21a0c33e861b0d2a41c4548869314b1070e1d483a715de0bec55881c305fa2c9c21c84510a16422423984c307ad0bf61f983f108820bf417f89f300663be2197c3a3065e0b9c042835107e226a42b28b21152241cc295435786a2226c1a883a306ad0c4e189865a86af0fbc1f689aa8693021417383f31eea19a4189c69720e219fc83c8b2085f70fcc1f88fbe85cf298c0158b3b02d2298c0428a99165a09047be907885a709043134085810a2d2a165cebd0cd9021654f8a35008614ac308867907222cca02fc08500bd097e02e81451d0e04b2029c07b00fa014a11bc7651bcd06c60d88fe5158508d61b38e7083d710d473281ca812f0ed415f809681ff341c5ee8c371a0a03fc684411599da05a4615409785d6045404b83b305761d3c2d6856d095a0b042a986911d120a44094874f059606543da8859129224f43fb8939116a1f3c1f78aeb0212194c0ba809f013a251c4948367102104a63888129008608d41cc4129846e07aa08ac11504be0dcc1bc812884bf16b41788e89002e153422882bb1c36101c0bc8786822b16b42b682e70576154c1788e89002e15345608e1b076620bc0fb81150e1e077410740979d12005c04b82f31c3616b42b6855305e2153415d83b31582153c00b829504be11440ee82e7041d097e3be825f003e07da04bce890b5a15b425682fb05a6198c1bc8367012e0c2c23c42d385f60b4c16082bb0aba0ecc45a830b04d20d6c1d1836306262fba17dc5ad0ada153c1788e8905820aec2ae82fb06920ecc1484349802e1b543f988b5069213741898bb717c62fd45fb802f08ca1cd2189c3131ad205a463243498f8a15242f287948627137473384810e750bee2d6856d095a0aec2ae83b305221fcc189834918a2043c43f82fa86932fe41fc8bca85f7029444584dd09020d2a173c3790ec90b4e15d8e9d07820a3a168cc5101e63a94292408784a612b202fc05f010d0b3e02f8838858b017c1f5414d80be0532071c05f01c5039602f80e4830f017c0c3400d80be003214ec05f0a61013e02f804e82ff017c0bf427380be0d62128c05f070904e602f8138849f017c1be41f780be0d220fac05f053907be02f81ee81b3017c06c40d780be035a0f3c13f1091063e1a08dc483170ccc1e741858552232a088c11105720612088c18511ee23d447c88f3068a0fb40af81111dbe1a7434f86b50552232c16485450ad615a428c8802830b23cc46c818500ce40b47cc418591b223dc47c88f30f4e1404338815f0fba38640bec3db1de223c20b6c8b5116622ac36788ac829308f4021414583363a3a086c7cb11b1035680a846506ad01260188048818310e436040a1833638ec771409187b2185c359823b0a3e15941ae40798a3e010a02fc0c101aa02841da8f45023e024408682bf057a017c0a281490b86147c03c8a948293028408f80d5028a2a3c52b86d1163d051654e8043166214f206ac22f018316242c8858102fa06142c782cf02de14ba050c091021a05f40c282d3059e05bc02f880504e6035443080c1031e00b459b8b3d01422c7a06ac10d141628ac5028a1f14660f6426b825121010306086886102d2063c0168a5d0086294c050c1cf0a3e104202fc05f14f628545228ae315ce2b7c0c7824110e1024602f810d1545017e168805f059e02443b58a0081232d240488481159d024651980a101222b3a050c123167902460f3818f021a2d140148037106207dc0fa8b1d1d26184430e8ee50b7a0b14585830515f20b942db8f8705f6052c084819b168d017e168818f021a017c04889fb00522d042eb81cb0c2a1b0c08686e3166d024608682cf0046047c03cca5d0da22c9202fc2cf0ed60b4402f89db0d2618444fe89e303ce110c00e89f080bf0b440a4830d00f20e8401481e7006e110c0c78267048241ec30886190c2e184c30e85d50bbe1acc35c8ee51dae3e9423480c100be04840928a1f093a090416280910fe20f240a280a10c5e18cc0ba8ab9049d03062598f6880f3052418682d103ce0b4c167851708ca147417383d120f6184430c86150c3a19642ef86c31dca3b5c149826705a209040f38037031e1bc404e816d08b600a416783b50182) (ReplayFast.packedGroup 6 0x14c1c341f7886e10d46cc41f5847e08f461840d185ea10641a380d107ad07662cd86f9203506f60a38ed883330d441c1418f88221a4a0b3cb051ba9059603388490ea1055e306826882a740343dd886a824b13dc29f84e10b2a0bf47d7412186a2037208ac389031e0e2a07cc8eb11761f7a07bc55b03e90376266815307660c84054c4a70715029600a84dd014709040a480a4811f00ac29380f701163d1a03bcbf317e22fe41c28bca80e31c7c038826880eb0b3c0a6406f92061f7c2f288da807731e46ac8d871742363c3bc8d92806b036415081f6802300d401d80111b4633c421b8c0f190a05a46c58305111a35e2008c03b006a0c5403787d1060e36b41ce801118622df467f8c9d09ae06f401b80a301b60ba403e85c51551004618a8035007601bc1838011073a36b414b830900ea0d5403b811500fa0f1c165833a80ef00d41a24075806a0c0c173406f807600d4024839d062a00d401d8011072e012403b8dad07520e8c06e80f9022a01f41e380a9008601bc06d816902ae01d44cb88210bb2017404740a9878e01f426b80a9071e19f4333833b06aa0e0c63e41158722361207cc03500760e5c024801100ee0c1417340dd96da2ec412080db09ae16e41fd40a989ae036c83a8ca080ef36b44408bd919f630c45be8cff02d2036c26b83930d0619ec33e85f50bc21ae4333869507f603e409280770147337c1828ce880ef01f41e384db011e0cec1f383e5081e01742738f4d08cd01be60e804302d2211a01dc035062a305467b8da91b3a135c0088c871b4a090406d803b072e0e4c341861b206e0f645d581e71ad100ee06d82e919ee00b43e883071a262eac01b86930c22102469e40358092004418a82f71b5a0454174806f006a363c3118ce51742364c6018c79161a21fc74981bb101e135c06d861113ce1b4443c85630abe19e40b28167024214641c9839b072e1a3434487d106920d6468780bd00ee00ec05181f9015100d601a8bd118120e145dd40359b5a00d4219856501ba30a4271888b194d03762b2901106961204623403599d6010c01a8d3880df045418a8dad00220c14181835503b20664037804301b605a41d081691b0633845cf8e930c32177c79a8d2e80df0bdc219856501ba01bc808834b09023112037c56509ae10cc1748b75184e33743bc80db02d2331441a82e1045e08e4037839707520e9c1c982911b5e1a0c1238c970b9a3b92037c4330fa2325c0de844300de370420a406f82d2159435985f10d2e13ac07c882d0a2e01ba0ccc2f70d0206645e780dd17b506660cc8bff16b2306c165833883331a0417b80dd070a0fca06ec56509ae11fc1e383390cd21964359867f0d2e1afc2758395071e0f8c1f3848d09f203740cc84fa83b30ba46d682f703b21a045ab8c13177e305c5128bd517fa41ec40780db0482135c0dd847f0c22186c2b1855f1e52181c33c8121087a10fc1c9839b0d160bfa0ecc2e903b2220467a8c2d16f233e466d80db09ae11fc03e8f750cd219fc1c983970fa2326c0de8ece83b307645d68d7f1b4e0b2c7ba41d98a56135c17b86110c32196433c85f31eea07645ce8c71071a203c368895d1ba6092c73586871f8d045608a8c0b1902367c6c38ced0d260c1418186111aee0d547734115862a00441a6835d022a0cf41828cd9173635ec63782d31d250cf663b8ce305f6363208ac31500220d341ae81150246338a08ac31500220d341ae807d08fe21fc6d6812319e604542b2830306aa0cf433686690cb2178434b86bf011e0fa405d83fd071612cc2464303862a0c0c1c1435d97a630046088bbd16aa0c142b28091048241ec5fd8bf10c2e11fc35983c109060d742328be9048625121f9cbbb060a2ee21c6c38d0c4609041828c70871b33941828cda860f3cfc20b8306869b33bc6068c831b360bec6d04011862a10e4227845308ee00441d38a10868b0c14191c2e719d10c266d5838519150b9e6cc8d911b160e1463e429797522db45d88385175507ae1a28402827b10cc1ae84ef0aca135c6c340ff875201a2040c5df0be605a41a64035963600d409e829701fd00d606d82e9090210d403d802d039e380473381e90102184430c809d0b2e189420485df0ff63cd42a2816902ce05942b486f70bd605d401a80c2827b120421a802d045e16d409a81eb0c3215742ef8f3502c63e7a07fcd99005a0e340b48d9280bf102c6ec400b80162f2c00a800b17e62fc41c280a48017085c19180cd154e02d4052800b06a2005417380150056036c26b805f04823dfc07f816905b6110c3b48d5480bf332c6668c93198a06f442e400b842e0294219801500560c8c0668aa7016a38ac20c841b05ce04f466584dd199a324c2b28847037a110c41a800b045e04a46628b61060a017c4068e410d0a1b4c7ed84ac827b135c06d8433005609043498b291efe184430c8615023e05a432c86790bbe1b0c32f895d027a0f1445f42e78b0e0b9c6644217802a35940528d69070a333a052c0151ad633440178d6d17f2348c0b48f32802b2edc6118c6118be31940918c5d014a0d4400a40a598be13340524015976e029462f8c6518462edc63083f3024631741828c5b05ca14ac308861d086a06ec21c830908a630dc00a84490aea310c123862509021fec3058297042e134c1168c4e87e70c7c62f40a598ca)) (q (ReplayFast.packedGroup 6 0x5c262817f1cf211b41b08201069e007c15783a90e4505960088029898a083400b8187061610e4266847713aa02d483084b30aba0b846d682bf051e0a540898165023e034c0148ca719d2124c35f86c705a608f45a88b7901022d6a11ecc9504790b4e66a8c2501022f3211ec2e508122f42014c0291b3231f43688dcb1b3a05a460740299b5a157421a84930d7e1b1c364861b039e00a443a823d048202045d6423d96ca2d7411e8b5e8053157424986c90c3600a20bfc421084a106c0bf89f68537097473a803905350b2e0d18c9111121b62153c35b0c950a6e2cd82c70c723f1c43d84f9085e29fc22084e10d6e1ae42de860b0a821a6c24f832e852306a443283c71d2909be6738d971b120e146c7424b98522eec63d900f188d07266d38bad061a35d20b5c385180101b60e4816b124601b448d82910496008c14d88b309ce0fd4137429b839201b448d816b12460a443af875b045e128415388d483930a440b5892303922392148c8510496008c0b5892300da246c15c88e505221fa415e88b3066a0ea4487429190a2092c01182b911ca01b4338891a84970a6c472824b05722142125c29b11ca05ac491806d1236092c200826f85522352125c29b11ca0ad445941c980da140448d416b80da246c15d88e5039216a416082b310a223540a38691122a0f740b58df504950726036802312360afc4598ec305762392036c90103921ebc1da83b307621fa401188f50746243c74c806d11ca3ffc48441c984de0b5c14883b30762072214dc3b30523402c48d426f841223920e4c02311ea0e8c0e4425d833a20a4575416b90a2065c0b582bf11661bf41da891b1b8609dc12dc3bb0045092e0cb83dd1c5109262958e931b2908f6172883a8473126c2d18edc83a700dc30f81d28467151473c8e2109ea08448008312825333fc0218c1d0252047c09f8d6d029236a405a816901ba3d8c6d14129983a010c0948da902d208cc6b681491b463f6414d80dc8467204c094c32d1b31037621a902081a304a4068823d01b908c613c8022843f17943f341fb876221120f2c3b111f1072610683430e2623920d5c3b3004506a655d88c31cd506962238ec703f5067e1da88e282af055c38f41899db639e20c1c56520d105e628f8cea803315ec0f24013802600620b9c4290491059620b8182829b16a444841458226109a096c21d04b9038e194825b00690376119823f184103460218399046204a2050c20d0aad02160bc81890299008e01180a1113e02140d240a18406008a042c0d1123a0ec4011814511ee027405087eb010a249401180d1123a12cc2cb80dd0e09028606883b51239021615d802381a224741d880d1123a008c04b8902804723dc473808512421694068891d076a1fac0ce82df0046240c473808512421694068891d06f60d9c3d88b391215008e473808512421694068891d00460ed43f5819d05be192c31f892511ee02843d880d1123a06ac203857b076a1fac3a88df902ca015c0d48ed5122e09bc46b83cb118902164738903010a0346071812d124a214c0b988d7033e03420d2c2090f61067e20082b5116905ce07183fd025a11541548e2511cd05161058920825b402c15d88e681c70ae4068d00b11cd021648e83b1076a0e8c3f58911041a23dc737885306f21ec4036890b02ee245c04280971249008e49288e710a6248406880e311ee051403387eb0046065c3b0812c810b2aec3298649010a39aa0a2c92111ce1ec455d90130ca6242c481864902ee0d9c48b8e6b1d6a083a071c3b101a30344473402391ce214c01180d1923a11547124023903a239c49280d10f620dec011890b01c604b6102889e81c72aec3298675160e0d4a042c33306a5008e47380d10f620dec490859b033a0b1c08f8177122e0f7c2a18abb1d2e0764329864b1bf6021426a8603004635640e484e3203d034649088f7023e01740688abb2026194c485881d0bd619240bb8657122e227c7358333208d028605082bd0bc5028602e909102e60282068c86708ca247478586a90caa03440cd80e31cae1f2a071c0d108ca219c48e8f0b0d4617a407140dd85720344232805d01c6179c2fd819b07462444085812d056a0372071c145013a080c44f40d181a21fa206ec6fd103e057c07880d18fd611943ee40cb8572209a063d065114d02ce1d99022802302cc008836f11f60dfc475820d0f520ed41d187df00da23f2008c0b30762004405988eb041a1ea476083b500dd02ce105839e80230edc00880dd0b6a22a41d982b5073d004611c83bb1b9208e4059819f20160eec79f86d300624154122824b074e106c2be801100e6421c06380cb01a2038c1e981a507ee3f3a0d2c97712ea0f3417c8d6e833f02cc11c83bb074e3cfc20e803100ae15f4008829120fe16d44a687f9128a254c0cf8fc50d42198418782f91296421c35d40b3876608e41dd80b312a237242da40b384720e9c1d989a70776208c79f841d0da600c482a89b51332015c2be8011048a0a4483f89b10b2e0ad40d2897b05be09bc32789650cc2087c18780b305f2268a148c3cf04730ecc1dd823911fe1b4c82a82b52016091410881a512fa1e2c34e863f057a0aac4238f1712d1092e80582b512dd08e61d984a7077622a407c83f083f336b46318d5317260b6c6908bf51ac633340518039037e) (q (ReplayFast.packedGroup 6 0xc2019c43105a500c6019830b10da083455384b3009200c46ad8cc71aba353c7d681bb08623ddc17286110c2e184c6af85b50d661ae403b8fb509d901de6af84130dd23562018c20d0e5e00cc1858aa70eea081c0188eab06161cbc02b820d0416008c08c8457204a167c0d184030d4617a4061809d04e22252019c2070966019c03b802d19ce00cc653407780ee329c69b8d3508623ddc6dc863a80ef00cc67384a51b2900ce0198ce908d610ec2218e77193100ce2188f530c2a184c36186b91bb229fc304803280d318ac3e1406797a230245dd816b1805019624c86f480c31cb41da902c80ab12b42b64045886e063a020c0a30029003e21b80dc801b0414083800e8013051c0ba400381760034004804100ae0824022845d041a01b406088a3087240cc84382051066277421d87511a1a019c02a806500062f440308c2880cb3024021806182d2210c3e1819d024e3e4a001c0bb001a0104104804508ba08340368009114603046869033210e10e44ee843b040a20cc02a875d086e072c30c85f30baa177c42580610482000c31b8bde80c302ec0068bbb0dd6311a001c06d08ba049c00186e517dd01566018ce51b26343c0018c78808b0034020820900ce02ec022805500c2300c67282491f0e18446b7861d210a343c7728247051a08bc42f4061801a015405d8061180e33a44158c7c80c300240208057001a0824022826700aa1d44106806d00c21c2c23086cd085a003405d824b09c605a409a8be71802302400e861080c30034004820900ce083405d81b310b6101c2d88319052a15941178c0919d626b469c4055801a01546ca4045817600340208057008e16d401d824f038e18642f985df032e011463d8c770ef60052022c637038601da020c00d017601145a9804116ee403c5c34041801a0834022806d16a600245b38205041202ec5d188a3018210e44ee903317022e9c5cc843b210e01044198b77000700ac21b8a1901be1bac00181011c8e2372022c801001a02ec0228c0719d2365463e87f102d23642022c801001a02ec02a8045180633948078d32808b0024006803100ce02ec0308bd11852082440988cf110a331c0228157045e17746754061801a200405d824b10020154006800910da3ddc30c85df01761bbc033881317de02446044055801a02ec6028ce71b1e140c63d40339ae204bc6884009864e0c2c00680bb040a01540048c7d16ce10d47d186f3187200e40978c6880130c5402a800d064e011c10280bb00122e945a9852b0c32177c3778ba080130c2c00680bb03ee072c37980650c22002401980391a1a049c31a8d4f1ae6077c1298241048e086c6a14055801a0c9c02380bb17a230a402a85d30bb61bbc6724055864e00345bb830b0176018401c831519a500f621084511f11004e80384ba801b0814006803d0a6e145c17380e106ee0834372826100ce0824009822f051a03346d6836b017601540798511021e1494168848105ca00e45e482151d5e32ec2b2839880ab033c064820d058a0b3c072400d802608bc1738377041a0344162800d026e28f4299852d0069003600980d1058a071406683f1019e0324104822f05ce0d441b583770166019c1798167001a098c04480d700aa2d842698069029213f43c284450e42402c1f74069819a004c1f882e706a200540fc80a3030e2f2c6628cc90ae2328a006c013019a0fc4068822f05ce0d441b583770166019c13482291fd6005405284d313ae003405180ad0c8a0c3466140559c3605344b54053878a40e424a83dd10a9004e0668dad016608241028013078a015415e82bf05561c8402983db02e1014e106806d01661c842cb82e706ee1cb41e2806900ce3fb4070835106d602ec43e84610276213c47189070eb21f9c469889d202e1f5c0ec80a700a613640e087708277165c2a1900b1da6210c0d68e450dc23d9400e85d880d310e451e853300d10156059880680270b9c1048351002622bc7bc85468027081415e82bf0412004c2bc82e706a202cc1e981728027032410482e7016604ec02a801302e504ee17382f106a20ddc05980670b06162c1e984870ea604ea02ac209016601540b9c84d0e42238448987ff1c4901a607b847480ab0b9c17882f301920d441bb80cd041a2c141ea818100d2015423a406985ce0d441ea818102e60dac1bb80b300ce01a4141853b04c60782034c03d05020e9c059820905ce0dac133837700d100f6066820900790386173836b041202cc033820d00da038480587e7120e067482142e784120e7c059c20906f6019c05982e685eb119401142e785ce08141c0820906e20dec033820d0fbe236c03690950ca6194433a86cb11f6226484789d111fa0eb440e42e787020dec47542db8df61974702403d80ce00f414a42cb80ba0b2a0aed08902b90b4e2168ce8855f01ec7628faa851f1e9439c88d884df393c3398e30849f339c6758ce3198e1de4614423d84de31ea0e1c385000a30020cbc043181200146af418799da30b467c8779199505fe29186ed15d505960cd8eb8822f06840cb879a805310e423b401f8616007c274801f040e18b41068017049d007e1068017098a0fac21c830b099a00a42d581c308ee113c0b28353012e160c1068017098a05fc2da801f12d60f0c08d8117055e082c38e401f816a15442c19061041a) (ReplayFast.packedGroup 6 0x16624e809d059a068c7e28f0304ca296c0b8869d0d52016402d8df71c0e111c240807b001a052c0a181b4801b0dcc1ab8ee5001a18820a1c09d028e050c0d24025890201ec01280630b7e173c312860b043207c20c4c3330471059e1b4802c8267131c016413186ea00b2088c3e11c621a7c35a8df30d3a18fc3548599059215ac78b81471d3e1514323808b0ad213640e081b706ae026c15740c98ae63e4a00fc3bb003e0ecc09980c1a0161f9a00fc3b3003d01c60858110803f007c02e830b0582059c06080af11c609d416c864f0bf604c200fc3fd0616402c471813300ba047c06082c102a602bc11780c9003e01c400f85a9040e0622038c26700e10626758809f013a24b4019892a82670eec3ed40c981e20b2c2d183a720ae26144c4810b0bf2424a060c2c11086402c16080af10e621ac06083bb0f9a01743e6813302160e9c44140af857e22c415f82bb0582157406490550aa202bc1ee87c88193152478780c8815f02bc787893e82fb04dc05483511b8905be089818882ab09ec12e40b3834202ca095c02d027500662c58018825304a45d8406f80de0412088c19b04bd036613980d881ef064c09540ab80ba06e2053c4351bba0ebc7334075861601ae15e803104ce0eec16083b500d6008c03680a700ea40a40be88f8814f008c1da819f00f2037445882a50342029a03ac0d50346061a035c06d05ea0b040884031840e069c0b78ef100d60af40aa83b5015603dc03a825709be109401884a91cfe05e6267802c806300c472c8353029f133c1e440f7829e02ac15e80f70a220a1c1058267076a05748338824829f02ac14382bd095201ac07b814f06c20da40ae90671151053e143820b076a04bc0a78033073d02ae10580aa8103124404086c681ef132c0aa82c11de203dc29c802882ab069c0aa41719dda3d6a0a9c171201a06b40a9413d85c600d206bc19101ad01e612688b0808f09fc0234045844a089c00d8f4a805f00bc11e8179038601e2017c5b5038a00bc6728ceb19c6339c2178fa50dbe17cc1fd8066805f07142da802f008a36246cb843700e6047c5894045886207142da81bb005e073430b86b3008a04f46c541c5802a010c63d8c770ef630a20bcc17919cd070e2da823d086206ec28f8d57070a35620ddcd8d1b263f640b4806680f301e400a417982f2331a0dbc2cd013a0d220d9c1ff027506b60d080c082bb009c2bf4117805e02b2001c003022d005e00b815c832f000c14740c78006031a0cac0031f39054e00181528173000c05c4115800604520c8c00306f9063e0018756830f000c3934181800613420bac0170b6505ce001850e82e3000c3dd416b80063bea0b3c0030f2d055e0018c548277000c107413780060e2209ac003036d046600187aa820f000c3ce410580061ea2080c0030f3d03e6001879281cb000c3d240e180061e8a06fc0030f4d037600187ac819f000c3c640c980061e52061c0030f6503060018798815f000c3db40178006005a056c31d0e29014e0298919092a244a004c2c90011021e121808680e7000c039407f84ee008a013c20b11b2402c47980af005a0dbc1bc82d7000601fc0568195004e099c16c86530bd603e406740af805a0de400187bc815b0ed4395407f80fe009c14380c080ff402c47981ab0a2e17f4013d00b048e000c0648027008e23cc3d382c111f200b41b782d70a2e01840d08aeb0c9637dc32986750c9e1b9c34485fb0caa12cc10387430fba23b444b80ad05b5009e16b80c90a2e0184013900b005a000c06e8e79015e07440d08aeb0c9637dc03f80df1336381406140df805a0da44cc407f86f20dbc03f40dda01623cc06482d70a2e0184001819515d6194c2f5802d06f20dbc07c87bd019f1bfc4c940c9a01606ac47940b1899a00b2057c7c106f21ef2013d00b005a009c1b788f2808f044c06440278a12009c016807f06f2011a03fc3b50061009e0018e1b0a120b5c03085130046168447c807309ea091c0578163019e1c5c3c887bf033a3984085887b04ba2bac3da82d5032200e4327864b055a009c344863f0f7202c478485451e2a0a6403f8386819f000c03981a115e63ef40c882bd018d02be16b8061078600b41b7837900460b5c00181950b422bac32785fb0f4e0b5c0018195132a033473a80af1035033600180f88193012449b40c3840e24ca060c3b5008f0b5c02340bb86f200b2059c1a3033625c41da8808815b0a6c1748f08814f15cc0bf40a5977e2fcc0938b5681430d040d4891281230ccc0d440898c8637c203bc1a10025012602483b9057a08343ab8077056208940248113041a1d5c15e8aa7031101de050807700920af41058051040e051203bc00b0059012627f832d0059011e030870a80670da43804031870600b62598067006200b46748ce516ee33ac3ae8f910d8e177c02381691e6a329a016c067005a07dc7a986190bbe00cc02381691e6a34e412085ec806700cc19286230092145c43c40498066364c6c8806703ee3d4c308802d037612cc4ea8029004635bc21d82e51a6612047d984ec808f00cc05a8047096631e46148c7d097e010a019c033096636546738d35090200c47ae8ba28067012403380331ea618543618323096637642498d330aca34e2024c03116ee30a40338025064600cc25984e300be329a018c0b5053e)))) (q (q (ReplayFast.packedGroup 6 0x96c84987da81cf0e9c01140bf829202fa04ac5170129035e3ee88ed02ca037a068c24501a20032010c231001900760108341003902e605c8d98819b1004063c2b50019014615f800c804b1b9c290400d801a0ec40068025114a22a41d183b51ffe0ecc17080c700a20952041c51905f90096012800d01ae040445385e501061f52063c0c70325020e1da800c804b0ec4006c10101ce009c00682bb116d0036073888f057220fc45881a300be127404e82cd07c23b7c0668aed010638dc34e86a9085a023404584891bee18fc39b87330286381c223800d088600dc3ea802507760bd2071c0e301d21812073c203100d038e718869f1be6068c08880ef1c4d019631f85a31d3e151478b856b06c6191c2728e1309b2019206cc171064e01ca06bc3b31169025e1d183b305760afc04b83b50582088a066c49d1d6502fe617823f19f902c67d582b5016102e663e8d8b1b2a2e943bc8d5c816307cc01340af854e395a055c19d05ba193c2fd8e5d1ca902a613d810b10f63c247cd90968147017c2cb83650256396c1af818b11c10246280890706ca04ac72d835f0122244a04ac2f500bd002e00581b28103002c0be406d801623d2001c00b0005018e005819480bf002c0364055801607aa029c00b02290146005816c809f002c451404980160472023c00b02bd0116005810c807f002c0c0403580161b92019c00b131500c60058478805b002c23a4027801604ea010c00b026d007600580a8802302fc768400b802204c4058800b015e018c0088021005a0da41058207057e0af40a9801d00c2409436e873107da100c1d4869d0cde1c6c28084c91ca100760088207041600b41b4802100c603fc00e802f00160af415f820b015e018c00d87c68043007401083a919ae046c05780630b1a0782010c021003a02ec0578063003a0f0c0058e170226088400880e7004e098c3e88369025a1cbc1094027804e008403180af003a0f0c0058e17008e0044383830106a20f5415f8052804300c401082bd00150086005803300e6088400e818f0022081c0a2821d0042084c397835101ad00ce00e80af00c600cc02980350236335c2c683a903c100d6057800b04160184011822f00c6004401f83c3023e0724016851f06a200d201fc01d0022059c1314033802200cc0168351098200fc03180af003a335c01380230966082c1038153131a1c84022900b0ffa210c39e87411e7101163c0890711a6213c44e82c9094608ca01fc063006602bc01181d10416081c0a9898d0e4200fc48388e3113a381431880dd0ca2412a01fc78b20160caa01acdad006900ce00883691d2200ca01ac0351b02369460c8095191500d62598261006a32b40bd805f17ad00d6259873503d211fc696401d8416081c057801d052600b4008836904ce018c07f4031857e002a00ec00b0486002c13f80af00c60f0c314858d00c602bc005827f1fb5006e01181971f32087c06e400b8016006c05c400b840e0074005803104b2006c05780630e9500c600e801b015e018c6eb83c2803b006c03980af0afe0cc40b880c701a2006c0058063008a3fac15482b1040e04d4027401b801602bc27482070036082c00580af0afe094c133815d019a04bc833401b841600b40bc804900360b0c103800b098e00740688054803b038c15081590319006e00580af0566006c028804501a2033200dc179040e15740058031023e02bc03180111582379c2c18e8109d208dc01a80330036066401381e3087600fc02a801d07a101560318806803b36b40a48055003a1a940114055829207d467f401d910212cc6e0849301021afc60f804318560074617403f80c606646d6800b025e12cc0b88015007e0c0406680a302d222046678317198900c6010800b805a00c4057806300220da410584cf0e5a201c00586d70e3e034402a80aa8017018c018801106d206640058e7901af0bc40ba400b899e131c01880b100c6082c403801106d2012406881ef0e5a06640578051095a056c02a80d900a6002a05dc057005d00c60588030817302bc6df4031815e02e401885fc817302bc2bf80630172082c36b40b9815e15fc0138207017600b4057857f00220da428882570416044c26384cf054602e401a40bb840e035c01680af0afe095c105811300220da4263814f099e0c6c15180b9817202ea06bc20b04ce419c066c0af00c622d44528471116102be10580ae817704e406b40af819a02bc05d806307761cb405587210f0a402c2cc88dd032e19ac072404980920692005c00b00ae0c02066c0b1019a099c0a640af80c608bc05780630176041403180b1026641fc05d819900221dd4178842a820b099c145870b015719040558f990b36241c3f3870d01b902ae47187db01560392066c5af00c60b043488515003e037480580e48177059c008406381760046008820b11b60ed40824011841600440d680cc8023236c031801104ce00b47cc837f11fd018e103801104ce018a0d6c31f0059069e22c8e76807f12cc5f68bf5007e2f2a082d00b11fd018e46d88eb020a226404e89a12122008c00f8904809301cc01880488003000403141a580621fd20cfc23b0b25064e0398170832307cc1018b1503d900be0b8800b064e02d4017400b801605c65ca8b7317062e5c00a86930c2a1b0c2e58b9082971bfc7ca85b70361) (q (ReplayFast.packedGroup 6 0x13c3e180cd05521f62027c2b9008700ac060803d809e0ecc01e8042809f0ec43ef805f019e1f7401580970fda404c3f0836702ee04ac3f2801b06be21a419981a90f85010e00d87dc807b0ee415d83b105520ad4065402d801a03c413c80148053044c0d7814513f20c9c0c78029034e04f2014c2a902dd0046008889d0762004444e83b30036225a008c0270576228415c883d019a0aa44494005864a00d4016822f009e02d40028043002200a45ed8bf916b2304421a80fa8053013c016822f006a001402180b500522dfc6688c9f196200f46794029809e00b41178035000a010c00880b51b5a00a46c681211af6048c6cf4029838e18642ea8611005205c45c5807b033e2eb2014c435005203ec685402981b60ba401b84091a46049c04789e8802304a460e8cff1a82368c2558d16800b013c01a80d1005a0aac05a8dad045e00a421b81cf0c22186430b861d0be61acc0088217052e01540028c85187a312c1748fa5006e145c20489d513ee034c63585c10459001609380050da2367202acbc3181e0e1460a4011806a00b401480b51b5a08bc008805500de302c05286d080df10dc0e786150d86185c359856509e101566d68bbd090a2efa008c03501a200b401480b51b5a08bc1088055014e15945b480111891015601a80d1005a00a405a8dad045e084422e82fb00aa34ec68f8b8900d3049c3684055886e073c30c85df0c22189408b87351c021fec79a856301123c5a008c437039e185436186190bbe184431280ad135a1fec79a85cb002100a601a802d045e013c05a8029199e2df45ec8c9d186232bc678803d80f61742014c0b51b5a00b4117802916a22d6c01e8b78805310cc05a8dad006a00b4117805517962ecc5e38bd30206049c0df848105d2135c06d851701fa00a452f85ee80ab10cc05a8dad006a00b4117804f00aa307c6158c2d0aca3dbc2e54055886600f46768cab037e01ec66580db05d2040c093851701fa27542f78c950b7500f6219856502d2060c4458ca8805b10e4016803501a21084225803d05420944018403d889a021401e40338036037a012c00f039500861dd80308037004c1da80130036008c15a802b004a004c00d830b0062017c17a8023056a009c01981f30056167411780970bca06843f6802100aa01a455d8b3900ee01bc3f083671a6a019c7008ce680433e546ad80210fbd00ce015802300be099c4438025819e3a641d1811880430d9c3f0401b861601cc00d80211b7e05c2010c01b001a004c04b805f05ea008c010802b004a033c3f681a109ce01e2012c05d03fa030a010c02300be006c0068013012e080c012805d020e008406140258046017c04b87ed0fa6008627384b080370034009809704ce1c7c0108331040622f402f87ed00461f4c3f184e71f75004e03a802b0036054c011809500be004c01285732032391c4274025805602540a9803305be00943274079819205fa009c0750056006c01180930026003403f80788027024c18580750036008c018805f004e07cc019802b02a60254155801305be0984329864b0ca2180c31f86cb1f861264805884f0eb2247c46984e10aca3a6c37a8e9e812701d4015801b02a6008c049827700a1024e0498aea80eb006c0118075016e0aec15a807980be00340518078816f017c03a801b004602dc10184b1113902de02f809501aa414c0b980f881470354273817310a9026e10188a080eb0c2c011809500620ad405f800c80370ae4185805500ea01cc00d85fd02e101d603a80bb0fe90266805802a8127017c294802280cb04a45b6824116f901060a4804080ab00ac03f804480a7126c6da4045857a0032015c02b05d6236a015c05f01ca00ac46c805511d2025c47181a301aa014c0158517008a237c1d4871e80a7015415f88e8808b015447482c100aa23a4421805100be00ac28b804511b20154474809711c6039452d88951c22237425780b71c061a8437385550346024c1cb869f1be608fc559820111c21f440298eee80ab01541da806511be236402a80e500be00ac28b804500621f6c0cb807306222e8c46e836711b501961d1805591c6017c0158517008a23640728a5b0346157402a86a30d961a7c35a8df30d3a1d0480a9053097615cc2738565001a0af4155884300ca2322015c8db01ca096c3ed819b0046017c051802b0b6203b41d6823511b2065c46e84c907fd00ae17588e30146058c02f80e711d2165c12d87db0e7a1d0407288d90596141c062802b0136026415e8f8f01d60032051c05f01ca1d0439e825b0fb6028c46480e711d2210c07181ab11c5038e0a3859707c2100407140e78046039400f80fe8147008c07380a320ae23a2051c0e701de028c46d88e30ab2039402f8e691fae062446e40a380be039407788e301d2165c07383c504b61f6c0cd88431dbe0f8434e86a30cde17a436588db0146237413784bd156e2b0c37f8f0d02c2122c33286b91ee103be01183bd01d3017c2cb802301d2039446c825b0fb60b2c155800d01e203ba073c8e1004603a402f80e711ba039404f825b0fb6008c2d1850701ff0edc46c40e791b6008c07380e98766238a073c0e901ce237a074c05f01ca096c3ed873d0e820e5c82c80590d3a1a7c44a868f1be603a400682bf11d20af442180a31cd60ccc19f40e981d203be158884281d3) (ReplayFast.packedGroup 5 0x2402b802f0776006c00982b7057200e2001c2d91e9e000a009c01b00c1004610180288013002415c801d007a002400982030086004200ec013003a002415c884e8027007400f8013123e030c02f87630ece00f400480590135004e01682eb002500b600e800911fe033415488cc803b0ec4009c00900260ecc00e801b108a008c01e82b505c200b2009c01d0012007c01c8033002500e647988f9108a03340c24033803e017c019891f0b4600e2019c03d0066017400e8009003e017c2cb8039109e012c1338289050a00344608109055203dc38c88d30bee18fc0de404b80be165c01c8009056a00cc0048203007a0074427800d01e2017406c826b002222f404e8071121900e60198009007a013c28340338012007400f80c301ba03e406682a901c1007615c800980120ecc00e80330762002200ec009076200740048023007a00ac2f2801f057a0e8c0b5401d807a008c01585e5003a23ac00f801d120a00f401580090046007402f8ff10ca21b2c32986750bd6193c344819d0b4a1d343a4804b11f6393c56186ff00a612f4565807d08fe110401c805b08c602a41d188fc809700ac0118009007a0eac1b688fd004e416c0aa401d804600f401585e5001207ec01e802300561794004801f03ca0024011803d0056017c7f8864f0dce179413d85a505d6007431c83a311dd007602f803d0056067400480230bca3fc43298649003a122c24487470e8619d42f5827b0b4a0b1c25a804b11e205dc055812501ae23b405e808b1d45012e32686b50c960b1c2a180831cbd0076015803f052208aa004c03d0056067400f805f073e015404c891f01ba1d643aa884f1576193c32986510d1217ac33a86cb0012008c2f288f3012242745658ac30dfe014c244848b011602342208039074a02a44864009803e00f41cf80550132247c015884f1576194c3018009001a03d44898f1b0585002604c802b109e067403788c102120aac48f8abb0ca6037402f871911a62a4c004809d013e0044353890703522044206804b12260d9400e406f8132247c015884f01ba067402f850905020aac3eb871911a608440a38a931bae02bc04e809f076e0044353890701420cfa02ac05f005600f41cf85a500aa061c055805d05d61c2a02ac03d005609d4022404f813a013a00fc2bf057600f4006802b04ea017c04b81571ff2194c2a58055052a263c04b80dd003e0edc4794055857600f4006802b04ea025c1608055109e03c400a4055807a003415d802b04ea0b0402f805501e215bc07c4055857600f4006802b04ea0052027c2030021010e02f80f90e521c9402c403d808600f43f382bb0fda))) (q (ReplayFast.packedGroup 4 0x1c23e8481001201ac308855d0c4a0642000c005000200341708040800b009c0f98005002a003c000800d0022002c6d68423048e005c40b80330482306c68a8d3f006e075a00bc0111b5a001400c82410012017c01283bb0c22008c312861d08be00bc00b81d5005900660088dad000a002402f80250776184401186250c3a117c00c81d5187a3eac61a4033978230ec0e98f52805f00440328ed71a2d00b67d58d028033004443a8ee51769005e00888751dca2f8200ac001002701040064001800a08bc1218013005e002408f8015001e00446d681cf0c3217542f9801f00360002009c2ab04860ad415f82bd004e00cc00c822f002e257c01686dd0772004a016c02703e6001429d85b100760c7c016403b804e07cc00280810059005e15a802704860aac15f82bd006600440ed81dd0076004c1d880168077091c0028517001e08bc0088dad039e185c31e8009023e09f2019c02b000a084400880090f42162c2be87890e621dcc3bb871a805b00446a38067017238046238d3900d234c200bc00505da0c7c17782eb002e0cdc01d4029801209fc145801b04ce11ec39f870a803b0ee4004400b85c2090c0058e1f010e0a72008c327003e002409f8009003a015c00d802f04da0044279401f8776002200ec1e7064e00741da8008803b) (q (ReplayFast.packedGroup 3 0xac00d806111f200044798fcb008d00060008ccc800b01fc015400385c2002400182670776001a001c2e1076e000c117870280070b84014800c8003000411780030025000600f800d056a00ac000801b001223ac80583be800700040a88008800300241dc800300020342001c035000a0af415582bf0006018c02683a90011000e0078063002236b411781cf0c2218941708267003e00ac00186530bd6006c47c800b06a23714036802b0012037c476811f0166052a005c01b1dde01b40158845119600fc2a28a930162019a002c00500c5001e1da801b0e15001600681f305c2000400880f318a2003c08781411d26) (ReplayFast.packedGroup 1 0x483bb003a00c400d83b50006001c00e800105720aec01c4001800a01240004007803a00840638051008a0ed4001801d0776))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20002 : (runProg 6 (evenMask 217) (s20002,get4 s20002 0) p20002).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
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
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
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
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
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
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5927 := (m.poolC false [39] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6637 := (m.poolC false [39, 45] [30] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h38 h40 h84 h86 h88 h94 h98 h106 h108
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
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
  have u34 := (R u98 Z1712 98)
  have u42 := (R u106 Z2136 106)
  have u105 := (R u108 (R u106 (R u98 Z2164 98) 106) 108)
  have u110 := (R u108 (R u106 (R u98 Z2173 98) 106) 108)
  have u122 := (R u108 (R u106 (R u98 Z2176 98) 106) 108)
  have u74 := (R u108 (R u106 (R u98 Z2177 98) 106) 108)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s20002 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4987,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1181 u85 85),(R Z6026 u122 122),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R Z2478 u40 40),(R (R (R Z7016 u40 40) u70 70) u105 105),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3452⟩,⟨⟨(R u1 Z212 1),Z5178,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1424,(R Z6200 u82 82),Z1424,Z1424⟩,⟨(R u49 Z2707 49),(R (R (R Z7159 u74 74) u105 105) u110 110),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3704⟩,⟨⟨(R Z485 u42 42),(R (R (R Z5282 u20 20) u38 38) u84 84),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R Z1812 u97 97),(R Z6614 u110 110),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u63 Z3036 63),(R Z7299 u85 85),(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z3883⟩,⟨⟨(R u79 Z747 79),Z5731,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2074,(R Z6772 u40 40),Z2074,Z2074⟩,⟨(R u127 Z3252 127),(R Z7815 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩,Z4646⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5024 u38 38),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1265,(R (R Z6079 u70 70) u105 105),Z1265,Z1265⟩,⟨(R u113 Z2531 113),(R (R Z7040 u74 74) u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3505⟩,⟨⟨(R u15 Z314 15),(R (R Z5221 u20 20) u84 84),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u94 Z1480 94),(R (R Z6232 u82 82) u122 122),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u63 Z2824 63),(R (R Z7189 u82 82) u85 85),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3760⟩,⟨⟨Z567,(R (R Z5310 u20 20) u84 84),Z567,Z567⟩,⟨(R u98 Z1856 98),(R (R Z6659 u105 105) u110 110),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R Z3092 u44 44),(R Z7431 u85 85),(R Z3092 u44 44),(R Z3092 u44 44)⟩,(R (R Z4054 u20 20) u84 84)⟩,⟨⟨(R u15 Z766 15),Z5785,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z2241 u105 105),(R (R Z6865 u40 40) u110 110),(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨(R u63 Z3271 63),(R (R Z7841 u105 105) u122 122),(R u63 Z3271 63),(R u63 Z3271 63)⟩,(R (R Z4771 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5060 u20 20) u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1308,(R (R Z6112 u74 74) u85 85),Z1308,Z1308⟩,⟨(R u49 Z2597 49),(R (R Z7069 u74 74) u85 85),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3591⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z5243 u20 20) u84 84),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u94 (R u86 Z1546 86) 94),(R Z6290 u122 122),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z7226 u82 82) u122 122),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3811⟩,⟨⟨(R Z612 u74 74),Z5540,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1899,(R Z6702 u118 118),Z1899,Z1899⟩,⟨(R u63 Z3126 63),(R (R (R Z7488 u85 85) u118 118) u122 122),(R u63 Z3126 63),(R u63 Z3126 63)⟩,(R (R Z4211 u20 20) u84 84)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5856,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u108 Z2287 108),(R (R Z6898 u70 70) u74 74),(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z3320,Z4864⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5111,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1390,(R (R Z6162 u74 74) u118 118),Z1390,Z1390⟩,⟨Z2653,(R (R Z7114 u74 74) u110 110),Z2653,Z2653⟩,Z3654⟩,⟨⟨(R u1 Z426 1),(R (R Z5263 u20 20) u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u94 (R u88 Z1643 88) 94),(R Z6472 u105 105),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨Z2966,(R (R Z7271 u82 82) u122 122),Z2966,Z2966⟩,Z3849⟩,⟨⟨Z669,Z5607,Z669,Z669⟩,⟨Z2028,(R Z6735 u74 74),Z2028,Z2028⟩,⟨Z3185,(R (R Z7674 u105 105) u110 110),Z3185,Z3185⟩,(R (R Z4246 u20 20) u84 84)⟩,⟨⟨(R Z965 u84 84),Z5968,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2364,(R (R Z6931 u70 70) u122 122),Z2364,Z2364⟩,Z3380,(R (R Z4929 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z5002,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R Z6032 u70 70) u74 74),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u49 Z2509 49),(R (R (R Z7021 u40 40) u70 70) u122 122),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3462⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z5186,(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨Z1433,(R (R Z6208 u40 40) u82 82),Z1433,Z1433⟩,⟨Z2755,(R (R (R Z7169 u74 74) u110 110) u122 122),Z2755,Z2755⟩,Z3719⟩,⟨⟨(R u15 Z518 15),(R (R Z5289 u20 20) u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1817 u97 97),(R Z6622 u118 118),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u127 Z3051 127),(R Z7339 u110 110),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3931⟩,⟨⟨(R u79 Z751 79),Z5744,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2081,(R (R Z6789 u85 85) u110 110),Z2081,Z2081⟩,⟨(R u127 Z3256 127),(R (R Z7820 u40 40) u105 105),(R u127 Z3256 127),(R u127 Z3256 127)⟩,Z4726⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5035,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1285,(R (R Z6088 u70 70) u110 110),Z1285,Z1285⟩,⟨(R u113 Z2538 113),(R (R (R Z7046 u40 40) u74 74) u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3524⟩,⟨⟨Z323,(R (R (R Z5226 u20 20) u38 38) u84 84),Z323,Z323⟩,⟨(R u94 (R u86 Z1528 86) 94),Z6260,(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R u127 Z2840 127),(R (R (R Z7196 u82 82) u85 85) u105 105),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3764⟩,⟨⟨Z582,Z5421,Z582,Z582⟩,⟨(R u98 Z1860 98),(R Z6664 u105 105),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R Z3096 u44 44),(R (R Z7462 u85 85) u105 105),(R Z3096 u44 44),(R Z3096 u44 44)⟩,(R (R Z4123 u20 20) u84 84)⟩,⟨⟨(R u79 Z786 79),(R Z5806 u38 38),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u108 (R u106 Z2272 106) 108),(R (R Z6872 u105 105) u118 118),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u127 Z3291 127),(R (R (R Z7851 u110 110) u118 118) u122 122),(R u127 Z3291 127),(R u127 Z3291 127)⟩,(R (R (R Z4775 u20 20) u38 38) u84 84)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5065 u20 20) u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1343,(R Z6136 u74 74),Z1343,Z1343⟩,⟨(R u49 Z2610 49),(R (R (R Z7078 u74 74) u85 85) u110 110),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3613⟩,⟨⟨(R u88 Z389 88),(R (R Z5247 u20 20) u84 84),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6328 u85 85) u105 105),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2902,(R (R Z7232 u82 82) u105 105),Z2902,Z2902⟩,Z3817⟩,⟨⟨(R u15 Z622 15),Z5546,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1919 u97 97),(R (R Z6710 u118 118) u122 122),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u63 Z3137 63),(R (R Z7629 u110 110) u122 122),(R u63 Z3137 63),(R u63 Z3137 63)⟩,(R (R (R Z4217 u20 20) u38 38) u84 84)⟩,⟨⟨(R (R Z886 u20 20) u22 22),Z5870,(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨Z2303,(R (R Z6904 u70 70) u82 82),Z2303,Z2303⟩,Z3325,Z4910⟩⟩,⟨⟨⟨Z178,(R Z5139 u38 38),Z178,Z178⟩,⟨Z1395,(R (R Z6166 u74 74) u122 122),Z1395,Z1395⟩,⟨(R Z2669 u20 20),(R (R Z7138 u40 40) u74 74),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3666⟩,⟨⟨Z460,(R (R Z5267 u20 20) u84 84),Z460,Z460⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6492 u122 122),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2983,(R (R (R Z7276 u40 40) u82 82) u118 118),Z2983,Z2983⟩,Z3861⟩,⟨⟨Z689,(R Z5654 u38 38),Z689,Z689⟩,⟨Z2059,(R (R Z6744 u74 74) u110 110),Z2059,Z2059⟩,⟨(R Z3200 u30 30),(R (R Z7683 u110 110) u118 118),(R Z3200 u30 30),(R Z3200 u30 30)⟩,Z4378⟩,⟨⟨Z1037,Z5998,Z1037,Z1037⟩,⟨(R (R Z2374 u38 38) u42 42),(R (R Z6965 u70 70) u105 105),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,Z3395,(R (R Z4934 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5007,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1235,(R Z6038 u70 70),Z1235,Z1235⟩,⟨(R u49 Z2515 49),(R (R (R Z7026 u70 70) u105 105) u122 122),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3488⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z5209 u20 20) u84 84),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1443,(R (R Z6219 u82 82) u110 110),Z1443,Z1443⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z7175 u82 82),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3735⟩,⟨⟨(R u79 Z543 79),(R (R Z5301 u20 20) u84 84),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R (R Z1843 u40 40) u44 44),(R (R Z6639 u40 40) u110 110),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u127 Z3062 127),(R (R Z7381 u40 40) u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z3994⟩,⟨⟨(R u79 Z757 79),Z5752,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z2105 u42 42),(R Z6825 u110 110),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3261 127),(R (R (R Z7828 u40 40) u110 110) u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩,Z4741⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z5047,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1291,(R (R Z6096 u70 70) u118 118),Z1291,Z1291⟩,⟨(R u49 Z2545 49),(R (R (R Z7051 u74 74) u82 82) u118 118),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3540⟩,⟨⟨(R u79 Z335 79),(R (R Z5231 u20 20) u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u94 (R u86 Z1534 86) 94),(R Z6271 u105 105),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨Z2855,(R (R (R Z7201 u82 82) u85 85) u122 122),Z2855,Z2855⟩,Z3771⟩,⟨⟨(R Z589 u44 44),Z5463,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u108 Z1864 108),(R (R Z6670 u105 105) u122 122),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u108 Z3107 108),(R (R (R Z7468 u40 40) u85 85) u105 105),(R u108 Z3107 108),(R u108 Z3107 108)⟩,(R (R Z4194 u20 20) u84 84)⟩,⟨⟨(R u79 Z791 79),(R Z5811 u38 38),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u108 (R u106 Z2279 106) 108),(R (R Z6883 u118 118) u122 122),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,(R u127 Z3296 127),(R (R Z4782 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5070 u20 20) u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1366,(R (R Z6144 u40 40) u74 74),Z1366,Z1366⟩,⟨(R u113 Z2624 113),(R Z7098 u74 74),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3617⟩,⟨⟨(R Z401 u70 70),(R (R Z5252 u20 20) u84 84),(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6348 u85 85) u122 122),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2906 u118 118),(R (R Z7237 u82 82) u122 122),(R Z2906 u118 118),(R Z2906 u118 118)⟩,Z3829⟩,⟨⟨(R u79 Z645 79),(R Z5555 u38 38),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u98 Z1951 98),(R (R Z6714 u70 70) u82 82),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u127 Z3153 127),(R Z7656 u110 110),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R (R Z4230 u20 20) u84 84)⟩,⟨⟨Z917,Z5918,Z917,Z917⟩,⟨Z2341,(R (R (R Z6910 u40 40) u70 70) u82 82),Z2341,Z2341⟩,Z3352,Z4920⟩⟩,⟨⟨⟨(R Z191 u84 84),Z5152,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1401,(R Z6172 u82 82),Z1401,Z1401⟩,⟨Z2684,(R (R Z7148 u74 74) u110 110),Z2684,Z2684⟩,Z3683⟩,⟨⟨Z471,(R (R Z5272 u20 20) u84 84),Z471,Z471⟩,⟨(R u106 (R u98 Z1755 98) 106),(R Z6580 u105 105),(R u106 (R u98 Z1755 98) 106),(R u106 (R u98 Z1755 98) 106)⟩,⟨(R Z2990 u42 42),(R (R (R Z7281 u82 82) u105 105) u118 118),(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z3868⟩,⟨⟨(R u15 Z727 15),Z5713,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2065,(R Z6751 u82 82),Z2065,Z2065⟩,⟨(R u63 Z3234 63),(R (R Z7780 u40 40) u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩,Z4470⟩,⟨⟨(R Z1048 u22 22),(R Z6006 u105 105),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6976 u70 70) u105 105),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3417,Z4962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5011,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1254,(R Z6066 u70 70),Z1254,Z1254⟩,⟨(R u113 Z2526 113),(R (R Z7034 u70 70) u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3495⟩,⟨⟨(R u15 Z302 15),(R (R (R Z5213 u20 20) u38 38) u84 84),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1469 u30 30),(R (R Z6227 u82 82) u118 118),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u63 Z2811 63),(R (R Z7181 u40 40) u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3747⟩,⟨⟨(R u79 Z555 79),(R (R Z5306 u20 20) u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u98 Z1848 98),(R (R Z6647 u40 40) u118 118),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z3073,(R Z7415 u85 85),Z3073,Z3073⟩,Z4018⟩,⟨⟨(R u15 Z762 15),(R Z5757 u38 38),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2212 u44 44),(R Z6849 u40 40),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3267 63),(R (R (R Z7832 u40 40) u118 118) u122 122),(R u63 Z3267 63),(R u63 Z3267 63)⟩,Z4764⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5053,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1298,(R (R Z6102 u74 74) u82 82),Z1298,Z1298⟩,⟨(R u113 (R u98 Z2570 98) 113),(R (R Z7061 u40 40) u74 74),(R u113 (R u98 Z2570 98) 113),(R u113 (R u98 Z2570 98) 113)⟩,Z3575⟩,⟨⟨Z349,(R (R Z5235 u20 20) u84 84),Z349,Z349⟩,⟨(R u94 (R u86 Z1540 86) 94),Z6282,(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R Z2880 u40 40),(R (R Z7220 u40 40) u82 82),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3794⟩,⟨⟨(R u108 Z601 108),Z5511,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R Z1892 u38 38),(R Z6692 u110 110),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u108 Z3117 108),(R (R (R Z7473 u40 40) u85 85) u122 122),(R u108 Z3117 108),(R u108 Z3117 108)⟩,(R (R Z4202 u20 20) u84 84)⟩,⟨⟨Z811,Z5831,Z811,Z811⟩,⟨(R u108 (R u106 Z2283 106) 108),(R (R Z6893 u70 70) u74 74),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,(R u127 Z3300 127),Z4839⟩⟩,⟨⟨⟨Z146,Z5105,Z146,Z146⟩,⟨Z1381,(R (R Z6155 u74 74) u110 110),Z1381,Z1381⟩,⟨(R u113 Z2635 113),(R (R Z7106 u74 74) u122 122),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3642⟩,⟨⟨(R u1 Z414 1),(R (R Z5258 u20 20) u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1627 u24 24) u30 30),Z6464,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u49 Z2921 49),(R (R Z7266 u82 82) u105 105),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3842⟩,⟨⟨(R u79 Z656 79),Z5598,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z2002 u40 40),(R (R Z6730 u70 70) u122 122),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z3166 127),(R (R Z7669 u40 40) u110 110),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R (R Z4239 u20 20) u84 84)⟩,⟨⟨(R Z941 u20 20),(R Z5956 u70 70),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2345 u110 110),(R (R (R Z6915 u70 70) u82 82) u118 118),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3372,(R (R Z4925 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z5161 u38 38),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1410,(R Z6184 u82 82),Z1410,Z1410⟩,⟨(R Z2698 u84 84),(R (R (R Z7154 u40 40) u74 74) u110 110),(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3697⟩,⟨⟨(R Z481 u42 42),(R (R Z5276 u20 20) u84 84),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1770,(R Z6598 u122 122),Z1770,Z1770⟩,⟨(R u63 Z3024 63),(R (R (R Z7289 u82 82) u110 110) u122 122),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3879⟩,⟨⟨(R u79 Z743 79),(R Z5720 u38 38),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2070,(R (R Z6760 u82 82) u110 110),Z2070,Z2070⟩,⟨(R u127 Z3248 127),(R (R Z7806 u105 105) u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩,Z4542⟩,⟨⟨Z1148,(R Z6016 u110 110),Z1148,Z1148⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6981 u70 70) u122 122),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3433,(R Z4970 u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4988,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z6028 u122 122),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R (R Z7018 u40 40) u70 70) u110 110),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3456⟩,⟨⟨(R u1 Z213 1),Z5179,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1426,(R Z6202 u82 82),Z1426,Z1426⟩,⟨(R u49 Z2719 49),(R (R Z7160 u74 74) u105 105),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3706⟩,⟨⟨Z512,(R (R (R Z5283 u20 20) u38 38) u84 84),Z512,Z512⟩,⟨(R Z1813 u97 97),(R Z6615 u110 110),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u63 Z3037 63),(R (R Z7306 u85 85) u122 122),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3885⟩,⟨⟨(R u79 Z748 79),Z5739,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2077,(R Z6781 u85 85),Z2077,Z2077⟩,⟨(R u127 Z3253 127),(R Z7816 u122 122),(R u127 Z3253 127),(R u127 Z3253 127)⟩,Z4682⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R Z5025 u38 38),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1273,(R (R Z6080 u70 70) u105 105),Z1273,Z1273⟩,⟨(R u113 Z2533 113),(R (R Z7041 u74 74) u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3506⟩,⟨⟨(R u15 Z315 15),(R (R Z5222 u20 20) u84 84),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1492,(R Z6234 u85 85),Z1492,Z1492⟩,⟨(R u63 Z2826 63),(R (R Z7190 u82 82) u85 85),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3761⟩,⟨⟨Z573,(R (R Z5311 u20 20) u84 84),Z573,Z573⟩,⟨(R u98 Z1857 98),(R (R Z6660 u105 105) u110 110),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z3093,(R (R Z7433 u85 85) u122 122),Z3093,Z3093⟩,Z4110⟩,⟨⟨(R u15 Z767 15),(R Z5792 u38 38),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z6866 u40 40),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u63 Z3272 63),(R (R (R Z7842 u105 105) u118 118) u122 122),(R u63 Z3272 63),(R u63 Z3272 63)⟩,(R (R Z4772 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5062 u20 20) u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u94 Z1315 94),(R Z6120 u74 74),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R u49 Z2598 49),(R (R Z7070 u74 74) u85 85),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3594⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z5244 u20 20) u84 84),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u94 Z1549 94),(R Z6292 u122 122),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2891,(R Z7229 u82 82),Z2891,Z2891⟩,Z3813⟩,⟨⟨(R u15 Z619 15),Z5541,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1906,(R Z6704 u118 118),Z1906,Z1906⟩,⟨(R u63 Z3127 63),(R Z7598 u40 40),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R (R Z4213 u20 20) u84 84)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5861,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u108 Z2293 108),(R (R (R Z6899 u70 70) u74 74) u118 118),(R u108 Z2293 108),(R u108 Z2293 108)⟩,Z3321,(R (R Z4904 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z5116,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1392,(R (R Z6163 u74 74) u118 118),Z1392,Z1392⟩,⟨Z2658,(R Z7115 u74 74),Z2658,Z2658⟩,Z3661⟩,⟨⟨(R u65 Z446 65),(R (R Z5264 u20 20) u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R Z6478 u110 110),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨Z2972,(R (R (R Z7272 u40 40) u82 82) u105 105),Z2972,Z2972⟩,Z3854⟩,⟨⟨Z671,Z5611,Z671,Z671⟩,⟨Z2029,(R Z6736 u74 74),Z2029,Z2029⟩,⟨Z3188,(R Z7675 u105 105),Z3188,Z3188⟩,(R (R Z4249 u20 20) u84 84)⟩,⟨⟨(R Z966 u84 84),(R Z5970 u85 85),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z2369 u38 38) u42 42),(R (R Z6934 u70 70) u85 85),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,Z3382,(R (R Z4931 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5003 u38 38),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R Z6034 u70 70) u82 82),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u49 Z2510 49),(R (R (R Z7023 u70 70) u105 105) u110 110),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3463⟩,⟨⟨Z249,Z5188,Z249,Z249⟩,⟨Z1436,(R (R Z6210 u82 82) u105 105),Z1436,Z1436⟩,⟨Z2764,(R (R Z7170 u74 74) u118 118),Z2764,Z2764⟩,Z3722⟩,⟨⟨(R u15 Z519 15),(R (R Z5290 u20 20) u84 84),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1818,(R Z6626 u122 122),Z1818,Z1818⟩,⟨(R u127 Z3056 127),(R Z7342 u122 122),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3963⟩,⟨⟨(R u79 Z752 79),Z5747,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2082,(R (R Z6792 u85 85) u122 122),Z2082,Z2082⟩,⟨(R u127 Z3257 127),(R (R (R Z7821 u40 40) u105 105) u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩,Z4733⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5043,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1286,(R Z6090 u70 70),Z1286,Z1286⟩,⟨(R u113 (R Z2540 u97 97) 113),(R (R (R Z7047 u74 74) u82 82) u105 105),(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,Z3525⟩,⟨⟨(R u79 Z328 79),(R (R Z5227 u20 20) u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u94 (R u86 Z1531 86) 94),Z6264,(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨(R u127 Z2841 127),(R (R (R Z7198 u82 82) u85 85) u110 110),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3765⟩,⟨⟨Z586,(R Z5455 u38 38),Z586,Z586⟩,⟨(R u108 Z1861 108),(R (R Z6666 u105 105) u118 118),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R Z3097 u44 44),(R (R Z7464 u85 85) u110 110),(R Z3097 u44 44),(R Z3097 u44 44)⟩,Z4134⟩,⟨⟨(R u79 Z788 79),(R Z5807 u38 38),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u108 Z2273 108),(R (R Z6879 u110 110) u118 118),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u127 Z3292 127),(R (R Z7852 u118 118) u122 122),(R u127 Z3292 127),(R u127 Z3292 127)⟩,(R (R Z4778 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5067 u20 20) u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1356,(R Z6138 u74 74),Z1356,Z1356⟩,⟨(R u113 Z2621 113),(R (R (R Z7080 u74 74) u85 85) u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3614⟩,⟨⟨(R u88 Z396 88),(R (R Z5248 u20 20) u84 84),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6336 u85 85) u110 110),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u88 Z2903 88),(R (R Z7234 u82 82) u110 110),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3823⟩,⟨⟨(R u15 Z630 15),(R Z5551 u38 38),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1920 u97 97),(R (R Z6711 u118 118) u122 122),(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u63 Z3140 63),(R Z7631 u122 122),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R (R (R Z4218 u20 20) u38 38) u84 84)⟩,⟨⟨(R (R Z887 u20 20) u22 22),Z5871,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2304,(R (R Z6905 u70 70) u82 82),Z2304,Z2304⟩,Z3326,Z4916⟩⟩,⟨⟨⟨Z185,Z5144,Z185,Z185⟩,⟨Z1397,(R (R Z6167 u74 74) u122 122),Z1397,Z1397⟩,⟨(R Z2670 u20 20),(R (R Z7143 u74 74) u118 118),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3668⟩,⟨⟨Z462,(R (R (R Z5268 u20 20) u38 38) u84 84),Z462,Z462⟩,⟨(R u106 (R u98 Z1749 98) 106),Z6570,(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩,⟨(R Z2986 u42 42),(R (R (R Z7277 u40 40) u82 82) u122 122),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3863⟩,⟨⟨(R Z694 u30 30),Z5667,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z2060,(R Z6745 u74 74),Z2060,Z2060⟩,⟨(R Z3201 u30 30),(R (R Z7684 u110 110) u122 122),(R Z3201 u30 30),(R Z3201 u30 30)⟩,Z4402⟩,⟨⟨Z1038,Z6000,Z1038,Z1038⟩,⟨Z2401,(R (R Z6970 u70 70) u122 122),Z2401,Z2401⟩,Z3397,(R (R Z4935 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5008,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1236,(R Z6040 u70 70),Z1236,Z1236⟩,⟨(R u49 Z2518 49),(R (R Z7031 u70 70) u110 110),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3489⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z5210 u20 20) u84 84),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R Z1445 u84 84),(R (R Z6220 u82 82) u110 110),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z7176 u82 82),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3739⟩,⟨⟨(R u79 Z544 79),(R (R Z5303 u20 20) u84 84),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u98 Z1845 98),(R (R Z6640 u40 40) u110 110),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u127 Z3063 127),(R (R Z7393 u110 110) u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4002⟩,⟨⟨(R u15 Z759 15),(R Z5753 u38 38),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z2107 u42 42),Z6826,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3263 127),(R (R (R Z7829 u40 40) u110 110) u122 122),(R u127 Z3263 127),(R u127 Z3263 127)⟩,(R (R Z4751 u20 20) u84 84)⟩⟩,⟨⟨⟨Z88,Z5048,Z88,Z88⟩,⟨Z1292,(R (R Z6098 u70 70) u122 122),Z1292,Z1292⟩,⟨(R u49 Z2546 49),(R (R (R Z7052 u74 74) u82 82) u122 122),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3542⟩,⟨⟨(R u79 Z341 79),(R (R Z5232 u20 20) u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u94 (R u86 Z1535 86) 94),(R Z6272 u105 105),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨Z2859,(R Z7215 u82 82),Z2859,Z2859⟩,Z3773⟩,⟨⟨(R Z590 u44 44),Z5469,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1871,(R (R Z6671 u105 105) u122 122),Z1871,Z1871⟩,⟨(R u108 Z3114 108),(R (R (R Z7470 u40 40) u85 85) u110 110),(R u108 Z3114 108),(R u108 Z3114 108)⟩,(R (R Z4197 u20 20) u84 84)⟩,⟨⟨(R u79 Z793 79),(R Z5812 u38 38),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u108 (R u106 Z2280 106) 108),(R (R (R Z6884 u70 70) u74 74) u82 82),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,(R u127 Z3297 127),(R (R Z4783 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5071 u20 20) u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1369,(R (R Z6146 u74 74) u105 105),Z1369,Z1369⟩,⟨(R u113 Z2632 113),(R (R Z7100 u40 40) u74 74),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3618⟩,⟨⟨Z406,(R (R Z5254 u20 20) u84 84),Z406,Z406⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6422 u40 40),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2912,(R (R Z7258 u40 40) u82 82),Z2912,Z2912⟩,Z3830⟩,⟨⟨(R u79 Z646 79),(R Z5556 u38 38),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R (R Z1974 u70 70) u110 110) u118 118),(R (R Z6724 u40 40) u70 70),(R (R (R Z1974 u70 70) u110 110) u118 118),(R (R (R Z1974 u70 70) u110 110) u118 118)⟩,⟨(R u127 Z3154 127),Z7657,(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R (R Z4234 u20 20) u84 84)⟩,⟨⟨(R Z938 u20 20),(R Z5927 u40 40),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z2342 u105 105) u110 110),(R (R (R Z6911 u70 70) u82 82) u105 105),(R (R Z2342 u105 105) u110 110),(R (R Z2342 u105 105) u110 110)⟩,Z3353,(R (R Z4922 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z192 u84 84),Z5153,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1404,(R (R Z6174 u82 82) u85 85),Z1404,Z1404⟩,⟨Z2694,(R (R Z7150 u74 74) u118 118),Z2694,Z2694⟩,Z3684⟩,⟨⟨Z473,(R (R Z5273 u20 20) u84 84),Z473,Z473⟩,⟨(R u106 (R u98 Z1756 98) 106),(R Z6586 u110 110),(R u106 (R u98 Z1756 98) 106),(R u106 (R u98 Z1756 98) 106)⟩,⟨(R Z2991 u42 42),(R (R (R Z7282 u82 82) u105 105) u122 122),(R Z2991 u42 42),(R Z2991 u42 42)⟩,Z3874⟩,⟨⟨(R u15 Z735 15),Z5716,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2067,(R Z6752 u82 82),Z2067,Z2067⟩,⟨(R u63 Z3241 63),(R (R Z7781 u40 40) u122 122),(R u63 Z3241 63),(R u63 Z3241 63)⟩,Z4502⟩,⟨⟨Z1129,(R Z6007 u105 105),Z1129,Z1129⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6978 u70 70) u110 110),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3418,Z4966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5013,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1259,(R Z6068 u70 70),Z1259,Z1259⟩,⟨(R u113 Z2527 113),(R (R Z7035 u70 70) u122 122),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3496⟩,⟨⟨(R u15 Z305 15),(R (R Z5214 u20 20) u84 84),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1470 u30 30),(R (R Z6228 u82 82) u118 118),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u63 Z2814 63),(R (R Z7184 u82 82) u110 110),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3756⟩,⟨⟨(R u79 Z557 79),(R (R Z5307 u20 20) u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u108 Z1852 108),(R (R Z6649 u40 40) u122 122),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z3080,(R (R Z7422 u85 85) u122 122),Z3080,Z3080⟩,Z4030⟩,⟨⟨(R u15 Z763 15),Z5764,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2214 u44 44),(R Z6857 u105 105),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3268 63),(R (R Z7837 u105 105) u110 110),(R u63 Z3268 63),(R u63 Z3268 63)⟩,Z4765⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5055,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1302,(R (R Z6104 u74 74) u82 82),Z1302,Z1302⟩,⟨Z2594,(R Z7065 u74 74),Z2594,Z2594⟩,Z3578⟩,⟨⟨Z353,(R (R Z5236 u20 20) u84 84),Z353,Z353⟩,⟨(R u94 (R u86 Z1541 86) 94),Z6284,(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z7223 u82 82) u110 110),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3799⟩,⟨⟨(R u108 Z609 108),Z5519,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R Z1893 u38 38),(R (R Z6695 u110 110) u118 118),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z3119 u122 122),(R (R (R Z7475 u85 85) u105 105) u110 110),(R Z3119 u122 122),(R Z3119 u122 122)⟩,(R (R Z4206 u20 20) u84 84)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5834,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u108 (R u106 Z2284 106) 108),(R (R (R Z6894 u40 40) u70 70) u74 74),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,Z3317,Z4855⟩⟩,⟨⟨⟨Z152,(R Z5106 u38 38),Z152,Z152⟩,⟨Z1382,(R (R Z6156 u74 74) u110 110),Z1382,Z1382⟩,⟨(R u113 Z2636 113),(R Z7109 u74 74),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3647⟩,⟨⟨(R u1 Z415 1),(R (R (R Z5259 u20 20) u38 38) u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z6466 u40 40),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u49 Z2927 49),(R (R Z7268 u82 82) u110 110),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3843⟩,⟨⟨(R u79 Z657 79),Z5602,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z2004,(R (R Z6731 u74 74) u82 82),Z2004,Z2004⟩,⟨Z3175,(R Z7670 u40 40),Z3175,Z3175⟩,(R (R Z4241 u20 20) u84 84)⟩,⟨⟨Z960,(R Z5958 u74 74),Z960,Z960⟩,⟨Z2351,(R (R (R Z6916 u70 70) u82 82) u122 122),Z2351,Z2351⟩,Z3375,(R (R Z4926 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5163 u38 38),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1413,(R Z6186 u82 82),Z1413,Z1413⟩,⟨(R Z2699 u84 84),(R (R Z7155 u40 40) u74 74),(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3699⟩,⟨⟨(R Z482 u42 42),(R (R (R Z5277 u20 20) u38 38) u84 84),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1788,(R Z6600 u122 122),Z1788,Z1788⟩,⟨(R u63 Z3025 63),(R (R Z7290 u82 82) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3880⟩,⟨⟨(R u79 Z744 79),(R Z5721 u38 38),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2071,(R Z6761 u82 82),Z2071,Z2071⟩,⟨(R u127 Z3249 127),(R (R Z7807 u105 105) u122 122),(R u127 Z3249 127),(R u127 Z3249 127)⟩,Z4550⟩,⟨⟨(R Z1153 u24 24),Z6018,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7010 u70 70) u105 105),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3434,Z4977⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4989,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R Z6030 u70 70) u74 74),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u108 Z2498 108),(R (R Z7019 u40 40) u70 70),(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3458⟩,⟨⟨(R u65 Z233 65),Z5182,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1427,(R Z6204 u82 82),Z1427,Z1427⟩,⟨(R u113 Z2743 113),(R (R (R Z7161 u74 74) u105 105) u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3716⟩,⟨⟨(R u15 Z513 15),(R (R (R Z5284 u20 20) u38 38) u84 84),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1814 u97 97),(R Z6616 u110 110),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u127 Z3045 127),Z7335,(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3886⟩,⟨⟨(R u79 Z749 79),Z5740,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2078,(R Z6785 u85 85),Z2078,Z2078⟩,⟨(R u127 Z3254 127),(R (R Z7817 u118 118) u122 122),(R u127 Z3254 127),(R u127 Z3254 127)⟩,Z4710⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5028 u38 38),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1282,(R (R Z6085 u70 70) u110 110),Z1282,Z1282⟩,⟨(R u113 Z2534 113),(R (R Z7044 u74 74) u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3517⟩,⟨⟨(R u15 Z318 15),(R (R Z5224 u20 20) u84 84),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1499 u85 85),Z6246,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u127 Z2834 127),(R (R Z7194 u82 82) u85 85),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3762⟩,⟨⟨Z576,(R (R Z5312 u20 20) u84 84),Z576,Z576⟩,⟨(R u108 (R u98 Z1858 98) 108),(R Z6662 u105 105),(R u108 (R u98 Z1858 98) 108),(R u108 (R u98 Z1858 98) 108)⟩,⟨(R Z3094 u44 44),(R Z7453 u85 85),(R Z3094 u44 44),(R Z3094 u44 44)⟩,(R (R Z4121 u20 20) u84 84)⟩,⟨⟨(R u15 Z768 15),(R Z5802 u38 38),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u108 (R u106 Z2270 106) 108),(R (R Z6867 u40 40) u118 118),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u63 Z3273 63),(R (R Z7849 u110 110) u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩,(R (R Z4773 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5063 u20 20) u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R (R Z1338 u74 74) u82 82) u122 122),(R Z6122 u74 74),(R (R (R Z1338 u74 74) u82 82) u122 122),(R (R (R Z1338 u74 74) u82 82) u122 122)⟩,⟨(R u49 Z2608 49),(R (R Z7074 u74 74) u85 85),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3595⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z5245 u20 20) u84 84),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1553,(R (R Z6322 u40 40) u85 85),Z1553,Z1553⟩,⟨(R u88 Z2892 88),(R Z7230 u82 82),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3814⟩,⟨⟨(R u15 Z620 15),(R Z5542 u38 38),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1911,(R Z6706 u122 122),Z1911,Z1911⟩,⟨(R u63 Z3128 63),(R Z7604 u122 122),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R (R Z4214 u20 20) u84 84)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5864,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2295,(R (R (R Z6900 u70 70) u74 74) u122 122),Z2295,Z2295⟩,Z3323,Z4907⟩⟩,⟨⟨⟨(R Z167 u20 20),Z5125,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1393,(R (R Z6164 u74 74) u118 118),Z1393,Z1393⟩,⟨Z2664,(R (R Z7116 u74 74) u118 118),Z2664,Z2664⟩,Z3663⟩,⟨⟨(R u65 Z449 65),(R (R Z5265 u20 20) u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6488 u118 118),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2976,(R (R (R Z7274 u40 40) u82 82) u110 110),Z2976,Z2976⟩,Z3858⟩,⟨⟨Z676,(R Z5621 u38 38),Z676,Z676⟩,⟨Z2057,(R Z6739 u74 74),Z2057,Z2057⟩,⟨Z3194,(R (R Z7676 u105 105) u118 118),Z3194,Z3194⟩,(R (R Z4250 u20 20) u84 84)⟩,⟨⟨(R Z967 u84 84),(R Z5972 u85 85),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z2370 u38 38) u42 42),(R (R Z6938 u70 70) u85 85),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,Z3392,(R (R Z4932 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5004,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R Z6035 u70 70) u82 82),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u49 Z2511 49),(R (R Z7024 u70 70) u105 105),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3465⟩,⟨⟨Z258,Z5192,Z258,Z258⟩,⟨(R Z1441 u84 84),(R (R Z6212 u82 82) u105 105),(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨(R Z2774 u38 38),(R (R Z7171 u74 74) u122 122),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3724⟩,⟨⟨(R u15 Z531 15),(R (R Z5299 u20 20) u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1828,(R (R Z6637 u40 40) u110 110),Z1828,Z1828⟩,⟨(R u127 Z3057 127),(R Z7363 u40 40),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3978⟩,⟨⟨(R u79 Z753 79),Z5749,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2099,(R Z6817 u122 122),Z2099,Z2099⟩,⟨(R u127 Z3258 127),(R (R (R Z7822 u40 40) u105 105) u122 122),(R u127 Z3258 127),(R u127 Z3258 127)⟩,(R (R Z4734 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5044,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1287,(R Z6092 u70 70),Z1287,Z1287⟩,⟨(R u49 Z2542 49),(R (R (R Z7049 u74 74) u82 82) u110 110),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3536⟩,⟨⟨(R u79 Z331 79),(R (R Z5229 u20 20) u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u94 Z1532 94),(R Z6268 u40 40),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u127 Z2846 127),(R (R Z7199 u82 82) u85 85),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3767⟩,⟨⟨(R Z587 u44 44),Z5456,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u108 Z1862 108),(R (R Z6667 u105 105) u118 118),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u108 Z3105 108),(R Z7465 u85 85),(R u108 Z3105 108),(R u108 Z3105 108)⟩,Z4158⟩,⟨⟨(R u79 Z789 79),(R Z5809 u38 38),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u108 Z2274 108),(R (R Z6880 u110 110) u122 122),(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u127 Z3293 127),(R (R Z4780 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5068 u20 20) u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1361,(R Z6140 u74 74),Z1361,Z1361⟩,⟨(R u113 Z2622 113),(R (R (R Z7081 u74 74) u85 85) u122 122),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3615⟩,⟨⟨(R u88 Z398 88),(R (R (R Z5249 u20 20) u38 38) u84 84),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6338 u85 85),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u88 Z2904 88),(R Z7235 u82 82),(R u88 Z2904 88),(R u88 Z2904 88)⟩,Z3826⟩,⟨⟨(R u15 Z634 15),(R Z5553 u38 38),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1922 u97 97),(R (R Z6712 u118 118) u122 122),(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u127 Z3151 127),(R (R Z7632 u118 118) u122 122),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R (R (R Z4219 u20 20) u38 38) u84 84)⟩,⟨⟨(R Z888 u20 20),Z5872,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z2318,(R (R Z6908 u70 70) u82 82),Z2318,Z2318⟩,Z3328,Z4917⟩⟩,⟨⟨⟨Z189,Z5146,Z189,Z189⟩,⟨Z1398,(R (R Z6168 u74 74) u122 122),Z1398,Z1398⟩,⟨(R Z2671 u20 20),(R (R Z7144 u74 74) u122 122),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3670⟩,⟨⟨Z465,(R (R Z5269 u20 20) u84 84),Z465,Z465⟩,⟨(R u106 (R u98 Z1752 98) 106),(R Z6576 u40 40),(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,⟨(R Z2988 u42 42),(R (R (R Z7279 u82 82) u105 105) u110 110),(R Z2988 u42 42),(R Z2988 u42 42)⟩,Z3864⟩,⟨⟨(R Z695 u30 30),Z5694,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z2061,(R (R Z6746 u74 74) u118 118),Z2061,Z2061⟩,⟨(R (R (R Z3224 u110 110) u118 118) u122 122),(R (R Z7687 u118 118) u122 122),(R (R (R Z3224 u110 110) u118 118) u122 122),(R (R (R Z3224 u110 110) u118 118) u122 122)⟩,Z4410⟩,⟨⟨(R Z1045 u22 22),(R Z6002 u40 40),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6973 u70 70),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3399,(R (R Z4936 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5009,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1241,(R Z6054 u70 70),Z1241,Z1241⟩,⟨(R u49 Z2524 49),(R (R (R Z7032 u70 70) u110 110) u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3491⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z5211 u20 20) u84 84),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1446 u84 84),(R Z6222 u82 82),(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7179 u82 82),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3745⟩,⟨⟨(R u79 Z550 79),(R (R Z5304 u20 20) u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u108 (R u98 Z1846 98) 108),(R Z6644 u40 40),(R u108 (R u98 Z1846 98) 108),(R u108 (R u98 Z1846 98) 108)⟩,⟨Z3068,(R Z7396 u122 122),Z3068,Z3068⟩,Z4006⟩,⟨⟨(R u15 Z760 15),(R Z5755 u38 38),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2108 u42 42),(R Z6827 u118 118),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3265 63),(R (R Z7830 u40 40) u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩,Z4754⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5050,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1296,(R (R Z6099 u70 70) u122 122),Z1296,Z1296⟩,⟨(R u49 Z2548 49),(R (R Z7053 u74 74) u85 85),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3553⟩,⟨⟨(R u79 Z344 79),(R (R Z5233 u20 20) u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u94 (R u86 Z1537 86) 94),(R Z6278 u110 110),(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,⟨Z2860,(R Z7218 u82 82),Z2860,Z2860⟩,Z3774⟩,⟨⟨(R Z591 u44 44),Z5509,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1885,(R (R Z6672 u105 105) u122 122),Z1885,Z1885⟩,⟨Z3115,(R (R Z7471 u40 40) u85 85),Z3115,Z3115⟩,(R (R Z4198 u20 20) u84 84)⟩,⟨⟨(R u79 Z794 79),(R Z5813 u38 38),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u108 (R u106 Z2281 106) 108),(R (R Z6885 u70 70) u74 74),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,(R u127 Z3298 127),Z4816⟩⟩,⟨⟨⟨Z139,(R (R Z5072 u20 20) u84 84),Z139,Z139⟩,⟨Z1370,(R (R Z6148 u74 74) u105 105),Z1370,Z1370⟩,⟨(R u113 Z2633 113),(R Z7104 u74 74),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3619⟩,⟨⟨(R u1 Z408 1),(R (R Z5255 u20 20) u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6448 u122 122),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2914 49),(R (R Z7261 u82 82) u110 110),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3831⟩,⟨⟨(R u79 Z647 79),(R Z5558 u38 38),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1977,(R (R Z6725 u70 70) u105 105),Z1977,Z1977⟩,⟨(R u127 Z3162 127),(R Z7663 u110 110),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R (R Z4237 u20 20) u84 84)⟩,⟨⟨(R Z939 u20 20),(R Z5938 u110 110),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R (R Z2343 u105 105) u110 110),(R (R (R Z6913 u70 70) u82 82) u110 110),(R (R Z2343 u105 105) u110 110),(R (R Z2343 u105 105) u110 110)⟩,Z3357,(R (R Z4923 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z193 u84 84),Z5156,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1406,(R (R Z6176 u82 82) u85 85),Z1406,Z1406⟩,⟨(R Z2696 u84 84),(R (R Z7151 u74 74) u122 122),(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3686⟩,⟨⟨Z476,(R (R Z5274 u20 20) u84 84),Z476,Z476⟩,⟨(R u98 (R Z1761 u97 97) 98),(R Z6588 u110 110),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨Z3018,(R (R Z7287 u82 82) u110 110),Z3018,Z3018⟩,Z3875⟩,⟨⟨(R u15 Z741 15),(R Z5717 u38 38),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2068,(R Z6756 u82 82),Z2068,Z2068⟩,⟨(R u63 Z3242 63),(R (R Z7793 u110 110) u122 122),(R u63 Z3242 63),(R u63 Z3242 63)⟩,Z4522⟩,⟨⟨Z1141,(R Z6008 u105 105),Z1141,Z1141⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6979 u70 70),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3420,Z4968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5017,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1262,(R (R Z6074 u40 40) u70 70),Z1262,Z1262⟩,⟨(R u113 Z2529 113),(R (R (R Z7036 u70 70) u118 118) u122 122),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3498⟩,⟨⟨(R u15 Z308 15),(R (R Z5218 u20 20) u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1471 u30 30),(R (R Z6230 u82 82) u122 122),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u63 Z2815 63),(R (R Z7186 u82 82) u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3758⟩,⟨⟨Z562,(R (R Z5308 u20 20) u84 84),Z562,Z562⟩,⟨(R u108 Z1853 108),(R (R Z6650 u40 40) u122 122),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z3082,(R Z7426 u85 85),Z3082,Z3082⟩,Z4038⟩,⟨⟨(R u15 Z764 15),Z5779,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u108 Z2223 108),(R Z6859 u110 110),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3269 63),(R (R (R Z7838 u105 105) u110 110) u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩,(R (R Z4769 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5058 u20 20) u84 84),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1303,(R Z6106 u74 74),Z1303,Z1303⟩,⟨(R u49 Z2595 49),(R (R Z7066 u74 74) u118 118),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3585⟩,⟨⟨Z354,(R (R Z5237 u20 20) u84 84),Z354,Z354⟩,⟨(R u94 (R u86 Z1543 86) 94),(R Z6286 u118 118),(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7224 u82 82),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3800⟩,⟨⟨(R u108 Z610 108),Z5532,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R Z1894 u38 38),(R (R Z6698 u110 110) u122 122),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z3124,(R (R (R Z7484 u85 85) u110 110) u118 118),Z3124,Z3124⟩,(R (R Z4209 u20 20) u84 84)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5853,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u108 Z2285 108),(R (R (R Z6895 u70 70) u74 74) u105 105),(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3318,(R Z4859 u38 38)⟩⟩,⟨⟨⟨Z159,Z5109,Z159,Z159⟩,⟨Z1388,(R Z6158 u74 74),Z1388,Z1388⟩,⟨Z2647,(R Z7110 u74 74),Z2647,Z2647⟩,Z3649⟩,⟨⟨(R u1 Z421 1),(R (R Z5260 u20 20) u84 84),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R Z1629 u30 30),(R Z6468 u40 40),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2953 113),(R Z7269 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3847⟩,⟨⟨(R u79 Z659 79),Z5604,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z2025,(R Z6732 u74 74),Z2025,Z2025⟩,⟨Z3177,(R (R Z7671 u40 40) u118 118),Z3177,Z3177⟩,(R (R Z4242 u20 20) u84 84)⟩,⟨⟨Z961,(R Z5962 u82 82),Z961,Z961⟩,⟨Z2352,(R Z6920 u70 70),Z2352,Z2352⟩,Z3376,(R (R Z4927 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5164 u38 38),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1418 u20 20),(R Z6188 u82 82),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨Z2700,(R (R (R Z7156 u40 40) u74 74) u118 118),Z2700,Z2700⟩,Z3701⟩,⟨⟨(R Z483 u42 42),(R (R (R Z5279 u20 20) u38 38) u84 84),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1789,(R Z6602 u40 40),Z1789,Z1789⟩,⟨(R u63 Z3030 63),(R (R Z7291 u82 82) u122 122),(R u63 Z3030 63),(R u63 Z3030 63)⟩,Z3881⟩,⟨⟨(R u79 Z745 79),(R Z5724 u38 38),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2072,(R (R Z6762 u82 82) u118 118),Z2072,Z2072⟩,⟨(R u127 Z3250 127),(R Z7812 u110 110),(R u127 Z3250 127),(R u127 Z3250 127)⟩,Z4578⟩,⟨⟨(R Z1154 u24 24),(R Z6022 u118 118),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2454,(R (R Z7012 u70 70) u110 110),Z2454,Z2454⟩,Z3437,Z4980⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4998,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R Z6031 u70 70) u74 74),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R Z2504 u110 110),(R (R (R Z7020 u40 40) u70 70) u118 118),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3460⟩,⟨⟨(R u65 Z238 65),Z5185,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1430,(R (R Z6206 u40 40) u82 82),Z1430,Z1430⟩,⟨(R (R Z2750 u85 85) u118 118),(R (R (R Z7168 u74 74) u110 110) u118 118),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,Z3718⟩,⟨⟨(R u15 Z517 15),(R (R Z5288 u20 20) u84 84),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1815 u97 97),Z6620,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u127 Z3049 127),(R Z7337 u105 105),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R (R Z3907 u20 20) u84 84)⟩,⟨⟨(R u79 Z750 79),Z5742,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2079,(R (R Z6786 u40 40) u85 85),Z2079,Z2079⟩,⟨(R u127 Z3255 127),(R (R (R Z7819 u40 40) u105 105) u110 110),(R u127 Z3255 127),(R u127 Z3255 127)⟩,Z4722⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5032,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1283,(R (R Z6086 u70 70) u110 110),Z1283,Z1283⟩,⟨(R u113 Z2536 113),(R (R Z7045 u74 74) u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3519⟩,⟨⟨(R u15 Z320 15),(R (R Z5225 u20 20) u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u94 Z1527 94),Z6248,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u127 Z2837 127),(R (R (R Z7195 u40 40) u82 82) u85 85),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3763⟩,⟨⟨Z579,Z5418,Z579,Z579⟩,⟨(R u108 (R u98 Z1859 98) 108),(R Z6663 u105 105),(R u108 (R u98 Z1859 98) 108),(R u108 (R u98 Z1859 98) 108)⟩,⟨(R Z3095 u44 44),(R (R Z7461 u40 40) u85 85),(R Z3095 u44 44),(R Z3095 u44 44)⟩,(R (R Z4122 u20 20) u84 84)⟩,⟨⟨(R u79 Z785 79),(R Z5803 u38 38),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u108 (R u106 Z2271 106) 108),(R (R Z6868 u40 40) u122 122),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u63 Z3274 63),(R (R Z7850 u110 110) u122 122),(R u63 Z3274 63),(R u63 Z3274 63)⟩,(R (R Z4774 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5064 u20 20) u38 38) u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1341,(R Z6134 u74 74),Z1341,Z1341⟩,⟨(R u49 Z2609 49),(R (R (R Z7075 u40 40) u74 74) u85 85),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3596⟩,⟨⟨(R u88 Z385 88),(R (R Z5246 u20 20) u84 84),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6323 u40 40) u85 85),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u88 Z2895 88),(R (R Z7231 u40 40) u82 82),(R u88 Z2895 88),(R u88 Z2895 88)⟩,Z3816⟩,⟨⟨(R u15 Z621 15),Z5543,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1918 u97 97),(R Z6708 u122 122),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u63 Z3136 63),(R (R Z7617 u40 40) u122 122),(R u63 Z3136 63),(R u63 Z3136 63)⟩,(R (R Z4215 u20 20) u84 84)⟩,⟨⟨(R (R Z885 u20 20) u22 22),Z5868,(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z2300,(R (R (R Z6902 u70 70) u82 82) u85 85),Z2300,Z2300⟩,Z3324,Z4908⟩⟩,⟨⟨⟨Z172,Z5138,Z172,Z172⟩,⟨Z1394,(R (R Z6165 u74 74) u122 122),Z1394,Z1394⟩,⟨Z2668,(R (R Z7117 u74 74) u122 122),Z2668,Z2668⟩,Z3665⟩,⟨⟨(R (R Z455 u74 74) u105 105),(R (R Z5266 u20 20) u84 84),(R (R Z455 u74 74) u105 105),(R (R Z455 u74 74) u105 105)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6490 u122 122),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2978,(R (R Z7275 u40 40) u82 82),Z2978,Z2978⟩,Z3860⟩,⟨⟨Z682,Z5639,Z682,Z682⟩,⟨Z2058,(R (R Z6741 u40 40) u74 74),Z2058,Z2058⟩,⟨Z3198,(R Z7682 u110 110),Z3198,Z3198⟩,(R (R Z4251 u20 20) u84 84)⟩,⟨⟨Z969,Z5996,Z969,Z969⟩,⟨(R (R Z2373 u38 38) u42 42),(R (R (R Z6939 u40 40) u70 70) u85 85),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,Z3394,(R (R Z4933 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5006,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z6036 u70 70) u82 82),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u49 Z2514 49),(R (R (R Z7025 u70 70) u105 105) u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3467⟩,⟨⟨(R Z269 u38 38),(R (R Z5208 u20 20) u84 84),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1442 u84 84),(R (R Z6218 u82 82) u110 110),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R Z2775 u22 22),(R (R (R Z7172 u74 74) u118 118) u122 122),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3733⟩,⟨⟨(R u79 Z539 79),(R (R Z5300 u20 20) u84 84),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R (R (R Z1840 u34 34) u40 40) u44 44),(R (R Z6638 u40 40) u110 110),(R (R (R Z1840 u34 34) u40 40) u44 44),(R (R (R Z1840 u34 34) u40 40) u44 44)⟩,⟨(R u127 Z3061 127),(R (R Z7379 u40 40) u110 110),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R Z3982 u20 20) u84 84)⟩,⟨⟨(R u79 Z754 79),Z5751,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z2104 u42 42),(R Z6822 u40 40),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3259 127),(R (R Z7827 u40 40) u110 110),(R u127 Z3259 127),(R u127 Z3259 127)⟩,Z4740⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5046,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1288,(R (R Z6094 u70 70) u118 118),Z1288,Z1288⟩,⟨(R u49 Z2543 49),(R (R Z7050 u74 74) u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3539⟩,⟨⟨(R u79 Z334 79),(R (R Z5230 u20 20) u84 84),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u94 Z1533 94),(R Z6270 u105 105),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u127 Z2852 127),(R (R (R Z7200 u82 82) u85 85) u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3769⟩,⟨⟨(R Z588 u44 44),Z5460,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1863,(R (R Z6668 u105 105) u118 118),Z1863,Z1863⟩,⟨Z3106,(R (R Z7467 u85 85) u122 122),Z3106,Z3106⟩,Z4178⟩,⟨⟨(R u79 Z790 79),(R Z5810 u38 38),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u108 Z2278 108),(R Z6882 u122 122),(R u108 Z2278 108),(R u108 Z2278 108)⟩,(R u127 Z3295 127),(R (R Z4781 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5069 u20 20) u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1364,(R (R Z6142 u40 40) u74 74),Z1364,Z1364⟩,⟨(R u113 Z2623 113),(R Z7095 u74 74),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3616⟩,⟨⟨(R u88 Z399 88),(R (R Z5250 u20 20) u84 84),(R u88 Z399 88),(R u88 Z399 88)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6346 u85 85) u122 122),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u88 Z2905 88),(R (R Z7236 u82 82) u118 118),(R u88 Z2905 88),(R u88 Z2905 88)⟩,Z3828⟩,⟨⟨Z643,(R Z5554 u38 38),Z643,Z643⟩,⟨(R Z1923 u97 97),(R (R Z6713 u70 70) u74 74),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u127 Z3152 127),(R Z7653 u40 40),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R (R Z4222 u20 20) u84 84)⟩,⟨⟨(R Z889 u22 22),Z5890,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z2319,(R (R Z6909 u70 70) u82 82),Z2319,Z2319⟩,Z3351,Z4919⟩⟩,⟨⟨⟨(R Z190 u84 84),Z5147,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1400,(R Z6170 u82 82),Z1400,Z1400⟩,⟨Z2678,(R (R Z7146 u74 74) u105 105),Z2678,Z2678⟩,Z3680⟩,⟨⟨Z470,(R (R Z5271 u20 20) u84 84),Z470,Z470⟩,⟨(R u106 (R u98 Z1753 98) 106),(R Z6579 u105 105),(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,⟨(R Z2989 u42 42),(R (R Z7280 u82 82) u105 105),(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z3866⟩,⟨⟨(R (R (R Z719 u70 70) u74 74) u110 110),(R Z5708 u38 38),(R (R (R Z719 u70 70) u74 74) u110 110),(R (R (R Z719 u70 70) u74 74) u110 110)⟩,⟨Z2064,(R (R Z6747 u74 74) u122 122),Z2064,Z2064⟩,⟨(R u63 Z3233 63),(R (R Z7778 u40 40) u110 110),(R u63 Z3233 63),(R u63 Z3233 63)⟩,Z4418⟩,⟨⟨(R Z1046 u22 22),(R Z6004 u40 40),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6975 u40 40) u70 70),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3412,Z4955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5010,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1248,(R Z6056 u70 70),Z1248,Z1248⟩,⟨(R u113 Z2525 113),(R (R (R Z7033 u70 70) u110 110) u122 122),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3493⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z5212 u20 20) u84 84),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1447,(R (R Z6226 u82 82) u118 118),Z1447,Z1447⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z7180 u82 82),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3746⟩,⟨⟨(R u79 Z551 79),(R (R Z5305 u20 20) u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u98 Z1847 98),(R (R Z6646 u40 40) u118 118),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z3071,(R (R Z7397 u118 118) u122 122),Z3071,Z3071⟩,Z4009⟩,⟨⟨(R u15 Z761 15),(R Z5756 u38 38),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2189,(R Z6828 u122 122),Z2189,Z2189⟩,⟨(R u63 Z3266 63),(R (R Z7831 u40 40) u122 122),(R u63 Z3266 63),(R u63 Z3266 63)⟩,Z4757⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5051,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1297,(R (R Z6100 u70 70) u122 122),Z1297,Z1297⟩,⟨(R u49 Z2550 49),(R Z7056 u74 74),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3559⟩,⟨⟨(R u79 Z346 79),(R (R Z5234 u20 20) u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u94 Z1539 94),(R Z6280 u110 110),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2870,(R Z7219 u82 82),Z2870,Z2870⟩,Z3793⟩,⟨⟨(R u108 Z600 108),Z5510,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1886,(R Z6690 u110 110),Z1886,Z1886⟩,⟨(R u108 Z3116 108),(R (R (R Z7472 u40 40) u85 85) u118 118),(R u108 Z3116 108),(R u108 Z3116 108)⟩,(R (R Z4199 u20 20) u84 84)⟩,⟨⟨Z810,(R Z5816 u38 38),Z810,Z810⟩,⟨(R u108 (R u106 Z2282 106) 108),(R (R Z6889 u70 70) u74 74),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,(R u127 Z3299 127),Z4821⟩⟩,⟨⟨⟨Z141,Z5104,Z141,Z141⟩,⟨Z1371,(R (R Z6154 u74 74) u110 110),Z1371,Z1371⟩,⟨(R u113 Z2634 113),(R (R Z7105 u74 74) u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3620⟩,⟨⟨(R u1 Z411 1),(R (R Z5256 u20 20) u84 84),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1606,Z6460,Z1606,Z1606⟩,⟨(R u49 Z2920 49),(R (R Z7264 u82 82) u122 122),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3832⟩,⟨⟨(R u79 Z648 79),Z5577,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z2001 u40 40),(R (R Z6727 u70 70) u110 110),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z3164 127),(R (R Z7667 u40 40) u105 105),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R (R Z4238 u20 20) u84 84)⟩,⟨⟨(R Z940 u20 20),(R Z5954 u70 70),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z2344 u105 105) u110 110),(R (R Z6914 u70 70) u82 82),(R (R Z2344 u105 105) u110 110),(R (R Z2344 u105 105) u110 110)⟩,Z3359,(R (R Z4924 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5160 u38 38),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1407,(R Z6182 u82 82),Z1407,Z1407⟩,⟨(R Z2697 u84 84),(R (R (R Z7152 u40 40) u74 74) u105 105),(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3688⟩,⟨⟨Z480,(R (R Z5275 u20 20) u84 84),Z480,Z480⟩,⟨Z1765,(R Z6594 u118 118),Z1765,Z1765⟩,⟨(R u63 Z3019 63),(R (R (R Z7288 u82 82) u110 110) u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z3878⟩,⟨⟨(R u79 Z742 79),(R Z5719 u38 38),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2069,(R (R Z6757 u40 40) u82 82),Z2069,Z2069⟩,⟨(R u63 Z3247 63),(R (R Z7804 u105 105) u110 110),(R u63 Z3247 63),(R u63 Z3247 63)⟩,Z4534⟩,⟨⟨Z1142,(R Z6014 u110 110),Z1142,Z1142⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6980 u70 70) u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3432,Z4969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5020,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1264,(R (R Z6078 u70 70) u105 105),Z1264,Z1264⟩,⟨(R u113 Z2530 113),(R (R (R Z7038 u74 74) u82 82) u85 85),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3500⟩,⟨⟨(R u15 Z309 15),(R (R Z5220 u20 20) u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u94 Z1479 94),(R (R Z6231 u82 82) u122 122),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u63 Z2820 63),(R (R Z7187 u82 82) u122 122),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3759⟩,⟨⟨Z565,(R (R Z5309 u20 20) u84 84),Z565,Z565⟩,⟨(R u108 (R u98 Z1855 98) 108),(R (R Z6658 u105 105) u110 110),(R u108 (R u98 Z1855 98) 108),(R u108 (R u98 Z1855 98) 108)⟩,⟨Z3086,(R (R Z7430 u85 85) u110 110),Z3086,Z3086⟩,Z4046⟩,⟨⟨(R u15 Z765 15),Z5782,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u108 Z2224 108),(R Z6862 u122 122),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3270 63),(R (R (R Z7839 u105 105) u110 110) u122 122),(R u63 Z3270 63),(R u63 Z3270 63)⟩,(R (R Z4770 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5059 u20 20) u84 84),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1304,(R Z6108 u74 74),Z1304,Z1304⟩,⟨(R u49 Z2596 49),(R (R Z7067 u74 74) u122 122),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3589⟩,⟨⟨Z364,(R (R Z5239 u20 20) u84 84),Z364,Z364⟩,⟨(R u94 (R u86 Z1544 86) 94),(R Z6288 u118 118),(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7225 u82 82) u118 118),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3810⟩,⟨⟨(R u108 Z611 108),Z5537,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1896 u38 38),(R (R Z6700 u110 110) u122 122),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z3125 63),(R (R Z7487 u85 85) u122 122),(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R (R Z4210 u20 20) u84 84)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5854,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u108 Z2286 108),(R (R (R Z6897 u70 70) u74 74) u110 110),(R u108 Z2286 108),(R u108 Z2286 108)⟩,Z3319,Z4862⟩⟩,⟨⟨⟨(R Z162 u20 20),Z5110,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1389,(R Z6160 u74 74),Z1389,Z1389⟩,⟨Z2652,(R (R Z7111 u40 40) u74 74),Z2652,Z2652⟩,Z3652⟩,⟨⟨(R u1 Z424 1),(R (R Z5262 u20 20) u84 84),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z6470 u105 105),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2956 113),(R (R Z7270 u82 82) u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3848⟩,⟨⟨(R u79 Z660 79),Z5606,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2027,(R (R Z6733 u74 74) u85 85),Z2027,Z2027⟩,⟨Z3182,(R (R Z7672 u40 40) u122 122),Z3182,Z3182⟩,(R (R Z4243 u20 20) u84 84)⟩,⟨⟨(R Z964 u84 84),Z5966,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2358,(R (R Z6925 u40 40) u70 70),Z2358,Z2358⟩,Z3378,(R (R (R Z4928 u20 20) u38 38) u84 84)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z5171,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1423,(R Z6198 u82 82),Z1423,Z1423⟩,⟨(R u49 Z2706 49),(R (R (R Z7157 u40 40) u74 74) u122 122),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3703⟩,⟨⟨(R Z484 u42 42),(R (R (R Z5281 u20 20) u38 38) u84 84),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1791,(R Z6607 u105 105),Z1791,Z1791⟩,⟨(R u63 Z3031 63),(R (R (R Z7292 u82 82) u118 118) u122 122),(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z3882⟩,⟨⟨(R u79 Z746 79),Z5728,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2073,(R (R Z6763 u82 82) u122 122),Z2073,Z2073⟩,⟨(R u127 Z3251 127),(R (R Z7814 u110 110) u122 122),(R u127 Z3251 127),(R u127 Z3251 127)⟩,Z4638⟩,⟨⟨(R u88 Z1162 88),(R Z6024 u118 118),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2477 u44 44),(R (R Z7015 u70 70) u122 122),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3445,Z4981⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20002 ok20002)
