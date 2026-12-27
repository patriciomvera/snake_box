import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib
namespace Q7.Orbit003356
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
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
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

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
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

end Q7.Orbit003356
namespace Cert003356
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
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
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
end Cert003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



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
private def s28923 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375457) (lf 57349) (lf 57349)) (node (lf 100616656707719) (lf 7379517370382741323804) (lf 100616656707719) (lf 100616656707719)) (node (lf 1581121) (lf 1130531059349127182) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 882795691481792544) (lf 1925351) (lf 1925351))) (node (node (lf 13490004103) (lf 918820090991370268) (lf 13490004103) (lf 13490004103)) (node (lf 130304007577765) (lf 139649252048936) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729796874309) (lf 1130534361507938372) (lf 57729796874309) (lf 57729796874309)) (node (lf 1941613) (lf 8781478931584518651940) (lf 1941613) (lf 1941613))) (node (node (lf 3422740499) (lf 13422362691) (lf 3422740499) (lf 3422740499)) (node (lf 101716973625493) (lf 105564793733166) (lf 101716973625493) (lf 101716973625493)) (node (lf 1712209) (lf 8707610875103090622472) (lf 1712209) (lf 1712209)) (node (lf 140204310192311) (lf 16376004724) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10330428900450345598984) (lf 6715425574329711493144) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 101716973658265) (lf 9371909859828724056118) (lf 101716973658265) (lf 101716973658265)) (node (lf 614427) (lf 11812323342) (lf 614427) (lf 614427)) (node (lf 3195173) (lf 8781713142954398154832) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7158066364012550996100) (lf 3285391) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31338833158153) (lf 112160655638556) (lf 31338833158153) (lf 31338833158153)) (node (lf 9445602264933595545776) (lf 138001997414432) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7852564549) (lf 114361021104160) (lf 7852564549) (lf 7852564549))) (node (node (lf 909820592747806859) (lf 1008898686447255592) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 11142328850567594852366) (lf 9371756731943835041836) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8560226109437932765320) (lf 15972917358) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 909359) (lf 1098975077242667046) (lf 909359) (lf 909359))) (node (node (lf 99516071190675) (lf 1008923975214694486) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424767508519) (lf 9371954891426951331886) (lf 65424767508519) (lf 65424767508519)) (node (lf 5839167571) (lf 1153022668803866632) (lf 5839167571) (lf 5839167571)) (node (lf 2056315) (lf 8560181064089500958776) (lf 2056315) (lf 2056315))) (node (node (lf 85837127663781805736280076) (lf 105563317338136) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1007679) (lf 8265105220901695832128) (lf 1007679) (lf 1007679)) (node (lf 6510321693) (lf 140747420729364) (lf 6510321693) (lf 6510321693)) (node (lf 3277107) (lf 1153052362329145452) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13221601413) (lf 3383707) (lf 13221601413) (lf 13221601413)) (node (lf 101716168319113) (lf 94569274638376) (lf 101716168319113) (lf 101716168319113)) (node (lf 55531042086981) (lf 16845684774) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047274567) (lf 13288128544) (lf 7047274567) (lf 7047274567))) (node (node (lf 13758734477) (lf 11677319203) (lf 13758734477) (lf 13758734477)) (node (lf 11879702701) (lf 109962706092076) (lf 11879702701) (lf 11879702701)) (node (lf 59928551661581) (lf 78074452492296) (lf 59928551661581) (lf 59928551661581)) (node (lf 202317522337872) (lf 17181229094) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 7822122132367603810436) (lf 6346382606463792283672) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 135801968320663) (lf 9371846808334429126708) (lf 135801968320663) (lf 135801968320663)) (node (lf 134704470204565) (lf 135249057988616) (lf 134704470204565) (lf 134704470204565)) (node (lf 9445881521099733975230) (lf 108864805060676) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 53330676293657) (lf 6641584557038233780252) (lf 53330676293657) (lf 53330676293657)) (node (lf 1126004373065187498) (lf 7896161338824648720460) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 8523604055) (lf 7305793440084505690132) (lf 8523604055) (lf 8523604055)) (lf 3473729))) (node (node (node (lf 13355786375) (lf 918823944382414872) (lf 13355786375) (lf 13355786375)) (node (lf 15772000427) (lf 7527136365566029725736) (lf 15772000427) (lf 15772000427)) (node (lf 6912811079) (lf 130853695766555) (lf 6912811079) (lf 6912811079)) (node (lf 1908841) (lf 91270471270436) (lf 1908841) (lf 1908841))) (node (node (lf 9597722761) (lf 1008906383028650038) (lf 9597722761) (lf 9597722761)) (node (lf 16308936883) (lf 7896017207143898185774) (lf 16308936883) (lf 16308936883)) (node (lf 8707800064226900869260) (lf 1062924286098145288) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16443416757) (lf 1071964475265761348) (lf 16443416757) (lf 16443416757))) (node (node (lf 12282159239) (lf 6641602569237720039448) (lf 12282159239) (lf 12282159239)) (node (lf 31339638497305) (lf 8265006136212335362102) (lf 31339638497305) (lf 31339638497305)) (node (lf 122609976533143) (lf 891809492638416908) (lf 122609976533143) (lf 122609976533143)) (node (lf 3211529) (lf 127556637229126) (lf 3211529) (lf 3211529))) (node (node (lf 95119098552453) (lf 7084333436405832597532) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362592311) (lf 1130511267736879112) (lf 4362592311) (lf 4362592311)) (node (lf 141302345474257) (lf 10066591766) (lf 141302345474257) (lf 141302345474257)) (lf 3490127)))) (node (node (node (node (lf 1204357) (lf 3490145) (lf 1204357) (lf 1204357)) (node (lf 6715398561535624495238) (lf 100066027552796) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1441187619047702584) (lf 1130494775867523092) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990891) (lf 1098968476816801824) (lf 1990891) (lf 1990891))) (node (node (lf 92919001325701) (lf 1008895937198424092) (lf 92919001325701) (lf 92919001325701)) (node (lf 130303739076749) (lf 7822203208151649861676) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912455614661) (lf 1130533262130511942) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315693613) (lf 114360215797796) (lf 7315693613) (lf 7315693613))) (node (node (lf 14161191059) (lf 963882483530252364) (lf 14161191059) (lf 14161191059)) (node (lf 134702859460773) (lf 109962840309806) (lf 134702859460773) (lf 134702859460773)) (node (lf 6510223433) (lf 882802293115224072) (lf 6510223433) (lf 6510223433)) (node (lf 17249001705) (lf 1099005864239333480) (lf 17249001705) (lf 17249001705))) (node (node (lf 101715094446217) (lf 8264952076524132401176) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953526441) (lf 7822320312737077985344) (lf 12953526441) (lf 12953526441)) (node (lf 1810635) (lf 1153049057485979662) (lf 1810635) (lf 1810635)) (node (lf 3162407) (lf 1153055658985029712) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483101701) (lf 3482023) (lf 2483101701) (lf 2483101701)) (node (lf 97318121824421) (lf 9371900838335818137628) (lf 97318121824421) (lf 97318121824421)) (node (lf 1153027620096901296) (lf 130849265942555) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16443580645) (lf 130853695766560) (lf 16443580645) (lf 16443580645))) (node (node (lf 24740957888517) (lf 810742501865848876) (lf 24740957888517) (lf 24740957888517)) (node (lf 131403519221927) (lf 7896026213243641315372) (lf 131403519221927) (lf 131403519221927)) (node (lf 1663051) (lf 2097403) (lf 1663051) (lf 1663051)) (node (lf 139654017663206) (lf 8707691956389057855526) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 117110136283283) (lf 1144031966183538774) (lf 117110136283283) (lf 117110136283283)) (node (lf 93694038668630720082395158) (lf 7822239241346715402292) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16309199059) (lf 7674737322161552801800) (lf 16309199059) (lf 16309199059)) (node (lf 2089211) (lf 8707800052675719594040) (lf 2089211) (lf 2089211))) (node (node (lf 120956816359564) (lf 7822338305145354944536) (lf 120956816359564) (lf 120956816359564)) (node (lf 1007659) (lf 9371954901322555981888) (lf 1007659) (lf 1007659)) (node (lf 15101305045) (lf 91269397528596) (lf 15101305045) (lf 15101305045)) (lf 3408183))) (node (node (node (lf 7231862348606289805445) (lf 3506559) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 128104984289417) (lf 7379508369780556333096) (lf 128104984289417) (lf 128104984289417)) (node (lf 117111747322053) (lf 101166881374235) (lf 117111747322053) (lf 117111747322053)) (node (lf 7986798631) (lf 1071971067906097184) (lf 7986798631) (lf 7986798631))) (node (node (lf 7527046286980775231620) (lf 1144009971319988270) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 106114751766697) (lf 112161729380396) (lf 106114751766697) (lf 106114751766697)) (node (lf 100344827939109294114947084) (lf 7674512142180183867400) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16443662515) (lf 1153051258119880742) (lf 16443662515) (lf 16443662515))) (node (node (lf 7822230220957885309060) (lf 7084252369413516525592) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9076626847213796245654) (lf 7896161325630509187124) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1098995421161226388) (lf 8781713103371979554824) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17249067201) (lf 1153035866970128452) (lf 17249067201) (lf 17249067201))) (node (node (lf 352291) (lf 92369446043676) (lf 352291) (lf 352291)) (node (lf 4362575901) (lf 9371909871923351961676) (lf 4362575901) (lf 4362575901)) (node (lf 1843423) (lf 108861583835156) (lf 1843423) (lf 1843423)) (lf 3195205))) (node (node (node (lf 11208417415) (lf 1008913529116033048) (lf 11208417415) (lf 11208417415)) (node (lf 1417261) (lf 105564391079976) (lf 1417261) (lf 1417261)) (node (lf 1035945575462789314) (lf 1130512370469748792) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638257833) (lf 828759099465728036) (lf 15638257833) (lf 15638257833))) (node (node (lf 14026924169) (lf 918839882200670272) (lf 14026924169) (lf 14026924169)) (node (lf 1482805) (lf 7084369475098456277038) (lf 1482805) (lf 1482805)) (node (lf 5436432455) (lf 6125057697579801018376) (lf 5436432455) (lf 5436432455)) (node (lf 69826975031351) (lf 1044943977013116998) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1253401) (lf 7895981166252251250712) (lf 1253401) (lf 1253401)) (node (lf 101717107974313) (lf 7822320307239519846454) (lf 101717107974313) (lf 101717107974313)) (node (lf 1108007568553951382) (lf 8707691942095406694412) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3260687) (lf 135253218738246) (lf 3260687) (lf 3260687))) (node (node (lf 125906229502117) (lf 8264925057125391384604) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523341879) (lf 16845438984) (lf 8523341879) (lf 8523341879)) (node (lf 140752589668560) (lf 11812388886) (lf 140752589668560) (lf 140752589668560)) (lf 3359063)))) (node (node (node (node (lf 1204359) (lf 3260771) (lf 1204359) (lf 1204359)) (node (lf 8486322024707295297670) (lf 7822284264148849655836) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1441187618913452064) (lf 1130538756333289492) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 1990819) (lf 936839987327189024) (lf 1990819) (lf 1990819))) (node (node (lf 13490266249) (lf 13087506460) (lf 13490266249) (lf 13490266249)) (node (lf 8707709976289488486540) (lf 9371729710346070769708) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912455614601) (lf 140754334302278) (lf 114912455614601) (lf 114912455614601)) (node (lf 1067481769849749676) (lf 1153049058962374692) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1220629) (lf 1144026463994478659) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759972) (lf 112161863598126) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510223437) (lf 1098975075229401096) (lf 6510223437) (lf 6510223437)) (node (lf 17248985273) (lf 140753461706862) (lf 17248985273) (lf 17248985273))) (node (node (lf 101165338624136) (lf 7896026202248525037592) (lf 101165338624136) (lf 101165338624136)) (node (lf 516157) (lf 7822338327135587500096) (lf 516157) (lf 516157)) (node (lf 2056415) (lf 738671705165398036) (lf 2056415) (lf 2056415)) (node (lf 3457325) (lf 130857722298476) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630683653) (lf 3211639) (lf 4630683653) (lf 4630683653)) (node (lf 97318121824393) (lf 123155772080156) (lf 97318121824393) (lf 97318121824393)) (node (lf 614467) (lf 1130504672546062372) (lf 614467) (lf 614467)) (node (lf 15906676933) (lf 12348489760) (lf 15906676933) (lf 15906676933))) (node (node (lf 11610988683) (lf 11544059948) (lf 11610988683) (lf 11610988683)) (node (lf 7010555477762724118670) (lf 7379562415175108132908) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15772262603) (lf 1099008059235991579) (lf 15772262603) (lf 15772262603)) (node (lf 139654017630382) (lf 108862791794726) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 99516071190661) (lf 15033983072) (lf 99516071190661) (lf 99516071190661)) (node (lf 93696104730989123407757334) (lf 9371765743541136310324) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1744981) (lf 8560226073697495678984) (lf 1744981) (lf 1744981)) (node (lf 14093884496544902529118) (lf 130854232637496) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12751913102) (lf 8265105198911463276568) (lf 12751913102) (lf 12751913102)) (node (lf 1548459) (lf 8265096218100487585864) (lf 1548459) (lf 1548459)) (node (lf 14832803997) (lf 11812372500) (lf 14832803997) (lf 14832803997)) (lf 3178809))) (node (node (node (lf 4764803079) (lf 878287699444989976) (lf 4764803079) (lf 4764803079)) (node (lf 8560081976655523119240) (lf 98967321215016) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 117111747289221) (lf 138001864065092) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638257863) (lf 16509747232) (lf 15638257863) (lf 15638257863))) (node (node (lf 1215997189164187654) (lf 1008905283517022260) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 864788446912544936) (lf 9371900847131911159852) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 130305886871693) (lf 82472499068936) (lf 130305886871693) (lf 130305886871693)) (node (lf 64328208916533) (lf 12349472824) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 100615582834835) (lf 7895909108658213191704) (lf 100615582834835) (lf 100615582834835)) (node (lf 35737953558581) (lf 9371909858729212428340) (lf 35737953558581) (lf 35737953558581)) (node (lf 65426781003847) (lf 96766418747404) (lf 65426781003847) (lf 65426781003847)) (node (lf 3195139) (lf 134153572876356) (lf 3195139) (lf 3195139))) (node (node (lf 1400995) (lf 7084324429206577840156) (lf 1400995) (lf 1400995)) (node (lf 12953559221) (lf 9371909876321398472788) (lf 12953559221) (lf 12953559221)) (node (lf 1843297) (lf 8707800032884510294036) (lf 1843297) (lf 1843297)) (lf 3391821))) (node (node (node (lf 40134926082057) (lf 1144003925751349272) (lf 40134926082057) (lf 40134926082057)) (node (lf 11068532865973856059428) (lf 109962437656616) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1035945575395639430) (lf 891820483057057819) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1049465172316979368) (lf 1062946280089419812) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 14027202701) (lf 12885426211) (lf 14027202701) (lf 14027202701)) (node (lf 64325524299813) (lf 8264961095818015064110) (lf 64325524299813) (lf 64325524299813)) (node (lf 7449698375) (lf 8560027915313891016712) (lf 7449698375) (lf 7449698375)) (node (lf 16577880247) (lf 13960085584) (lf 16577880247) (lf 16577880247))) (node (node (lf 31338296188951) (lf 6715398552731947221016) (lf 31338296188951) (lf 31338296188951)) (node (lf 106115288719513) (lf 9371846809433940754486) (lf 106115288719513) (lf 106115288719513)) (node (lf 761939) (lf 114358605185036) (lf 761939) (lf 761939)) (node (lf 3375389) (lf 1153052359779008582) (lf 3375389) (lf 3375389))) (node (node (lf 8412526037914533249156) (lf 7084360458003596869660) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1581247) (lf 138000521592844) (lf 1581247) (lf 1581247)) (node (lf 827427) (lf 8781587010278994346006) (lf 827427) (lf 827427)) (lf 3490135)))) (node (node (node (node (lf 1335435) (lf 3211625) (lf 1335435) (lf 1335435)) (node (lf 57727112241189) (lf 109961632350236) (lf 57727112241189) (lf 57727112241189)) (node (lf 141300197728441) (lf 137999849668640) (lf 141300197728441) (lf 141300197728441)) (node (lf 7852597349) (lf 140748628738080) (lf 7852597349) (lf 7852597349))) (node (node (lf 9597722763) (lf 819747502097350696) (lf 9597722763) (lf 9597722763)) (node (lf 61026049777679) (lf 7822230229749414133804) (lf 61026049777679) (lf 61026049777679)) (node (lf 128106595131529) (lf 15570108443) (lf 128106595131529) (lf 128106595131529)) (node (lf 1957999) (lf 11812519974) (lf 1957999) (lf 1957999))) (node (node (lf 46731190542357) (lf 14227767363) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857885867424645268) (lf 9371900848231422787630) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101206733) (lf 101164197019656) (lf 15101206733) (lf 15101206733)) (node (lf 140753999134904) (lf 107764488110136) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 1286173) (lf 7527136356769936703512) (lf 1286173) (lf 1286173)) (node (lf 1007677) (lf 9371864829330008408128) (lf 1007677) (lf 1007677)) (node (lf 1126021967398977738) (lf 9932374036) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 3440943) (lf 17181868148) (lf 3440943) (lf 3440943)))) (node (node (node (lf 11074084997) (lf 3187075) (lf 11074084997) (lf 11074084997)) (node (lf 128104447402121) (lf 7379472340983537303592) (lf 128104447402121) (lf 128104447402121)) (node (lf 1663171) (lf 96768164323366) (lf 1663171) (lf 1663171)) (node (lf 15369543845) (lf 936856480001851424) (lf 15369543845) (lf 15369543845))) (node (node (lf 11610988677) (lf 1144008871808360492) (lf 11610988677) (lf 11610988677)) (node (lf 8781505959783715618958) (lf 8265006130714777223212) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 42336231399437) (lf 140754334629998) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449944145) (lf 8781587019075087368230) (lf 7449944145) (lf 7449944145))) (node (node (lf 117108525670533) (lf 17046986878) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802102669463) (lf 8265006135112823734324) (lf 135802102669463) (lf 135802102669463)) (node (lf 134704470319301) (lf 127552476479496) (lf 134704470319301) (lf 134704470319301)) (node (lf 115457101795695841518534718) (lf 1153051259327840312) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 122058542596238) (lf 9371954879332323426328) (lf 122058542596238) (lf 122058542596238)) (node (lf 2056383) (lf 117661166649416) (lf 2056383) (lf 2056383)) (node (lf 6510338135) (lf 140749300727828) (lf 6510338135) (lf 6510338135)) (lf 3522875))) (node (node (node (lf 4765048839) (lf 810737553325326360) (lf 4765048839) (lf 4765048839)) (node (lf 1400875) (lf 7896026211044618059816) (lf 1400875) (lf 1400875)) (node (lf 8412670170696942895236) (lf 2056368) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911015) (lf 140753461166112) (lf 16040911015) (lf 16040911015))) (node (node (lf 11745222791) (lf 864791194952532022) (lf 11745222791) (lf 11745222791)) (node (lf 7717953587) (lf 123156845821996) (lf 7717953587) (lf 7717953587)) (node (lf 121509793800333) (lf 828737101985218568) (lf 121509793800333) (lf 121509793800333)) (node (lf 16443662549) (lf 1107986675215024184) (lf 16443662549) (lf 16443662549))) (node (node (lf 14429659287) (lf 7527028270378879615000) (lf 14429659287) (lf 14429659287)) (node (lf 35737953558553) (lf 7379562420672666271798) (lf 35737953558553) (lf 35737953558553)) (node (lf 12618104422856248672278) (lf 1062926485121400844) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3449251) (lf 1153049061109858372) (lf 3449251) (lf 3449251))) (node (node (lf 88255274414894044227608610) (lf 8264916049926136627228) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12685058205) (lf 139653010145376) (lf 12685058205) (lf 12685058205)) (node (lf 12986944728738600452128) (lf 130851816718356) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3359055))) (node (node (node (lf 9740205152083657170950) (lf 810737553593761820) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 130304007577771) (lf 117659019165736) (lf 130304007577771) (lf 130304007577771)) (node (lf 40136939708425) (lf 13153894427) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726091) (lf 140749300858916) (lf 15906726091) (lf 15906726091))) (node (node (lf 114361021612172) (lf 1144019866924638272) (lf 114361021612172) (lf 114361021612172)) (node (lf 99517816152213) (lf 7527136368864564609070) (lf 99517816152213) (lf 99517816152213)) (node (lf 12322920481182422974478) (lf 792724803009429512) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 16577781975) (lf 140751448440912) (lf 16577781975) (lf 16577781975))) (node (node (lf 31337759285257) (lf 7895990173451506008088) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416639129) (lf 7896161326730020814902) (lf 12416639129) (lf 12416639129)) (node (lf 778315) (lf 8781713105571002810380) (lf 778315) (lf 778315)) (node (lf 3522845) (lf 134154378182736) (lf 3522845) (lf 3522845))) (node (node (lf 56628003282983) (lf 7896017197248293535772) (lf 56628003282983) (lf 56628003282983)) (node (lf 17114325175) (lf 1130537656284774412) (lf 17114325175) (lf 17114325175)) (node (lf 1925349) (lf 1153051257046138902) (lf 1925349) (lf 1925349)) (lf 3473755))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408225) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875314855) (lf 7527091322972686172188) (lf 127005875314855) (lf 127005875314855)) (node (lf 35738356228129) (lf 1130533258372415502) (lf 35738356228129) (lf 35738356228129)) (node (lf 1990887) (lf 11006148640) (lf 1990887) (lf 1990887))) (node (node (lf 10268778629) (lf 954852741669879836) (lf 10268778629) (lf 10268778629)) (node (lf 103915728511117) (lf 6715398563727063498796) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535120437257) (lf 13288128539) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315742797) (lf 1153022670682914852) (lf 7315742797) (lf 7315742797))) (node (node (lf 82814444134824463330082835) (lf 13423370312) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 134702591025317) (lf 9371810776238875213870) (lf 134702591025317) (lf 134702591025317)) (node (lf 5436448841) (lf 8781397851398063046664) (lf 5436448841) (lf 5436448841)) (node (lf 9372058511608756486326) (lf 16510222454) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 84122774184073) (lf 7527082313574408159256) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416622761) (lf 123157516910646) (lf 12416622761) (lf 12416622761)) (node (lf 104576584825608356753915930) (lf 140749300678670) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3260709) (lf 9003074071839315427408) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1089541) (lf 3375473) (lf 1089541) (lf 1089541)) (node (lf 57728185999397) (lf 9371864809538799108124) (lf 57728185999397) (lf 57728185999397)) (node (lf 1153027620231151800) (lf 262171) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852564517) (lf 1441824) (lf 7852564517) (lf 7852564517))) (node (node (lf 1155085) (lf 11275624488) (lf 1155085) (lf 1155085)) (node (lf 11142328850567594819598) (lf 7084369473998944649260) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1044945627757707400) (lf 16846274670) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8523735087) (lf 140749300875302) (lf 8523735087) (lf 8523735087))) (node (node (lf 117108257235091) (lf 14362632278) (lf 117108257235091) (lf 117108257235091)) (node (lf 65424767508503) (lf 139649654702126) (lf 65424767508503) (lf 65424767508503)) (node (lf 7718215763) (lf 7674728314962298044424) (lf 7718215763) (lf 7718215763)) (node (lf 1040507) (lf 8707755016679445807160) (lf 1040507) (lf 1040507))) (node (node (lf 85837127663780156267462668) (lf 9371810764144247308312) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 417835) (lf 117660629778496) (lf 417835) (lf 417835)) (node (lf 6241820749) (lf 792723704303091732) (lf 6241820749) (lf 6241820749)) (node (lf 3391797) (lf 1153055660998295662) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11074183301) (lf 3408255) (lf 11074183301) (lf 11074183301)) (node (lf 128105521160357) (lf 8264925063722461151272) (lf 128105521160357) (lf 128105521160357)) (node (lf 46734412128261) (lf 1130533259983028262) (lf 46734412128261) (lf 46734412128261)) (node (lf 7047274535) (lf 140750776483872) (lf 7047274535) (lf 7047274535))) (node (node (lf 95118293049477) (lf 11678277678) (lf 95118293049477) (lf 95118293049477)) (node (lf 106114751783081) (lf 9371846803936382615596) (lf 106114751783081) (lf 106114751783081)) (node (lf 100344827939109294114947140) (lf 666607513789169672) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7986913395) (lf 8707908129171172032550) (lf 7986913395) (lf 7986913395))) (node (node (lf 7822230220957885309074) (lf 6420169582758764707864) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 7010591510958326464662) (lf 7822338320538517733428) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098999269653364932) (lf 17180983304) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9445881521099197104318) (lf 1153030369411907652) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1297089471455658008) (lf 7084306414808068325404) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 1548349) (lf 116561923440716) (lf 1548349) (lf 1548349)) (node (lf 1040479) (lf 7674728321559367811092) (lf 1040479) (lf 1040479)) (lf 3506497))) (node (node (node (lf 10134610055) (lf 954852741401444376) (lf 10134610055) (lf 10134610055)) (node (lf 11745452171) (lf 7822284270745919422504) (lf 11745452171) (lf 11745452171)) (node (lf 6912925767) (lf 130853695873134) (lf 6912925767) (lf 6912925767)) (node (lf 7047028777) (lf 8560036937906308562980) (lf 7047028777) (lf 7047028777))) (node (node (lf 11879440525) (lf 12215148598) (lf 11879440525) (lf 11879440525)) (node (lf 12282388627) (lf 8264952088618760306734) (lf 12282388627) (lf 12282388627)) (node (lf 8707854109071898132620) (lf 1071931485487104008) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1103514964915290292) (lf 140750643134532) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 14429642887) (lf 7084324427007554584600) (lf 14429642887) (lf 14429642887)) (node (lf 35737953443865) (lf 105565330604086) (lf 35737953443865) (lf 35737953443865)) (node (lf 135804116066455) (lf 11812306956) (lf 135804116066455) (lf 135804116066455)) (node (lf 3227913) (lf 129755660517446) (lf 3227913) (lf 3227913))) (node (node (lf 99517145063557) (lf 7527055294175667142684) (lf 99517145063557) (lf 99517145063557)) (node (lf 4362592303) (lf 1130512367248523272) (lf 4362592303) (lf 4362592303)) (node (lf 1153045214564942032) (lf 1071939182068498454) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3539279)))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 1335429) (lf 1335429)) (node (lf 8486322024707362447522) (lf 9371765730346996776988) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 11806208975238779568160) (lf 1130504671472320532) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1925315) (lf 140748494503968) (lf 1925315) (lf 1925315))) (node (node (lf 110511187370117) (lf 1008913529384468508) (lf 110511187370117) (lf 110511187370117)) (node (lf 6936768500368374268044) (lf 7895990184446622285868) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128106595147973) (lf 1130534361642156102) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315497005) (lf 127554355527716) (lf 7315497005) (lf 7315497005))) (node (node (lf 12013723795) (lf 13691543628) (lf 12013723795) (lf 12013723795)) (node (lf 134702859460757) (lf 9371846805035894243374) (lf 134702859460757) (lf 134702859460757)) (node (lf 663625) (lf 891809492369981448) (lf 663625) (lf 663625)) (node (lf 17249001657) (lf 140753059053672) (lf 17249001657) (lf 17249001657))) (node (node (lf 828746454143238280) (lf 98966247473176) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953526425) (lf 8265042170506912530496) (lf 12953526425) (lf 12953526425)) (node (lf 2056413) (lf 8781713106670514438158) (lf 2056413) (lf 2056413)) (node (lf 3211559) (lf 129757942218856) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630585349) (lf 3195253) (lf 4630585349) (lf 4630585349)) (node (lf 101716168335525) (lf 8265105201110486532124) (lf 101716168335525) (lf 101716168335525)) (node (lf 1597507) (lf 130850138996768) (lf 1597507) (lf 1597507)) (node (lf 15638241477) (lf 134152230699040) (lf 15638241477) (lf 15638241477))) (node (node (lf 42333143932933) (lf 819749701120606252) (lf 42333143932933) (lf 42333143932933)) (node (lf 131403519221903) (lf 8264961094718503436332) (lf 131403519221903) (lf 131403519221903)) (node (lf 630859) (lf 1130533264412213352) (lf 630859) (lf 630859)) (node (lf 1144045712696983726) (lf 8781478932684030279718) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 86321931657349) (lf 15033172003) (lf 86321931657349) (lf 86321931657349)) (node (lf 93696104730989123407855654) (lf 7896026217641687826484) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14295916691) (lf 108860778528776) (lf 14295916691) (lf 14295916691)) (node (lf 2056435) (lf 8781587028970692018232) (lf 2056435) (lf 2056435))) (node (node (lf 120958896808084) (lf 112160387203096) (lf 120958896808084) (lf 120958896808084)) (node (lf 94905178124558540946620442) (lf 139650862661696) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101305037) (lf 828759098391986196) (lf 15101305037) (lf 15101305037)) (lf 3424567))) (node (node (node (lf 1006706695) (lf 3539327) (lf 1006706695) (lf 1006706695)) (node (lf 128105521160329) (lf 7822230227550390878248) (lf 128105521160329) (lf 128105521160329)) (node (lf 112713432342661) (lf 101166881923128) (lf 112713432342661) (lf 112713432342661)) (node (lf 6912794663) (lf 140751447654432) (lf 6912794663) (lf 6912794663))) (node (node (lf 1171471) (lf 1144021519413788718) (lf 1171471) (lf 1171471)) (node (lf 11879686313) (lf 9371864818334892130348) (lf 11879686313) (lf 11879686313)) (node (lf 100344827939109294114897932) (lf 81372987424776) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16577880275) (lf 9076870032243798425638) (lf 16577880275) (lf 16577880275))) (node (node (lf 1237015) (lf 7379400274593406222360) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 116560312827956) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002017000365523092) (lf 1153051256106614792) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141304358772929) (lf 127556503011396) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 417827) (lf 9371702679952213475356) (lf 417827) (lf 417827)) (node (lf 4094074925) (lf 123158993305676) (lf 4094074925) (lf 4094074925)) (node (lf 17114587351) (lf 8707754996888236507156) (lf 17114587351) (lf 17114587351)) (lf 3293509))) (node (node (node (lf 13355901063) (lf 10939990040) (lf 13355901063) (lf 13355901063)) (node (lf 59926403964965) (lf 9371810772940340330536) (lf 59926403964965) (lf 59926403964965)) (node (lf 963880284776317062) (lf 16845832248) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638241481) (lf 891809494249029668) (lf 15638241481) (lf 15638241481))) (node (node (lf 14027202703) (lf 954868679756505152) (lf 14027202703) (lf 14027202703)) (node (lf 31339638464533) (lf 7527091332868290822190) (lf 31339638464533) (lf 31339638464533)) (node (lf 7449747527) (lf 792723703497785352) (lf 7449747527) (lf 7449747527)) (node (lf 13798732086116386390102) (lf 1062958375522631750) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 18143619768341) (lf 8264916047727113371672) (lf 18143619768341) (lf 18143619768341)) (node (lf 101717107974297) (lf 7896107283534492270646) (lf 101717107974297) (lf 101717107974297)) (node (lf 1108003719927611542) (lf 8781478918390379118604) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3358995) (lf 17181491270) (lf 3358995) (lf 3358995))) (node (node (lf 6641602578041397330052) (lf 95667980976156) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8523341871) (lf 1130531058946473992) (lf 8523341871) (lf 8523341871)) (node (lf 140752589652176) (lf 101165136543766) (lf 140752589652176) (lf 140752589652176)) (lf 3408215)))) (node (node (node (node (lf 1335431) (lf 3309923) (lf 1335431) (lf 1335431)) (node (lf 1384489) (lf 7896071240443822080028) (lf 1384489) (lf 1384489)) (node (lf 141300197744825) (lf 140747421474836) (lf 141300197744825) (lf 141300197744825)) (node (lf 8929278100447367282850) (lf 11140382752) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 110512261243017) (lf 1144000075715338268) (lf 110512261243017) (lf 110512261243017)) (node (lf 8707709974640019669132) (lf 6715425585324827770924) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128106595147913) (lf 13959299099) (lf 128106595147913) (lf 128106595147913)) (node (lf 130307833036972) (lf 1153051257985663012) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 15944596496403) (lf 1144026468625399884) (lf 15944596496403) (lf 15944596496403)) (node (lf 9002857885867424759956) (lf 9371864819434403758126) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510223433) (lf 140749300629512) (lf 6510223433) (lf 6510223433)) (node (lf 16443580601) (lf 140753998577782) (lf 16443580601) (lf 16443580601))) (node (node (lf 237595) (lf 8264961083723387158552) (lf 237595) (lf 237595)) (node (lf 499763) (lf 7896125303430559924288) (lf 499763) (lf 499763)) (node (lf 1728715) (lf 747678904554356756) (lf 1728715) (lf 1728715)) (node (lf 3522861) (lf 135255768875116) (lf 3522861) (lf 3522861)))) (node (node (node (lf 4630814725) (lf 3252619) (lf 4630814725) (lf 4630814725)) (node (lf 128104984289447) (lf 9371954881531346681884) (lf 128104984289447) (lf 128104984289447)) (node (lf 680003) (lf 16845668388) (lf 680003) (lf 680003)) (node (lf 15906676901) (lf 1044936275599491104) (lf 15906676901) (lf 15906676901))) (node (node (lf 13758472331) (lf 11543273516) (lf 13758472331) (lf 13758472331)) (node (lf 8781505959783715651750) (lf 7527136367765052981292) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 13758980235) (lf 1099008059705819244) (lf 13758980235) (lf 13758980235)) (node (lf 1144045712696983726) (lf 8781541983078813581350) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 117108257235077) (lf 1144037459110920227) (lf 117108257235077) (lf 117108257235077)) (node (lf 93696104730988573316399126) (lf 7527136372163099492404) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 64327135043605) (lf 8707800026287440527368) (lf 64327135043605) (lf 64327135043605)) (node (lf 14093884496544902529086) (lf 17181376568) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14899396750) (lf 117657945423896) (lf 14899396750) (lf 14899396750)) (node (lf 2056381) (lf 116561655005256) (lf 2056381) (lf 2056381)) (node (lf 14832738461) (lf 1044931880506163220) (lf 14832738461) (lf 14832738461)) (lf 3211577))) (node (node (node (lf 2617368583) (lf 756694357796782104) (lf 2617368583) (lf 2617368583)) (node (lf 8560118005452542083208) (lf 9371756729744811786280) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8412670172896167502018) (lf 138001998282822) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638257831) (lf 2097184) (lf 15638257831) (lf 15638257831))) (node (node (lf 1171595) (lf 12080930868) (lf 1171595) (lf 1171595)) (node (lf 1466419) (lf 8265105209906579554348) (lf 1466419) (lf 1466419)) (node (lf 130306155323589) (lf 8781325793804024987656) (lf 130306155323589) (lf 130306155323589)) (node (lf 1675403390463148084) (lf 1044936280431722552) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 118207768879251) (lf 85772107743256) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339772813353) (lf 123157382692916) (lf 31339772813353) (lf 31339772813353)) (node (lf 65426780905495) (lf 828739301008474124) (lf 65426780905495) (lf 65426780905495)) (node (lf 3219847) (lf 135253084520516) (lf 3219847) (lf 3219847))) (node (node (lf 1466531) (lf 7527046286976412385308) (lf 1466531) (lf 1466531)) (node (lf 12953559213) (lf 139652204838996) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401457348688) (lf 8781587009179482718228) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3457357))) (node (node (node (lf 9740061028098481635332) (lf 1144021517937393688) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11068532865973856059404) (lf 8265060171711282511912) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1646665) (lf 891820486613844036) (lf 1646665) (lf 1646665)) (node (lf 1925227) (lf 1071953479344177188) (lf 1925227) (lf 1925227))) (node (node (lf 14027202697) (lf 12886237248) (lf 14027202697) (lf 14027202697)) (node (lf 64324987297813) (lf 100067235512366) (lf 64324987297813) (lf 64324987297813)) (node (lf 7449665551) (lf 8707601867903835865096) (lf 7449665551) (lf 7449665551)) (node (lf 17114783975) (lf 1062963873080770640) (lf 17114783975) (lf 17114783975))) (node (node (lf 31337759301641) (lf 7084333434206809341976) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953526455) (lf 7822338321638029361206) (lf 12953526455) (lf 12953526455)) (node (lf 761931) (lf 129751768203276) (lf 761931) (lf 761931)) (node (lf 3391773) (lf 127557308317776) (lf 3391773) (lf 3391773))) (node (node (lf 8412526040113556504708) (lf 7379508363183486566428) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114341567) (lf 1130512367516958732) (lf 17114341567) (lf 17114341567)) (node (lf 942183) (lf 130851950936086) (lf 942183) (lf 942183)) (lf 3359067)))) (node (node (node (node (lf 1597579) (lf 3260777) (lf 1597579) (lf 1597579)) (node (lf 31338833174537) (lf 9371846795140289593372) (lf 31338833174537) (lf 31338833174537)) (node (lf 141300197728433) (lf 11812167712) (lf 141300197728433) (lf 141300197728433)) (node (lf 7047258181) (lf 101166881374240) (lf 7047258181) (lf 7047258181))) (node (node (lf 13624254603) (lf 864783498371137576) (lf 13624254603) (lf 13624254603)) (node (lf 11142112669538808283150) (lf 7896017206044386557996) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 128107132035209) (lf 16846225512) (lf 128107132035209) (lf 128107132035209)) (node (lf 909419) (lf 1044931881714122790) (lf 909419) (lf 909419))) (node (node (lf 46732801155093) (lf 14228676692) (lf 46732801155093) (lf 46732801155093)) (node (lf 1499191) (lf 117659421818926) (lf 1499191) (lf 1499191)) (node (lf 15101206729) (lf 8560117987306438590472) (lf 15101206729) (lf 15101206729)) (node (lf 135256306679992) (lf 8560172056890246201400) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 18143888187405) (lf 7822284261949826400280) (lf 18143888187405) (lf 18143888187405)) (node (lf 516147) (lf 7896161332227578953792) (lf 516147) (lf 516147)) (node (lf 1810525) (lf 1062930883167911956) (lf 1810525) (lf 1810525)) (node (lf 3457327) (lf 8781713156148537688168) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13221568645) (lf 3219847) (lf 13221568645) (lf 13221568645)) (node (lf 101716705222821) (lf 7527046293573482151976) (lf 101716705222821) (lf 101716705222821)) (node (lf 1728707) (lf 138000521805862) (lf 1728707) (lf 1728707)) (node (lf 1892455) (lf 13153894432) (lf 1892455) (lf 1892455))) (node (node (lf 13758472325) (lf 1144021519279570988) (lf 13758472325) (lf 13758472325)) (node (lf 8781505959233624260750) (lf 105564659515436) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928820162629) (lf 76974940848136) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315726417) (lf 1153035864956862502) (lf 7315726417) (lf 7315726417))) (node (node (lf 117110136348821) (lf 17046683715) (lf 117110136348821) (lf 117110136348821)) (node (lf 100617327796375) (lf 105565196386356) (lf 100617327796375) (lf 100617327796375)) (node (lf 117112149942421) (lf 129751499767816) (lf 117112149942421) (lf 117112149942421)) (node (lf 141304358887615) (lf 9076870042139403075640) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 35736342732825) (lf 139648178307096) (lf 35736342732825) (lf 35736342732825)) (node (lf 1466539) (lf 123158724870216) (lf 1466539) (lf 1466539)) (node (lf 794719) (lf 101165002326036) (lf 794719) (lf 794719)) (lf 3375425))) (node (node (node (lf 9597689991) (lf 819744752580083736) (lf 9597689991) (lf 9597689991)) (node (lf 3154485291) (lf 8264961092519480180776) (lf 3154485291) (lf 3154485291)) (node (lf 8412670172895966150788) (lf 138004279984232) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577781959) (lf 140753863868448) (lf 16577781959) (lf 16577781959))) (node (node (lf 1433743) (lf 900819985864507427) (lf 1433743) (lf 1433743)) (node (lf 92487031301390908245950482) (lf 9371954890327439704108) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 130305886822541) (lf 936823494652723208) (lf 130305886822541) (lf 130305886822541)) (node (lf 16443662517) (lf 891820490170613828) (lf 16443662517) (lf 16443662517))) (node (node (lf 100615582834823) (lf 8264898033328603856920) (lf 100615582834823) (lf 100615582834823)) (node (lf 31339772715033) (lf 7527136373262611120182) (lf 31339772715033) (lf 31339772715033)) (node (lf 12618104422856248573974) (lf 1071933684510359564) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3482023) (lf 114362497499206) (lf 3482023) (lf 3482023))) (node (node (lf 88255274378863047984037892) (lf 94568469331996) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12684992669) (lf 137999849668635) (lf 12684992669) (lf 12684992669)) (node (lf 1585320401457250336) (lf 17181081620) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3408207))) (node (node (node (lf 9740205152083657170948) (lf 864780749122306076) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 130303739125925) (lf 9371909852132142661672) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729796874311) (lf 16845930564) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906726059) (lf 101166076067876) (lf 15906726059) (lf 15906726059))) (node (node (lf 114361021612168) (lf 918844280247222339) (lf 114361021612168) (lf 114361021612168)) (node (lf 134702322573477) (lf 7822284274044454305838) (lf 134702322573477) (lf 134702322573477)) (node (lf 12322920488879407054862) (lf 6789149491433807593480) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 16577781943) (lf 15570698344) (lf 16577781943) (lf 16577781943))) (node (node (lf 31338296188937) (lf 8264925054926368129048) (lf 31338296188937) (lf 31338296188937)) (node (lf 106115288703145) (lf 116560447045686) (lf 106115288703145) (lf 106115288703145)) (node (lf 778267) (lf 1153051256375050252) (lf 778267) (lf 778267)) (node (lf 3244321) (lf 135253889826896) (lf 3244321) (lf 3244321))) (node (node (lf 88859811084653856798556166) (lf 98966515908636) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1564847) (lf 140746884603916) (lf 1564847) (lf 1564847)) (node (lf 1990885) (lf 747687700647411744) (lf 1990885) (lf 1990885)) (lf 3490139))))) (node (node (node (node (node (lf 1106053) (lf 3440993) (lf 1106053) (lf 1106053)) (node (lf 100617059360903) (lf 7822239228152575868956) (lf 100617059360903) (lf 100617059360903)) (node (lf 35738222010401) (lf 1130534357884059662) (lf 35738222010401) (lf 35738222010401)) (node (lf 1892547) (lf 1044925280483049504) (lf 1892547) (lf 1892547))) (node (node (lf 11342520453) (lf 954848888547205148) (lf 11342520453) (lf 11342520453)) (node (lf 130304812916909) (lf 7084333445201925619756) (lf 130304812916909) (lf 130304812916909)) (node (lf 57729259970569) (lf 16845946950) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742765) (lf 107763145932836) (lf 7315742765) (lf 7315742765))) (node (node (lf 10134659219) (lf 1144024269602144328) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025301) (lf 7527172397661583638574) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510223437) (lf 1153012773199069192) (lf 6510223437) (lf 6510223437)) (node (lf 17249001717) (lf 2097328) (lf 17249001717) (lf 17249001717))) (node (node (lf 101715094462613) (lf 7822230218754297856024) (lf 101715094462613) (lf 101715094462613)) (node (lf 12416622745) (lf 139650191573046) (lf 12416622745) (lf 12416622745)) (node (lf 1827037) (lf 107761669537806) (lf 1827037) (lf 1827037)) (node (lf 3309861) (lf 1153051260938453072) (lf 3309861) (lf 3309861)))) (node (node (node (lf 872488965) (lf 3408241) (lf 872488965) (lf 872488965)) (node (lf 57727112224777) (lf 7896161312436369653788) (lf 57727112224777) (lf 57727112224777)) (node (lf 1153027620231151792) (lf 1007648) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 6778560549) (lf 127555160834080) (lf 6778560549) (lf 6778560549))) (node (node (lf 24740957888523) (lf 13087604776) (lf 24740957888523) (lf 24740957888523)) (node (lf 97318524510375) (lf 7527091331768779194412) (lf 97318524510375) (lf 97318524510375)) (node (lf 1044949476249747592) (lf 16846323828) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 140203773485231) (lf 101166210285606) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 99516339626131) (lf 14362001475) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424633258023) (lf 7084369478396991160372) (lf 65424633258023) (lf 65424633258023)) (node (lf 5704933395) (lf 107761266884616) (lf 5704933395) (lf 5704933395)) (node (lf 1007731) (lf 8781541992974418231352) (lf 1007731) (lf 1007731))) (node (node (lf 103914386137229) (lf 109961363914776) (lf 103914386137229) (lf 103914386137229)) (node (lf 417819) (lf 9371909865326282195008) (lf 417819) (lf 417819)) (node (lf 6241820701) (lf 90169885884436) (lf 6241820701) (lf 6241820701)) (lf 3522869))) (node (node (node (lf 13221666949) (lf 3441023) (lf 13221666949) (lf 13221666949)) (node (lf 128104447385737) (lf 95668786282536) (lf 128104447385737) (lf 128104447385737)) (node (lf 97926681079912863791333380) (lf 1130537658029604902) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927719) (lf 13959299104) (lf 7449927719) (lf 7449927719))) (node (node (lf 112710479093893) (lf 11677491246) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879702697) (lf 7822338316140471222316) (lf 11879702697) (lf 11879702697)) (node (lf 100344237589254090412032012) (lf 7231790284410349322248) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7986896947) (lf 1153049059096592422) (lf 7986896947) (lf 7986896947))) (node (node (lf 7822230218758660702340) (lf 6641530511643681980440) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076653869361651925158) (lf 8265060178308352278580) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 990909030104334484) (lf 8707908112678497615880) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9408965512754617893054) (lf 114362363281476) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 303139) (lf 7379454319987958022172) (lf 303139) (lf 303139)) (node (lf 4362575925) (lf 9371900864724097204300) (lf 4362575925) (lf 4362575925)) (node (lf 15101321431) (lf 107762072190996) (lf 15101321431) (lf 15101321431)) (lf 3522881))) (node (node (node (lf 11208351879) (lf 963859940656201752) (lf 11208351879) (lf 11208351879)) (node (lf 15772016811) (lf 7896071247040891846696) (lf 15772016811) (lf 15772016811)) (node (lf 5839052807) (lf 138004682637422) (lf 5839052807) (lf 5839052807)) (node (lf 13282128667113555558440) (lf 8707610890496253411364) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 14026924173) (lf 12214362166) (lf 14026924173) (lf 14026924173)) (node (lf 16308953267) (lf 98967723868206) (lf 16308953267) (lf 16308953267)) (node (lf 8707854107422429315212) (lf 1098953083653980168) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023543) (lf 936857585956028486) (lf 2023543) (lf 2023543))) (node (node (lf 14429905047) (lf 7379472332187444281368) (lf 14429905047) (lf 14429905047)) (node (lf 11511025036863824265240) (lf 9371810780636921724982) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1108007568553951430) (lf 1107982274752593932) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3293449) (lf 130855172161606) (lf 3293449) (lf 3293449))) (node (node (lf 125906229469349) (lf 7822203199355556839452) (lf 125906229469349) (lf 125906229469349)) (node (lf 8523358271) (lf 1130517864806744072) (lf 8523358271) (lf 8523358271)) (node (lf 123709958095056) (lf 1107967979624333334) (lf 123709958095056) (lf 123709958095056)) (lf 3375445)))) (node (node (node (node (lf 1597573) (lf 3539297) (lf 1597573) (lf 1597573)) (node (lf 8486285992611741450374) (lf 7379562406379015110684) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1441187619047702560) (lf 16845537300) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1925283) (lf 96768163627040) (lf 1925283) (lf 1925283))) (node (node (lf 11342651529) (lf 10940022812) (lf 11342651529) (lf 11342651529)) (node (lf 8707709976289488486564) (lf 8264925065921484406828) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 110514274869385) (lf 1130538759688732742) (lf 110514274869385) (lf 110514274869385)) (node (lf 130307833233612) (lf 17181212708) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 14161207443) (lf 13690830915) (lf 14161207443) (lf 14161207443)) (node (lf 134702322458773) (lf 7822338317239982850094) (lf 134702322458773) (lf 134702322458773)) (node (lf 794705) (lf 11812274184) (lf 794705) (lf 794705)) (node (lf 16577798329) (lf 1071986465498316908) (lf 16577798329) (lf 16577798329))) (node (node (lf 84122707067016) (lf 9371756720948718764056) (lf 84122707067016) (lf 84122707067016)) (node (lf 12416524441) (lf 109964048269376) (lf 12416524441) (lf 12416524441)) (node (lf 1827027) (lf 1153051256509267982) (lf 1827027) (lf 1827027)) (node (lf 3375405) (lf 130857453863016) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4630618117) (lf 3277173) (lf 4630618117) (lf 4630618117)) (node (lf 92919941079177) (lf 117658213859356) (lf 92919941079177) (lf 92919941079177)) (node (lf 565315) (lf 1130494776941264932) (lf 565315) (lf 565315)) (node (lf 15638241445) (lf 17181311008) (lf 15638241445) (lf 15638241445))) (node (node (lf 42334217805837) (lf 963864889196724268) (lf 42334217805837) (lf 42334217805837)) (node (lf 131403384971407) (lf 100067101294636) (lf 131403384971407) (lf 131403384971407)) (node (lf 876619) (lf 1130534363923857512) (lf 876619) (lf 876619)) (node (lf 131407344877742) (lf 1153022670817132582) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 99516339658901) (lf 15033720928) (lf 99516339658901) (lf 99516339658901)) (node (lf 93696104730989123407855638) (lf 8264961099116549947444) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430134419) (lf 1153030365385375752) (lf 14430134419) (lf 14430134419)) (node (lf 2056427) (lf 1153035866164822072) (lf 2056427) (lf 2056427))) (node (node (lf 120958896808076) (lf 9371864807339775852568) (lf 120958896808076) (lf 120958896808076)) (node (lf 1564861) (lf 112163608428616) (lf 1564861) (lf 1564861)) (node (lf 15101304989) (lf 891809493175287828) (lf 15101304989) (lf 15101304989)) (lf 3473719))) (node (node (node (lf 1543577607) (lf 139651063988259) (lf 1543577607) (lf 1543577607)) (node (lf 6789194545579406164104) (lf 7896017203845363302440) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 117111478853765) (lf 138001058758712) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040927463) (lf 15570108448) (lf 16040927463) (lf 16040927463))) (node (node (lf 3154239499) (lf 864790095440904244) (lf 3154239499) (lf 3154239499)) (node (lf 12953460909) (lf 7896161321232462676012) (lf 12953460909) (lf 12953460909)) (node (lf 114912724082829) (lf 8707529810309797806088) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577880243) (lf 1153052357631524902) (lf 16577880243) (lf 16577880243))) (node (node (lf 47832447000599) (lf 7526974227183351070744) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653868811560468630) (lf 9371900851529957670964) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098999269653250196) (lf 1153052355618258952) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17248821441) (lf 129755526299716) (lf 17248821441) (lf 17248821441))) (node (node (lf 1351843) (lf 6641602571436743295004) (lf 1351843) (lf 1351843)) (node (lf 4094074909) (lf 139651667968076) (lf 4094074909) (lf 4094074909)) (node (lf 1827031) (lf 8781541973183208931348) (lf 1827031) (lf 1827031)) (lf 3162439))) (node (node (node (lf 13356032135) (lf 10201096216) (lf 13356032135) (lf 13356032135)) (node (lf 59926403915789) (lf 7527172394363048755240) (lf 59926403915789) (lf 59926403915789)) (node (lf 1035937878814244998) (lf 1130533261190987832) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638241449) (lf 11812503588) (lf 15638241449) (lf 15638241449))) (node (node (lf 11879424137) (lf 1008911880586788928) (lf 11879424137) (lf 11879424137)) (node (lf 64325255864357) (lf 7822239238048180518958) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436399631) (lf 6789140484234552836104) (lf 5436399631) (lf 5436399631)) (node (lf 17114783987) (lf 1071965574777389126) (lf 17114783987) (lf 17114783987))) (node (node (lf 13745439023113) (lf 94568200896536) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416639157) (lf 8265042165009354391606) (lf 12416639157) (lf 12416639157)) (node (lf 1108007568553853078) (lf 107761535320076) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3391763) (lf 1153049061244076102) (lf 3391763) (lf 3391763))) (node (node (lf 8412526040113757855906) (lf 9371729701549977747484) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953575607) (lf 1130533257969762312) (lf 12953575607) (lf 12953575607)) (node (lf 843877) (lf 8781478923887937257494) (lf 843877) (lf 843877)) (lf 3424599)))) (node (node (node (node (lf 1597575) (lf 3342691) (lf 1597575) (lf 1597575)) (node (lf 31338833174565) (lf 105563585773596) (lf 31338833174565) (lf 31338833174565)) (node (lf 141300197744817) (lf 10066550806) (lf 141300197744817) (lf 141300197744817)) (node (lf 1876069) (lf 1044926379994693664) (lf 1876069) (lf 1876069))) (node (node (lf 7379454317793297612932) (lf 1144021518205829148) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8707709976289488437388) (lf 7084360466799689891884) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128107132035269) (lf 16846028880) (lf 128107132035269) (lf 128107132035269)) (node (lf 1067481769849749676) (lf 1153052357497307172) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 15944596496389) (lf 963886874261880899) (lf 15944596496389) (lf 15944596496389)) (node (lf 9002839869819446395028) (lf 7896161322331974303790) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709085556937) (lf 7231952413996934955016) (lf 123709085556937) (lf 123709085556937)) (node (lf 17248886969) (lf 7305793459875714990136) (lf 17248886969) (lf 17248886969))) (node (node (lf 221203) (lf 100065759117336) (lf 221203) (lf 221203)) (node (lf 499755) (lf 8265060184905422045248) (lf 499755) (lf 499755)) (node (lf 2056403) (lf 96766955618324) (lf 2056403) (lf 2056403)) (node (lf 3359023) (lf 17181802604) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9463472261) (lf 3277175) (lf 9463472261) (lf 9463472261)) (node (lf 101716168335497) (lf 139648446742556) (lf 101716168335497) (lf 101716168335497)) (node (lf 1614019) (lf 1130533259848810532) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 1062950674377408544) (lf 16443547845) (lf 16443547845))) (node (node (lf 95118293049483) (lf 13087637548) (lf 95118293049483) (lf 95118293049483)) (node (lf 8781442908838841073806) (lf 7822284272944942678060) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1053954476615417994) (lf 1130537662727225452) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449976937) (lf 114360350015526) (lf 7449976937) (lf 7449976937))) (node (node (lf 117110136316053) (lf 1144037461594194016) (lf 117110136316053) (lf 117110136316053)) (node (lf 101717107957911) (lf 7822284277342989189172) (lf 101717107957911) (lf 101717107957911)) (node (lf 12544200348022960848916) (lf 8781587002582412951560) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 14093884496544902398014) (lf 8707908139066776682552) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14899724438) (lf 9371909843336049639448) (lf 14899724438) (lf 14899724438)) (node (lf 1564851) (lf 9371900862525073948744) (lf 1564851) (lf 1564851)) (node (lf 1008927826794610844) (lf 1062946279015677972) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3359035))) (node (node (node (lf 4764852231) (lf 774708756306296856) (lf 4764852231) (lf 4764852231)) (node (lf 8560118009301034123400) (lf 7084369471799921393704) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 7822338331541218279556) (lf 114361021456464) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577847527) (lf 1071986461069115424) (lf 16577847527) (lf 16577847527))) (node (node (lf 11745222795) (lf 12080144436) (lf 11745222795) (lf 11745222795)) (node (lf 3691421747) (lf 117659287601196) (lf 3691421747) (lf 3691421747)) (node (lf 114912724033677) (lf 738665108095631368) (lf 114912724033677) (lf 114912724033677)) (node (lf 13724904574675183108148) (lf 1062950678941237304) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10268893319) (lf 9371648634557661675544) (lf 10268893319) (lf 10268893319)) (node (lf 31339772813337) (lf 9371954894725486215220) (lf 31339772813337) (lf 31339772813337)) (node (lf 12618104422856248672326) (lf 882782497342226444) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3293443) (lf 17181474884) (lf 3293443) (lf 3293443))) (node (node (lf 1351717) (lf 7822194192156302082076) (lf 1351717) (lf 1351717)) (node (lf 12953559197) (lf 123159664394326) (lf 12953559197) (lf 12953559197)) (node (lf 12986944728738600452128) (lf 127553281785876) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3490125))) (node (node (node (lf 9740205152082650513412) (lf 756694358065217564) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 97318390292645) (lf 112161460944936) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535120453701) (lf 1130512371275055172) (lf 44535120453701) (lf 44535120453701)) (node (lf 109412288176133265261412394) (lf 1098975077108449316) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 96766553849992) (lf 12885450816) (lf 96766553849992) (lf 96766553849992)) (node (lf 93089501971846011145191444) (lf 9371765740242601426990) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12322920488879407054918) (lf 8781388844198808289288) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 17114783959) (lf 1071971072335528016) (lf 17114783959) (lf 17114783959))) (node (node (lf 18143619751945) (lf 7527055291976643887128) (lf 18143619751945) (lf 18143619751945)) (node (lf 101717107875993) (lf 112162400469046) (lf 101717107875993) (lf 101717107875993)) (node (lf 1007709) (lf 17181016076) (lf 1007709) (lf 1007709)) (node (lf 3440925) (lf 129756331606096) (lf 3440925) (lf 3440925))) (node (node (lf 1368103) (lf 7527082315773431414812) (lf 1368103) (lf 1368103)) (node (lf 12819292335) (lf 16845471756) (lf 12819292335) (lf 12819292335)) (node (lf 106994141370981130044981282) (lf 17181098006) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3391835)))) (node (node (node (node (lf 1335443) (lf 3309929) (lf 1335443) (lf 1335443)) (node (lf 57728185999399) (lf 7822338307344378200092) (lf 57728185999399) (lf 57728185999399)) (node (lf 141300197695665) (lf 101163324604448) (lf 141300197695665) (lf 141300197695665)) (node (lf 7047258149) (lf 107763951239200) (lf 7047258149) (lf 7047258149))) (node (node (lf 11476787339) (lf 900812295390167080) (lf 11476787339) (lf 11476787339)) (node (lf 11142328850567594852390) (lf 8264952087519248678956) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1044949476249747652) (lf 16846258284) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1040495) (lf 1062946280223637542) (lf 1040495) (lf 1040495))) (node (node (lf 46732801187861) (lf 1144030862041055299) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772796967) (lf 9371909855430677545006) (lf 31339772796967) (lf 31339772796967)) (node (lf 123159329734856) (lf 8707691939896383438856) (lf 123159329734856) (lf 123159329734856)) (node (lf 140753999036600) (lf 8707746009480191049784) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 85837127537679366701088780) (lf 7896071238244798824472) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 516139) (lf 116561118134336) (lf 516139) (lf 516139)) (node (lf 6510321749) (lf 1071938082556870676) (lf 6510321749) (lf 6510321749)) (node (lf 3506479) (lf 1153051262549065832) (lf 3506479) (lf 3506479)))) (node (node (node (lf 10000375941) (lf 3416479) (lf 10000375941) (lf 10000375941)) (node (lf 97318121808009) (lf 7822194198753371848744) (lf 97318121808009) (lf 97318121808009)) (node (lf 1613893) (lf 1130504672680280102) (lf 1613893) (lf 1613893)) (node (lf 7449944167) (lf 1062957271447273504) (lf 7449944167) (lf 7449944167))) (node (node (lf 11611119757) (lf 819750800632234030) (lf 11611119757) (lf 11611119757)) (node (lf 97318524526761) (lf 9371810775139363586092) (lf 97318524526761) (lf 97318524526761)) (node (lf 44535388872717) (lf 8707493781512778776584) (lf 44535388872717) (lf 44535388872717)) (node (lf 202317522370664) (lf 127554489745446) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 117110136283269) (lf 17047249022) (lf 117110136283269) (lf 117110136283269)) (node (lf 135801968418967) (lf 9371810779537410097204) (lf 135801968418967) (lf 135801968418967)) (node (lf 134705007206597) (lf 130851011411976) (lf 134705007206597) (lf 134705007206597)) (node (lf 9445881521099734106334) (lf 1153052358839484472) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 53328528777241) (lf 6346436651858344083484) (lf 53328528777241) (lf 53328528777241)) (node (lf 2056371) (lf 9371954905720602493000) (lf 2056371) (lf 2056371)) (node (lf 8523620447) (lf 8707691946493453205524) (lf 8523620447) (lf 8523620447)) (lf 3408193))) (node (node (node (lf 10134560903) (lf 864780748853870616) (lf 10134560903) (lf 10134560903)) (node (lf 11745468587) (lf 100066832859176) (lf 11745468587) (lf 11745468587)) (node (lf 1630279) (lf 129754184245356) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 792724804888477732) (lf 16577781927) (lf 16577781927))) (node (node (lf 11745222795) (lf 900827140072210486) (lf 11745222795) (lf 11745222795)) (node (lf 12282405043) (lf 139649520484396) (lf 12282405043) (lf 12282405043)) (node (lf 8707854109071898132676) (lf 9127067656) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16443547861) (lf 13154779204) (lf 16443547861) (lf 16443547861))) (node (node (lf 12282159251) (lf 92369177608216) (lf 12282159251) (lf 12282159251)) (node (lf 35737953542185) (lf 7822284278442500816950) (lf 35737953542185) (lf 35737953542185)) (node (lf 135804116164807) (lf 8707601870102859120652) (lf 135804116164807) (lf 135804116164807)) (node (lf 3547567) (lf 8560226107782356140102) (lf 3547567) (lf 3547567))) (node (node (lf 88255274414891845003001860) (lf 9371720694350722990108) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 864795044384964764) (lf 96766151057416) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1585320401323032608) (lf 8781695095570539806740) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3440975))) (node (node (node (lf 10268778631) (lf 864776894858919964) (lf 10268778631) (lf 10268778631)) (node (lf 103915728511141) (lf 123156577386536) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535120453641) (lf 1130531062973005892) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943819) (lf 8560118002699601379364) (lf 16040943819) (lf 16040943819))) (node (node (lf 114361021595784) (lf 963880284506996808) (lf 114361021595784) (lf 114361021595784)) (node (lf 134702322573461) (lf 7896071250339426730030) (lf 134702322573461) (lf 134702322573461)) (node (lf 12322920488879407022094) (lf 91268592222216) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 16577650871) (lf 15839133804) (lf 16577650871) (lf 16577650871))) (node (node (lf 84626873552489231146975240) (lf 95667712540696) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 106115288703129) (lf 9371900852629469298742) (lf 106115288703129) (lf 106115288703129)) (node (lf 680011) (lf 96766552965134) (lf 680011) (lf 680011)) (node (lf 3277089) (lf 17181573200) (lf 3277089) (lf 3277089))) (node (node (lf 88859811120682653817520134) (lf 9371756723147742019612) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 17114325167) (lf 1130512367651176462) (lf 17114325167) (lf 17114325167)) (node (lf 1876163) (lf 96768029392928) (lf 1876163) (lf 1876163)) (lf 3539291))))) (node (node (node (node (node (lf 1138821) (lf 3473761) (lf 1138821) (lf 1138821)) (node (lf 127005875364007) (lf 7896026204447548293148) (lf 127005875364007) (lf 127005875364007)) (node (lf 11806208975238779568160) (lf 1130493676355878932) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1892515) (lf 1071946878649925664) (lf 1892515) (lf 1892515))) (node (node (lf 13490004101) (lf 954870333855924252) (lf 13490004101) (lf 13490004101)) (node (lf 130304812884133) (lf 7527055302971760164908) (lf 130304812884133) (lf 130304812884133)) (node (lf 57729796874249) (lf 1130531063107223622) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315693645) (lf 108862657576996) (lf 7315693645) (lf 7315693645))) (node (node (lf 12013707411) (lf 954875284275494988) (lf 12013707411) (lf 12013707411)) (node (lf 103915996881045) (lf 7822320302841473335342) (lf 103915996881045) (lf 103915996881045)) (node (lf 663629) (lf 828759097586679816) (lf 663629) (lf 663629)) (node (lf 16577896681) (lf 1062977067220303976) (lf 16577896681) (lf 16577896681))) (node (node (lf 101715094462601) (lf 7896017195049270280216) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288604825) (lf 7527172407557188288576) (lf 106115288604825) (lf 106115288604825)) (node (lf 1810643) (lf 17181032462) (lf 1810643) (lf 1810643)) (node (lf 3326245) (lf 1153052360450097232) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1409359877) (lf 3457393) (lf 1409359877) (lf 1409359877)) (node (lf 57728185999369) (lf 116558702215196) (lf 57728185999369) (lf 57728185999369)) (node (lf 1153027620231119024) (lf 2056224) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15906709733) (lf 129754184122400) (lf 15906709733) (lf 15906709733))) (node (node (lf 42333143932939) (lf 783720904101576748) (lf 42333143932939) (lf 42333143932939)) (node (lf 97318524477583) (lf 7822239236948668891180) (lf 97318524477583) (lf 97318524477583)) (node (lf 1044949476249731208) (lf 16846340214) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 140203773452463) (lf 8560118003799113007142) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117108525670547) (lf 14362894422) (lf 117108525670547) (lf 117108525670547)) (node (lf 65424633159703) (lf 7527091336166825705524) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430150867) (lf 1153029265873731592) (lf 14430150867) (lf 14430150867)) (node (lf 1007723) (lf 114361557975096) (lf 1007723) (lf 1007723))) (node (node (lf 103364630315148) (lf 9371846792941266337816) (lf 103364630315148) (lf 103364630315148)) (node (lf 1007667) (lf 123158187999296) (lf 1007667) (lf 1007667)) (node (lf 6241755165) (lf 792724803814735892) (lf 6241755165) (lf 6241755165)) (lf 3359031))) (node (node (node (lf 13221798021) (lf 3473791) (lf 13221798021) (lf 13221798021)) (node (lf 128105521225897) (lf 6715425583125804515368) (lf 128105521225897) (lf 128105521225897)) (node (lf 97926681115941660810297348) (lf 1130538757541249062) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986798663) (lf 1062963868517138464) (lf 7986798663) (lf 7986798663))) (node (node (lf 112711552966797) (lf 13087653934) (lf 112711552966797) (lf 112711552966797)) (node (lf 12953460911) (lf 7896125292435443646508) (lf 12953460911) (lf 12953460911)) (node (lf 100344827885064449117683724) (lf 7305577260705321746440) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16577896691) (lf 8781713119864653971494) (lf 16577896691) (lf 16577896691))) (node (node (lf 7822230220957683957892) (lf 6715317487938654404632) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076653869361651925142) (lf 112162266251316) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098999269653364884) (lf 1153049057083326472) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17249067233) (lf 8560226106682844512324) (lf 17249067233) (lf 17249067233))) (node (node (lf 319523) (lf 7822176177757792567324) (lf 319523) (lf 319523)) (node (lf 4362575917) (lf 117661435084876) (lf 4362575917) (lf 4362575917)) (node (lf 17114603743) (lf 7674737328758622568468) (lf 17114603743) (lf 17114603743)) (lf 3547567))) (node (node (node (lf 13355835527) (lf 1008895936929988632) (lf 13355835527) (lf 13355835527)) (node (lf 8633859947400709554314) (lf 8265006128515753967656) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 98531217821732469624815622) (lf 138005219508342) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257865) (lf 1153012775078117412) (lf 15638257865) (lf 15638257865))) (node (node (lf 11879440521) (lf 1144021519950659638) (lf 11879440521) (lf 11879440521)) (node (lf 8929043885775664726162) (lf 9371756733043346669614) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8707854109071898083468) (lf 140746615422984) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 65428660084791) (lf 13288996934) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 7896026202252887867526) (lf 7527046284777389129752) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 106115288719541) (lf 7527172402059630149686) (lf 106115288719541) (lf 106115288719541)) (node (lf 999917328870719638) (lf 7674674273965792755724) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3211535) (lf 134153707094086) (lf 3211535) (lf 3211535))) (node (node (lf 99517413499013) (lf 7895990175650529263644) (lf 99517413499013) (lf 99517413499013)) (node (lf 4228309039) (lf 9127026696) (lf 4228309039) (lf 4228309039)) (node (lf 140752589668572) (lf 792723704437309462) (lf 140752589668572) (lf 140752589668572)) (lf 3391829)))) (node (node (node (node (lf 1138823) (lf 3195235) (lf 1138823) (lf 1138823)) (node (lf 8486322021408760414342) (lf 7527136358968959959068) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1441187619047669792) (lf 1130537656821645332) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1990851) (lf 828753594659684384) (lf 1990851) (lf 1990851))) (node (node (lf 13490135177) (lf 10469531676) (lf 13490135177) (lf 13490135177)) (node (lf 8707655931444491223180) (lf 95669054717996) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128107132035271) (lf 140750776918086) (lf 128107132035271) (lf 128107132035271)) (node (lf 130307833233580) (lf 8707908128071660404772) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 945853788350218387) (lf 13691805772) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 6936804533563976614036) (lf 7896125293534955274286) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5436448841) (lf 1044931879700856840) (lf 5436448841) (lf 5436448841)) (node (lf 17248985321) (lf 140753327489132) (lf 17248985321) (lf 17248985321))) (node (node (lf 101165338640520) (lf 7084369463003828371480) (lf 101165338640520) (lf 101165338640520)) (node (lf 7084382990303170461848) (lf 9371846814931498893376) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 1827019) (lf 82473304375316) (lf 1827019) (lf 1827019)) (node (lf 3391789) (lf 17181769832) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2483200005) (lf 3342709) (lf 2483200005) (lf 2483200005)) (node (lf 128104447402149) (lf 9371909845535072895004) (lf 128104447402149) (lf 128104447402149)) (node (lf 581699) (lf 138000521789476) (lf 581699) (lf 581699)) (node (lf 16443613413) (lf 882806686598234144) (lf 16443613413) (lf 16443613413))) (node (node (lf 10537246859) (lf 1008900885470511148) (lf 10537246859) (lf 10537246859)) (node (lf 131403384938639) (lf 9371765739143089799212) (lf 131403384938639) (lf 131403384938639)) (node (lf 614411) (lf 1130534364192292972) (lf 614411) (lf 614411)) (node (lf 139654017663150) (lf 107763280150566) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 117108525703317) (lf 15033172035) (lf 117108525703317) (lf 117108525703317)) (node (lf 93696104703966975552176150) (lf 100067638165556) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8929188018558074372242) (lf 114358336749576) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2089087) (lf 129754720993336) (lf 2089087) (lf 2089087))) (node (node (lf 990895282651824268) (lf 116558433779736) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1548467) (lf 9371864833728054919240) (lf 1548467) (lf 1548467)) (node (lf 14832804045) (lf 936845489449074708) (lf 14832804045) (lf 14832804045)) (lf 3506487))) (node (node (node (lf 2617319431) (lf 734172511369134104) (lf 2617319431) (lf 2617319431)) (node (lf 8560118009301034123428) (lf 8264952085320225423400) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 125907571875973) (lf 107763951689796) (lf 125907571875973) (lf 125907571875973)) (node (lf 16577798375) (lf 15972810784) (lf 16577798375) (lf 16577798375))) (node (node (lf 3154239495) (lf 954862087988478004) (lf 3154239495) (lf 3154239495)) (node (lf 12953460905) (lf 116559775957036) (lf 12953460905) (lf 12953460905)) (node (lf 112713566560397) (lf 8781316786604770230280) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007157) (lf 936849889374634040) (lf 2007157) (lf 2007157))) (node (node (lf 10268893331) (lf 7822122132363240767512) (lf 10268893331) (lf 10268893331)) (node (lf 1515577) (lf 117659824472116) (lf 1515577) (lf 1515577)) (node (lf 1761367) (lf 792714907673067532) (lf 1761367) (lf 1761367)) (node (lf 141304291655872) (lf 130855037943876) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 1368227) (lf 6715389547731715719196) (lf 1368227) (lf 1368227)) (node (lf 4094009373) (lf 117661971955796) (lf 4094009373) (lf 4094009373)) (node (lf 2089183) (lf 114359142055956) (lf 2089183) (lf 2089183)) (lf 3375437))) (node (node (node (lf 1122313) (lf 13087473688) (lf 1122313) (lf 1122313)) (node (lf 11068316684945203691532) (lf 7822320299542938452008) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8486466154191170060422) (lf 1130537659237564472) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638012073) (lf 1044931881579905060) (lf 15638012073) (lf 15638012073))) (node (node (lf 14026907785) (lf 1008913531800387648) (lf 14026907785) (lf 14026907785)) (node (lf 64325255864341) (lf 7896026214343152943150) (lf 64325255864341) (lf 64325255864341)) (node (lf 7449747471) (lf 90169080578056) (lf 7449747471) (lf 7449747471)) (node (lf 16577880279) (lf 140750777352262) (lf 16577880279) (lf 16577880279))) (node (node (lf 18143619768329) (lf 9371720692151699734552) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115288719529) (lf 109963377180726) (lf 106115288719529) (lf 106115288719529)) (node (lf 778333) (lf 8707754992490189996044) (lf 778333) (lf 778333)) (node (lf 3424537) (lf 8781713137456840015942) (lf 3424537) (lf 3424537))) (node (node (lf 8412490009117514285188) (lf 6715425576528734748700) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953575599) (lf 1130534357481406472) (lf 12953575599) (lf 12953575599)) (node (lf 942181) (lf 8781541974282720559126) (lf 942181) (lf 942181)) (lf 3473751)))) (node (node (node (node (lf 1204363) (lf 3178857) (lf 1204363) (lf 1204363)) (node (lf 22542605918217) (lf 9371810766343270563868) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115557171377) (lf 16845553686) (lf 106115557171377) (lf 106115557171377)) (node (lf 7315726437) (lf 1098969576328445984) (lf 7315726437) (lf 7315726437))) (node (node (lf 1006739467) (lf 810740302842593320) (lf 1006739467) (lf 1006739467)) (node (lf 1433647) (lf 7527082324569524437036) (lf 1433647) (lf 1433647)) (node (lf 114912455598217) (lf 1071971067906097179) (lf 114912455598217) (lf 114912455598217)) (node (lf 130307430383788) (lf 828759099599945766) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 29139004497941) (lf 14228414548) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857884217955877012) (lf 116559910174766) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14027432137) (lf 7305739390291907379208) (lf 14027432137) (lf 14027432137)) (node (lf 140753999134952) (lf 7674728341350577111096) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 221195) (lf 7379562404179991855128) (lf 221195) (lf 221195)) (node (lf 499739) (lf 112163071557696) (lf 499739) (lf 499739)) (node (lf 2056395) (lf 828743699054985236) (lf 2056395) (lf 2056395)) (node (lf 3408175) (lf 17181818990) (lf 3408175) (lf 3408175)))) (node (node (node (lf 10000343173) (lf 3449251) (lf 10000343173) (lf 10000343173)) (node (lf 128105521160359) (lf 6641602578033813061672) (lf 128105521160359) (lf 128105521160359)) (node (lf 1630403) (lf 1130537657895387172) (lf 1630403) (lf 1630403)) (node (lf 16443547813) (lf 1098979471933243424) (lf 16443547813) (lf 16443547813))) (node (node (lf 10537246853) (lf 1144008874291871788) (lf 10537246853) (lf 10537246853)) (node (lf 8781505959783715651726) (lf 7896071249239915102252) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1679437) (lf 140753461166107) (lf 1679437) (lf 1679437)) (node (lf 7449976913) (lf 8707800042780114944038) (lf 7449976913) (lf 7449976913))) (node (node (lf 99516339626117) (lf 1144037459110920259) (lf 99516339626117) (lf 99516339626117)) (node (lf 101717107859607) (lf 7896071253637961613364) (lf 101717107859607) (lf 101717107859607)) (node (lf 12544308438262509879316) (lf 1153035862943596552) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 14093884496544365527102) (lf 8781695115361749106744) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14899724430) (lf 123155503644696) (lf 14899724430) (lf 14899724430)) (node (lf 1564843) (lf 8265105225299742343240) (lf 1564843) (lf 1564843)) (node (lf 1826911) (lf 1107982275289464852) (lf 1826911) (lf 1826911)) (lf 3391803))) (node (node (node (lf 2617434119) (lf 783715955561054232) (lf 2617434119) (lf 2617434119)) (node (lf 8560118009301034107016) (lf 7379517376979811090472) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8412634141899923931268) (lf 138002669371472) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911047) (lf 140753326932000) (lf 16040911047) (lf 16040911047))) (node (node (lf 1171591) (lf 1144021519816441908) (lf 1171591) (lf 1171591)) (node (lf 3557187603) (lf 9371909854331165917228) (lf 3557187603) (lf 3557187603)) (node (lf 130306960629957) (lf 747672307484590088) (lf 130306960629957) (lf 130306960629957)) (node (lf 1675403389523623988) (lf 1098979475960266808) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 12282175639) (lf 6641584554839210524696) (lf 12282175639) (lf 12282175639)) (node (lf 35737953558569) (lf 139650057355316) (lf 35737953558569) (lf 35737953558569)) (node (lf 12617996332616565440534) (lf 936825693675978764) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 3350935) (lf 8707908145663846449220) (lf 3350935) (lf 3350935))) (node (node (lf 29140078370853) (lf 7895981168451274506268) (lf 29140078370853) (lf 29140078370853)) (node (lf 12685058221) (lf 139652339056726) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401457348640) (lf 129752305074196) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3539277))) (node (node (node (lf 79791760605869319544422404) (lf 774708756574732316) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 97318390292621) (lf 116559507521576) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729259987013) (lf 1130517868833275972) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040960235) (lf 1107982276363206692) (lf 16040960235) (lf 16040960235))) (node (node (lf 114358739894408) (lf 13087801408) (lf 114358739894408) (lf 114358739894408)) (node (lf 101716973740197) (lf 7379562416274619760686) (lf 101716973740197) (lf 101716973740197)) (node (lf 12322848423588385046542) (lf 1153011673687425032) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 17114783927) (lf 1107999869354557520) (lf 17114783927) (lf 17114783927))) (node (node (lf 31338296188949) (lf 7822203197156533583896) (lf 31338296188949) (lf 31338296188949)) (node (lf 12416639145) (lf 9371864823832450269238) (lf 12416639145) (lf 12416639145)) (node (lf 761883) (lf 8707908114877520871436) (lf 761883) (lf 761883)) (node (lf 3473693) (lf 130855843250256) (lf 3473693) (lf 3473693))) (node (node (lf 30239724216359) (lf 7822230220953321111580) (lf 30239724216359) (lf 30239724216359)) (node (lf 1564855) (lf 1130533258238197772) (lf 1564855) (lf 1564855)) (node (lf 1892581) (lf 8781695096670051434518) (lf 1892581) (lf 1892581)) (lf 3440987)))) (node (node (node (node (lf 1597587) (lf 3391851) (lf 1597587) (lf 1597587)) (node (lf 57727112241161) (lf 7896125283639350624284) (lf 57727112241161) (lf 57727112241161)) (node (lf 869299194305118384) (lf 138001863180320) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7315693605) (lf 108863462883360) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624270987) (lf 918841537642201128) (lf 13624270987) (lf 13624270987)) (node (lf 11142328842320922066958) (lf 98967589650476) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 936859236700815496) (lf 15972810779) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 8523735087) (lf 1071953479478394918) (lf 8523735087) (lf 8523735087))) (node (node (lf 86321931657363) (lf 1144030866671910996) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339772698647) (lf 123156980039726) (lf 31339772698647) (lf 31339772698647)) (node (lf 1728595) (lf 8781478916191355863048) (lf 1728595) (lf 1728595)) (node (lf 140753864818872) (lf 108863999754296) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 85837127663781805736280084) (lf 8265006119719660945432) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516123) (lf 9371900858127027437632) (lf 516123) (lf 516123)) (node (lf 6510321741) (lf 1098959680723746836) (lf 6510321741) (lf 6510321741)) (node (lf 3522863) (lf 1153052362060709992) (lf 3522863) (lf 3522863)))) (node (node (node (lf 11074117765) (lf 3359103) (lf 11074117765) (lf 11074117765)) (node (lf 128104984289445) (lf 8264916056523206393896) (lf 128104984289445) (lf 128104984289445)) (node (lf 46734412161093) (lf 1130512369261789222) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986815079) (lf 936857579513495584) (lf 7986815079) (lf 7986815079))) (node (node (lf 13758603405) (lf 864786796906020910) (lf 13758603405) (lf 13758603405)) (node (lf 106114751783085) (lf 7527172396562072010796) (lf 106114751783085) (lf 106114751783085)) (node (lf 59928820162573) (lf 8781280757807751200776) (lf 59928820162573) (lf 59928820162573)) (node (lf 202317522370640) (lf 134151559610406) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 6641530511650192507012) (lf 6198808653873847435288) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 105015642742935) (lf 109963242962996) (lf 105015642742935) (lf 105015642742935)) (node (lf 121510330671253) (lf 134149546344456) (lf 121510330671253) (lf 121510330671253)) (node (lf 9445881521099734106302) (lf 7674737355146901635140) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 53330676293661) (lf 6420223628153316507676) (lf 53330676293661) (lf 53330676293661)) (node (lf 2056363) (lf 139651399532616) (lf 2056363) (lf 2056363)) (node (lf 778327) (lf 8781478922788425629716) (lf 778327) (lf 778327)) (lf 3440961))) (node (node (node (lf 11208302727) (lf 878307490654584856) (lf 11208302727) (lf 11208302727)) (node (lf 11611234443) (lf 9371765736944066543656) (lf 11611234443) (lf 11611234443)) (node (lf 5839069255) (lf 138004548419692) (lf 5839069255) (lf 5839069255)) (node (lf 15503777959) (lf 6789149506826970382372) (lf 15503777959) (lf 15503777959))) (node (node (lf 11745222791) (lf 954863182198366262) (lf 11745222791) (lf 11745222791)) (node (lf 12148170899) (lf 6715425586424339398702) (lf 12148170899) (lf 12148170899)) (node (lf 8117504253868195217548) (lf 1044909887320227848) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16443547829) (lf 1044942877501489220) (lf 16443547829) (lf 16443547829))) (node (node (lf 14429642899) (lf 9371702677753190219800) (lf 14429642899) (lf 14429642899)) (node (lf 35737953542169) (lf 7896071254737473241142) (lf 35737953542169) (lf 35737953542169)) (node (lf 135804653068487) (lf 828759097855115276) (lf 135804653068487) (lf 135804653068487)) (node (lf 3178761) (lf 1153035867104346182) (lf 3178761) (lf 3178761))) (node (node (lf 99517413531813) (lf 6715398554930970476572) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564735) (lf 138000521560072) (lf 1564735) (lf 1564735)) (node (lf 141302345490641) (lf 1153051256911921172) (lf 141302345490641) (lf 141302345490641)) (lf 3457359))) (node (node (node (lf 11342520455) (lf 878307490923020316) (lf 11342520455) (lf 11342520455)) (node (lf 97318390243469) (lf 9371954888128416448552) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729259986953) (lf 1130533261996294212) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943787) (lf 8707691955289546227748) (lf 16040943787) (lf 16040943787))) (node (node (lf 3422724115) (lf 1008916278633300040) (lf 3422724115) (lf 3422724115)) (node (lf 103916265447589) (lf 8265006131814288850990) (lf 103916265447589) (lf 103916265447589)) (node (lf 12322920488879004368910) (lf 8560036922513145774088) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 140204310421687) (lf 15973351534) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10330428900450345598996) (lf 9371729699350954491928) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12953526453) (lf 117659958689846) (lf 12953526453) (lf 12953526453)) (node (lf 1007691) (lf 936826793187606542) (lf 1007691) (lf 1007691)) (node (lf 3178789) (lf 1153049061915164752) (lf 3178789) (lf 3178789))) (node (node (lf 100617059377319) (lf 7084369465202851627036) (lf 100617059377319) (lf 100617059377319)) (node (lf 2089151) (lf 16845488142) (lf 2089151) (lf 2089151)) (node (lf 1876131) (lf 828752495148040224) (lf 1876131) (lf 1876131)) (lf 3318163))))))
set_option maxRecDepth 524288 in
private def p28923 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43ae0e381fca10f071c3219086a12f01a40e78341212d43a604d8598a1cf14d43f3883d1006174a872c6790b31438e33b868c8abb157c2ae4563886e01ac2b1846ea1c316bc2a350df8ca211b621b806108d943763268670a1b7092433850d982f20bbc836c21b064241b403c47b590821ed41d550d78c121ab286ac3f10361124e21b8651092611b241dc1cf107515360c180948a9315242c3854ca1a70f4c1454459886a1162868c5b10351433e2fc86aca19b164c2c78564a1970f540d345f187620ac22f6c5f10bda421e18f81fc80f3071c03c42a7854e412a26cc3350781133e26c84cf0b3115762ae8598841f073c107407b838e013c03cc649210d000603c800100f54326216802b088d41ee33b86aca07f061481f47c9a0f61f220d2c1a5028d08de3298236a18f0ffc141c5cf036909de1418277078143162c784dca0ef185c332456d886e123483b456b8ad616342b650c3808a062a814c06d2051430629385689f9b10d47e64765a15e014440e807706971ffc3b2434986920ed41a5506f838a41ba85fc1c7043607ec83f807688d310dc23450bd80ce11b218cc1e3027a0c5618c83af062942ee2d4900f8b8a179241dc06d201d20c60ac85cd0ad1203e2fa86eb101e20ec41850b9967642de1e283c7153d42d67188e5b82f23662719ce5b216a38141108e32a16b08941138dfe9cb7337c66c822319a9368672d8e0b05e63682859c1cd007e07aa858c105027d1a5e2d485e48d271a5c2fc86928f2320a43c847938f8e1e4a857c6410cc942b612d82a0a15718e40f950a98a761662853c3ad214b17240db50a38b56422a108c3f707f60842850c5ad2115427e1fa8342a13b17dc2fc86aaa11b1f4441e87da9f8f0a843918fc68f1f42343c7509b820a0512846c83d10853f967f28598824f049c8465099839e425e32e8210a12b1d342f444cb87de132a848c4352121424e1f8841ea12316a42d5845a8bd70e2421345e98bd616142f447b990960eac3e387b8a11f0cb441bc8450f5720dc3d5508d8b6206aa845c5c90bc920ae41d882aa113074412f8020a10f0c840fe508587de107a416c0130c25076e01481da8f071e0c410882ca10701140a05081839e1964309507f8d621d7a0edc1c508fa085c02781db20fb01d43c0c78120f720ec3b050798d62205a637c25d0561303e63782eb181d41de01d84588d97184c39586cb0b3141d61f18408888b10b4222483990721f32712cdfd1c4a08647064a578642295a839c1c503b541c6356825d078141be175861d005e0772836c3650f1220e43d8506b820a0502834c4ab0b3e1312833c5cf07fe1d0a7e7c3f71f9d418e83185d68ddb0fcc39486ed0e921d02832c5d920c71034830c80910161f0a82ec5c720b9132e12e82bf056d131e26385730995417e2ce85d2a0bb1ca43a5905b87e61d0a214c585036d0526286869d1f0d050e0a18009029109060e680390c6e0c0c12081f0884f10a41d684268ea7011422a475180061d4c3a850598cfa12d2238c06b08e1415e2ec873720ab3ef44005053857e3fd23b7c8370edd11c621b85630cb611c2828c62b08a508be316822f0ce108de0e78337046e083a827c61d03b5413629c853d0b31412e0e7865304660832824c6e10e35411e16e8344a08b01140a25043a0621eca820c839102d40fe0828166a07b0f1c7da47458e521d1281dc2810d2140e6244902ca06f149c2cc5035891640ba26bc63109ae116a819c639008e115a818c83b0f0140be328902c8f0f041c1e047578eae1e1a235c43708d540b621b846ca05310dc81442fb85f618dc36486e29f8b16f4391869d09fa1cdc3efcfc50fbd40ae39482110cb219743a250298cbe11b2813c65d041d40960e782108a2b14542f250238b5a3eba3ecc7d910822002810c139024e008280fc12302660082208c5b1082140762d78544a03710dc2385019886e197c238501787aa109280ac7470e922e9a809c78d0f4b21043ec475d8eba1e92808c83b0f91403e32f820e8fd321043f4500d8ee6200a3adc75b0fbd1fc641e878e8fdb202c3f847598eb21fb2805c5b30f970f540d647858f961ffc3c240c78b66031a39fc7290e7d40267fe90078cee1a3a802c83f0d7d400e32a86a8a00309741594fff8c0618243544ffd8bee17e43544ffb8d3a3fdc7fcc6c1107f20fc4208822904f1d6c4134ff78e46170c34e87309feb0f4c20f4ff386fa3ee27f8c1d103a60f027f7c25d05213fb606581b69f6b1c8c34e8fb49fab0f847ea4feb8f7a1dce41e87729fd3077c1eb828a9fcf0f1c5604fe5821a06d23d1c83d0f453f8e29085589fc30b747ee4fdf879228627eec25d07ae0f027edc3d9025a06aa7ecc1ad03520f640a24fd785420e8c1964fd585aa0cb27e9c375031d3f4609a81909f9f055c0da4fcd8c6a11627e5c77f0d6320e43c446af8d5e18043584fc9909610243e2c75d0f891e7e3ae879e9f8f3f0c39b4fc59052211a7e1c8470f3720a43cd479590821e527e0c10500413efe29385469f7b210441f4fbb8ae613ea1bdc37b1f730f4420f4fb787ae0a327dac3e50b861cdc7d9c40d1f6320fc42087ba818f031c7d7c3db03593eb62868fab8b761762208c12f0355103e2088391081d3ea60c985a1079206fc0cf4fa7812606422eec6a10d81176e2ee856f0bb53e961ac83e1081d) (ReplayFast.packedGroup 6 0x47d61f28734a3e70d7483a51c98b8647228f8c84923df1fec8f6c5050ba547ae3f68558a3d311742b251e78a3216ac2f251e1817247828f2c35d0811478e0ef830ea3c302c401051df8596077c12651dd85ba0c4a8edc2010685476634e9004a3af20dc39a51d58956130a8e9c1350a8d474632c820aa38f0f6c8e351cf9f7a1cda8e6c52b021d472e10b8e9aa3931a7439b51c78b5a45f28e2c38b083d0cae0fb832aa38702f40d351c1895613ea8dfc135062546f634f9004a2eb17ec8ba51bb8716109a802d0050e6d445e32a9116a3730fb41b9841ea36f17247e7519b8e461ba416a919aa36b0fb41b98422a31b0fec8c651b38fbe13d28d8c5c3095646aa8d7c6a30e6d46b608b819ea3571cdc3ef84faa3530eec14651a78a4e150a8d2c3b70519468e1f9874b0849468609d81aaa33f1f54424519d8eda21228cdc7b90e71466616383ef0849465e3748734a32b1d348c551938b8a179a8c8c3cb0b4602b48c7c11d0345463606d90a4a31716a42f35189870e461e1678426a30b13243e981a28bd70b3c3a685eaa307036c15b51819ffa43723cfc79f0fc51f4e3e987768fdb1fb4424517f8cb611b28bec0bd035945ee145917984c21a328bbc04520d145d6304868c9f730fb41b38fb8a2e7010c0f5517183fe0ac28b7c62d03d945b60f681eb0bee0014106516b8b5a06b28b4c06b08d5410e316803903dd3f068a382ed2085192e0318fc083f7192c0fd512580ca44928b3c3ab0f2e0a828b2c5c70e81458e0339040a21314cc884483380ca20ca8b0c6430cc9069601e81a5028e3fc481550d78c06435a8a7c639229d4536021914ca2bf17340db46c98d920b9a0d2c03d034945760348337041d456e02084548ac3158480d51598c72011c22d5157813641628aac7bd0815454e33f826680ef00ac03b463d8c7a1992025c025009601d28a8c23b060607c28a7c04708b11256315849510213f360228fcc90230104408514d848618b48a5c30103e140d60369034a28f0bb48a3514980d640ba83fc6250889123e328848e8c8b1914012907ea28f188c0ee514585ba0d1a821d04306c9450e3898548a0ff0a6403a907f03f5123e24790bca283197c106513f84ea0f0289ec05f0129015e02b831f21d544d60198477226a077289dc5f7205944e606084e082a7054c08751378c5a07ba89ad031103242ba899c63903e144c61e9841f225f0edc148512d8c7207ba895c27f03dd44a601c81ea89270184249512787ee0f023d4c5b30355139e3d4832c89c313842c484e6a24b0abc32c9024a04f04148134833855e20ca891c3f7068d206e2eb876b10051fe63fc881a8efb099430947698efa1da2890c54108b5447e300868ca23b0fc4212511b8dc2150a88cc64d20f5445e7ff8702a22b0ec40d65091a122422a889c33502cd1f3602b87cca223195c80d510f87fe44362e781b6a21704a408751098c42111a883c03b0c56115a882c3d50355440e16f810e907b20f473451018b1e179287fc5c903653f362a08fcca1fb018423550fb8b9e06e286cc4b3014142fe3138670a0db195c23746c78e3e1b1c38e50698c62115a827c64d0ce21d1c7fe502b815e00827eac3f721493f162d683d90359396e3a385e8908316b40d4483d9cde087472e4835855220ce32c820c90531c3c2134821809e42fa3b2c47f0ec9207e027906c902b14347e24813839e40aa408c43521f5202e02790d88bdb015c2f64809838a413a3ffc17b1cb51ff62829068833f064c0cf41d9838a07620eec1c503b906860c981a08347064c0d1419d832606723e3c3511fa9119e217846683f7071c0fd47338e461cca39cc7230e711cd639187348e631c8c39847378e461cda3bcc7c70ef11db6405876c8ff7202c40447e190161f823eac80b0fa9000e3ff80028fa720a43e94675907a19d23b5c83d0ed50eae41e83aa8eab20f43aa47d1907a1f423d0c8410f41040e42081028f4f21043d342db90420b6a3fcc82110691df6410877c8ef720cc3bd4675903e19d22fac8150be91fde40985f48feb20442fa45838ffa160a3f9c7f70b051ede3fc85828f431fcc2c1476d8ff6160a3b5c7f50b050eae3db83aa85b71e8416d41038ed6040a3aac76d0205000e3aa8002a17b10dc85e4211839e0842855c1cd2155416621c9058a0df088c8374753886a1d4a214c3f10851414e1f79052a0b71ca482d44d7886a135a828c43520a108be329822e84cf0744133473d8e521cf23a0c7290e811d0e3948742841b073c106420b839e082a25ac439096907ce0e681f283e307340f841ed839a07b20f7c1cd03dd08260e7820888ab10d422a445b886a116a237c43708dd0b9e0e982e68a5f10ec29741eb839a07aa22bc43508ad114e21a8452868301a41a045638cb6158a11bc069046d0a9e03282a6a0cf1ca48335033886a40ca87dc4d508ad43e61dd83b7068943de0108605041943d62938564a1e7053c010502781a600820fec643038e409c0fe429585fa0f02147c28f07620a52878c0612035410632b902c8f1319043c49041215d3f861fa8fe0a10f196435447cd843a421a3c4c1c7085e1e243e681fd08ce0c6c2a78166a0f30fec0db50578b7a415a813d0790cc90d060e78341204d43be40187e7907a1f9a876cfeb080d40660369018a15304242cc453f8a7e42a2223c42d088d)) (q (ReplayFast.packedGroup 6 0x3f5e2e79067257a06d40db86990dca052c0658fd6a69b1c043a249d987920f1c4ec534b8b824b0a9a4c6af1cb14d1e16e8fe107ea1cb410353458dc204d418a53438caa1c0a8fdc6e523f54d060f18314a67f0edc149533d94fa07dc58f533b8d321b9497a51af8b8646ba99cd2f310954cde255845f24bd4cd62c3859309c94cce09a82df26554cc60e99306a65f0d5c47053158e5a4c52996c3d703d21b7c18852c7a58e0a72879c15521e54bc61ff92f0a657053c8e640df85be3f7206ec0df01b91e460fb8e9e8eef1e443bb526f889249ba994c7e10f854c9e034820ca64b173c7e753238b6a1662990c125026e008298fcfeb08194bf62d792fca63b49cc0da531b8cee0a3298cc16703694436409806522194c5e3379136a19f17dc867531584c20f02989c1f706ae3a5a988c3bb07621df2987c3bb07620c4206ec0dd00414c360908020a61706d47f28166a6130c44189804303dd4c1e16f80208f0b08543c25305a1e2001401d901b09494c0e13182ba8efb3fc43be83c0807f00fc89b4af187c60f84578513f85c20f0237dc6fb062d0bde1eb82f7227d4c0600b8166a1e3129c878849ca5ff017c10452fd8892137297dd2bd2546419a97cc1e7051d4bde17b83c0a5eb173c1ff8744835f04ec0d746a78d4e184a96bc5b125ad4bce3e2840aa5e3032c88652ef8dee4af2976c7c508194bae1fd82baa25700fc89551a187b24682974c1350a914b9e2248548a5cb0d8c20742078c261bc410383448df70eec14946f18de21bec309512385ba448a971c3d9035546f60ef8256a26b0fac8de50578e46415a3e9c3cf0fa51916312913480a7014c32252c387d646ba94ac3f1258508462dc8fe280db01b410852878c324a1a0eec62303b949ae282926aa4eb06f493a51ad879a46b2889c10b2225040e0ca81028ceb1c9c33a4755832a1d5216dc1cb05b54a061e79280a32f0fa48cb507f806641fa884c233252907ee02c81fa860718dc1814031806244222b0c6570ac145f61ed917ca34316c48d042fd87e24292083c2fd020d448631a9120a25b011c8965043848a410a883c499220d42ae02390aaa5c30fc492d52df8b3e4b7628885d8a503169c94052db8b92179a96cc5a708163fac94051d98b7a14348ec52d7835606b404c9020a13f07fc84f51978b82465a96ac5c707f21d02969c5bd0bad4b463708546a59f02f490d52cd8dee0d1a965c5b90b42175a964c50d25892fd65fa8598a58f3ef439b87330af60c9619287b4a58b07042ed52c3859a1092960c5d7257f415439a517187ea45c295ec5cf07fe1d022c1c4ab0b46160a8e9c5850b1a1b848e952bb82ae0fdc1a152b987760ebc0ef828ca3530f5c8d48310a43316cc0d650fb87fe43ea1d3c039047a4862198c16522490cbe198839b065d084632f901b0b9a08440da43a5874e0e943db52b787320e5c3db525f8b7e148492f85568d9300a430e8764820f041c3645121808a448295ac49700760252959c49921bd060e02e81050306059a958c6570d514abe81282c5041d077617981dca55b134c34647858c4a1e12955c0c10d191e160198784a0e700cc3129072905b00544164785888a1e1483952a98c361112953c48909a640ca144c03f05114a960239218851318cc14481eea5471954356521985024862950c62d047e19c294fcfcb20e541f683e9072a53b01a419b8208a2a345440f883010a8d45060369140a5371e443e0529989721e8294bc6f50ac9291e318803b092e291a94ac653217d4a4e0478670a52341847d6524b8086492a947c64d0d514a363b08072a51719dc8405289886a10dc25152878c7e1992523c4d308ad1a56300869486430c8452347818f0201ca3e4c4450f9201d2942c65304194a0e048825086070c0c0f65281815a06823e9c5050b3e02b40d087d324d549fe318862f0a8549f61f0832924f7102c3d587bea4f31cb433e8598a4ef16c404f80990b320ecc0d652758b4246b2939c15f02c60082938c5bd0e46064c2d0876aa4df149c2a2524b861a492a936c263056d49ae2cf84c8a4d30fdc2e681650369499e2dc85bd17494996253849f0ca2406a931c3f702ae06c2930c5cd02b206ca92fc4f724bb1d6c3f7525b8b9a05640da525987d61a8c7e3525787ee05840d84f5da01a175a7a3d00d0bb134c67a38d3108f23d7292ac6790969494e16280faa4a304b418a524f878e481a926ccf31d1e087c732524b8c6e07ca15cc6f50b961d0215ac2b9076e0ad2924c12f21a1486e1ec921aa48f028c07b52458a421e82921c1ff069149060ff90f9056548fe255919ca47b18b40f9523b8d1647f291cc68b246f141c8fe52358b5a3f6a919c6a3054148c62048fb10e6948be05f81a8a45b0b1407282b684171974105522b8a5a043a914c1d705e9489e1e8837d084548960328208a447096c34580ad04e5488612d81f70539487e2e385e6a43b0fbc163841ea43704b40d350058a22401290cc63303dd485e150879f09f520de41b8738a42b0dfc211521387260ca2908c0690411483e28e8f84a30f0e248c3520d8c6607b28c9c5a92325482e1f491c8a01702fc80552098b3e1a2c28884c8a40f096c13952058b8e480e3a385e6a4031fec8ffc50d0ba5132625584c8a3fb0f9434e85c3200947ee0a58558a3f310243dd91f79f7a4722102c205213d) (ReplayFast.packedGroup 6 0x3a6410b8d0ca8b30e140c8545787b24cc41898311039a4c82a2ac1cd039e094aa29c3e120c53a9e0e68ea6a8a302ec010510b85be442a0a9c2df02a51a562fb8694a89f16842cf8a20825304a401053f3a5ea0ffc2b181b4a61b16842ce8a26a5ef0eb43a24ebd807a4c32753c1cf049939f63b992809cc73d6c7b9847f1a5d397e318845299e30fe437f93f299db0f241e389da85ff0bfc97b4ce999e2397c6768219044a33a272fccf1044e08746744ced99da087c72f4cf199e2398c10a822119d1398e75382171a3533c673e8e63043633c2745ce8b1d7a08641128cfc9d7b33bc10f8e609d173a2c69c82171d791bee1eb8041008a1beaa26c34f031d512e0ac8566a8930f1c45854478b3e2e5aa22c3d9260f3fc498383c0a887018407d544185323bfa90cc0bf2431358e6b1826d1cd90cae1f3832aa87f167c2ce8bc2a87b16e42aa5301801e4c02a1dc5b122f91b660088005028d1b4e36c86d2a8734a047f593a28f1f481c3c792c2a4a7023492954378d3e4882a1ac25b053950ce896920d286342cc270542fa03e0642a16c1d71cf109de13b911ca8570b54a025429a16645cc0d354278b6206b2a12c37703fe43e48b85423a15607cc31984dca8430cf41e053e9a7d22d4aa0fc5b10a89506e061812b034d4e161ff92ef0572059a19ec33d283549ee1f0927a84ef4af41ea938507fe173c0da833926f2443c833872928360f0404e8277034e0ae481f541d83e6010c0c8541b82161b3636682e6a8331a84788518f879a463aa0bc38d031d463e2d2918ea82b0f1c8fc54138196498a9add35b081103162d9812b018950467e49196a81f3f0c14f540d8dc246fa8cdc25b23354c762e6931c8e730fa439c540b80860a2a062c0c5035150263dd94079f7a4efa365c65b0d95501612d83cb075544761ea911ca80701bc0c04007800e005c0a254019ffa438a9ffcbcb0d162b629fec4b1254549ee1a8927a830b06140da53fb8c661a329fcc45100914fde37b8744a7eb0d54196457b8542485c3cb857b07554fce1728344a0030af40ff83f520014ce61f29338906f0fa441b8332a4fb0b5493e53f18a8a151c36e845685670fec303860d0d520aca93ec35124f94fbe303860d0d514fb61e4840c8e73170439c53eb878a3ed29f4c35117054f9e2e690c0a7cb0d7c87691aca7c707840448256a7c307340e7824ea7bf0d7c5d353dd963e1a7c9edc6af1e214f2e1d182d3279547161f891c4a7b31a743508b20a7af053484753d586ee0d129a6c3f926994f4e328861283730fdc0dc53d19f6a2c829e7c66f04a9427e84f9170a79b0fe437b93a18e921d0284fc3bb213d1dd69d087748537096c1f1829b075607d416992ba8a5314ac29482e6855b0f0404ec2ad0139466e1f3869f0b82466a9e5c34503ea0a72847c3e90dd2423c8cb4cfba4c6055c67d92ba85470a2c31982a2a79318b40f842a5854a43e2151c03903e10a7e151839d053d4f1e316828ea4f749ec3e353c5879a169408e819ea7871dcc3de93b4a78300dc09f51338c9e1c0a36bc04722651b4e36e86128bdf1b5c2f786d2a77f0f948e446a7878e09c2352c6a50d4d4ef60b090faa77700140a053b98626010c18853b7806e09329cfc5af09ca164c2a5499fa73e00e4187495b92b62d844cf835b14cd4c0e3028655260600829dac3e1080d4ece3168629062912a625484e4840b058410253b180d20ad299cd3390e6d0ace0e881cf05654e7e187939f03dd4ebe319868e8e731ba439c53ad8a4e16bc2248542a757180434753a982c20574010515399be44fe03482b0a06f1cac89f4cdf856e0ac432c820e99af16bc81b4cd599be335c10c8cd4813b02748a953a783ee369a9d2cfb127470f1c20653a18ede05fa9b1c3f726c54e7e187863706254e761fb8344a73701ac0b351db87ee476a893c2dd224d4e6689684e4a6130c443199308a72f00dc0a042738eee09ca963c3eb0f2a4b1a9a0c131268109be12d826ea72b1d2497753938ca640929c8c5bf0f4a1fa427d857d0ab14e3e1f98749244d4d8616e9360a4670fac919538b87e206da74dc5af09b906e62e68165037133fe1118e9a99f701941a34ce999f633a41118cfea6b319349ac51cb84ba0af41464e6f8b4a4e2a67cccf91cde472c6874cf999f2087c1128e5ca357170c8d5538d8b4a0f249c5c119033d46968d28420a713344c75182171cf133e6675821919f14e1e302860b0d514e161f88422a7071964355538183ee38629bfd06726fb1c2c97a537b8d3a3962694c4771a5137960a68de4a6f306d403181b69c1b0f5c09b80c3034d35f67068d7d053238a2626cbdf189a089c62d53598c9e1d12682d3591a09019632e806504194dde2978598a6eb4dd4110821b1bf54dd666b821519a90be617c83c0a6e73ab468282211ccd4dc60b98d42a6df0b7437b8344a6db1a7c9a4c74f26914d3e9a7936b80ba059a0f4c1e923511cfe8e8820b0e7d017e02f820ea6d33bfc9b3cefb0d6a3bf28edc16123b54d961fd8fdca6c71bf49b0c165068d4d7e0a581b4835f16c40d7535d881a4d6e3dd8fbd235d4d6667b82191a8d4d1e16e932d1fc21cac9a3535787c20d64205535587923ed29a9d26913614d4614d83a30651256e4ad836306b2296a4adc99306ae256a886c5cf07fe44329a7c2df020a0c3a99ed33d1705))) (q (q (ReplayFast.packedGroup 6 0x431202bc70900e6015c86290db06cb092478240578e121c1c3b08f990f6611cc2b18df521b6084c6b384210c9e4acc6a18e8d02e607348a790330a62015c1778ddb08d210d4377855f21be184a02bc31f06ca1ec402b86b10bd91ece6b3870908e6158c6fa831f21b6084c21082ed0c464acc7ca84590a62015c9b8836480af1ecc3d8882b0d62015a86fc4b10a7d3e5601180451f2a3f023b0c709195101ce03990db049232ea039d1a50e1212546ba90db21be44e476087090e0e3e6486d8d67009e00941098073004a084c3b09031228e3a3411f8f04a34b1c246a150df8e12437c6b3513984663c1286fcd4302f6394a86dc4730842193c33850c59a863dac23e8f7c9f2b350c0bc8dda99ef4dcc10d821519ed3c5e78b8f6a9e5b350c23c8f549e2f3d5423a8f7c9c1f02fc2704bb991424cbc47646fd847e00fa2f9c27f225900fe13f803e8bc7126c86d40578daa17cc02b442180e2437c21087091ed51086384862b0dfa01c47aa84751e0a03cc7be41fb852e07ea038c62b0e123d543848d430e121c3433586fd1e6601c4336862d0e0e00ac23c8e8d0f063e647e0831b268901c637e84210c5619ac38687091772178c70794950ac63484038818f1341383e2f1862d0e1246926ffc45f1a55178e5dc86fd084218ac31387091bfe383c2f190c5174d383e0798cba9bff2ee465d8421172e03cc37e850f0e123df26b3c70d0e123cca5dcccbb0c5a1c34384931d1bfe1c24386862d0c4e18ac37e8bb9246244e40768f950bd2359c1ae8357218a2d4ca4c8b829acf383c5e5850f1e2e13046b34e0f8a263cb26ffc7090e1a18b49284cd99bfe383c10b8cd8a92b3c7c78c84791a31437e33590dea46348c4928c0f3263948c686285e915b143162898f7c9f2b03cc07685e909c252547c24cbb8e123c125dcc62d0e123a3437e862b0c4e18b438687091e6608847ca8d431e0a09a407980ed0bd213849ff85131f2a3df47828e8d218a09b407880f319751bf6210866b171a19b43358a710e121c1c386866b0c5a19b437e835d1e651bf659f8f3314e20d5c5b786e50dfa1bdc16e8bb924a22efc99685c106c60f947f39230a4a30c5416e89a5177e0444996925107ca33b450c931f236e2eeaa4dd18d0d594c7e7d481bf263d526616e932ca92f1dcca49c8031f5952462d59204a68b3dac2b1883b1bea0c7c7604a778b56179a211c5af09c91086384864f0e0e1c342fc866b0c5a189c31584212922524c9dd85e917763c149dd8a77158203b42708423175a2cfc2889344a92b144c2878bcaa9235244a49ca77084e108c16386ad1d1a524c3508f31044234f2a49ca8f03ae2b92a48ca77277617a4213842301da1384a4885131d123dd47a28f271ef235c417684c104da2a5aa48cad916a62f2c0eb850f1d11509e1ea94269ccb39946798d1d042a3402732d4910442086c73254919cfe085c75452bf8b7a4afa53bc2cd14ed3e267448f8905da3cb29ddc0f3084d4c7679991a59d1a08846a150c59d1a08847994e9b80224eea53bc3d323491e0e23c81731ed6158c6fa442387a251dc21144218e0e189c384866d0c5618b4335870d084229d43c18a71084e3a6c53b843f1e9a1a2c1668a409d3716a498e478394ea29c428e850f1d123dd47bc8f451e4e1a2c176843f20e617be3c185ee884319b433587070c4e1c24315862d0bf21c3432790c5084229dc2d785430b263a6c27280f1084d10865388a7d0a26402c4e485bb084206f4213895d058e4b8452286ad14f211a4350845f1ec910862ce85d510061dcc9e28a5107a20c54a3b842102220b340cf83cf1481431638486270c5614642f1c5ab218a178a98ec5430b1a179a93fc3f12639439693f868d0e5a43929ebc2d527ad46fe16e836b237d523e286869d1f5a523635f948b904e201aa44c3e523f1521e1a88408a6df50cc9a2c1d71d113b7e32884688f731c8c12d87b925853b6e76f848508fe3b6a9a0c36d26dd1b2611286c8a6570f249a2438187024d028d7c123265507761f591ae805f00bc0ee529587a64a5293ac3cd24e9158603585608f1301643c4502780c6409aa42ce99043e3bea774c3e915d118a61e48ee883d318a40f451cf8b7a473c2eb41298dc211340948546a9070f941f183e115e9510669284811a7136066c094411d3152062d08890a8ff0f3c0d05345879e2aea87bc38526893c860e790f69dd343b40d041538242054a68bc8030bb1197e32f861286830d042b24d159a2a11dc68b4edf9dbe11e47744f1b9e3611e479054698df61152685d4671a15343e1e490649a173494a348d389a13343c68484771a1551f62fb846ea8f7164c2c48546a8f30f3c0cf52bfa57e17628e7d1cf100138762608e1ca8ef0ed41d68310825b04b40c854758b7a0f948325473a0c2103a6abc4c11aad0a360e6828c85ff33e417f8c5b17be087c61d510b87ca415a842c3d1210906be1ec81ae8a5714ac8855471890a3d12a37d321035551b61e481a0a8cf519c7a584791ec10a360e8828ca8d7519c692946988ee34aaa33c47f090a3d02a32c59f0b3a2e420a9c52d02a5518e81984530ea618d418a545da8ba11528ebc59d17390cce1f491d7066551868cb8b5ca8bf16842cf859d14391bee02386fa920f167c2ce8906a5b30f3c96c52c18b7a4b02a2ec3d9026e01040d3545b9cda) (ReplayFast.packedGroup 6 0x18f4632402d80ee009c40c901118be0a245f8802d255212dc34a41f18eca1cb43948817251e205c0f88c5b0e520aac40e41f1902e2084320855909ba1a540f886bb1886087c5f680e70e4120862ac84dd0d2a1aec62f481f8e5a0efc1dc87290d521abc32c82b0903b13b4600481789d6328a3f9c72d0c6640ea0f8c55903e2137439687f327f631fa3f9c55903e231dc3f986bb18f91fce316855903e231dc396872b039a1adc640864d265e184a3b2c559192907c62ac81f119291a5639693fa83e3156426e81f1097612f43b286948f1313ac6574765804e18b43b282892256317a3b2c62d0e5a1a345fb47618b220ee42a681b48e4313b46014695804e156422e80770d2907c6013855909ba227c03b8a6d08ba1cb439581cd093a18b40f84695893a29c2332c4f10f4115662ac8591077206dc3948ca301b61aba32fc3450436295a320c72d0e520aa49c145418a822fb231bc04322951866655828118b515662ac8c9b0d6a32741408c588ab318b42ac86670e521cb43548ca3039a1cac309869d0c3101ee10d807a8c331ca449e4559804e18b486e8f2d01d6319479680770e521a8406d8b0a8a830a045ef4467a0860efc1d9846683e3199c30940778a8201dc6fd864f0ca6009c36b82e908e6453c0f88559229a329c5f48c2718d631040bd881e80ef07c403b9138807f009c2cb858b050200fc27244dd804e165c2c584df051213722acc58b0b2a4b422a0c54103e201dc8d28c868a8301dc0f88be908fe321226dc0eb036d119e07780f305210e9e186903284ff13ac60241f183e2316211ecc85193611ec65d41f180ee11cc2cb858b074e03cc07684e3206631ec6428475192901de23985970b1608f403b827f088a07c41d380f301da138c81990de83e311cc03b827f004e00e40308095086e0efc2cb81cd08ce03bc07480a1004207c40a990fc83e3009c1df83b303d607c4319829088cf08f46288473047a01dc13f84451bf6195c7604445806231f48198c5b01e60c321a5c03118b50c3601385970b164a942f984e280ef08ec11e8487061a37ec32b8ca30c72009c35a8077254a3272186d31d19021ad463f828118a109fe11e8be11bf6195c5f7847300622fac35c8be51bf6195c5f78027225a18e40188beb077e0ecc953881124620a4211ec23b090a073411e848104fe1cac39684370c26195c5f7923117bd09fe86d8c94847b08ec2428473227601845f4423b993600c60e6862d006108a6396872b086e197a0f2cba50d462bf20cac72d0e52421a03bc72d18be4ab462b404b8d723192013c02704523162013c02704763162013c04b004e326a025c669039a18b4018823f00961cb43958dfb0c26314c2c883b90e520ef42ca8c7b08f21d841a28c670cde241446e86e90aca23f2025c027047a2fac11f8bde80631cb4395843727a5009e9b88027047a198412a8c6b1f32052c1098721006210bc320805108fe012c015861b10561d9440c8817103a05ec80886b11072432422284670b46148425585bf00ee1fcc3ac855900f6306203bc195032e2f6c0e38002809711fc320804b08fe20741a58c1f02f60002018c027006231ea025d077050231fa018cc6b1f32084c30d848504fe00c480888190cca45846fa8471188d00c610984850c3600c41a5881d22c23102018c21318d6012c24281e500ee31140188c0880ef013c9b9807683cb186c24290c90a62084c7cc8c6b04fe073402181051882013c03b816902f605140f28c210e5a165c2c8858b086e1b2c653427f890a186c31f8665102e1ac403d8c408097121430d82130e5618dc025863f0cca206440b881d20221ac41a590c900f614c4371830d181205e4000404b8c6e121430d872d0b2e1cac2c8858b039a321421b86130d9618ec3328819103a40441a590c9009614c418686e28097311c608804f02f201da013cc6b047a198412a934526e2136c7cc8027020a084c620827f0096185c30c82811969012e012847f22c21d9440e816906961e24025806317fd136e0138541270d09fe635823d0cc209549b8827f104205ec613427f9bf6185c30c8bf9196a09fc26d86949043084c9a29371188211fc8b0881d06960002013cc4126e611fc6fd863b04261ca44108027181920863b288210c2e1a8414b86af050232ba9c3c45d0c72011c330823d08b6453c28b84a4a6e705e460642ab85561aba9b8c23d17d14d1611e866104aa0a04928c43d24a21ad464e4b0b8d3a2c2a997c729270d0a063968280a63b1cb4959c729256149466428c7b1946195c6fd52318e5a1ad45f6828185024eba03bc48500ed469664d847f17d144e65f48c8508f231ea86fcc7b0902325286dc59107723f0281acc8508ee31ea7e0c0e9036d124624890bc9f3316441dc81b49f2b46343574f2d8b220ee40db423d847a3162760cc650d72315a6fdc72d0e56073421a86390c2537d63208643187d32ee64e8a47192920ae30d8477215d1ece66a8225043e37ea3bac1190eea39ba3d8c3e3081a1e0e1ca82a08e0f1a7c82b46ef87e64e822f6c5c907e206d22afc3d71fba4c54356454d80ba00dc2a640578e12015c86d8cbb04663b02039cf2d1ed5015e38487071ace436c02b821308e6193c7aa8f9906ca3cb46a18f6b00561e0c2b18df5063e3c147e092a11d19015e86d870900e6015c7608239206a)) (q (ReplayFast.packedGroup 6 0x1fce2d9922e8f170b741fc92cc8f13345423f84851e291d961c581908ebf1734a254721811e0642365cfeb033d0d0e16e836707da0d0a34dc6cb252a214434d888a8d971b2c43481bb252a23ba365c1bf037a4a5442f46bb87e2485234dc1c110fd1a561c181df062919ee80685da8ccf0fac8e7465f99ce085c70c4647a6ea3362320c35d081d18f61fc93408c4316f48fa461981b61ab22f9d0550ba5156638492f48a8f151c72d851b06c9151e02c85470a36240a2a3d0a3127a1a7421b843506ca127c2f4860b0c0a1aa448785071c924284448808f10de06ec3a688f689bb3e047b784ed1b1512de3a3949b20cd10ae371871e86cb0164481430d87e2457a125ceeb1cd609b46b04245848a19c203dc3ef18dd016602c84b700f60d942154079825e1b8a02cc4b700f610ac1258239048a092426e8213086a1c3c3848edd1da239b474c8f011e0600cc02c830d00f110ae21a84dd085601ea2a0c3fb24b514f62c281aa8a731d3c72944dd886e10d47a084b700f613747ad84811ec2092477344dd886e01ec0798ee6896f01ec21b8435096e10ac7a08ee71ec203cc2408f5a885710ac0798efb08ee3b7225bc4730c0a17f4338442b88563d1423b8f72885711ec23a8f4a80f711cc30285fd086e10d4215946700f619c2233cedd08f23b9a223d0ef0a69111623c8dc880f710d421b842b28ce01ec222842b086e10d478f84791e3101ee1098435086e10aca3384730c0a119c23c84b71ea6137411992a11d5e3a1403d80290f1640c48a384471ea11376215846708f210d476e44b7885610d421b805728cd119e21a84370856519c02b8435086e10aca338467088e3d9a233c4371ed210ac21a8f4100561814a33847304263b9c11992a11d623a1c186807a888b1c54039442b886e10d4215946b088e34e2215c4371bfe249c30284371a7e34ac222860b0876119c6a085650b961aa469e86c30c8e1884215869d109a1a6c4074467886a10dca3580571a71111e38780728483172c1204445886a34921d3ce3b1c8211e466e434b8e924a52186cfcb228d0bfe08c8d988557121469442898a36422a140c2c71f7109fe16581df051d090621b843b252d08ee047849e812710dc21a866f0126128a114c3e5081507ee25f8e3c83e31de42c141358cee19ec15b41298236045c4e340759496270408c895680970144014907c807f3b6c684403187aa4b5a016c4d30c5e114c29e853921ca177c28e40278066111a012c559192a00c4013802d004a37ec32a865b007e01d4952804a80eb1e246444025804a01d40188661096e00b2012c075004a00b431c80270b16165412082aa80ef17943a740758a0200b48ac830d18b100c6012802d00621264013803f19564a9462d4031804a00c4280802d004e1b5c023914f074e01d46298077026a025402d881f04fd01de1d983bd0dc20c4a03ac02d229e40cc01280270c7216541208466806300b421e848d08890096018802500ea0d2c629407580620094629802d1bf6195c0254031804a00fc0168027254a322401892511955009601f8501005a37ec013845d004a0e9c95287890c9a1292012c72d005a10d43958639004a42046fd8653009608a2012cbdf00a200fc0168dfb004e1b5c03b872918be30ec1448bf1004a04a462d804b050201d43af86b103f61aba094c64d03e100fe11d82ff007e009c016912d0d020efc1d9812905221374070881e89bb009c016912d0d020efc1d9812905221374070827e89bb009c016912d0d020efc1d98129052213742a08c8a89bb009c016912d091a13722a0c1290d02009c016912d077e0ecc148802d0a82123427780e117f91506013802d225a1376060903285ff009c016912d0d020efc1d98129052208ec6fd80310c9a0bfc060910684ff13b413f4129847614040168dfb074e04a424c80310c9a0bfe5f184eb17dd04a60168501061a456401385f3074e1b5c21a83bf0b2e162c2ca81cd05fe12940738081014204a225bc02720921b5a17fc02d0a020c348ac80270dae18e421a872d0b2e16442c581cd0d960bfa11dc02d1bf61aec11d86b718b61934632423b80de14040168dfb074e1adc25b84a50cae08ea25bc64d1945119e31b90e085ff41240168639008e009c2c5859522a10aae31b8546850301bc1df83b905fe313211dc6bb0d6e32b2114c4eb195907c62758c64805b07c411d803118a608ec0f88031005a140426e872d0e521fcc64486b7045108ee01681f10476321c23386bb191108ee11d82810556119c39692b3195d119e016850109ba1a52155c6b900590a0611d802d0a02137465587f318b508ee64d86bb005900fe35d8bea805b07c464a802d0d020a0401f823b21b62faa11dc03108ce2f8a01fc281192a07c411d8c87007e1c54648403f83e20aac33381f118d218b4016872d0e56073430984b718a618b40f88c75004e00fc895889f09822fca25bc027039a1cac396862d0c26003489b801f003620b40f8821b18a630fc1608f20855701dc01382ab2542314a155cc6907720ef43278653191a197c61f423b84760a0614081f119090a06140931d19450a0664a86b5005b07c40168c890502314a114d28f191500b601886190e5a1ca4958802d05023272016c1cd005a0aac114863318bd0aae2c883b91876087c7e08540805b3144016861b00ee) (ReplayFast.packedGroup 6 0x1c3c18842ef804a207c6188c3705de301a40fcc0f05da0bcc605480b8ca608e402f44db81ce06da03bcc5900ee16441dc84da80ef01dc654475fa80a1ef203bc07718b11c1e5f48487192901de2c8858b0e52107403b45478d421a7458e44f18d422c2a260c82d2059067608c819c897f0eec1d8830e80e3193c0388670886f003405994508253003405b902a80eb04a403a44359c3a3542120c00d0c664a2a097cf291f0634cc6e8880b1d6d024e049812f1ae212ec6b6412f897e13047a240939eea35cc25e8f4c803f0f148f2400d97ee003421a8707112204bc21a801f086e151c498875f124e246c720801f04821d7c049843511fa16742908e4f184a308c278881a886b151c498801f04821d7c2dd8887025e207c483800d086a24a448485050ba6501c4004435910e04bc00f881f120e09042dd850d0ba620343e28807104e200444a891f122610d448288bb1196036c93188b4886b148421b8435087e117c638888a9177007c21b8435011e128c33085dc916b003400f824111ce0f8444388fd17d6036c1fd85850c6e3f6c45d88d7078e521a44ac895110e04bc40f88490ff616ec48391fe914b48044244895a77e0032443c00d0a8e24c40df889090e70974302486f81b6498a097c12f003d19962e087230a4216742e988011f7a1fa439a87310aaa0e7c33248299f7a0772410c5a125a6418400a4707848224f41f285bd0d370f242d09062801b003447b469181b60fec31bc25d05820ada305c3c506be102a302c3fb2305144e2de85130bfb17cc961449b8b9a2faa00fc01f17ed08a62e3873c803f090400f893d0482174400688fd030b1d3c9bd40598d3a473a00fc5471262003447b81c110dd00561e48228801b126c00a8059030a003416683d30a8e007c1f8841f0d3610dc21a89030e2a127407484a2803f0034166860b0bfa02f4805882121961a3413f91310c6e0a3a00ac00d059a0f4c00f8015061a43548dc81668937003421dc3d3059a471221cc0cb1af906162a389310a1a061421d8547126216ec1f8800d059a0f4c20f94810bb20e244008c191f7a0774463418587e2003416683d3083e182c2fe900b030a10e221dc241127910e634683f1001a0b341e9841f0bfa02f441090cb051e09fc31b442386ce411a11dc5bd2585083e1f58706830b0fc405e917d219616140c24053817a0a2a006c0530a8e00341078c111261083e11d85010a8e24c4107842308710e461c891c88847168430585fd0d1e22d45f7928128fe243c051842288730034448420f848210e4107891a8873014c437420f8a8e24c40068887047614042dd85d510061dcc4008fbd112239bc1c883cf239222ea0f7c3cf1cdd006e16188dc801b402c21c820f0c1617f4347843b00a608ec00f8015001a006c07982cf058e03c40f788a51e42432c732837f0289083e2a3823b0a3a0f548dc84390876014c11d86050bfa10dc00f8015001a10d424d84a301de024486581ef041e05141bf87b91149126e30585fd0d1e181400a800d0cde126c98b820f114a399438a8f0e887708ec2d887cb01de03c4805843508761a442a192890e2620a241ecd05042e0894762465f8cbe382a3dcc83d17f2085467f460f9ab6381c1368e5486cb0fac3dc40938b7a16e4494405380a6024c1b2405390e6014c20e8015003e003400d82c71e4208ec07985fd03de182c302868f114a33a47328bff0ce1014e1208873047603ac931823b10e603cc0788015003e003400d82c71e421aec1c580eb0bfa07bc302860f00a64b84381871880a723f430585fd0c1e1a3c371842300b210e46c68fa11d9235ec73280531a951aee1e886ba90e708ec1b285170872182c2fe868f048223f449e869d1e191a4611d85470a3908ee21b843506ca08ec120869106ca30245f08873086e10d4076849e90e7151c498900b11fa21cc0de850d112a1a7477a487391fa21cc34e850d1de930661f888fd0c0a036c15b90d5056a0ec48ae841e982322440de886e9813151c498850d0d222f8447e84371c7e39242798d7f01c638825f0c43517c21382600c3d521251a4630585fd0d22300421c8f74980b1a2c89a4c039a6e085c75d4c018a8e14344984bff8a2e10e25fec02518652fe674b82191da52fde2a3893097e7036c0dc4bf186c651ca5f7c77310063eaa5f6c3e920ad19ee0de867b24e92f8e6938be31a592fae06d907897cb12f425d8d5897c711dc6a34be18c1617f43474439916a1a2c4874423887210d42114bdf859a0f4c8d14bdb9c72355c7234a57a91a176a525cf491ebe11dc7bf47d38d161f4a47ec60b0c0a0904354407b857e01ea46ec3d5083d090612083ff0b9e23743058605003e005447786ad25ea1bdc98c48ef81b6443a46ec059221e240c3058605086e10d404780db09461ab42acc55920cd221e2d0859d110d227e23f8d22911710dc21a84ab087e31cc3d0487f9002174a434c45f09e91f663ec85d290bf418420548519cfa200a426c3ff057120e610b8e8886730fe42e781b5257a0ce4213482b87ee055c8a248178dc24ba2097c12f102d1d7e21b843b0ebd1866887861920cd1e263c48f1b1a35208600f800d07b62082156c2e70559208605e943b028a069a264c5070991207e30585fd087210d42d980bf09ca45f4347481da80e1dc240bc4350876507a407c3ff24b5)))) (q (q (q (ReplayFast.packedGroup 6 0xbcc44b8e13042e3372178c1cf039a36446c98d9f0bc62274429889710ea0bb417893c51b2e1dcc1bc8c1f0f7a4ed444c489d839a36446cf889d069e0bb45f0c19110b122766cf81cd1b22365c1c6838906ee2164427885d10b60bc49e193c485ff22745fe871705fe05143ff838910f72f840e081bd10f52f8644481bb11d922765fe8d9885ff051445082ff10e91c5e0e6889d0e2e332a44ec1cf1b511c5e10b8da48bc7364410b8cc28ac704744274145982e21ac60b8c1117c217fc3088c4d0dc6002c00e8145185a1164616874d0802181c2ff81cf0016004c0e685e90bc60e2433880950e2e31442b18e8b1139178e30385ff084e1c7c2f187ff8ffe34640bb8cca8fff1ffc0ba8dba98a331440b781751b1d3146665816b19a131366088c478b924652622c17b02de37aa620c4570a8930b628d909497c3007460b800b18222f841ea813f0b9246546164be1982207440e98c410b162f82620cc110e9a4b6a61fc28d25560a2a608cc1111e5220e08b8882984f073c009801d03a64e740b34c119822305c005801d10d6234c613813f111a045c61f85a9240a24e49f7869d1b3930fe608801d182e002c09f8c2c986f16ac28c908a984f16b49028c26985b234c60b886b122e046c6cc4c11985a30dc47988d30b5a48141af83c512720f946084c3d9f6241d261bcc2d186723cc0dd888c98631f1483a4c2d982e21aa613c8d327d624e23d9c7b319aa385410b8e04984318342ff80c707b61a341464c17982e306260fc38d0716226a44ec89b113a1d340394c198c0e17fc0e781cd11e61d341c590952312146c9dd88a30ce233a260bc1cf0016007446983c5236e463447188c306a20f8460885a90b5a245c0a3888d023a36a40fb88a311970e344654c11a40a47e449c4c0f8c0e17fc0e781cd0f7239a474b8671042e023c6834c0d905241d2605c38d011a3a9a604c5a92409301e3a3884c97ff181c009903897fb046408d887897f32fe45fe8dc7090637025fec47908fa370a5fcccc7198a11d46644bf7909247225fac3ab22a92fbe1e681bb27c92fa63dd907497c30fc41e042b3801600740e981cd06220c3c3708140805b00b41594b0b9c4e28de1368dfc907320e4708493d85aa4fd2498c5072381022604481e1049924a60ff9046856f0adc2ca82b09213205c81990f6801f003c0028908924f172453b491f87c650e248dc45f09f9244e3fd85d2921f0fec06d81b0809f1d1c02749098b921b3c06b81b292070f542d6916b120606aa483c1b726f2184a482c5b91115006e1c4801a89d714b40af856889d31c8c27484eb0ed6210c39849038bda231c17e48fd84ba0ac47f78241051523de22f85568e83171c3a583f30e811b2e1e486cb002920a641487ba91cf10fc26148d78b92429400681b4919702340c8428787ca4b02027c5ad243d00a60148217009e4a7c875427b84f60a1c1e0464f8c9e19c4386824c8f93171c357402b8056120c02787c8918f026401e800c917706dc45ac3ad035922561e8921c840f18041b682dd0c0617dc10348918dee4b52445c59d0bad221e39483ff1fc90bfe0de82fe905b14842dc855682b7171487a415182a2056c21b464b8cf2026c25a400d801a192a018c00d00612066006927e8f9b0034a374781801a515a3bfc00d26611df6006942e8ec30034983472d801a5112395c00d1d791c1e00693208da7003436946f1801a4ea2367c00d21e51a9600686a481bb003406e46b1801a1df2329c00d2621191600693468c27003496b4595801a4a2a103c00d040d0ef600686f0868f00349394321801a407a161c00d2041069600681a4849300348f0423d801a409a118c00d21110656006908080ef00343094021801a008202fc3e30f361f04204405180761152016c2c30e9d009e013805f005a014403b802507660ef46198c6b0c3a088c0ca8c85215e2064818906f181a3f341888ca5068e451c524802917d208c462c402780be00b4028807718f640a40128c3318d6088c30e872b190a191485782e9068e20648089031004e41fc83985310dc618bc3458c9c832b40a4016405f805a014402f8051005a40a43308c85234a08f435a81951945017e8149034805b014433080771952009402f824904a6194c3838c4118d60c845f48025077e165c1d985910b160ef42ca84851866329463d86351f9a00b4408830f181a32741498bf505d609b451b4321804a19841298be9004a0ef41d986cf0622017c23f8c33190a00a41a3914706421dfc2b186b10f9a305a329c0510cc201dc012824904a629c402fc0250ca6017c6184653804a088c10e8c2c8ca31f14177c3512769092662c85910772136a02fc223043230f2028c0771952326c62c805104921c3c02f876105dd0d1e63582ed1949017e64d8ca918b20144124870900ee1c3c02f83bd004a0ecc1888bfd06430ef41dc834518d631041908ca680bf00941de83b3062209241df85970772162c32980ed00be44243388293068e18ac2a684e505de3274260cb470d162a7a028c05117d10c8610a832080a300946198c9b18b232a403b882d04261304387802918d632946428c27228e01440bd87808983326c62c8ca900ee20b4336872b0ca21cb4260482d804a30cc41685910772088410b8c3d054e06da416c70f004a0ef41d9831118d632941768a50903f) (ReplayFast.packedGroup 6 0x173c9f948cfa34251720f4c62703d122f61c2940c8ca70efc32942b987e61d2415c4283850608f488748af87c615bc2b984fb242e1f8c1ca92ec915b43dc896881690bf217c2eb487b887a1ff243bc3d310cd014e1ed805290e31a8472c48678c1a17fc0e881cd187d2196605826a8c4b189401548619c4a09ae135887b10b90bfe17f802c8c331834303861890af0d4496c485587924c7a427c77310064b7a417c69f0a22442a3d9c5a11f591b5609f874e896f18342ff80c70d1912460e781cd05671ecc38a864682b724b409fc15b092204fc446840118220acc1d686d503760f244178747096d20be15c84b68dab1244435415b89222234417884f069e22341e4840118220db447183e1080e10046088491027e22343de87730daa16a437091a702b62ffc845484f827e22341e486f5096e1244446882f837621aa36ac917271a21aa25bcfb5127112462008c11070a04fc2e28607039a496c0ac926128ee063c25b87050ad615a42c38491211512de07485e8827f04fc3068607096d1ace3509216863b0da4494413f8802304409f834f063a0acc1eb8939124621ac45885c118660d6447186d50dca0f949d28734863b04fc4468939124617043038611236e1c0c47186e9236e238c1ab88a312720f240c9860d0c0e073c8c68c0b11861aac165869f11620d9418e8eca827f1004608860d0c0e184409f8385124624e48db918d0e06238c46186ab0dd21a7c79d413f8802304444686070c2220bc381836d027e100460882b307ae22c4446840118221acc15983d70016006461b80c91aa51ace0568c37121504fe2008c1105660f5c3068607001600640dd813f10e230dc8c686b310c2032442b86a3015a35aa417c401182222341e48013003a1b540b3884f037620bc438885b10ca0fec8cb8c3d10ad213e2008c11003a004c36a816711c6248c49c886b0dd23792417c5c903691b560e7836d184e0d222f7d291081d158e0a590c6864b30443a741d9839e074c1bc92ba827f21540dd8876805f302c456802d03b230441358e2d03b204fc01688ad182209ac0178e2a827f1c3c38893e0805f22b40168c1104d60074005813f1b2a158c29881cd1bfa084c17985ef005d09ae43d884f037e219a0ecc8ad07064f8430685ff05661a3c1e183ad05d2084c0e7800b003a0734782870f0e120c548238141115e14c445e8ed71daa10246248e691d2e312c76c86230f761b0c36a882f0eae0764471826b064922f6471835910d522de58588b71ab122b60058013003222b41c193e10f021c3c78248b7946e3542457c3e107c6220c45e48ad805a304471188a990d60704496489d839e074c1fc93d4912f0f24876938c9113052c2ab4883839e07441fd888890f316f439b48758e46096c34f92c690c71ca41ff8ff08ac721d42b1886284db368c6a7826d1b6921d65fe8883119d214e1f19062805b0fc4016442590860772016c02d076610944298389005a1c5438b88a290a700b41d9841e8e2f073c0e68c5b185e086461d4533912e22c224cc37f083d106628d8696805b073c0e68875005a3fc41e883d50832227424c87130712051429988528933073c0e68389028a214c24c85338a66389224cc01300160e2404a88790e2e12646ca886b11a615245fe8882913b00b47f88419237521e6005801d031204fa016c8b110ea107c1ea83d1005a109c0e681cf0f72084c30385ff00160074338874d011e04fc43588d3111a21e449648978d16242a016c3c307a20f54016842690f3045c0de8d94805b234c45193e1111a064c0e781d30e9a1d24384892d12724f542de88e305aa0d9401688c290eb22744548875084d116622c8cea90eb0f541e883891159214e00e800b027e21d444b88531142045c43c8d94915b22bc8dd81cf039a22b49c48852915f002c00e91bb027e36e2456ce2d02ea344a454c425113b07440e983c108320f541e881cf03a6073444e87b90c8e1d243848345115e063c0a588d1115222ac45b835305aa423c97088ac91a3073446988e303ae0d4c73448af8016007409f87ff10d50bc6005801d028e0bc40c887ff10c5227620c8ea71145226673a8ea1042e3442444c0db056121e643a81bd10a51c5e0a291bb0a671c5c29988788e2f222400e800b027e073438b488990ee22bc0de88548e2f1c5c4508867111221660eb81171b451c5e42c81bd0e2e21d242cc8530e2f075c0e68e788a6723440de885888df1c241a2445984363972222ce691a0e085c74b42ff83a2074c1e983c085e3051417f82f10a66111442c887911a206fc3b288cc888b226443584450e2e0e3443a81bf183d11161bc86070026238416a8445031a052c0ac892108de406c1bc88e10bfe002c22c84a50a2e116a237c34f0e2a1c3495e908f1269116624f84a30a02198438a870d257a24d43748ffa888b181c2ff800b0026116447f818d02b211bc6e28445199522660c8886a8a670bfc2b185330321178e1a882d5211d14ce17f856305e205141c6838b113214cc43c88d1037e2332299c1cf039a14cc74587151d1914ce1798d3f042e3afa178c2ff05e2178c299838d0ac7158c42c453385fe0bc42f185ff039e002c0e682530cde116444e8be11c6e14cc7174be185d62f8244ece090a6638022f1c899039a380c0e785e31c2e085c6724899912e047443a45e3839e)) (q (ReplayFast.packedGroup 6 0x2c309414580160ef203bc00b068d00be0058320805b002c16140218016092200ec00b04790066005807680270084005c00b09221c540c4400b8016074c0c4836d0289002e146801d005e1c5c0c483270922183430381cf039a389400583250d5a4df2005c1d303120c9c016800b03a2004c00c826b07ee1cb20e9c01d005e0624109802d064e0e3c0e983d710cd074e10c802f03a631240e7801d114e22ac0fb86a11d3d0866248818903a61c2c13492f5002600b401782130016073424881890e2a073c00e8cf9012a0c9c30685ff0d1e1d3c10c85c90a3617942d58532843300bc00e81cf039a3c1c73882191d39074e0e9828d803a220a0e9c013005a00bc109800b003a12440c483270e2a1c5c1c7860d0c0e073c0e881cd00321aac3a3873b0e5a21820c4c189005a00740e781d305660d1414682f1096d0ace016828d07e20fdc25b428d803a3b420c4c01d039e00bc0e687b90e121242016c491005e00740e781d3039a06243dc828d075a11bc01782b3005a0d5c47142b3803a00bc0c48213181d0a36248802d189a1004613402d803a18342ff82ff05da00b415992ab05190bb61d9801d039e00bc0e681890f72124410986070bfe23343879293005e00740e781cd088a2264176845887670bfc00e81cf005e07340c487b90922074c40f42ff875a00741d982ff11e506261c28189064f1244017801d08261c5438b418989221c5427788cd09221c440c4802f003a073c0e68cf909b6061c30c82f30e160de472e8de71cee0c9c46c4619805e00740e781cd1cea3a8410c8f088827124400e841305fd0626248802f003a073c0e681890c3113be248802f003a073c0e684ef0c331c5467c44ef830e0514277460f834e06a41d685978b0a06d2277c4010922431c3a744e38336357a26dc02f003a073c0e68da31b4e08646d944b7805e216c46c835b10b9124600e8f04882b0f14a3a413f8dea4bd2017c415114600bc09f4415882a04fa214c3eb1f8d105620a88f2805f0074610802e8837145c07e4415803a3084016413f827e0074711413f803a04fc178c877005904fe47988a3003a100409f8864856700740e881cd21a600b20add24d02b63b0c10b8d4482b7089410c8d00825b0f6490c401d8c1a181c2ff81cf039a007416382cf059a1ab4096815b056620f4619868f0ce230d429986b70a2e300c74442b3803a0b3c451415b825a1834303801d058e1ab416685ff01e6039c347815b1f0a3e842778d8c82b700741f880f302b60074166853301da17fc306868f09c6163c26d415b803a039c214412d803a0b34167841d0836105461788a302b603cc0768ff10bfe183434781cf0b2e04b45f0415b8bfe18343478607039e074c0e6849119d239947f886710e1e14cc2cb83112016145c97e82f0825b138c299401d803a23ca03cc2b30cbd007600e8079025a183430385ff039a24b40ad949b231a12dc88788c30d1e22c407186a10c1d04b600e886307860ffc09680790e521834303800b03a2004c00c886b0b76143430c90650b42223439690c711de234c0a586ad112220ea30cc3e311860b149648bf1114504b603c801d221e04b407382cb0922228a0ecd291081901e603c8c4d00f200743068607039e07340ec888d221e431c477812d037e039c0ab86ad059622845dc937f25ea359c67441d980f2007425b812d8c1a181c30c88ef0d5a0b4497a8709187d01e600e88a9027e05141ec8862803b01e443588f312724efc42587c527de01e40ec869d025a12dc1f2860d0bfe002c00e81c1125a05142d6868f289246841ec8fd908124864076817b0a6635220ecc9390d3a4fbc727412d92721a7403c88f3027e09ac9f78e590daa23ca03cc079183223b403c89390d3a4fbc0e785d10a1a31240ec88bf11b2077442388270d82198461f889b03ee1d3c766407980f224e444683c9025a18460df8fb4825b31344964079896e31349f78c4905a202341c6874f00f207643038611031e1c640ac870280f317fc3088191025a01e241dc2d1096f12dc41d4c4d828a48d409f4c3f811a30fa625c3d7224d31260e781d101b64baa621c25b24652f965f28d54907707440e680bd107530fe1c6945483f72f6c5f281fa987733dc7568e83042e348261ac1cf039a3b2474982171a9530ce0e781cd1d9a3a5410b8d4c907b20f46828e67043e3a4242dc35706c6216a617c58b1fe123fe3e187fb0bb5224647992f50dca23fc44888e2984f218c3a74c1f8fa2209435f4be197c2310c10a8c6c8923073c0e684910cbd20ee1ed8292888b073c0e684448e7b05cc66e46d38da616c41618fbe868320ec1a0420ba3a2082c39e433f83ce1dfa19dc33f06760f0229ec53d0369305e818906e80af1c6402b871e916b06cc0d8858511693046004800502cd302e01c913c94a71934950495f94a6272c53f8a7b12be2ffe93a900d17f909ee012827a97fb06f496548878b9e221a00dc3ef003506762d2819c85571204155489d86aa4f5a448c6f7113913ae2e684ea884706ec9c643ed87da108a3c5c36d0f15194e1db86528c971d1c44844d189a2192a5f0c02518692c2e1f38fd6946f4de4985493587364f2a494c65d2605248e39192c692430f2c8cd49179cbe51a23e6c3d90f99242e1f3943691ff0f1493d48e1878a49f217bc02505ed19161b6864491a3) (ReplayFast.packedGroup 6 0x6c445d81550912074a347c0d70d1d1a96931832f0d1f034c00945ff8f8a4e8a246c1d3218d016e02d886c872f0cbc1fb85b1036206dc0ae858f025212dc245432f81ae495a02dc05b111d05ae21984310bae17fc4008399072e1e8202dc7ef091a05ac0a6805b11ea052c217832f11be431c1fb891d03620f940658814865f16e40e0868f0c0e167c0a586a503620cbc48646a5829a0fdc472468fa3422352303c3c506be17fe219843110be0e7c1d0881a8bab0eec050405b82960f540a683f121aa06d402d858500621f2c46f856d81c646e202dc06700b610bc2b6816f1c8115b62178d2a891b1fbc447842f086616e42ab8759100a12340e088f50b7247fc2cf88188a630cbc887448d8fde16e421784330aae1d64402850d0bb5122e01690d08913163c25b432f81ae1a3a178c3d507e20bc20b5c139125e0cbc216816b18f20cbc0b585310a9e10bc2448c830ada2f9c3038c2289130cbc0b5839f09121704217848d0baa122c2ff8c988c0f16742168433085e05bc0ba86cf105917fe2ce842d08661ae48e7873702ea1aac42145d5885e320a246cc83091a2f9a0b5c59d0b821c8c216843308621bc436a87e50a6a05ac40d456d80c251f42b644898b3a0cbc2e08723085a10cc2ea84890de21b543f287ea891310b463c8c93085e17fc2448c828bff1754197859d0b82153c2168433085e320c873816b22d230522eac32f0b3a17042ea880118461bc22cbc3f10b2e4412197c32f027210b421784310c0e17fc44989370b7207042ce88f920164a541ea89111172466428288c90d161a8435242778d7609da303c6070fdf04e44974607865e10b4219842f0b7207042ce8607112623e480589110a0a174c40088030fd21f9c2ab87eb82d614d2303c59d038216e42168433085e431c0a5882d0fd61d643f388050a6a174c08887ef0e92181a3f7c74910f9181e28287f311d117fe8338699257a1b94219842f086216fc2aa87ef0eb64bc427f456388e2390a197c139086610bc497893b0b72222c40087e90ac6155a17fc1f7065d04e617f89250bfe181c09c842f08620bf442e85ec8bff181c3a685fe90bb052c065925e8de310cc21887230b821e8209cc85d02721bc447c8c0911d5217662389188de3181c378874d0b920bb48c588848de3181c0c9872305fe311c48a85c10bda052c37886d490b70b347dc4819a016243217fc5c505fe16b42f3874d0c0f04e447a42ff82720bfc3038c0711f1181e17f82b912750bfe2e287d71032181c0c9839f05fe2202303c69d0b861c8c217843109b6181c3ed83df1fda13fa40cc88f0b4e24323ebc5c523cd1b56219842f0da91f3e3e7893a8f9b443c8b188d08e57146485d468f81a600b43f94645805e004c228854482731cac09c85c70e8e29dc8c58644827304e439587cd0b5623ec34789108f9f2404347c50b0d1d1f3684581390a02146434789108f27009c2cc468f8b8610bc218868e8df311a423585f7000a115a322c42d085e3d547b5845508a6001489d456781ce063a27cc8310ace1be485e44c7a18e28dc98090588753248c3c642ff885e10c428385c30c8a472209cc3a90e5610b444789010b5a143c17f87cd0b4624648e388b30d16131c8fe80a3127606a41ff813905050bfe1d4888f0b5a172439589010a1e1f5c3c987cf1f7a0bfc459868b078e206445d80cb0f4a10bc21893bf09f224ec41dc699103f1d1c83348199166028c903918d11890bfe2d683db204602d40d580c305fe0ffc9df893a8f9b1cac480850f085a10c426184c50d16028c81188b2875346342d381930752206449d43a98f9a06ec2d38193086610bc2188507221e032c462886d07c61a8440784f9124a1f6c2df876b0752485a40cc3e50c0f1c8c21984310c0d1f363e683c91f6a24ea303c5c30c0d1f3640c88e507f2171c1e487cd231a0f8c462481987c20f242e383ff0f9b1cac21784311202143c8c681b7118a032c350840d265213e2395c5c90a2a146c84585c917d61b4c357851b0e56166c2d6893b0e4610cc21885c30d3a4efc421876b0326325c28388808f73023c0ac88310e16063a3c1c1bb112d1df63c190748237044408d92e311a91cee16e93628e5730b447a471787d61c1e28391aa8de3169448c46d589b61fac2ab46d38a36396a367c7eb0d571f9c29a46a58986423427a468fa77e191634e91b28c3316b42f245158b561452309c08f031918361a781908c0f1db45fb45ff8a0217a2152c1ff06ee0fd4a1282a5057514ce1f2872304b60f1c5fa44ef89de3d6423c8f6c89df121423f8f4289b710c4219876a89a70fd492044b78252445405041fb83f62f92248c11f025111be15e917088b3172410c81b483d319a40ef8fb703d246a413086db003111162698e5e886f0f1c204441382ae498c0c580d301ae00ba1decf650aa637ca1d9c0ed04c6028210ac2151a32085c73d4215842a086c677434781b60ad2193c69d1f410c961168c0a8017002c369428380160a0a190c00b118d003e005800e82a3002c0a842ff8016235a103c00b040d0bc6005890685db002c4814129801604a2161c00b086d0036005800c8063002c01842b380162062146c00b0f9909ae005877c8493002c395423d80161c1a10cc00b0de1074e00586ce83a3002c49441cf80161a9206ec00b01b9073600586448313))) (q (q (ReplayFast.packedGroup 6 0x213449c88a7176a2be2453c939109a511c93485bb25ba2eac40088a723ed2ee63508876976b083c5cc48d9817202c446c49258b9a4d340dc86991249213642681c112fa21345dc81c1176a2f6e93486d517b52f8603b81b497b726544c589bb06a20f146064bb9909a07045da9269027e443c34c80cb0daa25f44d589951316245c3f1c351078a30c43f14bb5909a29de0e08a59837e254a49dc3c720e905ae2e6852702d649dc06b80e5091521362e8884d12721d3a0b5c5b10b9a05ac05b88ba9273511c09f910f0d32032c5cb89378b7624be3ec8916909b511c4268bab1602226e2de85fc8dab173436a889b016e02bc34780770365226e2e686d5026e1b3c03b868f113524b60de8a149253008414849258196245a09bc3d9026e069a491c8010f2a221244dc1b7076e226c45d491da16e217a48cc03b08b5199e34f8666922b245435648399072336a48bc5bb238118be3178316922b098498d4911870e0952486c627278d241e2e5934c9207097c0504901807600dc2a248ed832244842514215842a23b4110821b1cc1085610a8ea491f742d466e48f98bee447a47ad17b051d1b7636e8c4091e7167c4d5442b8d8e10aa476c21519f918ce1488633051521ee009887b014123ae2cf8b1091d30f3450a475d85ea1d7440648e58a4e446a471c4530c6a245a46fc5270aca01ac86048d980ee431a46bc9ff2416285a22ec45d09f923562d0859d142113e60ac85cd09f1234e22684a291a32d0450d811d176923361e4856291930f142b1466b8b7624c224fc49f094a19ac22d48c78bee17ec2fc82e720e122ce37a85cb1165228686b88a10d5922ce05a88b30ac9231633e88c3813e12d245fd30f051522e61af840e916b1f0c3fd92de8e770db439d45398ba214e2459c5871f5d22c622d84a2869b0b741a648ab87ca182a189c7050e160c4a44fd3150d190be601282f8855734c4155889f1e7d22a61f288a787d63ba2061c16300ee08c405040b5816a030a451c35906be2cc2450c2e7262913be2778be28187030c03b489b8b120282446c1e1051d0bbe1e282ee90f702d4446454390f6150a44cc3b726f208c244bc1f70651224e145828f0c4e45e23e7c3eb0f9d22468f8823a8eaf0d4461e45f58eae17d2447c1f70b7a4b0c34f940e911b030c00948858d4242b2441c06901bd220635089308ca320341e286508cbb1974381487d94f6482c52c453d829e047c29e48778d161afa432c3cd0341131621f84c489c30f94432444b88961382301c3db2835016e30182e68007000c02d486da4162aa22c0c58122cd21ae36b84e48c1309d413e83c08c07180c30486ad25e91fde1f283e11701016e02d87f68beb016c2fa47f580b61fd2001c05b00051d4602d875089b3097c10c43ef87de0f4c12e84d920a507ee0fd8bda81330f6404c486786be51ca432c3e31639037e06f8fe102cd218e1e488618b76158a195c2d5065521763a486ba90a3168451642e59fde0a2c47e82e504f5206616e8cfa902b4894104806921a91ff60eb83531d051fbe351813a835702b492740998b5a45ac0d5803d07ee116404c90a48fd71d248dd47cf8d4614148d847b787ca3ecc96146ff84ba40048b88699019624c232dc3e5078e4d722b1c3e320c913fe286869d2215136e42892de88631e9c3ca83e103ee4d42217c44b24c90e8632d86fe8273032c930405b89b6016c1d0842e80b7016c09c88f5079210c420644db8f861fec218805b0f661fba217c43100b61fbc2d081930b76136a09cc13907e6173c0da8431085e1d242b186ee88671b849d6443189fe04e63f7805b086610c449d85bb24e21f6c09c44ff8fde16ec02d81bf0b42064c219842f0862443c06587cf20ce4af434c86f309fe1d6c3db884d0dfe323a3e7c74911e91bfe80d847100ce43ea378c3f90dfe1d12190c3f10b9a0c8418646ab843206c2310c6e50ddd181e06e81b689b7136c2868d16885b0ffc14143b9871a3e9a0b5c5cd0a4e16c40d981b7117601dc1dc90e88277096c214411b87b6470a02dc05b0236249209cc69d0d55046e08d87ef027210bc1869269019623941f4881482371bc409c87ef0b7a223c47a886d0382046c486859f0c0e05ac46a834f06b21cec472411b83820f942de872f0236246421681110276188446a442d8b6649bc3e7411b8b66070408d842c8c430d7c30587bb0f7e3ef43b7862102fe1b940a593e6888f0bac718442d885a10cc2ce844711151bc6447805b124a183e0ac925b24c20ed41d686f10c1e06ac05b8587021e1a3a378c12b023e1a3a190c321036912261ff870126c104e6447805b027224ea13bc74904ed04e649286f50de2243409c892f25ea14c488786991232032c2dd859d09111bc609c892f0b3e4bd48878699019616ec24446d58a5a057c09291028d5710bc218850d09e91226217843109fe14343ec405b911e016c2448411882249241d783ad016e02bc8d7868f03a606c2244c05b091204e4355943f125d1aae09c842d086610bc35581110256047c49789190d1e1a9429a910f11ca1f9449d87e90dd250f2367c68f11691aae48c8139125e10b448686cf014602dc05781d3121e431c46286ab12751b3e21784310352069c3078585075a052c0db80cb0a0a497a355c7fd233e0772244c05b018b16cc05f87f3018a047c0d683ad0d1e) (ReplayFast.packedGroup 6 0x2f48be82cd2196161446e9379207e06d240dc5bd0b3e14441f780150456154428885bd0b3e174c4008fbd04762c6a2a8c2c701b631aa15fc3d5181508ae115886d057e2eaa21cd13f01bd0afe15f81bd14690afe51a82bf0b3e16e42eb88050ede200c3b9801508720b1c06d890f00f6052c60893011862032444a80f5069e500a21cc5b909b6064c3578b2315ba0b3425585110b3e16e42eb88010f4a1a84615893109ea206c06584390aa2435484b8e50857f28d42cf85b90bae200c3b984db235a2f6c14b82be97b72f6c3578c698d42393a436c86d0455220e8f8919690db16e42cf84cb8a220fbe2e9880110063ef43d2839f8e4612ac34e8ff7239213d42a8839f0ed508ae2cf801504562e9451783f1037a16ec96f87d310062b5c3b983d3059a46b420f837f16a108ae2cf80150b7a08ac5098511037a136c2ec820f156e200c57e82c10ee60fec06d8beb121e09748d685910562220c59b422b802a08ac0de8a2c845716f41f792df1002200c7de877310b601ec43692812416281a03dc0db058e0fc41e9825d20a6132c03d8c6f1ffe3ff42ca822b2395216e9058c6887df16f42cf8511041e28b496f88030ee6167c26d91ad10b60b1c5f5890f1f7216441f78a9a90b72b8442d8a8a857f167c26d91ad16ae2c8c15f8adc98eb06cc639c18301e931ae1fb81b7036216146354c718a0a1ba43324c6f81b6454c4874c6da32e07744ef4c6b865e0e5c0ae81291fb203d401b81a898d307745774c678382418a5bbc3e507c22dda62dc35f18b53196a4b927498bf46b45994c5b86b22c9a62bc3c70792274a139c68b04e5314e2cf81c109fd00562e68beb0029265e2dd92df170a20341f0835925e50e763b9899684e70f1ca1c839d04e5194632892de989b075c7384c4987ca4e8a029c25d00a518de7f48a5c85cb0fd41ed825d017a0b04172863698830ddc16281ff187f02449e74c3d84ca1aa2093c3d5284e049c0944c35a35a4a0454f4c31a35a4a045504aa5900624e215fc367057d117607c80fb006a032200ac0150572117251dc5110b7612ac359492fa916174a333c3e724411176497866708ba2c42333c92f1799117649789ab0cce06f400a830d07e217340da815f0d1e032c934937907d616f44978a2102521a8c8658737006e010c02288470f361d6c618845d059e0a7c8568aa503ee28ea22ec3f10ba2447446e80fd0e2a1172618c3d50ba20b3444980fd08bb140428e845d094524be6188b23002a0c3406585110b7a167c34e892e9867467c9354c31802a0c34065859f0b7630be28286a1125d309e06587ce8e6316f42f9873098474a0456e4273a50202b41394c2186b605fa17fc35b05fd30661f58723285530561e98c0b859a46e2333cc0b002a199c60a801505721abc28686a1061a39240758e288ccf302c33388eb0a1a1a745f68c188ccf16f400a83eb0d461cdc423875b0cce15cc18680cb0a1a13ea60cd26915d5305615c8b12981714146054c0fa91e2c8a606d09b034d2fd6400869917e9302e00a830d1c4603ac7224c038b76213a5fac7a50cd52f6e548885b15cd19ee4be867b15c92ee632c932696171a2c4b6437b859e0dea4cbca0b25022aba49cc5bb25bd23ee2838bb890f708c443d443186ae10c20f4c38303d1189610b8624860f1ffc47d42f9860e0be222cc3f708b11cf60b8873c9157070445548e9878a23a2237c25d08dd0c761fa831c857f0afc842420787ea081a14dc3c7053524961ff8b0a89d3170c2744821837e208203ac16900e9245e0658428922b0f8c1f08aea91ff16841e4885e919b0d6449c48c78a0a14245c348c1932e06f450640158a1a0052459c5051331110e2d0859f13c511062218441000520be2cf882e914f097c13084b4909b0b2c1b481df208e080c48a41fb8b3e16744d44113a50246b454a4015914e213400a8113162207ec564865b179907ee2dd81150bb220047de81dd17990456a27943b287d044e00a8b11002a229c42681130b760f8c2e68ac9078e2fc483287bb0dea04fc2b9943f0f4a1a6429391e909e9044e1ff8015114e213408983db0daa431c09f926902be228432b88b2822716eca2788cd14410056453884d002a044c08a81fb12fa167c2dd92dd101a1f14591828307ca182c39d8ae483f72f6c1f186d503f50456089884d114e04544be859f0b764b74400880d0f4a1f144928283951e2bcc1e39356822b044c42688a70506167c2dd811525ba0f1c400880d0f4a1f1449288619f4a2ab2141c59f0b764b7440687c517e225b2089c84d114e005436a92690226520c141897d11fe182c57242838daa2f6c0fdc59f0b7620bc96e880d0f8a182c5ab4113a2fa162c1ed80bd034e49a436a83ff218e443c141813f02be010c02288c7114223d430080eb0d1a07ea00ac11310c225f44f5859f0b764b7440687c510061dcc8d68b2315ca00541ac873b15e5218643083e30b3e16ec41792dd101a1f1451a860b0792102c1ac8b570e762e12430c59f105e26ea08ac59f10c1044e2cf85bb09564b744008803101a1e943b987c5124a04fc34c84f5122e01545fa897d13d63ea4a3681150226029c068876711821d425fac59f17ea23345fbcfa514112fd62cf88cd12a52fc61f193a297cf4efc58c4be59f4a282a5f1d3bf13d92ed69df897e92730f249da48a7a88e)) (q (ReplayFast.packedGroup 6 0x175c40687c507fe06749728bf713921bdc42692f4833b167c2dc81c10bae20343e288030fce1dcc40083c9033a3ea4088851125ca158c52280df162d097e2cf85b90382175c400880d0f8a200c3b987a502261444972825f057e0af44e442bfa35a294406d846e84bf097c4f588c913f5097e1e485630cf5044e40687c50226282417789fa822720343e288030ee60f248d69357165d037e370869480ff070439483ff0226097416080db21f60ac403480df154a07042cf877300fd044e28281c10b3e2c6c4318a2c80a7005400d8053022624b45d185b9221e032c2e783ff26f2431c2cf80d30a1a174c40087a50cd61a6497a906726fe1c1437b8c1116c610b43c087ff167603a41aa8f268227044c00d85b9218e052c88780cb0b9e167c28285d310021d2437790670dca1a649c84113803600540de82771459014e029801b002a044c12f8ba3057e0f642cf8ba30b72175c40087a50b9e0ffc88793790956141406580d309f608f434c81a725ea419c05b877f06250afe2cf85b90bae200c3b98abb2502285212fc25f0227014c00d801502260afc5d1859f0b72175c403882711de2aec47d8b00857f0f5400d8693057e0f541f985110e9246d48c390171cae392c39f94290d1603cc32f8a40857f1d248cc411380a60054089801b04631d2472941138b3e2e8c2dc85d710061dcc0898a1480a7014c11882e5002a006c15f8e0d07ae02f421681a685cb014c118801b002a0afc00d859f002a073488780cb0a1a1bdc97a8699126d0afe0de859f142623bc88785b913c2032c6174275817a431c8878c11003a069a116c3e70731014e116805304be0f5c00d859f002a2e8c2dc85d7100a1dbc5b1814d218e4c0460882bf05820b2c8868a6906b606040bf806f02220b9417b8275097d0bde2e783ff0e524de43b042e587fe0bdc17292bd1ace20f2172c7151d150afe1ff8729057e097406d8438857f0f5c88682e503be0e0c15f42e5a21a167c5d185b90bae200440287a50ede0b945b18a6906b606047688f050e2a5212172c14b029a43ec57480cb11010afe9a7824c84bf217400d4053845a006c00a823100a6073605e83db218e50ec6088c0c80a7167c02985b90bae200c3b981cc84630d2c00d40538b3e300c029422d80361bdc97a86990036167c286910f019624da0e6cb3b24ea28520cec1930a4239bc0ce8119057d01fe51691ad169d014e50991ad166d006e0e68543003607042cf801500fe014c11682310b72175c40088050fd21dbc12f83fb0382036c0d881b72342052c9808585051a4b8c02e8069022205fc1a7836306b2297c5be82c5105a117c9e78b7084bf16e40e085d7101a1f14a4182e506b2097a172caaf17e22bd212fc5b90382217c1e38adc84632e0456b8359078e097c2dd8230845b08b40e0899684bf07043fb840b0f861fec5f585b725bd08b61e383c51541014e2cf805307b6070405e8bd70b72175c402880d0ede1f14706917d034e161408881250d1e1b3c63a814b059605fc7d2836314bd014e02988a304bd014e1ef948304ba0b0406d80bd18de0ac4029822d01e9097e0e0859f17ae16e442f83c516ad01fe0e685430036005412f807f0403036c5f5832f121e16142c7815d096e0a3203fc07f0382167c10085b90bae20343e281c116462fc456e42018382167c56b84e10b760f1c100425f802a006c2a181cd00fe07042cf8bd70b72175c40687c50382097c06d8c6b058a103c1b18a8084bf070412f88b915cd097e1f18bf10c162a82118c3c70382167c27082018a22419203fc07f035f02f41ed8e0d1f5e069c197858b024a08c4893407f85ca01fc2cf85b90382175c40687c503822d5c30583e3164501fe0e080bd0b761bfc1878b51035e2f44445880d0f8a1f2c05e82cb06d2077c7f484bf04be08f403f820123bd1bfe27082e581b60b92187c1c1116a182a0e6c543146a150c00d8015039a0c3c00d81c10b3e16e42eb88030ee6150c611430f838228bc3e98ad6839b07042cf81cd17ae16e42eb8801101a1e9c3e2830f0dfe27b4505825d07f6036c160835907c2053415893b503ea484a37fc3c918ce0f845c2430f8b7207042eb880d0f8a0c3c1e48be4861f070442941cd8dfe2f5c2cf85b9061e0734591430f85ba07042eb880d0f8a4b941f18a350bae200c3b983d707923ea442f8111069e0c3c0ef8a808f974b9453d46ff8f961bfc2cf85b90382175c40187730fea20343e285d101b611bc972895e8feb2b9c93a89ec8f9707042cf8b51145e300c8d646ff8382167c1f186ff0b72175c40687c50c164fb44fe46ff96a22fbc51742db85b61fd226cc4d92245150e629801a87df0e8c17a42bd857a1bfa152c2a50d32295a164c3f105920fba1ccc35b112d0afe29a8399253108ae37491ea803708ac00d8bab0b3e00541ea82bf10da2f5c2dc85110ba6200c3e8881b17d6243c8cc921d0b1a161460891050f96028c1bf87110a86426a1f7c38911b90afe15f855107de206e2dc859f0a22174c4038827164623ec56e43ef8b3e151c56b85110b7624bc43b401b803616f42cf80150a1a0fbc5d1401b8b7a167c28883ef002a08ac40d886d0a220f542de859f10b60b1c5f5890f243a16148828183207e01a400d837f2852174ca2d88011f7a21f242dc86d0a22151c42d8847104e21dc56a486d87e2) (q (ReplayFast.packedGroup 6 0x19549518c110bf2032422a809503d619c42ad8b0b0abe02b420289648abf35bc6bb8cbd0d9235722adc941129e24fc345894b087e198c7ab4405815a066c4b4845f1b950a463ac855a84c326ac13089a082c7429485390ff076e058c0af892884c31a544db81a1231a09844be87170d420f8c4dd84050522032c2034291a38e429485390ff076e058c0af8021277e141c8fe884b12a61a043e283c9052241d41658574880b172435089bb0abe032c85290a721fe0ed44d98995238e4d2c20288470d2e1d6c28d862f13491c5e1fb90a50196157e35083e3080e26ea202c14b0a9e4d2c3748c11108a212c83587ab0f8a1f1c2af8393080a423a2afd07513160d3c8f1857484c326dc8c68729221e431c1ff87470c96035c83392bd270a1bcc951810b0abe09841e083c312fa26544c583510e0f41d43dd87950f4e2492382c4ab0d3a1c1a37fc5bf24891ace9df89548d2b1a544db42e58c960b9234ac9ab134246344b6897d16160f8c12d8695246e26ea34ad18d12fa301c88789b30cf7032c2df84ab0a0e1aca335c795221e032c85646378c6e481a32fc9a1161648da262c5a30956140c2624637a53624ea317c5bf0956140c43446178b9a2f820f8c193232214840f8460ba2fa16145f545dd904e23ea2bbc9950dd226ca2bac95d06ae26522a8c3d925c604942a1c129035914ce9348970857b0f8c1a882d50ebe0af226cc35105aa14ca263c2c522e110e68ac8292886b40b485e9442861f1abca0c41a1936e0c3c0d0440f8e9a4a52203c4ab0e0d0c3e3a6830e87e712ac38b430fa52a26ac3498b0b1cad068618789b70c96171c4d089ab132a0ffc8c6897d214a06d4065814b0a0e1a8445781a10d262c2c71380eb1c8d06861f089ab238e254c1e4840d0f761ef43e084310ee6209c4ae81a10d7e0b2c0518681086a3884147851b20650e5e47a83bb0c5d0b963a39067180e16b4172430f93760c3c4db89a1238e40f44b6430f937626849aa895285cb173c1ff8729098d073608982e501be00540e682bf87b21ca41ff85cf033a431c9bc910f260230443bf872d047a0274833831325e90736115801b039a0c3ca27822b0036097c40687c5057e28844668b96857f006c1728b74846300545e3422b8226217406f41cd838206f4507411385ca037c00d80150b9e044c0e68beb0456070413b8b9684570b9406f801b002a09dc5e385b9172e316c85b8915123a102c2ba857711d61ef45a38b7528562b22089c01b0456513c06f82e500360c3c12f88030ee608c408982be861f005400d8bc685cb037c17281c100364e545cb4137a18e0cbc887815d025204dc34742e5861e0b9406f801b002a1bdc97a8699178e0624a1f825f100220343ca87c5172e173c5f5910f01961ec4588431d8dca24d2172c0df00360b940e081bd272a283a172c01b1442513c00a801b01be0c3c5e3825f101a1f141cb8b9725ca29d437b835b063a0b921ccc46308ca000a1cbd44f002a006c5e3825f10061dcc8d68b4686b71bdc97a863d0cb20b741fc87290abd0c3e9ca80df8036037c5e642f78b7a0fa4374814d0ae24b0206fc01b01be07045cb80df0036005417b830f178e2dd4286889d0dd219945a391a117850c3e0de85bd289e287c50182f9914a465a17bc0df003616f411581890aa250fc5888287914a4b0a115c1bd1441037e00a801b01be2f1ca1f944f23422d1c44e818916e9037e00d8015178e097c4008fbd232e037c5ba801b04be20343e288011f7a08ec5cb8b11050e4b9445586e514ea0c745a340df802a006c5e3825f10023ef48cb8b7501be006c00a8bc704be20047de823b0aa22c4206fc01500362f1c12f880d0f8a200c3b9822b14422e5c21191ad1f520f949d192e517862d1c0888ac901be29d2115c01500362f1c12f88011f7a465c5ba801b002a2f1c12f88030ee620047de8a21235a08ec5a38281162105368cb814d04550b965648bf116210b4e1318012857f317c50742bd878e0f8c20342a5a7222002141c3d1236909d622f8b5883fb05343748fe283130cbc1cb80d30312122c01683af016e04a410c91cc83031a3c63a406f87ae0fdc1b682dd23ba4ee41889315265a0be40a284d880a70024450401b80a6070403f80150036014c03781c104ea173c5f581c103020a0c5f888608303070418d86f725ea1a640fe8181151d07f62cf81c104be201c41388010f4a1e542dc92e50a2224c42ee84ab03f909d62e78beb15aa2fc458d406f802a006c029806f0382067488786f7019616ec96f8bf525e9097e2dc85d683fb033c27a845f07c641941ca86bf053a185c0fe419d87b609d20c0c5050d16295a03fc5bb116901be03780530382006c2cf801519da01fc51685b90bae20343e2935714121bdc97a86990b3e07042eb8ced101a1f149ab8a0910021e94282866b0ac64b9406589db13d6272434582a480ff01bc029801b002a01fc0e0859f17fa200c3b98ced101a1f149ab92810a0a060461a8aad151e18f40ff92e5148106060e085b90b3e158a03fc1c11272200c3b9928115a901be02981c100361ca42cf801500fe16e42eb88011006201440687a70ee61dbc3e2825f07ae067412e9365224e0b4c15e8a0925ca0d641f0814d065227240c081f5070601bc8ef42bd84ba0f24a3680a326ae4b941608636833b0f5c2cf85b90382) (ReplayFast.packedGroup 6 0x186c25e802a80a7089c11290c700a60b34477869327fe443c53e805b22de0a9c732405b8446088499385f703d9014e113855f044a21dc86385cf07fe23ac160805b26b24c9c123855900a605940b082150dae4994529421587fe4bbc38490f9068a0ebc1494053844a016c2ac90c711d60b042e783ff26b24c9c53e8227042a09f402993c8848f0ffc394828504f2189c1e0868d067a19dc97a405b91d60b0453e8227218e016c0b08247212e20d497a4247a18e0894113800111d629f402d816102ca1bac2af83ff0e5233a436b8609067a4bd4888878909422eea02dc2c1044a431c1ff8729221a33a4304810b067a016a113c225218e0ffc3948227059a0b2c000816914fa0e3c9778337066a1c543048e8a844f089c2af8225218e245447582c5048e148a2afc0eb221d148e109937f069e225c95e871106ee4af45a993ff1f261cbc45a879f094a195c035901b0a9e40547c58af10a4632cc658855f163d225e9ff8471112d245686383ff0e52107420b910f257a419c04ec09d284123ae2e78beb05a1089e86383ff0e52228c349828504f20b341e08001066a05a41c7422581ce443a111c8eb044608741138d0084473b0c10d8d4484432454112822104463512112cd1d044a3cd248ace7f1d1e089c67948f59a3a3ca423e8f2291d73cd468e821f1d51239ea208d2e9173011422b4897894a1e7e45a8bba8dd7225c3cf8a6686ab1bac1aa8b388dc70d7c5a9463fa1ae433c37145238c7e1b0c2919286916b142c7ba48a7972a143c5c54081810e020400948a385961a4a450c5071729225e1b083631671019607b806519d11ce6082908283fb07f43f6873890fb384c67e81751b5121ee05c92f890ef038c88747f9982242c2375c35906be2cb221cce5f0871166645385988a471fe43754249810606420a9d26102a61a3a087c1d30b0e16140da81b3076a035c3478249021d07f62e081fc8007148c0014869811a267a431cfc30ccd21861bc8cfa90b742aca18412385c6048c8e6479f86be293a07cc3f7065e06c43cf80f8909b42cc89480f49037206c0bd817119a5206e68f816f1bd91f96065830c8f1f096c21480cb226a1f943c747ff8a0203da3fac08d1fa51f9628092468fbf3064421920a8fa70f3c91147cb879e1a2c05688812026481a355c3f70d551e7e0ae82c2863b1c8c7de87950f6a0c74399435586aa2d823bdc1bb28122332132c0db058a07fc2639425068e09948014603a15648342724403811e145c07b41eb88e21c6a0e5d2630196072c3dd81010806498c06581cb0f760de40ab860315c6007c0f58a428d4f142c48d46039f9e16dc93180cb04b649641bc815716aa007c53f81eb811a063a0e5cfbd0f2a180c1f188848203102483a83e5164102a628b844924c9029660d81cb183901364ec84010f3e3f3c0ab92630b6e1a9c35780cb0ef60f8c12d87b7032624cc3508c2b1c52378c8b382d101c6039c08082131ab6338c05280a9009a07aa3cfc9b90f3e17049a946f1a1ae1bc23cfc97b0f6e26e23bdca330f6e27a23b1c123005e0b0c86c46a7878e4f4234ac25b17e24a6c35346858a1e239a31bc3c70c6d180e9df8b208ab71ce43ef862e89f313e4930441381a60234203c1210315101625587230b4e064c08e85210dfe1dac3b887e50fb6463c27d84bd0a690dd60468375082500060008bca87b73f3c93185b7122d07e63448685015207e2000cba7080a0684000874527fe48da000c4050e5e1d3c0d0800103560f6c1f28a31163e0f2434f9489080e504c34a43db85961cbc9ee41aba2fa0f6c30180bd0b12069c08f80bd0d1e1b3c0aa887a80031014397874f03421a4c9ff855b1cae084c0468d4b000233b45188b1f15b202b40d5878f170616dc7e74001a7fe1a4c0cc81c30ef61d8c00084730a1e483a0d4c12b03511e060eb8e728ec31c8c290919d0e711d461f294108e5b0d5ca4443a981961c120d5c69f04b60ea434581aa8cf705640c745758d3e3c42202c1a10aea2ea42028a670cf623bc57f467b8d424bc4407932517422d842df81f70ea107e60fc8002880b15d40d0867b080a2ea233dcba911de2ae457f825b264a2d841f3880f221e19ec5d0457583421cb42ba475f88620d5c5f446c9870a0b2c04686c88ea30a7c3cf88808e5b1cb45ec474584ba0b04487886f07f6036c0a7815518de0084130472d91de101438bcb1f14fa0f8c88790c7264a032c0a58695170610c43dd9075003e0f245a992cf14611016477838d08090fe61fc93f6880b0b2c88790c7264a443406b80d3029e1012364c1e9237915d65ec88ef0ae91a565c1835714f901f603e80128aeb2c7c2ba81a115e22b6412d880f221e19ec5ea4575a64a06822afc3c520ea1ef456c942b1705156e1688f0e880b022400943f392120e140478fd0864f0fe4823914517721d12130c08d058a03d20f5c7512519072e1c682d0824304840988012839307240e587b48343068413089b713560bf4065918d03d506860d08261136e0c9c207918d05fa1a4c58582b912fe1abc28386a11f0203ac7864327857226b20d0c261136e103c0d08261136e1d348c6869313562c2c39786af064d07ae34e83f312f9068613089b7081e09844db81a105da0fc42e482fd0bda46349bc80d30e9a30b48c386bb135646540a191690d2626ec82e8741279a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x277c4f685b91105080e0a294830406112a20ec1cd12f90c660a980148493045418c8153083a0e1426983ff0b9e443c863937901a6074c090824889a704b44f3814513be10042e889ed0dd2143433289e50e9e087a20ec41d03b30ffc2e781d8883b054c0a294830839112e0df85a109fe2c7220ec6af037e10042e8874f1cb2151c101c5b90405087e13c83d7043d0c6608a8319025a27aa18cc11508960c640df87b310061dcc7d48b17023225f218cc5cf0dc2134c3c5863d0dee0db41fc81b902c2196419382c30d5a0c6433f841d0431134e0df87b3101a1f144be81bf119a2bca225c4d3089620044018fbd0ee62ed42118be689a7134c0df85a11f5a520c1e481bf0b4220044068fbd0f8a102c5da835909fe2bd2269c44b101a1f14370806f037e2c8c6248a8e89131684a4b444b837e1eca209c51725f90aae04280fc828b0fdc16e926306d6055c67d832f0825045608a8144840706fc34d41158b9e0ffc08a81d9a21e431c9bc80d30242074c0419458822b07641018015022a0afc0e680151356254c4d98511037e0f24155420383b20d6c063827112a628240e084331f4907660ec8015057e07341018952857f04dc15f4203837e26ac48f896c83b304b41f1827103b2254c51681c10b72080c2988ced12a61034219d0612591076613885cf0e521b5437a813f074e4c3467683e312a607040ec441d8d1e43621f7c51701ae1a3c161844a874f335c21988df069b410486641b982ba14aa0b2c3ff0372241c244870102ca0d341b48832870f06fc1e481d886ab06fc687433d87921842170c5110ba6177440342ab8b72158a138c3c9037e09c2137c1cd1375051613784010ba20b840df82ab021e0cf41c2814514161d3c35786a11e223cf4165835713950cf620085d10e9e0cf21a2ca1f14060c7c50e433d821e0f5c0a98145043e28b45048a27063f1ba4286866485570b840e089bb05560b8620082d98ba21d3c357887085af14b4347426f84de06fc16b810f146a0b5c0df810f13b60b642de8a21289e224216cc25b078e16f41f180c502a609e45168a27261a07743518845108e212442583db08521d643cd87fb0f8a282414e85d320ea0c7c276882c85af07044dd82ab837e0704153c5bd12a60f648d09219287e0a4e44889aa84f30e1440b90f71fa20234896426f84de09e4087cfdb243602dc057810e84f30a4c56e84010ba24db20a9c153026209e2149c26f19da0f8c32d8a3510aa04442d083850b7641942848721177d09e60a9815901060632137c27907b248640e6826f039a196c4dd427984f2276c32d8a3484fb07344a9427999da09c62d0824684df259c417896e848f16ec42942338dd2465c3f68210844f0d5c3a842238a221ba495f422193ba465c4e7414587ae0e141fb82dd10564cb498a8144843f0e1437088bd237e1c7c38c82e12265080e676930d20c507e67da897e839f20a449d403da16200f401b80f48397264c4dc86e91361062e48780db011a494c130814f0586147433788ed0e3505f60ff83f506ee1bdc67894252486134c9ea81cf01aa0364085866d0026021412a409d8e520ffc83392bd221e02748634151870e2444126866d283904be16a83e7280a139a08fc08d02ae062c08f812b0d4904060c8924b0e3d03361f8886f019a4712067c5af0c8903361d88c6e80b7054409182c280a70f54a1440199c36138c6d5400196a6014c00c82cf058e000480582cd27b2016c56c4093a166180a02dc3cb125628c458f8a7d17b2064c12d81d707d6170c0ee842906ca210c42380cd019e0b6416b87f10f3609c413781f92869014e00c82cf058e000416682250abe24548878a7d0e92419c419804d10b630ea026d07b0bee401a00ccba716a600041e2801906ba0d441af8a7d170626dc16582c515b24c9406281cb009900661e2800100320b0458f90750f763ef402983c505822c7c83a87bf0ede1ef43d187bb0f2a0f8c0638a31059629f4863814b0e2e443c4db80cb0d4206ec08b829f054205f410b83ee803300641e288ef025d006656c83c5163e0f8c83a87bb1f7a1e548e4888525e22f62000c09300020b3c53e400196a6024c00082c514f9000600c8001012629f416593df174e2c7c85b805b0201024e0498203059a2b62101cb5300322e9c1e2821300021bac097d48917b1024e00c82690d264ffc09782c701262d4c13493ff0d26075c7498203083a0d841a981a11706498c0ab85668127084c0f6909d27b2024a101ce93083a39fa097c26927fe1a4c10980010e9e05a43758f39071e04bc74981d716a504be109917322de44a46ef8f9d1a9605b410f8df9066e3b22049c21322de44a48b68f9b1a92087c763405b8f763ef4029c1dd17b100668638877044a157c1138053059e0b2c451800127fe016c119820302ca058400093ff040633c42ac85cf07fe4d6439492ef0dee19b4337870f1f2600648368bbb0cfa23d40978093031241441d3817b1a75024e0b481430a7e1b8c0498b94825f4ffc09786e3114d080e1aa8f2e80b7089402982cf0596228c16282270abe21dc863805b221a080c84b92f5221a1ca4356867f06760f740c4863f0e35085668e8e3502ea36f202dc00127fe084c2e782532156016c1aa816502c20fe488884a117760aac28188a106be2d1202dcd1d1e6a35a47948ea91e3a) (ReplayFast.packedGroup 6 0xdfc3a742fb89c6268a0ffc2fb0d6105860b081fe85a70b4c66f41ff86d2427a0b0c1ff098e05841b4815d04c6004c0f193b7097d0e9e06d83fb074340641a382b11ffe3ff432b865286b7036c1fd82c104ba0f5c43980c1206e23f215fc06b057d0d0e13190d8864f08f40d343238bf617dc38143158b42254a17cc383187d095e337825684f31cfc751421d87d6218c43c407d810601f20f7c59d179d0766060828e822b07344ce410f811e106a032d03d1511006e08a806500362b94087814502a607641f8938f1fe60b3413c930d163614342dc8b230ba620047de81ee83b3054c0a2810f13c22ba457e85a103b22c0c107c5b905f107be8cb8af2833f465c37488450eb20d0a00dc11500ca2b940cf801b10ba083a0cfcb0112fa0fc41e8837f083e0b34547812d10ba0fc41e8837f083e0b344f583cf037a16841bd949703de51fc0cf8b17014604443708315225a4e7c3408c0e841f037c4be401b92e6006c57c4165a29e4c3a032c1150ba20594107821d101e443c86380d303a6020c0328b3b054f431c0a785cf07fe4de4887872904ee1d24376838b20b609ac46285b526ed0a962af82cf2865019610785cf07fe08749bc90c7029e0b0c88780d303a6020c0b2835b0e920e2c377918720b64a548dd804d0abe0fbc42d807100ca294210ec1650226083c1ad85cf2016431c0a5910f019605943a493cd0dde0ae48c3905b221a1b9434c83270a1a262c1528322841f05945ab835b041e059410e843b07d6134a10ec16506b6402c2de82a713f5083e1ad86af02ca083c16683a1131a08744fe81bd0d4238a21d0c1650b7a0e8406f89830a1a167c2fe43a186b6402c0ee86a310921fec1ad81650d5e083c1e983f1059a107c60a8389102a0e842d08fad037a26043c88956874327043c889ee841f083c80580df130614342dd898d180a2582107cb570742032c186820f03ba21243fd89fb17fa262a107c987041e27e21d0c1dd108e1e6c6218961139a083e28685a1037a083a1adc165022a2cea198cc2724c10c9e4c389f9149a2cac0de938086472ff44fd421d931a031c06f4165843a07640b242bf8742444497a424f824251620b2c21d022a05920efc22d0f39059642e89a1049e2174863910f01a60ffc2e7937902ca0afc1ad81df221a30443bf8323037a21741ff872914d2143471182250abe182441c4165849e2174863814b221e1b5400a8165027e0c9c19881df11aa0c8c0de8fad100a1dbc5ce8b6314d20464610432393fe270c28683230abe112a127c85d134221741d382bf039a2e8c50a824f0dc2101a274d067257a4ff451b4407a65606f42d085b9221e032c5fe880110061e943b9819f02224b9c5c686a10d4d093e50a81bd049d0e9e42e86d5002a0c9c50a88d5037a524c50a932b037a1dcc7378b9c864f173c394813f0dea0e9a0efc35b221a0b2c0ef432383ee3ad212fc6630d81093e46a825f10061dcc50a8b9d03de2aea0f4d2170afe459a0efc1df0706093c2ac911903d1087e1b686f7064d087608a821d028a087c19183f11fe60b341bd92e1021e09e49868bd7170a14342dc85d310021e5456e83f38d42199c540437d87e23fcc1be90d501a6035c07384068647043c1f88ff3059a09e4986831f8a1a226a10fc10f063e285c2d0819302a62e940a28b6524ce1abc350850d043e0fcc5cc8b9f10fe12ac65086fe843f143435085d10e9e2e949338385043e3e1c79e8b9f0a2e14845c785d308be20043f4882d064650f218fc5d10e9e0c7a214c3eb13a20c64507431f828a14340a9821f021e0c7c2d092670bf90c7e4ff8a13063e28421f6c43f098a066c29a43438b42064c290866509d21552153c5a1050d08b63fd87e11f76174a10ec115043a0a9c4a982a7146a140c15385bb07d60fc41bd83d106fe107c16686a303ba211442388490f561d643cd87fb045a272451689db121650d42868a0903ea174c1f683430ae247ea116c3f107d6173439d830d036a032c0a58429215a0e8c4de822d139d0a9e28182a7201609ba153d00b01be0a9a281c503129204b44cc89a30a22258c291c3eb063114468d0812d28ca266436a899d035e263c34f85110dd21cc2281c0df025a2852276c015064316cc88283210359087608a84ed13420fc41e8837f0d5e107c16689bb03ba210c3f8821d13561f4c4b6421d83ba211c413879b0d460fac1e883f106fe107c166837b12ba25b4a1a850d0d8208743318f2b0a2e2692276c6af037a31a2271d197131d112e0fb8e9884931a2c8ec4115849204545724249822a0924225827109c6443c5a384ed153e06ac4fd44ed8196139e1f1825b1475138e124811504e203144fd444b8492045422586af16ae1a8c13884010ba21d3c4fd81ab0d2613047d044d389824762225c249018a045420085d10e9e27ec35781bf10e10b6e08880e7031903fe07f82da8493045412481138226262a124c271049204544c581c1080227ec06385310a1a16ec85c8b4b0b3a158a221c52719ae12c437a813f0d5a195c2b24249822a092406f898a863316f434f868b200909261388115049207044c5424996ae16f432d81dd1092212c3fd87c506321004445824913f6031c0c490b926ae2a4a18cc945018e2582124c9f7018e2a62101c0d72779045608a8249063210740878443028a076410189e713c6)) (q (ReplayFast.packedGroup 6 0x1f7c57c428780ae07c42a08b93073e2ada0f8c01b0a822cda0f4c19f0326015c5d28abd167a49a4930925b0a820f3c06583df03d22c0a0cfc4490986015c0cf87230b720a1c57c81f11509130e02b819f0e4616e4487886f029608cc5ad81f11545067e2dc801b10de067c59244498b72015c5cc8abd167a0e7e8c88773100647b2103c14d28be015c10392e1093e130c93180cb0a1a11242dd8a350ba620044018fbd0f4a07741cf89e28987015c0a6945f040e127c97084c3140e28bc50f89d713ce0fa418c44c38b7628d44528c6c893f0fc41ecc2d317d6243c06d82c70b2205540a780f5034a1d92146d2e11459081e02b814d077a517c1ec828d040d11265178a1f0f9e279a103c14d28be0f64103442593a60cc44eb43f38796278c5078a0306a241d21ecc057029a0ef42a0886f044228bc5098a1f13ae0d16282923a844316eca2f850d0ba62004401880d1f7a1e943e2822107b20e7c1a243d99416285c1a883e1086d0ef64fa801b13fa150443789f918e227ba0a6d30d029909d6286869d0e6105360a68275054b077c02b801b07161d2421390670abe0a9431f850d1f1109d60a6806d04e90c7e0ab87f5031e33ec04182e30d4901b603681df00360fc418f926306e2055c3fa818f19f6020c171868e863f1abc1e68193063e16ec1a4c6a1170a2b741f382d50a1a096c2e988010f2a1ed41f982cf18c501b60ef92e100da173c863814b162e2c6c2dc850d0ba620043f48621042101b60ef8b1703be4b843578b2307b20dc458d81570a1a1a7433286e5069201b41de43d98b762c6c0cf8af284eb053413a82fb221e4c94065828193b6096c2dd8a090d4214341f3828085f70c7c51a427593d6077e169890f01b60b1c0aa814f058603d20a6c14d04ea06fc58082fb221e4c9406581bf089216ec5b186a10a1a0f9c0ef90ac85f7053413a81bf05f62c0214ac29508490e065cd892116b90bee2dd8287175509d650a814d00360bec931932504e90bee0a682fa86db0d4449d42fb80ae0f7400d88e9040e1ca488790c707fe052c0a789eb07c6282416a835108121eec3d3832d0dca4bd4156d0d705590aee046941683d316ec5b28abd0a1a0b54350825b03d10a5655a8c1916b90a36931827582ae032c2dd8275051a0744423884b0f361f143fa83e5078a10241ae89bf188626f2146c5bb13ba27b412d850d07c61a84140c1df0541081e00d820713aa28445148a0513ca07741e3948306a23f22103c5bb040e09d62868a170bfa2782103c5bb040e074442487fb0a1a417a103c01b078a520c2dd8a0b0a1a0d4420489130f8507460ee8be2829b015c2a082d311de243c06d886f0166052c0aa814f03a60b0c0ff80f704c214040a681bf02c22cd45318b9f17362d7416a8353211d05862dd816110fe3ef43f484e304ea2d7a0b0c057167a29ac5b28abd05aa04741e581d706a61d7482f414d8b76015c2e98115900204547de88d6822b20044068fbd0f8a4efc4e58a0b13fa0f8400f405780ae16842ce859f022a05340e6894d234226a20a6c2e90036134c1b4814d2342045402b85a1062a070450a414d822a0da402b812d05d2006c2ce85a10ae215bc4a781c111aa23bc24d8281145228940a68a04822b0ba400d838100ae166c7ed930c8177073428680150b7620044018fbd0f4a02ec08a8999073e268a05dc1bf0d65015e0e88057039a0ba400d851106d223bc28680bb040229dc4a489991346258c056869d0d16307c26440bb85d2074400d8beb0b0a163402b81cd0a1a23bc00a8511017604544cc89a312c6263c17d84ab0d161ba442186650fa2266c261843d223502ee1b482e903a2006c4878057002a4c046088beb0b0a073447785110ba229dc1ec91a1051a06b402e806b0e9e02ec0b080f1093d0586035806900ba018c20d8ffd116104f600a81cd1366140c4dd40bb919e147478b89a480af0da417481d10036174428880db0166243c15d821903fe02ec0b0832f17d6164424d88ef07f604b41038a7706da1d3c80d80570dc204f20ffc0bb0a2e021c07b405785d2006c14b88c100ae361c6ba8f331ed61b6c36f81ff012e015432986711d1a034414a8f8f0ece305c6ed42bb86d20ba40e8801b0a2223bc24d85bb025a29dc28685d310023ef450a8ba3037a0bea13ac275105907462e882e900360e14487814f02aa2fac2c8886f01b623bc16983fb24b614443a781910262048413182950e32445c0e882bb24d9088611089d68893276c0df8aba85774abc15d43818dc222b41c08448811704c404581908a5712d4991451185d2134c00d450390023ef48cb899489c70fa434e887881b302cc06c449d87d21c121d9d2df158d0c2e2d089da80c7018c9d842d3921e05540a78beb0b1e21bc06d83fb010602340e983b305a50a56185829488930fec99991d30c0d0d0e31e82a907f103562ce89ae8167098c06a84b30166028206cc517010203ec07e80d9058506e62d0859f129904f62d781b908a204f42a5858d17d508162248517093906e606d82dd037208141a1801289a70dfc44a44bf84e625a2184c47d1ec107fe36d830903fd112e6a08cd10aa634aa0b0c2c502c10da61b48e528837036c1fd83470562193461e434385860d0a15ac2b50562193432944078cba1c721b4c2e9003623bc174801b0ba20da444a874e86d3) (ReplayFast.packedGroup 6 0x586477811e82a34b845d5411f82a22b3c0328151023e03145e983eb06322f0a08fc11f029a031458c8a89161a2bb41f4824882a3019408f814d0c1e16ec062815103522b5c1ec8ac682a301940a6860f018a05445eb83d9178d0546032811f0b7603140a881610b3a16ec062820f05c22f320a8c065023e0534579815100ca0534062822307aa0fc429e8b230466052c2cb90d502561a3a111cb0318e22be20a8c06502a2183c5e7811f029a006c5bd83c5040e2f4a0a8c065029a006c1e2811f0c1e05441118ad715162aa43ab81dc8447047c0a685bb018a06a60d4859d15ba07c62fe8505159106a65488a8718e22a0a0a8c065023e053400d860f02a206a45bf8351127620a45eb41a9829a03143078b1d068a2c3a0a8c11f029a006c2dd80c502a206a40b0c59d16ea14140b041a98b3a0f141a8820712762f348f787c2834b14340b0c5fd1709054608f814d003616ec0a8411f829a3f3c19783f706f2161408f8cfb075e0b8c2a141518b3a520c1e2850d0ba620044068fbd0f8a4efc204835115e905365f5890f01b616142c78155029e04a425b81a9002501b61f285ff10190196032880f02a201b40a68bcf0802443c06990c703a6020c40788ef054a12e20a6c06511de01b40a8880f029a2c541388b9a829b01b40a88065029a2e742dc88ef00360f342d0932504e2514c576415180ca053403688ef03e101b6032910f019623bc992828113d501960a8806d00ca0dc408ac3f7063d0196036816102a204540a681a500ca2bec55a825b0d460f6a032c01b079a064c032926301963f3c2db815704461a8c99c835d0fea28f2111c72317e21eec3de879506f20a6a0efcfcf0b1e16140ab832f0d4a0b0c04190c309bd06960368fcf0b6e05842d08151022a015c58c8b9f07c60d5442a8509022223441bc872080db05840c98151003604540a681a525c22f4c0368b79159a1f7c58a406d822a05845e985a10892053408a815102c206940b085a100d906960c9801b034a077c5cf829515f5077e92d83df02b2498400d81df04420d441114221a4b60ed40ac92610b421b2c088922b044206320efc19316322b445be82bd10aa0b6c60d41a58036064c0d28b9f15f60e0455a41a5832606945e88b79159a136458a41a5834a077c111caa70cb62bb20efd1971f620bba0d2c2711631058608a815113ca4c3417d4151822a053402b83fb0a820b4c5f5890f01b621bc2dd8591029605540a781510b4205840ef82c7044603ec07a850101461764806886482c316842dd805702c2088c0d28b7917822b345cd87f710ad06962d081a5173e0e7c5c841a58b42015c14383e50662176428080f7014606943068628866320044018fbd0ee6465ca368aa7015a2dca143cad116fa2f141f0885684472ca45a68b4916860fa411141618b4216ec16180f70a021764400880d1f7a1f1414383c928ea05845a64287973e138c5ae416185de10545be415193ee28a45028a2505aa1ba4847833306a20d4c0fa8a11138e0b1c0a84115829a04540f881608443020c34741f18036067e9e28773100616747d64161822a167417d89ea822b16740a682d301b616ec08a8161058e0a1c07d93c50a023d1a0b0c115121e053c0aa814b0a8216ec43780db05a616740a68161033e08840f88331109e4f12198c05709b62a6a0f8c90503e2200c1f283e1073908865bb81f18792167483141618b76167402b82c3080603dc13085010bb2058440183550ee60f941f093c51661045602b849f121e053c0aa85410b7621bc06d82d30b3a053402b8115077a08845098a070ca2287a08ac5bb00ae0b0c07b82610a0204542ec414d829a07c4477910f218e203c06981d301060cc41f981bf179e12e625c85d10b720a9c88780cb156a1f2c57d44b98ba20a9c5c843f3866207c44779325029a28744ea89e507e62812198c1f1218e443c06981d30106032c477880f029a517c2e88331037e12e426182a7156e2bf42dd87ca89870a9c5c944b9a18e443c06981d30106052c065880f0b7208442e882a7172d0cc60f890c7221e034c0e9808311de203c992814d28be0cc44f38a07143e275c1f9c3e704b6443c0658a3a866316ec863814b221e032c9928331042217441538a0e8663431c0a5910f01960cc4108c5050956174c40087a50fd213ec99d82108663006c20089d307e648043e141f1829a015c0f88331037e12e426184cb25c22f04566849f0a462c52265cb91173649842a080cb0f9e2bea261cb9f25c22f4225cc1f1029a517c5e98449978616e4265439f8b7214142fe85d315f620044378fbd28c10cc60f88a26840f0d443a841f1829a517c02b8207037e067c97081f106620e7c24f83d99636148c56a439fa5c22f1a198d2e117ad0a1e1f8805707b2006a0f8c5bb03e20a1c198850d0e46047429081930ba6200440187a10ee61f9c8c78535097217f4588433183e216ec198880323fd0cc63b98bcd23222b72143c2d301b60b1c07d80f50a02028c2e9900d231d07c629085bb00ae006c169890f01b621bc163814b01f614042e9880303d208cc93884ab164d07a602b8b56833f067c0f485bd050e07c4931926901962e4c3e78afc83e3015c0f88193073e112455b83311509112645485bd032646443b887791f7a1cd443c86e50b7a1c8c0f285830a3e20c21cfcb5b1566))) (q (q (ReplayFast.packedGroup 6 0x6ac50a805b035603342dd910f01964c943a281f1020627ac50487e31101040e02d81ab0205033602d81ab019a040a083c11f141103362cf805b035616ec286874503e2024c0e885d280ff04cc228807f0092041c066827a855b168c34242a798a23662152d15b08710a6e1f1829c852b16fc353419d835606720b0c3f702c105f6162817c851b0f542764025804a1822143c1bb11990a0628681a083f707ec0d041b9839a06e2139c3d5064105164378144845705a4115426391e60682124c2e90035037e0b480de839b05a40e640c382be030a0b0c36b1031040e0b081bf172e02a60df85a100b607c43a28b010a1a1a84111880f264a443c8638b630196034c06b814b057e074c0118083020602a403f845104d62e34388807282070b545d185bb11e216845ce811d0a42174c40088030f4a4e4408187e709f613f43738537095e12b43688398844714342dd805b0e8a087658085fd17550586510805b03e223a450a874513d616ec28686a102924c948878a090196058411687c2829327ac350850d0ba21d3c51a86af029207742ba8517108e0b2c50c882704be27220e8c80d0f8a20047de821d03a24b0c4f0421d843a285a110c3c502c108761e28161141507c63a2801a83d31d247c241cf81f61d8c28e41a983ae39b20d2cd631df9062e34f878e82c30f84a4340a9811e02a20a8c9d102a227c20abd1910eee1f4a0a8d36f138505362dd91fe824742a40a341159b9e0bcc7bc4107a66a4072066c529020e407203fc13308a21522032cc1303362fea02dc05b218e443c06981d3010623bc032806d0822015c2e8807f218e053c1ff85cf26f24c948878729054e09ac1ee82ad26fd01fe02d90c7221e034c0e9808307fe173c9bc8065005e053c161845100fe0122052c7d90d4d01fe017826b0a920e34181406da4c2035c069802f02b2184c111405b80b601942e8806d012601fc08a814d014a2dd4066852302c1033624d80cc814b01b40a6805b024602920a6c09315590296032806d01490456049841117024b8424d8b6503522bd203fc09300da2ab402d806d00fe04542a780930ba2048c0668b750a462bca066c093019a2d8a091c1bf012609cc5ba411580ca029604984111411024e437811480ff01b40918297022a2e12036c05b029a01fc0368287014a16f404981bf06a2033c11087c30ff60eca052c0650822275c24d842502a101b602d814d00fe16f404982d5079602940c9806d02ae0d940b0cb1b25c22c020abc31b00b6174424d80cd1726138c056868b186501b62d0819307d216f40df83510442136431492d900da028c58785d901b60b4c3ff40a5829a0194208828100b6053403f809300ca0d4405281cf02a1029620880a482a310444f540a589360d1450f409380ae006c24d8b4e80ff2b740328157014a024c02b814d02c201fc24d8150814b01940a6815700ae058402d81bf07c20d4496c8bc90936029458941618036126c5a8414d80b60194208814d02c2062c4ed85a10b7207c20c5c065082205341f3829700360b540b0919710861c8ca0281930796081c02d84290d5e08720b0cadd00ca10440a681570127016c5e688fb01262092052c193052e10040df8351014a0af20abc41114690536091814d151e048c0a689eb0246465c0a688430fa2016c0c58b10829b055c16a9197108a1eac42187730dd20fa418d80650b72153c02d85d107f62fac48780db029a0b4c2c7814b02aa1f1c1968333069e0d4c0fa80cd032209ac088826301420ac405182c514c2270c2cf83cd0345055e8cb884b0f8a21243fd88430fa20fa418d85b90a9e016c02b85d1003605340668157139a2a5454b81bf25bd055e0ab81611666062e056920882c306fc9d1415793ea0d144f841238a9e07a403f812315ea04561bc8114824721bc5c2407f96460c6c02d85d1029a03340918abd159627740df807f019d048e0a68a3506361744066809317561ef406740cd921e055416980db07f60b1c1c591c5019a0e8407d80f50762062c88b922c819f06fc17740938b421f445e680ad0d16132202dc05700ca033c2d78fcf24c60cbc0ab83750b1e034c02d81230126004c017808327f1054658192e11639033e0328249019e006c0628161034a05440ee88430502064c1438c1916fe4b845b1428795aa4b8455d4281851a28520a8c15117ad069602b90b729060a040ee884b0f8a41d42068351037e28220b0c065019e1abc124801b018a16e4143829502c228242d081a482c31ba40b0821d0b4209d210ec9db0d46248410e8c61059e27220b0cabb02c2285214ac0c500ca033c00d8249050e16e43578a3515ba2eac0c985a1079e0d22143c057216e0a04103827114110a061388a348493033c57980c5019e27ac2d08b2307d216f428685f32391088e29384f8841f06a42898271140106a61388a0a82c3064c490411f878a081a067cbeb121e02cc2c68155029e033a032c065023e0ffc2e79379218e053c887868f025604a48658161018a06a488780cb159e2f0c2738b9c835301940a68b1702c3019408f880f018a058413b81a91636443c0658ba3178e139c56a41a9835216e4032811f218e443c13b816100361674062814b01964c94108850d0b3a174c4068ac9172e2dd43e2836c835316e4032811f218e443c0b0859d018a052c06582111621) (ReplayFast.packedGroup 6 0xb1c0e8897c819b014c03280a9859a028c0e680a90abe26ac34981cd05022c2c0f440a9859a0b1c05181cd015225d40cc89ac8153028c0e682810b7607440c3406580ca23bc0298065058201fe05181f1039a197c4dd406580fe0194051910f218e032c0a581f10146043a032c07f00ca014c887887701a6035c245407f8152028c0e689ab014607344be81cd03f616ec03f40a980360194051943b039a062406680a8821f00540e685bb03f6043c4d9407f912226ea029c05300fe045405dc2770146073414085bb07aa07ec8dc80ba822b01fc02980a3039a02940f2801a814b028c0e682810b7607ec05288ef03be02ee09e85d2814b028c00a81cd0b760fc42e8819f221e431c06580d301ae052c05280bb03e625e44a882310f9625a205dc3f107a64c54889841e814b16d42e78729096a14ac51b88870de214ba03fc053014604544778beb01b6243c2c2814b014a31ac8be805700fe00540e68985130e26341198980814b2fac2db88ef014607340fd80a50176174a08ac053014600540e68115221e431c065814b136607ce0e685bb03f6043c0f8c1cd1355049e2e783f8821f08444d740cd819a26ea029c053021e032605181cd11de243c064943b2342509c09380b700c601a402e8ffd083607cc1288cf912b9032605181cd01920796269898a81932fac2c2858d121e036c05180150ba20ba401e812f03be304498080c908ba03d428e84970a89077e05188ef05d204bc34980db04ca21340e681df13562c2c626895c83bf07344b6412f91de01ee60a807a821f014c0e680a311de243c0a58065234206244c5807f802a07340874065814604ba029c0a3039a006c124807f07e20a042dd80652876237417885cf0d5e0e24029897d03a226b435189670f0225620e8c96d180a26ea032c07f033e061c863814b221e034c2e780a3049200540e693950e921bbc60887f9252a109c37280c9069e01920cfc0a3030e09bc0518199839a06e42dd8292830f028c20e407f8146005408a8729221e431c2e783ff01a6035c15f812f0b620624245802d182228dc07280e122ae1564252807e825f0734091ca591341045605185d10e9e073435789bb0aea1072087c995137626842f189b280cb25b44ca89530326019409740cf81ae435402e80fa819b25b44ca89a1078e081a054c015039a26ca052c0a5037e22ca052c5051299028e02d843b005d01fe2c985890dba51ea017c05b005e030405182c1059607c417480cf022a043c88790c7101e0ffc2af82250196034c06b81d300fe10bc2dd805b058203342d08b0101521434052411586f20fdc931886101d60b8c0ef410f819a168411140cf814600bc02d81f105d20304087910f218e0ffc992822501a6074c03f80cf0199043e06681bf0146016c0f882c105961684049948303a23eb2001c525000500be051810f019a00bc0478115221e431c40780cb01a6035c0a582bf03a616ec0f2411580b6028c08785bb0582033428685a1043900be02d850d058203342e8851d005e045488790c7101e032c0a585bb041d04562e88122805f174402d851d004e07c4174850d0582024c0c3910f218e173c1ff8877044a034c06b814f03a600bc135937f21ae231417380251d1201248268114830f174428e850d02471abc580874f0d423e1a087c0a3019a06fc02d81f1021e023c0918187221e431c407855f01a6035c0e982bf24ca12948ac80450e421c4c38a8da0830f024c02d80cd05821684a4183868247048c2dd81868247024c02d81f105820f8c091418780da023c06685a100b60d5442a8501022206340aa814f24ca0084226868f01ed043e2e8851d0a1a061a051c05b0e8a028c06685a100b607c488790c7101e0ffc99282e90196034c06b814f03a6008404180fd0a0206642dd82d700fe043c58080a9014b1a8405240a9819a02a40cf40a5971202945cd42d78b76431c0e982bf0296443c06585d10a3a07960f2820f8b422e745d18211172d0796017826b089a450c4694199810603f402d81f105d203340cc807f019f06fc2d080cf1f590666066805b03e2174428e8271024703340df85a11f5a03341e681e507c22bca051c05b0146030406685a1021e088c2dd805b03e203342d08199037e024ca418123041e0d4447f4123a90603340df85bb079a16840918af506a2217a091c33d0199028e124812301462c042e8827b8e9e0c3a051c093011e033402d81f1079a520c05181e5819a06fc401880d0ee61f147d4840b02220d3c39041238ba2147428681870126048a0c3c0cd037e3912091c0cd0246020c13d88c7057a061a091c02700b60af406681990246079215ec8a916060f9c5b241e5918e061e2dd85a10ba620047de81e4824713e492d92610b9a01b40c385870b2614b41d683b701ae048c010940a83cb2eac2dd88790e6a07940ee86e915d109ee27c82d724c1028e2dd80cd037e168402d85d90a0203ec07e80d3014602e40e9944d0c51033e0df8803101a1dcc3e293c5019e2dea0e8c3c9037e20343e280cf08160d7452e418782b206320a4d10f218e1f3406b80d3029e074c0c380211a16011c1474103878a47ca066c05b0876016c0d58a15019a016c0e88103289e27ac0a4850d221e1a8406588ae8207033408183c503a216ec286856313d507463a2805a820707c402d40cd80b6)) (q (ReplayFast.packedGroup 6 0x126c03280c1005e0054016800b169e0bdc5fe8b2f1002200c7de8773014a0162064c065005e168401684ff16750306051802d003602ec24d898680cb00b406f405996960e44737402f805a00bc4fd402d8036030401687230b7a01640c985a1079a175c40088030ee649d406a82c70192028c032849b132103562de85a10bae200c3b99275014604fa064c3e905aa473c3da869904b2181202cc02d0182006c06480d507d20bdc24d802f10a2016206ac02f141100b606a85a118ca028c00d800b00ca00b2060c17d0b7a03042d085d70036200c3b99275014601945f989b28183006c1fa80a3005e002c06082c706e6036c13281b1025e213401e81868193028c017801b00ca126c4a840c1802a03242d7817d00360fd4017800b04ca03040a88123207a0c2a060c0db0582030412e869105623ffc7fe81950b2a12c443581d8819305f42de80a3005e4c3409180c90bad054600a802f0a1a270c2ed81510d3a201c28b882704be28320bec0d50b4231940bf817d003505fe06a8bff017505f6051800b17e626d209fc9a1132a0d4441040c9805e03244a440d5805e0352091c3e5078a16f483140df80162d5a017c1a3005d02a61b09228805f002c29c402d893626d200dc02d0b7a00bc00d80a90b423d7493a40a981be068c00586af0ba20614016402f805e02ec0518979024602a44a185a1001625fc34e850d17da14ca091c01b005e028c4b983c5001607e206fc02f13d500b6017802c8193200c40687730f8a49d44558a14805f002c357802f0d46393a054d2e1051900be017801b0152032406ac00b14690326064800b005e402c06f40c980160b62017c00b014626ea016cb23001723bc00d802d0016066401781c1125900be016802f0153122493a402f815200b4017800b08660bbc9728a0902fa2722054c5cf005e00b40e6800b0e52219c0648fad145a110c986402f8016066450a402d80160664016802f024500b6016802f03322682017c199005d00b6051800b062a254c94880a88017002c0518015017e16cc01681c10fe6031c2e78beb0176443c21680cb008a14344be896d136616ec1f1825b0d4204fc90b804d095100b600a8531001600b41af801501460ba486387f32136011406a817f03de17ba0bfc7f3218e04142e783ff26f2443c0638beb0b6602fc37a813f009a0fbc1a684e481ab00543f98111218e04140a585cf07fe4de40638beb0146153c0b3817f024e1dbc02688051c1e1404962402d802a14c4051800b078a173c5f580d5048e25f2005c2e90146005405f85b3033e172c37a800b17d6431c887813f018e1fcc0af804d208a0fbc27287cd2199002e37a85cb0e52149c66b8565096212cc46f800b005a195c97b87a8833f00542d980bf01460ba40cc85cf07fe14c45f590c7221e4de406387f3057e041484d8167208a00dc02181270de2013429783ef1c1e49e42af86ad034a4d646858ab0833323bc00d8199033e08ac80581a9057228b20d4c5a1037a31920ccc19f17fe16e4115900b13d6173c88780cb0a1a1a8411687af0e924bbc377918714121b940cc89c8833f0d2c88780cb00b7006c02d896d12fa0f2c12d80bb136649a42dd850d0d42067c4ca41a3a01600520cfc2d507ce485c2bf85810af506661a9832a830f380c2238d98814f1484255819324be24c423284630fb61dcc3f387550ed6068c29a87250e4e029c220406788d645a403381b0829b0a443ee413d93b627ec0eb89c8822b43f4235811380ce03d207cd25d09f9033628680c90176006c5ff85b9002a27ac51a8a150d4207742fe83f1108e21242b9875b045a13d4065913508be06dc3408a190b1e104a064c0bb0382006c43392c88177028c032801b1316015e00a835b00ad029609782c717d6163c2c2890f01660cbc8dc815d04320ec416184510c0a40242724065802a028c03285cf014a402c063853117d62684887896d01aa25f4065814d07c6248a052c065014a028c18a895307fe173c394854f002a3eb4401880d0ee61f149e289af0b5e02a44d0874911de4e5427440a981460bbc138899512fa05f408a40a585d2028c09188ef0e924e5497d9295230e02744ca85f912da25740f6942d082e1ff2032c0150146019480589a113764efc424811f0ff626540c480d50299019605189bb014a019405189a113760c5427f4065814626ec03280a585d216e42a780a3062a143413a85fd0aee25f460a826501b60b1c4b6895d109a06a2032c065021d01fe06d82c701f101960518a5880a720a40814015802a028c0298369039a019416380c9017602944c54065802a019413b80a3039a0a042dd805304c625f42ec88011f7a07744dd4065802a014c054819f0e9238b200ac01500ca2fac2c2917d11de01fa032c1cd0146268405181cd0036014c1e282630b760a042b1897c802b028c0298369019a044c05181cd1342028c00a81cd00ca04f44a884bf046104f603281cd014626ac051827d0b72073426d896c80cb036c1fd80a30372073412e82c1056207d403290fb0b760a040a585d911c220343e2899508de0456320895c80cb028c348869900c90336029801b039a0334087c0a31341033605181b9039a16ec14081cd119225f2032c1b9039a019428289aa80cb073488589ba80a7014c03280cd04ee028c0e689ab0146073416682810b76) (ReplayFast.packedGroup 6 0x44120dfc7bb0f2a0a6a0dec1a30d263bca0dcc8f9217d002e00581ca8353002c9ec4001801600020d0c00b0341068e00593fe833f002c4ad419980164cf20cac00b20290626005896a830f002c546418580162c7a0c0c00b179505fe0058a3082fb002c5b6416380162e0a0a8c00b176105260058bb6827f002c515413d80162f52099c00b038504be0058a9c8247002c4c4411f801626e208ec00b136d043e0058aaa820f002c51f40df8016296a06ac00b14fd03360058a728193002c5dd40ab80162b6a04bc00b177900be16582aa8007002c5d385c923ce2e5c0558b9d0b46000c5d18521019a12ac8c68b010b7e2e34350862f0fb61f4404b82ad142a471c01740ab80162e9c2e491e7172e46345808003174603345c685a90d4218bc3ad8847269648145d5400380162e9c00185c50bce03345c691e7172e043c5ce843f01563d52001c00b174e032428f80d51756041c08780cd03ba212427c80028193002c5d385c523ce2e5c25580df142a169c0c980c900162e9c39185c30ed6210c0ee8106821f002c5d385c50d2e16a48c985010a4e479c5cb80cd171a1d1c5d5869d021e047458083eb03ba1c1442380cb104e439412f8163059629a208ec00b231a2e9a087c00b0b862e9c017810e81bf002c5d385c523ce2e5c2d691c70bca2aec280868b01be2eac2e1810fa26a041e8c68b0081bf002c5d385c50b5a480a06ac00b0e8e2e9a066c00b174e03342e28515172e002c5d3851b1cb6141c0058ba70a362eac34e8f951eed029e35085bf0b4a148428384ab11021d6c1d292b7014d03360058ba3174e1b4c5d5800b0b821c8c5d3851b0b920334845918d186e1a5c50a859b16022e5c5ce819307d61a7c290923f0e6d033600590a1174d03263a38baa8157002c5d385ab0b524564239845308aa456c8288e5f0bee001401d80c901560a3a064c00b174e16b450a85ab172e2aec01780ad1ae502ae16082cb041a3a2c5344097832612ac3e887e70ed60fb461240039342002c3918b9d171a1f843ea88f1174e03242808519172e168c21f84c50956170c34e91d509ea24c4343802f0d0601542308097238e28540c980ab00061db2064c00b174e2e345ce85e90e8e2eac0648ba3201e16ac2d68b97142a10fc28781191e8a1d4c6e740c980161f845d38c370d3a18bc5cb40c787fa4592060c3ad225d02a62df852111ed02960058a7c811318b4122407180162e9c02bc00b00e2005400088ef264a431c8878af1221a052c06580d303a62d4c58f805717060f143508be900161e5421890ad14fa2b641c680888147002c55586e915a501c600a874f0016000400f800b0e8a243c06d82d3029e055407a82c327fe1a4c787401f80164f649ed4015803e00543a385e90a3648142d485c70c961ca4007918d07fe431c88792bd20ce157c40992fb029e1a3c07280e90de61b3483d85f90cfe0f041ee80a5051e01c4021842b02922ecc5848b3f16de29c40fb811d1b4d007e00a92050b521d1c2f4851b0c961ca48c683ff218e443c95e90670abe4bec0a780e90de61b3483d85f90cfe0f041ee80a500e210ac0a48a18802b007c05180a916ae024c8c68c37170a2c8c00a8bcc8153007c05180a9169e024c8c68c3716fe2c6c5e3801586a202b400a40a98152047c61b809324722dd2054cc3724722d1a00fc0a917ae2b548c68547169e170c05283e50e6e212c3e2801f14f102ee8b4846b21fa1b640c640a981522b740548093001e463461b86af014a08245408b23170a2f340fb86a10a0e3a7c75c80eb0a3643fc8b48bbf08be3aca052d18d001e024c46582cb05760e34052814f028e02249c993e28153028c05480930176047c55640bb87ca472442587c5003e210c2e08723023e30dc049819316ea29742d384ab014a1dac2908b7a81532a7c61b918d012617041e48193168e2b9459785a709561a7c113876114a22d2c052c5c9001e024c46582cb0576041409980210301028e5168093146a041c4fd406580162b6202dc00b17b1016647380591ee6120c7a54059890e51c202bc00b27d100be55d868b172d00b60058ba68037002c5a940158d1618da005c01b005a06fc0e080a300b2002c00a89510936250c414801b005a06fc00a81c1014601644a8802f128a49a41108946802b00542d9801b018e02fc00585bd00b2028c01681c1136625b424d85cd12fa015c45d400b8146006c01681c1001626ea02cc01b005a070405d402d805a028c00d81bd00b2126c05d89b280b300b4051801b037a02ec02c806500b61f944d9406587e202ec00582cd182a0f4c20f8995137625f44d98389061a2574065888e80b3006c01681bd021d00e61d891b8805b00b40058059142a028c00a8953005e27ec03280b3058e01ec48780db09360e9c516889d141201fc197815d0432145c1618a1901ea117c01c8085027a39aa032c69d0a1a16f44f5823b10920194516830d019608b2032c5bd0016033498685fc80b3068c2de800b0ba21d3c0518015243204b44d080c707862cec55d850d0d3a01645b1889d05aa2e8c24d8b010d5e32dc1b24059802a028c3f98111018e2aec0968b3b24320ec41e189a10b7a06248eb85d30bfa20044018b011f7a1e8c06d84c710f229a41cd80a880af032c3f7402d801600b2017c057049100b65d581a31469006e1b480c90036)))) (q (q (q (ReplayFast.packedGroup 6 0x17a43a380d1019104ce064918d07ee46dc85289a5037604cc075864b0d5e13c47144133819246dc19785c907ee06d40ae89a5004242940698219029600bc34b81bb07922ecc53883630ee90396852910f07be0fdc070cc3701a301245c68bbf175a01540ee884b0f8a48e491b8b6f15821a0411091c7167e3f7c50c8409081a06ec1ab81a10d9229c2056c00f0b9216b4248812b0d1e22ea04ec09d0cc2023400791b7231a0e34465867b186e11ac685903304a6448484c871a813b014c331809d01532a0461b805514ea4efc423875b0d420f8c3178705027229e204ed1b7009201548c686a1057a29ac52a8c3714c2156c382813914c9014e0248b8d231a13c48db800f04121abc02a8a71236e2dbc5df835703ee3aac0298385167d0126616809d0fae103c070809d188e4b840d082fd01a60acc00681430152414484a80e501d201248b78243060d02a604e8c070d26463435782fd212a03ac9b4409d85fa035c2f68055231a1724054874b20ba1d045ef92fb124e195484b85f90da61aec8c3814d0c7e07b43388453013a0e2c38f409d8d7602749ca9187057e00340d08143182202540568d0b19f229bc51c89c514da055c52440ad801a157c20b8ce900ea2fe453840a9985a463435782fd019617b40a5800d07e20154033874d0d76311c493929501a204cc34f8149015a056c55f80a91589056e34f85c10275052634f85c10276276a056c69f0b821a4c06580ad1f4213042028ace815b1a2c05641338d2602bc3508f6f02663c3407380eb029235247c080ad08fa2eba0a4c45f143504ce22f8ac2815b02b478680e31af103465e78a2d178e2b540ab8b4e80ab034462380d1001a01548c68b1712fa27ac2d281190e9a4634068800d13d6249c94a8b11151e141c25583cf015a1a2c8c240d181a2463458b8003029204cc8c68b2302a246349df88470eb621143ac85c30d3a2c6c584850b08be0a5427a80cb0afa222487f4149981205220a8c5c9083105363a3918a8293431c0a5910f019604cc068918d162a16fca488b0d0a0e12ac0bc874702be4af427b86e5029904ce603800300aa0344099918d03421cac4bb4133a31a49a4579918d164646341ac813324d2520c3bd814913ca50548e38a88829346340b589ea826742ec8508b1913ca1a742e183c903764ce2068c05500060344099814902a21f5c0d0415182b6000c09980d102924634934948302a20d643c189ea82a3520c0a889de82b7000c0688133029249a48c691c70daa056c1ac835f15bd056ea418b23282a2a3a0a4c055231a2c744bc84e10292279c8e38a8b282a0d641af8aef01322b820a4d18d00aa25e440e8422826703440018055231a431c0a58c0712f2192c0948aef13ce0d641e481bb0ee903462908003231a16fc09986af01a2168c25581490e461a749df8843193e1daa0a4d18d164504ce41d90c70296443c065815b015302a492e829481a316fc290854f000601548c685c901a2146c28c81a116262c1434e93bf02ce07f44228aeb0eb20fdc9af855681a3015406880f9986e0682068d18d01a230dc58940d1800646349df88430ee6108c61b90a113c5015607c918d164630dc0a4918d00aa46dc579405581f2463435783e900aa060c1d482fc80ab12ac2e1869d0a0e0fa40be85a302d24efc382884701961d6c93084f500aa069c3b08193032e30a4099876901a1069e8c68b1a83071a7428383e902fa46340c18afd075249820c1c4ab0b86168c2ad876115ee146c64b417d81f246dc8c68c3702fa16a40368411188e0a24484801515d22be4581869d15ee156c57e417da31a2c5a0bcd18d0b921d1c369918b160d03e607c815ba31a1b4c58440f9901e056c07c949102cf463422f8b0e81f3056c863814b221e032c407918d0b921d1c493918b20ce2c3c58686990a1616fc07c80a882b746340ad8c09162d057e22f8b1482b7143c863910f0296032c407918d266e2c6a0a8c4230f061dc41ac8fbd277e2bd20a4d18d162104a6a4882e481c31d3435d40df8e0e0f0c1e040d5a29201ca066c2c7030902de32392851c6502d62fb93aa815f2b743458bcc801b02d400683f10b9a06d40af9379061a0bb41ea86d50d1e04a400080af016e06b205ac2c901c20f541f8800d0b9a06d405a81a702be0c34065827324d20bb424d868f059a2054021889304ee33e406a80cd093a037a070c3f1001a17340da815f061a02bc34740b78b0e4474600800d04e60fc42e681b524d20bb41ea81a30d260e241bf871528520d0407040af806e00d48654031842a00c46708177199900c60bc817b1b3500361ea800d0386072c0d68585271603ac8dc400d801a02bc86a859701ae124401840af801a02bc05b886d20160bb40e980312716443c2c29105020a060c9cd816700d2025c0788c01223a0e2438a837f109a068c34980e182b6029204bc0fb058e1abc0d481a30d261372018d00b0342003405780b710da0bb406d80d701c6039401880e10d1e300488e81c104ce17e422d82770e2a499402c81a90292025c0be81fd02a100361f883d5034e06b42c2938b036a034c006812b1821072e1f882ed07aa0cbc0e181a7035a16149c581b501a6007411e8037000203f20e1c3d5016e02bc2b686aa83830fc41ea81c1271606d4085800d0782162c88241c187e20f542c285910f0e) (ReplayFast.packedGroup 6 0x1cc24d8067121e00d40008015009e304400586990c0a0d1c03183b1243a0e2411b8095014d002e02780730a162fac2db800b0cc21b044118fbd00b61cdc1f481628033036c0068001121e00f45f5858f0b0a126c03d80cf1c4206f403f80fb1b5e304404a942307123a24767817705d6048a005c01f00e6243c02780350002036c1f8849b00ce00fc02e8015001a00f45f5858f0b0a01ec04180191c423bd40de807f1b5e445c6088ef7012a002c1c481771d9d006600080db07e2126c033803f001a243c01e8beb0b1e161403d851d01de02cc00c84e5026a02d43548efe803303bc006805300ba0004523803b21564ad410c8019222e3bfa00cc0a1003209b404e8db68143394445b809d814602aa00cc19b1aca002c1c48177003100fe07d803f01ea135428e408380023bb470f8dad1dca3ff428e9007010603bc26a803e81073584272819b2156092c4ed4073806a0004062401f806a00043a7801f0e9e00d400083fb01b602747fe8fff0106097415882b720520054027807303b214742858ef880e70c941178072810700d4000874f01060054036408381b60fec00a804f0936182c63581b101061fcc05f8c72813b1d3c01a8001002a013c348860501060ec490c869100d900d600a804f006a1a640d4869109a61d3c041812d00db00b4032805b012e40f201ac04f006a0fc41bd8099019a142c02d806d014902661e8849880db097c41f81dc806b0054027874f006a1abc036812d0d5e1d3c72c8097805a05fc0dd811c80db14740364035806a024e3a78f9680e7344c777847f1e1500d67ff8ffd01b60fec0138035058209747ee8fe1056e4ae46374035921e2fac2b0858f0b0a3ff43a78015009e401c039805d0126460404a803b006a139428e850b1495024e24d8fff1ffa036c1fd874f058a024c04b82b122e208d420340978ca619541c1871c812708e415a4073921e2fac2b080db0e9e013c04982c501f603d428e84d500e5024e4878beb0ac2036c3a7804f230213bc89690c50a3a135407a82a9107a0292036c50b1f0d014e22f813e802b005402780530f9a01b43a4807d87fe489c00087ea80db431c0a7910f01a601f4038819100da0e1495e80010e1a029a038d10f01a612344078131025601c2036c1910e2a0e1400080a680a7005402992e10a821d3c04c4053809e005403683f100ce02741c5809306f60f447f9837d059a053c04b80ed01ce153403e81b700a6163c2ea409786fa053c0aa83f11fe60b341bd83d10716064409881210d1e06dc2c2858f012e03dc050851d077602a41889309273102a63878fcd1a15025e16682c301e2025a049c01500da0fc4049838b009e019c0068001238a0ec4054808d11960aec0828155019203440a3868f039d034602280431a16093433490248193036c130925305861472062c1a90d5e3bfa054c00107e231bc0d486af102a066474f409da44e00048dd406d809e00543a7806d00e206ac062808383461a4c28e850b1f0901b600a874f009e0e14041806d013a06447e8818f020a04c40aa916903a61a3c161807321b23f340b2409d8e9e0b4c079801e80db00543a7804f00da0b4c04cc1a90d5e3e5a041c0150e9e013c28e850b1ef901b68629169031d014e4348190802b013c024805300aa02648c686af186e003c0368083013a11ac06490a5214e0edc06880f101e645ac00a838528c606446858121209602842c492db0e1e51dc11f80a901be3abc7a782991b09037e06f84791a7a33f414c8cc081bf34ac78f821b1d61034604e80c9214a0edc87f814f186e01b42f490a1211600542c4838528c6034407680a100f9034607b80590dfa1c3ca3b40c9801e034c07580e72142093c00a409da4c213e407585872115020e0248053186e01b404e808308aa46348db808d25fe013c02a80990d5e032406890fd22fe4984275868e81a33b9c6c0847501d23bc2064c6a11dc102760248053186e01b4007804f013a40bc82880ad88ce3432036c41100da242400a409d809e026404e8efa8133524404c40a79a1a3b9c23f8efa8133443c06990c7029e01f48c681d3236e44343e683ff0b9205343a38743257a4bec2f485f90abe114c68590dd0c9e010c46540538092000a027c0c900922e3404c80530192013ca4881a081330324029864b0132032402988db02d2431c0a5910f019601542e48129029a1d1c6038a0116d2249c5b58119014e2d9a04cc1690192015402990c70b920ffc9bc8729231a0d643a3874325f64e1433f810b01bd014e02980c9009e03e40568053177e032402a83e31fce4d6c029809906b22dba056c0c9238e286402981bb00a60f247da8bbe8133032402a805307c646341fb90a509e2032c05680d1158642b43cd87c1078e46dc4d383e3081a24ec0dd835f143602645a040d180a603248c684f1015a471c0998a1a815b009c06483f7214a032c8db8055277e170c423884b0fde49643cd87c504b20e543d8907501a202b409981bb12c903468e38ac0815b276c4a58c4b06be27ca029c0c9009201545c783eb015a0fdc85280cb00a630dc06440ad819201540248b8f07d60382029c705170d013e064804f101e056415d8052809f032461b800f236e0124068804f00a6232c15d8105015a005409080d301c9013e007804f221e005406980e9049d0346064805507c6)) (q (ReplayFast.packedGroup 6 0x96015805b0e4600f40b183e9001a05fc0c983f10132006c16a83cd2416210c1d58259108e1e6c2e1869d014a31bc0cc86af030a2054a1a8024807b0fc40158045013200340bf8c1500ca0f3c934805b0b86002c01e809106de4f3c12b8c410cde406485581850942062c28b81a2807b0fc401580450132006c60a806500b6170c34e800d02fe0294023818501b6243c437884d007a216408e4047852e04ec35780cb109a1e02022c00d02fe00ac60a8065079e016c2e1869d0326002c1f882c7059e000406683d106ce0b74141816104b60fac92c91c9063a0d9406588470f1a06c43cd87d302ba24d40c0870908e20c4c0ff8205028100ae02280470b9e1d249e692950056041a026c00f1fe9012e043842c808f1d2442e8001008e084c1f885cf26f2431c477800d252a0ce403e92bd084e082c01581890dea04bc08789db022e40fc9d340478b9e4f34477802b0696061a015c8ef00560612022c749230d00ae42e8019001a05fc88780cb02c60f9c44287970fe21f4c0c0851703261a8413488ef221a431c2e787290002006c16a94051872315463181f70332013404883ef18ba03f45ee810d0d12133c0158c4e804b0fc40fb8e9f053a0a7c00783a301960c340d880a3029620da011c47b1a7100762438308801f0b041668023001e00740d49348803b003c011800105960b0488783ff01a6035c01280a5221e035c8638225016e4a7403c400f804600041eb800f059a007443b910f01a6035c1938096803b008c166800f012e008c16682c103521abc3a78cb900020f5c00782cb04d204b4706917d017a046c09286d5035e1b3c2c2801d1132067c02f936b27363cf476680f71a9a3dc418283010a3a3e8c74a84730c46085c025402380461a8402a402380461d1c2af85e88047172402282c10d5e008c7a74045808e0b043578083238e003c165806901e6015c0318045009e120423a806f1e6e124c792406f82ee05c4037854d1bba124c6e6406f9bee124c6f74045801e471c04182c10d5e011c03480570832021c0378dd920d60112037c1771e61018e795817702e2374c6f88105006e153420c814080af01a407982c10d5e3ddc03482c10d5e015c027848108ea3d942498f8c80af01a407380ed01e6011c16086af0046020c8e382cd0832021c2f4806323ce1c54481808121fe057406190f111f201bc03d81bb00ad01be25d84bd1af101a602382c10d5e008c03b850100d201fc037406980d201fe2418d3c80d3020c40d85010046471c00782cb0582013c20c807f228201a482584a080ff206c03f817502f636fc75581050282050c05c81e71ad63a0425e862480ff206c1348d031a3e05dc66781050282050c05c81e7197e33d425e878480ef011c16086af0106022c03b807f0a36013a03fc81b08e601fc8a48d3d02f611e4792408b85821abc7bb82c10d5e008c075851b0366013c03f871501a901fe69e84851f1901de69a817b1e5501be2f4871500cf129c027404785821abc72740459e6205c46f94023801e172401180f101d6146428d90a50366429c81983b700fe0fdc15290690b523044014c52721c9008e2e491c7001e011c34b85e50046011439c84d721fe022c0da402380ee17a4388870b0e2a0b0472d86af0b921a5c61b804701060b2c134802907ae01bc4718317076a0b7c0da90a50d1e484407380230df6113c34686731d16019c7268e450d72393a033c06702ea34e443e8cef1a7e350430e8809038e190c03ac6c30be9019e6e78dd50d723762014c5c900ee17a438a82c11cb61abc34b8c37008e020c8e3800f05960b34134838f06360fdc93481b5214a0cdc19a815d01ce1a3c04e845300ce4c1431d8e8b00ea00a46668cc90d6e333a014cda510fa375c30f8028813b18542fb844f217a3a2c03a8ccb1b4a21f46e481db1b9d01de61b80470b92020c34b809d0c6201dc05880d300fe429204ec91908b601141834077810601dc04e845880ef020c03b809d808a00ec18340778c6a18ac31880471cb61c6c19180770c2e43fc045c0e300fd011e31c80472121020e00780f880ff0eb499f407b97222d6c5cc81fd1725015e5118a1f143a07f4501402198a20082012c33f004900861538cdd02da3782007c07b002a146c2f48063238e014c166800f0512161c01087b900ae000a010c3850e42022c0c7810502421a3c010890280f7000400a805305960b041668145070a1c840c7807124221d3c0d486af03323b32039d02f22920044002818f031a0e140a34067850a227a031c5892201017e19d921080a7023c00a403981d2443a00cc00b0032080c0939041007249a409e4039809e142c22f8f5b0abe3b9a00cc015023a002c0b180390802065400c40398016443c0b1802d07c2005408e800b009e032c06b80d301b60614350803f0f761e5414f8039033100fe1f08359050e10dc110817f00ca006c11e811a80731a8428583ff0f761f043ca87a5104e221414a86bf00ca04f434082cb0c2e2364446403587460e4c02f82a0803f1eb43d5879b0f7e1df200cd2bd0dca0ffc4779295221e431c0c280650196052c1f388850f321eac17f893d014a0dec00d400b809e005401a801f00e6142c06d8001121e2fac2c7858500f60fc400c851d0166002c197815d04320b0c07a803b09ca04d405a86a900721812005c01f07e2) (ReplayFast.packedGroup 6 0x22411c80711d123d140198f7b1ef23ad4324807480b7023c0338d2500b634aa033c08f00ce01bc7a04029818202fc014406d8176051c060803d0ad1019678f8f2700b63c62015c02b1e8a3d040328f4a805700ac7ad805f1ee500ae02d806d1ec10006015800080fb01f40004025804a000206dcfc5000101de03b8000809b01340004045808a000206cc5eb0001035e72d800081ab302400040d3903e0002068c64b0001033e3e48000819b45ac00040cba14a0002064d1930001031e8e38000818b210400040c3a14e0002060c5c5000102fe2d48000817b172400040b78e8e000205ac5e7000102ce2f080008163177c00040ad8b5a0002055cedd009e3432016c679005902a63a680008043128c010409f8146027a053c65700c340b40078061022501d60e2862300ea451a020c00f0076010204fc09f19a102961268255008648f2051cc451c6205cc6f04041808203f2050ceef00be3b8a04fc73d1a31027676e86f91dcd026e9df869d1ff100ae32686712302413c210802a8133146400040978a360002049ccdd1c76018c720409180c63daa047cf451a5e018c7ad407f811e3b9a03ec5e10f2500ae11480c7219d00962d68550803734ec7a680631ec5003e000807f1cb6006c00085c9005601fc0008097004a026c00e86af001e30dc8508ced1f6a003c04c404781f20002015d1e70341009604d801d0d5e01fc000802500e2172400791e70d2602bc7c040258036024c04d801d0d5e01fc024804700aa00040078151012219bc0158c372142004439c80af00fa141c012401b8036005204dc6a100a9006e024801d008e00042e48515003501fe02a86a10002146428d8015034200742af86af00fe025c0078e4f013306ec34980191f21006e337801a803300644ed40978092000a04acee31dde018c689409381f2047a047cd0d00c63b72045cefb010f3b7402f8ee681070eb42f840818136133425a407d979a01f400085c90c3201fe00085ad0b9203c407588ba80fb012403e80028037000400a838d003501f60078c570002012414b8047144201f40d08015071a19bc00d407d8d3e0fac391819303761edc20685790ade1eec3de87c117de2b247de879510ea07243b9882704b61a54399829d28f21af433a87b50c3a1b1432480fe80f7237c8164079876e0a8c06040778b524fc2027c485009d01c6285804e80df120c027406d8902013a034c47f009d019e23e804e80cb11ec027406388f2013a02fc477009d016e23a804e80b30f5c45f4057877e1662008c0111c9d00be05c802e80930124000405580aa0002026c5ad108200dc7ec404b809e02b482880a6808f003c168401b8a36023c0c787210036129c89081ea808b3f549b5403f83220c1c0d0403d8212043401a401f9d36007a01ac18d003d00c60ba8d3c805b134425a809f01e900466f9816f1a7900260048011012900ae02c8066804b34d472481751ba5004e2c9852d1206004a011c11702322a6200dc4a50036013a010cd0b009d007e01081a0803b4634000400d801a068200dce63003a008c69540198d162882006c143060d002e1eb800f10f6079c1cb828a80030034477800b005a016c1f2874f001a000400c93bf0d3a212c3e2801b1ffe007c03292390302126c48780d902ba009200fc02d0e8a182c0bf809727d9006e0058092801b0004005818504f6006400083ff0b9e007c09393250de2047400683770122095c9e78241036e431c069815d04320fbc02181e1034600c2006c01f0b9e002c0168185014a087c00d81030f761e943ca801f0b9e0ffc0c286a10032002c01683e3000206dc86392690196034c0ae813d215a086404085bf00ca02e4498800d01f9007e2e783ff0032002c0c2802d02c6007c08e880f00e206dc863802b0772032c0a5875f0149007e88681630032002c0c28001005a05a41ac801f022200d417c800b0002061400c910d02d2058c0168359003e044401a83ff014a0664989827906021c540258cf8806b058c016801b078a088416a87bd0f460bd40ea8035014a0e3c98940358cde4a0a00fc163001600b41ac910d0b9e0ffc0c286a100320f8c00081b7218e4de406580d30296007c01a803f06521eec3de81990f2a1e8c3378091054242b49e78251072a01941c181d50236006c17a811702fd00ae1e483c702fe0674032402582c61cbc09e93430dd23c4a006c5170301000600681850d420002006c00d11de016a000c00b005a00040b183e1001a016c007806505a2009421b8359023a005403883b8804b003c0058185005a00040b183e1001a016c032866b0f750006006805b0b9e003c0328001001600b409b8127264a025c34c863d068607d40c2825b037e2fc2006c00b0e5e1d3c01683e5001e01941e38001001a0b141c18185004a058c43a87bb086e0d6408e8015011e054c33786c70e3a040432e8252804b003416281850d3e00041c1800b005a003c03283c70e760fdc16e8145027a476c2e087b70276025c06581b70b0a1542006c00b0e5e003c00082d1001a058c100814500d90036007800b014a00b403283c70e59002e015805b0d3a00f40b1800b001e0b3c0668065014a199c3cd88472415002e015800b004a024401e816300b60fc404c801b05aa00340bf83cd0b86064c1c4866f009a095c03290ab06ca061424d83a70945))) (q (q (ReplayFast.packedGroup 5 0x114c012803f005f1c5400640258042008e00b8023005e005c04b80990012114c007807f0e2a014c768804700a6003c711817102ee37a46d8805d006e426c012906a805f00bc00780970132002422980951e223bbc07484f31b0500be00b80238016003c249848f01e9005e00b800f1df5005e04b80990012114c0078017000a23e4018401d8132438a00bc017012e003c00f8086802f003c9b44009801e00747fe8009004600bc2fb809700663e7c7ce84450026005c7b680e909e63622019c00f003a3ff40048023005e17dc04b8f0f088a00c600980a0805f3c2c35a8f1080470074005800f0cc2243401180490061008e3138009001e3c3a004c01d0bee002c04c8097001e0014009802f01161984316890d0cda1c5405480310036014c0048047009a06949cb89db2766008c6eb403181321404001809b015d007600e80d2805f0144025401d803a433a016c0d51ff9008600e80390d5d007e0058097014d004e005809700c1002e04b80ef0042004c06080b100163b7c0064013802602cc05f80ad004203bc04c8097005a0034817914900e6007a016c0b3004203bc04b8d431f1e013c7aa4017802e3db47a1804f1a59004e0778097001602d438a80132292063c04f8046802703bc0108097002500ae00e86ae801700840778097001e002a00bc01700be01a4693402980fa02d2010c495012e02648ad800f102217e404085f701de0082013c0c10192149c03e40219df610f468680bf00d2316404e8ee70182157403d4015812e005200bcd4700c63d62006cf550122350a005c0ab1df5001605b8027005602cca0080050016003438a8015004206848bb80550d42004672780311bb100368ba802b001e02c4005802d00fa004400b800d0a5e009c0598005007e14ec009c00f00fd0036015800b0022005c01380b3000a1a4c0148e5f00421c5438781b90cf600fc063800f0282003405c81e300b1002e007802b0022005c0588693018e03bc02980e900ba011401493970066004c042800b005e06da019c02b01d2003c07780b301621a4c03e80570cf21a340618632802f02c400b810d24aa01f2008c02b0162004407481b28023009c01580b3000a02dca0080b1001e45d4016807d007a00cc2978035002214ec3138020802300d445c80210e1202dc0108715031e068400880a3089600742a34033804e00ac0598005005215ac72f8709004100160078693018e23e42368469205a00b4014800500d6157400f818f031a0e14036402b801e23e421a802a805f0eb403c402b806600bc0154033808241a2017c8f90d26189c38487150e1e06e43468213005e19cc22b805b00ca) (ReplayFast.packedGroup 3 0x405f8097001e005402380bd016a00149b380108007000406a802a8003002c04c8097001e002422980170046000400182bb011a0e34465801f020a03d40068019016e0934357804301b9000e04b8017004600040058099001e000c05680c5019a036c0039059003603a411c804d0106042406780288037008c00f800b01b603140638097002e0004004809908a6003c07a8019005e029200cd125055e03443574003808e025c00b80230002002400e800b004a050c74d827f2082008c01080970046002400e809908a6006c04b80170046000406c80990012114c00180190376024a012c023003e025c00b80090132)) (q (ReplayFast.packedGroup 2 0x14883800f148e4da400280970132000c01d8457005a0002002c097001e022c00180e9001e032c01083f700aa202c6c040038016025c00780f5000601fc000800b0132025c0078013022a180446180268007000c00780050c5618c49b440058132025c45c8001007e001405f80bd0e2a02d2002c0990006) (q (ReplayFast.packedGroup 1 0x600080d70055000600080bf0016026404b800f000603a40028013022a45fc02985f70182149c860890100ee115c08288e511764f02002c0030132) (ReplayFast.packedGroup 0 0x2015400786a11dfd)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28923 : (runProg 6 (evenMask 217) (s28923,get4 s28923 0) p28923).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4473 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6265 := (m.poolC false [10, 43] [12] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6455 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6463 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6475 := (m.poolC false [23, 53] [60] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6479 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6629 := (m.poolC false [43, 51] [12] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 54] [12] 0 0 (by decide))
  have Z6639 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6679 := (m.poolC false [53, 57] [60] 0 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h24 h39 h44 h56 h62 h64 h72 h79 h80 h103 h108 h120 h124 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s28923 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3758,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z970,Z5128,Z970,Z970⟩,⟨Z1606,Z6148,Z1606,Z1606⟩,⟨(R u113 Z2511 113),(R Z7401 u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u72 Z174 72),Z4155,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1134,(R (R Z5417 u62 62) u126 126),Z1134,Z1134⟩,⟨Z1830,Z6556,Z1830,Z1830⟩,⟨Z2734,Z7518,Z2734,Z2734⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4583 u62 62) u126 126),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1347,(R (R Z5540 u62 62) u126 126),Z1347,Z1347⟩,⟨Z2030,Z6813,Z2030,Z2030⟩,⟨Z3044,(R (R (R Z7670 u24 24) u44 44) u108 108),Z3044,Z3044⟩⟩,⟨⟨(R Z590 u44 44),Z4979,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1453,Z5697,Z1453,Z1453⟩,⟨(R u45 Z2310 45),(R (R (R Z7111 u24 24) u44 44) u108 108),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3489,Z7808,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3823,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1003,(R (R Z5163 u62 62) u126 126),Z1003,Z1003⟩,⟨Z1654,(R Z6316 u80 80),Z1654,Z1654⟩,⟨(R u49 Z2530 49),(R (R Z7426 u24 24) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z244 u77 77),Z4294,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R Z1172 u24 24),Z5442,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1867,(R (R Z6639 u44 44) u108 108),Z1867,Z1867⟩,⟨(R u56 (R u39 Z2797 39) 56),(R Z7575 u24 24),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨Z488,Z4674,Z488,Z488⟩,⟨Z1369,Z5580,Z1369,Z1369⟩,⟨(R u45 Z2084 45),(R Z6838 u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3105,Z7699,Z3105,Z3105⟩⟩,⟨⟨Z695,(R (R Z5010 u62 62) u126 126),Z695,Z695⟩,⟨(R u29 Z1476 29),Z5738,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2333 45),(R (R Z7201 u64 64) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3559,(R Z7845 u64 64),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3881,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1029,(R (R Z5325 u62 62) u126 126),Z1029,Z1029⟩,⟨Z1729,(R (R Z6424 u44 44) u108 108),Z1729,Z1729⟩,⟨(R u49 Z2578 49),(R (R (R Z7454 u44 44) u80 80) u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u72 Z289 72),(R (R Z4413 u62 62) u126 126),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u72 Z1230 72),(R (R Z5471 u62 62) u126 126),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z1943,(R (R Z6741 u44 44) u108 108),Z1943,Z1943⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R (R Z7617 u44 44) u64 64) u108 108),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨Z507,Z4906,Z507,Z507⟩,⟨Z1406,Z5616,Z1406,Z1406⟩,⟨Z2182,(R (R Z6867 u44 44) u108 108),Z2182,Z2182⟩,⟨Z3260,(R (R Z7734 u44 44) u108 108),Z3260,Z3260⟩⟩,⟨⟨Z796,Z5075,Z796,Z796⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5796,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 Z2394 45),Z7248,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4086,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1077 93),Z5364,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u39 Z1771 39),(R Z6477 u24 24),(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨Z2628,(R (R Z7494 u44 44) u108 108),Z2628,Z2628⟩⟩,⟨⟨(R u72 Z380 72),Z4494,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u93 Z1287 93),Z5515,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1973,(R Z6788 u80 80),Z1973,Z1973⟩,⟨(R u124 Z2988 124),(R Z7648 u24 24),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u79 Z555 79),Z4953,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1427,Z5658,Z1427,Z1427⟩,⟨Z2233,(R Z6973 u24 24),Z2233,Z2233⟩,⟨Z3352,(R (R Z7776 u44 44) u108 108),Z3352,Z3352⟩⟩,⟨⟨Z921,Z5104,Z921,Z921⟩,⟨(R u29 Z1554 29),Z5992,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2475,(R (R (R Z7300 u44 44) u80 80) u108 108),Z2475,Z2475⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3762,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z983,(R (R Z5136 u62 62) u126 126),Z983,Z983⟩,⟨(R (R Z1628 u24 24) u64 64),Z6184,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2515 113),(R Z7408 u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z181,Z4170,Z181,Z181⟩,⟨Z1140,Z5424,Z1140,Z1140⟩,⟨Z1845,Z6584,Z1845,Z1845⟩,⟨(R u56 Z2747 56),(R (R Z7539 u44 44) u108 108),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨(R u65 Z441 65),Z4600,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1351,(R (R Z5549 u62 62) u126 126),Z1351,Z1351⟩,⟨(R u39 Z2035 39),(R Z6819 u24 24),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u124 Z3083 124),(R Z7675 u24 24),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z605,Z4986,Z605,Z605⟩,⟨(R u124 Z1457 124),Z5710,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 Z2315 109),(R Z7162 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3498,(R Z7816 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3830,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1016,Z5177,Z1016,Z1016⟩,⟨(R Z1658 u80 80),(R Z6333 u80 80),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2550 113),(R (R Z7430 u24 24) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z264,Z4318,Z264,Z264⟩,⟨Z1181,Z5448,Z1181,Z1181⟩,⟨Z1871,(R (R (R Z6652 u44 44) u64 64) u108 108),Z1871,Z1871⟩,⟨(R (R Z2834 u103 103) u120 120),Z7583,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z495,Z4692,Z495,Z495⟩,⟨Z1381,Z5591,Z1381,Z1381⟩,⟨(R u109 Z2115 109),Z6848,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7707,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z5022,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u29 Z1481 29),Z5746,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u109 Z2356 109),(R (R Z7220 u44 44) u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3574⟩⟩,⟨⟨⟨Z87,Z3885,Z87,Z87⟩,⟨Z1034,Z5342,Z1034,Z1034⟩,⟨Z1749,(R Z6449 u24 24),Z1749,Z1749⟩,⟨(R u49 Z2590 49),(R Z7464 u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z298,Z4419,Z298,Z298⟩,⟨Z1238,(R (R Z5479 u62 62) u126 126),Z1238,Z1238⟩,⟨Z1948,Z6756,Z1948,Z1948⟩,⟨(R u113 Z2928 113),(R Z7626 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z511,Z4910,Z511,Z511⟩,⟨Z1410,Z5632,Z1410,Z1410⟩,⟨(R Z2186 u108 108),Z6874,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3297 124),(R Z7747 u64 64),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5086 u62 62) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1503 29),Z5806,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 (R u79 Z2412 79) 109),(R (R Z7258 u44 44) u108 108),(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4104,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1095,(R (R Z5371 u62 62) u126 126),Z1095,Z1095⟩,⟨(R Z1812 u103 103),Z6500,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u124 Z2663 124),(R Z7501 u24 24),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u72 Z386 72),Z4519,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1307,Z5521,Z1307,Z1307⟩,⟨(R u39 Z1978 39),Z6793,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨Z3018,(R Z7654 u24 24),Z3018,Z3018⟩⟩,⟨⟨Z565,Z4960,Z565,Z565⟩,⟨Z1441,Z5665,Z1441,Z1441⟩,⟨(R Z2238 u108 108),Z6987,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3386,(R (R Z7780 u44 44) u108 108),Z3386,Z3386⟩⟩,⟨⟨Z927,Z5110,Z927,Z927⟩,⟨(R u29 Z1566 29),(R (R Z6004 u44 44) u108 108),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R (R Z7336 u24 24) u44 44) u108 108),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3771,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z988,Z5141,Z988,Z988⟩,⟨(R (R Z1632 u24 24) u64 64),Z6228,(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨(R u113 Z2519 113),(R Z7415 u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u72 Z186 72),(R (R Z4184 u62 62) u126 126),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1145,Z5430,Z1145,Z1145⟩,⟨Z1851,(R Z6600 u64 64),Z1851,Z1851⟩,⟨(R Z2783 u120 120),(R Z7556 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z459,Z4619,Z459,Z459⟩,⟨Z1355,(R (R Z5557 u62 62) u126 126),Z1355,Z1355⟩,⟨(R u56 Z2044 56),(R Z6826 u24 24),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u124 Z3091 124),(R (R Z7684 u24 24) u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4996,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 Z1468 29),Z5718,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2320 109),(R Z7188 u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3531,(R (R Z7823 u44 44) u108 108),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3852,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1021,(R (R Z5185 u62 62) u126 126),Z1021,Z1021⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6360,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2554 113),(R (R (R Z7437 u44 44) u80 80) u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u72 Z276 72),(R (R Z4362 u62 62) u126 126),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1195,Z5454,Z1195,Z1195⟩,⟨(R u109 Z1905 109),Z6677,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2838 u103 103) u120 120),(R (R Z7598 u44 44) u108 108),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z499,(R (R Z4704 u62 62) u126 126),Z499,Z499⟩,⟨Z1385,Z5597,Z1385,Z1385⟩,⟨Z2136,Z6857,Z2136,Z2136⟩,⟨(R Z3232 u64 64),(R (R Z7714 u44 44) u108 108),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z5042,(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u93 Z1486 93),Z5769,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2362 109),(R (R (R Z7231 u24 24) u44 44) u108 108),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3581⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4052,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1038,(R (R Z5350 u62 62) u126 126),Z1038,Z1038⟩,⟨Z1756,(R Z6456 u24 24),Z1756,Z1756⟩,⟨(R u113 Z2604 113),(R (R (R Z7472 u44 44) u80 80) u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),Z4450,(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨(R Z1249 u120 120),Z5493,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z1960,(R (R Z6772 u44 44) u108 108),Z1960,Z1960⟩,⟨Z2966,(R (R (R Z7636 u24 24) u44 44) u108 108),Z2966,Z2966⟩⟩,⟨⟨Z541,Z4915,Z541,Z541⟩,⟨Z1414,Z5642,Z1414,Z1414⟩,⟨Z2203,(R (R Z6934 u24 24) u80 80),Z2203,Z2203⟩,⟨Z3319,(R (R Z7751 u44 44) u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5091,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1527 93),Z5842,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2435,Z7267,Z2435,Z2435⟩,Z3672⟩⟩,⟨⟨⟨Z161,Z4118,Z161,Z161⟩,⟨(R Z1117 u24 24),(R (R Z5380 u62 62) u126 126),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1817 u103 103),Z6533,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2677 u120 120),(R Z7507 u24 24),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u72 Z395 72),(R (R Z4545 u62 62) u126 126),(R u72 Z395 72),(R u72 Z395 72)⟩,⟨Z1325,Z5527,Z1325,Z1325⟩,⟨(R u39 Z1989 39),Z6800,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u124 Z3029 124),(R (R (R Z7660 u24 24) u44 44) u108 108),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z571,Z4967,Z571,Z571⟩,⟨Z1445,Z5671,Z1445,Z1445⟩,⟨(R u45 Z2298 45),(R (R Z7009 u44 44) u108 108),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3451,(R Z7793 u64 64),Z3451,Z3451⟩⟩,⟨⟨Z933,Z5116,Z933,Z933⟩,⟨(R u93 (R u79 Z1582 79) 93),(R Z6056 u24 24),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u49 Z2494 49),Z7373,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3794,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z993,(R (R Z5155 u62 62) u126 126),Z993,Z993⟩,⟨Z1645,(R Z6300 u80 80),Z1645,Z1645⟩,⟨(R u49 Z2524 49),(R (R Z7422 u64 64) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4266,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1167,Z5436,Z1167,Z1167⟩,⟨Z1860,(R (R Z6629 u44 44) u108 108),Z1860,Z1860⟩,⟨Z2787,(R (R (R Z7571 u24 24) u44 44) u108 108),Z2787,Z2787⟩⟩,⟨⟨Z472,(R (R Z4667 u62 62) u126 126),Z472,Z472⟩,⟨Z1359,Z5571,Z1359,Z1359⟩,⟨(R u72 Z2071 72),(R (R Z6832 u44 44) u108 108),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u124 (R Z3101 u108 108) 124),(R (R Z7690 u44 44) u108 108),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨Z671,Z5003,Z671,Z671⟩,⟨(R u29 Z1472 29),Z5724,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R (R (R Z7195 u44 44) u80 80) u108 108),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3539,(R (R (R Z7831 u44 44) u64 64) u108 108),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3866,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1025,Z5317,Z1025,Z1025⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6403 u24 24),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2558 113),(R Z7445 u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u72 Z285 72),Z4367,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1199,Z5459,Z1199,Z1199⟩,⟨Z1931,(R Z6700 u64 64),Z1931,Z1931⟩,⟨(R u56 Z2846 56),Z7608,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z503,(R (R Z4730 u62 62) u126 126),Z503,Z503⟩,⟨Z1396,Z5603,Z1396,Z1396⟩,⟨Z2170,(R (R Z6863 u44 44) u108 108),Z2170,Z2170⟩,⟨Z3237,(R Z7726 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z5050,(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u93 Z1492 93),(R (R Z5777 u62 62) u126 126),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2383 45),(R (R Z7237 u24 24) u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4070,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1042,Z5357,Z1042,Z1042⟩,⟨Z1762,(R (R (R Z6468 u24 24) u44 44) u108 108),Z1762,Z1762⟩,⟨(R u113 Z2614 113),(R (R Z7485 u64 64) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u72 Z332 72),Z4470,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u29 Z1261 29),(R (R Z5501 u62 62) u126 126),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1968,(R Z6782 u80 80),Z1968,Z1968⟩,⟨(R u124 Z2975 124),(R Z7641 u24 24),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u79 Z545 79),Z4943,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1419,Z5653,Z1419,Z1419⟩,⟨(R Z2212 u44 44),(R Z6941 u80 80),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3333,(R Z7758 u64 64),Z3333,Z3333⟩⟩,⟨⟨Z905,Z5097,Z905,Z905⟩,⟨(R u93 Z1532 93),(R (R Z5868 u62 62) u126 126),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2459 u64 64),(R (R Z7274 u44 44) u108 108),(R Z2459 u64 64),(R Z2459 u64 64)⟩,Z3680⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4138,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1125,(R (R Z5406 u62 62) u126 126),Z1125,Z1125⟩,⟨Z1822,(R (R Z6541 u44 44) u108 108),Z1822,Z1822⟩,⟨(R u113 Z2713 113),(R (R Z7511 u24 24) u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z4551,(R (R u72 Z403 72) u80 80),(R (R u72 Z403 72) u80 80)⟩,⟨Z1341,Z5533,Z1341,Z1341⟩,⟨(R u39 Z2000 39),(R Z6806 u24 24),(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R u124 Z3033 124),(R (R Z7666 u24 24) u64 64),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z579,Z4973,Z579,Z579⟩,⟨(R u124 Z1449 124),Z5687,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2303 45),Z7027,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3458,(R (R Z7800 u44 44) u108 108),Z3458,Z3458⟩⟩,⟨⟨Z943,Z5121,Z943,Z943⟩,⟨(R u93 Z1592 93),Z6092,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2507 113),(R Z7391 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3759,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z971,Z5129,Z971,Z971⟩,⟨Z1612,Z6152,Z1612,Z1612⟩,⟨(R u113 Z2512 113),(R (R (R Z7404 u44 44) u80 80) u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u72 Z178 72),Z4162,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1135,Z5419,Z1135,Z1135⟩,⟨Z1831,(R (R Z6573 u44 44) u108 108),Z1831,Z1831⟩,⟨(R u56 Z2737 56),(R Z7521 u64 64),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z429,(R (R Z4584 u62 62) u126 126),Z429,Z429⟩,⟨Z1348,Z5541,Z1348,Z1348⟩,⟨(R u39 Z2031 39),Z6814,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z3051,(R (R (R Z7671 u24 24) u44 44) u108 108),Z3051,Z3051⟩⟩,⟨⟨Z593,Z4982,Z593,Z593⟩,⟨(R u124 Z1454 124),(R (R Z5700 u62 62) u126 126),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u45 Z2312 45),(R (R Z7117 u24 24) u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3493,Z7809,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z35,Z3826,Z35,Z35⟩,⟨Z1004,Z5164,Z1004,Z1004⟩,⟨(R Z1655 u80 80),(R (R (R Z6321 u44 44) u80 80) u108 108),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2531 49),(R (R (R (R Z7427 u24 24) u44 44) u80 80) u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z247,(R (R Z4306 u62 62) u126 126),Z247,Z247⟩,⟨(R Z1173 u24 24),Z5443,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z1868 u108 108),(R (R Z6640 u44 44) u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u39 Z2807 39),(R (R Z7577 u24 24) u64 64),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z489,(R (R Z4686 u62 62) u126 126),Z489,Z489⟩,⟨Z1370,(R (R Z5586 u62 62) u126 126),Z1370,Z1370⟩,⟨(R u45 Z2089 45),Z6840,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7700,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z696,Z5011,Z696,Z696⟩,⟨(R u29 Z1477 29),(R (R Z5741 u62 62) u126 126),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2334 45),(R Z7203 u24 24),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3564,(R Z7850 u64 64),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3882,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1030,Z5335,Z1030,Z1030⟩,⟨Z1730,Z6432,Z1730,Z1730⟩,⟨(R u49 Z2579 49),(R (R Z7460 u64 64) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z290,(R (R Z4414 u62 62) u126 126),Z290,Z290⟩,⟨Z1232,Z5472,Z1232,Z1232⟩,⟨Z1945,(R Z6749 u80 80),Z1945,Z1945⟩,⟨(R u49 Z2895 49),Z7618,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z508,Z4907,Z508,Z508⟩,⟨Z1407,Z5618,Z1407,Z1407⟩,⟨(R Z2183 u108 108),(R (R (R Z6868 u44 44) u64 64) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3261,(R Z7740 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R (R Z799 u8 8) u15 15),Z5077,(R (R Z799 u8 8) u15 15),(R (R Z799 u8 8) u15 15)⟩,⟨Z1500,(R (R Z5800 u62 62) u126 126),Z1500,Z1500⟩,⟨(R u45 (R u39 Z2396 39) 45),Z7249,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4094,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1082 93),Z5366,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u39 Z1782 39),(R Z6479 u24 24),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u56 Z2647 56),Z7495,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u72 Z382 72),(R (R Z4506 u62 62) u126 126),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u93 Z1292 93),Z5516,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1974,(R Z6789 u80 80),Z1974,Z1974⟩,⟨(R Z2997 u126 126),(R (R Z7651 u24 24) u64 64),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u79 Z556 79),Z4955,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1430,(R (R Z5661 u62 62) u126 126),Z1430,Z1430⟩,⟨Z2235,(R (R (R Z6975 u24 24) u44 44) u108 108),Z2235,Z2235⟩,⟨Z3353,(R (R Z7777 u44 44) u108 108),Z3353,Z3353⟩⟩,⟨⟨Z923,Z5106,Z923,Z923⟩,⟨(R u29 Z1555 29),Z5996,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2482 u108 108),(R Z7303 u80 80),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z984,Z5137,Z984,Z984⟩,⟨(R Z1629 u64 64),Z6192,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2516 113),(R (R Z7410 u64 64) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z182,Z4172,Z182,Z182⟩,⟨Z1142,Z5425,Z1142,Z1142⟩,⟨Z1847,Z6588,Z1847,Z1847⟩,⟨(R u56 Z2750 56),(R (R Z7546 u44 44) u108 108),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4614 u62 62) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1352,Z5550,Z1352,Z1352⟩,⟨(R u56 (R u39 Z2036 39) 56),(R Z6820 u24 24),(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u124 Z3085 124),(R (R Z7677 u24 24) u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4989 u62 62) u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u124 Z1458 124),Z5712,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2316 109),Z7163,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3500,(R (R Z7818 u44 44) u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3843,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1017,Z5178,Z1017,Z1017⟩,⟨Z1659,(R Z6335 u80 80),Z1659,Z1659⟩,⟨(R u113 Z2551 113),(R (R Z7431 u24 24) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z265,Z4322,Z265,Z265⟩,⟨Z1184,Z5449,Z1184,Z1184⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6656,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R Z2835 u120 120),Z7584,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z496,(R (R Z4701 u62 62) u126 126),Z496,Z496⟩,⟨Z1382,Z5592,Z1382,Z1382⟩,⟨(R u109 Z2116 109),(R (R Z6849 u44 44) u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7708,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R (R Z5027 u62 62) u126 126),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u29 Z1483 29),(R (R Z5752 u62 62) u126 126),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2357 109),(R Z7227 u24 24),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3886,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1035,Z5345,Z1035,Z1035⟩,⟨Z1751,(R Z6451 u24 24),Z1751,Z1751⟩,⟨(R u49 Z2591 49),(R (R Z7467 u64 64) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z300,Z4420,Z300,Z300⟩,⟨(R u72 Z1239 72),Z5480,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨Z1950,(R (R Z6757 u44 44) u108 108),Z1950,Z1950⟩,⟨(R u113 Z2933 113),Z7628,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z512,Z4911,Z512,Z512⟩,⟨Z1411,(R (R Z5636 u62 62) u126 126),Z1411,Z1411⟩,⟨Z2187,(R Z6877 u64 64),Z2187,Z2187⟩,⟨Z3300,(R (R Z7748 u44 44) u108 108),Z3300,Z3300⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5087,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1505 29),(R (R Z5809 u62 62) u126 126),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2420 109),Z7260,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4114 u62 62) u126 126),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1102,Z5372,Z1102,Z1102⟩,⟨(R Z1813 u103 103),(R (R Z6508 u44 44) u108 108),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u124 Z2668 124),(R Z7503 u24 24),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u72 Z389 72),Z4527,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1321,Z5523,Z1321,Z1321⟩,⟨(R u39 Z1983 39),(R Z6794 u24 24),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R Z3020 u60 60),(R Z7655 u24 24),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z566,Z4961,Z566,Z566⟩,⟨Z1442,Z5666,Z1442,Z1442⟩,⟨(R Z2239 u108 108),Z6988,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3401,(R (R (R Z7781 u44 44) u64 64) u108 108),Z3401,Z3401⟩⟩,⟨⟨Z930,(R (R Z5113 u62 62) u126 126),Z930,Z930⟩,⟨(R u29 Z1568 29),Z6008,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z7346 u44 44) u108 108),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3773,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z989,Z5142,Z989,Z989⟩,⟨Z1639,(R Z6231 u64 64),Z1639,Z1639⟩,⟨(R u113 Z2521 113),(R (R (R Z7416 u44 44) u80 80) u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z187,Z4187,Z187,Z187⟩,⟨Z1146,Z5431,Z1146,Z1146⟩,⟨Z1854,(R (R Z6601 u44 44) u108 108),Z1854,Z1854⟩,⟨(R (R Z2784 u120 120) u126 126),(R Z7560 u64 64),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z460,Z4620,Z460,Z460⟩,⟨Z1356,Z5558,Z1356,Z1356⟩,⟨(R u56 Z2047 56),(R (R Z6828 u24 24) u64 64),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u124 Z3093 124),(R (R Z7687 u24 24) u64 64),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4997,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1469 29),Z5719,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2322 109),(R Z7189 u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3534,(R (R Z7825 u44 44) u108 108),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3854,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1022,Z5186,Z1022,Z1022⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6376 u44 44) u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2555 113),(R Z7438 u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u72 Z277 72),(R (R Z4363 u62 62) u126 126),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1196,Z5455,Z1196,Z1196⟩,⟨(R u109 Z1906 109),Z6679,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2839 u103 103),Z7601,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z500,Z4705,Z500,Z500⟩,⟨Z1386,Z5599,Z1386,Z1386⟩,⟨Z2156,Z6858,Z2156,Z2156⟩,⟨(R Z3233 u64 64),(R (R (R Z7717 u44 44) u64 64) u108 108),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R Z5045 u62 62) u126 126),(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨(R u93 Z1488 93),(R (R Z5772 u62 62) u126 126),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2364 109),(R Z7232 u24 24),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3582⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4058,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1039,Z5351,Z1039,Z1039⟩,⟨Z1759,(R Z6460 u24 24),Z1759,Z1759⟩,⟨(R u113 Z2605 113),(R (R (R (R Z7473 u44 44) u64 64) u80 80) u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),(R (R Z4462 u62 62) u126 126),(R u79 (R u72 Z328 72) 79),(R u79 (R u72 Z328 72) 79)⟩,⟨Z1254,Z5494,Z1254,Z1254⟩,⟨Z1962,Z6775,Z1962,Z1962⟩,⟨(R (R Z2969 u60 60) u62 62),(R Z7637 u24 24),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨Z542,(R (R Z4919 u62 62) u126 126),Z542,Z542⟩,⟨Z1415,(R (R Z5645 u62 62) u126 126),Z1415,Z1415⟩,⟨Z2209,(R Z6935 u80 80),Z2209,Z2209⟩,⟨Z3320,(R (R Z7752 u44 44) u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5093,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1528 93),(R (R Z5852 u62 62) u126 126),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2456 u44 44) u64 64),Z7268,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3675⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4120,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1119 u24 24),Z5385,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1818,Z6535,Z1818,Z1818⟩,⟨Z2681,(R Z7508 u24 24),Z2681,Z2681⟩⟩,⟨⟨(R u72 Z398 72),(R (R Z4546 u62 62) u126 126),(R u72 Z398 72),(R u72 Z398 72)⟩,⟨Z1327,(R (R Z5530 u62 62) u126 126),Z1327,Z1327⟩,⟨(R u39 Z1996 39),Z6801,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u124 Z3030 124),(R Z7662 u24 24),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z573,Z4968,Z573,Z573⟩,⟨(R u124 Z1446 124),Z5673,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2299 45),(R (R Z7017 u44 44) u108 108),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3452,(R (R Z7797 u44 44) u108 108),Z3452,Z3452⟩⟩,⟨⟨Z934,Z5117,Z934,Z934⟩,⟨(R u93 Z1583 93),Z6068,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2496 49),(R (R Z7379 u44 44) u108 108),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3797,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z997,Z5156,Z997,Z997⟩,⟨Z1647,(R (R Z6303 u24 24) u80 80),Z1647,Z1647⟩,⟨(R u49 Z2525 49),(R (R Z7423 u24 24) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4270,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1169 u24 24),Z5437,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1863,(R (R Z6632 u44 44) u108 108),Z1863,Z1863⟩,⟨(R u56 (R u39 Z2790 39) 56),(R Z7572 u24 24),(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨Z475,(R (R Z4668 u62 62) u126 126),Z475,Z475⟩,⟨Z1360,(R (R Z5575 u62 62) u126 126),Z1360,Z1360⟩,⟨(R u72 Z2074 72),Z6833,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7691,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z682,Z5005,Z682,Z682⟩,⟨(R u29 Z1473 29),Z5732,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2329,(R Z7197 u80 80),Z2329,Z2329⟩,⟨Z3540,Z7833,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3868,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1026,Z5318,Z1026,Z1026⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6404 u24 24),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2575,(R (R (R Z7446 u44 44) u80 80) u108 108),Z2575,Z2575⟩⟩,⟨⟨(R u72 Z286 72),Z4368,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1200,(R (R Z5462 u62 62) u126 126),Z1200,Z1200⟩,⟨Z1936,(R (R Z6724 u44 44) u108 108),Z1936,Z1936⟩,⟨(R u56 Z2852 56),(R Z7611 u64 64),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z504,(R (R Z4731 u62 62) u126 126),Z504,Z504⟩,⟨Z1400,(R (R Z5606 u62 62) u126 126),Z1400,Z1400⟩,⟨Z2171,(R (R Z6864 u44 44) u108 108),Z2171,Z2171⟩,⟨Z3246,Z7728,Z3246,Z3246⟩⟩,⟨⟨Z789,(R (R Z5056 u62 62) u126 126),Z789,Z789⟩,⟨(R u93 Z1493 93),(R (R Z5781 u62 62) u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z7241 u44 44) u108 108),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4074,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u29 Z1044 29),Z5358,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1763,(R Z6472 u24 24),Z1763,Z1763⟩,⟨(R u113 Z2615 113),(R (R Z7487 u64 64) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),Z4473,(R u79 (R u72 Z334 72) 79),(R u79 (R u72 Z334 72) 79)⟩,⟨Z1278,Z5502,Z1278,Z1278⟩,⟨Z1969,(R Z6785 u80 80),Z1969,Z1969⟩,⟨(R u124 Z2976 124),(R Z7643 u24 24),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z546,Z4947,Z546,Z546⟩,⟨Z1421,Z5654,Z1421,Z1421⟩,⟨(R Z2214 u44 44),(R Z6942 u80 80),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3335,(R (R Z7769 u44 44) u108 108),Z3335,Z3335⟩⟩,⟨⟨Z906,(R (R Z5100 u62 62) u126 126),Z906,Z906⟩,⟨(R u93 Z1534 93),Z5902,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2460 u44 44) u64 64),(R (R (R Z7277 u44 44) u64 64) u108 108),(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩,Z3682⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4146,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1128,Z5407,Z1128,Z1128⟩,⟨Z1824,(R (R Z6544 u44 44) u108 108),Z1824,Z1824⟩,⟨(R u113 Z2714 113),(R (R Z7515 u44 44) u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),Z4555,(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨Z1342,Z5535,Z1342,Z1342⟩,⟨(R u39 Z2001 39),Z6807,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u124 Z3034 124),(R (R (R Z7667 u24 24) u44 44) u108 108),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z582,Z4974,Z582,Z582⟩,⟨Z1450,(R (R Z5691 u62 62) u126 126),Z1450,Z1450⟩,⟨(R u45 Z2305 45),(R Z7030 u64 64),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3471,(R (R Z7801 u44 44) u108 108),Z3471,Z3471⟩⟩,⟨⟨Z959,(R (R Z5125 u62 62) u126 126),Z959,Z959⟩,⟨(R u93 (R u79 Z1593 79) 93),(R Z6099 u64 64),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u113 Z2508 113),(R Z7398 u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3760,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z979,Z5131,Z979,Z979⟩,⟨Z1618,Z6156,Z1618,Z1618⟩,⟨(R u113 Z2513 113),(R Z7405 u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u72 Z179 72),Z4163,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1136,Z5420,Z1136,Z1136⟩,⟨Z1834,(R (R Z6576 u44 44) u108 108),Z1834,Z1834⟩,⟨(R u56 Z2738 56),(R (R Z7524 u44 44) u108 108),(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨(R u65 Z434 65),Z4588,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1349,Z5542,Z1349,Z1349⟩,⟨(R u39 Z2032 39),(R Z6817 u64 64),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u124 Z3079 124),(R (R (R (R Z7672 u24 24) u44 44) u64 64) u108 108),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z594,Z4984,Z594,Z594⟩,⟨(R u124 Z1455 124),(R (R Z5707 u62 62) u126 126),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2313 109),(R (R Z7130 u44 44) u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3495,(R Z7811 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3827,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1005,Z5172,Z1005,Z1005⟩,⟨(R Z1656 u80 80),(R (R (R Z6323 u44 44) u80 80) u108 108),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2532 49),(R (R Z7428 u24 24) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z255,(R (R Z4308 u62 62) u126 126),Z255,Z255⟩,⟨Z1175,Z5445,Z1175,Z1175⟩,⟨(R Z1869 u108 108),(R (R Z6644 u44 44) u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2828,(R (R Z7581 u44 44) u108 108),Z2828,Z2828⟩⟩,⟨⟨Z491,(R (R Z4687 u62 62) u126 126),Z491,Z491⟩,⟨Z1375,Z5587,Z1375,Z1375⟩,⟨(R u45 Z2090 45),(R (R Z6841 u44 44) u108 108),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7701,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z714,(R (R Z5019 u62 62) u126 126),Z714,Z714⟩,⟨(R u29 Z1478 29),Z5742,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 Z2336 45),(R (R Z7208 u44 44) u108 108),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3883,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1031,(R (R Z5338 u62 62) u126 126),Z1031,Z1031⟩,⟨Z1735,Z6440,Z1735,Z1735⟩,⟨(R u49 Z2588 49),(R (R (R Z7461 u44 44) u80 80) u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z291,(R (R Z4415 u62 62) u126 126),Z291,Z291⟩,⟨(R u72 Z1233 72),Z5474,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z1946,Z6754,Z1946,Z1946⟩,⟨(R u49 Z2908 49),(R Z7622 u64 64),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z509,Z4908,Z509,Z509⟩,⟨Z1408,Z5620,Z1408,Z1408⟩,⟨(R Z2184 u108 108),Z6869,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3263,(R (R Z7741 u44 44) u108 108),Z3263,Z3263⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5078,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1501 29),Z5801,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2409 109),(R (R Z7250 u44 44) u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4098,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1083 93),Z5367,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u39 Z1783 39),(R Z6480 u24 24),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R Z2652 u60 60),Z7496,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u72 Z383 72),(R (R Z4507 u62 62) u126 126),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u93 Z1293 93),(R (R Z5519 u62 62) u126 126),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1975,(R Z6790 u80 80),Z1975,Z1975⟩,⟨Z2999,(R Z7652 u24 24),Z2999,Z2999⟩⟩,⟨⟨(R u79 Z557 79),Z4956,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1437 u60 60),Z5662,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R Z2236 u108 108),(R Z6980 u24 24),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3357,(R (R Z7778 u44 44) u108 108),Z3357,Z3357⟩⟩,⟨⟨Z924,Z5108,Z924,Z924⟩,⟨(R u29 Z1557 29),Z6000,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z7305 u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3764,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z985,Z5138,Z985,Z985⟩,⟨(R (R Z1630 u24 24) u64 64),(R (R Z6208 u44 44) u108 108),(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R u113 Z2517 113),(R (R Z7411 u24 24) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u72 Z184 72),(R (R Z4182 u62 62) u126 126),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1143,Z5426,Z1143,Z1143⟩,⟨Z1848,Z6596,Z1848,Z1848⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R (R Z7551 u44 44) u64 64) u108 108),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4615 u62 62) u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1353,Z5552,Z1353,Z1353⟩,⟨(R u56 (R u39 Z2038 39) 56),(R (R (R Z6822 u24 24) u44 44) u108 108),(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u124 Z3087 124),(R Z7678 u24 24),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4990,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u124 Z1459 124),(R (R Z5715 u62 62) u126 126),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u109 Z2318 109),(R Z7166 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3527,(R (R Z7819 u44 44) u108 108),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3847,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1018,(R (R Z5181 u62 62) u126 126),Z1018,Z1018⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6352,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2552 113),(R (R (R Z7433 u24 24) u64 64) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z267,Z4346,Z267,Z267⟩,⟨Z1190,(R (R Z5452 u62 62) u126 126),Z1190,Z1190⟩,⟨(R u45 (R u39 Z1885 39) 45),Z6660,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7587 u64 64),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z497,(R (R Z4702 u62 62) u126 126),Z497,Z497⟩,⟨Z1383,Z5593,Z1383,Z1383⟩,⟨(R u109 Z2122 109),(R Z6855 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7711 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z5028,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u93 Z1484 93),(R (R Z5759 u62 62) u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2359 109),(R Z7229 u24 24),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3577⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3970,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1036,Z5346,Z1036,Z1036⟩,⟨Z1753,(R Z6452 u24 24),Z1753,Z1753⟩,⟨(R u113 Z2602 113),(R (R (R Z7468 u44 44) u80 80) u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u39 Z316 39),Z4426,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨(R u72 Z1241 72),Z5488,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z1954,Z6759,Z1954,Z1954⟩,⟨(R u113 Z2934 113),(R Z7629 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z522,Z4912,Z522,Z522⟩,⟨Z1412,Z5637,Z1412,Z1412⟩,⟨(R Z2188 u108 108),(R Z6880 u64 64),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3309 124),(R (R Z7749 u44 44) u108 108),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5089,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1506 29),(R (R Z5816 u62 62) u126 126),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 (R u79 Z2421 79) 109),Z7261,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4115 u62 62) u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1114,Z5373,Z1114,Z1114⟩,⟨(R Z1814 u103 103),Z6516,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u124 Z2669 124),(R (R (R Z7505 u24 24) u44 44) u108 108),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u72 Z391 72),Z4534,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1322,Z5525,Z1322,Z1322⟩,⟨(R u39 Z1984 39),Z6795,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u124 Z3026 124),(R Z7656 u24 24),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z567,(R (R Z4964 u62 62) u126 126),Z567,Z567⟩,⟨(R u124 Z1443 124),Z5667,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R Z2240 u108 108),(R (R Z6994 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3403,(R Z7786 u64 64),Z3403,Z3403⟩⟩,⟨⟨Z931,Z5114,Z931,Z931⟩,⟨(R u93 Z1580 93),Z6012,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2490 49),Z7349,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3774,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z991,(R (R Z5146 u62 62) u126 126),Z991,Z991⟩,⟨Z1641,(R (R Z6265 u44 44) u108 108),Z1641,Z1641⟩,⟨Z2522,(R Z7417 u80 80),Z2522,Z2522⟩⟩,⟨⟨Z191,Z4188,Z191,Z191⟩,⟨Z1147,Z5432,Z1147,Z1147⟩,⟨Z1856,(R (R Z6604 u44 44) u108 108),Z1856,Z1856⟩,⟨(R Z2785 u126 126),(R Z7563 u64 64),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z470,Z4651,Z470,Z470⟩,⟨Z1357,Z5566,Z1357,Z1357⟩,⟨Z2067,Z6829,Z2067,Z2067⟩,⟨(R u124 Z3096 124),Z7688,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z5000 u62 62) u126 126),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1470 29),Z5720,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2323 109),(R (R Z7190 u24 24) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3536,(R (R (R Z7826 u44 44) u64 64) u108 108),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3855,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1023,(R (R Z5192 u62 62) u126 126),Z1023,Z1023⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6384,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2556 113),(R Z7439 u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z281,(R (R Z4364 u62 62) u126 126),Z281,Z281⟩,⟨Z1197,Z5457,Z1197,Z1197⟩,⟨(R Z1920 u103 103),Z6680,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u56 Z2841 56),(R (R Z7605 u44 44) u108 108),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z501,Z4706,Z501,Z501⟩,⟨Z1389,Z5601,Z1389,Z1389⟩,⟨(R Z2158 u44 44),Z6859,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z3234 u64 64),Z7718,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),Z5046,(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨(R u93 Z1489 93),Z5773,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2381 u126 126),(R Z7233 u24 24),(R Z2381 u126 126),(R Z2381 u126 126)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4062,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1040,Z5352,Z1040,Z1040⟩,⟨Z1760,(R Z6463 u24 24),Z1760,Z1760⟩,⟨(R u113 Z2612 113),(R Z7479 u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u72 Z329 72),(R (R Z4463 u62 62) u126 126),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u29 Z1255 29),(R (R Z5497 u62 62) u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1963,(R Z6779 u80 80),Z1963,Z1963⟩,⟨(R Z2970 u60 60),(R Z7638 u24 24),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u79 Z543 79),Z4920,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1416,Z5646,Z1416,Z1416⟩,⟨(R Z2210 u44 44),(R Z6936 u80 80),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3325,(R (R (R Z7753 u44 44) u64 64) u108 108),Z3325,Z3325⟩⟩,⟨⟨Z883,Z5095,Z883,Z883⟩,⟨(R u93 Z1529 93),(R (R Z5855 u62 62) u126 126),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2457 u44 44),(R (R Z7272 u44 44) u108 108),(R Z2457 u44 44),(R Z2457 u44 44)⟩,Z3677⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4126,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1122,(R (R Z5388 u62 62) u126 126),Z1122,Z1122⟩,⟨Z1819,Z6536,Z1819,Z1819⟩,⟨Z2705,(R Z7509 u24 24),Z2705,Z2705⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),(R (R Z4547 u62 62) u126 126),(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨Z1328,Z5531,Z1328,Z1328⟩,⟨(R u39 Z1998 39),Z6802,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u124 Z3031 124),(R Z7663 u24 24),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z576,Z4970,Z576,Z576⟩,⟨Z1447,(R (R Z5678 u62 62) u126 126),Z1447,Z1447⟩,⟨(R u45 Z2300 45),(R (R (R Z7021 u44 44) u64 64) u108 108),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3454,(R (R Z7798 u44 44) u108 108),Z3454,Z3454⟩⟩,⟨⟨Z936,Z5118,Z936,Z936⟩,⟨(R u93 Z1590 93),(R (R Z6076 u44 44) u108 108),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2505 49),(R (R (R Z7382 u44 44) u64 64) u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3799,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z998,Z5158,Z998,Z998⟩,⟨Z1650,(R Z6307 u80 80),Z1650,Z1650⟩,⟨(R u49 Z2526 49),(R (R Z7424 u24 24) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4274,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1170 u24 24),Z5438,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z1865 u108 108),(R (R Z6636 u44 44) u108 108),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u56 (R u39 Z2795 39) 56),(R Z7573 u24 24),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨Z478,Z4671,Z478,Z478⟩,⟨Z1362,Z5576,Z1362,Z1362⟩,⟨(R (R Z2077 u103 103) u120 120),Z6834,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u124 (R Z3103 u108 108) 124),Z7692,(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨Z693,Z5006,Z693,Z693⟩,⟨(R u29 Z1474 29),(R (R Z5736 u62 62) u126 126),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2330 45),(R Z7198 u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3542,(R Z7836 u64 64),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3875,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1027,Z5320,Z1027,Z1027⟩,⟨Z1712,Z6408,Z1712,Z1712⟩,⟨(R u49 Z2576 49),(R Z7448 u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u72 Z287 72),Z4374,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1228,Z5463,Z1228,Z1228⟩,⟨Z1937,Z6726,Z1937,Z1937⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R Z7612 u44 44) u108 108),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨Z505,(R (R Z4732 u62 62) u126 126),Z505,Z505⟩,⟨Z1402,Z5607,Z1402,Z1402⟩,⟨Z2179,(R (R Z6865 u44 44) u108 108),Z2179,Z2179⟩,⟨Z3258,(R Z7729 u64 64),Z3258,Z3258⟩⟩,⟨⟨Z790,Z5073,Z790,Z790⟩,⟨(R u93 Z1495 93),Z5782,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2385 45),Z7243,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4078,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1070 93),(R (R Z5361 u62 62) u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1765,(R Z6475 u24 24),Z1765,Z1765⟩,⟨(R u113 Z2616 113),(R Z7489 u24 24),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4476,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u93 Z1281 93),(R (R Z5508 u62 62) u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1971,(R (R (R Z6786 u44 44) u80 80) u108 108),Z1971,Z1971⟩,⟨(R u124 Z2986 124),(R (R (R Z7645 u24 24) u44 44) u108 108),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4950 u62 62) u126 126),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1424,Z5656,Z1424,Z1424⟩,⟨Z2229,Z6954,Z2229,Z2229⟩,⟨Z3339,Z7770,Z3339,Z3339⟩⟩,⟨⟨Z907,Z5101,Z907,Z907⟩,⟨(R Z1552 u126 126),(R Z5983 u24 24),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R (R Z2461 u44 44) u64 64),Z7279,(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩,Z3683⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4147,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1132,(R (R Z5410 u62 62) u126 126),Z1132,Z1132⟩,⟨Z1825,Z6548,Z1825,Z1825⟩,⟨(R u113 Z2719 113),Z7516,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R u72 Z405 72) u80 80),Z4568,(R (R u72 Z405 72) u80 80),(R (R u72 Z405 72) u80 80)⟩,⟨Z1343,Z5536,Z1343,Z1343⟩,⟨(R u39 Z2002 39),(R (R Z6811 u44 44) u108 108),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u124 Z3035 124),(R (R (R Z7668 u24 24) u44 44) u108 108),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z586,(R (R Z4977 u62 62) u126 126),Z586,Z586⟩,⟨Z1451,Z5692,Z1451,Z1451⟩,⟨(R u45 Z2306 45),(R (R Z7070 u24 24) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3472,(R (R (R Z7802 u44 44) u64 64) u108 108),Z3472,Z3472⟩⟩,⟨⟨Z960,Z5126,Z960,Z960⟩,⟨(R u93 Z1594 93),Z6136,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2509 113),(R (R Z7399 u24 24) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3761,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z980,Z5132,Z980,Z980⟩,⟨(R Z1627 u24 24),Z6180,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2514 113),(R Z7407 u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u72 Z180 72),Z4164,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1139,Z5422,Z1139,Z1139⟩,⟨Z1837,Z6580,Z1837,Z1837⟩,⟨(R u56 Z2746 56),(R (R Z7532 u44 44) u108 108),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨(R u65 Z440 65),Z4596,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1350,Z5544,Z1350,Z1350⟩,⟨(R u56 (R u39 Z2033 39) 56),(R Z6818 u24 24),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u124 Z3080 124),(R Z7673 u24 24),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z599,Z4985,Z599,Z599⟩,⟨Z1456,Z5708,Z1456,Z1456⟩,⟨(R u109 Z2314 109),(R (R (R Z7157 u44 44) u64 64) u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3496,(R Z7814 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3829,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1009,(R (R Z5176 u62 62) u126 126),Z1009,Z1009⟩,⟨(R Z1657 u80 80),(R (R (R Z6324 u44 44) u80 80) u108 108),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2549 113),(R (R Z7429 u24 24) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z256,Z4314,Z256,Z256⟩,⟨Z1180,Z5447,Z1180,Z1180⟩,⟨(R Z1870 u108 108),(R (R Z6648 u44 44) u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2831,Z7582,Z2831,Z2831⟩⟩,⟨⟨Z492,(R (R Z4688 u62 62) u126 126),Z492,Z492⟩,⟨Z1380,Z5589,Z1380,Z1380⟩,⟨(R u109 Z2110 109),(R Z6847 u64 64),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7705 u44 44) u108 108),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z5020,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u29 Z1479 29),(R (R Z5745 u62 62) u126 126),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u45 Z2338 45),(R Z7215 u24 24),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3884,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1033,Z5340,Z1033,Z1033⟩,⟨Z1736,Z6444,Z1736,Z1736⟩,⟨(R u49 Z2589 49),(R Z7463 u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z293,(R (R Z4416 u62 62) u126 126),Z293,Z293⟩,⟨(R u72 Z1235 72),Z5475,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z1947,Z6755,Z1947,Z1947⟩,⟨(R u113 Z2921 113),Z7623,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z510,Z4909,Z510,Z510⟩,⟨Z1409,(R (R Z5623 u62 62) u126 126),Z1409,Z1409⟩,⟨(R Z2185 u108 108),(R Z6873 u64 64),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3296 124),Z7742,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5081,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1502 29),(R (R Z5805 u62 62) u126 126),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2411 109),Z7257,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4102,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1091,Z5368,Z1091,Z1091⟩,⟨Z1789,(R Z6488 u24 24),Z1789,Z1789⟩,⟨(R u124 Z2662 124),(R Z7500 u64 64),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u72 Z385 72),Z4512,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1304,Z5520,Z1304,Z1304⟩,⟨Z1976,(R (R Z6792 u64 64) u80 80),Z1976,Z1976⟩,⟨Z3015,(R (R (R Z7653 u24 24) u44 44) u108 108),Z3015,Z3015⟩⟩,⟨⟨Z562,Z4957,Z562,Z562⟩,⟨Z1440,Z5663,Z1440,Z1440⟩,⟨(R Z2237 u108 108),Z6984,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3384,(R (R Z7779 u44 44) u108 108),Z3384,Z3384⟩⟩,⟨⟨Z926,Z5109,Z926,Z926⟩,⟨(R u29 Z1564 29),(R (R Z6001 u44 44) u108 108),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z7308 u24 24),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3767,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z986,Z5139,Z986,Z986⟩,⟨(R (R Z1631 u24 24) u64 64),Z6224,(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R u113 Z2518 113),(R Z7412 u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u72 Z185 72),(R (R Z4183 u62 62) u126 126),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1144,(R (R Z5429 u62 62) u126 126),Z1144,Z1144⟩,⟨Z1850,(R Z6599 u64 64),Z1850,Z1850⟩,⟨(R (R Z2782 u120 120) u126 126),Z7552,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R Z455 u77 77),(R (R Z4616 u62 62) u126 126),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1354,Z5553,Z1354,Z1354⟩,⟨(R u56 Z2042 56),(R Z6823 u24 24),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u124 Z3089 124),(R (R Z7681 u24 24) u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4991,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1460,Z5716,Z1460,Z1460⟩,⟨(R u109 Z2319 109),(R (R Z7181 u44 44) u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3528,(R (R (R Z7822 u44 44) u64 64) u108 108),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3849,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1019,Z5182,Z1019,Z1019⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6356 u24 24),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2553 113),(R Z7434 u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u72 Z275 72),Z4350,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1193,Z5453,Z1193,Z1193⟩,⟨(R u45 (R u39 Z1886 39) 45),Z6676,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R Z7590 u44 44) u108 108),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z498,(R (R Z4703 u62 62) u126 126),Z498,Z498⟩,⟨Z1384,(R (R Z5596 u62 62) u126 126),Z1384,Z1384⟩,⟨Z2133,(R (R Z6856 u44 44) u108 108),Z2133,Z2133⟩,⟨Z3211,(R (R Z7713 u44 44) u108 108),Z3211,Z3211⟩⟩,⟨⟨(R Z722 u77 77),(R (R Z5040 u62 62) u126 126),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u93 Z1485 93),Z5760,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2360 109),(R Z7230 u24 24),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4050,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1037,Z5347,Z1037,Z1037⟩,⟨Z1754,(R Z6455 u24 24),Z1754,Z1754⟩,⟨(R u113 Z2603 113),(R (R (R Z7470 u44 44) u80 80) u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u39 Z319 39),Z4442,(R u39 Z319 39),(R u39 Z319 39)⟩,⟨(R u72 Z1244 72),(R (R Z5492 u62 62) u126 126),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z1957,Z6760,Z1957,Z1957⟩,⟨Z2946,(R Z7635 u24 24),Z2946,Z2946⟩⟩,⟨⟨(R u79 Z539 79),Z4914,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1413,(R (R Z5641 u62 62) u126 126),Z1413,Z1413⟩,⟨Z2189,(R Z6905 u24 24),Z2189,Z2189⟩,⟨(R (R Z3314 u120 120) u126 126),(R (R Z7750 u44 44) u108 108),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5090,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1508 29),(R (R Z5841 u62 62) u126 126),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 (R u79 Z2424 79) 109),(R (R Z7265 u44 44) u108 108),(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,Z3671⟩⟩,⟨⟨⟨Z141,(R (R Z4116 u62 62) u126 126),Z141,Z141⟩,⟨(R Z1116 u24 24),Z5375,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1815,Z6524,Z1815,Z1815⟩,⟨(R u124 Z2674 124),(R Z7506 u24 24),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u72 Z392 72),Z4536,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1323,Z5526,Z1323,Z1323⟩,⟨(R u39 Z1987 39),(R (R Z6799 u44 44) u108 108),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u124 Z3028 124),(R (R Z7659 u24 24) u64 64),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z570,Z4965,Z570,Z570⟩,⟨Z1444,(R (R Z5670 u62 62) u126 126),Z1444,Z1444⟩,⟨(R u45 Z2297 45),Z7004,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3434,Z7787,Z3434,Z3434⟩⟩,⟨⟨Z932,Z5115,Z932,Z932⟩,⟨(R u93 Z1581 93),Z6016,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2492 49),Z7366,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3793,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z992,Z5147,Z992,Z992⟩,⟨Z1643,(R (R Z6268 u44 44) u108 108),Z1643,Z1643⟩,⟨(R u49 Z2523 49),(R Z7420 u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4262,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1148,Z5434,Z1148,Z1148⟩,⟨Z1857,Z6613,Z1857,Z1857⟩,⟨(R (R Z2786 u120 120) u126 126),(R Z7567 u24 24),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z471,(R (R Z4666 u62 62) u126 126),Z471,Z471⟩,⟨Z1358,(R (R Z5570 u62 62) u126 126),Z1358,Z1358⟩,⟨(R u72 Z2069 72),Z6830,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u124 (R Z3099 u108 108) 124),Z7689,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z5002,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1471 29),(R (R Z5723 u62 62) u126 126),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2325 109),(R Z7191 u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3538,(R (R (R Z7829 u44 44) u64 64) u108 108),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3861,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1024,Z5314,Z1024,Z1024⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6392,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2557 113),(R Z7441 u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u72 Z284 72),Z4366,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1198,Z5458,Z1198,Z1198⟩,⟨Z1924,(R Z6697 u64 64),Z1924,Z1924⟩,⟨(R u56 Z2843 56),Z7607,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z502,Z4707,Z502,Z502⟩,⟨Z1394,Z5602,Z1394,Z1394⟩,⟨(R Z2159 u44 44),(R Z6862 u64 64),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3235 u64 64),Z7719,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R Z5049 u62 62) u126 126),(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨(R u93 Z1490 93),Z5774,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2382,(R Z7236 u24 24),Z2382,Z2382⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4066,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1041,Z5353,Z1041,Z1041⟩,⟨Z1761,(R Z6464 u24 24),Z1761,Z1761⟩,⟨(R u113 Z2613 113),(R (R Z7482 u64 64) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),Z4468,(R u79 (R u72 Z331 72) 79),(R u79 (R u72 Z331 72) 79)⟩,⟨(R u29 Z1260 29),Z5498,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1967,(R Z6780 u80 80),Z1967,Z1967⟩,⟨(R (R Z2972 u60 60) u62 62),(R Z7640 u24 24),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨(R u79 Z544 79),Z4939,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1418,(R (R Z5652 u62 62) u126 126),Z1418,Z1418⟩,⟨(R Z2211 u44 44),(R Z6938 u80 80),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3328,Z7754,Z3328,Z3328⟩⟩,⟨⟨Z894,Z5096,Z894,Z894⟩,⟨(R u93 Z1531 93),(R (R Z5862 u62 62) u126 126),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2458 u44 44) u64 64),(R (R Z7273 u44 44) u108 108),(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,Z3679⟩⟩,⟨⟨⟨Z165,Z4130,Z165,Z165⟩,⟨Z1124,(R (R Z5401 u62 62) u126 126),Z1124,Z1124⟩,⟨Z1821,Z6540,Z1821,Z1821⟩,⟨(R u113 Z2708 113),(R Z7510 u24 24),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R (R Z4548 u62 62) u126 126),(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1335,Z5532,Z1335,Z1335⟩,⟨(R u39 Z1999 39),(R Z6805 u64 64),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u124 Z3032 124),(R Z7665 u24 24),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z577,Z4972,Z577,Z577⟩,⟨(R u124 Z1448 124),Z5679,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u45 Z2301 45),Z7022,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3455,(R (R Z7799 u44 44) u108 108),Z3455,Z3455⟩⟩,⟨⟨Z941,Z5120,Z941,Z941⟩,⟨(R u93 (R u79 Z1591 79) 93),Z6084,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u113 Z2506 113),Z7384,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3803,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z999,Z5159,Z999,Z999⟩,⟨(R Z1653 u80 80),(R Z6312 u80 80),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2529 49),(R (R Z7425 u24 24) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4280,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1171 u24 24),(R (R Z5441 u62 62) u126 126),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R Z1866 u108 108),(R (R Z6637 u44 44) u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u56 Z2796 56),(R Z7574 u24 24),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z486,Z4672,Z486,Z486⟩,⟨Z1368,(R (R Z5579 u62 62) u126 126),Z1368,Z1368⟩,⟨Z2083,Z6835,Z2083,Z2083⟩,⟨(R u124 (R Z3104 u108 108) 124),(R (R Z7698 u44 44) u108 108),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨Z694,Z5007,Z694,Z694⟩,⟨(R u29 Z1475 29),Z5737,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2331 45),(R Z7199 u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3543,(R Z7839 u64 64),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3880,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1028,Z5322,Z1028,Z1028⟩,⟨Z1723,Z6416,Z1723,Z1723⟩,⟨(R u49 Z2577 49),(R Z7453 u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u72 Z288 72),Z4378,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1229,Z5464,Z1229,Z1229⟩,⟨Z1940,Z6727,Z1940,Z1940⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R Z7615 u44 44) u108 108),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨Z506,Z4905,Z506,Z506⟩,⟨Z1403,(R (R Z5615 u62 62) u126 126),Z1403,Z1403⟩,⟨Z2180,(R (R Z6866 u44 44) u108 108),Z2180,Z2180⟩,⟨Z3259,Z7733,Z3259,Z3259⟩⟩,⟨⟨Z793,Z5074,Z793,Z793⟩,⟨(R u93 Z1497 93),(R (R Z5788 u62 62) u126 126),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z7244,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4080,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1076 93),Z5362,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u39 Z1770 39),(R Z6476 u24 24),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2617 113),Z7490,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4487,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u93 Z1286 93),Z5509,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1972,(R Z6787 u80 80),Z1972,Z1972⟩,⟨(R u124 Z2987 124),(R Z7646 u24 24),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u79 Z551 79),Z4951,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1425,Z5657,Z1425,Z1425⟩,⟨Z2232,(R Z6971 u24 24),Z2232,Z2232⟩,⟨Z3351,(R Z7775 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z920,Z5103,Z920,Z920⟩,⟨Z1553,(R Z5984 u24 24),Z1553,Z1553⟩,⟨Z2469,(R Z7286 u64 64),Z2469,Z2469⟩,Z3684⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4148,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1133,Z5411,Z1133,Z1133⟩,⟨Z1828,Z6552,Z1828,Z1828⟩,⟨(R u113 Z2720 113),Z7517,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4570,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1344,Z5537,Z1344,Z1344⟩,⟨(R u39 Z2003 39),Z6812,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨Z3038,(R (R (R Z7669 u24 24) u44 44) u108 108),Z3038,Z3038⟩⟩,⟨⟨(R Z588 u44 44),Z4978,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u124 Z1452 124),(R (R Z5696 u62 62) u126 126),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2309 45),(R Z7074 u80 80),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3488,(R Z7807 u64 64),Z3488,Z3488⟩⟩,⟨⟨Z967,Z5127,Z967,Z967⟩,⟨(R u93 (R u79 Z1595 79) 93),(R (R Z6144 u44 44) u108 108),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u113 Z2510 113),(R Z7400 u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3756⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28923 ok28923)
